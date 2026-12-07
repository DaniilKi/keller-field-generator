/-
The function field `K(x,y)`, field generators, and the number of poles of `G` on the generic
fibre of `F`, all as concrete Mathlib objects.  The only theorem here is the invariance of the
pole set under the shear `G ↦ G - c F^k`; it is proved from Mathlib alone.
-/
import RationalFibre.Basic
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Valuation.ValuationSubring
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic

open MvPolynomial

namespace RationalFibre

variable {K : Type*} [Field K]

/-- The function field `K(x,y)` of the plane. -/
abbrev FunField (K : Type*) [Field K] := FractionRing (Poly2 K)

/-- The subfield `K(F)` of `K(x,y)`: the function field of the base line of the pencil `F = u`. -/
noncomputable def baseField (F : Poly2 K) : IntermediateField K (FunField K) :=
  IntermediateField.adjoin K {algebraMap (Poly2 K) (FunField K) F}

/-- `F` is a **field generator**: `K(x,y) = K(F, t)` for some `t ∈ K(x,y)`.

For `K = ℂ` this is the concrete form of "the generic fibre of `F` has genus `0`":
the generic fibre is the curve over `ℂ(F)` with function field `ℂ(x,y)`; it is rational over
`ℂ(F)` exactly when `ℂ(x,y) = ℂ(F)(t)`; and a genus-0 curve over `ℂ(u)` is rational because
`ℂ(u)` is a C₁ field (Tsen).  The equivalence with "genus 0" is NOT formalised.

**Difference from the paper (audit item A2).**  A priori this is a stronger hypothesis than
"the generic fibre has genus 0": field generator implies genus 0 at once, but the converse for a
Keller pair needs Lemma 2.1 (`ℂ(F)` is algebraically closed in `ℂ(x,y)`) and Tsen's theorem
(not in Mathlib), or else Lemma 3.1(ii).  Hence the Lean theorem is a priori weaker than the
paper's Theorem 1. -/
def IsFieldGenerator (F : Poly2 K) : Prop :=
  ∃ t : FunField K, IntermediateField.adjoin K {algebraMap (Poly2 K) (FunField K) F, t} = ⊤

/-- `(F, G)` is **birational**: `K(F, G) = K(x,y)`. -/
def IsBirational (F G : Poly2 K) : Prop :=
  IntermediateField.adjoin K
    {algebraMap (Poly2 K) (FunField K) F, algebraMap (Poly2 K) (FunField K) G} = ⊤

/-- The places of `K(x,y)` over `K(F)` at which `G` has a pole: valuation subrings of `K(x,y)`
that contain the field `K(F)` and do not contain `G`.

Since `K(x,y)` has transcendence degree one over `K(F)`, these valuation rings are the local
rings of the closed points of the regular projective model `X_η` of the generic fibre of `F`
at which `G` is not regular. -/
def poleSet (F G : Poly2 K) : Set (ValuationSubring (FunField K)) :=
  {V | (∀ z ∈ baseField F, z ∈ V) ∧ algebraMap (Poly2 K) (FunField K) G ∉ V}

/-- The number `s` of poles of `G` on the generic fibre of `F` (`0` if the set were infinite).

**Difference from the paper (audit item A1).**  This counts CLOSED points of the generic fibre
`X_η` (valuation subrings of `ℂ(x,y)` over `ℂ(F)`), whereas the paper (Section 1) counts
GEOMETRIC points (poles on `X_η ⊗ ar{ℂ(F)}`).  The two counts agree only after Lemma 3.1(ii)
(every pole place is `ℂ(F)`-rational), which is not part of this definition.  Consequently the
hypotheses H2 `one_pole`, H3 `two_pole_log_form` and H4 `three_pole_divides` of
`GeometricInputs` also cover closed points of degree `> 1`, which the paper treats in
Sections 5-6, not in Proposition 4.1 etc.  Also (audit item A3) `Set.ncard` is used, so
`poleCount ≠ 0` asserts finiteness of the pole set as well as existence. -/
noncomputable def poleCount (F G : Poly2 K) : ℕ := (poleSet F G).ncard

lemma algebraMap_C_mul_pow_mem_baseField (F : Poly2 K) (c : K) (k : ℕ) :
    algebraMap (Poly2 K) (FunField K) (C c * F ^ k) ∈ baseField F := by
  have hF : algebraMap (Poly2 K) (FunField K) F ∈ baseField F :=
    IntermediateField.subset_adjoin K _ (Set.mem_singleton _)
  have hc : algebraMap (Poly2 K) (FunField K) (C c) ∈ baseField F := by
    have e : algebraMap (Poly2 K) (FunField K) (C c) = algebraMap K (FunField K) c := by
      rw [← MvPolynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply]
    rw [e]
    exact (baseField F).algebraMap_mem c
  rw [map_mul, map_pow]
  exact mul_mem hc (pow_mem hF k)

/-- **The pole set is invariant under the shear** `G ↦ G - c F^k`: the subtracted term lies in
`K(F)`, hence in every valuation ring over `K(F)`. -/
theorem poleSet_sub_C_mul_pow (F G : Poly2 K) (c : K) (k : ℕ) :
    poleSet F (G - C c * F ^ k) = poleSet F G := by
  ext V
  simp only [poleSet, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hV, hG⟩
    refine ⟨hV, fun hG' => hG ?_⟩
    rw [map_sub]
    exact sub_mem hG' (hV _ (algebraMap_C_mul_pow_mem_baseField F c k))
  · rintro ⟨hV, hG⟩
    refine ⟨hV, fun hG' => hG ?_⟩
    have e : algebraMap (Poly2 K) (FunField K) G
        = algebraMap (Poly2 K) (FunField K) (G - C c * F ^ k)
          + algebraMap (Poly2 K) (FunField K) (C c * F ^ k) := by
      rw [← map_add, sub_add_cancel]
    rw [e]
    exact add_mem hG' (hV _ (algebraMap_C_mul_pow_mem_baseField F c k))

theorem poleCount_sub_C_mul_pow (F G : Poly2 K) (c : K) (k : ℕ) :
    poleCount F (G - C c * F ^ k) = poleCount F G := by
  unfold poleCount; rw [poleSet_sub_C_mul_pow]

end RationalFibre
