/-
**Lemma DVR** of `claude/a1/u3-leanfull/E-chart/PROOF.md` §2 for the plane function field `L = K(x,y)`
(`FunField K` of `RationalFibre/Poles.lean`), any field `K`.

  V a valuation subring of K(x,y), V ≠ K(x,y), with an element z whose residue is transcendental over K
  (`v(h(z)) = 1` for every nonzero `h ∈ K[X]`; this gives K ⊂ V)
  ⟹ V has a uniformiser π (every nonzero a has v(a) = v(π)^n, n ∈ ℤ), V is a DVR, and
     `IsUniformizer.ord : L → ℤ`, `IsUniformizer.addVal : L → WithTop ℤ` are the normalised valuation
     (`0 ≤ addVal a ↔ a ∈ V`, `addVal π = 1`).

The generic argument is in `Chart/DVRCore.lean`; here we supply `trdeg_K K(x,y) = 2` and the finite
generation of `K(x,y)` over `K`.
-/
import RationalFibre.Poles
import RationalFibre.Chart.DVRCore

open Polynomial

namespace RationalFibre.Chart

variable {K : Type*} [Field K]

/-- `K(x,y)` has transcendence degree `2` over `K` (the images of `x, y` form a transcendence basis). -/
theorem trdeg_funField : Algebra.trdeg K (FunField K) = 2 := by
  have : Algebra.IsAlgebraic (Poly2 K) (FunField K) :=
    IsLocalization.isAlgebraic (FunField K) (nonZeroDivisors (Poly2 K))
  have : FaithfulSMul (Poly2 K) (FunField K) :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr (IsFractionRing.injective _ _)
  have hb := (IsTranscendenceBasis.mvPolynomial (Fin 2) K).algebraMap_comp (A := FunField K)
  have h := hb.lift_cardinalMk_eq_trdeg
  simpa using h.symm

/-- `K(x,y)` is generated as a field over `K` by `x` and `y`. -/
theorem fg_top_funField : (⊤ : IntermediateField K (FunField K)).FG := by
  classical
  refine ⟨{algebraMap (Poly2 K) (FunField K) (MvPolynomial.X 0),
    algebraMap (Poly2 K) (FunField K) (MvPolynomial.X 1)}, ?_⟩
  set E := IntermediateField.adjoin K
    (↑({algebraMap (Poly2 K) (FunField K) (MvPolynomial.X 0),
      algebraMap (Poly2 K) (FunField K) (MvPolynomial.X 1)} : Finset (FunField K)) : Set (FunField K))
  have key : ∀ p : Poly2 K, algebraMap (Poly2 K) (FunField K) p ∈ E := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C c =>
      have e : algebraMap (Poly2 K) (FunField K) (MvPolynomial.C c) = algebraMap K (FunField K) c := by
        rw [← MvPolynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply]
      rw [e]
      exact E.algebraMap_mem c
    | add p q hp hq => rw [map_add]; exact add_mem hp hq
    | mul_X p i hp =>
      rw [map_mul]
      refine mul_mem hp (IntermediateField.subset_adjoin K _ ?_)
      fin_cases i <;> simp
  rw [eq_top_iff]
  intro w _
  obtain ⟨a, b, _, rfl⟩ := IsFractionRing.div_surjective (A := Poly2 K) w
  exact div_mem (key a) (key b)

/-- **Lemma DVR** (PROOF.md §2) for `L = K(x,y)`, any field `K`: a valuation subring `V ≠ L` containing an
element `z` with transcendental residue (`v(h(z)) = 1` for all `h ≠ 0`) has a uniformiser. -/
theorem lemmaDVR (V : ValuationSubring (FunField K)) (hV : V ≠ ⊤) {z : FunField K}
    (hz : ∀ h : K[X], h ≠ 0 → V.valuation (aeval z h) = 1) :
    ∃ π : FunField K, IsUniformizer V π :=
  exists_isUniformizer (trdeg_funField (K := K)).le fg_top_funField V hV hz

/-- Lemma DVR, Mathlib form: `V` is a discrete valuation ring. -/
theorem lemmaDVR_isDiscreteValuationRing (V : ValuationSubring (FunField K)) (hV : V ≠ ⊤)
    {z : FunField K} (hz : ∀ h : K[X], h ≠ 0 → V.valuation (aeval z h) = 1) :
    IsDiscreteValuationRing V := by
  obtain ⟨π, hπ⟩ := lemmaDVR V hV hz
  exact hπ.isDiscreteValuationRing

/-- Lemma DVR with the hypothesis as the callers have it (Lemma C, Lemma PR, Theorem CR step 2):
`K(z) ⊂ V` with `z` transcendental over `K`, e.g. `z = F` with `K(F) ⊂ V`, and `V ≠ ⊤`. -/
theorem lemmaDVR_of_adjoin (V : ValuationSubring (FunField K)) (hV : V ≠ ⊤) {z : FunField K}
    (hzt : Transcendental K z) (hzV : ∀ w ∈ IntermediateField.adjoin K {z}, w ∈ V) :
    ∃ π : FunField K, IsUniformizer V π :=
  lemmaDVR V hV (val_aeval_eq_one_of_adjoin V hzt hzV)

/-- The data used by Lemma C: if moreover `x ∉ V`, then `m := -ord x ≥ 1` (`v(x) = v(π)^(-m)`). -/
theorem lemmaDVR_pole (V : ValuationSubring (FunField K)) (hV : V ≠ ⊤) {z : FunField K}
    (hz : ∀ h : K[X], h ≠ 0 → V.valuation (aeval z h) = 1) {x : FunField K} (hx : x ∉ V) :
    ∃ π : FunField K, ∃ hπ : IsUniformizer V π, 1 ≤ -hπ.ord x ∧
      V.valuation x = V.valuation π ^ (-(-hπ.ord x)) := by
  obtain ⟨π, hπ⟩ := lemmaDVR V hV hz
  have hx0 : x ≠ 0 := by rintro rfl; exact hx V.zero_mem
  refine ⟨π, hπ, ?_, by rw [neg_neg]; exact hπ.val_eq hx0⟩
  have := mt (hπ.mem_iff hx0).mpr hx
  omega

/-- **Lemma DVR, literal form** (PROOF.md §2): `K ⊂ V ≠ K(x,y)` and the residue field `κ_V` (a `K`-algebra via
`K → V → κ_V`) not algebraic over `K` ⟹ `V` has a uniformiser (so `V` is a DVR, value group `ℤ`). -/
theorem lemmaDVR_residue (V : ValuationSubring (FunField K)) (hV : V ≠ ⊤)
    (hk : ∀ c : K, algebraMap K (FunField K) c ∈ V)
    (hnot : letI := (residueMap V hk).toAlgebra; ¬ Algebra.IsAlgebraic K (IsLocalRing.ResidueField V)) :
    ∃ π : FunField K, IsUniformizer V π := by
  obtain ⟨z, hz⟩ := exists_transc_of_not_isAlgebraic V hk hnot
  exact lemmaDVR V hV hz

end RationalFibre.Chart
