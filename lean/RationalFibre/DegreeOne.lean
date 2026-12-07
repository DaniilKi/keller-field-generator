/-
"Finite of degree one is an isomorphism" for the plane: a Keller pair whose comorphism is
integral and which is birational is an automorphism.  Proved from Mathlib alone
(the polynomial ring is integrally closed).  Also: sanity checks that the definitions are
inhabited by the identity map.
-/
import RationalFibre.Poles
import RationalFibre.Triangular
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.Polynomial.RationalRoot
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed

open MvPolynomial

namespace RationalFibre

variable {K : Type*} [Field K]

lemma range_pair {α : Type*} (a b : α) : Set.range ![a, b] = {a, b} := by
  ext x
  simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨i, rfl⟩
    fin_cases i <;> simp
  · rintro (rfl | rfl)
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩

/-- The image of `P(F, G)` in the function field is `P` evaluated at the images of `F`, `G`. -/
lemma algebraMap_polyMap (F G P : Poly2 K) :
    algebraMap (Poly2 K) (FunField K) (polyMap F G P)
      = aeval ![algebraMap (Poly2 K) (FunField K) F, algebraMap (Poly2 K) (FunField K) G] P := by
  induction P using MvPolynomial.induction_on with
  | C a => rw [polyMap, aeval_C, aeval_C, ← IsScalarTower.algebraMap_apply]
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, map_mul, map_mul, hp]
    congr 1
    fin_cases i <;> simp [polyMap]

/-- **Integral and birational implies automorphism.**  Let `(F, G)` be a Keller pair over a
field of characteristic zero.  If `K[x,y]` is integral over `K[F,G]` (the plane map is finite)
and `K(F,G) = K(x,y)` (degree one), then `(F, G)` is an automorphism.  This is the step
"finite of degree 1, hence an isomorphism, because the plane is normal". -/
theorem isAut_of_isIntegral_of_isBirational [CharZero K] {F G : Poly2 K} (hK : IsKeller F G)
    (hint : (polyMap F G).toRingHom.IsIntegral) (hbir : IsBirational F G) : IsAut F G := by
  have hinj := polyMap_injective_of_isKeller hK
  have hιinj : Function.Injective (algebraMap (Poly2 K) (FunField K)) :=
    IsFractionRing.injective (Poly2 K) (FunField K)
  refine ⟨hinj, fun p => ?_⟩
  have hp : algebraMap (Poly2 K) (FunField K) p ∈ IntermediateField.adjoin K
      (Set.range ![algebraMap (Poly2 K) (FunField K) F, algebraMap (Poly2 K) (FunField K) G]) := by
    rw [range_pair]
    unfold IsBirational at hbir
    rw [hbir]
    exact IntermediateField.mem_top
  obtain ⟨r, s, hrs⟩ := (IntermediateField.mem_adjoin_range_iff K _ _).mp hp
  rw [← algebraMap_polyMap, ← algebraMap_polyMap] at hrs
  by_cases hs : polyMap F G s = 0
  · rw [hs, map_zero, div_zero] at hrs
    have hp0 : p = 0 := hιinj (hrs.trans (map_zero _).symm)
    exact ⟨0, by rw [map_zero, hp0]⟩
  · have hs0 : s ≠ 0 := by rintro rfl; exact hs (map_zero _)
    have hιs : algebraMap (Poly2 K) (FunField K) s ≠ 0 :=
      fun h => hs0 (hιinj (h.trans (map_zero _).symm))
    have hιφs : algebraMap (Poly2 K) (FunField K) (polyMap F G s) ≠ 0 :=
      fun h => hs (hιinj (h.trans (map_zero _).symm))
    -- the endomorphism of the function field induced by `(F, G)`
    have hg : Function.Injective
        ((algebraMap (Poly2 K) (FunField K)).comp (polyMap F G).toRingHom) := hιinj.comp hinj
    have hlift : ∀ x : Poly2 K, IsFractionRing.lift hg (algebraMap (Poly2 K) (FunField K) x)
        = algebraMap (Poly2 K) (FunField K) (polyMap F G x) :=
      fun x => IsFractionRing.lift_algebraMap hg x
    have hφz : IsFractionRing.lift hg
        (algebraMap (Poly2 K) (FunField K) r / algebraMap (Poly2 K) (FunField K) s)
        = algebraMap (Poly2 K) (FunField K) p := by
      rw [map_div₀, hlift, hlift]
      exact hrs.symm
    obtain ⟨f, hmonic, hf⟩ := hint p
    have hz : IsIntegral (Poly2 K)
        (algebraMap (Poly2 K) (FunField K) r / algebraMap (Poly2 K) (FunField K) s) := by
      refine ⟨f, hmonic, ?_⟩
      apply (IsFractionRing.lift hg).injective
      have hcomp : (IsFractionRing.lift hg).comp (algebraMap (Poly2 K) (FunField K))
          = (algebraMap (Poly2 K) (FunField K)).comp (polyMap F G).toRingHom :=
        RingHom.ext fun x => hlift x
      rw [Polynomial.hom_eval₂, hφz, map_zero, hcomp, ← Polynomial.hom_eval₂, hf, map_zero]
    obtain ⟨q, hq⟩ := IsIntegrallyClosed.isIntegral_iff.mp hz
    refine ⟨q, ?_⟩
    have h1 : q * s = r := by
      apply hιinj
      rw [map_mul, hq]
      exact div_mul_cancel₀ _ hιs
    have h2 : p * polyMap F G s = polyMap F G r := by
      apply hιinj
      rw [map_mul, hrs]
      exact div_mul_cancel₀ _ hιφs
    have h3 : polyMap F G q * polyMap F G s = p * polyMap F G s := by
      rw [← map_mul, h1, h2]
    exact mul_right_cancel₀ hs h3

/-! ### Sanity checks: the definitions are satisfied by the identity map -/

theorem isKeller_X_X : IsKeller (X 0 : Poly2 K) (X 1) := by
  have : jac (X 0 : Poly2 K) (X 1) = 1 := by
    simp [jac]
  unfold IsKeller
  rw [this]
  exact isUnit_one

theorem isAut_X_X : IsAut (X 0 : Poly2 K) (X 1) := by
  unfold IsAut
  rw [polyMap_X_X]
  exact Function.bijective_id

theorem isBirational_X_X : IsBirational (X 0 : Poly2 K) (X 1) := by
  unfold IsBirational
  rw [eq_top_iff]
  intro z _
  obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := Poly2 K) z
  rw [← range_pair, IntermediateField.mem_adjoin_range_iff]
  refine ⟨a, b, ?_⟩
  rw [← algebraMap_polyMap, ← algebraMap_polyMap, polyMap_X_X]
  rfl

/-- A coordinate is a field generator. -/
theorem isFieldGenerator_X0 : IsFieldGenerator (X 0 : Poly2 K) :=
  ⟨algebraMap (Poly2 K) (FunField K) (X 1), isBirational_X_X⟩

end RationalFibre
