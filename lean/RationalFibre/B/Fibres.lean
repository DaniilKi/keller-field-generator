/-
Stage B toolkit: elementary consequences of the Keller condition for the fibres of `F`
(`claude/a1/u3-naproofs/PROOF.md` P4 and the multiplicity-one part of P1(c)).

* `dvd_jac_of_dvd_sub`: if `C` divides `F - a` and `G - b` (constants `a, b`), then `C` divides `J(F, G)`.
* `dvd_jac_of_sq_dvd_sub`: if `C²` divides `F - a`, then `C` divides `J(F, G)`.
* Under the Keller condition `C` is then a unit: `G` is not constant on a component of a fibre of `F`, and
  every fibre of `F` is reduced.
-/
import RationalFibre.Basic

open MvPolynomial

namespace RationalFibre

variable {K : Type*} [Field K]

lemma jac_mul_mul_eq (C a b : Poly2 K) :
    jac (C * a) (C * b) =
      C * (pderiv 0 C * a * pderiv 1 b + pderiv 0 a * pderiv 1 C * b + C * pderiv 0 a * pderiv 1 b
        - pderiv 1 C * a * pderiv 0 b - pderiv 1 a * pderiv 0 C * b - C * pderiv 1 a * pderiv 0 b) := by
  simp only [jac, Derivation.leibniz, smul_eq_mul]
  ring

lemma jac_sub_C (F G : Poly2 K) (a b : K) : jac (F - C a) (G - C b) = jac F G := by
  simp [jac]

/-- If `C` divides `F - a` and `G - b`, then `C` divides the Jacobian. -/
theorem dvd_jac_of_dvd_sub {F G C : Poly2 K} {a b : K} (hF : C ∣ F - MvPolynomial.C a)
    (hG : C ∣ G - MvPolynomial.C b) : C ∣ jac F G := by
  obtain ⟨p, hp⟩ := hF
  obtain ⟨q, hq⟩ := hG
  rw [← jac_sub_C F G a b, hp, hq, jac_mul_mul_eq]
  exact dvd_mul_right _ _

/-- If `C²` divides `F - a`, then `C` divides `J(F, G)` for every `G`. -/
theorem dvd_jac_of_sq_dvd_sub {F G C : Poly2 K} {a : K} (hF : C * C ∣ F - MvPolynomial.C a) :
    C ∣ jac F G := by
  obtain ⟨p, hp⟩ := hF
  have : jac F G = jac (F - MvPolynomial.C a) G := by simp [jac]
  rw [this, hp]
  refine ⟨pderiv 0 C * p * pderiv 1 G + pderiv 0 C * p * pderiv 1 G + C * pderiv 0 p * pderiv 1 G
    - pderiv 1 C * p * pderiv 0 G - pderiv 1 C * p * pderiv 0 G - C * pderiv 1 p * pderiv 0 G, ?_⟩
  simp only [jac, Derivation.leibniz, smul_eq_mul]
  ring

/-- **P4.** For a Keller pair, `G` is not constant on any non-unit common factor with a fibre of `F`. -/
theorem isUnit_of_dvd_sub_of_isKeller {F G C : Poly2 K} (hK : IsKeller F G) {a b : K}
    (hF : C ∣ F - MvPolynomial.C a) (hG : C ∣ G - MvPolynomial.C b) : IsUnit C :=
  isUnit_of_dvd_unit (dvd_jac_of_dvd_sub hF hG) hK

/-- **Fibres are reduced.** For a Keller pair, no square of a non-unit divides `F - a`. -/
theorem isUnit_of_sq_dvd_sub_of_isKeller {F G C : Poly2 K} (hK : IsKeller F G) {a : K}
    (hF : C * C ∣ F - MvPolynomial.C a) : IsUnit C :=
  isUnit_of_dvd_unit (dvd_jac_of_sq_dvd_sub hF) hK

end RationalFibre
