/-
The checked reduction after Stage B (u3-leanfull), over any algebraically closed field of characteristic 0.

Compared with `Main.lean` (`GeometricInputs`, over `ℂ`):
* `pole_exists` (H1) is no longer an input: it is `poleCount_ne_zero` (B/PoleExists.lean).
* `one_pole` (H2) is replaced by two narrower inputs, and the rest of the one-pole case is Theorem 1P(b),
  proved in Lean (`isAut_of_generator_of_irreducible`, B/Razar2.lean):
  - `one_pole_rational`: if `s = 1` (one closed point), `G` is a polynomial in some generator `t` of
    `k(x,y)` over `k(F)` (the pole is `k(F)`-rational and moved to `t = ∞`);
  - `fibres_irreducible` (Theorem 1P(a)): if `G` is a polynomial in a generator `t`, every fibre `F - c` is
    irreducible. Hand proof refereed (`claude/reviews/u3-leanfull-1Pa/REPORT.md`), not yet in Lean.
* `two_pole_log_form` (H3) and `three_pole_divides` (H4) are unchanged in content.
-/
import RationalFibre.Main
import RationalFibre.B.Razar2
import RationalFibre.B.PoleExists

open MvPolynomial

namespace RationalFibre

/-- The remaining inputs after Stage B, for a fixed field `k`. -/
structure GeometricInputsB (k : Type*) [Field k] : Prop where
  /-- **One closed pole is a rational pole.** Covers paper Lemma 3.1(ii) for `s = 1`. For a pole of degree
  `d ≥ 2` over `k(F)` this needs Theorem 2P's conjugate case (`d = 2`) or Theorem R (`d ≥ 3`). -/
  one_pole_rational : ∀ F G : Poly2 k, IsKeller F G → IsFieldGenerator F → poleCount F G = 1 →
    ∃ t : FunField k, IntermediateField.adjoin k {algebraMap (Poly2 k) (FunField k) F, t} = ⊤ ∧
      ∃ P : Polynomial (baseField F), algebraMap (Poly2 k) (FunField k) G = Polynomial.aeval t P
  /-- **Theorem 1P(a).** If `G` is a polynomial over `k(F)` in a generator `t`, every fibre is irreducible. -/
  fibres_irreducible : ∀ (F G : Poly2 k) (t : FunField k), IsKeller F G →
    IntermediateField.adjoin k {algebraMap (Poly2 k) (FunField k) F, t} = ⊤ →
    (∃ P : Polynomial (baseField F), algebraMap (Poly2 k) (FunField k) G = Polynomial.aeval t P) →
    ∀ c : k, Irreducible (F - C c)
  /-- Unchanged H3 (equivalent to `poleCount F G ≠ 2`). -/
  two_pole_log_form : ∀ F G : Poly2 k, IsKeller F G → IsFieldGenerator F → poleCount F G = 2 →
    ∃ (t : FunField k) (n : ℕ) (p : Polynomial (baseField F)) (c : baseField F),
      Transcendental (baseField F) t ∧ c ≠ 0 ∧
      algebraMap (Poly2 k) (FunField k) G * t ^ n = Polynomial.aeval t p ∧
      Polynomial.aeval t
          (Polynomial.X * Polynomial.derivative p - (n : Polynomial (baseField F)) * p)
        = algebraMap (baseField F) (FunField k) c * t ^ n
  /-- Unchanged H4. -/
  three_pole_divides : ∀ F G : Poly2 k, IsKeller F G → IsFieldGenerator F → ¬ IsAut F G →
    3 ≤ poleCount F G → F.totalDegree ∣ G.totalDegree

variable {k : Type*} [Field k] [IsAlgClosed k] [CharZero k]

/-- **One pole**, from the two narrower inputs and the Lean Theorem 1P(b). -/
theorem GeometricInputsB.one_pole (H : GeometricInputsB k) {F G : Poly2 k} (hK : IsKeller F G)
    (hF : IsFieldGenerator F) (h1 : poleCount F G = 1) : IsAut F G := by
  obtain ⟨t, ht, P, hP⟩ := H.one_pole_rational F G hK hF h1
  exact isAut_of_generator_of_irreducible hK ht hP (H.fibres_irreducible F G t hK ht ⟨P, hP⟩)

/-- **Main theorem (checked reduction after Stage B).** -/
theorem keller_fieldGenerator_isAut_B (H : GeometricInputsB k) {F G : Poly2 k} (hK : IsKeller F G)
    (hF : IsFieldGenerator F) : IsAut F G := by
  have h0 := poleCount_ne_zero hK hF
  have h2 : poleCount F G ≠ 2 := by
    intro h2
    obtain ⟨t, n, p, c, ht, hc, -, hlog⟩ := H.two_pole_log_form F G hK hF h2
    exact no_log_primitive ht n p hc hlog
  rcases Nat.lt_or_ge (poleCount F G) 3 with hlt | hge
  · exact H.one_pole hK hF (by omega)
  · refine shear_descent F (fun G => 3 ≤ poleCount F G) ?_ ?_ G hK hge
    · intro G c k hG
      show 3 ≤ poleCount F (G - C c * F ^ k)
      rw [poleCount_sub_C_mul_pow]
      exact hG
    · intro G hK' hs' hna
      exact H.three_pole_divides F G hK' hF hna hs'

end RationalFibre
