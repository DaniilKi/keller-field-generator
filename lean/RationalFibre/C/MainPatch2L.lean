/-
Stage C patch for the checked reduction (`MainC.lean` of u3-leanfull): input H3 `two_pole_log_form` (paper Lemma 5.1,
pole sections, Chau, Zariski) is replaced by `two_pole_laurent`, which asks only for a Laurent normal form of `G`
in some `t`: `G tⁿ = p(t)`, `1 ≤ n < deg p`, `p(0) ≠ 0`.  Theorem 2L (`no_laurent_form`) refutes that form for
every Keller pair, so H3 follows.

Logical note (audit item A4): both H3 and `two_pole_laurent` have a conclusion that Lean refutes, so each is
logically equivalent to `poleCount F G ≠ 2` for Keller field generators.  What changes is the mathematics needed
to supply the input: `two_pole_laurent` needs only that the two closed poles are `K`-rational points (Möbius
change of the generator + partial fractions); no Lemma 5.1, no analytic charts, no Jacobian argument.
Audit item A1 still applies: `poleCount = 2` counts closed points, so it includes non-rational poles; their
rationality is Theorem R (Stage D).
-/
import RationalFibre.MainC
import RationalFibre.C.Main2L

namespace RationalFibre

/-- The inputs after Stages B and C, for a fixed field `k`. -/
structure GeometricInputs2L (k : Type*) [Field k] : Prop where
  /-- **One closed pole is a rational pole** (unchanged from `GeometricInputsC`). -/
  one_pole_rational : ∀ F G : Poly2 k, IsKeller F G → IsFieldGenerator F → poleCount F G = 1 →
    ∃ t : FunField k, IntermediateField.adjoin k {algebraMap (Poly2 k) (FunField k) F, t} = ⊤ ∧
      ∃ P : Polynomial (baseField F), algebraMap (Poly2 k) (FunField k) G = Polynomial.aeval t P
  /-- **Two closed poles give a Laurent normal form** (replaces H3). -/
  two_pole_laurent : ∀ F G : Poly2 k, IsKeller F G → IsFieldGenerator F → poleCount F G = 2 →
    ∃ (t : FunField k) (n : ℕ) (p : Polynomial (baseField F)),
      1 ≤ n ∧ n < p.natDegree ∧ p.coeff 0 ≠ 0 ∧
      algebraMap (Poly2 k) (FunField k) G * t ^ n = Polynomial.aeval t p
  /-- Unchanged H4. -/
  three_pole_divides : ∀ F G : Poly2 k, IsKeller F G → IsFieldGenerator F → ¬ IsAut F G →
    3 ≤ poleCount F G → F.totalDegree ∣ G.totalDegree

variable {k : Type*} [Field k] [IsAlgClosed k] [CharZero k]

/-- The inputs of `MainC` follow from those of this file (H3 from Theorem 2L). -/
theorem GeometricInputs2L.toC (H : GeometricInputs2L k) : GeometricInputsC k where
  one_pole_rational := H.one_pole_rational
  two_pole_log_form := fun F G hK hF h2 => by
    obtain ⟨t, n, p, hn, hnd, hp0, hG⟩ := H.two_pole_laurent F G hK hF h2
    exact (no_laurent_form hK hn hnd hp0 hG).elim
  three_pole_divides := H.three_pole_divides

/-- **Two closed poles are impossible** once the Laurent normal form exists. -/
theorem poleCount_ne_two_2L (H : GeometricInputs2L k) {F G : Poly2 k} (hK : IsKeller F G)
    (hF : IsFieldGenerator F) : poleCount F G ≠ 2 := by
  intro h2
  obtain ⟨t, n, p, hn, hnd, hp0, hG⟩ := H.two_pole_laurent F G hK hF h2
  exact no_laurent_form hK hn hnd hp0 hG

/-- **Main theorem (checked reduction after Stages B and C).** -/
theorem keller_fieldGenerator_isAut_2L (H : GeometricInputs2L k) {F G : Poly2 k} (hK : IsKeller F G)
    (hF : IsFieldGenerator F) : IsAut F G :=
  keller_fieldGenerator_isAut_C H.toC hK hF


/-! ### The split by rational normal form (agreed with the orchestrator and moon-3pole, 6 Dec 2026)

Main splits on the normal form of `G` in a generator `t`: polynomial (Stage B, `isAut_of_poly_in_generator`),
Laurent (Stage C, `no_laurent_form`), or neither (the three-pole input).  No pole counting and no rationality
input (Theorem R / Lemma PR) is used by the first two branches; it lives inside the third input. -/

/-- `G` is a polynomial over `k(F)` in a generator `t`. -/
def HasPolyForm {k : Type*} [Field k] (F G : Poly2 k) : Prop :=
  ∃ t : FunField k, IntermediateField.adjoin k {algebraMap (Poly2 k) (FunField k) F, t} = ⊤ ∧
    ∃ P : Polynomial (baseField F), algebraMap (Poly2 k) (FunField k) G = Polynomial.aeval t P

/-- `G = p(t)/tⁿ` with poles at both ends, for a generator `t`. -/
def HasLaurentForm {k : Type*} [Field k] (F G : Poly2 k) : Prop :=
  ∃ t : FunField k, IntermediateField.adjoin k {algebraMap (Poly2 k) (FunField k) F, t} = ⊤ ∧
    ∃ (n : ℕ) (p : Polynomial (baseField F)), 1 ≤ n ∧ n < p.natDegree ∧ p.coeff 0 ≠ 0 ∧
      algebraMap (Poly2 k) (FunField k) G * t ^ n = Polynomial.aeval t p

/-- The single remaining input under the split. -/
structure GeometricInputsSplit (k : Type*) [Field k] : Prop where
  /-- **Neither normal form ⟹ degree divisibility** (moon-3pole; uses Theorem R / Lemma PR internally). -/
  three_pole_divides : ∀ F G : Poly2 k, IsKeller F G → IsFieldGenerator F → ¬ IsAut F G →
    ¬ HasPolyForm F G → ¬ HasLaurentForm F G → F.totalDegree ∣ G.totalDegree

lemma algebraMap_shear (F : Poly2 k) (c : k) (m : ℕ) :
    algebraMap (baseField F) (FunField k) (algebraMap k (baseField F) c * Fk F ^ m) =
      algebraMap (Poly2 k) (FunField k) (MvPolynomial.C c * F ^ m) := by
  rw [map_mul, map_pow, map_mul, map_pow, ← IsScalarTower.algebraMap_apply,
    IsScalarTower.algebraMap_apply k (Poly2 k) (FunField k), MvPolynomial.algebraMap_eq]
  rfl

lemma hasPolyForm_of_shear {F G : Poly2 k} (c : k) (m : ℕ)
    (h : HasPolyForm F (G - MvPolynomial.C c * F ^ m)) : HasPolyForm F G := by
  obtain ⟨t, ht, P, hP⟩ := h
  refine ⟨t, ht, P + Polynomial.C (algebraMap k (baseField F) c * Fk F ^ m), ?_⟩
  rw [map_add, Polynomial.aeval_C, algebraMap_shear, ← hP, map_sub, sub_add_cancel]

lemma hasLaurentForm_of_shear {F G : Poly2 k} (c : k) (m : ℕ)
    (h : HasLaurentForm F (G - MvPolynomial.C c * F ^ m)) : HasLaurentForm F G := by
  obtain ⟨t, ht, n, p, hn, hnd, hp0, hG⟩ := h
  set e := algebraMap k (baseField F) c * Fk F ^ m
  have hdeg : (Polynomial.C e * Polynomial.X ^ n).natDegree < p.natDegree :=
    lt_of_le_of_lt (Polynomial.natDegree_C_mul_X_pow_le e n) hnd
  refine ⟨t, ht, n, p + Polynomial.C e * Polynomial.X ^ n, hn, ?_, ?_, ?_⟩
  · rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt hdeg]; exact hnd
  · rw [Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow, if_neg (by omega), add_zero]; exact hp0
  · rw [map_add, map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X, algebraMap_shear, ← hG,
      map_sub]
    ring

/-- **Main theorem under the split**: Stages B and C in Lean, one input for the third branch. -/
theorem keller_fieldGenerator_isAut_split (H : GeometricInputsSplit k) {F G : Poly2 k}
    (hK : IsKeller F G) (hF : IsFieldGenerator F) : IsAut F G := by
  by_cases hP : HasPolyForm F G
  · obtain ⟨t, ht, P, hP⟩ := hP
    exact isAut_of_poly_in_generator hK ht hP
  by_cases hL : HasLaurentForm F G
  · obtain ⟨t, -, n, p, hn, hnd, hp0, hG⟩ := hL
    exact (no_laurent_form hK hn hnd hp0 hG).elim
  refine shear_descent F (fun G => ¬ HasPolyForm F G ∧ ¬ HasLaurentForm F G) ?_ ?_ G hK ⟨hP, hL⟩
  · rintro G c m ⟨h1, h2⟩
    exact ⟨fun h => h1 (hasPolyForm_of_shear c m h), fun h => h2 (hasLaurentForm_of_shear c m h)⟩
  · rintro G hK' ⟨h1, h2⟩ hna
    exact H.three_pole_divides F G hK' hF hna h1 h2

end RationalFibre
