/-
The checked reduction.

`GeometricInputs` lists, as concrete propositions about `ℂ[x,y]`, the four geometric step
lemmas of the proof that are NOT formalised.  `keller_fieldGenerator_isAut` proves inside Lean
that they imply the theorem:

  a Keller pair `(F, G)` over `ℂ` whose first coordinate `F` is a field generator
  (= has generic fibre of genus 0) is a polynomial automorphism.

The logical assembly (case split on the number `s` of poles, the algebraic last step of the
two-pole case, and the whole shear descent for `s ≥ 3`) is proved here from Mathlib.
-/
import RationalFibre.Triangular
import RationalFibre.TopForm
import RationalFibre.DegreeOne
import RationalFibre.TwoPole
import Mathlib.Basic.Complex.Basic

open MvPolynomial

namespace RationalFibre

/-! ### The shear descent, for any field of characteristic zero -/

/-- **Shear descent (step B8; paper Proposition 6.6).**  Fix `F` over a field of characteristic
zero and a property `S` of second coordinates that is invariant under the shears
`G ↦ G - c F^k`.  Suppose that every Keller mate `G` of `F` with property `S` which is not an
automorphism satisfies `deg F ∣ deg G`.  Then every Keller mate of `F` with property `S` is an
automorphism.

Proof: induction on `deg G`.  If `(F, G)` were not an automorphism then `deg G = k deg F`;
if `deg F + deg G ≤ 2` the pair is affine, hence an automorphism; otherwise the leading forms
satisfy `G_top = c F_top^k`, and `G - c F^k` is a Keller mate of smaller degree, still with
property `S` and still not an automorphism. -/
theorem shear_descent {K : Type*} [Field K] [CharZero K] (F : Poly2 K) (S : Poly2 K → Prop)
    (hS : ∀ (G : Poly2 K) (c : K) (k : ℕ), S G → S (G - C c * F ^ k))
    (hdiv : ∀ G : Poly2 K, IsKeller F G → S G → ¬ IsAut F G → F.totalDegree ∣ G.totalDegree) :
    ∀ G : Poly2 K, IsKeller F G → S G → IsAut F G := by
  have key : ∀ n : ℕ, ∀ G : Poly2 K, G.totalDegree = n → IsKeller F G → S G → IsAut F G := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro G hn hK hSG
      by_contra hna
      obtain ⟨k, hk⟩ := hdiv G hK hSG hna
      by_cases hbig : 2 < F.totalDegree + G.totalDegree
      · obtain ⟨c, hc⟩ := exists_shear_lowering_degree hK (k := k) (by rw [hk, mul_comm]) hbig
        have hK' : IsKeller F (G - C c * F ^ k) := (isKeller_sub_C_mul_pow_iff F G c k).mpr hK
        have hlt : (G - C c * F ^ k).totalDegree < n := by rw [← hn]; exact hc
        have haut := ih _ hlt (G - C c * F ^ k) rfl hK' (hS G c k hSG)
        exact hna ((isAut_sub_C_mul_pow_iff F G c k).mp haut)
      · have hFpos := totalDegree_pos_left_of_isKeller hK
        have hGpos := totalDegree_pos_right_of_isKeller hK
        exact hna (isAut_of_totalDegree_le_one hK (by omega) (by omega))
  intro G hK hSG
  exact key _ G rfl hK hSG

/-! ### The imported geometric step lemmas -/

/-- **The trust boundary.**  Four propositions about polynomials over `ℂ`.  Each is a step
lemma of the informal proof (`claude/papers/rational-fibre/SOURCE.md`; rebuild
`claude/a1/u1-ratfibre/RESULT.md`, steps B1–B8).  None is proved in Lean.  Every notion that
occurs is defined concretely in this library: `IsKeller`, `IsAut`, `IsFieldGenerator`,
`poleCount`, `baseField`.

Reading guide: `IsFieldGenerator F` stands for "the generic fibre of `F` has genus 0";
`poleCount F G` is the number `s` of poles of `G` on the regular projective model `X_η` of the
generic fibre of `F` over `ℂ(F)`. -/
structure GeometricInputs : Prop where
  /-- **`s ≥ 1`.**  `G` is transcendental over `ℂ(F)` (a Keller pair is algebraically
  independent; that part is proved in Lean, `algebraicIndependent_of_isKeller`), and a
  non-constant function on a regular projective curve has at least one and only finitely many
  poles.  Source: standard valuation theory of function fields in one variable
  (e.g. Stichtenoth, *Algebraic Function Fields and Codes*, Cor. 1.1.20 and Prop. 1.3.3).
  Encodes: "s ≥ 1" in the proof of Theorem 1.
  Weaker than the theorem: it says nothing about invertibility.
  **Audit item A3:** because `poleCount` is a `Set.ncard`, `poleCount F G ≠ 0` also asserts that
  the pole set is finite (it is `0` for an infinite set); this is true and standard. -/
  pole_exists : ∀ F G : Poly2 ℂ, IsKeller F G → poleCount F G ≠ 0
  /-- **One pole (paper Proposition 4.1; rebuild B1–B3).**  If `s = 1` the pair is an
  automorphism.  Informal proof: Chau's theorem that no component of the non-proper set is a
  vertical line gives the pole section (Lemma 3.1); flatness, Stein factorisation and
  `p_a = 0` give that every fibre of the completed pencil is `ℙ¹` (Lemma 3.2); cohomology and
  base change give `W ≅ 𝔸²`; constant units of `ℂ[x,y]` give `W = 𝔸²`.  External inputs:
  Zariski's main theorem (Stacks 05K0), Hartshorne III.9.7, III.9.9, III.11.3, III.12.9,
  Chau 1999 Thm 4.4 / 2004 Thm 1.  Alternative: Razar 1979, see `oneOfRazar` below.
  This is the theorem restricted to `s = 1`: a special case of the conclusion, and the only
  field of this structure whose conclusion is `IsAut`.  It is strictly weaker than the theorem
  because nothing is claimed for `s ≥ 2`, which is where the open case (two poles, left open
  in Chau's arXiv v3) and the new argument (three or more poles) lie.
  **Audit item A1:** `poleCount` counts closed points of the generic fibre, not geometric points;
  the two agree only after Lemma 3.1(ii) (every pole place is `ℂ(F)`-rational).  So this field
  also covers "one closed point of degree `> 1`", which the paper treats in Sections 5-6, not in
  Proposition 4.1: it equals Proposition 4.1 plus Lemma 3.1(ii). -/
  one_pole : ∀ F G : Poly2 ℂ, IsKeller F G → IsFieldGenerator F → poleCount F G = 1 → IsAut F G
  /-- **Two poles: paper Lemma 5.1 and the first half of Proposition 5.2** (rebuild B4 in the
  elementary form of `claude/reviews/u2-ratfibre-twopole/REPORT.md`, Section 3, steps 1–4).
  If `s = 2` there is `t ∈ ℂ(x,y)`, transcendental over `ℂ(F)`, with `ℂ(x,y) = ℂ(F)(t)` and
  with the two poles of `G` at `t = 0, ∞`, so that `G = p(t) / tⁿ` with `p ∈ ℂ(F)[T]`; and the
  function `h` defined by `dF ∧ dt / t = h · dx ∧ dy` has no zero or pole along any curve of
  the plane (Lemma 5.1), hence is a unit of `ℂ[x,y]`, hence a constant; this gives
  `t · ∂G/∂t = J(F,G) / h = c`, a nonzero constant, i.e. `t p'(t) - n p(t) = c tⁿ`.
  (The paper gives `c ∈ ℂ^*`; only `c ∈ ℂ(F)`, `c ≠ 0` is assumed here, which is weaker.)
  The relation `G tⁿ = p(t)` is recorded for faithfulness and is not used by the Lean proof.
  Informal proof: pole sections (Lemma 3.1, which rests on Chau's theorem that no component
  of the non-proper set is a vertical line), the divisor of `t` on the normal surface `Z`,
  smoothness of the fibres `F = c`, and constant units of `ℂ[x,y]`.  External inputs:
  Zariski's main theorem (Stacks 05K0), Chau 1999 Thm 4.4 / 2004 Thm 1.
  The conclusion is contradictory (Lean proves this: `no_log_primitive`), so this field is
  logically equivalent to "`s ≠ 2`", which is Proposition 5.2 itself; what Lean adds is the
  check of its last step.  It is weaker than the theorem: it says nothing about `s = 1` or
  `s ≥ 3`.
  **Audit item A4:** since the conclusion is refutable inside Lean, this field is logically
  EXACTLY `poleCount F G ≠ 2` (given Keller and field generator); any proof of that discharges it.
  The Lemma 5.1 shape of the conclusion (`t` transcendental, `c ≠ 0`, the relation `G tⁿ = p(t)`)
  is a reading guide, not something the kernel checks.
  **Audit item A1:** `poleCount` counts closed points, not geometric points (they agree only
  after Lemma 3.1(ii)), so the case `s = 2` here also includes one closed point of degree 2,
  which the paper treats in Sections 5-6. -/
  two_pole_log_form : ∀ F G : Poly2 ℂ, IsKeller F G → IsFieldGenerator F → poleCount F G = 2 →
    ∃ (t : FunField ℂ) (n : ℕ) (p : Polynomial (baseField F)) (c : baseField F),
      Transcendental (baseField F) t ∧ c ≠ 0 ∧
      algebraMap (Poly2 ℂ) (FunField ℂ) G * t ^ n = Polynomial.aeval t p ∧
      Polynomial.aeval t
          (Polynomial.X * Polynomial.derivative p - (n : Polynomial (baseField F)) * p)
        = algebraMap (baseField F) (FunField ℂ) c * t ^ n
  /-- **Three or more poles: integrality of the degree ratio (paper Proposition 6.4; rebuild
  B5–B7).**  If `s ≥ 3` (and the pair is not an automorphism) then `deg F ∣ deg G`.
  Informal proof: three pole sections give a coordinate `t` with poles at `0, 1, ∞`
  (Lemma 6.1); finite critical values of `G` on the fibres lie in the non-proper set
  (Lemma 6.2); by Chau's theorem (Ann. Polon. Math. 84 (2004), Thm 1, ratio (1.4), with
  Chau 1999 Thm 4.4 and Jelonek's theorem that the non-proper set is a curve) they have
  size `|u|^β`, `β = deg G / deg F`; the separation lemma (Lemma 6.3, a topological argument
  on the Riemann sphere) forces `β` to equal the integer `deg_u` of numerator minus
  denominator.  The paper proves this without the assumption `¬ IsAut F G`; the weaker form
  is enough.
  Weaker than the theorem: the conclusion is a divisibility of degrees, which holds for many
  automorphisms and non-automorphisms alike; the contradiction is produced only by the
  descent `shear_descent`, which is proved in Lean.
  **Audit item A1:** `poleCount` counts closed points, not geometric points (they agree only
  after Lemma 3.1(ii)), so `3 ≤ poleCount` also covers a single closed point of degree `≥ 3` or
  other mixtures, which the paper treats in Sections 5-6, not in Proposition 6.4. -/
  three_pole_divides : ∀ F G : Poly2 ℂ, IsKeller F G → IsFieldGenerator F → ¬ IsAut F G →
    3 ≤ poleCount F G → F.totalDegree ∣ G.totalDegree

/-! ### The assembly -/

/-- **Two poles are impossible** (paper Proposition 5.2), from the imported log-form. -/
theorem poleCount_ne_two (H : GeometricInputs) {F G : Poly2 ℂ} (hK : IsKeller F G)
    (hF : IsFieldGenerator F) : poleCount F G ≠ 2 := by
  intro h2
  obtain ⟨t, n, p, c, ht, hc, -, hlog⟩ := H.two_pole_log_form F G hK hF h2
  exact no_log_primitive ht n p hc hlog

/-- **Three or more poles force automorphy** (paper Proposition 6.6 in contrapositive form),
from the imported divisibility and the Lean-proved shear descent. -/
theorem isAut_of_three_le_poleCount (H : GeometricInputs) {F G : Poly2 ℂ} (hK : IsKeller F G)
    (hF : IsFieldGenerator F) (hs : 3 ≤ poleCount F G) : IsAut F G := by
  refine shear_descent F (fun G => 3 ≤ poleCount F G) ?_ ?_ G hK hs
  · intro G c k hG
    show 3 ≤ poleCount F (G - C c * F ^ k)
    rw [poleCount_sub_C_mul_pow]
    exact hG
  · intro G hK' hs' hna
    exact H.three_pole_divides F G hK' hF hna hs'

/-- **Main theorem (checked reduction).**  Assume the four geometric step lemmas
`GeometricInputs`.  Let `(F, G)` be a Keller pair over `ℂ` such that `F` is a field generator
(the generic fibre of `F` has genus 0).  Then `(F, G)` is a polynomial automorphism of the
plane: `ℂ[F, G] = ℂ[x, y]`. -/
theorem keller_fieldGenerator_isAut (H : GeometricInputs) {F G : Poly2 ℂ} (hK : IsKeller F G)
    (hF : IsFieldGenerator F) : IsAut F G := by
  have h0 := H.pole_exists F G hK
  have h2 := poleCount_ne_two H hK hF
  rcases Nat.lt_or_ge (poleCount F G) 3 with hlt | hge
  · exact H.one_pole F G hK hF (by omega)
  · exact isAut_of_three_le_poleCount H hK hF hge

/-- Surjectivity form of the conclusion: `x` and `y` are polynomials in `F` and `G`. -/
theorem keller_fieldGenerator_inverse (H : GeometricInputs) {F G : Poly2 ℂ} (hK : IsKeller F G)
    (hF : IsFieldGenerator F) :
    ∃ P Q : Poly2 ℂ, aeval ![F, G] P = X 0 ∧ aeval ![F, G] Q = X 1 := by
  have h := (keller_fieldGenerator_isAut H hK hF).2
  obtain ⟨P, hP⟩ := h (X 0)
  obtain ⟨Q, hQ⟩ := h (X 1)
  exact ⟨P, Q, hP, hQ⟩

/-! ### An alternative source for the one-pole input -/

/-- The one-pole input can be replaced by two statements with a concrete intermediate notion
(all fibres of `F` irreducible):

* `hirr` (paper Lemma 3.2 for `s = 1`; rebuild B1–B3): if `s = 1` then `F - c` is irreducible
  for every `c ∈ ℂ`;
* `hrazar` (Razar, Israel J. Math. 32 (1979); reproved by Heitmann 1990, Lê–Weber 1994;
  cf. Neumann–Norbury 1998 "rational polynomials with irreducible fibres are coordinates"):
  a Keller pair whose first coordinate has rational generic fibre and all fibres irreducible is
  an automorphism.  (Razar's paper is not in the local library; the statement is taken as
  quoted in Chau's arXiv:0804.3172v3 and in the paper's Remark after Proposition 4.1.) -/
theorem GeometricInputs.oneOfRazar
    (hirr : ∀ F G : Poly2 ℂ, IsKeller F G → IsFieldGenerator F → poleCount F G = 1 →
      ∀ c : ℂ, Irreducible (F - C c))
    (hrazar : ∀ F G : Poly2 ℂ, IsKeller F G → IsFieldGenerator F →
      (∀ c : ℂ, Irreducible (F - C c)) → IsAut F G) :
    ∀ F G : Poly2 ℂ, IsKeller F G → IsFieldGenerator F → poleCount F G = 1 → IsAut F G :=
  fun F G hK hF h1 => hrazar F G hK hF (hirr F G hK hF h1)

end RationalFibre
