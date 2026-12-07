/-
Bridge, part 3: the final patch.  The rational-fibre theorem from exactly two hypotheses, (a) Lemma PR and
(b) Theorem 3P′ of `lean/INTERFACE.md`, with Theorem 1P (u3-leanfull, `isAut_of_poly_in_generator`), Theorem 2L
(u4-moon-2pole, `no_laurent_form`), `shear_descent` and the case split `Bridge/Split.lean`.
-/
import RationalFibre.Bridge.Split

namespace RationalFibre

open Bridge

/-- The two remaining inputs (Prop-valued hypotheses, not axioms). -/
structure GeometricInputsFinal (k : Type*) [Field k] : Prop where
  /-- (a) **Lemma PR**: pole places of `G` over `k(F)` have residue field `k(F)`. -/
  pr : LemmaPRStatement k
  /-- (b) **Theorem 3P′**: poles at `s = 0, 1, ∞` for a generator `s` ⟹ `deg F ∣ deg G`. -/
  threeP : Theorem3PStatement k

variable {k : Type*} [Field k] [IsAlgClosed k] [CharZero k]

/-- (b) alone, with the weak form of (a), gives the single input of the 2-pole patch. -/
theorem GeometricInputsSplit.of_pr_threeP (hPR : LemmaPRWeak k) (h3 : Theorem3PStatement k) :
    GeometricInputsSplit k where
  three_pole_divides F G hK hF _ hP hL := by
    rcases trichotomy hPR hK hF with h | h | ⟨s, hs, h0, h1, hinf⟩
    · exact absurd h hP
    · exact absurd h hL
    · exact h3 F G hK s hs h0 h1 hinf

theorem GeometricInputsFinal.toSplit (H : GeometricInputsFinal k) : GeometricInputsSplit k :=
  GeometricInputsSplit.of_pr_threeP H.pr.weak H.threeP

/-- **Main theorem from (a) and (b).**  A Keller pair `(F, G)` over an algebraically closed field of
characteristic `0` with `F` a field generator is an automorphism. -/
theorem keller_fieldGenerator_isAut_final (H : GeometricInputsFinal k) {F G : Poly2 k}
    (hK : IsKeller F G) (hF : IsFieldGenerator F) : IsAut F G :=
  keller_fieldGenerator_isAut_split H.toSplit hK hF

/-- H4 `three_pole_divides` of `GeometricInputsC` (u3-leanfull MainC) follows from (a) and (b) (its hypothesis
`¬ IsAut F G` becomes contradictory). -/
theorem GeometricInputsFinal.three_pole_divides (H : GeometricInputsFinal k) :
    ∀ F G : Poly2 k, IsKeller F G → IsFieldGenerator F → ¬ IsAut F G →
      3 ≤ poleCount F G → F.totalDegree ∣ G.totalDegree :=
  fun _ _ hK hF hna _ => absurd (keller_fieldGenerator_isAut_final H hK hF) hna

end RationalFibre
