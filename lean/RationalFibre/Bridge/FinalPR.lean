/-
Bridge, part 4: Lemma PR is proved in Lean (`RationalFibre.PR.lemmaPRStatement_holds`, PR worker), so the only
remaining hypothesis of the rational-fibre theorem is (b) Theorem 3P′.
-/
import RationalFibre.Bridge.Final
import RationalFibre.PR.Statement

namespace RationalFibre

variable {k : Type*} [Field k] [IsAlgClosed k] [CharZero k]

/-- (a) and (b) from (b) alone. -/
theorem GeometricInputsFinal.of_threeP (h3 : Theorem3PStatement k) : GeometricInputsFinal k :=
  ⟨PR.lemmaPRStatement_holds, h3⟩

/-- **Main theorem, one hypothesis left: Theorem 3P′.**  A Keller pair `(F, G)` over an algebraically closed
field of characteristic `0` with `F` a field generator is an automorphism, provided Theorem 3P′ holds over `k`. -/
theorem keller_fieldGenerator_isAut_of_threeP (h3 : Theorem3PStatement k) {F G : Poly2 k}
    (hK : IsKeller F G) (hF : IsFieldGenerator F) : IsAut F G :=
  keller_fieldGenerator_isAut_final (GeometricInputsFinal.of_threeP h3) hK hF

/-- Exhaustiveness of the pole cases with Lemma PR discharged. -/
theorem three_le_poleCount_of_not_forms' {F G : Poly2 k} (hK : IsKeller F G) (hF : IsFieldGenerator F)
    (hP : ¬ HasPolyForm F G) (hL : ¬ HasLaurentForm F G) : 3 ≤ poleCount F G :=
  Bridge.three_le_poleCount_of_not_forms PR.lemmaPRWeak_holds hK hF hP hL

end RationalFibre
