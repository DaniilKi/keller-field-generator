/-
**Theorem 3P′ in the Bridge interface form** (`Theorem3PStatement`, Bridge/Interface.lean), and the
unconditional rational-fibre theorem.

* `theorem3P_holds : Theorem3PStatement k` for `k` algebraically closed of characteristic `0`:
  `threeP_gen` (ThreeP/Shear.lean) with the transcendence of generators from `B/Generator.lean`
  (`transcendental_generator`, `transcendental_baseField_of_algebraicIndependent`) and
  `algebraicIndependent_of_isKeller` (Primitive.lean).
* `keller_fieldGenerator_isAut`: closes `keller_fieldGenerator_isAut_of_threeP` (Bridge/FinalPR.lean).
Build: `bash claude/a1/u4-moon-3pole/lean/mk_bridge.sh ThreeP/Statement`.
-/
import RationalFibre.Bridge.FinalPR
import RationalFibre.B.Generator
import RationalFibre.ThreeP.Shear

namespace RationalFibre.ThreeP

variable {k : Type*} [Field k] [IsAlgClosed k] [CharZero k]

/-- **Theorem 3P′** (routeP/RESULT.md §2, referee-3P/REPORT.md F1–F5). -/
theorem theorem3P_holds : Theorem3PStatement k := by
  intro F G hK s htop h0 h1 h2
  refine threeP_gen ?_ hK htop h0 h1 h2
  intro F' G' hK' t ht
  exact transcendental_generator (adjoin_generator_eq_top ht)
    (transcendental_baseField_of_algebraicIndependent (algebraicIndependent_of_isKeller hK'))

/-- **The rational-fibre theorem, unconditional.**  A Keller pair `(F, G)` over an algebraically closed field of
characteristic `0` with `F` a field generator is an automorphism. -/
theorem keller_fieldGenerator_isAut {F G : Poly2 k} (hK : IsKeller F G) (hF : IsFieldGenerator F) :
    IsAut F G :=
  keller_fieldGenerator_isAut_of_threeP theorem3P_holds hK hF

end RationalFibre.ThreeP
