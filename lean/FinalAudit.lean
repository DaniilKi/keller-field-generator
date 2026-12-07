/- Referee audit (u4-moon-3pole-final-rebuild), compiled against the fresh build/ only. -/
import RationalFibre.ThreeP.Statement

open MvPolynomial

-- full signature of the final theorem
#check @RationalFibre.ThreeP.keller_fieldGenerator_isAut

-- axioms
#print axioms RationalFibre.ThreeP.keller_fieldGenerator_isAut
#print axioms RationalFibre.ThreeP.theorem3P_holds
#print axioms RationalFibre.keller_fieldGenerator_isAut_of_threeP
#print axioms RationalFibre.PR.lemmaPRStatement_holds
#print axioms RationalFibre.isAut_of_poly_in_generator
#print axioms RationalFibre.no_laurent_form
#print axioms RationalFibre.keller_fieldGenerator_isAut_split
#print axioms RationalFibre.shear_descent

-- the project definitions, as stored
#print RationalFibre.Poly2
#print RationalFibre.FunField
#print RationalFibre.jac
#print RationalFibre.IsKeller
#print RationalFibre.polyMap
#print RationalFibre.IsAut
#print RationalFibre.IsFieldGenerator
#check @RationalFibre.keller_fieldGenerator_isAut_of_threeP
#check @RationalFibre.ThreeP.theorem3P_holds

namespace RefereeFinal

-- each project predicate equals its Mathlib unfolding, by Iff.rfl
example {k : Type*} [Field k] (F G : MvPolynomial (Fin 2) k) :
    RationalFibre.IsKeller F G ↔ IsUnit (pderiv 0 F * pderiv 1 G - pderiv 1 F * pderiv 0 G) := Iff.rfl
example {k : Type*} [Field k] (F G : MvPolynomial (Fin 2) k) :
    RationalFibre.IsAut F G ↔
      Function.Bijective (aeval ![F, G] : MvPolynomial (Fin 2) k →ₐ[k] MvPolynomial (Fin 2) k) := Iff.rfl
example {k : Type*} [Field k] (F : MvPolynomial (Fin 2) k) :
    RationalFibre.IsFieldGenerator F ↔
      ∃ t : FractionRing (MvPolynomial (Fin 2) k),
        IntermediateField.adjoin k
          {algebraMap (MvPolynomial (Fin 2) k) (FractionRing (MvPolynomial (Fin 2) k)) F, t} = ⊤ := Iff.rfl

/-- The final theorem restated in Mathlib terms only; proved by `exact` from the project theorem. -/
theorem final_unfolded {k : Type*} [Field k] [IsAlgClosed k] [CharZero k]
    (F G : MvPolynomial (Fin 2) k)
    (hK : IsUnit (pderiv 0 F * pderiv 1 G - pderiv 1 F * pderiv 0 G))
    (hF : ∃ t : FractionRing (MvPolynomial (Fin 2) k),
        IntermediateField.adjoin k
          {algebraMap (MvPolynomial (Fin 2) k) (FractionRing (MvPolynomial (Fin 2) k)) F, t} = ⊤) :
    Function.Bijective (aeval ![F, G] : MvPolynomial (Fin 2) k →ₐ[k] MvPolynomial (Fin 2) k) := by
  exact RationalFibre.ThreeP.keller_fieldGenerator_isAut hK hF

#check @final_unfolded
#print axioms final_unfolded

-- non-vacuity: the hypotheses are met over an explicit algebraically closed field of char 0
example : RationalFibre.IsAut (X 0 : MvPolynomial (Fin 2) (AlgebraicClosure ℚ)) (X 1) :=
  RationalFibre.ThreeP.keller_fieldGenerator_isAut RationalFibre.isKeller_X_X RationalFibre.isFieldGenerator_X0

end RefereeFinal
