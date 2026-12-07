/-
The last step of the two-pole case (Proposition 5.2 of the paper): a Laurent polynomial
`p(t) / t^n` over any field `M` cannot satisfy `t · d/dt (p/t^n) = c`
with `c ≠ 0` in `M`, when `t` is transcendental over `M`.  In polynomial form:
`t p'(t) - n p(t) = c t^n` is impossible.  Proved from Mathlib alone.
-/
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.RingTheory.Algebraic.Basic
import Mathlib.Tactic

namespace RationalFibre

open Polynomial

/-- The coefficient of `X^n` in `X · p' - n · p` vanishes: the Euler operator `t d/dt - n`
kills `t^n`. -/
lemma coeff_X_mul_derivative_sub (M : Type*) [Field M] (n : ℕ) (p : M[X]) :
    (X * derivative p - (n : M[X]) * p).coeff n = 0 := by
  rw [coeff_sub, ← C_eq_natCast, coeff_C_mul]
  cases n with
  | zero => simp
  | succ k => rw [coeff_X_mul, coeff_derivative]; push_cast; ring

/-- **No logarithm among rational functions.**  Let `t` be transcendental over a field `M`,
`p ∈ M[X]`, `n ∈ ℕ`.  Then `t p'(t) - n p(t) ≠ c t^n` for every nonzero `c ∈ M`.
Equivalently the derivation `t d/dt` of `M(t)` never sends `p(t)/t^n` to a nonzero constant. -/
theorem no_log_primitive {M E : Type*} [Field M] [Field E] [Algebra M E] {t : E}
    (ht : Transcendental M t) (n : ℕ) (p : M[X]) {c : M} (hc : c ≠ 0) :
    aeval t (X * derivative p - (n : M[X]) * p) ≠ algebraMap M E c * t ^ n := by
  intro h
  have hq0 : aeval t (X * derivative p - (n : M[X]) * p - C c * X ^ n) = 0 := by
    rw [map_sub, h, map_mul, aeval_C, map_pow, aeval_X, sub_self]
  have hcoeff : (X * derivative p - (n : M[X]) * p - C c * X ^ n).coeff n = -c := by
    rw [coeff_sub, coeff_X_mul_derivative_sub, coeff_C_mul_X_pow]
    simp
  have hne : X * derivative p - (n : M[X]) * p - C c * X ^ n ≠ 0 := by
    intro h0
    rw [h0, coeff_zero] at hcoeff
    exact hc (neg_eq_zero.mp hcoeff.symm)
  exact ht ⟨_, hne, hq0⟩

end RationalFibre
