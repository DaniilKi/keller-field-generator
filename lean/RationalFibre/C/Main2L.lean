/-
Stage C (two poles): **Theorem 2L** (`claude/a1/u4-moon-2pole/PROOF.md` §0).

`k` algebraically closed of characteristic 0, `(F, G)` a Keller pair.  There is no `t ∈ k(x,y)`, `n ∈ ℕ`,
`p ∈ k(F)[X]` with `1 ≤ n < deg p`, `p(0) ≠ 0` and `G · tⁿ = p(t)`.  (No generation hypothesis `k(F,t) = k(x,y)`.)

Assembly: `exists_vertical_prime` (C/Global.lean, §2), `crit_value_mem_laurent` (C/CVLaurent.lean, §3.5),
`false_of_vertical` (C/Vert2L.lean, §3–5, using Lemma 2L.A `claimA`, C/ClaimA.lean).
-/
import RationalFibre.C.Global
import RationalFibre.C.CVLaurent
import RationalFibre.C.Vert2L

open Polynomial

namespace RationalFibre

variable {k : Type*} [Field k] [IsAlgClosed k] [CharZero k]

/-- **Theorem 2L.** A Keller pair admits no Laurent form `G = p(t)/tⁿ` with poles at both ends. -/
theorem no_laurent_form {F G : Poly2 k} (hK : IsKeller F G) {t : FunField k} {n : ℕ}
    {p : (baseField F)[X]} (hn : 1 ≤ n) (hnd : n < p.natDegree) (hp0 : p.coeff 0 ≠ 0)
    (hG : algebraMap (Poly2 k) (FunField k) G * t ^ n = aeval t p) : False := by
  obtain ⟨H, Cp, c, hC, hCH, hCF, hJ⟩ := exists_vertical_prime hK hn hnd hp0 hG
  have htr := laurent_transcendental hK hn hp0 hG
  have ht0 := laurent_ne_zero hn hp0 hG
  exact false_of_vertical hK ht0 hn hnd hp0 hG hC hCH hCF hJ
    (fun 𝒪 hk hF θ hθ0 hθ => crit_value_mem_laurent hK htr hG hJ 𝒪 hk hF
      (Algebra.IsAlgebraic.isAlgebraic θ) hθ0 hθ)

end RationalFibre
