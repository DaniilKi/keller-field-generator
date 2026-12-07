/-
Lemma PP of `claude/a1/u4-moon-3pole/routeP/RESULT.md` §1 (path to a pole place) for polynomials,
from L2 (`Path/L2.lean`), L3 (`Path/L3.lean`) and the sequence form `lemmaPP_seq`
(`Path/PPSeq.lean`), in the style of `kalg` (`Path/KAlg.lean`).

Chart data `m ≥ 1`, `K`, `c`; `ψ = chartPsi m c K = Σ_{i<K} c_i x^{1−i/m} + Z x^{1−K/m}`,
`ψ_α = pathPsi m c K α`, `α ∈ [0, α_E]`, `α_E = K/m`.  `A_P(α) = ordPath m c K α P`,
`p_{P,α} = lcPath m c K α P`, `Λ(α) = A_P(α) + A_Q(α) + α − 2`.
Hypotheses (F = P, G = Q): `J(P,Q) = j₀ ≠ 0`; `P(x,ψ)` has no `x^e` with `e > 0` and a nonconstant
`x^0`-coefficient (F ∈ V, F̄ transcendental); `Q(x,ψ)` has positive top exponent `g/m` (G ∉ V).

`x* := 2 − (g/m)(deg P + deg Q)/deg Q` (`ppXStar`), the formula `x* = 2 − (g/m)(1 + 1/β)` of routeP.
Lemma PP then says: `0 ≤ x* < α_E`; `Λ > 0` on `[0, x*)`; `A_Q · deg P = A_P · deg Q` on
`[0, x*]`; on `[x*, α_E]`, `Λ = 0` and `A_Q = g/m`; on `(x*, α_E]`, `deg p_{P,α} = 1`.
All statements are for every rational `α` in the range (not only for grid points): for each `α`
a grid `β_i = i/(mN)` of `L2_grid` through `α` is chosen, and the formula for `x*` shows that the
first zero of `Λ` on every such grid is the same point `x*`.
-/
import RationalFibre.Path.KAlg
import RationalFibre.Path.PPSeq

open Polynomial

namespace RationalFibre
namespace Path

variable {k : Type*} [Field k]

/-- `x* = 2 − (g/m)(deg P + deg Q)/deg Q`, with `g/m = deg_x Q(x,ψ)` (routeP §1:
`x* = 2 − (g/m)(1 + 1/β)`, `β = deg Q/deg P`). -/
noncomputable def ppXStar (m : ℕ) (c : ℕ → k) (K : ℕ) (P Q : Poly2 k) : ℚ :=
  2 - degX (evPath (chartPsi m c K) Q) * ((P.totalDegree : ℚ) + Q.totalDegree) / Q.totalDegree

/-- Lemma PP on one grid `β_i = i/(mN)` of `L2_grid` (`N` a common denominator of the crossing
points of `P` and `Q`): `K ≥ 1`, and the conclusions of `lemmaPP_seq` read off for `P`, `Q`. -/
theorem pp_grid [CharZero k] {P Q : Poly2 k} {j₀ : k} (hj₀ : j₀ ≠ 0)
    (hJ : jac P Q = MvPolynomial.C j₀) {m : ℕ} (hm : 1 ≤ m) (K : ℕ) (c : ℕ → k)
    (hP : ∀ e : ℚ, 0 < e → (evPath (chartPsi m c K) P).coeff e = 0)
    (hp : ∀ a : k, (evPath (chartPsi m c K) P).coeff 0 ≠ Polynomial.C a)
    (hQ : 0 < degX (evPath (chartPsi m c K) Q))
    {N : ℕ} (hN : 0 < N)
    (hdenP : ∀ k0 < K, ∀ x ∈ crossings (piB m c k0) P, ∃ z : ℤ, x * N = z)
    (hdenQ : ∀ k0 < K, ∀ x ∈ crossings (piB m c k0) Q, ∃ z : ℤ, x * N = z) :
    0 < K ∧ ∃ s < K * N,
      (∀ i < s, 0 < ordPath m c K ((i : ℚ) / (m * N)) P + ordPath m c K ((i : ℚ) / (m * N)) Q +
          (i : ℚ) / (m * N) - 2) ∧
      (∀ i ≤ s, ordPath m c K ((i : ℚ) / (m * N)) Q * P.totalDegree =
          ordPath m c K ((i : ℚ) / (m * N)) P * Q.totalDegree) ∧
      (∀ i, s ≤ i → i ≤ K * N →
          ordPath m c K ((i : ℚ) / (m * N)) P + ordPath m c K ((i : ℚ) / (m * N)) Q +
            (i : ℚ) / (m * N) - 2 = 0 ∧
          ordPath m c K ((i : ℚ) / (m * N)) Q = degX (evPath (chartPsi m c K) Q)) ∧
      (∀ i, s < i → i ≤ K * N → (lcPath m c K ((i : ℚ) / (m * N)) P).natDegree = 1) ∧
      (s : ℚ) / (m * N) * Q.totalDegree =
        2 * Q.totalDegree -
          degX (evPath (chartPsi m c K) Q) * ((P.totalDegree : ℚ) + Q.totalDegree) ∧
      (s : ℚ) / (m * N) = ppXStar m c K P Q := by
  classical
  have hm0 : 0 < m := hm
  set p := (evPath (chartPsi m c K) P).coeff 0 with hpdef
  have hpdeg : 0 < p.natDegree := by
    rw [Nat.pos_iff_ne_zero]
    intro h
    obtain ⟨a, ha⟩ := Polynomial.natDegree_eq_zero.mp h
    exact hp a ha.symm
  have hp0 : p ≠ 0 := fun h => hp 0 (by rw [h, map_zero])
  have hKP : IsKeller P Q := (isKeller_iff P Q).mpr ⟨j₀, hj₀, hJ⟩
  have hPpos : 0 < P.totalDegree := totalDegree_pos_left_of_isKeller hKP
  have hpsiE := pathPsi_end hm0 c K
  have hendP : ordPath m c K ((K : ℚ) / m) P = 0 := by
    rw [ordPath, hpsiE]; exact degX_eq_of hP hp0
  have hlcP : lcPath m c K ((K : ℚ) / m) P = p := by
    rw [lcPath, lcX, hpsiE, degX_eq_of hP hp0]
  have hendQ : ordPath m c K ((K : ℚ) / m) Q = degX (evPath (chartPsi m c K) Q) := by
    rw [ordPath, hpsiE]
  -- `K ≥ 1` (L2(i): `A_P(0) = deg P > 0`)
  have hK : 0 < K := by
    rcases Nat.eq_zero_or_pos K with h | h
    · exfalso
      have h1 := hendP
      rw [h, Nat.cast_zero, zero_div, ordPath_zero] at h1
      have h2 : (0 : ℚ) < P.totalDegree := by exact_mod_cast hPpos
      linarith
    · exact h
  refine ⟨hK, ?_⟩
  have hr1 : 1 ≤ K * N := Nat.mul_pos hK hN
  have hmN : (0 : ℚ) < m * N := by positivity
  have hβr : ((K * N : ℕ) : ℚ) / (m * N) = (K : ℚ) / m := by
    rw [div_eq_div_iff hmN.ne' (by positivity)]
    push_cast
    ring
  have hnz : ∀ α : ℚ, evPath (pathPsi m c K α) P ≠ 0 ∧ evPath (pathPsi m c K α) Q ≠ 0 :=
    fun α => ⟨(lemmaL3 hj₀ hJ (dZ_pathPsi m c K α)).1, (lemmaL3 hj₀ hJ (dZ_pathPsi m c K α)).2.1⟩
  have hstepP := fun (i : ℕ) (hi : i < K * N) => L2_grid hm0 c K P hN hdenP hi (hnz _).1
  have hstepQ := fun (i : ℕ) (hi : i < K * N) => L2_grid hm0 c K Q hN hdenQ hi (hnz _).2
  obtain ⟨s, hsr, hbefore, _, hratio, htailab, htail, hform⟩ :=
    lemmaPP_seq (K * N) hr1 (fun i => (i : ℚ) / (m * N))
    (fun i => ordPath m c K ((i : ℚ) / (m * N)) P)
    (fun i => ordPath m c K ((i : ℚ) / (m * N)) Q)
    (fun i => -((lcPath m c K (((i + 1 : ℕ) : ℚ) / (m * N)) P).natDegree : ℚ))
    (fun i => -((lcPath m c K (((i + 1 : ℕ) : ℚ) / (m * N)) Q).natDegree : ℚ))
    (by
      intro i _
      apply div_lt_div_of_pos_right _ hmN
      exact_mod_cast Nat.lt_succ_self i)
    (by
      intro i hi
      obtain ⟨h1, h2⟩ := hstepP i hi
      show _ = _ + _ * _
      rw [h1, h2]; ring)
    (by
      intro i hi
      obtain ⟨h1, h2⟩ := hstepQ i hi
      show _ = _ + _ * _
      rw [h1, h2]; ring)
    (by
      intro i hi
      obtain ⟨_, h2⟩ := hstepP (i + 1) hi
      show -(_ : ℚ) ≤ -(_ : ℚ)
      rw [neg_le_neg_iff, ← h2]
      exact_mod_cast rootMultiplicity_le_natDegree' _ _)
    (by
      show -(_ : ℚ) < 0
      rw [Nat.sub_add_cancel hr1, hβr, hlcP, neg_lt_zero]
      exact_mod_cast hpdeg)
    (fun i _ => ⟨-((lcPath m c K (((i + 1 : ℕ) : ℚ) / (m * N)) P).natDegree : ℤ),
      by push_cast; ring⟩)
    (by
      intro i hi
      obtain ⟨_, h2⟩ := hstepQ (i + 1) hi
      show -(_ : ℚ) ≤ -(_ : ℚ)
      rw [neg_le_neg_iff, ← h2]
      exact_mod_cast rootMultiplicity_le_natDegree' _ _)
    (neg_nonpos.mpr (Nat.cast_nonneg _))
    (by show ordPath m c K _ P = 0; rw [hβr]; exact hendP)
    (by show 0 < ordPath m c K _ Q; rw [hβr, hendQ]; exact hQ)
    (fun i _ => (L3_path hj₀ hJ m c K ((i : ℚ) / (m * N)) 0).1)
    (by
      intro i hi hpos
      have h := (L3_path hj₀ hJ m c K ((i : ℚ) / (m * N)) (cstar c N i)).2.1 hpos
      rw [(hstepP i hi).2, (hstepQ i hi).2] at h
      exact h)
    (by
      intro i hi hzero
      have h := (L3_path hj₀ hJ m c K ((i : ℚ) / (m * N)) (cstar c N i)).2.2 hzero
      rw [(hstepP i hi).2, (hstepQ i hi).2] at h
      exact h)
  have hA0 : ordPath m c K (((0 : ℕ) : ℚ) / (m * N)) P = P.totalDegree := by
    rw [Nat.cast_zero, zero_div, ordPath_zero]
  have hB0 : ordPath m c K (((0 : ℕ) : ℚ) / (m * N)) Q = Q.totalDegree := by
    rw [Nat.cast_zero, zero_div, ordPath_zero]
  have hBr : ordPath m c K (((K * N : ℕ) : ℚ) / (m * N)) Q = degX (evPath (chartPsi m c K) Q) := by
    rw [hβr, hendQ]
  have hform' : (s : ℚ) / (m * N) * Q.totalDegree =
      2 * Q.totalDegree -
        degX (evPath (chartPsi m c K) Q) * ((P.totalDegree : ℚ) + Q.totalDegree) := by
    have h : (s : ℚ) / (m * N) * ordPath m c K (((0 : ℕ) : ℚ) / (m * N)) Q =
        2 * ordPath m c K (((0 : ℕ) : ℚ) / (m * N)) Q -
          ordPath m c K (((K * N : ℕ) : ℚ) / (m * N)) Q *
            (ordPath m c K (((0 : ℕ) : ℚ) / (m * N)) P +
              ordPath m c K (((0 : ℕ) : ℚ) / (m * N)) Q) := hform
    rw [hA0, hB0, hBr] at h
    exact h
  have hdQ : (0 : ℚ) < Q.totalDegree := by exact_mod_cast totalDegree_pos_right_of_isKeller hKP
  refine ⟨s, hsr, hbefore, ?_, ?_, ?_, hform', ?_⟩
  · intro i hi
    have h : ordPath m c K ((i : ℚ) / (m * N)) P * ordPath m c K (((0 : ℕ) : ℚ) / (m * N)) Q =
        ordPath m c K ((i : ℚ) / (m * N)) Q * ordPath m c K (((0 : ℕ) : ℚ) / (m * N)) P :=
      hratio i hi
    rw [hA0, hB0] at h
    linarith
  · intro i h1 h2
    have h3 : ordPath m c K ((i : ℚ) / (m * N)) Q =
        ordPath m c K (((K * N : ℕ) : ℚ) / (m * N)) Q := (htail i h1 h2).2
    exact ⟨(htail i h1 h2).1, by rw [h3, hBr]⟩
  · intro i h1 h2
    obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
    have h : -((lcPath m c K (((j + 1 : ℕ) : ℚ) / (m * N)) P).natDegree : ℚ) = -1 :=
      (htailab j (by omega) (by omega)).2
    have h' : ((lcPath m c K (((j + 1 : ℕ) : ℚ) / (m * N)) P).natDegree : ℚ) = 1 := by
      linarith
    exact_mod_cast h'
  · rw [ppXStar]
    apply mul_right_cancel₀ hdQ.ne'
    rw [hform', sub_mul, div_mul_cancel₀ _ hdQ.ne']

/-- Every `α ∈ [0, K/m]` lies on a grid `i/(mN)` whose `N` is a common denominator of the crossing
points of `P` and `Q` (the hypotheses of `L2_grid`). -/
lemma exists_grid_through {m : ℕ} (hm : 0 < m) (c : ℕ → k) (K : ℕ) (P Q : Poly2 k) {α : ℚ}
    (h0 : 0 ≤ α) (h1 : α ≤ (K : ℚ) / m) :
    ∃ N : ℕ, 0 < N ∧ (∀ k0 < K, ∀ x ∈ crossings (piB m c k0) P, ∃ z : ℤ, x * N = z) ∧
      (∀ k0 < K, ∀ x ∈ crossings (piB m c k0) Q, ∃ z : ℤ, x * N = z) ∧
      ∃ i : ℕ, i ≤ K * N ∧ α = (i : ℚ) / (m * N) := by
  classical
  obtain ⟨N, hN, hden⟩ := exists_common_den (insert (α * m) ((Finset.range K).biUnion fun k0 =>
    crossings (piB m c k0) P ∪ crossings (piB m c k0) Q))
  refine ⟨N, hN,
    fun k0 hk0 x hx => hden x (Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr
      ⟨k0, Finset.mem_range.mpr hk0, Finset.mem_union_left _ hx⟩)),
    fun k0 hk0 x hx => hden x (Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr
      ⟨k0, Finset.mem_range.mpr hk0, Finset.mem_union_right _ hx⟩)), ?_⟩
  obtain ⟨z, hz⟩ := hden (α * m) (Finset.mem_insert_self _ _)
  have hmq : (0 : ℚ) < m := by exact_mod_cast hm
  have hNq : (0 : ℚ) < N := by exact_mod_cast hN
  have hz0 : 0 ≤ z := by
    have : (0 : ℚ) ≤ z := by rw [← hz]; positivity
    exact_mod_cast this
  have hαm : α * m ≤ K := (le_div_iff₀ hmq).mp h1
  have hzK : (z : ℚ) ≤ ((K * N : ℕ) : ℚ) := by
    rw [← hz]
    push_cast
    exact mul_le_mul_of_nonneg_right hαm hNq.le
  have hzK' : z ≤ ((K * N : ℕ) : ℤ) := by exact_mod_cast hzK
  have hcast : ((z.toNat : ℕ) : ℚ) = (z : ℚ) := by
    exact_mod_cast Int.toNat_of_nonneg hz0
  refine ⟨z.toNat, by omega, ?_⟩
  rw [hcast, ← hz, eq_div_iff (by positivity : (m : ℚ) * N ≠ 0)]
  ring

/-- `β_{KN} = α_E` on the grid `i/(mN)`. -/
lemma grid_end {m N : ℕ} (hm : 0 < m) (hN : 0 < N) (K : ℕ) :
    ((K * N : ℕ) : ℚ) / (m * N) = (K : ℚ) / m := by
  rw [div_eq_div_iff (by positivity) (by positivity)]
  push_cast
  ring

/-- **Lemma PP** (routeP/RESULT.md §1), polynomial form.  [char 0] `J(P,Q) = j₀ ≠ 0`; chart
`ψ = chartPsi m c K`, `α_E = K/m`; `P(x,ψ)` has no `x^e` with `e > 0` and its `x^0`-coefficient is not
constant; `Q(x,ψ)` has top `x`-exponent `g/m := degX (evPath ψ Q) > 0`.  With
`x* = ppXStar m c K P Q = 2 − (g/m)(deg P + deg Q)/deg Q`:

1. `0 ≤ x* < α_E`;
2. `Λ(α) > 0` for `0 ≤ α < x*` (`x*` is the first zero of `Λ`);
3. `A_Q(α) · deg P = A_P(α) · deg Q` for `0 ≤ α ≤ x*` (ratio `A_G = β A_F`);
4. `Λ(α) = 0` and `A_Q(α) = g/m` for `x* ≤ α ≤ α_E`;
5. `deg p_{P,α} = 1` for `x* < α ≤ α_E`.

(`Λ(x*) = 0` is item 4 at `α = x*`.) -/
theorem lemmaPP [CharZero k] {P Q : Poly2 k} {j₀ : k} (hj₀ : j₀ ≠ 0)
    (hJ : jac P Q = MvPolynomial.C j₀) {m : ℕ} (hm : 1 ≤ m) (K : ℕ) (c : ℕ → k)
    (hP : ∀ e : ℚ, 0 < e → (evPath (chartPsi m c K) P).coeff e = 0)
    (hp : ∀ a : k, (evPath (chartPsi m c K) P).coeff 0 ≠ Polynomial.C a)
    (hQ : 0 < degX (evPath (chartPsi m c K) Q)) :
    (0 ≤ ppXStar m c K P Q ∧ ppXStar m c K P Q < (K : ℚ) / m) ∧
    (∀ α : ℚ, 0 ≤ α → α < ppXStar m c K P Q →
        0 < ordPath m c K α P + ordPath m c K α Q + α - 2) ∧
    (∀ α : ℚ, 0 ≤ α → α ≤ ppXStar m c K P Q →
        ordPath m c K α Q * P.totalDegree = ordPath m c K α P * Q.totalDegree) ∧
    (∀ α : ℚ, ppXStar m c K P Q ≤ α → α ≤ (K : ℚ) / m →
        ordPath m c K α P + ordPath m c K α Q + α - 2 = 0 ∧
          ordPath m c K α Q = degX (evPath (chartPsi m c K) Q)) ∧
    (∀ α : ℚ, ppXStar m c K P Q < α → α ≤ (K : ℚ) / m →
        (lcPath m c K α P).natDegree = 1) := by
  have hm0 : 0 < m := hm
  obtain ⟨N0, hN0, hdP0, hdQ0, -⟩ :=
    exists_grid_through hm0 c K P Q (le_refl (0 : ℚ)) (by positivity)
  obtain ⟨-, s0, hs0, -, -, -, -, -, hxs0⟩ := pp_grid hj₀ hJ hm K c hP hp hQ hN0 hdP0 hdQ0
  have hmN0 : (0 : ℚ) < m * N0 := by positivity
  have hx0 : 0 ≤ ppXStar m c K P Q := by rw [← hxs0]; positivity
  have hxE : ppXStar m c K P Q < (K : ℚ) / m := by
    rw [← hxs0, ← grid_end hm0 hN0 K]
    exact (div_lt_div_iff_of_pos_right hmN0).mpr (by exact_mod_cast hs0)
  refine ⟨⟨hx0, hxE⟩, ?_, ?_, ?_, ?_⟩
  · intro α h0 hα
    obtain ⟨N, hN, hdP, hdQ, i, -, rfl⟩ :=
      exists_grid_through hm0 c K P Q h0 (hα.le.trans hxE.le)
    obtain ⟨-, s, -, hb, -, -, -, -, hxs⟩ := pp_grid hj₀ hJ hm K c hP hp hQ hN hdP hdQ
    have hmN : (0 : ℚ) < m * N := by positivity
    rw [← hxs] at hα
    exact hb i (by exact_mod_cast (div_lt_div_iff_of_pos_right hmN).mp hα)
  · intro α h0 hα
    obtain ⟨N, hN, hdP, hdQ, i, -, rfl⟩ :=
      exists_grid_through hm0 c K P Q h0 (hα.trans hxE.le)
    obtain ⟨-, s, -, -, hr, -, -, -, hxs⟩ := pp_grid hj₀ hJ hm K c hP hp hQ hN hdP hdQ
    have hmN : (0 : ℚ) < m * N := by positivity
    rw [← hxs] at hα
    exact hr i (by exact_mod_cast (div_le_div_iff_of_pos_right hmN).mp hα)
  · intro α hα h1
    obtain ⟨N, hN, hdP, hdQ, i, hiK, rfl⟩ :=
      exists_grid_through hm0 c K P Q (hx0.trans hα) h1
    obtain ⟨-, s, -, -, -, ht, -, -, hxs⟩ := pp_grid hj₀ hJ hm K c hP hp hQ hN hdP hdQ
    have hmN : (0 : ℚ) < m * N := by positivity
    rw [← hxs] at hα
    exact ht i (by exact_mod_cast (div_le_div_iff_of_pos_right hmN).mp hα) hiK
  · intro α hα h1
    obtain ⟨N, hN, hdP, hdQ, i, hiK, rfl⟩ :=
      exists_grid_through hm0 c K P Q (hx0.trans hα.le) h1
    obtain ⟨-, s, -, -, -, -, hd, -, hxs⟩ := pp_grid hj₀ hJ hm K c hP hp hQ hN hdP hdQ
    have hmN : (0 : ℚ) < m * N := by positivity
    rw [← hxs] at hα
    exact hd i (by exact_mod_cast (div_lt_div_iff_of_pos_right hmN).mp hα) hiK

/-- `lemmaPP` for a Keller pair (`IsKeller P Q`). -/
theorem lemmaPP_keller [CharZero k] {P Q : Poly2 k} (hPQ : IsKeller P Q)
    {m : ℕ} (hm : 1 ≤ m) (K : ℕ) (c : ℕ → k)
    (hP : ∀ e : ℚ, 0 < e → (evPath (chartPsi m c K) P).coeff e = 0)
    (hp : ∀ a : k, (evPath (chartPsi m c K) P).coeff 0 ≠ Polynomial.C a)
    (hQ : 0 < degX (evPath (chartPsi m c K) Q)) :
    (0 ≤ ppXStar m c K P Q ∧ ppXStar m c K P Q < (K : ℚ) / m) ∧
    (∀ α : ℚ, 0 ≤ α → α < ppXStar m c K P Q →
        0 < ordPath m c K α P + ordPath m c K α Q + α - 2) ∧
    (∀ α : ℚ, 0 ≤ α → α ≤ ppXStar m c K P Q →
        ordPath m c K α Q * P.totalDegree = ordPath m c K α P * Q.totalDegree) ∧
    (∀ α : ℚ, ppXStar m c K P Q ≤ α → α ≤ (K : ℚ) / m →
        ordPath m c K α P + ordPath m c K α Q + α - 2 = 0 ∧
          ordPath m c K α Q = degX (evPath (chartPsi m c K) Q)) ∧
    (∀ α : ℚ, ppXStar m c K P Q < α → α ≤ (K : ℚ) / m →
        (lcPath m c K α P).natDegree = 1) := by
  obtain ⟨j₀, hj₀, hJ⟩ := (isKeller_iff P Q).mp hPQ
  exact lemmaPP hj₀ hJ hm K c hP hp hQ

end Path
end RationalFibre
