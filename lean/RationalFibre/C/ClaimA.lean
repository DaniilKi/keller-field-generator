/-
Stage C (two poles): **Lemma 2L.A** (discrete Claim A), `claude/a1/u4-moon-2pole/PROOF.md` §4.

Polynomial form: the Laurent polynomial is `φ = p / Xⁿ` (coefficient `p_j` has Laurent index `j - n`);
`p` has support on both sides of `n`; nonzero coefficients have valuation `γ^{ν j}` with `γ = v π < 1`;
(CV) critical values `p(θ)/θⁿ` (`θ ≠ 0`, `(X p' - n p)(θ) = 0`) are integral.
Conclusion: either every `ν j ≥ 0` on the support, or the minimum is negative and attained exactly once.
-/
import RationalFibre.C.CaseB
import RationalFibre.C.Comb

open Polynomial

namespace RationalFibre.C2

variable {Ω : Type*} [Field Ω] (A : ValuationSubring Ω)

theorem claimA [IsAlgClosed Ω] [CharZero (IsLocalRing.ResidueField A)]
    (p : Ω[X]) (n : ℕ) {π : Ω} (hπ0 : π ≠ 0) (hπ : A.valuation π < 1) (ν : ℕ → ℤ)
    (hν : ∀ j, p.coeff j ≠ 0 → A.valuation (p.coeff j) = A.valuation π ^ ν j)
    (hCV : ∀ θ : Ω, θ ≠ 0 → (X * derivative p - C (n : Ω) * p).eval θ = 0 →
      A.valuation (p.eval θ / θ ^ n) ≤ 1)
    (hlo : ∃ j, p.coeff j ≠ 0 ∧ j < n) (hhi : ∃ j, p.coeff j ≠ 0 ∧ n < j) :
    (∀ j, p.coeff j ≠ 0 → 0 ≤ ν j) ∨
      ∃ j, p.coeff j ≠ 0 ∧ ν j < 0 ∧ ∀ i, p.coeff i ≠ 0 → i ≠ j → ν j < ν i := by
  classical
  by_cases hall : ∀ j, p.coeff j ≠ 0 → 0 ≤ ν j
  · exact Or.inl hall
  right
  push_neg at hall
  obtain ⟨jn, hjn, hνjn⟩ := hall
  set S := p.support with hSdef
  have hmemS : ∀ j, j ∈ S ↔ p.coeff j ≠ 0 := fun j => mem_support_iff
  have hS : S.Nonempty := ⟨jn, (hmemS jn).2 hjn⟩
  obtain ⟨j0, hj0S, hj0min⟩ := S.exists_min_image ν hS
  have hj0 : p.coeff j0 ≠ 0 := (hmemS j0).1 hj0S
  set m := ν j0 with hmdef
  have hmin : ∀ j, p.coeff j ≠ 0 → m ≤ ν j := fun j hj => hj0min j ((hmemS j).2 hj)
  have hm : m < 0 := lt_of_le_of_lt (hmin jn hjn) hνjn
  by_cases huniq : ∀ i, p.coeff i ≠ 0 → i ≠ j0 → ν j0 < ν i
  · exact ⟨j0, hj0, hm, huniq⟩
  exfalso
  push_neg at huniq
  obtain ⟨i0, hi0, hi0ne, hi0le⟩ := huniq
  have hi0m : ν i0 = m := le_antisymm hi0le (hmin i0 hi0)
  set I := S.filter (fun j => ν j = m) with hIdef
  have hmemI : ∀ j, j ∈ I ↔ p.coeff j ≠ 0 ∧ ν j = m := by
    intro j; rw [hIdef, Finset.mem_filter, hmemS]
  have hI : I.Nonempty := ⟨j0, (hmemI j0).2 ⟨hj0, rfl⟩⟩
  set i₁ := I.min' hI with hi₁def
  set i₂ := I.max' hI with hi₂def
  have hi₁I : i₁ ∈ I := I.min'_mem hI
  have hi₂I : i₂ ∈ I := I.max'_mem hI
  have hbetween : ∀ j, p.coeff j ≠ 0 → ν j = m → i₁ ≤ j ∧ j ≤ i₂ := by
    intro j hj hjm
    have hjI := (hmemI j).2 ⟨hj, hjm⟩
    exact ⟨I.min'_le j hjI, I.le_max' j hjI⟩
  have hlt : i₁ < i₂ := by
    have h1 := hbetween j0 hj0 rfl
    have h2 := hbetween i0 hi0 hi0m
    omega
  obtain ⟨h₁, hν₁⟩ := (hmemI i₁).1 hi₁I
  obtain ⟨h₂, hν₂⟩ := (hmemI i₂).1 hi₂I
  -- the combinatorial data on `ℤ`
  set S' : Finset ℤ := S.image (fun j : ℕ => (j : ℤ)) with hS'def
  set ν' : ℤ → ℤ := fun z => ν z.toNat with hν'def
  have hν' : ∀ j : ℕ, ν' j = ν j := fun j => by simp [hν'def]
  have hmemS' : ∀ j : ℕ, (j : ℤ) ∈ S' ↔ p.coeff j ≠ 0 := by
    intro j; rw [hS'def, Finset.mem_image, ← hmemS]
    constructor
    · rintro ⟨k, hk, hkj⟩; rw [← Nat.cast_injective hkj]; exact hk
    · intro h; exact ⟨j, h, rfl⟩
  have hS'nat : ∀ z ∈ S', ∃ j : ℕ, z = j ∧ p.coeff j ≠ 0 := by
    intro z hz
    rw [hS'def, Finset.mem_image] at hz
    obtain ⟨j, hj, rfl⟩ := hz
    exact ⟨j, rfl, (hmemS j).1 hj⟩
  have hn_of : (i₁ = n ∨ i₂ = n) → p.coeff n ≠ 0 ∧ ν n = m := by
    rintro (h | h)
    · rw [← h]; exact ⟨h₁, hν₁⟩
    · rw [← h]; exact ⟨h₂, hν₂⟩
  -- finish with Case B from a crossing pair
  have finishB : ∀ i j : ℤ, i ∈ S' → j ∈ S' → i < n → (n : ℤ) < j →
      (∀ l ∈ S', l ≠ n → 0 ≤ Dq ν' i j l) → Dq ν' i j n < 0 → p.coeff n ≠ 0 → ν n = m → False := by
    intro i j hi hj hin hnj hD hDn hn hνn
    obtain ⟨is, rfl, his⟩ := hS'nat i hi
    obtain ⟨js, rfl, hjs⟩ := hS'nat j hj
    have hisn : is < n := by exact_mod_cast hin
    have hnjs : n < js := by exact_mod_cast hnj
    refine caseB A p n hπ0 hπ ν hν hCV hisn hnjs his hjs hn (by rw [hνn]; exact hm) ?_ ?_
    · intro l hl hln
      have := hD l ((hmemS' l).2 hl) (by exact_mod_cast hln)
      simpa only [Dq, hν'] using this
    · simpa only [Dq, hν'] using hDn
  by_cases hA : i₁ ≠ n ∧ i₂ ≠ n
  · exact caseA A p n hπ0 hπ ν hν hCV hm hlt h₁ hν₁ h₂ hν₂ hmin hbetween hA.1 hA.2
  rw [not_and_or, not_not, not_not] at hA
  obtain ⟨hn, hνn⟩ := hn_of hA
  rcases hA with h | h
  · -- Case B: the leftmost minimiser is `n`
    obtain ⟨i, j, hi, hj, hin, hnj, hD, hDn⟩ := comb_right S' n ν'
      (by obtain ⟨l, hl, hln⟩ := hlo; exact ⟨l, (hmemS' l).2 hl, by exact_mod_cast hln⟩)
      (by
        intro z hz
        obtain ⟨l, rfl, hl⟩ := hS'nat z hz
        rw [hν', hν', hνn]; exact hmin l hl)
      (by
        intro z hz hzn
        obtain ⟨l, rfl, hl⟩ := hS'nat z hz
        rw [hν', hν', hνn]
        have hln : l < n := by exact_mod_cast hzn
        rcases (hmin l hl).lt_or_eq with hlt' | heq
        · exact hlt'
        · have := (hbetween l hl heq.symm).1; omega)
      ⟨i₂, (hmemS' i₂).2 h₂, by exact_mod_cast (h ▸ hlt), by rw [hν', hν', hν₂, hνn]⟩
    exact finishB i j hi hj hin hnj hD hDn hn hνn
  · -- Case B′: the rightmost minimiser is `n`
    obtain ⟨i, j, hi, hj, hin, hnj, hD, hDn⟩ := comb_left S' n ν'
      (by obtain ⟨l, hl, hln⟩ := hhi; exact ⟨l, (hmemS' l).2 hl, by exact_mod_cast hln⟩)
      (by
        intro z hz
        obtain ⟨l, rfl, hl⟩ := hS'nat z hz
        rw [hν', hν', hνn]; exact hmin l hl)
      (by
        intro z hz hzn
        obtain ⟨l, rfl, hl⟩ := hS'nat z hz
        rw [hν', hν', hνn]
        have hln : n < l := by exact_mod_cast hzn
        rcases (hmin l hl).lt_or_eq with hlt' | heq
        · exact hlt'
        · have := (hbetween l hl heq.symm).2; omega)
      ⟨i₁, (hmemS' i₁).2 h₁, by exact_mod_cast (h ▸ hlt), by rw [hν', hν', hν₁, hνn]⟩
    exact finishB i j hi hj hin hnj hD hDn hn hνn

end RationalFibre.C2
