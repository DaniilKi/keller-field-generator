/-
**Theorem 3P′ without chart normalisation** (routeP/RESULT.md §2).

* `totalDegree_aeval_le`, `totalDegree_shear_symm`: a linear shear `x ↦ x + l y` preserves the total degree.
* `threeP_gen`: [k = k̄, char 0] `(F, G)` Keller, `k(F, s) = k(x,y)`, pole places of `G` over `k(F)` at
  `s = 0, 1, ∞` ⟹ `deg F ∣ deg G`, given the transcendence input `htrans` (a generator `t` with
  `k(F, t) = k(x,y)` is transcendental over `k(F)`; supplied in `Statement.lean` from `B/Generator.lean`).
  Proof: one shear good for the three places (`PR.exists_good`) brings them into chart normalisation
  simultaneously; transport `F, G, s` and the places by the shear (as in `PR.lemmaPR`), apply `threeP_norm`.
-/
import RationalFibre.ThreeP.Main
import RationalFibre.ThreeP.PureTwo
import RationalFibre.PR.Rational

open Polynomial

namespace RationalFibre.ThreeP
open RationalFibre.Chart

universe u

variable {k : Type u} [Field k]

local notation "ι" => algebraMap (Poly2 k) (FunField k)

/-! ### Shears preserve the total degree -/

lemma totalDegree_aeval_le (f : Fin 2 → Poly2 k) (hf : ∀ i, (f i).totalDegree ≤ 1) (P : Poly2 k) :
    (MvPolynomial.aeval f P).totalDegree ≤ P.totalDegree := by
  classical
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  refine (MvPolynomial.totalDegree_finset_sum _ _).trans (Finset.sup_le fun n hn => ?_)
  rw [MvPolynomial.aeval_monomial]
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.algebraMap_eq, MvPolynomial.totalDegree_C, zero_add,
    Finsupp.prod_fintype _ _ (fun i => pow_zero _), Fin.prod_univ_two]
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  have h0 := MvPolynomial.totalDegree_pow (f 0) (n 0)
  have h1 := MvPolynomial.totalDegree_pow (f 1) (n 1)
  have hn' := MvPolynomial.le_totalDegree hn
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two] at hn'
  have e0 : n 0 * (f 0).totalDegree ≤ n 0 := by
    simpa using Nat.mul_le_mul_left (n 0) (hf 0)
  have e1 : n 1 * (f 1).totalDegree ≤ n 1 := by
    simpa using Nat.mul_le_mul_left (n 1) (hf 1)
  linarith

lemma totalDegree_shearHom_le (l : k) (P : Poly2 k) :
    (PR.shearHom l P).totalDegree ≤ P.totalDegree := by
  refine totalDegree_aeval_le _ (fun i => ?_) P
  fin_cases i
  · show (MvPolynomial.X 0 + MvPolynomial.C l * MvPolynomial.X 1 : Poly2 k).totalDegree ≤ 1
    refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
    · rw [MvPolynomial.totalDegree_X]
    · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      rw [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X]
  · show (MvPolynomial.X 1 : Poly2 k).totalDegree ≤ 1
    rw [MvPolynomial.totalDegree_X]

lemma totalDegree_shear_symm (l : k) (P : Poly2 k) :
    ((PR.shear l).symm P).totalDegree = P.totalDegree := by
  rw [PR.shear_symm_apply]
  apply le_antisymm (totalDegree_shearHom_le (-l) P)
  have := totalDegree_shearHom_le l (PR.shearHom (-l) P)
  rwa [← AlgHom.comp_apply, PR.shearHom_comp, add_neg_cancel, PR.shearHom_zero,
    AlgHom.id_apply] at this

/-! ### Theorem 3P′ -/

/-- **Theorem 3P′** (with the transcendence of generators as an input). -/
theorem threeP_gen [IsAlgClosed k] [CharZero k]
    (htrans : ∀ F G : Poly2 k, IsKeller F G → ∀ t : FunField k,
      IntermediateField.adjoin k {ι F, t} = ⊤ → Transcendental (baseField F) t)
    {F G : Poly2 k} (hK : IsKeller F G) {s : FunField k}
    (htop : IntermediateField.adjoin k {ι F, s} = ⊤)
    (h0 : ∃ V ∈ poleSet F G, s ∈ V.nonunits) (h1 : ∃ V ∈ poleSet F G, s - 1 ∈ V.nonunits)
    (h2 : ∃ V ∈ poleSet F G, s ∉ V) : F.totalDegree ∣ G.totalDegree := by
  classical
  obtain ⟨V₀, hV₀, hs₀⟩ := h0
  obtain ⟨V₁, hV₁, hs₁⟩ := h1
  obtain ⟨V₂, hV₂, hs₂⟩ := h2
  have hgood : ∀ V ∈ ({V₀, V₁, V₂} : Finset (ValuationSubring (FunField k))),
      (∀ c : k, algebraMap k (FunField k) c ∈ V) ∧ ∃ P : Poly2 k, ι P ∉ V := by
    intro V hV
    have hV' : V ∈ poleSet F G := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hV
      rcases hV with rfl | rfl | rfl <;> assumption
    exact ⟨fun c => hV'.1 _ ((baseField F).algebraMap_mem c), G, hV'.2⟩
  obtain ⟨l, hl⟩ := PR.exists_good _ hgood
  set σ := PR.shear l with hσ
  set Θ := PR.extF σ with hΘ
  set F' := σ.symm F with hF'
  set G' := σ.symm G with hG'
  have hσF : σ F' = F := σ.apply_symm_apply F
  have hσG : σ G' = G := σ.apply_symm_apply G
  have hK' : IsKeller F' G' := PR.isKeller_shear (-l) hK
  -- transport of a place
  have tr : ∀ V : ValuationSubring (FunField k), V ∈ poleSet F G → PR.Good V l →
      V.comap Θ.toRingEquiv.toRingHom ∈ poleSet F' G' ∧ xF k ∉ V.comap Θ.toRingEquiv.toRingHom ∧
        yF k / xF k ∈ V.comap Θ.toRingEquiv.toRingHom := by
    intro V hV hg
    obtain ⟨hx, hyx⟩ := hg
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · intro w hw
      rw [ValuationSubring.mem_comap]
      show Θ w ∈ V
      have := PR.mem_baseField_map σ hw
      rw [hσF] at this
      exact hV.1 _ this
    · rw [ValuationSubring.mem_comap]
      show Θ (ι G') ∉ V
      rw [hΘ, PR.extF_algebraMap, hσG]
      exact hV.2
    · rw [ValuationSubring.mem_comap]
      show Θ (ι (MvPolynomial.X 0)) ∉ V
      rw [hΘ, PR.extF_algebraMap, hσ, PR.shear_apply, PR.shearHom_X0]
      exact hx
    · rw [ValuationSubring.mem_comap]
      show Θ (ι (MvPolynomial.X 1) / ι (MvPolynomial.X 0)) ∈ V
      rw [map_div₀, hΘ, PR.extF_algebraMap, PR.extF_algebraMap, hσ, PR.shear_apply,
        PR.shear_apply, PR.shearHom_X0, PR.shearHom_X1]
      exact hyx
  obtain ⟨hP₀, hx₀, hyx₀⟩ := tr V₀ hV₀ (hl V₀ (by simp))
  obtain ⟨hP₁, hx₁, hyx₁⟩ := tr V₁ hV₁ (hl V₁ (by simp))
  obtain ⟨hP₂, hx₂, hyx₂⟩ := tr V₂ hV₂ (hl V₂ (by simp))
  -- transport of `s`
  have hΘs : Θ (Θ.symm s) = s := Θ.apply_symm_apply s
  have hs₀' : Θ.symm s ∈ (V₀.comap Θ.toRingEquiv.toRingHom).nonunits := by
    rw [ValuationSubring.mem_nonunits_iff, PR.comap_val_lt_one]
    show V₀.valuation (Θ (Θ.symm s)) < 1
    rw [hΘs, ← ValuationSubring.mem_nonunits_iff]
    exact hs₀
  have hs₁' : Θ.symm s - 1 ∈ (V₁.comap Θ.toRingEquiv.toRingHom).nonunits := by
    rw [ValuationSubring.mem_nonunits_iff, PR.comap_val_lt_one]
    show V₁.valuation (Θ (Θ.symm s - 1)) < 1
    rw [map_sub, map_one, hΘs, ← ValuationSubring.mem_nonunits_iff]
    exact hs₁
  have hs₂' : Θ.symm s ∉ V₂.comap Θ.toRingEquiv.toRingHom := by
    rw [ValuationSubring.mem_comap]
    show Θ (Θ.symm s) ∉ V₂
    rw [hΘs]
    exact hs₂
  -- `IsPureTwo` for `(F', Θ⁻¹ s)`
  have hΘF : Θ (ι F') = ι F := by rw [hΘ, PR.extF_algebraMap, hσF]
  have hιF' : Θ.symm (ι F) = ι F' := by rw [← hΘF, AlgEquiv.symm_apply_apply]
  have htop' : IntermediateField.adjoin k {ι F', Θ.symm s} = ⊤ := by
    have e : ({ι F', Θ.symm s} : Set (FunField k)) = (Θ.symm.toAlgHom) '' {ι F, s} := by
      rw [Set.image_pair]
      show ({ι F', Θ.symm s} : Set (FunField k)) = {Θ.symm (ι F), Θ.symm s}
      rw [hιF']
    rw [e, ← IntermediateField.adjoin_map, htop, eq_top_iff]
    intro z _
    rw [IntermediateField.mem_map]
    exact ⟨Θ z, trivial, Θ.symm_apply_apply z⟩
  have hF'c : ∀ a : k, F' ≠ MvPolynomial.C a := by
    intro a h0
    apply jac_ne_zero_of_isKeller hK'
    rw [h0, jac_C_left]
  have hpure : IsPureTwo k (ι F') (Θ.symm s) :=
    isPureTwo_of_transcendental (transcendental_of_ne_C hF'c) (htrans F' G' hK' _ htop') htop'
  have hdiv := threeP_norm hK' hpure hP₀ hP₁ hP₂ hx₀ hyx₀ hx₁ hyx₁ hx₂ hyx₂ hs₀' hs₁' hs₂'
  have eF : F'.totalDegree = F.totalDegree := totalDegree_shear_symm l F
  have eG : G'.totalDegree = G.totalDegree := totalDegree_shear_symm l G
  rwa [eF, eG] at hdiv

end RationalFibre.ThreeP
