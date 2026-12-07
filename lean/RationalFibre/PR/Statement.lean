/-
Lemma PR in the exact form requested by the Bridge (`lean/INTERFACE.md`, `RationalFibre.Bridge.Interface`):
`LemmaPRStatement k` and `LemmaPRWeak k` hold for every algebraically closed field `k` of characteristic `0`.
Build with `mk_bridge.sh` (it needs the u3-leanfull oleans of `RationalFibre.MainC`).
-/
import RationalFibre.Bridge.Interface
import RationalFibre.PR.Rational

namespace RationalFibre.PR

/-- **Lemma PR**, interface form.  (`IsFieldGenerator F` is not used.) -/
theorem lemmaPRStatement_holds {k : Type*} [Field k] [IsAlgClosed k] [CharZero k] :
    LemmaPRStatement k := by
  intro F G hK _ V hV f hf
  obtain ⟨ψ, hψ, hv⟩ := lemmaPR hK V hV.1 hV.2 f hf
  exact ⟨ψ, hψ, V.mem_nonunits_iff.2 hv⟩

theorem lemmaPRWeak_holds {k : Type*} [Field k] [IsAlgClosed k] [CharZero k] : LemmaPRWeak k :=
  lemmaPRStatement_holds.weak

end RationalFibre.PR
