module

public import SymPlGH.Paper.Section14RecordMoveWBClearCore
public import SymPlGH.Paper.Section14RecordPlusRunsMoveWBReadouts

/-!
# The clearing of a white bigon keeps the readout leaves split (Theorem 14.10, Lemma 14.23)

The two clearings and the two passes keep the readout leaves of the trees on a longer program (`wbClearRec_core`), so
the clearing on records keeps them split (`wbClearReadouts_rec`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Source
open SymPlGH.Decision.Even.Open hiding stackOn StripStack
open SymPlGH.Paper.Section14OpenUnmarked

variable {Kt : OpenKit} {K : RecordKit} {letters : List ℕ} {decs : Bool → List ℕ}
  {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ}

/-- **The clearing of a white bigon on records keeps the readout leaves split.** -/
theorem wbClearReadouts_rec
    (ops : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b)) (fun v => K.gen v.src v.tgt v.f))
    (hK : K.DetachedLocal) (hbank : ∀ s b, K.bank s (K.wire b) → (K.wire b).1 ∈ letters) :
    WBClearReadouts Kt K letters decs PM ops (Record.wbClearRec ops) := by
  intro Dt _ _ st r nm e ds c d laws _ hrot PL M _ hD hu hcl hS hN hF hp spot hoi h hr
  exact (wbClearRec_core ops hK hbank laws hrot PL M hD hu hcl hS hN hF hp spot hoi h).choose_spec.choose_spec.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hr

end SymPlGH.Paper.Section14Record
