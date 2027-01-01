module

public import SymPlGH.Paper.Section14RecordMoveWBTermVisitSpecStack
public import SymPlGH.Paper.Section14RecordMoveWBTermVisitSpecEmpty

/-!
# The unshaded bigon on records: the host visit (Theorem 14.10, `The diagram`)

The host visit on records (`Record.visitRec`), with operations of the kit on forms that rotate inverses, satisfies
`WBVisitSpec` with the cleaning `clean₃` of the strip and the shapes after the visit that the merge reads
(`wbVisitOutShape`): when a stack stands on the stem of the deleted `Q`
the string of the stack is carried across `F₁` (`visitRec_spec_stack`), otherwise the record is kept
(`visitRec_spec_empty`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Source
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item
open SymPlGH.Paper.Section14OpenUnmarked

variable {Kt : OpenKit} {K : RecordKit} {letters : List ℕ} {decs : Bool → List ℕ}
  {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ} {vac : Letter → ℕ → ℂ}

/-- **The host visit on records** (proof of Theorem 14.10, `The diagram`). -/
theorem wbVisitSpec_holds
    (ops₀ : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b)) (fun v => K.gen v.src v.tgt v.f))
    (hrot₀ : ops₀.rotInv = true) :
    WBVisitSpec Kt K letters decs PM vac (fun s => s.strip.clean₃ Kt) (fun s => wbVisitOutShape Kt vac s)
      (Record.visitRec ops₀) := by
  intro laws wl _ _ hmc hK hbl Dt _ _ st r nm e ds c d τ hu hcl hp spot hoi h hexp hD hs hF _ _ hshY hvsh
  by_cases hps : stackWord (wbVacOut Kt vac st c d τ).2.1 = []
  · exact visitRec_spec_empty laws wl ops₀ hu hcl hp spot hoi h hexp hD hs hF hvsh hps
  · exact visitRec_spec_stack laws wl ops₀ hrot₀ hmc hK hbl hu hcl hp spot hoi h hexp hD hs hF hshY hvsh hps

end SymPlGH.Paper.Section14Record
