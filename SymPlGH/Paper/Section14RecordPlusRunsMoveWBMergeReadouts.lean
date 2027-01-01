module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveWBReadouts
public import SymPlGH.Paper.Section14RecordPlusRunsMoveWBMergeShapes

/-!
# The merge of a term keeps the readout leaves split (Theorem 14.10, `The diagram`)

`wbMergeReadouts_mergeCloseRoot`: the merge with the dead root closed (`Record.mergeCloseRoot`) keeps the readout
leaves split under the hypotheses of the merge of a term, for the cleaning after a move and the shapes after the visit
(`wbVisitOutShape`): the shapes of the merge hold there (`wbMerge_shapes`), and the merge keeps the readout leaves
split at these shapes (`Record.readoutsSplit_mergeCloseRoot`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Source SymPlGH.Source.Permutation
open SymPlGH.Decision.Even.Open hiding stackOn StripStack
open SymPlGH.Paper.Section14OpenUnmarked

variable {Kt : OpenKit} {K : RecordKit} {letters : List ℕ} {decs : Bool → List ℕ}
  {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ} {vac : Letter → ℕ → ℂ}

/-- **The merge of a term on records keeps the readout leaves split.** -/
theorem wbMergeReadouts_mergeCloseRoot
    (ops₀ : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b)) (fun v => K.gen v.src v.tgt v.f)) :
    WBMergeReadouts Kt K letters decs PM vac (fun s => s.strip.clean₃ Kt) (wbVisitOutShape Kt vac)
      (fun vis r i => r.mergeCloseRoot ops₀ i vis) := by
  intro laws wl _ _ hmc hK hbl Dt _ _ st r nm e ds c d τ _ _ hp _ hoi h hexp hD hS hF vis hvo _ hR
  obtain ⟨hsh, ht⟩ := wbMerge_shapes laws wl st r nm e ds c d τ hp hoi h hexp hD hS vis hvo
  exact Record.readoutsSplit_mergeCloseRoot hK hD.1 ⟨laws.magic, laws.mate⟩ ops₀ hmc hbl hS hF hsh ht hR

end SymPlGH.Paper.Section14Record
