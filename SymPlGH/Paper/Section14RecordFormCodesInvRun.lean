module

public import SymPlGH.Paper.Section14RecordFormCodesTargets
public import SymPlGH.Paper.Section14RecordPlusRunsFormCodesReach

/-!
# The codes and the target items of the maps of the stored forms, from the invariants of the run

Both facts of `Record.FormCodesInv` hold at every record that keeps the invariants of the run (`RunInv`) and is
covered by the catalogue, when its expressions have the shape for their targets (`ExprsTgtShape`). The maps of two
distinct stored forms lie below disjoint lists of nodes (`Record.BelowSep`), and the code of a marker of the
expansion of a node names a node below it; so the markers of two distinct maps carry distinct codes
(`Record.mapCodesDisjoint_of`). The target items are nodes of the program by `Record.mapTgtNodes_of`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

/-! ## The codes -/

/-- **The markers of the maps of two distinct stored forms carry distinct codes**, at a record that keeps the
invariants of the run and is covered by the catalogue. -/
theorem Record.mapCodesDisjoint_of {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit} {r : Record}
    (htr : Cat.TransColour) (hcov : r.Covered Cat K) (hi : RunInv K r) : Record.MapCodesDisjoint Cat K r := by
  have hp := (List.nodup_flatMap.mp hi.belowSep.2.1).2
  have : Std.Symm (Function.onFun List.Disjoint (r.below (r.exprs.length + 1))) :=
    ⟨fun _ _ h => List.Disjoint.symm h⟩
  intro f g hf hg hne e he e' he' heq
  have h₁ := markers_code_reach_len htr hcov f.map e he
  have h₂ := markers_code_reach_len htr hcov g.map e' he'
  rw [heq] at h₁
  have hf₀ : f.map ∈ r.forms.map BVForm.map := List.mem_map_of_mem hf.1
  have hg₀ : g.map ∈ r.forms.map BVForm.map := List.mem_map_of_mem hg.1
  exact hp.forall hf₀ hg₀ hne h₁ h₂

/-- **The codes and the target items of the maps of the stored forms**, at a record that keeps the invariants of the
run, is covered by the catalogue, and whose expressions have the shape for their targets. -/
theorem Record.formCodesInv_of {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit} {r : Record}
    (htr : Cat.TransColour) (hcov : r.Covered Cat K) (hi : RunInv K r) (hs : ExprsTgtShape r.exprs) :
    Record.FormCodesInv Cat K r :=
  ⟨Record.mapCodesDisjoint_of htr hcov hi, Record.mapTgtNodes_of hi hs⟩

end SymPlGH.Paper.Section14Record
