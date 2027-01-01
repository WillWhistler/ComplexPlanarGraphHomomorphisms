module

public import SymPlGH.Paper.Section14DecorationsRecordPaths
public import SymPlGH.Paper.Section14RecordPlusEntryValuesTurns

/-! Own occurrences at the right end of a wrapping cup. -/

@[expose] public section

namespace SymPlGH.Paper.Decorations

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Record

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit} {r : Record}

/-- A direct root on a nonempty ribbon has an own occurrence with empty slot path. -/
theorem own_mem_path_of_directRoot {X : ℕ} (hX : X < Cat.n0 r.program)
    (hL : 0 < Record.flen Cat K r X) {C : Chain} (hC : Record.chainOfF Cat K r X = some C)
    {B : OccBlock} (hB : B ∈ Record.directRoots Cat K r X) :
    (([], encB B) : Occ) ∈ (Record.ribbonDiagram Cat K r).path X := by
  have hm : PieceSrc.root B ∈ C.1.map Piece.src := by
    rw [(chainOfF_srcs Cat K r hC).mem_iff]
    exact List.mem_append_left _ (List.mem_map.mpr ⟨B, hB, rfl⟩)
  obtain ⟨p, hp, hsrc⟩ := List.mem_map.mp hm
  rw [RibbonDiagram.path_eq, descOf_rd, ite_of_pos_rd hX, Record.descR, ite_of_pos_rd hL, hC]
  apply List.mem_flatMap.mpr
  refine ⟨.own (encB B), ?_, List.mem_singleton_self _⟩
  exact List.mem_map.mpr ⟨p, hp, by simp [pieceSeg, hsrc]⟩

/-- A cup or cap at leaf `o` supplies the concrete query key `(q.1, [], encB ⟨o,0,0,q.2⟩)`.
Both directions have port and offset zero. -/
theorem bend_own_mem_path (htr : Cat.TransColour) (hcov : r.Covered Cat K)
    {o : ℕ} {e : CExpr P.R.signature} {q : ℕ × Bool} (hb : e = .cup q ∨ e = .cap q)
    (he : (o, e) ∈ leavesFrom (Record.plusD Cat K r) 0) (hX : q.1 < Cat.n0 r.program)
    (hL : 0 < Record.flen Cat K r q.1) {C : Chain} (hC : Record.chainOfF Cat K r q.1 = some C) :
    let B : OccBlock := ⟨o, 0, 0, q.2⟩
    q.1 < (Record.ribbonDiagram Cat K r).nNodes ∧
    (([], encB B) : Occ) ∈ (Record.ribbonDiagram Cat K r).path q.1 ∧
    Record.occOf Cat K r ([], encB B) = B := by
  refine ⟨by rw [nNodes_rd]; exact hX, own_mem_path_of_directRoot hX hL hC ?_, ?_⟩
  · exact mem_directRoots_bend Cat K r hb (mem_plusTagged_of_bend Cat K r htr hcov hb he) hX
  · exact decB_encB _

end SymPlGH.Paper.Decorations
