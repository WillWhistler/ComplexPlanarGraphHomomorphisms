module

public import SymPlGH.Paper.Section14PlusWrapOwn
public import SymPlGH.Paper.Section14DecorationsRecordNames

/-! Selecting ribbon occurrences in a closed run, including a split inside a band. -/

@[expose] public section

namespace SymPlGH.Paper.Decorations

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Record

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit} {r : Record}

section Closed

variable (htr : Cat.TransColour) (hcov : r.Covered Cat K) {root : ℕ} (hc : r.IsClosed root)
  (hinv : PlusRunInvW Cat K r) (hflat : Cat.FlatTops r.program)

include htr hcov hc hinv hflat

/-- In a closed run an actual occurrence has exactly one query address on its ribbon. -/
theorem occAt_iff_unique_address {X : ℕ} (hX : X < Cat.n0 r.program) (hL : 0 < Record.flen Cat K r X)
    (B : OccBlock) :
    OccAt (Record.tws Cat K r) (Record.plusTagged Cat K r).2 X B ↔
      ∃! x : Occ, x ∈ (Record.ribbonDiagram Cat K r).path X ∧ Record.occOf Cat K r x = B := by
  obtain ⟨hsp, hex⟩ := Record.chainOfF_spec htr hcov hc hinv hflat hX hL
  constructor
  · intro ho
    obtain ⟨C, hC⟩ := Option.isSome_iff_exists.mp (hex.mp ⟨B, ho⟩)
    have sp := hsp C hC
    have cover := (sp.cover B).mp ho
    have nodup := sp.nodup
    rw [← pathOf_eq Cat K r hC, ← path_rd hX hL] at cover nodup
    obtain ⟨x, hx, ex⟩ := List.mem_map.mp cover
    exact ⟨x, ⟨hx, ex⟩, fun y hy => List.inj_on_of_nodup_map nodup hy.1 hx (hy.2.trans ex.symm)⟩
  · rintro ⟨x, ⟨hx, rfl⟩, -⟩
    obtain ⟨-, -, C, hC, hm⟩ := occOf_mem_pathOf hx
    exact ((hsp C hC).cover _).mpr hm

/-- The chain hypothesis follows from a direct root in a closed run. -/
theorem chain_of_directRoot {X : ℕ} (hX : X < Cat.n0 r.program)
    (hL : 0 < Record.flen Cat K r X) {B : OccBlock} (hB : B ∈ Record.directRoots Cat K r X) :
    ∃ C, Record.chainOfF Cat K r X = some C := by
  apply Option.isSome_iff_exists.mp
  apply (Record.chainOfF_isSome_iff htr hcov hc hinv hflat X hX hL).mp
  refine ⟨B, (mem_occList _ _ _ B).mp ?_⟩
  rw [(occList_perm _ _ hX).mem_iff, ← directRoots_eq_rootList Cat K r X]
  exact List.mem_append_left _ hB

/-- The complete own occurrence of a compressed bend. The leaf is counted in `plusD`. -/
theorem bend_own_mem_path_closed {o : ℕ} {e : CExpr P.R.signature} {q : ℕ × Bool} (hb : e = .cup q ∨ e = .cap q)
    (he : (o, e) ∈ leavesFrom (Record.plusD Cat K r) 0) (hX : q.1 < Cat.n0 r.program)
    (hL : 0 < Record.flen Cat K r q.1) :
    let B : OccBlock := ⟨o, 0, 0, q.2⟩
    q.1 < (Record.ribbonDiagram Cat K r).nNodes ∧
    (([], encB B) : Occ) ∈ (Record.ribbonDiagram Cat K r).path q.1 ∧
    Record.occOf Cat K r ([], encB B) = B := by
  have hB := mem_directRoots_bend Cat K r hb (mem_plusTagged_of_bend Cat K r htr hcov hb he) hX
  obtain ⟨C, hC⟩ := chain_of_directRoot htr hcov hc hinv hflat hX hL hB
  exact bend_own_mem_path htr hcov hb he hX hL hC

end Closed

/-- A slot of a valid occurrence is valid even if the piece is traversed in reverse. -/
theorem RibbonDiagram.partOcc_mem_path {D : RibbonDiagram} (hw : D.PathsWF)
    {i c X : ℕ} (hi : i < D.nNodes) (hs : D.slotChild i c = some X) (hlen : 0 < D.len X)
    {x : Occ} (hx : x ∈ D.path i) : partOcc i c x ∈ D.path X := by
  obtain ⟨rv, hm⟩ := hw.cover i c X hi (RibbonDiagram.descOf_ne_nil_of_mem hx) hs hlen
  obtain ⟨hlt, -, -, -⟩ := hw.portion _ _ _ _ hm
  rw [RibbonDiagram.path_eq]
  refine List.mem_flatMap.mpr ⟨_, hm, ?_⟩
  have hg : D.gp X i = D.path i := RibbonDiagram.gp_of hlt hi
  cases rv <;> simp only [RibbonDiagram.segPath, hg, Bool.false_eq_true, ↓reduceIte, List.mem_reverse] <;>
    exact List.mem_map_of_mem hx

/-- The standard hypotheses of a closed run give all the slot laws. -/
theorem closed_pathsWF (htr : Cat.TransColour) (hcov : r.Covered Cat K) {root : ℕ} (hc : r.IsClosed root)
    (hinv : PlusRunInvW Cat K r) (hflat : Cat.FlatTops r.program) :
    (Record.ribbonDiagram Cat K r).PathsWF :=
  pathsWF_rd (fun _ C hX hL => (Record.chainOfF_spec htr hcov hc hinv hflat hX hL).1 C)
    (Record.chainOfF_isSome_iff htr hcov hc hinv hflat)

/-- Prepend the parent and child slot. The decoder computes the block with its offset and orientation. -/
theorem subBlock_mem_path (hw : (Record.ribbonDiagram Cat K r).PathsWF) {i c X d : ℕ} {b : Bool} (hi : i < Cat.n0 r.program) (hX : X < i)
    (hs : Record.slotOf Cat K r i c = some (X, d, b)) (hL : 0 < Record.flen Cat K r X)
    {x : Occ} (hx : x ∈ (Record.ribbonDiagram Cat K r).path i) :
    partOcc i c x ∈ (Record.ribbonDiagram Cat K r).path X ∧
    Record.occOf Cat K r (partOcc i c x) =
      subBlock (Record.flen Cat K r i) d (Record.flen Cat K r X) b (Record.occOf Cat K r x) := by
  refine ⟨RibbonDiagram.partOcc_mem_path hw (by rw [nNodes_rd]; exact hi)
    (slotChild_rd hi hX hs) ?_ hx, occOf_partOcc hs x⟩
  rw [len_rd _ (hX.trans hi)]
  exact hL

end SymPlGH.Paper.Decorations
