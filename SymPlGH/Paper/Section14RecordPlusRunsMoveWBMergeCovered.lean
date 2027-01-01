module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedCovered
public import SymPlGH.Paper.Section14RecordMoveWBTermMergeStageTrees
public import SymPlGH.Paper.Section14RecordMoveWBTermMergeStageGMerge
public import SymPlGH.Paper.Section14RecordPlusRunsMoveWBMergeReading

/-!
# The merge keeps the record covered (Theorem 14.10, `The diagram`; Lemma 14.23)

The content of the merged face is written by rotations (`Record.CoverState.rotBy`), the juxtaposition of the two
contents (the juxtaposition of the shaded bigon, `Record.CoverState.sbJuxt`) and closings (`Record.CoverState.sbClose`);
the merge then changes the faces and trees only, and the closing of a dead root is one more closing. So the merge with
the dead root closed keeps the record covered when the catalogue covers the rotations and the gathering maps of the
kit (`Record.mergeCloseRoot_covered`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

variable {Pd : PlusData} {Cat : PlusCatalogue Pd} {K : RecordKit} {Kt : OpenKit} {letters : List ℕ}
  {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}

/-- **A rotation of a content by the letters of items keeps the state.** -/
theorem Record.CoverState.rotBy (ops : KitFormOps K Kt letters bank Gen) (hCat : Cat.FlatRename)
    (hK : K.DetachedLocal) (hrc : Cat.RotCovered K ops) {s : Record} (h : Record.CoverState Cat K letters bank s)
    (fi : ℕ) {l : List (ℕ × Bool)} (hl : ∀ x ∈ l, x.1 < s.program.length) :
    Record.CoverState Cat K letters bank (s.rotBy ops fi l) := by
  have hl' : ∀ x ∈ Record.dualPairs l, x.1 < s.program.length := by
    intro x hx
    obtain ⟨y, hy, e⟩ := mem_dualPairs hx
    rw [← e]; exact hl y hy
  obtain ⟨⟨more, hm⟩, hB', hp, -, -⟩ := pushAll_spec h.backward (Record.dualPairs l) hl'
  have hon := progAll_onWord_pushAll (letters := letters) h.backward h.on (Record.dualPairs l) hl'
  unfold Record.rotBy
  split
  · next p ws heq =>
    rw [heq] at hm hB' hp hon
    have h₀ : Record.CoverState Cat K letters bank ({ s with program := ws } : Record) :=
      h.grow_append hCat hK (more := more) (new := []) hm (by simp) hB' hon (by simp) h.banks
    exact h₀.rotFace ops hrc fi _ (hp p rfl)
  · exact h

variable (ops : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b)) (fun v => K.gen v.src v.tgt v.f))

/-- The juxtaposition of the merge is that of the shaded bigon. -/
theorem Record.mgJuxt_eq_sbJuxt (s : Record) (fB fD : ℕ) : s.mgJuxt ops fB fD = s.sbJuxt ops fB fD := rfl

/-- **The merge keeps the state of the covered record**, when the catalogue covers the rotations and the gathering
maps of the kit. -/
theorem Record.mergeOp_coverState (hCat : Cat.FlatRename) (hK : K.DetachedLocal)
    (hrc : Cat.RotCovered K ops) (hgc : Cat.GatherCovered K ops)
    (hbl : ∀ s b, K.bank s (K.wire b) → (K.wire b).1 ∈ letters) {r : Record} {i : ℕ} {vis : Bool}
    (hS : StageInv K letters r) (hsh : MergeContentShape r i vis) (hcov : r.Covered Cat K) :
    Record.CoverState Cat K letters (fun s b => K.bank s (K.wire b)) (r.mergeOp i vis ops) := by
  have h₀ : Record.CoverState Cat K letters (fun s b => K.bank s (K.wire b)) r :=
    ⟨hS.backward, hS.exprsBelow, hS.programOn,
      fun fm hfm => ⟨fun b hb => (hS.formsInBanks fm hfm).1 b hb, fun b hb => (hS.formsInBanks fm hfm).2 b hb⟩,
      hcov⟩
  have hnode := allItems_node_lt_mg hS
  have hmemB : r.mgFB i ∈ r.faces := by
    unfold Record.mgFB; rw [List.getD_eq_getElem _ _ hsh.fB_lt]; exact List.getElem_mem _
  have hmemD : r.mgFD i ∈ r.faces := by
    unfold Record.mgFD; rw [List.getD_eq_getElem _ _ hsh.fD_lt]; exact List.getElem_mem _
  have hB : ∀ it ∈ r.mgU i ++ r.mgS i vis ++ r.mgV i vis, it.node < r.program.length := fun it hit =>
    hnode it (mem_allItems_of_reading_mg hmemB (by rw [Record.faceReading_mgFB r i vis]; exact hit))
  have hD : ∀ it ∈ r.mgDiskPre i vis, it.node < r.program.length := fun it hit =>
    hnode it (mem_allItems_of_reading_mg hmemD (by
      rw [Record.reading_mgFD_split r i vis]; exact List.mem_append_left _ hit))
  have hpair : ∀ (s : Record) (X : List RItem), r.program.length ≤ s.program.length →
      (∀ it ∈ X, it.node < r.program.length) → ∀ x ∈ X.map r.itemPair, x.1 < s.program.length := by
    intro s X hle hX x hx
    obtain ⟨it, hit, rfl⟩ := List.mem_map.mp hx
    exact lt_of_lt_of_le (hX it hit) hle
  have hgrow : ∀ {s s' : Record}, (∃ more, s'.program = s.program ++ more) →
      s.program.length ≤ s'.program.length := by
    intro s s' ⟨more, hm⟩; rw [hm, List.length_append]; omega
  -- the content of the merged face
  set fB := r.faceIdx (r.graph.mgKz i) with hfB
  set fD := r.faceIdx i with hfD
  set r₁ := r.rotBy ops fB ((r.mgU i ++ r.mgS i vis).map r.itemPair) with hr₁
  have c₁ : Record.CoverState Cat K letters (fun s b => K.bank s (K.wire b)) r₁ :=
    h₀.rotBy ops hCat hK hrc fB (hpair r _ le_rfl fun it hit => hB it (List.mem_append_left _ hit))
  have g₁ : r.program.length ≤ r₁.program.length := hgrow (rotBy_agree ops r fB _).program
  set r₂ := r₁.rotBy ops fD ((r.mgDiskPre i vis).map r.itemPair) with hr₂
  have c₂ : Record.CoverState Cat K letters (fun s b => K.bank s (K.wire b)) r₂ := c₁.rotBy ops hCat hK hrc fD (hpair r₁ _ g₁ hD)
  have g₂ : r.program.length ≤ r₂.program.length := g₁.trans (hgrow (rotBy_agree ops r₁ fD _).program)
  set r₃ := r₂.mgJuxt ops fB fD with hr₃
  have c₃ : Record.CoverState Cat K letters (fun s b => K.bank s (K.wire b)) r₃ := by
    rw [hr₃, Record.mgJuxt_eq_sbJuxt]; exact c₂.sbJuxt ops hCat hK hgc hbl fB fD
  have g₃ : r.program.length ≤ r₃.program.length := by
    rw [hr₃, Record.mgJuxt_eq_sbJuxt]; exact g₂.trans (hgrow (Record.sbJuxt_grows ops r₂ fB fD))
  have c₄ : Record.CoverState Cat K letters (fun s b => K.bank s (K.wire b)) (match r.mgS i vis with
      | [it] => r₃.mgClose fB (itemsString r.program ((r.mgV i vis ++ r.mgU i).map r.itemPair)).length it.node
          (r.itemInv it)
      | _ => r₃) := by
    split
    · next it hit =>
      rw [Record.mgClose_eq_sbClose]
      exact c₃.sbClose hCat hK fB _ (lt_of_lt_of_le (hB it (by rw [hit]; simp)) g₃) _
    · exact c₃
  have g₄ : r.program.length ≤ (match r.mgS i vis with
      | [it] => r₃.mgClose fB (itemsString r.program ((r.mgV i vis ++ r.mgU i).map r.itemPair)).length it.node
          (r.itemInv it)
      | _ => r₃).program.length := by
    split
    · rw [Record.mgClose_eq_sbClose]; exact g₃.trans (hgrow (Record.sbClose_program r₃ _ _ _ _))
    · exact g₃
  have c₅ : Record.CoverState Cat K letters (fun s b => K.bank s (K.wire b)) (r.mgContent i vis ops) :=
    c₄.rotBy ops hCat hK hrc fB (hpair _ _ g₄ fun it hit => hB it (List.mem_append_right _ hit))
  exact c₅.of_same rfl rfl rfl

/-- **The merge keeps the record covered.** -/
theorem Record.mergeOp_covered (hCat : Cat.FlatRename) (hK : K.DetachedLocal)
    (hrc : Cat.RotCovered K ops) (hgc : Cat.GatherCovered K ops)
    (hbl : ∀ s b, K.bank s (K.wire b) → (K.wire b).1 ∈ letters) {r : Record} {i : ℕ} {vis : Bool}
    (hS : StageInv K letters r) (hsh : MergeContentShape r i vis) (hcov : r.Covered Cat K) :
    (r.mergeOp i vis ops).Covered Cat K :=
  (Record.mergeOp_coverState ops hCat hK hrc hgc hbl hS hsh hcov).covered

/-- **The merge with the dead root closed keeps the record covered**, when the catalogue covers the rotations and
the gathering maps of the kit. -/
theorem Record.mergeCloseRoot_covered (hCat : Cat.FlatRename) (hK : K.DetachedLocal)
    (hrc : Cat.RotCovered K ops) (hgc : Cat.GatherCovered K ops)
    (hbl : ∀ s b, K.bank s (K.wire b) → (K.wire b).1 ∈ letters) {r : Record} {i : ℕ} {vis : Bool}
    (hS : StageInv K letters r) (hsh : MergeContentShape r i vis) (hcov : r.Covered Cat K) :
    (r.mergeCloseRoot ops i vis).Covered Cat K := by
  have hgrow : ∀ {s s' : Record}, (∃ more, s'.program = s.program ++ more) →
      s.program.length ≤ s'.program.length := by
    intro s s' ⟨more, hm⟩; rw [hm, List.length_append]; omega
  have cM := Record.mergeOp_coverState ops hCat hK hrc hgc hbl hS hsh hcov
  -- the closing of a dead root
  unfold Record.mergeCloseRoot
  split
  · next ρ hρ =>
    split
    · have hρl : ρ.2.1 < (r.mergeOp i vis ops).program.length := by
        have g₅ : r.program.length ≤ (r.mergeOp i vis ops).program.length :=
          hgrow (mgContent_agree ops r i vis).program
        exact lt_of_lt_of_le (Record.mgRoot_node_lt_st hS hρ) g₅
      have cC := cM.sbClose hCat hK
        (if r.faceIdx i < r.faceIdx (r.graph.mgKz i) then r.faceIdx (r.graph.mgKz i) - 1
          else r.faceIdx (r.graph.mgKz i))
        (itemsString r.program ((r.mgU i).map r.itemPair)).length hρl (!r.itemInv ⟨ρ.1, some true, ρ.2.1⟩)
      exact (cC.of_same rfl rfl rfl).covered
    · exact cM.covered
  · exact cM.covered

end SymPlGH.Paper.Section14Record
