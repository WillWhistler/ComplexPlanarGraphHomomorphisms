module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveNormTrace
public import SymPlGH.Paper.Section14RecordPlusRunsMoveExtendInv
public import SymPlGH.Paper.Section14RecordPlusRunsSharedLeaf

/-!
# Records with given crossings and readout leaves (Lemma 14.40)

The runs of the diagram of a record read its trees only through their crossings (key, node, passage) and their
readout leaves (key, node, absorbed crossings). `Record.withState R σ L` is the record `R` with the readings `L` and
one tree carrying exactly the crossings and readout leaves of a state `σ` of the normal form. Two records with the
same program, expressions and readings whose trees have the same crossings and readout leaves have the same diagram
(`plusInv_sameItems`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

variable {Pd : PlusData} (Cat : PlusCatalogue Pd) (K : RecordKit)

/-! ## A tree with given crossings and readout leaves -/

/-- **The tree of a state**: an equality tensor carrying each crossing over a corner and each readout leaf. -/
def NState.tree (σ : NState) : RTree :=
  .equality (RForest.ofTrees (σ.cross.map (fun c => .crossing c.1 c.2.1 c.2.2 (.corner 0)) ++
    σ.reads.map (fun c => .readout c.1 0 c.2.1 c.2.2)))

/-- **A record with the crossings and readout leaves of a state**, and the readings `L`. -/
def Record.withState (R : Record) (σ : NState) (L : List (List ℕ × List (List RItem) × ℕ)) : Record :=
  { R with vertexTrees := [(0, σ.tree)], stretches := [], faces := L }

theorem Record.withState_trees (R : Record) (σ : NState) (L : List (List ℕ × List (List RItem) × ℕ)) :
    (R.withState σ L).trees = [σ.tree] := by
  simp [Record.withState, Record.trees]

theorem NState.tree_crossingsKN (σ : NState) : σ.tree.crossingsKN = σ.cross.map fun c => (c.1, c.2.1) := by
  unfold NState.tree
  simp only [RTree.crossingsKN]
  rw [← RForest.crossT_kn, RForest.crossT_flat, RForest.trees_ofTrees', List.flatMap_append]
  simp [List.flatMap_map, RTree.crossT, List.map_flatMap]

theorem NState.tree_crossingsKI (σ : NState) : σ.tree.crossingsKI = σ.cross.map fun c => (c.1, c.2.2) := by
  unfold NState.tree
  simp only [RTree.crossingsKI]
  rw [← RForest.crossT_ki, RForest.crossT_flat, RForest.trees_ofTrees', List.flatMap_append]
  simp [List.flatMap_map, RTree.crossT, List.map_flatMap]

theorem NState.tree_readouts (σ : NState) : σ.tree.readoutsKND = σ.reads := by
  unfold NState.tree
  simp only [RTree.readoutsKND]
  rw [RForest.readouts_flat, RForest.trees_ofTrees', List.flatMap_append]
  simp [List.flatMap_map, RTree.readoutsKND]

theorem Record.withState_cross (R : Record) (σ : NState) (L : List (List ℕ × List (List RItem) × ℕ)) :
    Record.crossingItems (R.withState σ L) = σ.cross.map fun c => (c.1, c.2.1) := by
  unfold Record.crossingItems; rw [Record.withState_trees]; simp [NState.tree_crossingsKN]

theorem Record.withState_invs (R : Record) (σ : NState) (L : List (List ℕ × List (List RItem) × ℕ)) :
    Record.crossingInvs (R.withState σ L) = σ.cross.map fun c => (c.1, c.2.2) := by
  unfold Record.crossingInvs; rw [Record.withState_trees]; simp [NState.tree_crossingsKI]

theorem Record.withState_reads (R : Record) (σ : NState) (L : List (List ℕ × List (List RItem) × ℕ)) :
    Record.readoutItems (R.withState σ L) = σ.reads := by
  unfold Record.readoutItems; rw [Record.withState_trees]; simp [NState.tree_readouts]

/-! ## Records with the same crossings and readout leaves -/

/-- **Two records with the same diagram data**: the same program, expressions and readings, and trees with the same
crossings, passages and readout leaves. -/
structure Record.SameItems (r r' : Record) : Prop where
  program : r'.program = r.program
  exprs : r'.exprs = r.exprs
  faces : r'.faces = r.faces
  forms : r'.forms = r.forms
  cross : ∀ x, x ∈ Record.crossingItems r' ↔ x ∈ Record.crossingItems r
  reads : ∀ x, x ∈ Record.readoutItems r' ↔ x ∈ Record.readoutItems r
  invs : ∀ κ, (Record.crossingInvs r').lookup κ = (Record.crossingInvs r).lookup κ

section Same

variable {Cat K} {r r' : Record} (h : Record.SameItems r r')
include h

theorem Record.SameItems.same : Record.SameContents r r' where
  program := h.program
  exprs := h.exprs
  faces := by rw [h.faces]
  content f := by unfold Record.faceContent; rw [h.faces]
  forms := h.forms

theorem Record.SameItems.itemLen (q : ℕ) : Record.itemLen Cat r' q = Record.itemLen Cat r q := by
  unfold Record.itemLen; rw [h.program]

theorem Record.SameItems.readoutPairs : Record.readoutPairs Cat r' = Record.readoutPairs Cat r := by
  funext p d
  induction d generalizing p with
  | zero => funext off; rfl
  | succ d ih =>
    funext off
    simp only [Record.readoutPairs, h.program, h.itemLen, ih]

theorem Record.SameItems.sideDual (κ c : ℕ) : Record.sideDual r' κ c = Record.sideDual r κ c := by
  unfold Record.sideDual; rw [h.invs]

theorem Record.SameItems.readingSlots (f : ℕ) : Record.readingSlots Cat r' f = Record.readingSlots Cat r f := by
  unfold Record.readingSlots; rw [h.faces]; simp only [h.itemLen]

/-- **Records with the same diagram data have the same diagram.** -/
theorem runIso_sameItems : Record.RunIso Cat K r r' id (fun _ => id) (fun _ => id) (fun _ => True) where
  same := h.same
  inv _ := rfl
  content _ _ := rfl
  letter x hx := by
    cases x with
    | content f y =>
      simp only [id, Record.WLetter, h.same.faces, contentTagged_of_same h.same, h.program] at hx ⊢; exact hx
    | side κ c k => simp only [id, Record.WLetter, h.cross, h.reads, h.itemLen] at hx ⊢; exact hx
  join a b hab := by
    refine Relation.EqvGen.rel _ _ ?_
    cases a with
    | content f y =>
      cases b with
      | content f' y' =>
        simp only [id, Record.WJoin, h.same.faces, contentTagged_of_same h.same, h.program] at hab ⊢; exact hab
      | side κ c k =>
        simp only [id, Record.WJoin, h.same.faces, contentTagged_of_same h.same, h.program,
          h.readingSlots] at hab ⊢; exact hab
    | side κ c k =>
      cases b with
      | content f' y' => simp [Record.WJoin] at hab
      | side κ' c' k' =>
        simp only [id, Record.WJoin, h.cross, h.reads, h.itemLen, h.readoutPairs] at hab ⊢; exact hab
  join' a b hab := by
    refine Relation.EqvGen.rel _ _ ?_
    cases a with
    | content f y =>
      cases b with
      | content f' y' =>
        simp only [id, Record.WJoin, h.same.faces, contentTagged_of_same h.same, h.program] at hab ⊢; exact hab
      | side κ c k =>
        simp only [id, Record.WJoin, h.same.faces, contentTagged_of_same h.same, h.program,
          h.readingSlots] at hab ⊢; exact hab
    | side κ c k =>
      cases b with
      | content f' y' => simp [Record.WJoin] at hab
      | side κ' c' k' =>
        simp only [id, Record.WJoin, h.cross, h.reads, h.itemLen, h.readoutPairs] at hab ⊢; exact hab
  wend x hx := by
    cases x with
    | content f y => simp only [id, Record.WEnd, h.same.faces, contentTagged_of_same h.same] at hx ⊢; exact hx
    | side κ c k => simp only [id, Record.WEnd, h.reads, h.itemLen, h.readoutPairs] at hx ⊢; exact hx
  wend' x hx := by
    cases x with
    | content f y => simp only [id, Record.WEnd, h.same.faces, contentTagged_of_same h.same] at hx ⊢; exact hx
    | side κ c k => simp only [id, Record.WEnd, h.reads, h.itemLen, h.readoutPairs] at hx ⊢; exact hx
  occ q _ p x hx := by
    cases x with
    | content f y =>
      simp only [id, Record.WOcc, h.same.faces, contentTagged_of_same h.same, h.program] at hx ⊢; exact hx
    | side κ c k =>
      simp only [id, Record.WOcc, h.cross, h.reads, h.itemLen, h.program, h.sideDual] at hx ⊢; exact hx
  occ' q _ p x hx := by
    cases x with
    | content f y =>
      simp only [id, Record.WOcc, h.same.faces, contentTagged_of_same h.same, h.program] at hx ⊢; exact hx
    | side κ c k =>
      simp only [id, Record.WOcc, h.cross, h.reads, h.itemLen, h.program, h.sideDual] at hx ⊢; exact hx
  shared q := by
    refine sharedLeaf_congr h.program h.exprs (fun p => ?_) q
    rw [mem_itemNodes, mem_itemNodes]
    unfold Record.allItems
    simp only [h.faces, h.cross, h.reads]
  sideAux κ k ha := ⟨κ, k, rfl, by simp only [Record.WSideAux, h.reads, h.itemLen, h.readoutPairs, h.program] at ha ⊢; exact ha⟩
  sideStart κ k ha := ⟨κ, k, rfl, by simp only [Record.WSideStart, h.reads, h.itemLen, h.readoutPairs, h.program] at ha ⊢; exact ha⟩
  sideStart' κ k ha := ⟨κ, k, rfl, by simp only [Record.WSideStart, h.reads, h.itemLen, h.readoutPairs, h.program] at ha ⊢; exact ha⟩
  block' q _ B hB := by
    cases B with
    | content f X =>
      simp only [id, Record.WBlockAt, h.same.faces, contentTagged_of_same h.same, h.program] at hB ⊢; exact hB
    | side κ c off rev =>
      simp only [id, Record.WBlockAt, h.cross, h.reads, h.program, h.sideDual] at hB ⊢; exact hB
  step q _ B B' hB hB' hs := by
    refine Relation.EqvGen.rel _ _ ⟨?_, ?_, ?_⟩
    · cases B with
      | content f X =>
        simp only [id, Record.WBlockAt, h.same.faces, contentTagged_of_same h.same, h.program] at hB ⊢; exact hB
      | side κ c off rev =>
        simp only [id, Record.WBlockAt, h.cross, h.reads, h.program, h.sideDual] at hB ⊢; exact hB
    · cases B' with
      | content f X =>
        simp only [id, Record.WBlockAt, h.same.faces, contentTagged_of_same h.same, h.program] at hB' ⊢; exact hB'
      | side κ c off rev =>
        simp only [id, Record.WBlockAt, h.cross, h.reads, h.program, h.sideDual] at hB' ⊢; exact hB'
    · cases B with
      | content f X =>
        cases B' with
        | content f' X' =>
          simp only [id, Record.WStep, contentTagged_of_same h.same, h.program] at hs ⊢; exact hs
        | side κ c off rev =>
          simp only [id, Record.WStep, Record.wLetter, h.itemLen, h.program] at hs ⊢
          intro p hp
          have := hs p hp
          simp only [Record.WJoin, h.same.faces, contentTagged_of_same h.same, h.program,
            h.readingSlots] at this ⊢
          exact this
      | side κ c off rev =>
        cases B' with
        | content f' X' => simp [Record.WStep] at hs
        | side κ' c' off' rev' =>
          simp only [id, Record.WStep, Record.wLetter, h.itemLen] at hs ⊢
          intro p hp
          have := hs p hp
          simp only [Record.WJoin, h.cross, h.reads, h.itemLen, h.readoutPairs] at this ⊢
          exact this
  backFwd _ _ B _ := Relation.EqvGen.refl _
  newLeaf _ h' := absurd trivial h'
  newRibbons _ _ h' := absurd trivial h'
  newChains _ _ h' := absurd trivial h'

end Same

/-- **Records with the same diagram data keep the invariant together.** -/
theorem plusInv_sameItems {r r' : Record} (h : Record.SameItems r r') (hr : PlusInv Cat K r) : PlusInv Cat K r' :=
  plusInv_of_runIso (runIso_sameItems h) hr

end SymPlGH.Paper.Section14Record
