module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafRunsTangleBlocksBoxInputs
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafRunsTangleBlocksNewNodes
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafRunsTangleBlocksNewLetters

/-!
# A tree put into a box keeps the runs, from the facts of the box (Lemma 14.40, (R3); Lemma 14.22)

A tree of a record put into a box (`Record.treeBoxed`) keeps the runs of the diagram (`Record.treeBoxed_runLink_of_box`)
given the facts of the record (the tree at its place with distinct keys and its slots on the program, its items read
by the readings, fresh keys for its items, the expansions of the nodes and the nodes of its items), the facts of the
box as `coarseBox_treeBoxed_inputs` and `treeBoxed_inputs_of_facts` give them, the ports of the target of the box read
item by item (`Record.BoxPorts`), the chains of the nodes from `n₀` on through the box, the codes of the markers of the
box distinct and apart from those of the faces, and no occurrence of a letter from `n₀` on in the faces, in the box or
at the nodes of the items.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit}

namespace Record

variable {r : Record} {i root : ℕ} {t : RTree} {kf : ℕ → ℕ} {c : ℕ}

/-- **A tree put into a box keeps the runs, from the facts of the box** (see the head of the file). -/
theorem treeBoxed_runLink_of_box (hi : r.vertexTrees[i]? = some (root, t))
    (hkeys : (r.trees.flatMap RTree.keys).Nodup) (hslot : SlotOK r t) (hback : Backward r.program)
    (hread : ∀ f, f < r.faces.length → ∀ it ∈ Record.faceReading (r.faces.getD f ([], [], 0)), it.key ∈ t.keys →
      ∃ it' ∈ t.ritems, it'.key = it.key ∧ it'.sideCode = it.sideCode)
    (hinj : ∀ j j', j < t.ritems.length → j' < t.ritems.length → kf j = kf j' → j = j')
    (hfk : ∀ j, j < t.ritems.length → kf j ∉ r.trees.flatMap RTree.keys)
    (hfr : ∀ j, j < t.ritems.length → ∀ f, f < r.faces.length →
      ∀ it ∈ Record.faceReading (r.faces.getD f ([], [], 0)), it.key ≠ kf j)
    (hla : Cat.LettersApart) (htr : Cat.TransColour) (hE : Record.ExpOK Cat K r)
    (hnodes : ∀ p, p ∈ Record.itemNodes (r.treeBoxed i t kf c) ↔ p ∈ Record.itemNodes r)
    {n₀ : ℕ} (hn₀ : n₀ ≤ r.program.length)
    (hbox : ∃ (π : TPt → TPt) (ta : List Item),
      Tangle (Cat.plusProgram r.program) (Record.nodeTagged Cat K r c) 0 π ∧
      (runSrc (Cat.plusProgram r.program) (Record.nodeTagged Cat K r c) 0).length = 0 ∧
      (runTgt (Cat.plusProgram r.program) (Record.nodeTagged Cat K r c) 0).length = mapTreeLen Cat r.program t ∧
      (∀ j, j < mapTreeLen Cat r.program t → (match mapTreePart Cat r.program t j with
        | some j' => π (.t j) = .t j'
        | none => ∃ x, π (.t j) = .e x)) ∧
      r.exprLegs K c = some ([], ta) ∧
      itemsWord r.program ta = mapTreeWord r.program t ∧
      ∀ (R' : Record) (i' : ℕ) (kf' : ℕ → ℕ), R'.program = r.program → R'.exprs = r.exprs →
        ∀ (wp : ℕ → ℕ × Bool), Record.BoxPorts Cat R' t wp n₀ →
        (∀ j, j < t.ritems.length → (Record.crossingInvs (R'.treeBoxed i' t kf' c)).lookup (kf' j) =
          some (!Record.sideDual R' (tItem t j).key (tItem t j).sideCode)) →
        (∀ j, j < t.ritems.length → (tItem t j).node < R'.program.length) →
        boxPortList t wp = Cat.ports R'.program ta →
        (∀ q, n₀ ≤ q → q < R'.program.length → ∀ B B',
          Record.WBlockAt Cat K (R'.treeBoxed i' t kf' c) q B →
          Record.WBlockAt Cat K (R'.treeBoxed i' t kf' c) q B' →
          Record.WChainLinked Cat K (R'.treeBoxed i' t kf' c) q B B') →
        Record.TreeBox Cat K R' (R'.treeBoxed i' t kf' c) t kf' π →
        Record.TreeBoxBlocks Cat K R' (R'.treeBoxed i' t kf' c) t kf' n₀)
    (wp : ℕ → ℕ × Bool) (hP : Record.BoxPorts Cat r t wp n₀)
    (hW : ∀ ta, r.exprLegs K c = some ([], ta) → boxPortList t wp = Cat.ports r.program ta)
    (hN : PlusRunInvW Cat K r → ∀ π, Record.TreeBox Cat K r (r.treeBoxed i t kf c) t kf π → ∀ q, n₀ ≤ q →
      q < r.program.length → ∀ B B',
      Record.WBlockAt Cat K (r.treeBoxed i t kf c) q B → Record.WBlockAt Cat K (r.treeBoxed i t kf c) q B' →
      Record.WChainLinked Cat K (r.treeBoxed i t kf c) q B B')
    (hcbox : ∀ e e', e ∈ markers (Record.nodeTagged Cat K r c) → e' ∈ markers (Record.nodeTagged Cat K r c) →
      e.2.1 = e'.2.1 → e = e')
    (hcdisj : ∀ f, f < r.faces.length → ∀ e ∈ markers (Record.nodeTagged Cat K r (Record.faceContent r f)),
      ∀ e' ∈ markers (Record.nodeTagged Cat K r c), e.2.1 ≠ e'.2.1)
    (hnew : ∀ q, n₀ ≤ q → (∃ c o, r.program.getD q .empty = .letter c o) →
      (∀ f, f < r.faces.length → ∀ p x,
        ¬ OccLetter (Cat.plusProgram r.program) (Record.nodeTagged Cat K r (Record.faceContent r f))
          (Cat.flatAddr r.program q) p x) ∧
      (∀ B, ¬ OccAtO Cat r.program (Record.nodeTagged Cat K r c) 0 (Cat.flatAddr r.program q) B) ∧
      (∀ p', ((∃ κ, (κ, p') ∈ Record.crossingItems r) ∨ (∃ κ d, (κ, p', d) ∈ Record.readoutItems r) ∨
          ∃ j, j < t.ritems.length ∧ p' = (tItem t j).node) →
        ∀ b, portOccs (Cat.plusProgram r.program) (Cat.flatAddr r.program q) (Cat.flatAddr r.program p', b) = [])) :
    Record.RunLink Cat K r (r.treeBoxed i t kf c) := by
  obtain ⟨π, ta, htang, hsrc, htgt, hpair, hlm, hw, hB⟩ := hbox
  have hlm' : (r.treeBoxed i t kf c).exprLegs K c = some ([], ta) := by
    rw [exprLegs_eq_of K (Record.treeBoxed_program (r := r) (i := i) (t := t) (kf := kf) (c := c))
      (Record.treeBoxed_exprs (r := r) (i := i) (t := t) (kf := kf) (c := c))]
    exact hlm
  refine Record.treeBoxed_runLink hi hkeys hslot hback hread hinj hfk hfr htang hsrc htgt hpair hla htr hE hlm' hw
    hnodes (fun hr => Record.treeBoxed_codes hr.codes hcbox hcdisj) hn₀
    (fun hr H => hB r i kf rfl rfl wp hP (fun j hj => treeBoxed_lookup_fresh hi hinj hfk hj)
      (fun j hj => slotOK_ritems_lt t hslot _ (tItem_mem hj)) (hW ta hlm) (hN hr π H) H)
    (fun q hq hl p x => ?_)
  obtain ⟨h1, h2, h3⟩ := hnew q hq hl
  exact Record.treeBoxed_noWOcc hi h1 h2 h3 p x

end Record

end SymPlGH.Paper.Section14Record
