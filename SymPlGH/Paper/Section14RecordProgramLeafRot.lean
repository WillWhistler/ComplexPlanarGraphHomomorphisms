module

public import SymPlGH.Paper.Section14RecordProgramLeafSteps
public import SymPlGH.Paper.Section14RecordProgramRotItems
public import SymPlGH.Paper.Section14RecordLeafCloseItems

/-!
# The rotations and closings item by item of the shaded doubled leaf by machines (proof of Lemma 14.23)

A rotation of a node with its form by one item (`slRotItem`) is the rotation of the content of a face by that item
(`Record.rotItemFace`) on a record with one face, whose content is the node, and one stored form, the given one
(`slScratch`, `rotItemFace_scratch`). So the rotation by the letters of a list of items (`slRotItems`) is computed by
the machine of the rotations of a face by items (`RotMachines.rotItemsP`) on that record (`slRotItemsP_run`). The
closing of the string of a list of items against its dual (`slCloseItems`) is a map over its items
(`slCloseItems_eq`), computed by `slCloseItemsP` on every input.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH.Record SymPlGH SymPlGH.NativeOwner
open SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Decision.Even.Open
open SymPlGH.Record.Direct.CompileProg (ifProgram ifProgram_run)
open SymPlGH.Record.Direct.CoreProg (mapWithProgram mapWithProgram_run inProgram inProgram_run natProgram natProgram_run lengthProgram lengthProgram_run
  entProgram entProgram_run eqP eqP_run enumProgram enumProgram_run flatMapWithProgram flatMapWithProgram_run dropP dropP_run wordLens word_length
  nodeLen)
open SymPlGH.Evaluation.Odd.Record.EvenProg (appP appP_run singleProgram singleProgram_run addP addP_run getDP getDP_run)

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}

/-! ## The rotations as rotations of a face -/

theorem length_foldl_lens (ws : WordProgram) : ∀ acc : List ℕ,
    (ws.foldl (fun acc w => acc ++ [nodeLen acc w]) acc).length = acc.length + ws.length := by
  induction ws with
  | nil => intro acc; simp
  | cons w ws ih => intro acc; rw [List.foldl_cons, ih]; simp; omega

theorem word_dual_snoc_length (ws : WordProgram) (p : ℕ) :
    ((ws ++ [(WordNode.dual p : WordNode ℕ ℕ)]).word ws.length).length = (ws.word p).length := by
  rw [word_length, word_length]
  have e : wordLens (ws ++ [(WordNode.dual p : WordNode ℕ ℕ)]) = wordLens ws ++ [nodeLen (wordLens ws) (.dual p)] := by
    simp [wordLens, List.foldl_append]
  have hl : (wordLens ws).length = ws.length := by
    rw [wordLens, length_foldl_lens]; simp
  rw [e, ← hl, List.getD_append_right _ _ _ _ le_rfl, Nat.sub_self]
  rfl

/-- **The record of one face holding a node with its form.** -/
def slScratch (r : Record) (f : BVForm) : Record := { r with faces := [([], [], f.node)], forms := [f] }

/-- The record and the form read back from the record of one face. -/
def slUnscratch (r s : Record) : Record × BVForm :=
  ({ s with faces := r.faces, forms := r.forms }, s.forms.headD ⟨0, none, none, 0⟩)

theorem rotItemFace_scratch (ops : KitFormOps K Kt letters bank Gen) (r : Record) (f : BVForm) (x : ℕ × Bool) :
    (slScratch r f).rotItemFace ops 0 (.node x.1 x.2) =
      slScratch (slRotItem ops x (r, f)).1 (slRotItem ops x (r, f)).2 := by
  obtain ⟨p, inv⟩ := x
  cases inv
  · have hk := word_dual_snoc_length r.program p
    simp only [Record.rotItemFace, slRotItem, slNearNode, Bool.false_eq_true, if_false, Record.rotFace,
      Record.formOfNode, Record.contentOf, Record.pushWord, slScratch]
    simp [Record.setForm, Record.setContent, Record.pushExprs_eq_with, rotateForm, hk]
    rfl
  · simp only [Record.rotItemFace, slRotItem, slNearNode, if_true, Record.rotFace, Record.formOfNode,
      Record.contentOf, slScratch]
    simp [Record.setForm, Record.setContent, Record.pushExprs_eq_with, rotateForm]
    rfl

theorem rotItems_scratch (ops : KitFormOps K Kt letters bank Gen) : ∀ (l : List (ℕ × Bool)) (r : Record) (f : BVForm),
    Record.rotItems ops 0 (l.map fun x => .node x.1 x.2) (slScratch r f) =
      slScratch (slRotItems ops l (r, f)).1 (slRotItems ops l (r, f)).2
  | [], r, f => rfl
  | x :: l, r, f => by
    rw [List.map_cons, Record.rotItems, rotItemFace_scratch, rotItems_scratch ops l, slRotItems]

theorem slRotItem_faces (ops : KitFormOps K Kt letters bank Gen) (x : ℕ × Bool) (rf : Record × BVForm) :
    (slRotItem ops x rf).1.faces = rf.1.faces ∧ (slRotItem ops x rf).1.forms = rf.1.forms := by
  simp [slRotItem, Record.pushExprs_eq_with]

theorem slRotItems_faces (ops : KitFormOps K Kt letters bank Gen) : ∀ (l : List (ℕ × Bool)) (rf : Record × BVForm),
    (slRotItems ops l rf).1.faces = rf.1.faces ∧ (slRotItems ops l rf).1.forms = rf.1.forms
  | [], rf => ⟨rfl, rfl⟩
  | x :: l, rf => by
    rw [slRotItems]
    obtain ⟨h1, h2⟩ := slRotItems_faces ops l (slRotItem ops x rf)
    obtain ⟨h3, h4⟩ := slRotItem_faces ops x rf
    exact ⟨h1.trans h3, h2.trans h4⟩

/-- **The rotation item by item, read back from the record of one face.** -/
theorem slRotItems_eq_scratch (ops : KitFormOps K Kt letters bank Gen) (l : List (ℕ × Bool)) (r : Record)
    (f : BVForm) :
    slRotItems ops l (r, f) =
      slUnscratch r (Record.rotItems ops 0 (l.map fun x => .node x.1 x.2) (slScratch r f)) := by
  rw [rotItems_scratch]
  obtain ⟨h1, h2⟩ := slRotItems_faces ops l (r, f)
  simp only at h1 h2
  simp only [slUnscratch, slScratch, List.headD_cons]
  refine Prod.ext ?_ rfl
  rw [← h1, ← h2]

section Machines

variable {ops : KitFormOps K Kt letters bank Gen} {scale : ℕ → ℕ} (M : LeafMachines ops scale) (Wb : ℕ)
variable {J : Type} {eJ : BitEncoding J}

/-- The record of one face, by a machine. -/
def slScratchP (r : Program J Record eJ recordData) (f : Program J BVForm eJ bvformBits) :
    Program J Record eJ recordData :=
  recordP (graphP r) (vertexTreesP r) (stretchesP r)
    (singleProgram ((constant _ LNB []).fanout ((constant _ (listBitEncoding (listBitEncoding ritemBits)) []).fanout
      (fNodeP f))))
    (programP r) (exprsP r) (singleProgram f) (qP r)

@[simp] theorem slScratchP_run (r : Program J Record eJ recordData) (f : Program J BVForm eJ bvformBits) (j : J) :
    (slScratchP r f).run j = slScratch (r.run j) (f.run j) := rfl

/-- The record and the form read back, by a machine. -/
def slUnscratchP (r s : Program J Record eJ recordData) : Program J (Record × BVForm) eJ rfBits :=
  (recordP (graphP s) (vertexTreesP s) (stretchesP s) (facesP r) (programP s) (exprsP s) (formsP r) (qP s)).fanout
    (getDP (natProgram 0) (formsP s) ⟨0, none, none, 0⟩)

@[simp] theorem slUnscratchP_run (r s : Program J Record eJ recordData) (j : J) :
    (slUnscratchP r s).run j = slUnscratch (r.run j) (s.run j) := by
  simp only [slUnscratchP, Program.fanout_run, recordP_run, getDP_run, natProgram_run, formsP_run, slUnscratch]
  congr 1
  cases (s.run j).forms <;> rfl

/-- The item of a node with its passage. -/
def slNodeItemP {I : Type} {eI : BitEncoding I} (x : Program I (ℕ × Bool) eI strItemBits) : Program I Item eI itemBits :=
  castP itemBits ((constant _ BB false).fanout ((itFstP x).fanout (itSndP x))) (fun i => Item.node (x.run i).1 (x.run i).2)
    fun _ => rfl

@[simp] theorem slNodeItemP_run {I : Type} {eI : BitEncoding I} (x : Program I (ℕ × Bool) eI strItemBits) (i : I) :
    (slNodeItemP x).run i = Item.node (x.run i).1 (x.run i).2 := rfl

/-- **The rotation of a node with its form by the letters of a list of items, item by item** (`slRotItems`). -/
def slRotItemsP (l : Program J (List (ℕ × Bool)) eJ itemsBits) (r : Program J Record eJ recordData)
    (f : Program J BVForm eJ bvformBits) : Program J (Record × BVForm) eJ rfBits :=
  slUnscratchP r ((M.rot.rotItemsP Wb).comp ((slScratchP r f).fanout ((natProgram 0).fanout
    (mapWithProgram l (slNodeItemP (entProgram strItemBits))))))

theorem slRotItemsP_run (hW : ∀ s Q b, ops.rotWire s Q b ≤ Wb) (hR : ∀ R L Q, ops.rotConst R L Q ≤ Wb)
    (l : Program J (List (ℕ × Bool)) eJ itemsBits) (r : Program J Record eJ recordData)
    (f : Program J BVForm eJ bvformBits) (j : J) :
    (slRotItemsP M Wb l r f).run j = slRotItems ops (l.run j) (r.run j, f.run j) := by
  rw [slRotItems_eq_scratch]
  simp only [slRotItemsP, slUnscratchP_run, Program.comp_run, Function.comp_apply, Program.fanout_run,
    slScratchP_run, natProgram_run, mapWithProgram_run]
  rw [RotMachines.rotItemsP_run M.rot hW hR]
  simp only [slNodeItemP_run, entProgram_run]

/-! ## The closings item by item -/

/-- **The closing of the string of a list of items against its dual, item by item** (`slCloseItems`). -/
def slCloseItemsP (i₀ : Program J ℕ eJ NB) (V : Program J (List (ℕ × Bool)) eJ itemsBits)
    (r : Program J Record eJ recordData) (f : Program J BVForm eJ bvformBits) : Program J (Record × BVForm) eJ rfBits :=
  let Z : Program J (List (ℕ × ℕ × Bool)) eJ chainBits :=
    mapWithProgram V ((constant _ NB 0).fanout ((itFstP (entProgram strItemBits)).fanout (itSndP (entProgram strItemBits))))
  let n : Program J ℕ eJ NB := lengthProgram (exprsP r)
  let body : Program (ChainAt J) (List ENode) (prodBitEncoding (prodBitEncoding NB chainEntryBits) eJ)
      (listBitEncoding enodeBits) :=
    closeNodesP (chainFormP chPosP (inProgram n) (inProgram f))
      (addP (inProgram i₀) (slLettersP (chainProgP (inProgram Z) chPosP (inProgram (programP r)))
        (dropP (addP chPosP (natProgram 1)) (inProgram V))))
      (chainNearP (inProgram Z) chPosP (inProgram (programP r)) chEntP)
  (recordP (graphP r) (vertexTreesP r) (stretchesP r) (facesP r) (chainProgP Z (lengthProgram Z) (programP r))
    (appP (exprsP r) (flatMapWithProgram (enumProgram Z) body)) (formsP r) (qP r)).fanout (chainFormP (lengthProgram Z) n f)

theorem slCloseItemsP_run (i₀ : Program J ℕ eJ NB) (V : Program J (List (ℕ × Bool)) eJ itemsBits)
    (r : Program J Record eJ recordData) (f : Program J BVForm eJ bvformBits) (j : J) :
    (slCloseItemsP i₀ V r f).run j = slCloseItems (i₀.run j) (V.run j) (r.run j, f.run j) := by
  rw [slCloseItems_eq]
  have hZ : (mapWithProgram V ((constant _ NB 0).fanout ((itFstP (entProgram strItemBits)).fanout
      (itSndP (entProgram strItemBits))))).run j = itemsChain (V.run j) := by
    simp [itemsChain]
  simp only [slCloseItemsP, Program.fanout_run, recordP_run, graphP_run, vertexTreesP_run, stretchesP_run,
    facesP_run, chainProgP_run, lengthProgram_run, appP_run, exprsP_run, flatMapWithProgram_run, enumProgram_run, closeNodesP_run,
    chainFormP_run, chPosP_run, inProgram_run, addP_run, slLettersP_run, dropP_run, natProgram_run, chEntP_run,
    chainNearP_run, programP_run, formsP_run, qProgram_run, hZ]
  have hl : (itemsChain (V.run j)).length = (V.run j).length := by simp [itemsChain]
  rw [hl, List.flatMap_def, mapIdx_eq_map_enum (l := itemsChain (V.run j)) (f := fun j' z => closeNodes
    (chainForm (r.run j).exprs.length (f.run j) j') (closeItemAt (r.run j).program (i₀.run j) (V.run j) j')
    (chainNear (r.run j).program (itemsChain (V.run j)) j' z))]
  rfl

end Machines

end SymPlGH.Paper.Section14Record
