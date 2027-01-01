module

public import SymPlGH.Paper.Section14RecordMoveShadedLeafPipe
public import SymPlGH.Paper.Section14RecordContentCloseStep

/-!
# The pipeline of the shaded doubled leaf on a scratch record (proof of Lemma 14.23, `Boxes`)

The node with its form that the operation of the shaded doubled leaf carries through its pipeline is read as the
content of the face `iW` of a scratch record with the faces `F`, with the stored forms `forms₀` and the form of the node
(`Record.slScratch`). Each step of the pipeline is then an operation on the contents of the faces: a rotation by one
item is `rotItemFace` (`slRotItem_scratch`), a cup is `cupFace` (`cupAtStep_scratch`), a closing is `sbClose`
(`closeStep_scratch`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}

/-- **The scratch record of a node with its form**: the content of the face `iW` is the node, and the stored forms
are `forms₀` and the form. -/
def Record.slScratch (F : List (List ℕ × List (List RItem) × ℕ)) (iW : ℕ) (forms₀ : List BVForm)
    (rf : Record × BVForm) : Record :=
  { rf.1 with faces := F.modify iW (fun f => (f.1, f.2.1, rf.2.node)), forms := forms₀ ++ [rf.2] }

theorem slScratch_contentOf {F : List (List ℕ × List (List RItem) × ℕ)} {iW : ℕ} {forms₀ : List BVForm} {rf : Record × BVForm} (hW : iW < F.length) :
    (Record.slScratch F iW forms₀ rf).contentOf iW = rf.2.node := by
  unfold Record.contentOf Record.slScratch
  simp only
  rw [List.getD_eq_getElem _ _ (by simpa using hW), List.getElem_modify]
  simp

theorem slScratch_formOf {F : List (List ℕ × List (List RItem) × ℕ)} {iW : ℕ} {forms₀ : List BVForm} {rf : Record × BVForm} (hW : iW < F.length)
    (hn : ∀ g ∈ forms₀, g.node ≠ rf.2.node) :
    (Record.slScratch F iW forms₀ rf).formOfNode ((Record.slScratch F iW forms₀ rf).contentOf iW) = some rf.2 := by
  rw [slScratch_contentOf hW]
  unfold Record.formOfNode Record.slScratch
  simp only
  rw [List.find?_append, List.find?_eq_none.mpr (fun g hg => by simpa using hn g hg)]
  simp

theorem setForm_scratch (forms₀ : List BVForm) (f g : BVForm) (hn : ∀ h ∈ forms₀, h.node ≠ f.node) :
    (forms₀ ++ [f]).map (fun h => if h.node = f.node then g else h) = forms₀ ++ [g] := by
  rw [List.map_append]
  simp only [List.map_cons, List.map_nil, ↓reduceIte]
  congr 1
  conv_rhs => rw [← List.map_id forms₀]
  exact List.map_congr_left fun h hh => by simp [hn h hh]

theorem modify_modify_content_sl (faces : List (List ℕ × List (List RItem) × ℕ)) (i a b : ℕ) :
    (faces.modify i fun f => (f.1, f.2.1, a)).modify i (fun f => (f.1, f.2.1, b)) =
      faces.modify i fun f => (f.1, f.2.1, b) := by
  apply List.ext_getElem (by simp)
  intro n h₁ h₂
  simp only [List.getElem_modify]
  split <;> rfl

/-- **A rotation by one item is a rotation of the content of the face `iW` of the scratch record.** -/
theorem slRotItem_scratch (ops : KitFormOps K Kt letters bank Gen) {F : List (List ℕ × List (List RItem) × ℕ)} {iW : ℕ} {forms₀ : List BVForm}
    {rf : Record × BVForm} (hW : iW < F.length) (hn : ∀ g ∈ forms₀, g.node ≠ rf.2.node) (x : ℕ × Bool) :
    Record.slScratch F iW forms₀ (slRotItem ops x rf) =
      (Record.slScratch F iW forms₀ rf).rotItemFace ops iW (.node x.1 x.2) := by
  obtain ⟨p, inv⟩ := x
  cases inv
  · show _ = ((Record.slScratch F iW forms₀ rf).pushWord (.dual p)).rotFace ops iW _ _
    unfold Record.rotFace
    have hfo : ((Record.slScratch F iW forms₀ rf).pushWord (.dual p)).formOfNode
        (((Record.slScratch F iW forms₀ rf).pushWord (.dual p)).contentOf iW) = some rf.2 :=
      slScratch_formOf (rf := ({ rf.1 with program := rf.1.program ++ [.dual p] }, rf.2)) hW hn
    rw [hfo]
    have hk : ((rf.1.program ++ [WordNode.dual p]).word rf.1.program.length).length = (rf.1.program.word p).length := by
      rw [word_snoc]; simp [WordNode.read, length_dualWord']
    unfold Record.slScratch slRotItem slNearNode
    simp only [Bool.false_eq_true, ↓reduceIte, Record.setForm, Record.setContent, Record.pushWord,
      pushExprs_eq_with, modify_modify_content_sl]
    rw [setForm_scratch _ _ _ hn, hk]
    rfl
  · show _ = (Record.slScratch F iW forms₀ rf).rotFace ops iW _ _
    unfold Record.rotFace
    rw [slScratch_formOf hW hn]
    unfold Record.slScratch slRotItem slNearNode
    simp only [↓reduceIte, Record.setForm, Record.setContent, pushExprs_eq_with, modify_modify_content_sl]
    rw [setForm_scratch _ _ _ hn]
    rfl

/-- **A closing is a closing of the content of the face `iW` of the scratch record**, against the string of the
node `p` or of its dual. -/
theorem closeStep_scratch {F : List (List ℕ × List (List RItem) × ℕ)} {iW : ℕ} {forms₀ : List BVForm} {rf : Record × BVForm} (hW : iW < F.length)
    (hn : ∀ g ∈ forms₀, g.node ≠ rf.2.node) (k p : ℕ) (inv : Bool) :
    Record.slScratch F iW forms₀ (closeStep k (slNearNode rf.1.program p inv).1
        ({ rf.1 with program := (slNearNode rf.1.program p inv).2 }, rf.2)) =
      (Record.slScratch F iW forms₀ rf).sbClose iW k p (!inv) := by
  cases inv
  · rw [Record.sbClose]
    simp only [Bool.not_false, ↓reduceIte]
    have hfo : ({ Record.slScratch F iW forms₀ rf with
        program := (Record.slScratch F iW forms₀ rf).program ++ [.dual p] } : Record).formOfNode
        (({ Record.slScratch F iW forms₀ rf with
          program := (Record.slScratch F iW forms₀ rf).program ++ [.dual p] } : Record).contentOf iW) = some rf.2 :=
      slScratch_formOf (rf := ({ rf.1 with program := rf.1.program ++ [.dual p] }, rf.2)) hW hn
    rw [hfo]
    unfold Record.slScratch slNearNode closeStep
    simp only [Bool.false_eq_true, ↓reduceIte, Record.setForm, Record.setContent, pushExprs_eq_with,
      modify_modify_content_sl]
    rw [setForm_scratch _ _ _ hn]
  · rw [Record.sbClose]
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rw [slScratch_formOf hW hn]
    unfold Record.slScratch slNearNode closeStep
    simp only [↓reduceIte, Record.setForm, Record.setContent, pushExprs_eq_with, modify_modify_content_sl]
    rw [setForm_scratch _ _ _ hn]

/-- **A cup is a cup placed in the content of the face `iW` of the scratch record.** -/
theorem cupAtStep_scratch {F : List (List ℕ × List (List RItem) × ℕ)} {iW : ℕ} {forms₀ : List BVForm} {rf : Record × BVForm} (hW : iW < F.length)
    (hn : ∀ g ∈ forms₀, g.node ≠ rf.2.node) (k P : ℕ) :
    Record.slScratch F iW forms₀ (cupAtStep k P rf) = (Record.slScratch F iW forms₀ rf).cupFace P iW k := by
  unfold Record.cupFace
  rw [slScratch_formOf hW hn]
  unfold Record.slScratch cupAtStep
  simp only [Record.setForm, Record.setContent, pushExprs_eq_with, modify_modify_content_sl]
  rw [setForm_scratch _ _ _ hn]
  rfl

end SymPlGH.Paper.Section14Record
