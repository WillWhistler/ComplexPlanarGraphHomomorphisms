module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedFormStages

/-!
# The runs of the form of the merged content of the shaded bigon (Lemma 14.9(a), Lemma 14.23)

The pipeline of the merged content (`Record.sbPipe`) on the scratch record: the two contents rotated past their items
and wrapped in the cups of their strings, each a stage on its face that keeps the form of the other face
(`SbStage`); the juxtaposition of the second with the first (`Record.juxtStage`, the juxtaposition being
`Record.mgJuxt`); the first face taken out; the result rotated past its items and closed at the removed crossings,
again stages. So in every record `R` extending the record after the pipeline, whose nodes have their expansions and
with the runs through rotations and gathering maps, the form of the merged content has the runs of its map against
its node, from those of the forms of the two old contents, when no shared leaf occurs in the merged content; the codes
of its map are the codes of the gathering map, which name a new node, followed by those of the two old maps
(`Record.formAtX_sbPipe`). Every form after the pipeline is a form of the scratch record or names a new node.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit}
variable {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
  (ops : KitFormOps K Kt letters bank Gen)

theorem sbJuxt_eq_mgJuxt (s : Record) (fB fD : ℕ) : s.sbJuxt ops fB fD = s.mgJuxt ops fB fD := rfl

theorem dropFace_contentOf (s : Record) (j : ℕ) : (s.dropFace 0).contentOf j = s.contentOf (j + 1) := by
  simp only [Record.dropFace, Record.contentOf, List.eraseIdx_zero, List.getD_eq_getElem?_getD, List.getElem?_tail]

theorem formOfNode_eq_node {s : Record} {c : ℕ} {fm : BVForm} (h : s.formOfNode c = some fm) : fm.node = c := by
  have := List.find?_some h
  simpa using this

/-- **The form of the merged content and its runs** (see the head of the file). -/
theorem Record.formAtX_sbPipe (r : Record) (d : ℕ) {g₁ g₂ : BVForm} (hl : 1 < (r.sbScratch d).faces.length)
    (h₁ : (r.sbScratch d).formOfNode ((r.sbScratch d).contentOf 0) = some g₁)
    (h₂ : (r.sbScratch d).formOfNode ((r.sbScratch d).contentOf 1) = some g₂)
    (hne : g₁.node ≠ g₂.node) (hB : Record.FormsBelow (r.sbScratch d)) :
    ∃ fm, (r.sbPipe d ops).formOfNode ((r.sbPipe d ops).contentOf 0) = some fm ∧
      (∀ h ∈ (r.sbPipe d ops).forms, h ∈ (r.sbScratch d).forms ∨ (r.sbScratch d).exprs.length ≤ h.node) ∧
      (r.sbScratch d).Extends (r.sbPipe d ops) ∧
      ∀ R : Record, (r.sbPipe d ops).Extends R → Record.ExpOK Cat K R → Record.RotRunsAt Cat K R →
        Record.GatherRunsAt Cat K R → Record.NoShOcc Cat K R (Record.nodeTagged Cat K R fm.node) →
        Record.NoShOcc Cat K R (Record.nodeTagged Cat K R g₁.node) ∧
        Record.NoShOcc Cat K R (Record.nodeTagged Cat K R g₂.node) ∧
        (Record.FormAtX Cat K R g₁.map g₁.node → Record.FormAtX Cat K R g₂.map g₂.node →
        Record.TgtNodesAt K R g₁.node → Record.TgtNodesAt K R g₂.node →
        Record.FormAtX Cat K R fm.map fm.node ∧
          ∃ W, codesAt (Record.nodeTagged Cat K R fm.map) 0 =
            W ++ (codesAt (Record.nodeTagged Cat K R g₂.map) 0 ++ codesAt (Record.nodeTagged Cat K R g₁.map) 0) ∧
            W.Nodup ∧ ∀ x ∈ W, (r.sbScratch d).exprs.length ≤ (legOfCode x).1) := by
  set r₀ := r.sbScratch d with hr₀
  have hlt : ∀ {s : Record} {c : ℕ} {f : BVForm}, Record.FormsBelow s → s.formOfNode c = some f →
      f.node < s.exprs.length := fun hB h => (hB _ (List.mem_of_find?_eq_some h)).1
  have hcn : ∀ {s : Record} {fi : ℕ} {f : BVForm}, s.formOfNode (s.contentOf fi) = some f →
      s.contentOf fi = f.node := fun h => (formOfNode_eq_node h).symm
  -- step 1: the first content rotated
  obtain ⟨a₁, S₁⟩ := sbStage_rotItems (Cat := Cat) (K := K) ops ((r.sbRot₁ d).map r.itemOf) r₀ (by omega) h₁ hB
  set r₁ := Record.rotItems ops 0 ((r.sbRot₁ d).map r.itemOf) r₀ with hr₁
  have hg₂lt := hlt hB h₂
  obtain ⟨-, k₁⟩ := S₁.other 1 (by omega) (by rw [hcn h₂]; exact Ne.symm hne) (by rw [hcn h₂]; exact hg₂lt)
  have h₂' : r₁.formOfNode (r₁.contentOf 1) = some g₂ := by rw [k₁]; exact h₂
  -- step 2: the second content rotated
  obtain ⟨b₁, S₂⟩ := sbStage_rotItems (Cat := Cat) (K := K) ops ((r.sbRot₂ d).map r.itemOf) r₁
    (by rw [S₁.faces]; omega) h₂' S₁.below
  set r₂ := Record.rotItems ops 1 ((r.sbRot₂ d).map r.itemOf) r₁ with hr₂
  have ha₁lt := hlt S₁.below S₁.form
  have hne₁ : a₁.node ≠ g₂.node := by
    rcases S₁.grow with h | h
    · rw [h]; exact hne
    · omega
  obtain ⟨-, k₂⟩ := S₂.other 0 (by omega) (by rw [hcn S₁.form]; exact hne₁) (by rw [hcn S₁.form]; exact ha₁lt)
  have h₁' : r₂.formOfNode (r₂.contentOf 0) = some a₁ := by rw [k₂]; exact S₁.form
  -- step 3: the first content wrapped
  obtain ⟨a₂, S₃⟩ := sbStage_sbWrapF (Cat := Cat) (K := K) ops r₂ (by rw [S₂.faces, S₁.faces]; omega) h₁' S₂.below
    (r.sbLeftPieces d) (r.sbParts d).sLL.1
  set r₃ := Record.sbWrapF ops 0 (r.sbLeftPieces d) (r.sbParts d).sLL.1 r₂ with hr₃
  have hb₁lt := hlt S₂.below S₂.form
  have L1 := S₁.ext.length_le
  have L2 := S₂.ext.length_le
  have hne₂ : b₁.node ≠ a₁.node := by
    rcases S₂.grow with h | h
    · rw [h]; exact Ne.symm hne₁
    · omega
  obtain ⟨-, k₃⟩ := S₃.other 1 (by omega) (by rw [hcn S₂.form]; exact hne₂) (by rw [hcn S₂.form]; exact hb₁lt)
  have h₂'' : r₃.formOfNode (r₃.contentOf 1) = some b₁ := by rw [k₃]; exact S₂.form
  -- step 4: the second content wrapped
  obtain ⟨b₂, S₄⟩ := sbStage_sbWrapF (Cat := Cat) (K := K) ops r₃ (by rw [S₃.faces, S₂.faces, S₁.faces]; omega)
    h₂'' S₃.below (r.sbIPieces d) (r.sbParts d).sI.1
  set r₄ := Record.sbWrapF ops 1 (r.sbIPieces d) (r.sbParts d).sI.1 r₃ with hr₄
  have ha₂lt := hlt S₃.below S₃.form
  have L3 := S₃.ext.length_le
  have L4 := S₄.ext.length_le
  have hne₃ : a₂.node ≠ b₁.node := by
    rcases S₃.grow with h | h
    · rw [h]; exact Ne.symm hne₂
    · omega
  obtain ⟨-, k₄⟩ := S₄.other 0 (by omega) (by rw [hcn S₃.form]; exact hne₃) (by rw [hcn S₃.form]; exact ha₂lt)
  have h₁'' : r₄.formOfNode (r₄.contentOf 0) = some a₂ := by rw [k₄]; exact S₃.form
  have hne₄ : b₂.node ≠ a₂.node := by
    rcases S₄.grow with h | h
    · rw [h]; exact Ne.symm hne₃
    · omega
  have hfl₄ : 1 < r₄.faces.length := by rw [S₄.faces, S₃.faces, S₂.faces, S₁.faces]; exact hl
  -- step 5: the juxtaposition
  obtain ⟨J, hJ, hBJ, -, HJ⟩ := Record.juxtStage (Cat := Cat) (K := K) ops r₄ hfl₄ S₄.form h₁'' hne₄ S₄.below
  set r₄' := r₄.mgJuxt ops 1 0 with hr₄'
  have hu₄ := Record.mgJuxt_eq ops r₄ S₄.form h₁''
  set r₅ := r₄'.dropFace 0 with hr₅
  have hJ₅ : r₅.formOfNode (r₅.contentOf 0) = some J := by
    rw [hr₅, dropFace_contentOf]; exact hJ
  have hB₅ : Record.FormsBelow r₅ := hBJ
  have hfl₄' : r₄'.faces.length = r₄.faces.length := by
    rw [hr₄', hu₄]; simp only [List.length_modify, Record.pushExprs_faces]
  have hfl₅ : 0 < r₅.faces.length := by
    show 0 < (r₄'.faces.eraseIdx 0).length
    rw [List.length_eraseIdx]; split <;> omega
  have he₅ : r₄'.Extends r₅ := ⟨⟨[], (List.append_nil _).symm⟩, ⟨[], (List.append_nil _).symm⟩⟩
  -- step 6: the rotation to the reading
  obtain ⟨c₁, S₆⟩ := sbStage_rotItems (Cat := Cat) (K := K) ops
    ((match (r.sbParts d).sI.1 with | some p => [Item.node p true] | none => []) ++ (r.sbRest₂ d).map r.itemOf)
    r₅ hfl₅ hJ₅ hB₅
  set r₆ := Record.rotItems ops 0
    ((match (r.sbParts d).sI.1 with | some p => [Item.node p true] | none => []) ++ (r.sbRest₂ d).map r.itemOf) r₅
    with hr₆
  -- step 7: the closings
  obtain ⟨c₂, S₇⟩ := sbStage_sbCloses (Cat := Cat) (K := K) (r.sb d).program
    (NormStep.stubs (r.sbParts d).steps) (r.sbReading₀ d) r₆ (by rw [S₆.faces]; exact hfl₅) S₆.form S₆.below
  have hpipe : r.sbPipe d ops = Record.sbCloses (r.sb d).program 0 (NormStep.stubs (r.sbParts d).steps)
      (r.sbReading₀ d) r₆ := rfl
  have L5 : r₄.exprs.length ≤ r₅.exprs.length := (Record.extends_mgJuxt ops r₄ 1 0).length_le
  have L6 := S₆.ext.length_le
  have hext₄₅ : r₄.Extends r₅ := (Record.extends_mgJuxt ops r₄ 1 0).trans_mg he₅
  have hext₀₄ : r₀.Extends r₄ := S₁.ext.trans_mg (S₂.ext.trans_mg (S₃.ext.trans_mg S₄.ext))
  refine ⟨c₂, by rw [hpipe]; exact S₇.form, ?_, ?_, ?_⟩
  · -- the forms after the pipeline
    intro h hh
    rw [hpipe] at hh
    have up : ∀ {s : Record}, r₀.exprs.length ≤ s.exprs.length → ∀ h, (h ∈ s.forms ∨ s.exprs.length ≤ h.node) →
        (h ∈ s.forms → h ∈ r₀.forms ∨ r₀.exprs.length ≤ h.node) →
        h ∈ r₀.forms ∨ r₀.exprs.length ≤ h.node := by
      intro s hs h H hm
      rcases H with H | H
      · exact hm H
      · exact .inr (le_trans hs H)
    have F₁ : ∀ h ∈ r₁.forms, h ∈ r₀.forms ∨ r₀.exprs.length ≤ h.node := S₁.forms
    have F₂ : ∀ h ∈ r₂.forms, h ∈ r₀.forms ∨ r₀.exprs.length ≤ h.node := fun h hh =>
      up L1 h (S₂.forms h hh) (F₁ h)
    have F₃ : ∀ h ∈ r₃.forms, h ∈ r₀.forms ∨ r₀.exprs.length ≤ h.node := fun h hh =>
      up (le_trans L1 L2) h (S₃.forms h hh) (F₂ h)
    have F₄ : ∀ h ∈ r₄.forms, h ∈ r₀.forms ∨ r₀.exprs.length ≤ h.node := fun h hh =>
      up (le_trans L1 (le_trans L2 L3)) h (S₄.forms h hh) (F₃ h)
    have F₅ : ∀ h ∈ r₅.forms, h ∈ r₀.forms ∨ r₀.exprs.length ≤ h.node := by
      intro h hh
      change h ∈ r₄'.forms at hh
      rw [hr₄', hu₄] at hh
      obtain ⟨h₀, hh₀, rfl⟩ := List.mem_map.mp hh
      have hm₀ := (List.mem_filter.mp hh₀).1
      split
      · exact .inr (by simp only; omega)
      · exact F₄ h₀ hm₀
    have F₆ : ∀ h ∈ r₆.forms, h ∈ r₀.forms ∨ r₀.exprs.length ≤ h.node := fun h hh =>
      up (le_trans L1 (le_trans L2 (le_trans L3 (le_trans L4 L5)))) h (S₆.forms h hh) (F₅ h)
    exact up (le_trans L1 (le_trans L2 (le_trans L3 (le_trans L4 (le_trans L5 L6))))) h (S₇.forms h hh) (F₆ h)
  · rw [hpipe]; exact hext₀₄.trans_mg (hext₄₅.trans_mg (S₆.ext.trans_mg S₇.ext))
  · intro R hR hE RA GA hsh
    rw [hpipe] at hR
    have R₆ : r₆.Extends R := S₇.ext.trans_mg hR
    have R₅ : r₅.Extends R := S₆.ext.trans_mg R₆
    have R₄' : r₄'.Extends R := he₅.trans_mg R₅
    have R₄ : r₄.Extends R := (Record.extends_mgJuxt ops r₄ 1 0).trans_mg R₄'
    have R₃ : r₃.Extends R := S₄.ext.trans_mg R₄
    have R₂ : r₂.Extends R := S₃.ext.trans_mg R₃
    have R₁ : r₁.Extends R := S₂.ext.trans_mg R₂
    obtain ⟨n₇, x₇⟩ := S₇.runs R hR hE RA
    obtain ⟨n₆, x₆⟩ := S₆.runs R R₆ hE RA
    obtain ⟨nJ, xJ⟩ := HJ R R₄' hE GA
    obtain ⟨n₄, x₄⟩ := S₄.runs R R₄ hE RA
    obtain ⟨n₃, x₃⟩ := S₃.runs R R₃ hE RA
    obtain ⟨n₂, x₂⟩ := S₂.runs R R₂ hE RA
    obtain ⟨n₁, x₁⟩ := S₁.runs R R₁ hE RA
    have sh₆ := n₇ hsh
    have shJ := n₆ sh₆
    obtain ⟨shb₂, sha₂⟩ := nJ shJ
    have sha₁ := n₃ sha₂
    have shb₁ := n₄ shb₂
    refine ⟨n₁ sha₁, n₂ shb₁, fun X₁ X₂ T₁ T₂ => ?_⟩
    obtain ⟨Xa₁, Ta₁, ca₁⟩ := x₁ X₁ T₁ sha₁
    obtain ⟨Xb₁, Tb₁, cb₁⟩ := x₂ X₂ T₂ shb₁
    obtain ⟨Xa₂, Ta₂, ca₂⟩ := x₃ Xa₁ Ta₁ sha₂
    obtain ⟨Xb₂, Tb₂, cb₂⟩ := x₄ Xb₁ Tb₁ shb₂
    obtain ⟨XJ, TJ, W, cJ, hW, hWg⟩ := xJ Xb₂ Xa₂ Tb₂ Ta₂
    obtain ⟨Xc₁, Tc₁, cc₁⟩ := x₆ XJ TJ sh₆
    obtain ⟨Xc₂, -, cc₂⟩ := x₇ Xc₁ Tc₁ hsh
    refine ⟨Xc₂, W, ?_, hW, fun x hx => ?_⟩
    · rw [cc₂, cc₁, cJ, cb₂, cb₁, ca₂, ca₁]
    · rw [hWg x hx]; exact le_trans L1 (le_trans L2 (le_trans L3 L4))

end SymPlGH.Paper.Section14Record
