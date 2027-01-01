module

public import SymPlGH.Paper.Section14RecordMoveShadedCornersPreFaces
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedStubsUnread
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedOtherCover
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedMergedSteps
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedAt

/-!
# The faces after the shaded bigon are covered, but for the merged face with one content unstepped
(proof of Lemma 14.23)

At a record of the run where the shaded bigon applies (`SbAt`), the faces away from the bigon are covered after the
move (`Record.sbF_otherCover`, with the pieces `SbAt.preFaces_pieces` and the unread removals
`SbAt.preFaces_stubsUnread`), and the merged face is covered unless no last step is made and one of the two old
contents is taken by no step (`Record.sbF_mergedCover'`). So the record after the move is covered as soon as the
merged face is covered in that case (`Record.sbF_faceCover_of`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item
open SymPlGH.Paper.Section14OpenUnmarked

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit} {Kt : OpenKit} {letters : List ℕ}
  {decs : Bool → List ℕ} {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ}

/-- **The case of the merged face with one old content taken by no step and no last step.** -/
def Record.SbMergedBare (Cat : PlusCatalogue P) (K : RecordKit) (r : Record) (d : ℕ) (R : Record) (z : ℕ) : Prop :=
  ∃ (x₁ x₂ y₁ y₂ : CExpr P.R.signature) (t₁ t₂ u₁ u₂ : List Item),
    Record.ExpAt Cat K R (r.sbF₁ d).2.2 x₁ t₁ ∧ Record.ExpAt Cat K R (r.sbF₂ d).2.2 x₂ t₂ ∧
    SbSteps Cat R.program (x₁, t₁) (y₁, u₁) ∧ SbSteps Cat R.program (x₂, t₂) (y₂, u₂) ∧
    Record.ExpAt Cat K R z (.tensor y₂ y₁) (u₂ ++ u₁) ∧
    ((y₁, u₁) = (x₁, t₁) ∨ (y₂, u₂) = (x₂, t₂))

/-- **The record after the shaded bigon is covered when its merged face is covered in the bare case.** -/
theorem Record.sbF_faceCover_of {nm : Naming} {D : Type} [Fintype D] [DecidableEq D] {r : Record} {d : ℕ}
    {e : D ≃ Fin r.graph.count} {st : OState D} {ds : List D} {c e₀ : D}
    (h : SbAt Kt K letters decs PM r d nm e st ds c e₀)
    (ops : KitFormOps K Kt letters (kbank K) (kgen K)) (hrot : ops.rotInv = true)
    (hdim : K.A.dim = Kt.dim) (PL : PassLaws Kt letters) (M : MapClosure K.A.dim letters (kgen K))
    (hbl : ∀ σ b, kbank K σ b → (K.wire b).1 ∈ letters)
    (hCat : Cat.FlatRename) (hNew : Cat.FlatNew) (hK : K.DetachedLocal) (hF : Cat.FlatCat)
    (hWL : ∀ ws, Cat.WordsListed ws) (hOW : ∀ ws, Cat.OldWords ws)
    (hP : PlusInv Cat K r) (hFC : FaceCover Cat K r) (hP' : PlusInv Cat K (r.sbF d ops))
    (hbare : Record.SbMergedBare Cat K r d (r.sbF d ops) ((r.sbPipe d ops).contentOf 0) →
      FaceCoverAt (Cat := Cat) (K := K) (r.sbF d ops) (r.sbMi d)) :
    FaceCover Cat K (r.sbF d ops) := by
  obtain ⟨hI', hfs', hG⟩ := h.runInv hK hdim PL ops hrot M hbl
  have hS' : StageInv K letters (r.sbF d ops) := hI'.stageInv hG.on
  have hO := Record.sbF_otherCover ops h.run h.shape hCat hNew hK hF hP hFC hI'.backward h.preFaces_pieces
    h.preFaces_stubsUnread
  have hM := Record.sbF_mergedCover' ops hCat hK h.run h.on h.forms h.faceShape hP.covered (hWL _) (hOW _) hS'
    (hWL _) (hOW _) hP'.covered
  intro f hf
  by_cases hfm : f = r.sbMi d
  · subst hfm
    rcases hM with hM | hM
    · exact hM
    · exact hbare hM
  · exact hO f hf hfm

end SymPlGH.Paper.Section14Record
