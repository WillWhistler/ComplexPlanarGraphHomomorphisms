module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedBareRots
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedCoverAssembly

/-!
# The expansion of the bare merged content of the shaded bigon (proof of Lemma 14.23)

When no crossing is removed and no rotation to the reading is made (`Record.sbBare_shape`), the string of `I` has no
node, the second content is wrapped in nothing, and the merged content is the juxtaposition of the two contents after
their steps. Its expansion is the juxtaposition of the expansions of the two old contents, the second rotated past its
items, the first rotated past its items and then wrapped in the cup of the trees of the left side
(`Record.sbBare_exp`). A rotation past a nonempty list of items and a wrap make the expression larger; so when the
expansion of an old content stays in the juxtaposition, its content is rotated past no item, and the first content is
wrapped in nothing (`Record.sbBare_unstepped₁`, `Record.sbBare_unstepped₂`).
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

theorem Record.sbBare_sI {r : Record} {d : ℕ}
    (h6 : (match (r.sbParts d).sI.1 with | some p => [Item.node p true] | none => []) ++
      (r.sbRest₂ d).map r.itemOf = []) : (r.sbParts d).sI.1 = none ∧ r.sbRest₂ d = [] := by
  cases hs : (r.sbParts d).sI.1 with
  | none =>
    rw [hs] at h6
    simp only [List.nil_append, List.map_eq_nil_iff] at h6
    exact ⟨rfl, h6⟩
  | some p => rw [hs] at h6; simp at h6

/-- **The expansion of the bare merged content**: the juxtaposition of the second old content rotated past its items
and of the first old content rotated past its items and wrapped in the cup of the trees of the left side. -/
theorem Record.sbBare_exp (hCat : Cat.FlatRename) (hK : K.DetachedLocal) {r : Record} {d : ℕ}
    (hI : RunInv K r) (hon : ∀ p < r.program.length, MagicBlocks.OnWord letters (r.program.word p))
    (hfs : r.FormsSound K Kt) (hFS : SBFaceShape r d) (hcov : r.Covered Cat K) (hl : Cat.WordsListed r.program)
    (hold : Cat.OldWords r.program) (hst : NormStep.stubs (r.sbParts d).steps = [])
    (h6 : (match (r.sbParts d).sI.1 with | some p => [Item.node p true] | none => []) ++
      (r.sbRest₂ d).map r.itemOf = [])
    {R : Record} (hR : (r.sbPipe d ops).Extends R) (hT : R.WellTyped K) :
    ∃ (x₁ x₂ a₁ a₂ y₁ : CExpr P.R.signature) (t₁ t₂ b₁ b₂ u₁ : List Item),
      Record.ExpAt Cat K R (r.sbF₁ d).2.2 x₁ t₁ ∧ Record.ExpAt Cat K R (r.sbF₂ d).2.2 x₂ t₂ ∧
      Relation.ReflTransGen (SbRot Cat R.program) (x₁, t₁) (a₁, b₁) ∧
      ((r.sbRot₁ d).map r.itemOf ≠ [] → sizeOf x₁ < sizeOf a₁) ∧
      SbSteps Cat R.program (a₁, b₁) (y₁, u₁) ∧ ((r.sbParts d).sLL.1 ≠ none → sizeOf a₁ < sizeOf y₁) ∧
      ((r.sbParts d).sLL.1 = none → y₁ = a₁ ∧ u₁ = b₁) ∧
      Relation.ReflTransGen (SbRot Cat R.program) (x₂, t₂) (a₂, b₂) ∧
      ((r.sbRot₂ d).map r.itemOf ≠ [] → sizeOf x₂ < sizeOf a₂) ∧
      Record.ExpAt Cat K R ((r.sbPipe d ops).contentOf 0) (.tensor a₂ y₁) (b₂ ++ u₁) := by
  obtain ⟨hsI, -⟩ := Record.sbBare_sI h6
  have hS : StageInv K letters r := hI.stageInv hon
  have hm₁ := sbF₁_mem hFS
  have hm₂ := sbF₂_mem hFS
  set r₀ := r.sbScratch d with hr₀
  have hn₀ : ∀ h ∈ r₀.forms, h.node < r₀.exprs.length := fun h hh => (hfs.1 h hh).1
  have hfl₀ : 2 ≤ r₀.faces.length := by show 2 ≤ (r.sbF₁ d :: r.sbF₂ d :: r.sbRestFaces d).length; simp
  have hc₀ : r₀.contentOf 0 = (r.sbF₁ d).2.2 := rfl
  have hc₁ : r₀.contentOf 1 = (r.sbF₂ d).2.2 := rfl
  have hF₀ : r₀.Found 0 := by
    obtain ⟨g, hg, hgn⟩ := hfs.2 _ hm₁
    exact (r₀.found_iff 0).mpr ⟨g, hg, hgn.trans hc₀.symm⟩
  have hF₁ : r₀.Found 1 := by
    obtain ⟨g, hg, hgn⟩ := hfs.2 _ hm₂
    exact (r₀.found_iff 1).mpr ⟨g, hg, hgn.trans hc₁.symm⟩
  have hne₀ : r₀.contentOf 1 ≠ r₀.contentOf 0 := by
    rw [hc₀, hc₁]
    intro h
    apply hFS.ne
    have hnd := hI.contentsFree.1
    have e₁ : r.sbF₁ d = r.faces[SymPlGH.Paper.Section14Record.faceOf r (r.graph.sbQ d)]'hFS.i₁_lt := by
      show r.faces.getD _ _ = _; rw [List.getD_eq_getElem _ _ hFS.i₁_lt]
    have e₂ : r.sbF₂ d = r.faces[SymPlGH.Paper.Section14Record.faceOf r (r.graph.sbP d)]'hFS.i₂_lt := by
      show r.faces.getD _ _ = _; rw [List.getD_eq_getElem _ _ hFS.i₂_lt]
    rw [e₁, e₂] at h
    have h' : (r.faces.map fun f => f.2.2)[SymPlGH.Paper.Section14Record.faceOf r (r.graph.sbP d)]'
        (by simpa using hFS.i₂_lt) = (r.faces.map fun f => f.2.2)[SymPlGH.Paper.Section14Record.faceOf r
          (r.graph.sbQ d)]'(by simpa using hFS.i₁_lt) := by simpa using h
    exact ((List.Nodup.getElem_inj_iff hnd).mp h').symm
  -- the two rotations
  set r₁ := Record.rotItems ops 0 ((r.sbRot₁ d).map r.itemOf) r₀ with hr₁
  have A₁ := Record.FaceRotE.rotItems (Cat := Cat) (K := K) ops 0 ((r.sbRot₁ d).map r.itemOf) hn₀ (by omega)
  have K₁ := Record.FaceKeep.rotItems (Cat := Cat) (K := K) ops 0 ((r.sbRot₁ d).map r.itemOf) hn₀ (by omega)
  have hF₁₀ : r₁.Found 0 := K₁.found hF₀
  have hF₁₁ : r₁.Found 1 := K₁.foundOther 1 (by decide) hne₀ hF₁
  have hne₁ : r₁.contentOf 1 ≠ r₁.contentOf 0 := Record.FaceKeep.distinct hn₀ A₁.faceStepE K₁ (by decide) hne₀ hF₁
  set r₂ := Record.rotItems ops 1 ((r.sbRot₂ d).map r.itemOf) r₁ with hr₂
  have A₂ := Record.FaceRotE.rotItems (Cat := Cat) (K := K) ops 1 ((r.sbRot₂ d).map r.itemOf) A₁.nodes
    (by rw [A₁.faces]; omega)
  have K₂ := Record.FaceKeep.rotItems (Cat := Cat) (K := K) ops 1 ((r.sbRot₂ d).map r.itemOf) A₁.nodes
    (by rw [A₁.faces]; omega)
  have hF₂₁ : r₂.Found 1 := K₂.found hF₁₁
  have hF₂₀ : r₂.Found 0 := K₂.foundOther 0 (by decide) hne₁.symm hF₁₀
  have hne₂ : r₂.contentOf 0 ≠ r₂.contentOf 1 :=
    Record.FaceKeep.distinct A₁.nodes A₂.faceStepE K₂ (by decide) hne₁.symm hF₁₀
  have hfl₂ : 2 ≤ r₂.faces.length := by rw [A₂.faces, A₁.faces]; omega
  -- the wrap of the first content
  set r₃ := Record.sbWrapF ops 0 (r.sbLeftPieces d)
    (r.sbParts d).sLL.1 r₂ with hr₃
  have A₃ := Record.FaceStepE.sbWrapF (Cat := Cat) (K := K) ops A₂.nodes 0
    (r.sbLeftPieces d) (r.sbParts d).sLL.1
  have K₃ := Record.FaceKeep.sbWrapF (Cat := Cat) (K := K) ops A₂.nodes (fi := 0)
    (lt_of_lt_of_le Nat.zero_lt_two hfl₂)
    (r.sbLeftPieces d) (r.sbParts d).sLL.1
  have hF₃₀ : r₃.Found 0 := K₃.found hF₂₀
  have hF₃₁ : r₃.Found 1 := K₃.foundOther 1 (by decide) hne₂.symm hF₂₁
  -- the wrap of the second content is none
  set r₄ := Record.sbWrapF ops 1 (r.sbIPieces d) (r.sbParts d).sI.1 r₃ with hr₄
  have e₄ : r₄ = r₃ := by rw [hr₄, hsI]; rfl
  have hfl₃ : 1 < r₃.faces.length := lt_of_lt_of_le Nat.one_lt_two (le_of_le_of_eq hfl₂ A₃.faces.symm)
  obtain ⟨J₁, -, J₃, J₄⟩ := Record.sbJuxt_exp (Cat := Cat) (K := K) ops A₃.nodes hfl₃ hF₃₁ hF₃₀
  set r₅ := (r₃.sbJuxt ops 1 0).dropFace 0 with hr₅
  have hpipe : r.sbPipe d ops = r₅ := by
    show Record.sbCloses (r.sb d).program 0 (NormStep.stubs (r.sbParts d).steps) (r.sbReading₀ d)
      (Record.rotItems ops 0
        ((match (r.sbParts d).sI.1 with | some p => [Item.node p true] | none => []) ++ (r.sbRest₂ d).map r.itemOf)
        ((r₄.sbJuxt ops 1 0).dropFace 0)) = r₅
    rw [hst, h6, e₄]; rfl
  rw [hpipe] at hR ⊢
  -- in `R`
  have E₄' : (r₃.sbJuxt ops 1 0).Extends R :=
    (extends_of_program (s := r₃.sbJuxt ops 1 0) (s' := r₅) ⟨[], (List.append_nil _).symm⟩ rfl).trans_mg hR
  have E₃ : r₃.Extends R := J₁.trans_mg E₄'
  have E₂ : r₂.Extends R := A₃.ext.trans_mg E₃
  have E₁ : r₁.Extends R := A₂.ext.trans_mg E₂
  have E₀ : r₀.Extends R := A₁.ext.trans_mg E₁
  have Er : r.Extends R := (extends_of_program (s := r) (s' := r₀) (Record.sb_extends hI d).program rfl).trans_mg E₀
  -- the two old contents
  obtain ⟨its₁, hits₁, -⟩ := hS.contentItems _ hm₁
  obtain ⟨its₂, hits₂, -⟩ := hS.contentItems _ hm₂
  have lt₁ : (r.sbF₁ d).2.2 < r.exprs.length := by
    obtain ⟨g, hg, hgn⟩ := hfs.2 _ hm₁; rw [← hgn]; exact (hfs.1 g hg).1
  have lt₂ : (r.sbF₂ d).2.2 < r.exprs.length := by
    obtain ⟨g, hg, hgn⟩ := hfs.2 _ hm₂; rw [← hgn]; exact (hfs.1 g hg).1
  obtain ⟨⟨x₁, hx₁⟩, hl₁⟩ := plusAt_old Cat K hCat hK hS hcov hl hold Er lt₁
  obtain ⟨⟨x₂, hx₂⟩, hl₂⟩ := plusAt_old Cat K hCat hK hS hcov hl hold Er lt₂
  have X₁ : Record.ExpAt Cat K R (r.sbF₁ d).2.2 x₁ its₁.flatten := ⟨hx₁, by rw [hl₁]; exact hits₁⟩
  have X₂ : Record.ExpAt Cat K R (r.sbF₂ d).2.2 x₂ its₂.flatten := ⟨hx₂, by rw [hl₂]; exact hits₂⟩
  -- the face of the first content
  obtain ⟨a₁, b₁, sa₁, ga₁, ha₁⟩ := A₁.exp R E₁ hT x₁ its₁.flatten (by rw [hc₀]; exact X₁)
  have ha₁' : Record.ExpAt Cat K R (r₂.contentOf 0) a₁ b₁ := by rw [A₂.other 0 (by decide)]; exact ha₁
  -- the face of the second content
  have X₂' : Record.ExpAt Cat K R (r₁.contentOf 1) x₂ its₂.flatten := by
    rw [A₁.other 1 (by decide), hc₁]; exact X₂
  obtain ⟨a₂, b₂, sa₂, ga₂, ha₂⟩ := A₂.exp R E₂ hT x₂ its₂.flatten X₂'
  have ha₂' : Record.ExpAt Cat K R (r₃.contentOf 1) a₂ b₂ := by rw [A₃.other 1 (by decide)]; exact ha₂
  -- the wrap of the first content
  have hwrap : ∃ y₁ u₁, SbSteps Cat R.program (a₁, b₁) (y₁, u₁) ∧
      ((r.sbParts d).sLL.1 ≠ none → sizeOf a₁ < sizeOf y₁) ∧ ((r.sbParts d).sLL.1 = none → y₁ = a₁ ∧ u₁ = b₁) ∧
      Record.ExpAt Cat K R (r₃.contentOf 0) y₁ u₁ := by
    rw [hr₃]
    cases hL : (r.sbParts d).sLL.1 with
    | none =>
      refine ⟨a₁, b₁, Relation.ReflTransGen.refl, fun h => absurd rfl h, fun _ => ⟨rfl, rfl⟩, ?_⟩
      exact ha₁'
    | some p =>
      set c₂ := Record.sbCupsP 0 r₂.program
        (r.sbLeftPieces d) 0 r₂ with hc₂
      have C₁ := Record.FaceStepE.sbCupsP (Cat := Cat) (K := K) 0 r₂.program
        (r.sbLeftPieces d) 0 A₂.nodes
      have KC := Record.FaceKeep.sbCupsP (Cat := Cat) (K := K) 0 r₂.program
        (r.sbLeftPieces d) 0 A₂.nodes
        (lt_of_lt_of_le Nat.zero_lt_two hfl₂)
      have C₂ := Record.FaceRotE.rotItems (Cat := Cat) (K := K) ops 0 [Item.node p false] C₁.nodes
        (lt_of_lt_of_le Nat.zero_lt_two (le_of_le_of_eq hfl₂ C₁.faces.symm))
      have E₃' : (Record.rotItems ops 0 [Item.node p false] c₂).Extends R := by
        have e : Record.sbWrapF ops 0 (r.sbLeftPieces d)
            (some p) r₂ = Record.rotItems ops 0 [Item.node p false] c₂ := rfl
        rw [← e, ← hL]; exact E₃
      obtain ⟨c, v, sc, hc⟩ := C₁.exp R (C₂.ext.trans_mg E₃') hT a₁ b₁ ha₁'
      obtain ⟨y₁, u₁, sy, gy, hy⟩ := C₂.exp R E₃' hT c v hc
      refine ⟨y₁, u₁, sc.trans (sbSteps_of_sbRots sy), fun _ => ?_, fun h => absurd h (by simp), hy⟩
      have l₁ := sizeOf_le_of_sbSteps sc
      have l₂ := gy ⟨by simp, KC.found hF₂₀⟩
      simp only at l₁; omega
  obtain ⟨y₁, u₁, sy₁, gy₁, ey₁, hy₁⟩ := hwrap
  -- the juxtaposition
  have hJ := J₄ R E₄' hT a₂ b₂ y₁ u₁ ha₂' hy₁
  have hJ' : Record.ExpAt Cat K R (r₅.contentOf 0) (.tensor a₂ y₁) (b₂ ++ u₁) := by
    rw [hr₅, Record.dropFace_contentOf_zero]; exact hJ
  exact ⟨x₁, x₂, a₁, a₂, y₁, its₁.flatten, its₂.flatten, b₁, b₂, u₁, X₁, X₂, sa₁,
    fun h => ga₁ ⟨h, hF₀⟩, sy₁, gy₁, ey₁, sa₂, fun h => ga₂ ⟨h, hF₁₁⟩, hJ'⟩

/-! ## The unstepped contents -/

theorem eq_of_sbRots_size {ws : WordProgram} {a b : CExpr P.R.signature × List Item}
    (h : Relation.ReflTransGen (SbRot Cat ws) a b) (hs : sizeOf b.1 ≤ sizeOf a.1) : b = a := by
  rcases Relation.ReflTransGen.cases_tail h with e | ⟨c, hc, hcb⟩
  · exact e
  · have l₁ := sizeOf_le_of_sbRots hc
    have l₂ := sizeOf_lt_of_sbRot hcb
    omega

theorem Record.expAt_unique {R : Record} {c : ℕ} {x x' : CExpr P.R.signature} {t t' : List Item}
    (h : Record.ExpAt Cat K R c x t) (h' : Record.ExpAt Cat K R c x' t') : x = x' ∧ t = t' := by
  have e1 := h.1.symm.trans h'.1
  have e2 := h.2.symm.trans h'.2
  simp only [Option.some.injEq, Prod.mk.injEq] at e1 e2
  exact ⟨e1, e2.2⟩

/-- **The bare merged content with an old content kept**: when the merged content expands to the juxtaposition of the
two stepped old contents and one of them is kept, the first content is rotated past no item and wrapped in nothing
when it is the kept one, and the second content is rotated past no item when it is the kept one. -/
theorem Record.sbBare_unstepped (hCat : Cat.FlatRename) (hK : K.DetachedLocal) {r : Record} {d : ℕ}
    (hI : RunInv K r) (hon : ∀ p < r.program.length, MagicBlocks.OnWord letters (r.program.word p))
    (hfs : r.FormsSound K Kt) (hFS : SBFaceShape r d) (hcov : r.Covered Cat K) (hl : Cat.WordsListed r.program)
    (hold : Cat.OldWords r.program) (hT : (r.sbF d ops).WellTyped K)
    (hb : Record.SbMergedBare Cat K r d (r.sbF d ops) ((r.sbPipe d ops).contentOf 0)) :
    NormStep.stubs (r.sbParts d).steps = [] ∧ (r.sbParts d).sI.1 = none ∧ r.sbRest₂ d = [] ∧
    ∃ (x₁ x₂ a₁ a₂ : CExpr P.R.signature) (t₁ t₂ b₁ b₂ : List Item),
      Record.ExpAt Cat K (r.sbF d ops) (r.sbF₁ d).2.2 x₁ t₁ ∧ Record.ExpAt Cat K (r.sbF d ops) (r.sbF₂ d).2.2 x₂ t₂ ∧
      Relation.ReflTransGen (SbRot Cat (r.sbF d ops).program) (x₁, t₁) (a₁, b₁) ∧
      Relation.ReflTransGen (SbRot Cat (r.sbF d ops).program) (x₂, t₂) (a₂, b₂) ∧
      ((r.sbParts d).sLL.1 = none →
        Record.ExpAt Cat K (r.sbF d ops) ((r.sbPipe d ops).contentOf 0) (.tensor a₂ a₁) (b₂ ++ b₁)) ∧
      ((a₁, b₁) = (x₁, t₁) → (r.sbRot₁ d).map r.itemOf = []) ∧
      ((a₂, b₂) = (x₂, t₂) → (r.sbRot₂ d).map r.itemOf = []) ∧
      (((a₁, b₁) = (x₁, t₁) ∧ (r.sbParts d).sLL.1 = none) ∨ (a₂, b₂) = (x₂, t₂)) := by
  obtain ⟨x₁', x₂', y₁', y₂', t₁', t₂', u₁', u₂', X₁', X₂', -, -, Z', hk⟩ := hb
  have hR : (r.sbPipe d ops).Extends (r.sbF d ops) := ⟨⟨[], (List.append_nil _).symm⟩, ⟨[], (List.append_nil _).symm⟩⟩
  obtain ⟨hst, h6⟩ := Record.sbBare_shape (Cat := Cat) ops hI hfs hFS Z'
  obtain ⟨hsI, hr₂⟩ := Record.sbBare_sI h6
  obtain ⟨x₁, x₂, a₁, a₂, y₁, t₁, t₂, b₁, b₂, u₁, X₁, X₂, sa₁, ga₁, sy₁, gy₁, ey₁, sa₂, ga₂, Z⟩ :=
    Record.sbBare_exp (Cat := Cat) ops hCat hK hI hon hfs hFS hcov hl hold hst h6 hR hT
  obtain ⟨e₁, f₁⟩ := Record.expAt_unique X₁ X₁'
  obtain ⟨e₂, f₂⟩ := Record.expAt_unique X₂ X₂'
  obtain ⟨eZ, fZ⟩ := Record.expAt_unique Z Z'
  simp only [CExpr.tensor.injEq] at eZ
  obtain ⟨ea₂, ey₁'⟩ := eZ
  subst e₁ f₁ e₂ f₂ ea₂ ey₁'
  have la₁ := sizeOf_le_of_sbRots sa₁
  have la₂ := sizeOf_le_of_sbRots sa₂
  have ly₁ := sizeOf_le_of_sbSteps sy₁
  simp only at la₁ la₂ ly₁
  have r₁ : (a₁, b₁) = (x₁, t₁) → (r.sbRot₁ d).map r.itemOf = [] := by
    intro e
    rw [Prod.mk.injEq] at e
    by_contra hne; have := ga₁ hne; rw [e.1] at this; omega
  have r₂ : (a₂, b₂) = (x₂, t₂) → (r.sbRot₂ d).map r.itemOf = [] := by
    intro e
    rw [Prod.mk.injEq] at e
    by_contra hne; have := ga₂ hne; rw [e.1] at this; omega
  refine ⟨hst, hsI, hr₂, x₁, x₂, a₁, a₂, t₁, t₂, b₁, b₂, X₁, X₂, sa₁, sa₂, fun hL => ?_, r₁, r₂, ?_⟩
  · obtain ⟨rfl, rfl⟩ := ey₁ hL; exact Z
  rcases hk with hk | hk
  · rw [Prod.mk.injEq] at hk
    obtain ⟨hy, -⟩ := hk
    have h₂ : (r.sbParts d).sLL.1 = none := by
      by_contra hne; have := gy₁ hne; rw [hy] at this; omega
    left
    exact ⟨eq_of_sbRots_size sa₁ (by rw [hy] at ly₁; simp only; omega), h₂⟩
  · rw [Prod.mk.injEq] at hk
    obtain ⟨hy, -⟩ := hk
    right
    exact eq_of_sbRots_size sa₂ (by rw [hy])

end SymPlGH.Paper.Section14Record
