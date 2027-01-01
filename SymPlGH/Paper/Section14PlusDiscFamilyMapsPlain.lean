module

public import SymPlGH.Paper.Section14PlusDiscFamilyMapCost
public import SymPlGH.Paper.Section14RecordFormCodesTargetsGrow

/-! Operations that add no applied maps (Lemma 14.36). -/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section14Record

open SymPlGH SymPlGH.Record.Direct SymPlGH.NativeOwner SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Record.Direct.CompileProg (PB RB)
open SymPlGH.TwoSorted SymPlGH.Decision.Even.Open





theorem MapsGrow.of_plain_append {r₁ r₂ : Record} {l : List ENode}
    (he : r₂.exprs = r₁.exprs ++ l) (h : ∀ e ∈ l, e.isPlain = true) : MapsGrow r₁ r₂ :=
  MapsGrow.of_append he fun m a ha => by simpa [ENode.isPlain] using h _ ha

theorem MapsGrow.pushPlain (r : Record) {l : List ENode} (h : ∀ e ∈ l, e.isPlain = true) :
    MapsGrow r (r.pushExprs l) :=
  MapsGrow.of_plain_append (by rw [Record.pushExprs_eq]) h

theorem MapsGrow.pushExprs (r : Record) {l : List ENode} (h : ∀ m a, ENode.apply m a ∉ l) :
    MapsGrow r (r.pushExprs l) :=
  MapsGrow.of_append (by rw [Record.pushExprs_eq]) h

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}

theorem rotateNodes_noApply (ops : KitFormOps K Kt letters bank Gen) (r : Record) (f : BVForm) (p k : ℕ) :
    ∀ m a, ENode.apply m a ∉ rotateNodes ops r f p k := by
  intro m a h
  cases hf : f.right <;> cases hg : f.left <;> simp [rotateNodes, rotSideNode, hf, hg] at h

theorem rotateNodes_take_noApply (ops : KitFormOps K Kt letters bank Gen) (r : Record) (f : BVForm) (p k t : ℕ) :
    ∀ m a, ENode.apply m a ∉ (rotateNodes ops r f p k).take t :=
  fun m a h => rotateNodes_noApply ops r f p k m a (List.mem_of_mem_take h)

theorem foldl_mapsGrow {α : Type} (f : Record → α → Record) (hf : ∀ s a, MapsGrow s (f s a)) :
    ∀ (l : List α) (s : Record), MapsGrow s (l.foldl f s)
  | [], s => MapsGrow.refl s
  | a :: l, s => (hf s a).trans (foldl_mapsGrow f hf l _)

variable (ops : KitFormOps K Kt letters bank Gen)

theorem rotFace_mapsGrow (r : Record) (fi p k : ℕ) : MapsGrow r (r.rotFace ops fi p k) := by
  unfold Record.rotFace
  split
  · exact MapsGrow.refl r
  · next fm _ =>
      refine MapsGrow.of_append ?_ (rotateNodes_noApply ops r fm p k)
      simp [Record.setForm, Record.setContent, Record.pushExprs_eq]

theorem rotItemFace_mapsGrow (r : Record) (fi : ℕ) (it : Item) : MapsGrow r (r.rotItemFace ops fi it) := by
  rcases it with ⟨p, _ | _⟩ | a
  · exact MapsGrow.congr_left rfl (rotFace_mapsGrow ops _ _ _ _)
  · exact rotFace_mapsGrow ops _ _ _ _
  · exact MapsGrow.congr_left rfl (rotFace_mapsGrow ops _ _ _ _)

theorem rotItems_mapsGrow (fi : ℕ) : ∀ (its : List Item) (r : Record), MapsGrow r (Record.rotItems ops fi its r)
  | [], r => MapsGrow.refl r
  | it :: its, r => (rotItemFace_mapsGrow ops r fi it).trans (rotItems_mapsGrow fi its _)

theorem cupFace_mapsGrow (r : Record) (P fi pos : ℕ) : MapsGrow r (r.cupFace P fi pos) := by
  unfold Record.cupFace
  split
  · exact MapsGrow.refl r
  · exact MapsGrow.congr_right rfl (MapsGrow.pushPlain r (by simp [ENode.isPlain]))

theorem cupsAt_mapsGrow (P fi : ℕ) : ∀ (ps : List ℕ) (r : Record), MapsGrow r (Record.cupsAt P fi ps r)
  | [], r => MapsGrow.refl r
  | pos :: ps, r => (cupFace_mapsGrow r P fi pos).trans (cupsAt_mapsGrow P fi ps _)

theorem sbCupsP_mapsGrow (fi : ℕ) (ws : WordProgram) :
    ∀ (l : List ℕ) (pos : ℕ) (r : Record), MapsGrow r (Record.sbCupsP fi ws l pos r)
  | [], _, r => MapsGrow.refl r
  | _ :: l, pos, r => (cupFace_mapsGrow r _ fi pos).trans (sbCupsP_mapsGrow fi ws l _ _)

theorem sbWrapF_mapsGrow (fi : ℕ) (l : List ℕ) :
    ∀ (o : Option ℕ) (r : Record), MapsGrow r (Record.sbWrapF ops fi l o r)
  | none, r => MapsGrow.refl r
  | some _, r => (sbCupsP_mapsGrow fi r.program l 0 r).trans (rotItems_mapsGrow ops fi _ _)

theorem sbJuxt_mapsGrow (r : Record) (fB fD : ℕ) : MapsGrow r (r.sbJuxt ops fB fD) := by
  unfold Record.sbJuxt
  split
  · next f₁ f₂ _ _ =>
      refine MapsGrow.congr_right rfl (MapsGrow.congr_left rfl (MapsGrow.pushPlain _ ?_))
      intro e he
      rcases List.mem_append.mp he with he | he
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        subst he; rfl
      · exact juxtNodes_isPlain _ _ _ _ _ e he
  · exact MapsGrow.refl r

theorem dropFace_mapsGrow (r : Record) (fi : ℕ) : MapsGrow r (r.dropFace fi) := MapsGrow.of_exprs rfl

theorem sbClose_mapsGrow (r : Record) (fi pos p : ℕ) (dual : Bool) : MapsGrow r (r.sbClose fi pos p dual) := by
  have h₀ : MapsGrow r (if dual then ({ r with program := r.program ++ [.dual p] } : Record) else r) := by
    split <;> exact MapsGrow.of_exprs rfl
  unfold Record.sbClose
  dsimp only
  split
  · exact h₀.trans (MapsGrow.congr_right rfl (MapsGrow.pushPlain _ (by simp [ENode.isPlain])))
  · exact h₀

theorem sbCloses_mapsGrow (ws : WordProgram) (fi : ℕ) :
    ∀ (l : List (ℕ × ℕ × Bool)) (its : List RItem) (r : Record), MapsGrow r (Record.sbCloses ws fi l its r)
  | [], _, r => MapsGrow.refl r
  | (_, p, _) :: rest, _, r => (sbClose_mapsGrow r fi _ p _).trans (sbCloses_mapsGrow ws fi rest _ _)

/-! ## The shaded bigon -/

theorem Record.sbPipe_mapsGrow (r : Record) (d : ℕ) : MapsGrow r (r.sbPipe d ops) := by
  unfold Record.sbPipe
  dsimp only
  refine MapsGrow.congr_left (s := r.sbScratch d) rfl ?_
  exact (((((((rotItems_mapsGrow ops 0 _ _).trans (rotItems_mapsGrow ops 1 _ _)).trans
    (sbWrapF_mapsGrow ops 0 _ _ _)).trans (sbWrapF_mapsGrow ops 1 _ _ _)).trans
    (sbJuxt_mapsGrow ops _ 1 0)).trans (dropFace_mapsGrow _ 0)).trans (rotItems_mapsGrow ops 0 _ _)).trans
    (sbCloses_mapsGrow _ 0 _ _ _)

/-- **The shaded bigon introduces no new applications.** -/
theorem Record.sbF_mapsGrow (r : Record) (d : ℕ) : MapsGrow r (r.sbF d ops) :=
  MapsGrow.congr_right rfl (Record.sbPipe_mapsGrow ops r d)

/-! ## The contraction -/

theorem m2RotStage_mapsGrow (r : Record) (d : ℕ) : MapsGrow r (m2RotStage ops r d) := by
  unfold m2RotStage
  split_ifs
  · exact rotFace_mapsGrow ops _ _ _ _
  · exact MapsGrow.refl r

theorem m2Core_mapsGrow {r r' : Record} {d : ℕ} (h : m2Core r d = some r') : MapsGrow r r' := by
  unfold m2Core at h
  simp only [Option.some.injEq] at h
  subst h
  refine MapsGrow.of_plain_append (List.append_assoc _ _ _) fun e he => ?_
  rcases List.mem_append.1 he with he | he
  · exact cupChain_isPlain _ _ _ _ _ e he
  · exact cupChain_isPlain _ _ _ _ _ e he

theorem m2CloseStage_mapsGrow (dead : Bool) (top pos y : ℕ) (r : Record) :
    MapsGrow r (m2CloseStage dead top pos y r) := by
  unfold m2CloseStage
  cases dead
  · exact MapsGrow.refl r
  · exact MapsGrow.of_plain_append rfl (by simp [ENode.isPlain])

/-- **The contraction introduces no new applications** (Lemma 14.8 on records). -/
theorem m2Op_mapsGrow {r r' : Record} {d : ℕ} (h : m2Op ops r d = some r') : MapsGrow r r' := by
  unfold m2Op at h
  dsimp only at h
  rcases hc : m2Core (m2RotStage ops r d) d with _ | r₂
  · rw [hc] at h; exact absurd h (by simp)
  · rw [hc, Option.map_some, Option.some.injEq] at h
    subst h
    exact ((m2RotStage_mapsGrow ops r d).trans (m2Core_mapsGrow hc)).trans (m2CloseStage_mapsGrow _ _ _ _ _)

/-! ## The clearing of a vertex -/

theorem clearVertex_mapsGrow (r : Record) (x : ℕ) : MapsGrow r (r.clearVertex x) := by
  unfold Record.clearVertex
  split
  · exact MapsGrow.refl r
  · obtain ⟨l, e, s⟩ := clearFaces_tgtGrow r _ x _ r.faces (r.exprs, r.forms)
    exact MapsGrow.of_plain_append e s


end SymPlGH.Paper.Section14Record
