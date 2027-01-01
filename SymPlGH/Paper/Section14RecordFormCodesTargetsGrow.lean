module

public import SymPlGH.Paper.Section14RecordFormCodesTargets
public import SymPlGH.Paper.Section14RecordMoveScalarsClear
public import SymPlGH.Paper.Section14RecordMoveM2InvRunExprs
public import SymPlGH.Paper.Section14RecordTgtShapeRun

/-!
# The shape of the expressions for their targets under the steps on contents (proof of Lemma 14.23)

A step that appends to the expressions a block with the shape for its targets at its address grows the expressions
with that shape (`TgtGrow`); such steps compose (`TgtGrow.trans`) and keep `ExprsTgtShape`. A block without
transports, bent maps and applications has the shape (`ENode.isPlain`). The nodes of a rotation (`rotateNodes`) have
it: their transports are the two sides of the map of the rotated form that follows them. So the rotations of a
content, the cups and the closings grow the expressions with the shape, and so do the contraction (`m2Op_tgtGrow`),
the shaded bigon (`Record.sbF_tgtGrow`) and the clearing of a vertex (`clearVertex_tgtGrow`); so the contraction and
the shaded bigon keep the shape (`m2_moveSpecTgtShape`, `sbF_moveSpecTgtShape`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Open

/-! ## Plain nodes -/

/-- A node that is no transport, no bent map and no application. -/
def ENode.isPlain : ENode → Bool
  | .transport _ _ _ => false
  | .bend _ _ => false
  | .apply _ _ => false
  | _ => true

/-- **A block of plain nodes has the shape for its targets**, at every address. -/
theorem ExprsTgtBlock.of_plain (n : ℕ) {xs : List ENode} (h : ∀ e ∈ xs, e.isPlain = true) : ExprsTgtBlock n xs :=
  ExprsTgtBlock.plain n fun e he => by
    have := h e he
    refine ⟨?_, fun a k hb => ?_, fun m a ha => ?_⟩
    · cases e <;> simp_all [ENode.isPlain, ENode.isTransport]
    · subst hb; simp [ENode.isPlain] at this
    · subst ha; simp [ENode.isPlain] at this

/-! ## Growing the expressions with the shape -/

/-- **The expressions of `r'` grow those of `r` with the shape for their targets**: they are those of `r` followed by
a block with the shape at its address. -/
def TgtGrow (r r' : Record) : Prop := ∃ l, r'.exprs = r.exprs ++ l ∧ ExprsTgtBlock r.exprs.length l

namespace TgtGrow

variable {r₁ r₂ r₃ : Record}

theorem refl (r : Record) : TgtGrow r r := ⟨[], by simp, ExprsTgtBlock.nil _⟩

theorem of_exprs (h : r₂.exprs = r₁.exprs) : TgtGrow r₁ r₂ := ⟨[], by simp [h], ExprsTgtBlock.nil _⟩

theorem trans (h₁ : TgtGrow r₁ r₂) (h₂ : TgtGrow r₂ r₃) : TgtGrow r₁ r₃ := by
  obtain ⟨l₁, e₁, s₁⟩ := h₁
  obtain ⟨l₂, e₂, s₂⟩ := h₂
  refine ⟨l₁ ++ l₂, by rw [e₂, e₁, List.append_assoc], s₁.append ?_⟩
  rw [e₁, List.length_append] at s₂
  exact s₂

/-- The last step first. -/
theorem back (h₂ : TgtGrow r₂ r₃) (h₁ : TgtGrow r₁ r₂) : TgtGrow r₁ r₃ := h₁.trans h₂

theorem congr_left (h : r₂.exprs = r₁.exprs) (g : TgtGrow r₂ r₃) : TgtGrow r₁ r₃ := (of_exprs h).trans g

theorem congr_right (h : r₃.exprs = r₂.exprs) (g : TgtGrow r₁ r₂) : TgtGrow r₁ r₃ := g.trans (of_exprs h)

theorem pushExprs (r : Record) {l : List ENode} (h : ExprsTgtBlock r.exprs.length l) : TgtGrow r (r.pushExprs l) :=
  ⟨l, by rw [Record.pushExprs_eq], h⟩

theorem pushPlain (r : Record) {l : List ENode} (h : ∀ e ∈ l, e.isPlain = true) : TgtGrow r (r.pushExprs l) :=
  pushExprs r (ExprsTgtBlock.of_plain _ h)

theorem of_append {l : List ENode} (he : r₂.exprs = r₁.exprs ++ l) (h : ∀ e ∈ l, e.isPlain = true) :
    TgtGrow r₁ r₂ := ⟨l, he, ExprsTgtBlock.of_plain _ h⟩

/-- **Growing with the shape keeps the shape.** -/
theorem shape (g : TgtGrow r₁ r₂) (h : ExprsTgtShape r₁.exprs) : ExprsTgtShape r₂.exprs := by
  obtain ⟨l, e, s⟩ := g
  rw [e]; exact h.append s

end TgtGrow

theorem foldl_tgtGrow {α : Type} (f : Record → α → Record) (hf : ∀ s a, TgtGrow s (f s a)) :
    ∀ (l : List α) (s : Record), TgtGrow s (l.foldl f s)
  | [], s => TgtGrow.refl s
  | a :: l, s => (hf s a).trans (foldl_tgtGrow f hf l _)

/-! ## The nodes of a rotation -/

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}

theorem rotSideNode_isPlain_or (ops : KitFormOps K Kt letters bank Gen) (s : Bool) (Q : Word) (p : ℕ)
    (o : Option ℕ) : (rotSideNode ops s Q p o).isTransport = true ∨ (rotSideNode ops s Q p o).isPlain = true := by
  cases o <;> simp [rotSideNode, ENode.isTransport, ENode.isPlain]

/-- **The first `k` nodes of a rotation, for `k ≥ 3`, have the shape for their targets**: the two sides are read by
the map of the rotated form. -/
theorem rotateNodes_take_tgtBlock (ops : KitFormOps K Kt letters bank Gen) (r : Record) (f : BVForm) (p k : ℕ)
    (t : ℕ) (ht : 3 ≤ t) : ExprsTgtBlock r.exprs.length ((rotateNodes ops r f p k).take t) := by
  have hside : r.exprs.length ∈ ((rotateNodes ops r f p k).take t).flatMap ENode.sideRefs ∧
      r.exprs.length + 1 ∈ ((rotateNodes ops r f p k).take t).flatMap ENode.sideRefs := by
    obtain ⟨t, rfl⟩ : ∃ u, t = u + 3 := ⟨t - 3, by omega⟩
    simp [rotateNodes, ENode.sideRefs, List.take_succ_cons]
  refine ⟨fun a b hb => ?_, fun j e hj hte => ?_, fun m a ha => ?_⟩
  · have := List.mem_of_mem_take hb
    simp only [rotateNodes, List.mem_cons, List.not_mem_nil, or_false] at this
    rcases this with h | h | h | h | h
    · cases hf : f.right <;> simp [rotSideNode, hf] at h
    · cases hf : f.left <;> simp [rotSideNode, hf] at h
    all_goals cases h
  · rw [List.getElem?_take] at hj
    split at hj
    · rcases j with _ | _ | j
      · simpa using hside.1
      · simpa using hside.2
      · rcases j with _ | _ | _ | j <;> simp [rotateNodes] at hj <;> subst hj <;> simp [ENode.isTransport] at hte
    · cases hj
  · have := List.mem_of_mem_take ha
    simp only [rotateNodes, List.mem_cons, List.not_mem_nil, or_false] at this
    rcases this with h | h | h | h | h
    · cases hf : f.right <;> simp [rotSideNode, hf] at h
    · cases hf : f.left <;> simp [rotSideNode, hf] at h
    all_goals cases h

/-- **The nodes of a rotation have the shape for their targets**: the two sides are read by the map of the rotated
form. -/
theorem rotateNodes_tgtBlock (ops : KitFormOps K Kt letters bank Gen) (r : Record) (f : BVForm) (p k : ℕ) :
    ExprsTgtBlock r.exprs.length (rotateNodes ops r f p k) := by
  have := rotateNodes_take_tgtBlock ops r f p k 5 (by omega)
  rwa [List.take_of_length_le (by simp [rotateNodes])] at this

/-! ## The steps on a content -/

variable (ops : KitFormOps K Kt letters bank Gen)

theorem rotFace_tgtGrow (r : Record) (fi p k : ℕ) : TgtGrow r (r.rotFace ops fi p k) := by
  unfold Record.rotFace
  split
  · exact TgtGrow.refl r
  · next fm _ =>
      refine ⟨rotateNodes ops r fm p k, ?_, rotateNodes_tgtBlock ops _ _ _ _⟩
      simp [Record.setForm, Record.setContent, Record.pushExprs_eq]

theorem rotItemFace_tgtGrow (r : Record) (fi : ℕ) (it : Item) : TgtGrow r (r.rotItemFace ops fi it) := by
  rcases it with ⟨p, _ | _⟩ | a
  · exact TgtGrow.congr_left rfl (rotFace_tgtGrow ops _ _ _ _)
  · exact rotFace_tgtGrow ops _ _ _ _
  · exact TgtGrow.congr_left rfl (rotFace_tgtGrow ops _ _ _ _)

theorem rotItems_tgtGrow (fi : ℕ) : ∀ (its : List Item) (r : Record), TgtGrow r (Record.rotItems ops fi its r)
  | [], r => TgtGrow.refl r
  | it :: its, r => (rotItemFace_tgtGrow ops r fi it).trans (rotItems_tgtGrow fi its _)

theorem cupFace_tgtGrow (r : Record) (P fi pos : ℕ) : TgtGrow r (r.cupFace P fi pos) := by
  unfold Record.cupFace
  split
  · exact TgtGrow.refl r
  · exact TgtGrow.congr_right rfl (TgtGrow.pushPlain r (by simp [ENode.isPlain]))

theorem cupsAt_tgtGrow (P fi : ℕ) : ∀ (ps : List ℕ) (r : Record), TgtGrow r (Record.cupsAt P fi ps r)
  | [], r => TgtGrow.refl r
  | pos :: ps, r => (cupFace_tgtGrow r P fi pos).trans (cupsAt_tgtGrow P fi ps _)

theorem sbCupsP_tgtGrow (fi : ℕ) (ws : WordProgram) :
    ∀ (l : List ℕ) (pos : ℕ) (r : Record), TgtGrow r (Record.sbCupsP fi ws l pos r)
  | [], _, r => TgtGrow.refl r
  | _ :: l, pos, r => (cupFace_tgtGrow r _ fi pos).trans (sbCupsP_tgtGrow fi ws l _ _)

theorem sbWrapF_tgtGrow (fi : ℕ) (l : List ℕ) :
    ∀ (o : Option ℕ) (r : Record), TgtGrow r (Record.sbWrapF ops fi l o r)
  | none, r => TgtGrow.refl r
  | some _, r => (sbCupsP_tgtGrow fi r.program l 0 r).trans (rotItems_tgtGrow ops fi _ _)

theorem juxtNodes_isPlain (n : ℕ) (f₁ f₂ : BVForm) (g ci : ℕ) : ∀ e ∈ juxtNodes n f₁ f₂ g ci, e.isPlain = true := by
  simp [juxtNodes, ENode.isPlain]

theorem sbJuxt_tgtGrow (r : Record) (fB fD : ℕ) : TgtGrow r (r.sbJuxt ops fB fD) := by
  unfold Record.sbJuxt
  split
  · next f₁ f₂ _ _ =>
      refine TgtGrow.congr_right rfl (TgtGrow.congr_left rfl (TgtGrow.pushPlain _ ?_))
      intro e he
      rcases List.mem_append.mp he with he | he
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        subst he; rfl
      · exact juxtNodes_isPlain _ _ _ _ _ e he
  · exact TgtGrow.refl r

theorem dropFace_tgtGrow (r : Record) (fi : ℕ) : TgtGrow r (r.dropFace fi) := TgtGrow.of_exprs rfl

theorem sbClose_tgtGrow (r : Record) (fi pos p : ℕ) (dual : Bool) : TgtGrow r (r.sbClose fi pos p dual) := by
  have h₀ : TgtGrow r (if dual then ({ r with program := r.program ++ [.dual p] } : Record) else r) := by
    split <;> exact TgtGrow.of_exprs rfl
  unfold Record.sbClose
  dsimp only
  split
  · exact h₀.trans (TgtGrow.congr_right rfl (TgtGrow.pushPlain _ (by simp [ENode.isPlain])))
  · exact h₀

theorem sbCloses_tgtGrow (ws : WordProgram) (fi : ℕ) :
    ∀ (l : List (ℕ × ℕ × Bool)) (its : List RItem) (r : Record), TgtGrow r (Record.sbCloses ws fi l its r)
  | [], _, r => TgtGrow.refl r
  | (_, p, _) :: rest, _, r => (sbClose_tgtGrow r fi _ p _).trans (sbCloses_tgtGrow ws fi rest _ _)

/-! ## The shaded bigon -/

theorem Record.sbPipe_tgtGrow (r : Record) (d : ℕ) : TgtGrow r (r.sbPipe d ops) := by
  unfold Record.sbPipe
  dsimp only
  refine TgtGrow.congr_left (r₂ := r.sbScratch d) rfl ?_
  exact (((((((rotItems_tgtGrow ops 0 _ _).trans (rotItems_tgtGrow ops 1 _ _)).trans
    (sbWrapF_tgtGrow ops 0 _ _ _)).trans (sbWrapF_tgtGrow ops 1 _ _ _)).trans
    (sbJuxt_tgtGrow ops _ 1 0)).trans (dropFace_tgtGrow _ 0)).trans (rotItems_tgtGrow ops 0 _ _)).trans
    (sbCloses_tgtGrow _ 0 _ _ _)

/-- **The shaded bigon grows the expressions with the shape for their targets.** -/
theorem Record.sbF_tgtGrow (r : Record) (d : ℕ) : TgtGrow r (r.sbF d ops) :=
  TgtGrow.congr_right rfl (Record.sbPipe_tgtGrow ops r d)

/-! ## The contraction -/

theorem cupChain_isPlain (ws : WordProgram) (ps : List ℕ) (a i n : ℕ) :
    ∀ e ∈ cupChain ws ps a i n, e.isPlain = true := by
  intro e he
  obtain ⟨p, b, c, rfl⟩ := mem_cupChain ws ps a i n e he
  rfl

theorem m2RotStage_tgtGrow (r : Record) (d : ℕ) : TgtGrow r (m2RotStage ops r d) := by
  unfold m2RotStage
  split_ifs
  · exact rotFace_tgtGrow ops _ _ _ _
  · exact TgtGrow.refl r

theorem m2Core_tgtGrow {r r' : Record} {d : ℕ} (h : m2Core r d = some r') : TgtGrow r r' := by
  unfold m2Core at h
  simp only [Option.some.injEq] at h
  subst h
  refine TgtGrow.of_append (List.append_assoc _ _ _) fun e he => ?_
  rcases List.mem_append.1 he with he | he
  · exact cupChain_isPlain _ _ _ _ _ e he
  · exact cupChain_isPlain _ _ _ _ _ e he

theorem m2CloseStage_tgtGrow (dead : Bool) (top pos y : ℕ) (r : Record) :
    TgtGrow r (m2CloseStage dead top pos y r) := by
  unfold m2CloseStage
  cases dead
  · exact TgtGrow.refl r
  · exact TgtGrow.of_append rfl (by simp [ENode.isPlain])

/-- **The contraction grows the expressions with the shape for their targets** (Lemma 14.8 on records). -/
theorem m2Op_tgtGrow {r r' : Record} {d : ℕ} (h : m2Op ops r d = some r') : TgtGrow r r' := by
  unfold m2Op at h
  dsimp only at h
  rcases hc : m2Core (m2RotStage ops r d) d with _ | r₂
  · rw [hc] at h; exact absurd h (by simp)
  · rw [hc, Option.map_some, Option.some.injEq] at h
    subst h
    exact ((m2RotStage_tgtGrow ops r d).trans (m2Core_tgtGrow hc)).trans (m2CloseStage_tgtGrow _ _ _ _ _)

/-! ## The clearing of a vertex -/

theorem placeOneCup_tgtGrow (s : CupState) (c : ℕ × ℕ) :
    ∃ l, (placeOneCup s c).1 = s.1 ++ l ∧ ∀ e ∈ l, e.isPlain = true := by
  unfold placeOneCup
  split
  · exact ⟨_, rfl, by simp [ENode.isPlain]⟩
  · exact ⟨_, rfl, by simp [ENode.isPlain]⟩

theorem placeCups_tgtGrow : ∀ (cups : List (ℕ × ℕ)) (s : CupState),
    ∃ l, (placeCups s cups).1 = s.1 ++ l ∧ ∀ e ∈ l, e.isPlain = true
  | [], s => ⟨[], by simp [placeCups], by simp⟩
  | c :: cs, s => by
      obtain ⟨l₁, e₁, s₁⟩ := placeOneCup_tgtGrow s c
      obtain ⟨l₂, e₂, s₂⟩ := placeCups_tgtGrow cs (placeOneCup s c)
      refine ⟨l₁ ++ l₂, ?_, fun e he => ?_⟩
      · show (placeCups (placeOneCup s c) cs).1 = _
        rw [e₂, e₁, List.append_assoc]
      · rcases List.mem_append.1 he with he | he
        · exact s₁ e he
        · exact s₂ e he

theorem clearFaces_tgtGrow (r : Record) (ws : WordProgram) (x : ℕ) (secs : List (List CTok)) :
    ∀ (fs : List (List ℕ × List (List RItem) × ℕ)) (s : List ENode × List BVForm),
      ∃ l, (clearFaces r ws x secs fs s).2.1 = s.1 ++ l ∧ ∀ e ∈ l, e.isPlain = true
  | [], s => ⟨[], by simp [clearFaces], by simp⟩
  | f :: fs, s => by
      obtain ⟨l₁, e₁, s₁⟩ := placeCups_tgtGrow (clearFaceCups r ws x secs f) (s.1, s.2, f.2.2)
      obtain ⟨l₂, e₂, s₂⟩ := clearFaces_tgtGrow r ws x secs fs
        ((placeCups (s.1, s.2, f.2.2) (clearFaceCups r ws x secs f)).1,
          (placeCups (s.1, s.2, f.2.2) (clearFaceCups r ws x secs f)).2.1)
      refine ⟨l₁ ++ l₂, ?_, fun e he => ?_⟩
      · show (clearFaces r ws x secs fs _).2.1 = _
        rw [e₂, e₁]
        simp
      · rcases List.mem_append.1 he with he | he
        · exact s₁ e he
        · exact s₂ e he

/-- **The clearing of a vertex grows the expressions with the shape for their targets**: it writes cups only. -/
theorem clearVertex_tgtGrow (r : Record) (x : ℕ) : TgtGrow r (r.clearVertex x) := by
  unfold Record.clearVertex
  split
  · exact TgtGrow.refl r
  · obtain ⟨l, e, s⟩ := clearFaces_tgtGrow r _ x _ r.faces (r.exprs, r.forms)
    exact TgtGrow.of_append e s

/-! ## The moves -/

section Specs

variable {n : ℕ} {P : Presentation n n} {R : ResiduePalette P} {D : FramedProductData P R}
  {K' : RecordKit} {Kt' : OpenKit} {letters' : List ℕ} {decs : Bool → List ℕ}
  {PM : SymPlGH.Decision.Even.PlaneMaps Kt'.dim ℂ}

/-- A move that grows the expressions with the shape for their targets keeps the shape. -/
theorem moveSpecTgtShape_of_grow {kind : MoveKind} {op : Record → ℕ → Option Record}
    (h : ∀ r r' d, op r d = some r' → TgtGrow r r') : MoveSpecTgtShape D K' Kt' letters' decs PM kind op :=
  fun _ r d _ _ hs r' hop => (h r r' d hop).shape hs

/-- **The contraction keeps the shape of the expressions for their targets** (Lemma 14.8 on records). -/
theorem m2_moveSpecTgtShape : MoveSpecTgtShape D K' Kt' letters' decs PM .contraction (m2Op ops) :=
  moveSpecTgtShape_of_grow fun _ _ _ hop => m2Op_tgtGrow ops hop

/-- **The shaded bigon keeps the shape of the expressions for their targets** (Lemma 14.9(a) on records). -/
theorem sbF_moveSpecTgtShape :
    MoveSpecTgtShape D K' Kt' letters' decs PM .shadedBigon (fun r d => some (r.sbF d ops)) :=
  moveSpecTgtShape_of_grow fun r r' d hop => by
    simp only [Option.some.injEq] at hop
    subst hop
    exact Record.sbF_tgtGrow ops r d

end Specs

end SymPlGH.Paper.Section14Record
