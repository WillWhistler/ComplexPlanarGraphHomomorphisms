module

public import SymPlGH.Paper.Section14PlusPortGrow
public import SymPlGH.Paper.Section14RecordFormCodesTargetsWB
public import SymPlGH.Paper.Section14RecordFormCodesTargetsWLP
public import SymPlGH.Paper.Section14RecordFormCodesTargetsLeaf

/-!
# The local tensors in the ports under the moves of the run (Section 14.10, Lemma 14.43, (C1))

The steps of the five moves grow the expressions with bounded ports (`PortGrow`). Their blocks have no application
and no composite, except four kinds of block, each of whose applications and composites reads a node written just
before it in the same block: the juxtaposition of two nodes with their forms (the gathering map, a fixed map of the
kit, composed with the tensor product of the two maps, `juxtNodes_portBlock`); the emitted vectors of the unshaded
doubled leaf and of the disk of the unshaded bigon (the gathering map of the other wire beside the cup, or the cup
alone, composed with the regrouping, and the scaled composite applied to a base vector, `emitNodes_portBlock`,
`vacDiskNodes_portBlock`); the box of a closed tree (its scaled map applied to a base vector, `slBox_portBlock`); and
the regrouping of a box, which composes the map and the node of the form of the box, both bounded, with identities
(`slRegroup_port`). So the contraction, the shaded bigon, the unshaded bigon, the shaded doubled leaf and the unshaded
doubled leaf grow the expressions with bounded ports.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Open

/-! ## Rotations and juxtapositions -/

section Blocks

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}

/-- **The nodes of a rotation have bounded ports**: they have no application and no composite. -/
theorem rotateNodes_portBlock {es : List ENode} (ops : KitFormOps K Kt letters bank Gen) (r : Record) (f : BVForm)
    (p k : ℕ) : PortBlock es (rotateNodes ops r f p k) :=
  PortBlock.of_free es (rotateNodes_free ops r f p k)

theorem rotateNodes_take_portBlock {es : List ENode} (ops : KitFormOps K Kt letters bank Gen) (r : Record)
    (f : BVForm) (p k t : ℕ) (_ht : 3 ≤ t) : PortBlock es ((rotateNodes ops r f p k).take t) :=
  PortBlock.of_free es (rotateNodes_take_free ops r f p k t)

end Blocks

/-- **The nodes of a juxtaposition have bounded ports** when the gathering map they compose is bounded. -/
theorem juxtNodes_portBlock' (es : List ENode) (f₁ f₂ : BVForm) (g ci : ℕ) (hg : PortBound es g) :
    PortBlock es (juxtNodes es.length f₁ f₂ g ci) where
  applies j m a hj := by
    rcases j with _ | _ | _ | _ | j <;> simp [juxtNodes] at hj
  comps j a b hj := by
    rcases j with _ | _ | _ | _ | j <;> simp [juxtNodes] at hj
    obtain ⟨rfl, -⟩ := hj
    exact hg.append _

theorem cupChain_free (ws : WordProgram) (ps : List ℕ) (a i n : ℕ) :
    ∀ e ∈ cupChain ws ps a i n, e.isC1 = false := by
  intro e he
  obtain ⟨p, b, c, rfl⟩ := mem_cupChain ws ps a i n e he
  rfl

/-! ## The steps on a content -/

section Content

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}

variable (ops : KitFormOps K Kt letters bank Gen)

theorem rotFace_portGrow (r : Record) (fi p k : ℕ) : PortGrow r (r.rotFace ops fi p k) := by
  unfold Record.rotFace
  split
  · exact PortGrow.refl r
  · next fm _ =>
      refine ⟨rotateNodes ops r fm p k, ?_, rotateNodes_portBlock ops _ _ _ _⟩
      simp [Record.setForm, Record.setContent, Record.pushExprs_eq]

theorem rotItemFace_portGrow (r : Record) (fi : ℕ) (it : Item) : PortGrow r (r.rotItemFace ops fi it) := by
  rcases it with ⟨p, _ | _⟩ | a
  · exact PortGrow.congr_left rfl (rotFace_portGrow ops _ _ _ _)
  · exact rotFace_portGrow ops _ _ _ _
  · exact PortGrow.congr_left rfl (rotFace_portGrow ops _ _ _ _)

theorem rotItems_portGrow (fi : ℕ) : ∀ (its : List Item) (r : Record), PortGrow r (Record.rotItems ops fi its r)
  | [], r => PortGrow.refl r
  | it :: its, r => (rotItemFace_portGrow ops r fi it).trans (rotItems_portGrow fi its _)

theorem cupFace_portGrow (r : Record) (P fi pos : ℕ) : PortGrow r (r.cupFace P fi pos) := by
  unfold Record.cupFace
  split
  · exact PortGrow.refl r
  · exact PortGrow.congr_right rfl (PortGrow.pushFree r (by simp [ENode.isC1]))

theorem cupsAt_portGrow (P fi : ℕ) : ∀ (ps : List ℕ) (r : Record), PortGrow r (Record.cupsAt P fi ps r)
  | [], r => PortGrow.refl r
  | pos :: ps, r => (cupFace_portGrow r P fi pos).trans (cupsAt_portGrow P fi ps _)

theorem sbCupsP_portGrow (fi : ℕ) (ws : WordProgram) :
    ∀ (l : List ℕ) (pos : ℕ) (r : Record), PortGrow r (Record.sbCupsP fi ws l pos r)
  | [], _, r => PortGrow.refl r
  | _ :: l, pos, r => (cupFace_portGrow r _ fi pos).trans (sbCupsP_portGrow fi ws l _ _)

theorem sbWrapF_portGrow (fi : ℕ) (l : List ℕ) :
    ∀ (o : Option ℕ) (r : Record), PortGrow r (Record.sbWrapF ops fi l o r)
  | none, r => PortGrow.refl r
  | some _, r => (sbCupsP_portGrow fi r.program l 0 r).trans (rotItems_portGrow ops fi _ _)

theorem sbJuxt_portGrow (r : Record) (fB fD : ℕ) : PortGrow r (r.sbJuxt ops fB fD) := by
  unfold Record.sbJuxt
  split
  · next f₁ f₂ _ _ =>
      exact PortGrow.congr_right rfl (PortGrow.congr_left rfl (PortGrow.pushExprs _ (juxtNodes_portBlock _ _ _ _ _ _ _)))
  · exact PortGrow.refl r

theorem dropFace_portGrow (r : Record) (fi : ℕ) : PortGrow r (r.dropFace fi) := PortGrow.of_exprs rfl

theorem sbClose_portGrow (r : Record) (fi pos p : ℕ) (dual : Bool) : PortGrow r (r.sbClose fi pos p dual) := by
  have h₀ : PortGrow r (if dual then ({ r with program := r.program ++ [.dual p] } : Record) else r) := by
    split <;> exact PortGrow.of_exprs rfl
  unfold Record.sbClose
  dsimp only
  split
  · exact h₀.trans (PortGrow.congr_right rfl (PortGrow.pushFree _ (by simp [ENode.isC1])))
  · exact h₀

theorem sbCloses_portGrow (ws : WordProgram) (fi : ℕ) :
    ∀ (l : List (ℕ × ℕ × Bool)) (its : List RItem) (r : Record), PortGrow r (Record.sbCloses ws fi l its r)
  | [], _, r => PortGrow.refl r
  | (_, p, _) :: rest, _, r => (sbClose_portGrow r fi _ p _).trans (sbCloses_portGrow ws fi rest _ _)

/-! ## The shaded bigon -/

theorem Record.sbPipe_portGrow (r : Record) (d : ℕ) : PortGrow r (r.sbPipe d ops) := by
  unfold Record.sbPipe
  dsimp only
  refine PortGrow.congr_left (r₂ := r.sbScratch d) rfl ?_
  exact (((((((rotItems_portGrow ops 0 _ _).trans (rotItems_portGrow ops 1 _ _)).trans
    (sbWrapF_portGrow ops 0 _ _ _)).trans (sbWrapF_portGrow ops 1 _ _ _)).trans
    (sbJuxt_portGrow ops _ 1 0)).trans (dropFace_portGrow _ 0)).trans (rotItems_portGrow ops 0 _ _)).trans
    (sbCloses_portGrow _ 0 _ _ _)

/-- **The shaded bigon grows the expressions with bounded ports.** -/
theorem Record.sbF_portGrow (r : Record) (d : ℕ) : PortGrow r (r.sbF d ops) :=
  PortGrow.congr_right rfl (Record.sbPipe_portGrow ops r d)

/-! ## The contraction -/

theorem m2RotStage_portGrow (r : Record) (d : ℕ) : PortGrow r (m2RotStage ops r d) := by
  unfold m2RotStage
  split_ifs
  · exact rotFace_portGrow ops _ _ _ _
  · exact PortGrow.refl r

theorem m2Core_portGrow {r r' : Record} {d : ℕ} (h : m2Core r d = some r') : PortGrow r r' := by
  unfold m2Core at h
  simp only [Option.some.injEq] at h
  subst h
  refine PortGrow.of_append (List.append_assoc _ _ _) fun e he => ?_
  rcases List.mem_append.1 he with he | he
  · exact cupChain_free _ _ _ _ _ e he
  · exact cupChain_free _ _ _ _ _ e he

theorem m2CloseStage_portGrow (dead : Bool) (top pos y : ℕ) (r : Record) :
    PortGrow r (m2CloseStage dead top pos y r) := by
  unfold m2CloseStage
  cases dead
  · exact PortGrow.refl r
  · exact PortGrow.of_append rfl (by simp [ENode.isC1])

/-- **The contraction grows the expressions with bounded ports** (Lemma 14.8 on records). -/
theorem m2Op_portGrow {r r' : Record} {d : ℕ} (h : m2Op ops r d = some r') : PortGrow r r' := by
  unfold m2Op at h
  dsimp only at h
  rcases hc : m2Core (m2RotStage ops r d) d with _ | r₂
  · rw [hc] at h; exact absurd h (by simp)
  · rw [hc, Option.map_some, Option.some.injEq] at h
    subst h
    exact ((m2RotStage_portGrow ops r d).trans (m2Core_portGrow hc)).trans (m2CloseStage_portGrow _ _ _ _ _)

/-! ## The clearing of a vertex -/

theorem placeOneCup_portGrow (s : CupState) (c : ℕ × ℕ) :
    ∃ l, (placeOneCup s c).1 = s.1 ++ l ∧ ∀ e ∈ l, e.isC1 = false := by
  unfold placeOneCup
  split
  · exact ⟨_, rfl, by simp [ENode.isC1]⟩
  · exact ⟨_, rfl, by simp [ENode.isC1]⟩

theorem placeCups_portGrow : ∀ (cups : List (ℕ × ℕ)) (s : CupState),
    ∃ l, (placeCups s cups).1 = s.1 ++ l ∧ ∀ e ∈ l, e.isC1 = false
  | [], s => ⟨[], by simp [placeCups], by simp⟩
  | c :: cs, s => by
      obtain ⟨l₁, e₁, s₁⟩ := placeOneCup_portGrow s c
      obtain ⟨l₂, e₂, s₂⟩ := placeCups_portGrow cs (placeOneCup s c)
      refine ⟨l₁ ++ l₂, ?_, fun e he => ?_⟩
      · show (placeCups (placeOneCup s c) cs).1 = _
        rw [e₂, e₁, List.append_assoc]
      · rcases List.mem_append.1 he with he | he
        · exact s₁ e he
        · exact s₂ e he

theorem clearFaces_portGrow (r : Record) (ws : WordProgram) (x : ℕ) (secs : List (List CTok)) :
    ∀ (fs : List (List ℕ × List (List RItem) × ℕ)) (s : List ENode × List BVForm),
      ∃ l, (clearFaces r ws x secs fs s).2.1 = s.1 ++ l ∧ ∀ e ∈ l, e.isC1 = false
  | [], s => ⟨[], by simp [clearFaces], by simp⟩
  | f :: fs, s => by
      obtain ⟨l₁, e₁, s₁⟩ := placeCups_portGrow (clearFaceCups r ws x secs f) (s.1, s.2, f.2.2)
      obtain ⟨l₂, e₂, s₂⟩ := clearFaces_portGrow r ws x secs fs
        ((placeCups (s.1, s.2, f.2.2) (clearFaceCups r ws x secs f)).1,
          (placeCups (s.1, s.2, f.2.2) (clearFaceCups r ws x secs f)).2.1)
      refine ⟨l₁ ++ l₂, ?_, fun e he => ?_⟩
      · show (clearFaces r ws x secs fs _).2.1 = _
        rw [e₂, e₁]
        simp
      · rcases List.mem_append.1 he with he | he
        · exact s₁ e he
        · exact s₂ e he

/-- **The clearing of a vertex grows the expressions with bounded ports**: it writes cups only. -/
theorem clearVertex_portGrow (r : Record) (x : ℕ) : PortGrow r (r.clearVertex x) := by
  unfold Record.clearVertex
  split
  · exact PortGrow.refl r
  · obtain ⟨l, e, s⟩ := clearFaces_portGrow r _ x _ r.faces (r.exprs, r.forms)
    exact PortGrow.of_append e s


end Content

/-! ## The unshaded bigon -/

theorem PortGrow.pushExpr (r : Record) {e : ENode} (h : e.isC1 = false) : PortGrow r (r.pushExpr e) :=
  PortGrow.pushFree r (l := [e]) (by simpa using h)

/-! ## The clearing -/

section Clear

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ}
  (ops : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b)) (fun v => K.gen v.src v.tgt v.f))

theorem passRec_portGrow (r : Record) (k : ℕ) : PortGrow r (r.passRec k) := by
  unfold Record.passRec
  dsimp only
  split
  · exact PortGrow.refl r
  · refine PortGrow.of_append (List.append_assoc _ _ _) fun e he => ?_
    rcases List.mem_append.1 he with he | he
    · exact cupChain_free _ _ _ _ _ e he
    · exact cupChain_free _ _ _ _ _ e he

theorem relistPlain_portGrow (r : Record) (fi j : ℕ) : PortGrow r (r.relistPlain fi j) :=
  PortGrow.of_append rfl (by simp [Record.relistNode, ENode.isC1])

theorem wrapFix_portGrow (s : Record) (fm : BVForm) (n p : ℕ) : PortGrow s (s.wrapFix ops fm n p) :=
  ⟨_, rfl, rotateNodes_take_portBlock ops _ _ _ _ 4 (by omega)⟩

theorem wrapPassRec_portGrow (r : Record) (k fi : ℕ) : PortGrow r (r.wrapPassRec k fi ops) :=
  (((relistPlain_portGrow r fi _).trans (passRec_portGrow _ k)).congr_right rfl).trans (wrapFix_portGrow ops _ _ _ _)

theorem passAuto_portGrow (r : Record) (k i : ℕ) : PortGrow r (r.passAuto ops k i) := by
  unfold Record.passAuto
  split
  · exact passRec_portGrow r k
  · exact wrapPassRec_portGrow ops r k _

theorem relistAuto_portGrow (r : Record) (fi j : ℕ) : PortGrow r (r.relistAuto ops fi j) := by
  unfold Record.relistAuto
  split
  · exact PortGrow.of_exprs rfl
  · exact ((relistPlain_portGrow r fi j).congr_right rfl).trans (wrapFix_portGrow ops _ _ _ _)

/-- **The clearing of the white bigon grows the expressions with bounded ports.** -/
theorem wbClearRec_portGrow (r : Record) (i : ℕ) : PortGrow r (r.wbClearRec ops i) := by
  unfold Record.wbClearRec
  have h₂ := (clearVertex_portGrow r i).trans (clearVertex_portGrow _ (r.graph.F i))
  have hF : ∀ s k, PortGrow s (Record.wbPassFirst ops s k i) := by
    intro s k
    unfold Record.wbPassFirst
    split
    · exact PortGrow.refl _
    · exact passAuto_portGrow ops _ _ _
  have hL : ∀ s k, PortGrow s (Record.wbPassLast ops s k i) := by
    intro s k
    unfold Record.wbPassLast
    split
    · split
      · exact PortGrow.refl _
      · exact relistAuto_portGrow ops _ _ _
    · exact passAuto_portGrow ops _ _ _
  have hflip : ∀ (u : Record) (j : ℕ), PortGrow u (u.flipStem j) := by
    intro u j
    apply PortGrow.of_exprs
    unfold Record.flipStem
    split <;> rfl
  exact ((h₂.trans (hF _ _)).trans (hL _ _)).trans (hflip _ _)

end Clear

/-! ## The term: vacuum step, visit and merge -/

section Term

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
  (ops : KitFormOps K Kt letters bank Gen)

/-- **The nodes of the emitted vector of the disk have bounded ports**: the composite composes the map `G` (the
gathering map of the right wire beside the cup, a fixed map of the kit), and the application applies it to a base
vector. -/
theorem vacDiskNodes_portBlock (es : List ENode) (uTag j pA pAd pB : ℕ) (o : Option ℕ) :
    PortBlock es (vacDiskNodes ops uTag es.length j pA pAd pB o) := by
  cases o with
  | some b =>
    constructor
    · intro k m a hk
      rcases k with _ | _ | _ | _ | _ | _ | _ | _ | k <;> simp [vacDiskNodes] at hk
      obtain ⟨-, rfl⟩ := hk
      exact portBound_block (k := 6) rfl (by simp [ENode.portLocals])
    · intro k a c hk
      rcases k with _ | _ | _ | _ | _ | _ | _ | _ | k <;> simp [vacDiskNodes] at hk
      obtain ⟨rfl, -⟩ := hk
      exact portBound_block (k := 2) rfl
        (by simp [ENode.portLocals, exprsPortLocals_block, exprsPortLocals_block_zero, vacDiskNodes])
  | none =>
    constructor
    · intro k m a hk
      rcases k with _ | _ | _ | _ | _ | _ | k <;> simp [vacDiskNodes] at hk
      obtain ⟨-, rfl⟩ := hk
      exact portBound_block (k := 4) rfl (by simp [ENode.portLocals])
    · intro k a c hk
      rcases k with _ | _ | _ | _ | _ | _ | k <;> simp [vacDiskNodes] at hk
      obtain ⟨rfl, -⟩ := hk
      exact portBound_block (k := 0) rfl (by simp [ENode.portLocals])

theorem vacDiskStep_portGrow (uTag pA fi : ℕ) (fm : BVForm) (r : Record) :
    PortGrow r (vacDiskStep ops uTag pA fi fm r) := by
  unfold vacDiskStep
  exact PortGrow.congr_right rfl (PortGrow.congr_left (r₂ := r.vacPushWords _) rfl
    (PortGrow.pushExprs _ (vacDiskNodes_portBlock ops _ _ _ _ _ _ _)))

theorem vacRotStep_portGrow (r₀ : Record) (Y : List RItem) (rf : Record × BVForm) :
    PortGrow rf.1 (vacRotStep ops r₀ Y rf).1 := by
  unfold vacRotStep
  split
  · exact PortGrow.refl _
  · exact PortGrow.congr_left rfl (PortGrow.pushExprs _ (rotateNodes_portBlock ops _ _ _ _))

theorem vacJuxtStep_portGrow (N pA : ℕ) (rf : Record × BVForm) : PortGrow rf.1 (vacJuxtStep ops N pA rf).1 := by
  unfold vacJuxtStep
  dsimp only
  refine PortGrow.back (PortGrow.pushExprs _ (juxtNodes_portBlock' _ _ _ _ _ ?_)) ?_
  · have e : ∀ (l : List ENode) (x y z : ENode), PortBound (l ++ [x, y] ++ [z]) (l.length + 2) ↔
        exprsPortLocals (l ++ [x, y] ++ [z]) (l.length + 2) ≤ 1 := fun l x y z =>
      ⟨fun h => h.2, fun h => ⟨by simp, h⟩⟩
    simp only [Record.pushExpr, Record.pushExprs_eq, Record.vacPushWords]
    rw [e, List.append_assoc, exprsPortLocals_block]
    simp [ENode.portLocals]
  refine PortGrow.back (PortGrow.pushExpr _ (by rfl)) ?_
  refine PortGrow.congr_right rfl ?_
  exact PortGrow.pushFree _ (by simp [ENode.isC1])

theorem vacBeyondStep_portGrow (r₀ : Record) (N pA fj : ℕ) (fm : BVForm) (Y₁ Y₂ : List RItem) (r : Record) :
    PortGrow r (vacBeyondStep ops r₀ N pA fj fm Y₁ Y₂ r) := by
  unfold vacBeyondStep
  dsimp only
  refine PortGrow.congr_right rfl ?_
  refine PortGrow.back (vacRotStep_portGrow ops _ _ _) ?_
  refine PortGrow.back (vacJuxtStep_portGrow ops _ _ _) ?_
  exact vacRotStep_portGrow ops _ _ (r, fm)

theorem vacFull_portGrow (r : Record) (i : ℕ) : PortGrow r (r.vacFull ops i) := by
  unfold Record.vacFull
  dsimp only
  split
  · exact PortGrow.refl r
  · split
    · exact PortGrow.refl r
    · split
      · exact PortGrow.back (vacDiskStep_portGrow ops _ _ _ _ _) (PortGrow.of_exprs rfl)
      · exact PortGrow.back (vacBeyondStep_portGrow ops _ _ _ _ _ _ _ _)
          (PortGrow.back (vacDiskStep_portGrow ops _ _ _ _ _) (PortGrow.of_exprs rfl))

theorem rotBy_portGrow (r : Record) (fi : ℕ) (l : List (ℕ × Bool)) : PortGrow r (r.rotBy ops fi l) := by
  unfold Record.rotBy
  split
  · exact PortGrow.congr_left rfl (rotFace_portGrow ops _ _ _ _)
  · exact PortGrow.refl r

theorem mgJuxt_portGrow (r : Record) (fB fD : ℕ) : PortGrow r (r.mgJuxt ops fB fD) := by
  unfold Record.mgJuxt
  split
  · exact PortGrow.congr_right rfl (PortGrow.congr_left rfl (PortGrow.pushExprs _ (juxtNodes_portBlock _ _ _ _ _ _ _)))
  · exact PortGrow.refl r

theorem mgClose_portGrow (r : Record) (fi pos p : ℕ) (inv : Bool) : PortGrow r (r.mgClose fi pos p inv) := by
  have h₀ : PortGrow r (if inv then ({ r with program := r.program ++ [.dual p] } : Record) else r) := by
    split <;> exact PortGrow.of_exprs rfl
  unfold Record.mgClose
  dsimp only
  split
  · exact h₀.trans (PortGrow.congr_right rfl (PortGrow.pushFree _ (by simp [ENode.isC1])))
  · exact h₀

theorem mergeOp_portGrow (r : Record) (i : ℕ) (vis : Bool) : PortGrow r (r.mergeOp i vis ops) := by
  unfold Record.mergeOp Record.mgContent
  dsimp only
  refine PortGrow.congr_right rfl ?_
  refine PortGrow.back (rotBy_portGrow ops _ _ _) ?_
  have h₃ : ∀ l₁ l₂, PortGrow r (((r.rotBy ops (r.faceIdx (r.graph.mgKz i)) l₁).rotBy ops (r.faceIdx i)
      l₂).mgJuxt ops (r.faceIdx (r.graph.mgKz i)) (r.faceIdx i)) := fun l₁ l₂ =>
    ((rotBy_portGrow ops r _ l₁).trans (rotBy_portGrow ops _ _ l₂)).trans (mgJuxt_portGrow ops _ _ _)
  split
  · exact PortGrow.back (mgClose_portGrow _ _ _ _ _) (h₃ _ _)
  · exact h₃ _ _

theorem rootCloseOp_portGrow (r : Record) (fi pos v : ℕ) (ρ : ℕ × ℕ × Bool) :
    PortGrow r (r.rootCloseOp fi pos v ρ) :=
  PortGrow.congr_right rfl (mgClose_portGrow r fi pos _ _)

/-- **The merge with the dead root closed grows the expressions with bounded ports.** -/
theorem mergeCloseRoot_portGrow (r : Record) (i : ℕ) (vis : Bool) : PortGrow r (r.mergeCloseRoot ops i vis) := by
  unfold Record.mergeCloseRoot
  split
  · split
    · exact (mergeOp_portGrow ops r i vis).trans (rootCloseOp_portGrow _ _ _ _ _)
    · exact mergeOp_portGrow ops r i vis
  · exact mergeOp_portGrow ops r i vis

theorem contentStep_portGrow (V : WBVisitKeys) (r : Record) (fi : ℕ) (s : Record) :
    PortGrow s (V.contentStep r ops fi s) := by
  unfold WBVisitKeys.contentStep
  dsimp only
  have h₂ : ∀ its ps, PortGrow s (Record.cupsAt V.PQ fi ps (Record.rotItems ops fi its s)) := fun its ps =>
    (rotItems_portGrow ops fi its s).trans (cupsAt_portGrow V.PQ fi ps _)
  split
  · exact PortGrow.back (rotItemFace_portGrow ops _ fi _) (h₂ _ _)
  · exact h₂ _ _

theorem visitRecord_portGrow (V : WBVisitKeys) (r : Record) : PortGrow r (V.visitRecord r ops) := by
  unfold WBVisitKeys.visitRecord
  exact PortGrow.congr_left rfl (foldl_portGrow _ (fun s fi => contentStep_portGrow ops V r fi s) _ _)

end Term

section Stages

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ}
  (ops : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b)) (fun v => K.gen v.src v.tgt v.f))

/-- **The vacuum step on records grows the expressions with bounded ports.** -/
theorem vacRec_portGrow (r : Record) (i : ℕ) : PortGrow r (Record.vacRec ops r i) := vacFull_portGrow ops r i

/-- **The host visit on records grows the expressions with bounded ports.** -/
theorem visitRec_portGrow (r : Record) (i : ℕ) : PortGrow r (Record.visitRec ops r i) := by
  unfold Record.visitRec
  split
  · exact visitRecord_portGrow ops _ r
  · exact PortGrow.refl r

end Stages

/-! ## The move -/

/-- **The unshaded bigon grows the expressions with bounded ports** when its clearing and its term do
and the normal form keeps them. -/
theorem ubOp_portGrow {clear term : Record → ℕ → Record} {nr : Record → Record}
    (hcl : ∀ r i, PortGrow r (clear r i)) (htm : ∀ r i, PortGrow r (term r i))
    (hn : ∀ r, (nr r).exprs = r.exprs) {r r' : Record} {d : ℕ} (h : ubOp clear term nr r d = some r') :
    PortGrow r r' := by
  simp only [ubOp, Option.some.injEq] at h
  subst h
  exact PortGrow.congr_right (hn _) ((hcl r _).trans (htm _ _))


/-! ## The unshaded doubled leaf -/

section WLP

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
  (ops : KitFormOps K Kt letters bank Gen)


theorem wlpRotStep_portGrow (s : Record) (fm : BVForm) : ∀ l : List (ℕ × Bool), PortGrow s (wlpRotStep ops s fm l).1
  | [] => PortGrow.refl s
  | _ :: _ => PortGrow.congr_left rfl (PortGrow.pushExprs _ (rotateNodes_portBlock ops _ _ _ _))

theorem wlpJuxtStep_portGrow (s : Record) (f₁ f₂ : BVForm) : PortGrow s (wlpJuxtStep ops s f₁ f₂).1 := by
  exact PortGrow.congr_left rfl (PortGrow.pushExprs _ (juxtNodes_portBlock _ _ _ _ _ _ _))

theorem wlpCloseStep_portGrow (s : Record) (fm : BVForm) (pos : ℕ) :
    ∀ o : Option (ℕ × ℕ × Bool), PortGrow s (wlpCloseStep s fm pos o).1
  | none => PortGrow.refl s
  | some (_, p, inv) => by
      have h₀ : PortGrow s (if inv then s else ({ s with program := s.program ++ [.dual p] } : Record)) := by
        split <;> exact PortGrow.of_exprs rfl
      exact h₀.trans (PortGrow.pushFree _ (by simp [ENode.isC1]))

/-- **The nodes of the emission have bounded ports**: the composite composes the gathering map of the other wire
beside the cup (a fixed map of the kit) or the cup alone, and the application applies the scaled bent map to a base
vector. -/
theorem emitNodes_portBlock (es : List ENode) (side : Bool) (ci j pM pD pA : ℕ) (o : Option ℕ) :
    PortBlock es (emitNodes ops side ci es.length j pM pD pA o) := by
  cases o with
  | some a =>
    constructor
    · intro k m b hk
      rcases k with _ | _ | _ | _ | _ | _ | _ | _ | _ | k <;> cases side <;> simp [emitNodes] at hk
      all_goals obtain ⟨-, rfl⟩ := hk
      all_goals exact portBound_block (k := 7) rfl (by simp [ENode.portLocals])
    · intro k a c hk
      rcases k with _ | _ | _ | _ | _ | _ | _ | _ | _ | k <;> cases side <;> simp [emitNodes] at hk
      all_goals obtain ⟨rfl, -⟩ := hk
      all_goals exact portBound_block (k := 2) rfl (by simp [ENode.portLocals, exprsPortLocals_block, exprsPortLocals_block_zero, emitNodes])
  | none =>
    constructor
    · intro k m b hk
      rcases k with _ | _ | _ | _ | _ | _ | _ | k <;> cases side <;> simp [emitNodes] at hk
      all_goals obtain ⟨-, rfl⟩ := hk
      all_goals exact portBound_block (k := 5) rfl (by simp [ENode.portLocals])
    · intro k a c hk
      rcases k with _ | _ | _ | _ | _ | _ | _ | k <;> cases side <;> simp [emitNodes] at hk
      all_goals obtain ⟨rfl, -⟩ := hk
      all_goals exact portBound_block (k := 0) rfl (by simp [ENode.portLocals])

theorem emitStep_portGrow (cT : ℕ → ℕ) (side : Bool) (s : Record) (f : BVForm) :
    PortGrow s (emitStep ops cT side s f).1 := by
  unfold emitStep
  split
  · exact PortGrow.refl s
  · exact PortGrow.congr_left rfl (PortGrow.pushExprs _ (emitNodes_portBlock ops _ _ _ _ _ _ _ _))

/-- **The run of the emission grows the expressions with bounded ports.** -/
theorem leafRun_portGrow (cT : ℕ → ℕ) (r : Record) (d : ℕ) : PortGrow r (r.leafRun ops cT d).1 := by
  unfold Record.leafRun
  refine PortGrow.back (wlpRotStep_portGrow ops _ _ _) ?_
  refine PortGrow.back (emitStep_portGrow ops cT _ _ _) ?_
  exact wlpRotStep_portGrow ops _ _ _

/-- **The nodes of the emission of the kit have bounded ports** at the address after the expressions. -/
theorem leafEmission_portBlock (cT : ℕ → ℕ) (dT : Bool → ℕ → ℕ) (r : Record) (d : ℕ) :
    PortBlock r.exprs ((leafEmission ops cT dT).exprs r d) := by
  obtain ⟨l, e, s⟩ := leafRun_portGrow ops cT r d
  show PortBlock r.exprs ((r.leafRun ops cT d).1.exprs.drop r.exprs.length)
  rw [e, List.drop_left]
  exact s

/-! ## The move -/

variable {ops}

theorem wlpContent_portGrow {lk : LeafEmission} (r : Record) (d : ℕ)
    (hlk : PortBlock r.exprs (lk.exprs r d)) (U : Option (ℕ × ℕ × Bool)) (new : List RItem) :
    PortGrow r (wlpContent ops lk r d U new).1 := by
  unfold wlpContent
  dsimp only
  refine PortGrow.back (wlpRotStep_portGrow ops _ _ _) ?_
  refine PortGrow.back (wlpCloseStep_portGrow _ _ _ _) ?_
  refine PortGrow.back (wlpJuxtStep_portGrow ops _ _ _) ?_
  refine PortGrow.back (wlpRotStep_portGrow ops _ _ _) ?_
  exact ⟨lk.exprs r d, rfl, hlk⟩

theorem wlpStep_portGrow {lk : LeafEmission} {r r' : Record} {d : ℕ}
    (hlk : PortBlock r.exprs (lk.exprs r d)) (h : wlpStep ops lk r d = some r') : PortGrow r r' := by
  unfold wlpStep at h
  split at h
  · exact absurd h (by simp)
  · simp only [Option.some.injEq] at h
    subst h
    exact PortGrow.congr_right rfl (wlpContent_portGrow _ _ hlk _ _)

theorem wlpResidualOp_portGrow {lk : LeafEmission} {nr : Record → Record} (hn : ∀ r, (nr r).exprs = r.exprs)
    {r₁ r' : Record} {i : ℕ} (hlk : PortBlock (r₁.wlpSub i).exprs (lk.exprs (r₁.wlpSub i) i))
    (h : wlpResidualOp ops lk nr r₁ i = some r') : PortGrow r₁ r' := by
  unfold wlpResidualOp at h
  rcases hs : wlpStep ops lk (r₁.wlpSub i) i with _ | r₂
  · rw [hs] at h
    exact absurd h (by simp)
  · rw [hs] at h
    change m2Op ops (nr (wlpDead (r₁.wlpSub i) i r₂)) (r₁.wlpSubZ i) = some r' at h
    have h₁ : PortGrow r₁ (nr (wlpDead (r₁.wlpSub i) i r₂)) :=
      PortGrow.congr_right (r₂ := r₂) ((hn _).trans rfl)
        (PortGrow.congr_left (r₂ := r₁.wlpSub i) rfl (wlpStep_portGrow hlk hs))
    exact h₁.trans (m2Op_portGrow ops h)

/-- **The unshaded doubled leaf grows the expressions with bounded ports**, for an emission whose nodes
have the shape and a normal form of the trees that keeps the expressions. -/
theorem wlpOp_portGrow {lk : LeafEmission} {nr : Record → Record} (hn : ∀ r, (nr r).exprs = r.exprs)
    (hlk : ∀ s i, PortBlock s.exprs (lk.exprs s i)) {r r' : Record} {d : ℕ}
    (h : wlpOp ops lk nr r d = some r') : PortGrow r r' := by
  unfold wlpOp at h
  split_ifs at h
  · obtain ⟨r₂, h₂, rfl⟩ := Option.map_eq_some_iff.mp h
    exact PortGrow.congr_right (hn _) ((clearVertex_portGrow r _).trans (wlpResidualOp_portGrow hn (hlk _ _) h₂))
  · obtain ⟨r₂, h₂, rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨r₃, h₃, rfl⟩ := Option.map_eq_some_iff.mp h₂
    exact PortGrow.congr_right (r₂ := r₃) ((hn _).trans rfl)
      ((clearVertex_portGrow r _).trans (wlpStep_portGrow (r := wlpClear r d) (hlk _ _) h₃))


end WLP

end SymPlGH.Paper.Section14Record
