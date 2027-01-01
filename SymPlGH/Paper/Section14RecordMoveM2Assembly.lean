module

public import SymPlGH.Paper.Section14RecordMoveM2ReadoutDepths
public import SymPlGH.Paper.Section14RecordMoveM2Bounds
public import SymPlGH.Paper.Section14RecordMoveM2InvRunFormsSound
public import SymPlGH.Paper.Section14RecordMoveM2FacesRun
public import SymPlGH.Paper.Section14RecordNormRecWords
public import SymPlGH.Paper.Section14RecordMoveCleanTransfer
public import SymPlGH.Paper.Section14OpenUnmarkedGhostRoots
public import SymPlGH.Paper.Section14RecordRunFold

/-!
# The contraction on records: the assembly (Lemma 14.8, Lemma 14.23)

The record operation `m2Op` of the contraction is a move of the run (`m2_moveSpec_of`): at a record of the run where
the contraction applies, the state it describes takes the move M2 (`m2_record_run`), the record after the move
describes the state after it, its ghosts removed, under the naming `Record.m2Naming` of the record with the rotated
content, keeps the invariants of the run and the sound forms, and its program writes words of the listed letters
(`M2Run.m2Op_progOn`: the nodes written by the rotation, for the pieces, by the normal form and by the closing are
concatenations and duals of earlier nodes); the counts of the trees and of the darts give the bounds
(`M2Run.m2Op_bounds`), and the value of the state is kept. The move writes rotations, cups and closings, so the
detached trees stay small (`m2_moveSpecDetached`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH SymPlGH.NativeOwner SymPlGH.Source SymPlGH.Decision.Even.Open
open SymPlGH.Paper.Section14OpenUnmarked

/-! ## The words of the program -/

/-- **The nodes written for the pieces keep a property of words kept by concatenations and duals.** -/
theorem writePieces_progOn {Q : Word → Prop} (hQ : WordClosed Q) {ws : WordProgram} (h : NProgOn Q ws) :
    ∀ ps : List (ℕ × Bool), ps ≠ [] → (∀ x ∈ ps, x.1 < ws.length) → NProgOn Q (writePieces ws ps).1
  | x :: ps, _, hps => by
    have step : ∀ (qs : List (ℕ × Bool)) (s : WordProgram × ℕ), NProgOn Q s.1 → s.2 < s.1.length →
        ws.length ≤ s.1.length → (∀ y ∈ qs, y.1 < ws.length) → NProgOn Q (qs.foldl writePiece s).1 := by
      intro qs
      induction qs with
      | nil => intro s h₁ _ _ _; exact h₁
      | cons y qs ih =>
        intro s h₁ h₂ h₃ h₄
        have hy := h₄ y List.mem_cons_self
        simp only [List.foldl_cons]
        refine ih _ ?_ ?_ ?_ fun z hz => h₄ z (List.mem_cons_of_mem _ hz)
        · unfold writePiece
          split
          · rw [show s.1 ++ [WordNode.dual y.1, WordNode.cat s.2 s.1.length] =
              (s.1 ++ [.dual y.1]) ++ [.cat s.2 s.1.length] by simp]
            exact (h₁.snoc_dual hQ (by omega)).snoc_cat hQ (by simp; omega) (by simp)
          · exact h₁.snoc_cat hQ h₂ (by omega)
        · unfold writePiece; split <;> simp <;> omega
        · unfold writePiece; split <;> simp <;> omega
    simp only [writePieces]
    have hx := hps x List.mem_cons_self
    refine step ps _ ?_ ?_ ?_ fun y hy => hps y (List.mem_cons_of_mem _ hy)
    · unfold firstPiece; split
      · exact h.snoc_dual hQ hx
      · exact h
    · unfold firstPiece; split
      · simp
      · exact hx
    · unfold firstPiece; split <;> simp

variable {Kt : OpenKit} {K : RecordKit} {letters : List ℕ} {decs : Bool → List ℕ}
  {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ} {Dt : Type} [Fintype Dt] [DecidableEq Dt]
  {r r' : Record} {nm : Naming} {st : OState Dt} {d : ℕ}

theorem NProgOn.pushNodeS_m2a {Q : Word → Prop} (hQ : WordClosed Q) {ws : WordProgram} (h : NProgOn Q ws)
    (acc : Option ℕ) {p : ℕ} (inv : Bool) (hp : p < ws.length) (hacc : ∀ P, acc = some P → P < ws.length) :
    NProgOn Q (pushNodeS ws acc p inv).2 := by
  rcases acc with _ | P <;> cases inv
  · exact h
  · exact h.snoc_dual hQ hp
  · exact h.snoc_cat hQ hp (hacc P rfl)
  · have h₁ := h.snoc_dual hQ hp
    show NProgOn Q (ws ++ [WordNode.dual p, WordNode.cat ws.length P])
    have h₂ := h₁.snoc_cat hQ (a := ws.length) (b := P) (by simp) (by have := hacc P rfl; simp; omega)
    simpa [List.append_assoc] using h₂

theorem NProgOn.pushAll_m2a {Q : Word → Prop} (hQ : WordClosed Q) {ws : WordProgram} (hB : Backward ws)
    (h : NProgOn Q ws) : ∀ l : List (ℕ × Bool), (∀ x ∈ l, x.1 < ws.length) → NProgOn Q (pushAll ws l).2
  | [], _ => h
  | x :: xs, hl => by
    obtain ⟨⟨more, hm⟩, -, hacc, -, -⟩ := pushAll_spec hB xs fun y hy => hl y (List.mem_cons_of_mem _ hy)
    have ih := NProgOn.pushAll_m2a hQ hB h xs fun y hy => hl y (List.mem_cons_of_mem _ hy)
    have hx : x.1 < (pushAll ws xs).2.length := by
      rw [hm, List.length_append]; have := hl x List.mem_cons_self; omega
    exact ih.pushNodeS_m2a hQ _ x.2 hx hacc

/-- **The program after the rotation stage writes words of the listed letters.** -/
theorem m2RotStage_progOn {bank : Bool → ℕ → Prop} {Gen : NVal → Prop} (ops : KitFormOps K Kt letters bank Gen)
    (hI : RunInv K r) (hon : ∀ p < r.program.length, MagicBlocks.OnWord letters (r.program.word p)) :
    ∀ p < (m2RotStage ops r d).program.length, MagicBlocks.OnWord letters ((m2RotStage ops r d).program.word p) := by
  unfold m2RotStage
  split
  · rw [rotFace_program]
    refine NProgOn.pushAll_m2a (wordClosed_onWord letters) hI.backward hon _ fun x hx => ?_
    simp only [wlpDualPairs, List.mem_map, List.mem_reverse] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    exact m2RotItems_below hI y hy
  · exact hon

/-- The program written for the pieces, from a program referring backwards below which the pieces lie. -/
theorem m2Wy_facts_of (hB : Backward r.program)
    (hps : ∀ x ∈ intervalPieces (r.m2Fz d), x.1 < r.program.length) :
    (∃ more, (r.m2Wy d).1 = r.program ++ more) ∧ Backward (r.m2Wy d).1 ∧
      (intervalPieces (r.m2Fz d) ≠ [] → (r.m2Wy d).2 < (r.m2Wy d).1.length) := by
  unfold Record.m2Wy m2Write
  split
  · exact ⟨⟨[], by simp⟩, hB, fun h => absurd ‹_› h⟩
  · rename_i hne
    obtain ⟨h₁, h₂, h₃, -, -⟩ := writePieces_spec hB _ hne hps
    exact ⟨h₁, h₂, fun _ => h₃⟩

/-- **The merged tree before its normal form** refers to the program written for the pieces, has its keys below the
next fresh key and its readout leaves fitting, from trees referring to a backward program with fitting readout
leaves. -/
theorem m2Merge_facts_of (hB : Backward r.program) (htb : ∀ t ∈ r.trees, t.NodesBelow r.program.length)
    (hfit : ∀ t ∈ r.trees, t.ReadoutsFit r.program)
    (hps : ∀ x ∈ intervalPieces (r.m2Fz d), x.1 < r.program.length)
    (hx : ∃ v ∈ r.vertexTrees, r.atVertex v.1 (r.m2Ra d) = true)
    (hx' : ∃ v ∈ r.vertexTrees, r.atVertex v.1 (r.graph.R (r.graph.L (r.m2z d))) = true) :
    (r.m2Mg d).NodesBelow (r.m2Wy d).1.length ∧ (∀ κ ∈ (r.m2Mg d).keys, κ < 2 * r.keyBound + 1) ∧
      (r.m2Mg d).ReadoutsFit (r.m2Wy d).1 := by
  obtain ⟨⟨more, hm⟩, -, hy⟩ := m2Wy_facts_of (d := d) hB hps
  have tx := treeAt_trees hx
  have tx' := treeAt_trees hx'
  obtain ⟨b₁, f₁, -⟩ := rerootAt_facts (r := r) (ws := r.program) r.keyBound (r.m2Ra d) (htb _ tx) (hfit _ tx)
  obtain ⟨b₂, f₂, -⟩ := rerootAt_facts (r := r) (ws := r.program) r.keyBound (r.graph.R (r.graph.L (r.m2z d)))
    (htb _ tx') (hfit _ tx')
  have hlen : r.program.length ≤ (r.m2Wy d).1.length := by rw [hm, List.length_append]; omega
  have g₁ : (r.m2Tx d).ReadoutsFit (r.m2Wy d).1 := by
    rw [hm]; exact RTree.readoutsFit_of_append _ _ hB _ b₁ f₁
  have g₂ : (r.m2Tx' d).ReadoutsFit (r.m2Wy d).1 := by
    rw [hm]; exact RTree.readoutsFit_of_append _ _ hB _ b₂ f₂
  have k₁ := rerootAt_keys hx
  have k₂ := rerootAt_keys hx'
  unfold Record.m2Mg m2Merge
  split
  · refine ⟨⟨RTree.nodesBelow_le hlen _ b₁, RTree.nodesBelow_le hlen _ b₂, trivial⟩, fun κ hκ => ?_, ⟨g₁, g₂, trivial⟩⟩
    simp only [RTree.keys, RForest.keys, List.mem_append, List.not_mem_nil, or_false] at hκ
    rcases hκ with hκ | hκ
    · have := k₁ κ hκ; omega
    · have := k₂ κ hκ; omega
  · rename_i hne
    refine ⟨⟨⟨hy hne, RTree.nodesBelow_le hlen _ b₁⟩, RTree.nodesBelow_le hlen _ b₂, trivial⟩, fun κ hκ => ?_,
      ⟨g₁, g₂, trivial⟩⟩
    simp only [m2Raw, RTree.keys, RForest.keys, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hκ
    rcases hκ with (rfl | hκ) | hκ
    · omega
    · have := k₁ κ hκ; omega
    · have := k₂ κ hκ; omega

/-- **The program after the contraction writes words of the listed letters**: the rotation writes concatenations and
duals of earlier nodes, so do the pieces and the normal form of the core, and the closing writes a dual. -/
theorem M2Run.m2Op_progOn {bank : Bool → ℕ → Prop} {Gen : NVal → Prop} (ops : KitFormOps K Kt letters bank Gen)
    (hu : UInv Kt letters decs PM st) (hI : RunInv K r) (R : M2Run Kt K letters decs PM r nm d st)
    (h : m2Op ops r d = some r')
    (hon : ∀ p < r.program.length, MagicBlocks.OnWord letters (r.program.word p)) :
    ∀ p < r'.program.length, MagicBlocks.OnWord letters (r'.program.word p) := by
  unfold m2Op at h
  obtain ⟨r₂, h₂, rfl⟩ := Option.map_eq_some_iff.mp h
  have hA := m2RotStage_agree ops r d
  have hon₁ := m2RotStage_progOn ops hI hon (d := d)
  have hB₁ := m2RotStage_backward ops hI (d := d)
  set r₁ := m2RotStage ops r d with hr₁
  obtain ⟨more₁, hm₁⟩ := hA.program
  have hlen₁ : r.program.length ≤ r₁.program.length := by rw [hm₁, List.length_append]; omega
  have htb : ∀ t ∈ r₁.trees, t.NodesBelow r₁.program.length := fun t ht => by
    rw [hA.trees] at ht; exact RTree.nodesBelow_le hlen₁ _ (hI.treesBelow t ht)
  have hfit : ∀ t ∈ r₁.trees, t.ReadoutsFit r₁.program := fun t ht => by
    rw [hA.trees] at ht; rw [hm₁]; exact RTree.readoutsFit_of_append _ _ hI.backward _ (hI.treesBelow t ht) (hI.fit t ht)
  have hps : ∀ x ∈ intervalPieces (r₁.m2Fz d), x.1 < r₁.program.length := fun x hx => by
    rw [hA.m2Fz] at hx; have := m2Pieces_below (d := d) hI.toCore x hx; omega
  obtain ⟨hthree, -, -, -⟩ := R.vertexTrees_three hu
  obtain ⟨hx, hx', -⟩ := hA.vertex_facts d (hthree _ (by simp)) (hthree _ (by simp)) (hthree _ (by simp))
  obtain ⟨a₁, a₂, a₃⟩ := m2Merge_facts_of (d := d) hB₁ htb hfit hps hx hx'
  obtain ⟨-, hB, hlt⟩ := m2Wy_facts_of (d := d) hB₁ hps
  have hw : NProgOn (MagicBlocks.OnWord letters) (r₁.m2Wy d).1 := by
    unfold Record.m2Wy m2Write
    split
    · exact hon₁
    · exact writePieces_progOn (wordClosed_onWord letters) hon₁ _ ‹_› hps
  have hon₂ : NProgOn (MagicBlocks.OnWord letters) r₂.program := by
    rw [m2Core_program_eq h₂]
    exact RTree.norm_progOn Kt (wordClosed_onWord letters) _ ((r₁.m2Wy d).1, 2 * r₁.keyBound + 1) hB a₁ a₂ a₃ hw
  unfold m2CloseStage
  split
  · rename_i hdead
    have hpn : r₁.m2Pn d ≠ [] := by
      unfold Record.m2Dead at hdead; simp only [Bool.and_eq_true, decide_eq_true_eq] at hdead; exact hdead.2
    have hps' : intervalPieces (r₁.m2Fz d) ≠ [] := by
      intro e; apply hpn; unfold Record.m2Pn; rw [e]; rfl
    obtain ⟨more, hm⟩ := RTree.norm_grow (r₁.m2Mg d) ((r₁.m2Wy d).1, 2 * r₁.keyBound + 1)
    have hy : (r₁.m2Wy d).2 < r₂.program.length := by
      rw [m2Core_program_eq h₂]
      show (r₁.m2Wy d).2 < ((r₁.m2Mg d).norm ((r₁.m2Wy d).1, 2 * r₁.keyBound + 1)).2.1.1.length
      rw [hm]; simp only [List.length_append]; have := hlt hps'; omega
    exact hon₂.snoc_dual (wordClosed_onWord letters) hy
  · exact hon₂

/-! ## The cleaned state -/

/-- A state without darts is its own cleaning. -/
theorem clean₃_of_isEmpty {D : Type} [Fintype D] [DecidableEq D] [IsEmpty D] (Kt : OpenKit) (st : OState D) :
    st.clean₃ Kt = st := by
  have hv : ∀ s : OState D, s.verts = [] := fun s => by
    cases h : s.verts with
    | nil => rfl
    | cons v _ => exact (IsEmpty.false v.root).elim
  have hd : ∀ s : OState D, s.dropGhosts Kt = s := by
    intro s
    unfold OState.dropGhosts
    apply Function.iterate_fixed
    unfold OState.dropGhost
    rw [hv s]
    cases he : s.ghostEdge with
    | none => simp
    | some e => exact (IsEmpty.false e).elim
  have hw : ∀ s : OState D, s.wrapRoot = s := by
    intro s
    have h := hv s
    unfold OState.wrapRoot
    cases s
    simp only at h
    subst h
    rfl
  unfold OState.clean₃
  rw [hd, hw, hd]

/-- **The cleaning of an unmarked state keeps the invariant and the value.** -/
theorem uinv_clean₃ {D : Type} [Fintype D] [DecidableEq D] (laws : KitLaws Kt letters decs) {st : OState D}
    (hu : UInv Kt letters decs PM st) :
    UInv Kt letters decs PM (st.clean₃ Kt) ∧ ∀ m₁ m₂, (st.clean₃ Kt).value Kt m₁ m₂ = st.value Kt m₁ m₂ := by
  rcases hu.pieces_face with ⟨ds, hp⟩ | ⟨-, hE⟩
  · obtain ⟨hU', hV'⟩ := uinv_dropGhosts laws hu hp
    have hp' : (st.dropGhosts Kt).wrapRoot.pieces = [.face ds] := by
      rw [wrapRoot_pieces, dropGhosts_pieces]; exact hp
    obtain ⟨hU'', hV''⟩ := uinv_dropGhosts laws (uinv_wrapRoot hU') hp'
    exact ⟨hU'', fun m₁ m₂ => by
      unfold OState.clean₃; rw [hV'' m₁ m₂, value_wrapRoot, hV' m₁ m₂]⟩
  · rw [clean₃_of_isEmpty]
    exact ⟨hu, fun _ _ => rfl⟩

/-! ## The face of `ra` -/

/-- **The dart `ra` lies in a face of the record**: its face is white. -/
theorem M2Run.ra_face (hu : UInv Kt letters decs PM st) (R : M2Run Kt K letters decs PM r nm d st) :
    ∃ f ∈ r.faces, r.m2Ra d ∈ f.1 := by
  have hb : st.C.faceColour (st.S.left R.x₀) = true := R.black
  have h₃ : st.C.faceColour (st.S.right R.x₀) = true := by
    rw [st.C.colourAcrossEdge]
    have := st.C.colour_at_next_vertex R.x₀
    rw [hb] at this
    simpa using this.symm
  have hw : st.C.faceColour (st.S.left⁻¹ (st.S.right R.x₀)) = false := by
    have h₁ := st.C.colour_at_next_vertex (st.S.left⁻¹ (st.S.right R.x₀))
    have h₂ : st.S.left (st.S.left⁻¹ (st.S.right R.x₀)) = st.S.right R.x₀ := by simp
    rw [h₂, h₃] at h₁
    cases hc : st.C.faceColour (st.S.left⁻¹ (st.S.right R.x₀)) <;> simp_all
  obtain ⟨f, hf, hm⟩ := R.white_mem_face hu hw
  refine ⟨f, hf, ?_⟩
  unfold Record.m2Ra
  rw [← R.hx, m2ra_enum r.graph R.e R.hL R.hR]
  exact hm

/-- The content of the face of `ra` has a form. -/
theorem m2CupFace_form (hface : ∃ f ∈ r.faces, r.m2Ra d ∈ f.1) (hFS : r.FormsSound K Kt) :
    ∃ fm ∈ r.forms, fm.node = (r.m2CupFace d).2.2 := by
  obtain ⟨f, hf, hm⟩ := hface
  have hs : (r.faces.find? fun f => decide (r.m2Ra d ∈ f.1)).isSome := by
    rw [List.find?_isSome]; exact ⟨f, hf, by simpa using hm⟩
  obtain ⟨g, hg⟩ := Option.isSome_iff_exists.mp hs
  have hgm := List.mem_of_find?_eq_some hg
  unfold Record.m2CupFace
  rw [hg, Option.getD_some]
  exact hFS.2 g hgm

/-! ## The detached trees -/

theorem cupChain_placeCup (ws : WordProgram) :
    ∀ (ps : List ℕ) (a i n : ℕ), ∀ e ∈ cupChain ws ps a i n, ∃ p a' i', e = .placeCup p a' i'
  | [], _, _, _, e, he => absurd he List.not_mem_nil
  | p :: ps, a, i, n, e, he => by
    rcases List.mem_cons.mp he with rfl | he
    · exact ⟨p, a, i, rfl⟩
    · exact cupChain_placeCup ws ps _ _ _ e he

section Move

variable {n : ℕ} {P : Presentation n n} {Rp : ResiduePalette P} (D : FramedProductData P Rp)
  (K) (Kt) (letters) (decs) (PM)

/-- The nodes written by a rotation are no detached trees. -/
theorem rotateNodes_not_detached {K' : RecordKit} {Kt' : OpenKit} {letters' : List ℕ} {bank : Bool → ℕ → Prop}
    {Gen : NVal → Prop} (ops : KitFormOps K' Kt' letters' bank Gen) (s : Record) (fm : BVForm) (p k : ℕ) :
    ∀ e ∈ rotateNodes ops s fm p k, ∀ (t : RTree) (N : ℕ), e ≠ .detached t N := by
  intro e he t N
  simp only [rotateNodes, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl
  · cases fm.right <;> simp [rotSideNode]
  · cases fm.left <;> simp [rotSideNode]
  all_goals simp

/-- **The contraction keeps the detached trees small**: it writes rotations, cups and closings. -/
theorem m2_moveSpecDetached {bank : Bool → ℕ → Prop} {Gen : NVal → Prop} (ops : KitFormOps K Kt letters bank Gen) :
    MoveSpecDetached D K Kt letters decs PM .contraction (m2Op ops) := by
  intro x r d _ _ hs r' h e he t N hE
  unfold m2Op at h
  obtain ⟨r₂, h₂, rfl⟩ := Option.map_eq_some_iff.mp h
  -- the rotation
  have h₁ : (m2RotStage ops r d).DetachedSmall (gsize D x) := by
    unfold m2RotStage
    split
    · intro e he t N hE
      unfold Record.rotFace at he
      split at he
      · exact hs e he t N hE
      · rename_i fm _
        simp only [Record.setForm, Record.setContent] at he
        rw [Record.pushExprs_exprs] at he
        rcases List.mem_append.mp he with he | he
        · exact hs e he t N hE
        · exact absurd hE (rotateNodes_not_detached ops _ fm _ _ e he t N)
    · exact hs
  -- the core
  have h₂' : r₂.DetachedSmall (gsize D x) := by
    intro e he t N hE
    rw [m2Core_exprs h₂] at he
    rcases List.mem_append.mp he with he | he
    · rcases List.mem_append.mp he with he | he
      · exact h₁ e he t N hE
      · obtain ⟨p, a, i, rfl⟩ := cupChain_placeCup _ _ _ _ _ e he
        cases hE
    · obtain ⟨p, a, i, rfl⟩ := cupChain_placeCup _ _ _ _ _ e he
      cases hE
  -- the closing
  unfold m2CloseStage at he
  split at he
  · rcases List.mem_append.mp he with he | he
    · exact h₂' e he t N hE
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl <;> cases hE
  · exact h₂' e he t N hE

/-- **The contraction on records is a move of the run** (Lemma 14.8 with Lemma 14.23), from the invariants of the
run and the sound forms after the move and the description of the cleaned state after it. -/
theorem m2_moveSpec_of {bank : Bool → ℕ → Prop} {Gen : NVal → Prop} (ops : KitFormOps K Kt letters bank Gen)
    (laws : KitLaws Kt letters decs)
    (hRun : ∀ {r r' : Record} {nm : Naming} {Dt : Type} [Fintype Dt] [DecidableEq Dt] {st : OState Dt} {d : ℕ},
      Denotes Kt K r nm st → UInv Kt letters decs PM st → st.Clean → RunInv K r → r.FormsSound K Kt →
      (∀ p < r.program.length, MagicBlocks.OnWord letters (r.program.word p)) →
      M2Run Kt K letters decs PM r nm d st → m2Op ops r d = some r' → RunInv K r' ∧ r'.FormsSound K Kt)
    (hDen : ∀ {r r' : Record} {nm : Naming} {Dt : Type} [Fintype Dt] [DecidableEq Dt] {st : OState Dt} {d : ℕ},
      Denotes Kt K r nm st → UInv Kt letters decs PM st → st.Clean → RunInv K r → r.FormsSound K Kt →
      (∀ p < r.program.length, MagicBlocks.OnWord letters (r.program.word p)) →
      (R : M2Run Kt K letters decs PM r nm d st) → m2Op ops r d = some r' →
      Denotes Kt K r' ((m2RotStage ops r d).m2Naming nm d R.yf R.ys) (R.next.clean₃ Kt)) :
    MoveSpec D K Kt letters decs PM .contraction (m2Op ops) := by
  intro x r d hH hA
  obtain ⟨hrun, hdep, hleaves, hcnt, hcnt4, hkq, hn, hcr, hrd, nm, Dt, _, _, st, hden, hu, hcl, hon, hfs, hval⟩ := hH
  obtain ⟨R⟩ := m2_record_run (letters := letters) (decs := decs) (PM := PM) hden hu hA
  cases h : m2Op ops r d with
  | none =>
    exfalso
    unfold m2Op m2Core at h
    simp at h
  | some r' =>
  obtain ⟨-, -, -, -, e₅, hq⟩ := R.m2Op_counts ops hu hrun h
  obtain ⟨b₁, b₂, b₃, b₄, b₅, b₆, b₇⟩ := R.m2Op_bounds ops hu hrun h hleaves hcr hcnt hrd (vertices_pos x)
  obtain ⟨hu', -, hvalE⟩ := R.next_spec hu laws
  obtain ⟨hu'', hvalC⟩ := uinv_clean₃ laws hu'
  have hon' := R.m2Op_progOn ops hu hrun h hon
  obtain ⟨hrun', hfs'⟩ := hRun hden hu hcl hrun hfs hon R h
  refine ⟨⟨hrun', m2Op_readoutDepths ops hdep h, b₄, b₆, by rw [hq]; omega, hkq, hn, b₅, b₇,
    (m2RotStage ops r d).m2Naming nm d R.yf R.ys, _, inferInstance, inferInstance, R.next.clean₃ Kt,
    hDen hden hu hcl hrun hfs hon R h, hu'', clean_clean₃ Kt R.next, hon', hfs', ?_⟩, by simp only [MoveKind.delta]; omega,
    e₅, by unfold gsize; omega, by unfold gsize; omega, b₃, b₅⟩
  rw [hval, hq]
  unfold uvalue
  rw [hvalC 0 0, hvalE 0 0]

end Move

end SymPlGH.Paper.Section14Record
