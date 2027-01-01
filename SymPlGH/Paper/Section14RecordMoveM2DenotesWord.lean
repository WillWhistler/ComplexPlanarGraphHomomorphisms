module

public import SymPlGH.Paper.Section14RecordMoveM2FacesLegs
public import SymPlGH.Paper.Section14RecordMoveM2Geometry

/-!
# The string of the moved interval read on the state (Lemma 14.8)

A tree of a record stands for a tree of the diagram (`RTree.toCTree`). When it matches a well-formed tree of the state
whose contour word is read letter by letter on its legs, its sides and decoders have one leg for each letter
(`LegsAligned`, transported through `CTree.Merged`), so the letters of every subtree are read on its legs; with the
strings of the readout leaves read on their legs (`Denotes.readoutWords`) every readout leaf reads the string of its
node (`RTree.readWords_of_letters`), and the contour word is the string of the pieces (`tree_word_pieces`).
Hence the word of the interval of the contraction, read on the state, is the string of the pieces of the record's
interval (`m2_intervalWord_pieces`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Open
open SymPlGH.Paper.Section14OpenUnmarked

/-! ## One leg for each letter -/

mutual
/-- **The sides and decoders of a tree have one leg for each letter.** -/
def LegsAligned (K : StrandKit) : CTree → Prop
  | .copy cs => LegsAlignedF K cs
  | .strip W a b c => a.length = W.length ∧ b.length = W.length ∧ LegsAligned K c
  | .decoder d a => a.length = (K.decWord d).length
  | .leaf _ => True

/-- The trees of a forest have one leg for each letter. -/
def LegsAlignedF (K : StrandKit) : CForest → Prop
  | .nil => True
  | .cons t rest => LegsAligned K t ∧ LegsAlignedF K rest
end

theorem length_dualWord_m2d (W : Word) : (WordNode.dualWord W).length = W.length := by
  simp [WordNode.dualWord]

mutual
/-- A tree with one leg for each letter has as many legs as letters. -/
theorem LegsAligned.length (K : StrandKit) : ∀ t : CTree, LegsAligned K t → t.legs.length = (t.word K).length
  | .copy cs, h => LegsAlignedF.length K cs h
  | .strip W a b c, h => by
    simp only [LegsAligned] at h
    simp only [CTree.legs, CTree.word, List.length_append, length_dualWord_m2d, LegsAligned.length K c h.2.2,
      h.1, h.2.1]
  | .decoder _ _, h => h
  | .leaf _, _ => rfl

theorem LegsAlignedF.length (K : StrandKit) : ∀ cs : CForest, LegsAlignedF K cs → cs.legs.length = (cs.word K).length
  | .nil, _ => rfl
  | .cons t rest, h => by
    simp only [CForest.legs, CForest.word, List.length_append, LegsAligned.length K t h.1,
      LegsAlignedF.length K rest h.2]
end

mutual
/-- A well-formed tree has one leg for each letter. -/
theorem LegsAligned.of_WF (K : StrandKit) (letters : List ℕ) : ∀ t : CTree, t.WF K letters → LegsAligned K t
  | .copy cs, h => LegsAlignedF.of_WF K letters cs h
  | .strip _ _ _ c, h => ⟨h.1, h.2.1, LegsAligned.of_WF K letters c h.2.2.2⟩
  | .decoder _ _, h => h
  | .leaf _, _ => trivial

theorem LegsAlignedF.of_WF (K : StrandKit) (letters : List ℕ) : ∀ cs : CForest, cs.WF K letters → LegsAlignedF K cs
  | .nil, _ => trivial
  | .cons t rest, h => ⟨LegsAligned.of_WF K letters t h.1, LegsAlignedF.of_WF K letters rest h.2⟩
end

theorem stack_lengths_m2d : ∀ ps : StripStack, SidesOK ps →
    (stackA ps).length = (stackWord ps).length ∧ (stackB ps).length = (stackWord ps).length
  | [], _ => ⟨rfl, rfl⟩
  | (W, a, b) :: ps, h => by
    obtain ⟨ih₁, ih₂⟩ := stack_lengths_m2d ps fun x hx => h x (List.mem_cons_of_mem _ hx)
    obtain ⟨h₀, h₀'⟩ := h (W, a, b) List.mem_cons_self
    simp only at h₀ h₀'
    simp only [stackA, stackB, stackWord, List.length_append]
    exact ⟨by omega, by omega⟩

theorem LegsAligned.stackOn (K : StrandKit) (C : CTree) : ∀ ps : StripStack, LegsAligned K (stackOn ps C) →
    LegsAligned K C
  | [], h => h
  | (_, _, _) :: ps, h => LegsAligned.stackOn K C ps h.2.2

theorem LegsAlignedF.forestApp (K : StrandKit) : ∀ (xs ys : CForest), LegsAlignedF K xs → LegsAlignedF K ys →
    LegsAlignedF K (forestApp xs ys)
  | .nil, _, _, h => h
  | .cons _ rest, ys, hx, hy => ⟨hx.1, LegsAlignedF.forestApp K rest ys hx.2 hy⟩

mutual
/-- **A record tree with the structure of a state tree with one leg for each letter has one leg for each
letter.** -/
theorem CTree.Merged.legsAligned (K : StrandKit) : ∀ {t T : CTree}, CTree.Merged t T → LegsAligned K T →
    LegsAligned K t
  | _, _, .leaf _, _ => trivial
  | _, _, .decoder _ _, h => h
  | _, _, .strip ps c C _ hs hm, h => by
    have hl := stack_lengths_m2d ps hs
    exact ⟨hl.1, hl.2, CTree.Merged.legsAligned K hm (LegsAligned.stackOn K C ps h)⟩
  | _, _, .copy _ _ hm, h => CForest.MergedF.legsAligned K hm h

theorem CForest.MergedF.legsAligned (K : StrandKit) : ∀ {cs CS : CForest}, CForest.MergedF cs CS →
    LegsAlignedF K CS → LegsAlignedF K cs
  | _, _, .nil, _ => trivial
  | _, _, .cons _ _ _ _ h hs, ha => ⟨CTree.Merged.legsAligned K h ha.1, CForest.MergedF.legsAligned K hs ha.2⟩
  | _, _, .splice _ inner rest _ h, ha =>
    CForest.MergedF.legsAligned K h (LegsAlignedF.forestApp K inner rest ha.1 ha.2)
end

/-! ## The readout leaves read the strings of their nodes -/

theorem map_split_aligned {l₁ l₂ : List ℕ} {w₁ w₂ : Word} (ltr : ℕ → Letter) (hl : l₁.length = w₁.length)
    (h : w₁ ++ w₂ = (l₁ ++ l₂).map ltr) : w₁ = l₁.map ltr ∧ w₂ = l₂.map ltr := by
  rw [List.map_append] at h
  exact List.append_inj h (by simp [hl])

mutual
/-- **The readout leaves of a tree read the strings of their nodes** when its tree of the diagram has one leg for
each letter, its contour word is read on its legs, its readout leaves fit, and the string of every readout leaf is
read on its legs. -/
theorem RTree.readWords_of_letters (K : StrandKit) (ws : WordProgram) (nm : Naming) (ltr : ℕ → Letter) :
    ∀ t : RTree, LegsAligned K (t.toCTree ws nm) → (t.toCTree ws nm).word K = (t.toCTree ws nm).legs.map ltr →
      t.ReadoutsFit ws →
      (∀ o ∈ t.readoutLeaves, (names nm o.1 readSide 0 (ws.word o.2.2.1).length).map ltr = ws.word o.2.2.1) →
      t.ReadWords K ws nm
  | .equality cs, ha, hw, hf, hr => by
    simp only [RTree.toCTree, LegsAligned, CTree.word, CTree.legs] at ha hw
    exact RForest.readWords_of_letters K ws nm ltr cs ha hw hf hr
  | .crossing key p inv c, ha, hw, hf, hr => by
    simp only [RTree.toCTree, LegsAligned, CTree.word, CTree.legs] at ha hw
    obtain ⟨h₁, h₂, h₃⟩ := ha
    have s₁ := map_split_aligned ltr (by rw [h₁, length_dualWord_m2d]) hw
    have s₂ := map_split_aligned ltr (LegsAligned.length K _ h₃) s₁.2
    exact RTree.readWords_of_letters K ws nm ltr c h₃ s₂.1 hf hr
  | .readout key k p d, _, hw, hf, hr => by
    show (RTree.toCTree ws nm (.readout key k p d)).word K = ws.word p
    rw [hw]
    simp only [RTree.toCTree]
    rw [readoutC_legs_of_fits nm key k _ 0 _ hf]
    exact hr (key, k, p, d) (by simp [RTree.readoutLeaves])
  | .corner _, _, _, _, _ => trivial

theorem RForest.readWords_of_letters (K : StrandKit) (ws : WordProgram) (nm : Naming) (ltr : ℕ → Letter) :
    ∀ cs : RForest, LegsAlignedF K (cs.toCForest ws nm) →
      (cs.toCForest ws nm).word K = (cs.toCForest ws nm).legs.map ltr →
      RTree.ReadoutsFit.RForest.ReadoutsFit ws cs →
      (∀ o ∈ cs.readoutLeaves, (names nm o.1 readSide 0 (ws.word o.2.2.1).length).map ltr = ws.word o.2.2.1) →
      RForest.ReadWords K ws nm cs
  | .nil, _, _, _, _ => trivial
  | .cons t rest, ha, hw, hf, hr => by
    simp only [RForest.toCForest, LegsAlignedF, CForest.word, CForest.legs] at ha hw
    have s := map_split_aligned ltr (LegsAligned.length K _ ha.1) hw
    simp only [RForest.readoutLeaves, List.mem_append] at hr
    exact ⟨RTree.readWords_of_letters K ws nm ltr t ha.1 s.1 hf.1 fun o ho => hr o (Or.inl ho),
      RForest.readWords_of_letters K ws nm ltr rest ha.2 s.2 hf.2 fun o ho => hr o (Or.inr ho)⟩
end

/-- **A state tree matching a record tree has the string of its pieces as its contour word**: the state tree is
well formed and its word is read on its legs, the readout leaves of the record tree fit and read the strings of their
nodes on their legs. -/
theorem tree_word_pieces {Kt : OpenKit} {letters : List ℕ} {s : Bool} {T : CTree} {t : RTree} {ws : WordProgram}
    {nm : Naming} {ltr : ℕ → Letter} (hM : CTree.Matches Kt s T (t.toCTree ws nm)) (hWF : T.WF (Kt.strand s) letters)
    (hw : T.word (Kt.strand s) = T.legs.map ltr) (hf : t.ReadoutsFit ws)
    (hr : ∀ o ∈ t.readoutLeaves, (names nm o.1 readSide 0 (ws.word o.2.2.1).length).map ltr = ws.word o.2.2.1) :
    T.word (Kt.strand s) = piecesWord ws t.pieces := by
  have ha : LegsAligned (Kt.strand s) (t.toCTree ws nm) :=
    hM.2.legsAligned (Kt.strand s) (LegsAligned.of_WF _ letters _ (CTree.WF_clean (Kt.strand s) letters T hWF))
  have hw' : (t.toCTree ws nm).word (Kt.strand s) = (t.toCTree ws nm).legs.map ltr := by
    rw [← hM.1.2.1, ← hM.1.legs, hw]
  rw [hM.1.2.1]
  exact RTree.word_pieces _ ws nm t (RTree.readWords_of_letters _ ws nm ltr t ha hw' hf hr)

/-! ## The interval of the contraction -/

theorem stretch_mem_rtrees_m2d {r : Record} {i : ℕ} {g : Bool × RTree} (hg : g ∈ r.stretchOf i) :
    g.2 ∈ r.stretches.flatMap fun s => s.2.map Prod.snd := by
  unfold Record.stretchOf at hg
  cases hl : r.stretches.lookup i with
  | none => rw [hl] at hg; simp at hg
  | some l =>
    rw [hl, Option.getD_some] at hg
    exact List.mem_flatMap.mpr ⟨_, mem_of_lookup hl, List.mem_map_of_mem hg⟩


theorem piecesWord_flatMap (ws : WordProgram) (fs : List (Bool × RTree)) :
    piecesWord ws (intervalPieces fs) = fs.flatMap fun f => piecesWord ws f.2.pieces := by
  simp only [piecesWord, intervalPieces, List.flatMap_assoc]

variable {Kt : OpenKit} {K : RecordKit} {letters : List ℕ} {decs : Bool → List ℕ}
  {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ} {Dt : Type} [Fintype Dt] [DecidableEq Dt]

/-- **A fringe matching a stretch reads the strings of its pieces.** -/
theorem fringe_word_pieces {r : Record} {nm : Naming} {st : OState Dt} (hD : Denotes Kt K r nm st)
    (hu : UInv Kt letters decs PM st) (hI : RunInv K r) {x : Dt} {i : ℕ}
    (h : List.Forall₂ (fun (f : Bool × CTree) (g : Bool × RTree) => f.1 = g.1 ∧
      CTree.Matches Kt f.1 f.2 (g.2.toCTree r.program nm)) (st.fringes x) (r.stretchOf i)) :
    (st.fringes x).flatMap (fun f => f.2.word (Kt.strand f.1)) =
      (r.stretchOf i).flatMap fun g => piecesWord r.program g.2.pieces := by
  have hmem : ∀ g ∈ r.stretchOf i, g.2 ∈ r.rtrees := by
    intro g hg
    unfold Record.stretchOf at hg
    cases hl : r.stretches.lookup i with
    | none => rw [hl] at hg; simp at hg
    | some l =>
      rw [hl, Option.getD_some] at hg
      exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨_, mem_of_lookup hl, List.mem_map_of_mem hg⟩)
  have hfr : ∀ f ∈ st.fringes x, f.2.WF (Kt.strand f.1) letters ∧ f.2.word (Kt.strand f.1) = f.2.legs.map st.ltr :=
    fun f hf => ⟨(hu.fringe_ok x f hf).2.1, (hu.fringe_ok x f hf).2.2.1⟩
  revert hmem hfr
  generalize st.fringes x = fs at h ⊢
  generalize r.stretchOf i = gs at h ⊢
  intro hmem hfr
  induction h with
  | nil => rfl
  | @cons f g fs gs hfg _ ih =>
    simp only [List.flatMap_cons]
    have hg : g.2 ∈ r.rtrees := hmem g List.mem_cons_self
    rw [ih (fun g' hg' => hmem g' (List.mem_cons_of_mem _ hg')) (fun f' hf' => hfr f' (List.mem_cons_of_mem _ hf'))]
    congr 1
    exact tree_word_pieces hfg.2 (hfr f List.mem_cons_self).1 (hfr f List.mem_cons_self).2 (hI.fit _ hg)
      (hD.readoutWords _ hg)

/-- **The word of the interval of the contraction, read on the state, is the string of the pieces of the record's
interval**: the fringes of the edges of `R x₀` and `L x₀` match the stretches of `b` and `c`, and the tree `tz` of
`z` matches the record's tree of `z`. -/
theorem m2_intervalWord_pieces {r : Record} {nm : Naming} {st : OState Dt} {d : ℕ} (hD : Denotes Kt K r nm st)
    (hu : UInv Kt letters decs PM st) (hI : RunInv K r) (R : M2Run Kt K letters decs PM r nm d st) (tz : CTree)
    (hM : CTree.Matches Kt (st.C.shore R.x₀) tz ((r.treeAt (r.m2z d)).2.toCTree r.program nm))
    (hWF : tz.WF (Kt.strand (st.C.shore R.x₀)) letters)
    (hw : tz.word (Kt.strand (st.C.shore R.x₀)) = tz.legs.map st.ltr) :
    intervalWord Kt (st.fringes (st.S.right R.x₀) ++ [(st.C.shore R.x₀, tz)] ++ st.fringes (st.S.left R.x₀)) =
      piecesWord r.program (intervalPieces (r.m2Interval (r.m2z d))) := by
  have eR : r.graph.R (r.m2z d) = (R.e (st.S.right R.x₀)).val := by rw [R.hR, R.hx]; rfl
  have eL : r.graph.L (r.m2z d) = (R.e (st.S.left R.x₀)).val := by rw [R.hL, R.hx]; rfl
  have hz : (r.treeAt (r.m2z d)).2 ∈ r.rtrees := by
    obtain ⟨v, -, hxv, hmem, -, -⟩ := R.treeAt_spec hu R.x₀
    rw [R.hx] at hmem
    exact List.mem_append_left _ (List.mem_map_of_mem hmem)
  rw [piecesWord_flatMap]
  unfold Record.m2Interval
  rw [eR, eL]
  rw [← R.hx] at hM hz ⊢
  split
  · rename_i hd
    have htd : (r.treeAt (R.e R.x₀)).2 = .equality .nil := by
      revert hd
      cases (r.treeAt (R.e R.x₀)).2 with
      | equality cs => cases cs <;> simp [RTree.isEmptyEquality]
      | _ => simp [RTree.isEmptyEquality]
    have hz0 : tz.word (Kt.strand (st.C.shore R.x₀)) = [] := by
      rw [hM.1.2.1, htd]; rfl
    simp only [intervalWord, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, hz0,
      List.nil_append]
    rw [fringe_word_pieces hD hu hI (R.hFr _), fringe_word_pieces hD hu hI (R.hFr _)]
  · simp only [intervalWord, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    rw [fringe_word_pieces hD hu hI (R.hFr _), fringe_word_pieces hD hu hI (R.hFr _),
      tree_word_pieces hM hWF hw (hI.fit _ hz) (hD.readoutWords _ hz)]

mutual
theorem RTree.pieces_below_m2d {b : ℕ} : ∀ t : RTree, t.NodesBelow b → ∀ x ∈ t.pieces, x.1 < b
  | .equality cs, h => RForest.pieces_below_m2d cs h
  | .crossing _ p _ c, h => by
    intro x hx
    simp only [RTree.pieces, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | hx | rfl
    · exact h.1
    · exact RTree.pieces_below_m2d c h.2 x hx
    · exact h.1
  | .readout _ _ p _, h => by
    intro x hx
    simp only [RTree.pieces, List.mem_singleton] at hx
    subst hx; exact h
  | .corner _, _ => by simp [RTree.pieces]

theorem RForest.pieces_below_m2d {b : ℕ} : ∀ cs : RForest, cs.NodesBelow b → ∀ x ∈ cs.pieces, x.1 < b
  | .nil, _ => by simp [RForest.pieces]
  | .cons t rest, h => by
    intro x hx
    simp only [RForest.pieces, List.mem_append] at hx
    rcases hx with hx | hx
    · exact RTree.pieces_below_m2d t h.1 x hx
    · exact RForest.pieces_below_m2d rest h.2 x hx
end

/-- **The record of `z` in the normal form of the lift** is the old record of the vertex of `x₀`: the lift puts the
marks away from it, and its root `x₀` is kept. -/
theorem m2PZ_liftAt {st : OState Dt} (hu : UInv Kt letters decs PM st) {ds : List Dt} (hp : st.pieces = [.face ds])
    {c x₀ : Dt} (spot : LiftSpot st ds c) (move : M2At st.S (fun _ => False) x₀) (away : ¬ st.S.left.SameCycle c x₀)
    (hd : st.black x₀ = true) :
    ∃ u ∈ st.verts, x₀ ∈ u.root :: u.ds ∧ ((st.liftAt c).m2Norm x₀).m2PZ x₀ = u := by
  have inv := (OState.openInv_liftAt hu hp spot).inv
  have mv := spot.m2At hu move away
  obtain ⟨-, h₂, -⟩ := inv.m2_picks mv hd
  have mem : (st.liftAt c).m2Z x₀ ∈ ((st.liftAt c).m2Rest₁ x₀).filter (recordHas x₀) := by
    rw [h₂]; exact List.mem_cons_self
  obtain ⟨hm₁, hz⟩ := List.mem_filter.mp mem
  have hm := (List.mem_filter.mp hm₁).1
  obtain ⟨v, hv, e⟩ := m2_rerooted_mem hm
  rw [e, VRec.reroot_has] at hz
  have hnb : (st.liftAt c).S.right x₀ ∉ v.root :: v.ds := fun h =>
    st.C.mate_at_differentVertex x₀ (inv.record_sameCycle hv hz (by unfold recordHas; exact decide_eq_true h))
  have hnc : (st.liftAt c).S.right ((st.liftAt c).S.left x₀) ∉ v.root :: v.ds := fun h => by
    have hzL : st.S.left.SameCycle (st.S.left x₀) x₀ := ⟨-1, by simp⟩
    exact st.C.mate_at_differentVertex (st.S.left x₀)
      (hzL.trans (inv.record_sameCycle hv hz (by unfold recordHas; exact decide_eq_true h)))
  have hnd : (v.root :: v.ds).Nodup := (inv.records.vertCycle (v.root, v.ds) (List.mem_map_of_mem hv)).2.1
  have hroot : v.reroot (st.liftAt c).cname (m2Roots (st.liftAt c).S x₀ v) = v := by
    unfold m2Roots
    simp only [hnb, hnc, ↓reduceIte]
    exact VRec.reroot_of_not_mem _ _ _ (List.nodup_cons.mp hnd).1
  obtain ⟨u, hu', rfl⟩ := List.mem_map.mp hv
  have hcu : c ∉ u.ds := by
    intro hc
    simp only [hc, ↓reduceIte, recordHas] at hz
    have cyc := hu.records.vertCycle (u.root, u.ds) (List.mem_map_of_mem hu')
    exact away (Equiv.Perm.sameCycle_inv.mp (cyc.sameCycle_of_mem (List.mem_cons_of_mem _ hc)
      (by simpa using hz)))
  simp only [hcu, ↓reduceIte] at hroot hz e
  refine ⟨u, hu', by simpa [recordHas] using hz, ?_⟩
  show (st.liftAt c).m2Z x₀ = u
  rw [e, hroot]

/-- **The word of the interval of the contraction, read on the normal form of the lift, is the string of the node
`Y` of the record** (the node written for the pieces of the moved interval). -/
theorem M2Run.intervalWord_eq {r : Record} {nm : Naming} {st : OState Dt} {d : ℕ} (hD : Denotes Kt K r nm st)
    (hu : UInv Kt letters decs PM st) (hI : RunInv K r) (R : M2Run Kt K letters decs PM r nm d st)
    (hp : intervalPieces (r.m2Interval (r.m2z d)) ≠ []) :
    intervalWord Kt (((st.liftAt R.c).m2Norm R.x₀).m2Fz R.x₀) =
      (m2Write r.program (intervalPieces (r.m2Interval (r.m2z d)))).1.word
        (m2Write r.program (intervalPieces (r.m2Interval (r.m2z d)))).2 := by
  simp only [m2Write, hp, if_false]
  obtain ⟨u, hu', hxu, he⟩ := m2PZ_liftAt hu R.pieces R.spot R.move R.away R.black
  have hF : ((st.liftAt R.c).m2Norm R.x₀).m2Fz R.x₀ =
      st.fringes (st.S.right R.x₀) ++ [(st.C.shore R.x₀, u.tree)] ++ st.fringes (st.S.left R.x₀) := by
    unfold OState.m2Fz
    rw [he]
    rfl
  obtain ⟨v, hv, hxv, hmem, -, hM⟩ := R.treeAt_spec hu R.x₀
  have hvu := uinv_vert_unique hu hv hu' hxv hxu
  subst hvu
  have hroot := (R.z_record hu hv hxv).1
  rw [hroot, R.hx] at hM
  have hok := hu.tree_ok v hv
  rw [hroot] at hok
  rw [hF, m2_intervalWord_pieces hD hu hI R v.tree hM hok.1 hok.2.1]
  have hbelow : ∀ x ∈ intervalPieces (r.m2Interval (r.m2z d)), x.1 < r.program.length := by
    intro x hx
    simp only [intervalPieces, List.mem_flatMap] at hx
    obtain ⟨t, ht, hx⟩ := hx
    refine RTree.pieces_below_m2d t.2 (hI.treesBelow _ ?_) x hx
    simp only [Record.m2Interval, List.mem_append] at ht
    rcases ht with (ht | ht) | ht
    · exact List.mem_append_right _ (stretch_mem_rtrees_m2d ht)
    · split at ht
      · simp at ht
      · simp only [List.mem_singleton] at ht
        subst ht
        rw [← R.hx]; exact List.mem_append_left _ (List.mem_map_of_mem hmem)
    · exact List.mem_append_right _ (stretch_mem_rtrees_m2d ht)
  exact ((writePieces_spec hI.backward _ hp hbelow).2.2.2.1).symm

end SymPlGH.Paper.Section14Record
