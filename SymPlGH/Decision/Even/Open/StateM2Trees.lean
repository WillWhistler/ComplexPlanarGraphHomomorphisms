module

public import SymPlGH.Decision.Even.Open.StateM2Inv

/-!
# The trees after M2

Theorem 42.1 and Lemma 14.8: after M2 (`OState.m2Next`) every root tree is read by the
corners of its vertex (`m2_items`) and the white corners hold legs and marks only (`m2_seg_items`). The merged root
tree reads the strip legs `ys` backwards, the old white corners of `x` up to `b`, the old legs of the interval and the
old corners of `x'` (`m2_merged_items`); the other root trees keep their corners (`m2_rest_items`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Decision.Even.Open

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Source SymPlGH.Source.Permutation

variable {D : Type} [Fintype D] [DecidableEq D]

/-- The corner before a dart at its vertex has the other colour. -/
theorem OState.black_leftInv (st : OState D) (x : D) : st.black (st.S.left⁻¹ x) = !st.black x := by
  change st.C.faceColour (st.S.left (st.S.left⁻¹ x)) = !st.C.faceColour (st.S.left x)
  rw [st.C.colour_at_next_vertex x, show st.S.left (st.S.left⁻¹ x) = x by simp, Bool.not_not]

omit [Fintype D] [DecidableEq D] in
/-- A record whose darts all survive is read on the surviving darts with its tree. -/
theorem VRec.pullTo_of_surv {E : Type} (f : E ↪ D) {v : VRec D} {v' : VRec E} (h : v.pullTo f = some v')
    (surv : ∀ x ∈ v.root :: v.ds, ∃ e, f e = x) :
    v'.tree = v.tree ∧ f v'.root = v.root ∧ v'.ds.map f = v.ds := by
  have hp := pullList_map_of_surv f surv
  unfold VRec.pullTo at h
  split at h
  · cases h
  · rename_i r rest hl
    obtain rfl := Option.some.inj h
    rw [hl, List.map_cons] at hp
    exact ⟨rfl, (List.cons.inj hp).1, (List.cons.inj hp).2⟩

omit [Fintype D] [DecidableEq D] in
/-- Records whose roots survive are all read on the surviving darts, with their trees. -/
theorem filterMap_pullTo_trees {E : Type} (f : E ↪ D) : ∀ l : List (VRec D), (∀ v ∈ l, ∃ e, f e = v.root) →
    (l.filterMap (VRec.pullTo f)).map (·.tree) = l.map (·.tree)
  | [], _ => rfl
  | v :: l, h => by
      obtain ⟨e, he⟩ := h v List.mem_cons_self
      have hv : v.pullTo f = some ⟨e, pullList f v.ds, v.tree⟩ := by
        simp only [VRec.pullTo, ← he, pullList_cons_image]
      rw [List.filterMap_cons_some hv, List.map_cons, List.map_cons,
        filterMap_pullTo_trees f l fun w hw => h w (List.mem_cons_of_mem _ hw)]

/-- The roots of `x` and `x'` lie on the shore opposite to `z`. -/
theorem m2_shores (st : OState D) (d : D) : st.C.shore (st.S.left⁻¹ (st.S.right d)) = !st.C.shore d ∧
    st.C.shore (st.S.right (st.S.left d)) = !st.C.shore d := by
  refine ⟨?_, ?_⟩
  · have h := st.C.shoreAtVertex (st.S.left⁻¹ (st.S.right d))
    rw [show st.S.left (st.S.left⁻¹ (st.S.right d)) = st.S.right d by simp, st.C.shoreAcrossEdge] at h
    exact h.symm
  · rw [st.C.shoreAcrossEdge, st.C.shoreAtVertex]

mutual
/-- **The word of a well-formed tree with listed decoders is a word of the listed letters.** -/
theorem CTree.onWord_word {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ} (laws : KitLaws Kt letters decs)
    (s : Bool) : ∀ t : CTree, t.WF (Kt.strand s) letters → t.DecsIn (decs s) →
      MagicBlocks.OnWord letters (t.word (Kt.strand s))
  | .copy cs, hw, hdec => CForest.onWord_word laws s cs hw hdec
  | .strip W a b c, hw, hdec => by
      obtain ⟨-, -, hW, hc⟩ : a.length = W.length ∧ b.length = W.length ∧ MagicBlocks.OnWord letters W ∧
        c.WF (Kt.strand s) letters := hw
      intro x hx
      simp only [CTree.word, List.mem_append] at hx
      rcases hx with h | h | h
      · exact onWord_dualWord hW x h
      · exact CTree.onWord_word laws s c hc hdec x h
      · exact hW x h
  | .decoder dd _, _, hdec => fun x hx => laws.decLetters s dd hdec x hx
  | .leaf _, _, _ => fun x hx => by simp [CTree.word] at hx

/-- The word of a well-formed forest with listed decoders is a word of the listed letters. -/
theorem CForest.onWord_word {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ} (laws : KitLaws Kt letters decs)
    (s : Bool) : ∀ cs : CForest, cs.WF (Kt.strand s) letters → cs.DecsIn (decs s) →
      MagicBlocks.OnWord letters (cs.word (Kt.strand s))
  | .nil, _, _ => fun x hx => by simp [CForest.word] at hx
  | .cons t rest, hw, hdec => by
      intro x hx
      rcases List.mem_append.mp hx with h | h
      · exact CTree.onWord_word laws s t hw.1 hdec.1 x h
      · exact CForest.onWord_word laws s rest hw.2 hdec.2 x h
end

mutual
/-- Renaming the legs keeps the decoders. -/
theorem CTree.DecsIn_mapLegs (ds : List ℕ) (f : ℕ → ℕ) : ∀ t : CTree, (t.mapLegs f).DecsIn ds ↔ t.DecsIn ds
  | .copy cs => CForest.DecsIn_mapLegs ds f cs
  | .strip _ _ _ c => CTree.DecsIn_mapLegs ds f c
  | .decoder _ _ => Iff.rfl
  | .leaf _ => Iff.rfl

/-- Renaming the legs of a forest keeps the decoders. -/
theorem CForest.DecsIn_mapLegs (ds : List ℕ) (f : ℕ → ℕ) : ∀ cs : CForest, (cs.mapLegs f).DecsIn ds ↔ cs.DecsIn ds
  | .nil => Iff.rfl
  | .cons t rest => and_congr (CTree.DecsIn_mapLegs ds f t) (CForest.DecsIn_mapLegs ds f rest)
end

/-- Renaming names `y` to names `y'` with the same letters keeps the letters. -/
theorem ltr_renameTo {ltr : ℕ → Letter} {y y' : List ℕ} (nd : y.Nodup) (hl : y.length = y'.length)
    (h : y'.map ltr = y.map ltr) : ∀ n ∈ y, ltr (renameTo y y' n) = ltr n := by
  have hm := map_renameTo y y' nd hl
  have : y.map (fun n => ltr (renameTo y y' n)) = y.map ltr := by
    have e : y.map (fun n => ltr (renameTo y y' n)) = (y.map (renameTo y y')).map ltr := by simp
    rw [e, hm, h]
  exact List.map_inj_left.mp this

omit [Fintype D] [DecidableEq D] in
/-- Over darts that all survive, a list function read at the original addresses is read on the old list. -/
theorem flatMap_pullList_of_surv {E β : Type} (f : E ↪ D) (g : D → List β) {L : List D}
    (surv : ∀ x ∈ L, ∃ e, f e = x) : (pullList f L).flatMap (fun e => g (f e)) = L.flatMap g := by
  conv_rhs => rw [← pullList_map_of_surv f surv]
  rw [List.flatMap_map]

omit [Fintype D] [DecidableEq D] in
/-- The detached trees are kept by reading the faces anew and on the surviving darts. -/
theorem treePieces_pullTo_mapFace {E : Type} (f : E ↪ D) (tr : List D → List D) : ∀ ps : List (Piece D),
    treePieces ((ps.map (Piece.mapFace tr)).map (Piece.pullTo f)) = treePieces ps
  | [] => rfl
  | .face L :: ps => by
      simp only [List.map_cons, Piece.mapFace, Piece.pullTo, treePieces, treePieces_pullTo_mapFace f tr ps]
  | .tree m t :: ps => by
      simp only [List.map_cons, Piece.mapFace, Piece.pullTo, treePieces, treePieces_pullTo_mapFace f tr ps]

omit [Fintype D] [DecidableEq D] in
/-- A detached tree read anew on the surviving darts is an old detached tree. -/
theorem mem_tree_pullTo_mapFace {E : Type} (f : E ↪ D) (tr : List D → List D) {ps : List (Piece D)} {m : ℕ}
    {t : CTree} (h : Piece.tree m t ∈ (ps.map (Piece.mapFace tr)).map (Piece.pullTo f)) : Piece.tree m t ∈ ps := by
  rw [List.map_map, List.mem_map] at h
  obtain ⟨p, hp, e⟩ := h
  cases p with
  | face L => simp [Piece.mapFace, Piece.pullTo] at e
  | tree m' t' =>
    simp only [Function.comp_apply, Piece.mapFace, Piece.pullTo, Piece.tree.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    exact hp

section Trees

variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ}
  {st : OState D} (inv : StateInv Kt letters decs PM st) {d : D} (move : M2At st.S st.markedP d)
  (hd : st.black d = true) (normal : M2Normal st d) (yf ys : List ℕ)

include hd in
/-- The corner of `x` at `b = right d` is white. -/
theorem m2_b_white : st.black (st.S.right d) = false := by
  change st.C.faceColour (st.S.left (st.S.right d)) = false
  rw [st.C.colour_at_next_vertex, (m2_colours hd).2]
  rfl

include move hd in
/-- The corner of `z` at `c = left d` is white. -/
theorem m2_c_white : st.black (st.S.left d) = false := by
  change st.C.faceColour (st.S.left (st.S.left d)) = false
  rw [show st.S.left (st.S.left d) = d from move.1.second_to_first]
  exact (m2_colours hd).1

include hd in
/-- The corner of `x'` at `rg` is white. -/
theorem m2_rg_white : st.black (st.m2rg d) = false := by
  rw [OState.m2rg, OState.black_leftInv, (m2_roots_black hd).2]
  rfl

include inv move normal in
/-- **The darts of the merged vertex all survive M2.** -/
theorem m2_merged_keep (Kt' : OpenKit) : ∀ x ∈ (st.m2Merged Kt' d ys).root :: (st.m2Merged Kt' d ys).ds,
    x ≠ d ∧ x ≠ st.S.left d ∧ x ≠ st.S.right d ∧ x ≠ st.S.right (st.S.left d) := by
  obtain ⟨t, t', hX, hX', -, bT, -, -, -, -, -⟩ := m2_merged_darts inv normal
  have nd := inv.verts_nodup
  rw [normal.verts_eq] at nd
  obtain ⟨notX, nd₁⟩ := List.nodup_cons.mp nd
  obtain ⟨notZ, -⟩ := List.nodup_cons.mp nd₁
  have uniq : ∀ {x : D} {v w : VRec D}, v ∈ st.verts → w ∈ st.verts → v ≠ w → recordHas x v = true →
      recordHas x w = true → False := fun hv hw ne h₁ h₂ => ne (inv.record_unique _ hv _ hw h₁ h₂)
  have neXZ : st.m2PX d ≠ st.m2PZ d := fun e => notX (by rw [e]; exact List.mem_cons_self)
  have neXX' : st.m2PX d ≠ st.m2PX' d := fun e => notX (by rw [e]; exact List.mem_cons_of_mem _ List.mem_cons_self)
  have neZX' : st.m2PZ d ≠ st.m2PX' d := fun e => notZ (by rw [e]; exact List.mem_cons_self)
  have dZ : recordHas d (st.m2PZ d) = true := by simp [recordHas, normal.rootZ]
  have cZ : recordHas (st.S.left d) (st.m2PZ d) = true := by simp [recordHas, normal.dsZ]
  have bX : recordHas (st.S.right d) (st.m2PX d) = true := by simp [recordHas, hX]
  have rcX' : recordHas (st.S.right (st.S.left d)) (st.m2PX' d) = true := by simp [recordHas, normal.rootX']
  have ndX' := inv.vert_nodup normal.mem_x'
  rw [normal.rootX'] at ndX'
  have caseX : ∀ x, recordHas x (st.m2PX d) = true → x ≠ st.S.right d →
      x ≠ d ∧ x ≠ st.S.left d ∧ x ≠ st.S.right d ∧ x ≠ st.S.right (st.S.left d) := fun x hx hb =>
    ⟨fun e => uniq normal.memX normal.mem_z neXZ hx (by rw [e]; exact dZ),
      fun e => uniq normal.memX normal.mem_z neXZ hx (by rw [e]; exact cZ), hb,
      fun e => uniq normal.memX normal.mem_x' neXX' hx (by rw [e]; exact rcX')⟩
  have caseX' : ∀ x ∈ (st.m2PX' d).ds,
      x ≠ d ∧ x ≠ st.S.left d ∧ x ≠ st.S.right d ∧ x ≠ st.S.right (st.S.left d) := fun x hx => by
    have hx' : recordHas x (st.m2PX' d) = true := by simp [recordHas, hx]
    exact ⟨fun e => uniq normal.mem_z normal.mem_x' neZX' (by rw [e]; exact dZ) hx',
      fun e => uniq normal.mem_z normal.mem_x' neZX' (by rw [e]; exact cZ) hx',
      fun e => uniq normal.memX normal.mem_x' neXX' (by rw [e]; exact bX) hx',
      fun e => (List.nodup_cons.mp ndX').1 (by rw [← e]; exact hx)⟩
  have hds : (st.m2Merged Kt' d ys).ds = t ++ (st.m2PX' d).ds := by
    simp only [OState.m2Merged, hX, List.dropLast_concat]
  intro x hx
  rw [show (st.m2Merged Kt' d ys).root = (st.m2PX d).root from normal.rootX.symm, hds] at hx
  rcases List.mem_cons.mp hx with h | h
  · exact caseX x (by simp [recordHas, h]) (by rw [h, normal.rootX]; exact (m2_keep_ra move).2.2.1)
  · rcases List.mem_append.mp h with h | h
    · exact caseX x (by simp [recordHas, hX, h]) (fun e => bT (by rw [← e]; exact h))
    · exact caseX' x h

include inv move hd normal in
/-- **The contour of the merged root tree** is read by the corners of the merged vertex after M2: the strip legs
backwards, the old white corners of `x` up to `b`, the old legs of the interval and the old corners of `x'`. -/
theorem m2_merged_items (Kt' : OpenKit) :
    (st.m2Merged Kt' d ys).tree.items = ((st.m2Merged Kt' d ys).ds.map (st.m2CornerItems d ys)).flatten := by
  obtain ⟨t, t', hX, hX', raT, -, rgT', tX', t'X, hnil, hcons⟩ := m2_merged_darts inv normal
  have itX := inv.items _ normal.memX
  have itX' := inv.items _ normal.mem_x'
  rw [hX] at itX
  rw [hX'] at itX'
  have bW := m2_b_white hd
  have rgW := m2_rg_white hd
  have ci : ∀ x, st.black x = false → st.cornerItems x = st.seg x := fun x hx => by
    simp [OState.cornerItems, hx]
  have mci : ∀ x, st.black x = false → st.m2CornerItems d ys x = st.m2Seg d ys x := fun x hx => by
    simp [OState.m2CornerItems, hx]
  have raX : st.S.left⁻¹ (st.S.right d) ∈ (st.m2PX d).root :: (st.m2PX d).ds := by
    rw [normal.rootX]; exact List.mem_cons_self
  have restT' : (t'.map (st.m2CornerItems d ys)).flatten = (t'.map st.cornerItems).flatten := by
    congr 1
    refine List.map_congr_left fun x hx => m2_cornerItems_eq ys ?_ ?_ ?_
    · intro e; exact t'X x hx (by rw [e]; exact raX)
    · intro e
      rcases t with _ | ⟨h₀, t₂⟩
      · exact rgT' (by rw [← hnil rfl, ← e]; exact hx)
      · obtain ⟨h0, -⟩ := hcons h₀ t₂ rfl
        exact t'X x hx (by rw [e, ← h0, hX]; exact List.mem_cons_of_mem _ List.mem_cons_self)
    · intro e; exact rgT' (by rw [← e]; exact hx)
  have Sm := m2_Sm_eq inv move hd normal
  rcases t with _ | ⟨h₀, t₂⟩
  · have hh := hnil rfl
    have hds : (st.m2Merged Kt' d ys).ds = st.m2rg d :: t' := by
      simp [OState.m2Merged, hX, hX']
    have seg_rg : st.m2Seg d ys (st.m2rg d) = ys.reverse.map Sum.inl ++ st.m2Sm d := by
      simp [OState.m2Seg, hh]
    rw [hds, List.map_cons, List.flatten_cons, mci _ rgW, seg_rg, restT', Sm]
    simp only [List.nil_append, List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil,
      ci _ bW, ci _ rgW] at itX itX'
    simp only [OState.m2Merged, m2Tree, CTree.items, CForest.items, itX, itX', List.append_nil, List.append_assoc]
  · obtain ⟨h0, hh'⟩ := hcons h₀ t₂ rfl
    have ndX := inv.vert_nodup normal.memX
    rw [normal.rootX, hX] at ndX
    have h₀t₂ : h₀ ∉ t₂ := fun h => by
      have := (List.nodup_cons.mp (List.nodup_cons.mp ndX).2).1
      exact this (List.mem_append_left _ h)
    have hW : st.black h₀ = false := by
      have hh : st.m2h d = st.S.left⁻¹ (st.S.left⁻¹ (st.S.right d)) := by
        unfold OState.m2h at hh' ⊢
        by_cases hl : (st.m2PX d).ds.length = 1
        · rw [ite_eq_left hl] at hh'; exact absurd rfl hh'
        · rw [ite_eq_right hl]
      rw [h0, hh, OState.black_leftInv, (m2_roots_black hd).1]
      rfl
    have hds : (st.m2Merged Kt' d ys).ds = h₀ :: (t₂ ++ st.m2rg d :: t') := by
      show (st.m2PX d).ds.dropLast ++ (st.m2PX' d).ds = _
      rw [hX, hX', List.dropLast_concat, List.cons_append]
    have restT₂ : (t₂.map (st.m2CornerItems d ys)).flatten = (t₂.map st.cornerItems).flatten := by
      congr 1
      refine List.map_congr_left fun x hx => m2_cornerItems_eq ys ?_ ?_ ?_
      · intro e; exact raT (by rw [← e]; exact List.mem_cons_of_mem _ hx)
      · intro e; exact h₀t₂ (by rw [h0, ← e]; exact hx)
      · intro e
        exact tX' x (List.mem_cons_of_mem _ hx) (by rw [e, hX']; exact List.mem_cons_of_mem _ List.mem_cons_self)
    have seg_h : st.m2Seg d ys h₀ = ys.reverse.map Sum.inl ++ st.seg h₀ := by
      rw [h0]
      simp [OState.m2Seg, hh']
    have seg_rg : st.m2Seg d ys (st.m2rg d) = st.m2Sm d := by
      simp [OState.m2Seg, hh', Ne.symm hh']
    rw [hds, List.map_cons, List.flatten_cons, List.map_append, List.flatten_append, List.map_cons,
      List.flatten_cons, mci _ hW, seg_h, restT₂, mci _ rgW, seg_rg, restT', Sm]
    simp only [List.cons_append, List.map_cons, List.map_append, List.map_nil, List.flatten_cons,
      List.flatten_append, List.flatten_nil, List.append_nil, ci _ bW, ci _ hW, ci _ rgW] at itX itX'
    simp only [OState.m2Merged, m2Tree, CTree.items, CForest.items, itX, itX', List.append_nil, List.append_assoc]

include inv normal in
/-- **The other root trees** are read by their old corners after M2. -/
theorem m2_rest_items : ∀ v ∈ st.m2PRest, v.tree.items = (v.ds.map (st.m2CornerItems d ys)).flatten := by
  obtain ⟨t, t', hX, hX', -, -, -, -, -, hnil, hcons⟩ := m2_merged_darts inv normal
  intro v hv
  have nd := inv.verts_nodup
  rw [normal.verts_eq] at nd
  obtain ⟨notX, nd₁⟩ := List.nodup_cons.mp nd
  obtain ⟨-, nd₂⟩ := List.nodup_cons.mp nd₁
  obtain ⟨notX', -⟩ := List.nodup_cons.mp nd₂
  have vMem : v ∈ st.verts := by
    rw [normal.verts_eq]
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hv))
  rw [inv.items v vMem]
  congr 1
  refine List.map_congr_left fun x hx => ?_
  have hasV : recordHas x v = true := by simp [recordHas, hx]
  have offX : recordHas x (st.m2PX d) = true → False := fun h => by
    have : st.m2PX d ∈ st.m2PRest := by rw [← inv.record_unique _ vMem _ normal.memX hasV h]; exact hv
    exact notX (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ this))
  have offX' : recordHas x (st.m2PX' d) = true → False := fun h => by
    have : st.m2PX' d ∈ st.m2PRest := by rw [← inv.record_unique _ vMem _ normal.mem_x' hasV h]; exact hv
    exact notX' this
  have rgX' : recordHas (st.m2rg d) (st.m2PX' d) = true := by simp [recordHas, hX']
  refine (m2_cornerItems_eq ys ?_ ?_ ?_).symm
  · intro e; exact offX (by rw [e]; simp [recordHas, normal.rootX])
  · intro e
    rcases t with _ | ⟨h₀, t₂⟩
    · exact offX' (by rw [e, hnil rfl]; exact rgX')
    · obtain ⟨h0, -⟩ := hcons h₀ t₂ rfl
      exact offX (by rw [e, ← h0]; simp [recordHas, hX])
  · intro e; exact offX' (by rw [e]; exact rgX')

include inv move normal in
/-- **A record after M2** is the merged record or another record read on the surviving darts, with its tree. -/
theorem m2_next_vert (Kt' : OpenKit) {v : VRec (move.cut st.C).Dart} (hv : v ∈ (st.m2Next Kt' d move yf ys).verts) :
    ∃ w ∈ st.m2Merged Kt' d ys :: st.m2PRest, v.tree = w.tree ∧ (move.cut st.C).flag v.root = w.root ∧
      v.ds.map (move.cut st.C).flag = w.ds := by
  change v ∈ (st.m2Merged Kt' d ys :: st.m2PRest).filterMap (VRec.pullTo (move.cut st.C).flag) at hv
  obtain ⟨w, hw, hwv⟩ := List.mem_filterMap.mp hv
  have keep : ∀ x ∈ w.root :: w.ds, ∃ e, (move.cut st.C).flag e = x := by
    intro x hx
    refine (move.cut_flag_iff st.C x).mpr ?_
    rcases List.mem_cons.mp hw with h | h
    · rw [h] at hx; exact m2_merged_keep inv move normal ys Kt' x hx
    · exact m2_rest_disjoint inv normal w h x hx
  exact ⟨w, hw, VRec.pullTo_of_surv _ hwv keep⟩

include inv move normal in
/-- The trees after M2 are the merged tree and the other trees. -/
theorem m2_next_trees (Kt' : OpenKit) :
    (st.m2Next Kt' d move yf ys).verts.map (·.tree) = (st.m2Merged Kt' d ys :: st.m2PRest).map (·.tree) := by
  show ((st.m2Merged Kt' d ys :: st.m2PRest).filterMap (VRec.pullTo (move.cut st.C).flag)).map (·.tree) = _
  refine filterMap_pullTo_trees _ _ fun w hw => ?_
  rcases List.mem_cons.mp hw with h | h
  · rw [h]; exact (move.cut_flag_iff st.C _).mpr (m2_keep_ra move)
  · exact (move.cut_flag_iff st.C _).mpr (m2_rest_disjoint inv normal w h w.root List.mem_cons_self)

/-- The shore of a record after M2 is the shore of its record before. -/
theorem m2_next_shore (Kt' : OpenKit) {v : VRec (move.cut st.C).Dart} {w : VRec D}
    (root : (move.cut st.C).flag v.root = w.root) :
    (st.m2Next Kt' d move yf ys).C.shore v.root = st.C.shore w.root := by
  rw [← root]
  exact (move.cut st.C).shore v.root

include inv move hd normal in
/-- **The root trees after M2 are read by their corners.** -/
theorem m2_items (Kt' : OpenKit) : ∀ v ∈ (st.m2Next Kt' d move yf ys).verts,
    v.tree.items = (v.ds.map (st.m2Next Kt' d move yf ys).cornerItems).flatten := by
  intro v hv
  obtain ⟨w, hw, tree, -, ds⟩ := m2_next_vert inv move normal yf ys Kt' hv
  have ci : v.ds.map (st.m2Next Kt' d move yf ys).cornerItems = w.ds.map (st.m2CornerItems d ys) := by
    rw [← ds, List.map_map]
    exact List.map_congr_left fun e _ => m2_cornerItems move yf ys Kt' e
  rw [ci, tree]
  rcases List.mem_cons.mp hw with h | h
  · rw [h]; exact m2_merged_items inv move hd normal ys Kt'
  · exact m2_rest_items inv normal ys w h

include inv move hd in
/-- **The white corners after M2 hold legs and marks only**, at the original addresses. -/
theorem m2_seg_items_at : ∀ x, st.black x = false → ∀ i ∈ st.m2Seg d ys x,
    (∃ n, i = Sum.inl n) ∨ i = Sum.inr markOne ∨ i = Sum.inr markTwo := by
  have segOk := inv.seg_items
  have bW := m2_b_white hd
  have cW := m2_c_white move hd
  have rgW := m2_rg_white hd
  have legOk : ∀ (l : List ℕ), ∀ i ∈ l.map (Sum.inl : ℕ → Item),
      (∃ n, i = Sum.inl n) ∨ i = Sum.inr markOne ∨ i = Sum.inr markTwo := by
    intro l i hi
    obtain ⟨n, -, rfl⟩ := List.mem_map.mp hi
    exact Or.inl ⟨n, rfl⟩
  have smOk : ∀ i ∈ st.m2Sm d, (∃ n, i = Sum.inl n) ∨ i = Sum.inr markOne ∨ i = Sum.inr markTwo := by
    intro i hi
    simp only [OState.m2Sm, List.mem_append] at hi
    rcases hi with (((h | h) | h) | h) | h
    · exact segOk _ bW i h
    · exact legOk _ i h
    · exact segOk _ cW i h
    · exact legOk _ i h
    · exact segOk _ rgW i h
  intro x hx i hi
  unfold OState.m2Seg at hi
  by_cases hhr : st.m2h d = st.m2rg d
  · rw [ite_eq_left hhr] at hi
    by_cases hx₁ : x = st.m2rg d
    · rw [ite_eq_left hx₁] at hi
      rcases List.mem_append.mp hi with h | h
      · exact legOk _ i h
      · exact smOk i h
    · rw [ite_eq_right hx₁] at hi
      exact segOk x hx i hi
  · rw [ite_eq_right hhr] at hi
    by_cases hx₂ : x = st.m2h d
    · rw [ite_eq_left hx₂] at hi
      rcases List.mem_append.mp hi with h | h
      · exact legOk _ i h
      · exact segOk (st.m2h d) (by rw [← hx₂]; exact hx) i h
    · rw [ite_eq_right hx₂] at hi
      by_cases hx₃ : x = st.m2rg d
      · rw [ite_eq_left hx₃] at hi
        exact smOk i hi
      · rw [ite_eq_right hx₃] at hi
        exact segOk x hx i hi

include inv move hd in
/-- **The white corners after M2 hold legs and marks only.** -/
theorem m2_seg_items (Kt' : OpenKit) : ∀ e, (st.m2Next Kt' d move yf ys).black e = false →
    ∀ i ∈ (st.m2Next Kt' d move yf ys).seg e, (∃ n, i = Sum.inl n) ∨ i = Sum.inr markOne ∨ i = Sum.inr markTwo := by
  intro e he i hi
  rw [OState.m2Next, OState.onCut_black] at he
  exact m2_seg_items_at inv move hd ys _ he i hi

include normal in
/-- A record other than those of `x`, `z`, `x'` is a record of the state. -/
theorem m2_rest_mem {w : VRec D} (h : w ∈ st.m2PRest) : w ∈ st.verts := by
  rw [normal.verts_eq]
  exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h))

/-! ### The interval and the merged tree -/

include inv move hd normal in
/-- **The interval of M2**: the fringes of `b`, the tree of `z` on the shore of `z`, the fringes of `c`; trees without
leaves, well formed, reading the letters of their legs, with listed decoders. -/
theorem m2_interval_ok : ∀ f ∈ st.m2Fz d, f.2.leaves = [] ∧ f.2.WF (Kt.strand f.1) letters ∧
    f.2.word (Kt.strand f.1) = st.legWord f.2.legs ∧ f.2.DecsIn (decs f.1) := by
  intro f hf
  simp only [OState.m2Fz, List.mem_append, List.mem_singleton] at hf
  rcases hf with (h | rfl) | h
  · exact inv.fringe_ok _ f h
  · obtain ⟨wf, word, dec⟩ := inv.tree_ok _ normal.mem_z
    rw [normal.rootZ] at wf word dec
    exact ⟨(m2_z_tree inv move hd normal).2.2, wf, word, dec⟩
  · exact inv.fringe_ok _ f h

include inv move hd normal in
/-- The interval word reads the letters of the legs of the interval. -/
theorem m2_intervalWord : intervalWord Kt (st.m2Fz d) = st.legWord (intervalLegs (st.m2Fz d)) := by
  unfold intervalWord intervalLegs OState.legWord
  rw [List.map_flatMap]
  exact List.flatMap_congr fun f hf => (m2_interval_ok inv move hd normal f hf).2.2.1

include inv move hd normal in
/-- The interval word is a word of the listed letters. -/
theorem m2_interval_onWord (laws : KitLaws Kt letters decs) :
    MagicBlocks.OnWord letters (intervalWord Kt (st.m2Fz d)) := by
  intro x hx
  obtain ⟨f, hf, hx⟩ := List.mem_flatMap.mp hx
  obtain ⟨-, wf, -, dec⟩ := m2_interval_ok inv move hd normal f hf
  exact CTree.onWord_word laws f.1 f.2 wf dec x hx

include inv normal in
/-- **The legs of the interval are distinct.** -/
theorem m2_interval_nodup : (intervalLegs (st.m2Fz d)).Nodup := by
  have nd : st.objLegs.Nodup := inv.legs_obj.nodup_iff.mpr inv.legs_nodup
  rw [List.nodup_iff_count_le_one] at nd ⊢
  intro n
  have h := nd n
  unfold OState.objLegs at h
  rw [normal.verts_eq, normal.blacks_eq, normal.face] at h
  simp only [List.flatMap_cons, List.flatten_cons, List.cons_append, List.flatMap_append, List.count_append,
    Deco.fringeLegs, OState.deco] at h
  simp only [OState.m2Fz, intervalLegs, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    List.count_append]
  omega

include inv move hd normal in
/-- **The merged root tree is well formed**, reads the letters of its legs and lists its decoders, on the shore of
`x` and `x'`. -/
theorem m2_merged_tree_ok (laws : KitLaws Kt letters decs) (fresh : M2Fresh Kt st d yf ys) :
    (st.m2Merged Kt d ys).tree.WF (Kt.strand (st.C.shore (st.S.left⁻¹ (st.S.right d)))) letters ∧
    (st.m2Merged Kt d ys).tree.word (Kt.strand (st.C.shore (st.S.left⁻¹ (st.S.right d)))) =
      st.legWord (st.m2Merged Kt d ys).tree.legs ∧
    (st.m2Merged Kt d ys).tree.DecsIn (decs (st.C.shore (st.S.left⁻¹ (st.S.right d)))) := by
  have shX : st.C.shore (st.m2PX d).root = st.C.shore (st.S.left⁻¹ (st.S.right d)) := by rw [normal.rootX]
  have shX' : st.C.shore (st.m2PX' d).root = st.C.shore (st.S.left⁻¹ (st.S.right d)) := by
    rw [normal.rootX', (m2_shores st d).2, (m2_shores st d).1]
  obtain ⟨wfX, wordX, decX⟩ := inv.tree_ok _ normal.memX
  obtain ⟨wfX', wordX', decX'⟩ := inv.tree_ok _ normal.mem_x'
  rw [shX] at wfX wordX decX
  rw [shX'] at wfX' wordX' decX'
  have hY := m2_intervalWord inv move hd normal
  have lenY : (intervalLegs (st.m2Fz d)).length = (intervalWord Kt (st.m2Fz d)).length := by
    rw [hY, OState.legWord, List.length_map]
  have lenS : ys.reverse.length = (intervalWord Kt (st.m2Fz d)).length := by
    have := congrArg List.length fresh.letters_s
    simp only [List.length_map] at this
    rw [List.length_reverse, this]
  have hdual : WordNode.dualWord (intervalWord Kt (st.m2Fz d)) = ys.reverse.map st.ltr := by
    rw [dualWord_eq_map_flip, ← fresh.letters_s, List.map_reverse]
  refine ⟨?_, ?_, ?_⟩
  · simp only [OState.m2Merged, m2Tree, CTree.WF, CForest.WF, and_true]
    exact ⟨⟨lenS, lenY, m2_interval_onWord inv move hd normal laws, wfX⟩, wfX'⟩
  · simp only [OState.m2Merged, m2Tree, CTree.word, CForest.word, CTree.legs, CForest.legs, OState.legWord,
      List.map_append, List.append_nil, hdual, wordX, wordX']
    rw [hY, OState.legWord]
  · simp only [OState.m2Merged, m2Tree, CTree.DecsIn, CForest.DecsIn, and_true]
    exact ⟨decX, decX'⟩

/-! ### The fields of the trees and legs after M2 -/

include inv move hd normal in
/-- **The root trees after M2 are well formed**, read the letters of their legs and list their decoders. -/
theorem m2_tree_ok (laws : KitLaws Kt letters decs) (fresh : M2Fresh Kt st d yf ys) :
    ∀ v ∈ (st.m2Next Kt d move yf ys).verts,
      v.tree.WF (Kt.strand ((st.m2Next Kt d move yf ys).C.shore v.root)) letters ∧
      v.tree.word (Kt.strand ((st.m2Next Kt d move yf ys).C.shore v.root)) =
        (st.m2Next Kt d move yf ys).legWord v.tree.legs ∧
      v.tree.DecsIn (decs ((st.m2Next Kt d move yf ys).C.shore v.root)) := by
  intro v hv
  obtain ⟨w, hw, tree, root, -⟩ := m2_next_vert inv move normal yf ys Kt hv
  rw [m2_next_shore move yf ys Kt root, tree]
  change w.tree.WF _ letters ∧ w.tree.word _ = st.legWord w.tree.legs ∧ w.tree.DecsIn _
  rcases List.mem_cons.mp hw with h | h
  · rw [h]; exact m2_merged_tree_ok inv move hd normal yf ys laws fresh
  · exact inv.tree_ok w (m2_rest_mem normal h)

include inv move hd normal in
/-- **The leaves of the trees after M2 are distinct.** -/
theorem m2_leaves_nodup (Kt' : OpenKit) :
    ((st.m2Next Kt' d move yf ys).verts.flatMap fun v => v.tree.leaves).Nodup := by
  have h := inv.leaves_nodup
  rw [normal.verts_eq] at h
  have e : ((st.m2Next Kt' d move yf ys).verts.flatMap fun v => v.tree.leaves) =
      ((st.m2Merged Kt' d ys :: st.m2PRest).map (·.tree)).flatMap CTree.leaves := by
    rw [← m2_next_trees inv move normal yf ys Kt']
    exact (List.flatMap_map _ _ _).symm
  rw [e, List.map_cons, List.flatMap_cons, List.flatMap_map]
  simp only [List.flatMap_cons, (m2_z_tree inv move hd normal).2.2, List.nil_append] at h
  simpa only [OState.m2Merged, m2Tree, CTree.leaves, CForest.leaves, List.append_nil, List.append_assoc] using h

include inv move normal in
/-- **The marked trees after M2 lie on the shore `L`.** -/
theorem m2_marks_left (Kt' : OpenKit) : ∀ v ∈ (st.m2Next Kt' d move yf ys).verts,
    (Sum.inr markOne ∈ v.tree.items ∨ Sum.inr markTwo ∈ v.tree.items) →
      (st.m2Next Kt' d move yf ys).C.shore v.root = false := by
  intro v hv hm
  obtain ⟨w, hw, tree, root, -⟩ := m2_next_vert inv move normal yf ys Kt' hv
  rw [m2_next_shore move yf ys Kt' root]
  rw [tree] at hm
  rcases List.mem_cons.mp hw with h | h
  · rw [h] at hm ⊢
    have hm' : (Sum.inr markOne ∈ (st.m2PX d).tree.items ∨ Sum.inr markTwo ∈ (st.m2PX d).tree.items) ∨
        (Sum.inr markOne ∈ (st.m2PX' d).tree.items ∨ Sum.inr markTwo ∈ (st.m2PX' d).tree.items) := by
      simp [OState.m2Merged, m2Tree, CTree.items, CForest.items] at hm
      tauto
    rcases hm' with hx | hx
    · have := inv.marks_left _ normal.memX hx
      rw [normal.rootX] at this
      exact this
    · have := inv.marks_left _ normal.mem_x' hx
      rw [normal.rootX', (m2_shores st d).2, ← (m2_shores st d).1] at this
      exact this
  · exact inv.marks_left w (m2_rest_mem normal h) hm

include inv move hd normal in
/-- **The fringes after M2**: the old fringes, and the renamed interval on the edge `a`. -/
theorem m2_fringe_ok (fresh : M2Fresh Kt st d yf ys) :
    ∀ e, ∀ f ∈ (st.m2Next Kt d move yf ys).fringes e, f.2.leaves = [] ∧ f.2.WF (Kt.strand f.1) letters ∧
      f.2.word (Kt.strand f.1) = (st.m2Next Kt d move yf ys).legWord f.2.legs ∧ f.2.DecsIn (decs f.1) := by
  intro e f hf
  change f ∈ Function.update st.fringes (st.m2Pa d) (st.fringes (st.m2Pa d) ++ m2Renamed (st.m2Fz d) yf)
    ((move.cut st.C).flag e) at hf
  change f.2.leaves = [] ∧ f.2.WF (Kt.strand f.1) letters ∧ f.2.word (Kt.strand f.1) = st.legWord f.2.legs ∧
    f.2.DecsIn (decs f.1)
  by_cases ha : (move.cut st.C).flag e = st.m2Pa d
  · rw [ha, Function.update_self] at hf
    rcases List.mem_append.mp hf with h | h
    · exact inv.fringe_ok _ f h
    · obtain ⟨g, hg, rfl⟩ := List.mem_map.mp h
      dsimp only
      obtain ⟨lv, wf, word, dec⟩ := m2_interval_ok inv move hd normal g hg
      have hY := m2_intervalWord inv move hd normal
      have hf' : yf.map st.ltr = (intervalLegs (st.m2Fz d)).map st.ltr := fresh.letters_f.trans hY
      have lenf : (intervalLegs (st.m2Fz d)).length = yf.length := by
        have := congrArg List.length hf'
        simp only [List.length_map] at this
        exact this.symm
      have keep := ltr_renameTo (m2_interval_nodup inv normal) lenf hf'
      refine ⟨by rw [CTree.leaves_mapLegs]; exact lv, (CTree.WF_mapLegs letters _ _).mpr wf, ?_,
        (CTree.DecsIn_mapLegs _ _ _).mpr dec⟩
      rw [CTree.word_mapLegs, word, CTree.legs_mapLegs, OState.legWord, OState.legWord, List.map_map]
      refine List.map_congr_left fun n hn => (keep n ?_).symm
      exact List.mem_flatMap.mpr ⟨g, hg, hn⟩
  · rw [Function.update_of_ne ha] at hf
    exact inv.fringe_ok _ f hf

include inv in
/-- **The detached trees after M2** are the old ones. -/
theorem m2_piece_ok (Kt' : OpenKit) : ∀ m t, Piece.tree m t ∈ (st.m2Next Kt' d move yf ys).pieces →
    (m = markOne ∨ m = markTwo) ∧ (∀ k ∈ t.leaves, k = markOne ∨ k = markTwo) ∧ t.WF (Kt.strand false) letters ∧
      t.word (Kt.strand false) = (st.m2Next Kt' d move yf ys).legWord t.legs ∧ t.DecsIn (decs false) := by
  intro m t h
  exact inv.piece_ok m t (mem_tree_pullTo_mapFace (ps := st.pieces) (move.cut st.C).flag (OState.m2Tr d) h)

include inv in
/-- **The legs after M2 are distinct.** -/
theorem m2_legs_nodup (Kt' : OpenKit) (fresh : M2Fresh Kt st d yf ys) : (st.m2Next Kt' d move yf ys).legs.Nodup := by
  change (st.legs ++ (yf ++ ys)).Nodup
  refine List.nodup_append.mpr ⟨inv.legs_nodup, fresh.nodup, fun n hn n' hn' e => ?_⟩
  subst e
  rcases List.mem_append.mp hn' with h | h
  · exact (fresh.fresh n hn).1 h
  · exact (fresh.fresh n hn).2 h

include inv move hd normal in
/-- **The fringe legs of the black faces after M2**: those before, and the renamed legs `yf` on the edge `a`. -/
theorem m2_black_fringeLegs (Kt' : OpenKit) (lenf : (intervalLegs (st.m2Fz d)).length = yf.length) :
    (st.m2Next Kt' d move yf ys).blacks.flatten.flatMap (st.m2Next Kt' d move yf ys).deco.fringeLegs =
      st.m2PLF₀.flatMap (fun x => (st.fringes x).flatMap fun f => f.2.legs) ++
        ((st.fringes (st.m2Pa d)).flatMap (fun f => f.2.legs) ++ yf) ++
        st.blacks.tail.flatten.flatMap (fun x => (st.fringes x).flatMap fun f => f.2.legs) := by
  set K := move.cut st.C
  set M := (st.m2PLF₀ ++ [st.m2Pa d]) ++ st.blacks.tail.flatten
  have keep := m2_blacks_keep inv hd normal
  have surv : ∀ x ∈ M, ∃ e, K.flag e = x := fun x hx => (move.cut_flag_iff st.C x).mpr (keep x hx)
  have e1 : (st.m2Next Kt' d move yf ys).blacks.flatten = pullList K.flag M := by
    change (((st.m2PLF₀ ++ [st.m2Pa d]) :: st.blacks.tail).map (pullList K.flag)).flatten = _
    rw [flatten_map_pullList, List.flatten_cons]
  set G : D → List ℕ := fun x => ((st.m2Deco d yf ys).fringes x).flatMap fun f => f.2.legs with hG
  have e2 : (pullList K.flag M).flatMap (st.m2Next Kt' d move yf ys).deco.fringeLegs = M.flatMap G :=
    flatMap_pullList_of_surv K.flag G surv
  -- the darts of the black faces are distinct
  have flat : st.blacks.flatten.Nodup := by
    have h := inv.records.faceNodup
    rw [List.flatten_append, List.flatten_append] at h
    exact (List.nodup_append.mp (List.nodup_append.mp h).1).1
  have flatEq : st.blacks.flatten = st.S.right d :: st.S.left d :: M := by
    rw [normal.blacks_eq, List.flatten_cons, normal.face]
    rfl
  rw [flatEq] at flat
  have ndM := (List.nodup_cons.mp (List.nodup_cons.mp flat).2).2
  have aLF : st.m2Pa d ∉ st.m2PLF₀ := fun h =>
    (List.nodup_append.mp (List.nodup_append.mp ndM).1).2.2 _ h _ List.mem_cons_self rfl
  have aB : st.m2Pa d ∉ st.blacks.tail.flatten := fun h =>
    (List.nodup_append.mp ndM).2.2 _ (List.mem_append_right _ List.mem_cons_self) _ h rfl
  have Gx : ∀ x, x ≠ st.m2Pa d → G x = (st.fringes x).flatMap fun f => f.2.legs := fun x hx => by
    simp only [hG, OState.m2Deco, Function.update_of_ne hx]
  have Ga : G (st.m2Pa d) = (st.fringes (st.m2Pa d)).flatMap (fun f => f.2.legs) ++ yf := by
    simp only [hG, OState.m2Deco, Function.update_self, List.flatMap_append]
    congr 1
    show intervalLegs (m2Renamed (st.m2Fz d) yf) = yf
    rw [m2Renamed, intervalLegs_mapLegs, map_renameTo _ _ (m2_interval_nodup inv normal) lenf]
  rw [e1, e2, List.flatMap_append, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, Ga,
    List.flatMap_congr fun x hx => Gx x fun e => aLF (e ▸ hx),
    List.flatMap_congr (l := st.blacks.tail.flatten) fun x hx => Gx x fun e => aB (e ▸ hx)]

include inv move hd normal in
/-- **The legs after M2 are the legs of the objects after M2.** -/
theorem m2_legs_obj (fresh : M2Fresh Kt st d yf ys) :
    (st.m2Next Kt d move yf ys).objLegs.Perm (st.m2Next Kt d move yf ys).legs := by
  have hY := m2_intervalWord inv move hd normal
  have hf' : yf.map st.ltr = (intervalLegs (st.m2Fz d)).map st.ltr := fresh.letters_f.trans hY
  have lenf : (intervalLegs (st.m2Fz d)).length = yf.length := by
    have := congrArg List.length hf'
    simp only [List.length_map] at this
    exact this.symm
  have eA : ((st.m2Next Kt d move yf ys).verts.flatMap fun v => v.tree.legs) =
      ((st.m2Merged Kt d ys :: st.m2PRest).map (·.tree)).flatMap CTree.legs := by
    rw [← m2_next_trees inv move normal yf ys Kt]
    exact (List.flatMap_map _ _ _).symm
  have eB := m2_black_fringeLegs inv move hd normal yf ys Kt lenf
  have eC : treePieces (st.m2Next Kt d move yf ys).pieces = treePieces st.pieces :=
    treePieces_pullTo_mapFace (move.cut st.C).flag (OState.m2Tr d) st.pieces
  rw [List.perm_iff_count]
  intro n
  have old := inv.legs_obj.count_eq n
  unfold OState.objLegs at old ⊢
  rw [eA, eB, eC]
  rw [normal.verts_eq, normal.blacks_eq, normal.face] at old
  have crev := (List.reverse_perm ys).count_eq n
  change _ = List.count n (st.legs ++ (yf ++ ys))
  simp only [List.flatMap_cons, List.flatten_cons, List.cons_append, List.flatMap_append, List.count_append,
    List.map_cons, List.flatMap_map, OState.m2Merged, m2Tree, CTree.legs, CForest.legs, List.append_nil,
    OState.m2Fz, intervalLegs, List.flatMap_nil, Deco.fringeLegs, OState.deco] at old ⊢
  omega

end Trees

end SymPlGH.Decision.Even.Open
