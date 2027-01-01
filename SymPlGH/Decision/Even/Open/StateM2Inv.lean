module

public import SymPlGH.Decision.Even.Open.StateM2

/-!
# The invariant after M2

Theorem 42.1, Section 14 and Lemma 14.8: the state after M2 (`OState.m2Next`), built from
a state in the normal form for M2 (`M2Normal`), keeps the invariant of the open state (`StateInv.m2Next`). This file
collects the facts of the normal form the proof reads: the records of `x`, `z`, `x'` and the black face of the move.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Decision.Even.Open

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Source SymPlGH.Source.Permutation

variable {D : Type} [Fintype D] [DecidableEq D]

section Normal

variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ}
  {st : OState D} (inv : StateInv Kt letters decs PM st) {d : D} (move : M2At st.S st.markedP d)
  (hd : st.black d = true) (normal : M2Normal st d)

include normal in
/-- In the normal position for the `M2` move, the vertices are `x`, `z`, `x'` followed by the rest. -/
theorem M2Normal.verts_eq : st.verts = st.m2PX d :: st.m2PZ d :: st.m2PX' d :: st.m2PRest := by
  have len := normal.len
  obtain ⟨x, z, x', rest, h⟩ : ∃ x z x' rest, st.verts = x :: z :: x' :: rest := by
    match hv : st.verts, len with
    | x :: z :: x' :: rest, _ => exact ⟨x, z, x', rest, rfl⟩
  simp only [OState.m2PX, OState.m2PZ, OState.m2PX', OState.m2PRest, h, List.getD_cons_zero, List.getD_cons_succ,
    List.drop_succ_cons, List.drop_zero]

include normal in
/-- In the normal position for the `M2` move, the first black face is the move face. -/
theorem M2Normal.blacks_eq : st.blacks = st.m2PF :: st.blacks.tail := by
  cases h : st.blacks with
  | nil => exact absurd h normal.blacks_ne
  | cons F rest => simp [OState.m2PF, h]

include normal in
/-- The vertex `x` of the `M2` move is a vertex of the state. -/
theorem M2Normal.memX : st.m2PX d ∈ st.verts := by rw [normal.verts_eq]; exact List.mem_cons_self

include normal in
/-- The vertex `z` of the `M2` move is a vertex of the state. -/
theorem M2Normal.mem_z : st.m2PZ d ∈ st.verts := by
  rw [normal.verts_eq]; exact List.mem_cons_of_mem _ List.mem_cons_self

include normal in
/-- The vertex `x'` of the `M2` move is a vertex of the state. -/
theorem M2Normal.mem_x' : st.m2PX' d ∈ st.verts := by
  rw [normal.verts_eq]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)

include normal in
/-- The face of the `M2` move is a black face. -/
theorem M2Normal.memF : st.m2PF ∈ st.blacks := by rw [normal.blacks_eq]; exact List.mem_cons_self

include inv normal in
/-- The record of `x` lists its darts from `ra` around to `b`: `b` is its last dart. -/
theorem M2Normal.x_list : ∃ t, (st.m2PX d).ds = t ++ [st.S.right d] := by
  have cyc := inv.records.vertCycle ((st.m2PX d).root, (st.m2PX d).ds) (List.mem_map.mpr ⟨_, normal.memX, rfl⟩)
  change IsCycleList st.S.left⁻¹ ((st.m2PX d).root :: (st.m2PX d).ds) at cyc
  rw [normal.rootX] at cyc
  obtain ⟨-, -, -, wrap⟩ := isCycleList_iff_isChain.mp cyc
  have toRoot : ∀ x ∈ (st.S.left⁻¹ (st.S.right d) :: (st.m2PX d).ds).getLast?,
      st.S.left⁻¹ x = st.S.left⁻¹ (st.S.right d) := fun x hx => wrap x hx _ rfl
  rcases (st.m2PX d).ds.eq_nil_or_concat with h | ⟨t, y, h⟩
  · rw [h] at toRoot
    have fixed := st.S.left⁻¹.injective (toRoot (st.S.left⁻¹ (st.S.right d)) rfl)
    rw [Equiv.Perm.inv_eq_iff_eq] at fixed
    exact absurd fixed.symm (not_fixed_of_colour_flip st.C.faceColour st.C.colour_at_next_vertex (st.S.right d))
  · refine ⟨t, ?_⟩
    rw [h, List.concat_eq_append] at toRoot ⊢
    have last := toRoot y (by rw [← List.cons_append, List.getLast?_concat]; rfl)
    rw [st.S.left⁻¹.injective last]

include inv normal in
/-- The record of `x'` lists its darts from `rc`: its other darts are not empty. -/
theorem M2Normal.x'_ne : (st.m2PX' d).ds ≠ [] := by
  intro h
  have cyc := inv.records.vertCycle ((st.m2PX' d).root, (st.m2PX' d).ds) (List.mem_map.mpr ⟨_, normal.mem_x', rfl⟩)
  change IsCycleList st.S.left⁻¹ ((st.m2PX' d).root :: (st.m2PX' d).ds) at cyc
  rw [h, normal.rootX'] at cyc
  have fixed : st.S.left⁻¹ (st.S.right (st.S.left d)) = st.S.right (st.S.left d) :=
    List.mem_singleton.mp (cyc.apply_mem List.mem_cons_self)
  rw [Equiv.Perm.inv_eq_iff_eq] at fixed
  exact not_fixed_of_colour_flip st.C.faceColour st.C.colour_at_next_vertex _ fixed.symm

include inv normal in
/-- The first other dart of `x'` is `rg = left⁻¹ rc`. -/
theorem M2Normal.x'_head : (st.m2PX' d).ds = st.m2rg d :: (st.m2PX' d).ds.tail := by
  have cyc := inv.records.vertCycle ((st.m2PX' d).root, (st.m2PX' d).ds) (List.mem_map.mpr ⟨_, normal.mem_x', rfl⟩)
  change IsCycleList st.S.left⁻¹ ((st.m2PX' d).root :: (st.m2PX' d).ds) at cyc
  rw [normal.rootX'] at cyc
  cases h : (st.m2PX' d).ds with
  | nil => exact absurd h (normal.x'_ne inv)
  | cons y ys =>
    rw [h] at cyc
    have step := cyc.pow_head 1 (by simp)
    rw [pow_one] at step
    simp only [List.getElem_cons_succ, List.getElem_cons_zero] at step
    rw [← step]
    rfl

include move in
/-- **The corner `ra` survives M2.** -/
theorem m2_keep_ra :
    st.S.left⁻¹ (st.S.right d) ≠ d ∧ st.S.left⁻¹ (st.S.right d) ≠ st.S.left d ∧
      st.S.left⁻¹ (st.S.right d) ≠ st.S.right d ∧ st.S.left⁻¹ (st.S.right d) ≠ st.S.right (st.S.left d) := by
  have atX : st.S.left.SameCycle (st.S.left⁻¹ (st.S.right d)) (st.S.right d) :=
    ⟨1, by rw [zpow_one]; simp⟩
  have zd : st.S.left.SameCycle d (st.S.left d) := TwoDartCycle.sameCycle_next
  refine ⟨fun h => st.C.mate_at_differentVertex d (by have := atX; rw [h] at this; exact this),
    fun h => st.C.mate_at_differentVertex d (zd.trans (by have := atX; rw [h] at this; exact this)), fun h => ?_,
    fun h => move.2.2 (by have := atX; rw [h] at this; exact this.symm)⟩
  rw [Equiv.Perm.inv_eq_iff_eq] at h
  exact not_fixed_of_colour_flip st.C.faceColour st.C.colour_at_next_vertex _ h.symm

include move in
/-- **The dart `a` of `F` before the corner of `x` survives M2.** -/
theorem m2_keep_a :
    st.m2Pa d ≠ d ∧ st.m2Pa d ≠ st.S.left d ∧ st.m2Pa d ≠ st.S.right d ∧ st.m2Pa d ≠ st.S.right (st.S.left d) := by
  obtain ⟨k₁, k₂, k₃, k₄⟩ := m2_keep_ra move
  have inv' : Function.Involutive st.S.right := st.C.pairInvolutive
  have right_eq : ∀ x y : D, st.S.right x = st.S.right y → x = y := fun x y e => by
    rw [← inv' x, ← inv' y, e]
  unfold OState.m2Pa
  refine ⟨fun h => k₃ (right_eq _ _ (by rw [h, inv'])), fun h => k₄ (right_eq _ _ (by rw [h, inv'])),
    fun h => k₁ (right_eq _ _ h), fun h => k₂ (right_eq _ _ h)⟩

end Normal

omit [Fintype D] [DecidableEq D] in
/-- If no pullback is empty, the nonempty pullbacks are the pullbacks. -/
theorem flatMap_nonemptyPull_eq_map {E : Type} (f : E ↪ D) {Ls : List (List D)}
    (h : ∀ L ∈ Ls, pullList f L ≠ []) : Ls.flatMap (nonemptyPull f) = Ls.map (pullList f) := by
  induction Ls with
  | nil => rfl
  | cons L Ls ih =>
    rw [List.flatMap_cons, List.map_cons, ih fun L' hL' => h L' (List.mem_cons_of_mem _ hL')]
    unfold nonemptyPull
    rw [ite_eq_right (h L List.mem_cons_self)]
    rfl

section Records

variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ}
  {st : OState D} (inv : StateInv Kt letters decs PM st) {d : D} (move : M2At st.S st.markedP d)
  (hd : st.black d = true) (normal : M2Normal st d) (yf ys : List ℕ)

/-- A removed dart is no surviving dart. -/
theorem m2_out {x : D} (h : x = d ∨ x = st.S.left d ∨ x = st.S.right d ∨ x = st.S.right (st.S.left d)) :
    ∀ e, (move.cut st.C).flag e ≠ x := by
  intro e he
  obtain ⟨k₁, k₂, k₃, k₄⟩ := (move.cut_flag_iff st.C x).mp ⟨e, he⟩
  rcases h with h | h | h | h
  · exact k₁ h
  · exact k₂ h
  · exact k₃ h
  · exact k₄ h

include inv hd normal in
/-- The darts of the other black faces all survive M2. -/
theorem m2_restB_keep : ∀ L ∈ st.blacks.tail, ∀ x ∈ L,
    x ≠ d ∧ x ≠ st.S.left d ∧ x ≠ st.S.right d ∧ x ≠ st.S.right (st.S.left d) := by
  intro L hL x hx
  obtain ⟨nd, uniq⟩ := inv.blacks_unique
  have hmem : L ∈ st.blacks := by rw [normal.blacks_eq]; exact List.mem_cons_of_mem _ hL
  have notF : L ≠ st.m2PF := by
    intro e
    rw [normal.blacks_eq] at nd
    exact (List.nodup_cons.mp nd).1 (e ▸ hL)
  have colour : st.C.faceColour x = true := (inv.records.blackCycle L hmem).2 x hx
  have fd := (m2_colours hd).1
  have frc : st.C.faceColour (st.S.right (st.S.left d)) = false := by
    rw [st.C.colourAcrossEdge, show st.C.faceColour (st.S.left d) = true from hd]
    rfl
  have F := normal.face
  have bF : st.S.right d ∈ st.m2PF := by rw [F]; exact List.mem_cons_self
  have cF : st.S.left d ∈ st.m2PF := by rw [F]; exact List.mem_cons_of_mem _ List.mem_cons_self
  refine ⟨fun h => ?_, fun h => notF (uniq L hmem _ normal.memF (h ▸ hx) cF),
    fun h => notF (uniq L hmem _ normal.memF (h ▸ hx) bF), fun h => ?_⟩
  · rw [h, fd] at colour; exact absurd colour (by decide)
  · rw [h, frc] at colour; exact absurd colour (by decide)

include inv move hd normal in
/-- **The black faces after M2** are the old ones restricted. -/
theorem m2_blacks_eq (Kt' : OpenKit) :
    (st.m2Data Kt' d move yf ys).blacks = restrictLists (move.cut st.C).flag st.blacks := by
  have keepA := m2_keep_a move
  obtain ⟨-, aIn⟩ : True ∧ st.m2Pa d ∈ st.m2PLF₀ ++ [st.m2Pa d] := ⟨trivial, by simp⟩
  have pullF : pullList (move.cut st.C).flag st.m2PF = pullList (move.cut st.C).flag (st.m2PLF₀ ++ [st.m2Pa d]) := by
    rw [normal.face, pullList_cons_out _ (m2_out move (Or.inr (Or.inr (Or.inl rfl)))),
      pullList_cons_out _ (m2_out move (Or.inr (Or.inl rfl)))]
  have neF : pullList (move.cut st.C).flag (st.m2PLF₀ ++ [st.m2Pa d]) ≠ [] := by
    obtain ⟨e, he⟩ := (move.cut_flag_iff st.C _).mpr keepA
    intro h
    exact (pullList_eq_nil_iff _).mp h _ aIn e he
  have restNe : ∀ L ∈ st.blacks.tail, pullList (move.cut st.C).flag L ≠ [] := by
    intro L hL
    have hmem : L ∈ st.blacks := by rw [normal.blacks_eq]; exact List.mem_cons_of_mem _ hL
    obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil L (inv.records.blackCycle L hmem).1.ne_nil
    obtain ⟨e, he⟩ := (move.cut_flag_iff st.C x).mpr (m2_restB_keep inv hd normal L hL x hx)
    intro h
    exact (pullList_eq_nil_iff _).mp h x hx e he
  conv_rhs => rw [normal.blacks_eq]
  rw [restrictLists, List.flatMap_cons, flatMap_nonemptyPull_eq_map _ restNe]
  unfold nonemptyPull
  rw [pullF, ite_eq_right neF]
  rfl

include inv move hd normal in
/-- **A white face after M2**: `W` loses `rc` and `d`, the other white faces are kept; all darts of the new lists
survive, and the lists are not empty. -/
theorem m2_white_list {L : List D} (hL : L ∈ st.whites.map (·.ds) ++ facePieces st.pieces) :
    (∀ x ∈ OState.m2Tr d L, x ≠ d ∧ x ≠ st.S.left d ∧ x ≠ st.S.right d ∧ x ≠ st.S.right (st.S.left d)) ∧
      OState.m2Tr d L ≠ [] ∧
      pullList (move.cut st.C).flag L = pullList (move.cut st.C).flag (OState.m2Tr d L) := by
  have white : IsCycleList (facePerm st.S) L ∧ ∀ x ∈ L, st.C.faceColour x = false := by
    rcases List.mem_append.mp hL with h | h
    · exact inv.records.whiteCycle L h
    · exact inv.records.outerCycle L h
  obtain ⟨cyc, colour⟩ := white
  have fb := (m2_colours hd).2
  have fc : st.C.faceColour (st.S.left d) = true := hd
  have notB : ∀ x ∈ L, x ≠ st.S.right d := fun x hx h => by
    have := colour x hx; rw [h, fb] at this; exact absurd this (by decide)
  have notC : ∀ x ∈ L, x ≠ st.S.left d := fun x hx h => by
    have := colour x hx; rw [h, fc] at this; exact absurd this (by decide)
  by_cases hdL : d ∈ L
  · obtain ⟨L₄, hL₄⟩ := normal.white L hL hdL
    have tr : OState.m2Tr d L = L₄ := by
      unfold OState.m2Tr
      rw [ite_eq_left hdL, hL₄]
      rfl
    rw [tr]
    have nd := cyc.nodup
    rw [hL₄] at nd
    obtain ⟨rcNot, nd'⟩ := List.nodup_cons.mp nd
    obtain ⟨dNot, -⟩ := List.nodup_cons.mp nd'
    have inL : ∀ x ∈ L₄, x ∈ L := fun x hx => by rw [hL₄]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx)
    refine ⟨fun x hx => ⟨fun h => dNot (h ▸ hx), notC x (inL x hx), notB x (inL x hx),
      fun h => rcNot (List.mem_cons_of_mem _ (h ▸ hx))⟩, ?_, ?_⟩
    · intro h
      rw [h] at hL₄
      have step := cyc.apply_mem (show d ∈ L by rw [hL₄]; simp)
      rw [hL₄] at step
      have walk : facePerm st.S d = st.S.left (st.S.right d) := rfl
      rw [walk] at step
      simp only [List.mem_cons, List.not_mem_nil, or_false] at step
      rcases step with h₁ | h₁
      · exact move.2.2 ⟨1, by rw [zpow_one]; exact h₁⟩
      · exact st.C.mate_at_differentVertex d (Equiv.Perm.SameCycle.symm ⟨1, by rw [zpow_one]; exact h₁⟩)
    · rw [hL₄, pullList_cons_out _ (m2_out move (Or.inr (Or.inr (Or.inr rfl)))),
        pullList_cons_out _ (m2_out move (Or.inl rfl))]
  · have tr : OState.m2Tr d L = L := by
      unfold OState.m2Tr
      rw [ite_eq_right hdL]
    rw [tr]
    have notRc : ∀ x ∈ L, x ≠ st.S.right (st.S.left d) := fun x hx h => by
      apply hdL
      have := cyc.apply_mem (h ▸ hx)
      rwa [show facePerm st.S (st.S.right (st.S.left d)) = d from (M2At.face_walks st.C move).2.2.1] at this
    exact ⟨fun x hx => ⟨fun h => hdL (h ▸ hx), notC x hx, notB x hx, notRc x hx⟩, cyc.ne_nil, rfl⟩

omit [Fintype D] [DecidableEq D] in
/-- The pullback of a nonempty list all of whose members are images is nonempty. -/
theorem pullList_ne_nil_of_all {E : Type} (f : E ↪ D) {l : List D} (ne : l ≠ []) (all : ∀ x ∈ l, ∃ e, f e = x) :
    pullList f l ≠ [] := by
  obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil l ne
  obtain ⟨e, he⟩ := all x hx
  intro h
  exact (pullList_eq_nil_iff f).mp h x hx e he

omit [Fintype D] [DecidableEq D] in
/-- The face pieces after relabelling and pulling back are the pulled-back relabelled face lists. -/
theorem facePieces_pullTo_mapFace {E : Type} (f : E ↪ D) (tr : List D → List D) : ∀ ps : List (Piece D),
    facePieces ((ps.map (Piece.mapFace tr)).map (Piece.pullTo f)) = (facePieces ps).map fun L => pullList f (tr L)
  | [] => rfl
  | .face L :: ps => by
      simp only [List.map_cons, Piece.mapFace, Piece.pullTo, facePieces, facePieces_pullTo_mapFace f tr ps]
  | .tree m t :: ps => by
      simp only [List.map_cons, Piece.mapFace, Piece.pullTo, facePieces, facePieces_pullTo_mapFace f tr ps]

include inv move hd normal in
/-- Every white list pulls back to a nonempty list, the same for its list after M2. -/
theorem m2_white_pull {L : List D} (hL : L ∈ st.whites.map (·.ds) ++ facePieces st.pieces) :
    pullList (move.cut st.C).flag (OState.m2Tr d L) = pullList (move.cut st.C).flag L ∧
      pullList (move.cut st.C).flag L ≠ [] := by
  obtain ⟨all, ne, eq⟩ := m2_white_list inv move hd normal hL
  refine ⟨eq.symm, ?_⟩
  rw [eq]
  exact pullList_ne_nil_of_all _ ne fun x hx => (move.cut_flag_iff st.C x).mpr (all x hx)

include inv move hd normal in
/-- **The inner white faces after M2** are the old ones restricted. -/
theorem m2_whites_eq (Kt' : OpenKit) :
    (st.m2Data Kt' d move yf ys).whites.map (·.ds) = restrictLists (move.cut st.C).flag (st.whites.map (·.ds)) := by
  have inW : ∀ w ∈ st.whites, w.ds ∈ st.whites.map (·.ds) ++ facePieces st.pieces := fun w hw =>
    List.mem_append_left _ (List.mem_map.mpr ⟨w, hw, rfl⟩)
  rw [restrictLists, flatMap_nonemptyPull_eq_map _ fun L hL => by
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hL
    exact (m2_white_pull inv move hd normal (inW w hw)).2]
  simp only [OState.m2Data, OState.m2WhitesD, List.map_map]
  refine List.map_congr_left fun w hw => ?_
  exact (m2_white_pull inv move hd normal (inW w hw)).1

include inv move hd normal in
/-- **The outer faces after M2** are the old ones restricted. -/
theorem m2_outers_eq (Kt' : OpenKit) :
    facePieces (st.m2Data Kt' d move yf ys).pieces = restrictLists (move.cut st.C).flag (facePieces st.pieces) := by
  have inProgram : ∀ L ∈ facePieces st.pieces, L ∈ st.whites.map (·.ds) ++ facePieces st.pieces := fun L hL =>
    List.mem_append_right _ hL
  rw [restrictLists, flatMap_nonemptyPull_eq_map _ fun L hL => (m2_white_pull inv move hd normal (inProgram L hL)).2]
  change facePieces ((st.pieces.map (Piece.mapFace (OState.m2Tr d))).map (Piece.pullTo (move.cut st.C).flag)) = _
  rw [facePieces_pullTo_mapFace]
  exact List.map_congr_left fun L hL => (m2_white_pull inv move hd normal (inProgram L hL)).1

omit [Fintype D] [DecidableEq D] in
/-- Rerooting a list whose head satisfies the predicate does nothing. -/
theorem rerootAt_cons_of_head {α : Type} {P : α → Bool} {r : α} {rest : List α} (h : P r = true) :
    rerootAt P (r :: rest) = r :: rest := by
  unfold rerootAt
  rw [List.findIdx_cons, h]
  simp

omit [Fintype D] [DecidableEq D] in
/-- Vertex lists whose first darts satisfy `P` are their own records. -/
theorem vertsOf_of_heads {α : Type} {P : α → Bool} {ls : List (List α)}
    (h : ∀ l ∈ ls, ∀ r rest, l = r :: rest → P r = true) : vertsOf P ls = ls.filterMap toVert := by
  unfold vertsOf
  refine List.filterMap_congr rfl fun l hl => ?_
  cases l with
  | nil => rfl
  | cons r rest => rw [rerootAt_cons_of_head (h _ hl r rest rfl)]

omit [Fintype D] [DecidableEq D] in
/-- Pulling a vertex record back gives the vertex of the pulled-back dart list. -/
theorem pullTo_map {E : Type} (f : E ↪ D) (v : VRec D) :
    (v.pullTo f).map (fun w => (w.root, w.ds)) = toVert (pullList f (v.root :: v.ds)) := by
  unfold VRec.pullTo
  cases pullList f (v.root :: v.ds) <;> rfl

omit [Fintype D] in
/-- The rest of `x :: l` from `x` is `l`. -/
theorem cutAt_head (x : D) (l : List D) : cutAt x (x :: l) = l := by
  simp [cutAt]

omit [Fintype D] in
/-- The rest of `l ++ [x]` from `x`, with `x ∉ l`, is `l`. -/
theorem cutAt_last {x : D} {l : List D} (h : x ∉ l) : cutAt x (l ++ [x]) = l := by
  have hidx : (l ++ [x]).idxOf x = l.length := by
    rw [List.idxOf_append_of_notMem h]
    simp
  unfold cutAt
  rw [hidx]
  simp [List.drop_append]

include inv normal in
/-- The other records of the normal form hold none of the darts of `x`, `z`, `x'`. -/
theorem m2_rest_disjoint : ∀ v ∈ st.m2PRest, ∀ x ∈ v.root :: v.ds,
    x ≠ d ∧ x ≠ st.S.left d ∧ x ≠ st.S.right d ∧ x ≠ st.S.right (st.S.left d) := by
  intro v hv x hx
  have nd := inv.verts_nodup
  rw [normal.verts_eq] at nd
  obtain ⟨notX, nd₁⟩ := List.nodup_cons.mp nd
  obtain ⟨notZ, nd₂⟩ := List.nodup_cons.mp nd₁
  obtain ⟨notX', -⟩ := List.nodup_cons.mp nd₂
  have vMem : v ∈ st.verts := by
    rw [normal.verts_eq]
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hv))
  have hasV : recordHas x v = true := by simpa [recordHas] using hx
  obtain ⟨t, ht⟩ := normal.x_list inv
  have avoid : ∀ w ∈ st.verts, w ∉ st.m2PRest → recordHas x w = true → False := fun w hw hwr hxw =>
    hwr ((inv.record_unique v vMem w hw hasV hxw) ▸ hv)
  refine ⟨fun h => avoid _ normal.mem_z (fun h' => notZ (List.mem_cons_of_mem _ h')) (by
      simp [recordHas, normal.rootZ, h]), fun h => avoid _ normal.mem_z (fun h' => notZ (List.mem_cons_of_mem _ h'))
      (by simp [recordHas, normal.dsZ, h]), fun h => avoid _ normal.memX (fun h' => notX (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ h'))) (by simp [recordHas, ht, h]), fun h => avoid _ normal.mem_x'
      (fun h' => notX' h') (by simp [recordHas, normal.rootX', h])⟩

include inv move hd normal in
/-- **The vertex records after M2** are the records of the vertex lists of M2 (`M2At.vertsAfter`), rooted at their
first darts. -/
theorem m2_verts_eq (Kt' : OpenKit) :
    (st.m2Data Kt' d move yf ys).verts.map (fun v => (v.root, v.ds)) =
      (move.cut st.C).rootVerts ((vertLists (st.verts.map fun v => (v.root, v.ds))).flatMap
        (move.vertsAfter st.C ((st.m2PX d).root :: (st.m2PX d).ds) ((st.m2PX' d).root :: (st.m2PX' d).ds))) := by
  set K := move.cut st.C
  obtain ⟨t, ht⟩ := normal.x_list inv
  have rX := normal.rootX
  have rX' := normal.rootX'
  have rest := m2_rest_disjoint inv normal
  have ndX : (st.m2PX d).root :: (st.m2PX d).ds |>.Nodup := inv.vert_nodup normal.memX
  rw [rX, ht] at ndX
  have bNot : st.S.right d ∉ st.S.left⁻¹ (st.S.right d) :: t := by
    intro h
    have := (List.nodup_append.mp (show (st.S.left⁻¹ (st.S.right d) :: t ++ [st.S.right d]).Nodup by
      simpa using ndX)).2.2 _ h _ List.mem_cons_self
    exact this rfl
  have keepRa := m2_keep_ra move
  have zd : st.S.left.SameCycle d (st.S.left d) := TwoDartCycle.sameCycle_next
  have bNe : st.S.right d ≠ d ∧ st.S.right d ≠ st.S.left d := ⟨st.C.pair_fixed_point_free d, fun h =>
    st.C.mate_at_differentVertex d (by rw [h]; exact zd)⟩
  have rcNe : st.S.right (st.S.left d) ≠ d ∧ st.S.right (st.S.left d) ≠ st.S.left d :=
    ⟨fun h => st.C.mate_at_differentVertex (st.S.left d) (by rw [h]; exact zd.symm),
      st.C.pair_fixed_point_free _⟩
  have bNotX' : st.S.right d ∉ (st.m2PX' d).root :: (st.m2PX' d).ds := fun h =>
    move.2.2 (inv.record_sameCycle normal.mem_x' (x := st.S.right d) (y := st.S.right (st.S.left d))
      (by simpa [recordHas] using h) (by simp [recordHas, rX']))
  -- the vertex lists of M2
  have lists : (vertLists (st.verts.map fun v => (v.root, v.ds))).flatMap
      (move.vertsAfter st.C ((st.m2PX d).root :: (st.m2PX d).ds) ((st.m2PX' d).root :: (st.m2PX' d).ds)) =
      (st.m2Merged Kt' d ys :: st.m2PRest).map fun v => pullList K.flag (v.root :: v.ds) := by
    have restEq : st.m2PRest.flatMap (fun v => move.vertsAfter st.C ((st.m2PX d).root :: (st.m2PX d).ds)
        ((st.m2PX' d).root :: (st.m2PX' d).ds) (v.root :: v.ds)) =
        st.m2PRest.map fun v => pullList K.flag (v.root :: v.ds) := by
      rw [show (st.m2PRest.flatMap fun v => move.vertsAfter st.C ((st.m2PX d).root :: (st.m2PX d).ds)
          ((st.m2PX' d).root :: (st.m2PX' d).ds) (v.root :: v.ds)) =
          (st.m2PRest.map fun v => v.root :: v.ds).flatMap (nonemptyPull K.flag) by
        rw [List.flatMap_map]
        refine List.flatMap_congr fun v hv => ?_
        unfold M2At.vertsAfter
        rw [ite_eq_right fun h => (rest v hv _ h).2.2.1 rfl, ite_eq_right fun h => (rest v hv _ h).2.2.2 rfl]]
      rw [flatMap_nonemptyPull_eq_map _ fun L hL => ?_, List.map_map]
      · rfl
      · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hL
        exact pullList_ne_nil_of_all _ (List.cons_ne_nil _ _) fun x hx => (move.cut_flag_iff st.C x).mpr (rest v hv x hx)
    rw [vertLists, List.map_map, normal.verts_eq]
    simp only [List.map_cons, List.flatMap_cons, List.flatMap_map, Function.comp_apply]
    rw [restEq]
    have hXv : move.vertsAfter st.C ((st.m2PX d).root :: (st.m2PX d).ds) ((st.m2PX' d).root :: (st.m2PX' d).ds)
        ((st.m2PX d).root :: (st.m2PX d).ds) =
        [pullList K.flag (st.S.left⁻¹ (st.S.right d) :: (t ++ (st.m2PX' d).ds))] := by
      unfold M2At.vertsAfter
      rw [ite_eq_left (by rw [ht]; simp), rX, rX', ht, ← List.cons_append, cutAt_last bNot, cutAt_head,
        List.cons_append]
    have hZv : move.vertsAfter st.C ((st.m2PX d).root :: (st.m2PX d).ds) ((st.m2PX' d).root :: (st.m2PX' d).ds)
        ((st.m2PZ d).root :: (st.m2PZ d).ds) = [] := by
      unfold M2At.vertsAfter
      rw [normal.rootZ, normal.dsZ]
      rw [ite_eq_right (by simp [bNe.1.symm, bNe.2.symm, Ne.symm]), ite_eq_right (by simp [rcNe.1, rcNe.2])]
      unfold nonemptyPull
      rw [pullList_cons_out _ (m2_out move (Or.inl rfl)), pullList_cons_out _ (m2_out move (Or.inr (Or.inl rfl)))]
      rfl
    have hX'v : move.vertsAfter st.C ((st.m2PX d).root :: (st.m2PX d).ds) ((st.m2PX' d).root :: (st.m2PX' d).ds)
        ((st.m2PX' d).root :: (st.m2PX' d).ds) = [] := by
      unfold M2At.vertsAfter
      rw [ite_eq_right bNotX', ite_eq_left (by simp [rX'])]
    rw [hXv, hZv, hX'v]
    simp only [OState.m2Merged, List.nil_append, List.singleton_append, ht, List.dropLast_concat]
  rw [lists, OpenCut.rootVerts, vertsOf_of_heads]
  · simp only [OState.m2Data, List.map_filterMap, pullTo_map, List.filterMap_map]
    rfl
  · intro l hl r rest' hl'
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hl
    have survive : ∃ e, K.flag e = v.root ∧ st.black v.root = true := by
      rcases List.mem_cons.mp hv with h | h
      · rw [h]
        exact ⟨(move.cut_flag_iff st.C _).mpr keepRa |>.choose, (move.cut_flag_iff st.C _).mpr keepRa |>.choose_spec,
          (m2_roots_black hd).1⟩
      · have vMem : v ∈ st.verts := by
          rw [normal.verts_eq]
          exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h))
        obtain ⟨e, he⟩ := (move.cut_flag_iff st.C _).mpr (rest v h v.root List.mem_cons_self)
        exact ⟨e, he, inv.root_black vMem⟩
    obtain ⟨e, he, black⟩ := survive
    rw [← he, pullList_cons_image] at hl'
    obtain ⟨rfl, -⟩ := List.cons.inj hl'
    have colour : st.C.faceColour (K.flag e) = false := by
      have flip := st.C.colour_at_next_vertex (K.flag e)
      rw [he] at flip ⊢
      change st.C.faceColour (st.S.left v.root) = true at black
      rw [black] at flip
      cases hc : st.C.faceColour v.root
      · rfl
      · rw [hc] at flip; exact absurd flip (by decide)
    show (!(move.cut st.C).colouring.faceColour e) = true
    rw [(move.cut st.C).faceColour e, colour]
    rfl

include inv move hd normal in
/-- **The records after M2.** -/
theorem m2_records (Kt' : OpenKit) :
    RecInv (move.cut st.C).map (move.cut st.C).colouring
      ((st.m2Data Kt' d move yf ys).verts.map fun v => (v.root, v.ds)) (st.m2Data Kt' d move yf ys).blacks
      ((st.m2Data Kt' d move yf ys).whites.map (·.ds)) (facePieces (st.m2Data Kt' d move yf ys).pieces) := by
  rw [m2_verts_eq inv move hd normal, m2_blacks_eq inv move hd normal, m2_whites_eq inv move hd normal,
    m2_outers_eq inv move hd normal]
  obtain ⟨t, ht⟩ := normal.x_list inv
  exact M2At.recInv st.C move inv.records (List.mem_map.mpr ⟨_, List.mem_map.mpr ⟨_, normal.memX, rfl⟩, rfl⟩)
    (by rw [ht]; simp) (List.mem_map.mpr ⟨_, List.mem_map.mpr ⟨_, normal.mem_x', rfl⟩, rfl⟩)
    (by rw [normal.rootX']; exact List.mem_cons_self)

end Records

section Names

variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ}
  {st : OState D} (inv : StateInv Kt letters decs PM st)

include inv in
/-- The corner after a dart of a black face is black. -/
theorem StateInv.right_black {x : D} (hx : ∃ L ∈ st.blacks, x ∈ L) : st.black (st.S.right x) = true := by
  obtain ⟨L, hL, hxL⟩ := hx
  obtain ⟨cyc, colour⟩ := inv.records.blackCycle L hL
  exact colour _ (cyc.apply_mem hxL)

include inv in
/-- **The summed corner names are distinct.** -/
theorem StateInv.corners_nodup : st.corners.Nodup := by
  refine inv.corners.nodup_iff.mpr ?_
  have flat : st.blacks.flatten.Nodup := by
    have h := inv.records.faceNodup
    rw [List.flatten_append, List.flatten_append] at h
    exact (List.nodup_append.mp (List.nodup_append.mp h).1).1
  refine flat.map_on fun x hx y hy e => ?_
  have bx := inv.right_black (List.mem_flatten.mp hx)
  have by' := inv.right_black (List.mem_flatten.mp hy)
  have := inv.cname_inj _ _ bx by' e
  rw [← st.C.pairInvolutive x, this, st.C.pairInvolutive]

end Names

section M2Names

variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ}
  {st : OState D} (inv : StateInv Kt letters decs PM st) {d : D} (move : M2At st.S st.markedP d)
  (hd : st.black d = true) (normal : M2Normal st d) (yf ys : List ℕ)

/-- The corner names after M2 update the name of the merged corner. -/
theorem m2_cname (Kt' : OpenKit) (e : (move.cut st.C).Dart) :
    (st.m2Next Kt' d move yf ys).cname e = Function.update st.cname (st.S.left⁻¹ (st.S.right d))
      (st.cname (st.S.right (st.S.left d))) ((move.cut st.C).flag e) := rfl

include inv hd in
/-- **The black corners after M2 have distinct names.** -/
theorem m2_cname_inj (Kt' : OpenKit) : ∀ e e', (st.m2Next Kt' d move yf ys).black e = true →
    (st.m2Next Kt' d move yf ys).black e' = true → (st.m2Next Kt' d move yf ys).cname e = (st.m2Next Kt' d move yf ys).cname e' →
    e = e' := by
  intro e e' he he' hname
  rw [OState.m2Next, OState.onCut_black] at he he'
  rw [m2_cname, m2_cname] at hname
  have rcBlack := (m2_roots_black hd).2
  have notRc : ∀ e₀, (move.cut st.C).flag e₀ ≠ st.S.right (st.S.left d) :=
    m2_out move (Or.inr (Or.inr (Or.inr rfl)))
  by_cases h₁ : (move.cut st.C).flag e = st.S.left⁻¹ (st.S.right d) <;>
    by_cases h₂ : (move.cut st.C).flag e' = st.S.left⁻¹ (st.S.right d)
  · exact (move.cut st.C).flag.injective (h₁.trans h₂.symm)
  · rw [h₁, Function.update_self, Function.update_of_ne h₂] at hname
    exact absurd (inv.cname_inj _ _ he' rcBlack hname.symm) (notRc e')
  · rw [h₂, Function.update_self, Function.update_of_ne h₁] at hname
    exact absurd (inv.cname_inj _ _ he rcBlack hname) (notRc e)
  · rw [Function.update_of_ne h₁, Function.update_of_ne h₂] at hname
    exact (move.cut st.C).flag.injective (inv.cname_inj _ _ he he' hname)

include inv hd in
/-- **The black corners after M2 are not named as marks.** -/
theorem m2_cname_mark (Kt' : OpenKit) : ∀ e, (st.m2Next Kt' d move yf ys).black e = true →
    (st.m2Next Kt' d move yf ys).cname e ≠ markOne ∧ (st.m2Next Kt' d move yf ys).cname e ≠ markTwo := by
  intro e he
  rw [OState.m2Next, OState.onCut_black] at he
  rw [m2_cname]
  by_cases h₁ : (move.cut st.C).flag e = st.S.left⁻¹ (st.S.right d)
  · rw [h₁, Function.update_self]
    exact inv.cname_mark _ (m2_roots_black hd).2
  · rw [Function.update_of_ne h₁]
    exact inv.cname_mark _ he

omit [Fintype D] [DecidableEq D] in
/-- Flattening the pullbacks is the pullback of the flattening. -/
theorem flatten_map_pullList {E : Type} (f : E ↪ D) : ∀ Ls : List (List D),
    (Ls.map (pullList f)).flatten = pullList f Ls.flatten
  | [] => rfl
  | L :: Ls => by rw [List.map_cons, List.flatten_cons, List.flatten_cons, pullList_append, flatten_map_pullList f Ls]

include inv hd normal in
/-- The darts of the black faces after M2, at their original addresses, all survive. -/
theorem m2_blacks_keep : ∀ x ∈ (st.m2PLF₀ ++ [st.m2Pa d]) ++ st.blacks.tail.flatten,
    x ≠ d ∧ x ≠ st.S.left d ∧ x ≠ st.S.right d ∧ x ≠ st.S.right (st.S.left d) := by
  intro x hx
  rcases List.mem_append.mp hx with h | h
  · have hF : x ∈ st.m2PF := by rw [normal.face]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)
    have nd := (inv.records.blackCycle _ normal.memF).1.nodup
    rw [normal.face] at nd
    obtain ⟨bNot, nd'⟩ := List.nodup_cons.mp nd
    obtain ⟨cNot, -⟩ := List.nodup_cons.mp nd'
    have colour := (inv.records.blackCycle _ normal.memF).2 x hF
    have fd := (m2_colours hd).1
    have frc : st.C.faceColour (st.S.right (st.S.left d)) = false := by
      rw [st.C.colourAcrossEdge, show st.C.faceColour (st.S.left d) = true from hd]
      rfl
    refine ⟨fun e => ?_, fun e => cNot (e ▸ h), fun e => bNot (List.mem_cons_of_mem _ (e ▸ h)), fun e => ?_⟩
    · rw [e, fd] at colour; exact absurd colour (by decide)
    · rw [e, frc] at colour; exact absurd colour (by decide)
  · obtain ⟨L, hL, hxL⟩ := List.mem_flatten.mp h
    exact m2_restB_keep inv hd normal L hL x hxL

include inv move hd normal in
/-- **The summed corner names after M2** are those of the black faces after M2. -/
theorem m2_corners (Kt' : OpenKit) :
    (st.m2Next Kt' d move yf ys).corners.Perm ((st.m2Next Kt' d move yf ys).blacks.flatten.map
      fun e => (st.m2Next Kt' d move yf ys).cname ((st.m2Next Kt' d move yf ys).S.right e)) := by
  set K := move.cut st.C
  set M := (st.m2PLF₀ ++ [st.m2Pa d]) ++ st.blacks.tail.flatten
  set ra := st.S.left⁻¹ (st.S.right d)
  set rc := st.S.right (st.S.left d)
  set g : D → ℕ := fun x => Function.update st.cname ra (st.cname rc) (st.S.right x)
  have keep := m2_blacks_keep inv hd normal
  have rhs : (st.m2Next Kt' d move yf ys).blacks.flatten.map
      (fun e => (st.m2Next Kt' d move yf ys).cname ((st.m2Next Kt' d move yf ys).S.right e)) = M.map g := by
    change (((st.m2PLF₀ ++ [st.m2Pa d]) :: st.blacks.tail).map (pullList K.flag)).flatten.map
      (fun e => Function.update st.cname ra (st.cname rc) (K.flag (K.map.right e))) = _
    rw [flatten_map_pullList, List.flatten_cons]
    have surv : ∀ x ∈ M, ∃ e, K.flag e = x := fun x hx => (move.cut_flag_iff st.C x).mpr (keep x hx)
    rw [← pullList_map_of_surv K.flag surv, List.map_map]
    refine List.map_congr_left fun e _ => ?_
    simp only [Function.comp_apply, g, K.mate]
  rw [rhs]
  change ((st.corners.erase (st.cname ra)).erase (st.cname d)).Perm (M.map g)
  have inv' : Function.Involutive st.S.right := st.C.pairInvolutive
  have flat : st.blacks.flatten.Nodup := (inv.blacks_unique).1 |> fun _ => by
    have h := inv.records.faceNodup
    rw [List.flatten_append, List.flatten_append] at h
    exact (List.nodup_append.mp (List.nodup_append.mp h).1).1
  have flatEq : st.blacks.flatten = st.S.right d :: st.S.left d :: M := by
    rw [normal.blacks_eq, List.flatten_cons, normal.face]
    rfl
  rw [flatEq] at flat
  obtain ⟨bNot, flat'⟩ := List.nodup_cons.mp flat
  obtain ⟨cNot, ndM⟩ := List.nodup_cons.mp flat'
  have inBlacks : ∀ x ∈ st.S.right d :: st.S.left d :: M, ∃ L ∈ st.blacks, x ∈ L := fun x hx => by
    rw [← flatEq] at hx
    exact List.mem_flatten.mp hx
  have black : ∀ x ∈ st.S.right d :: st.S.left d :: M, st.black (st.S.right x) = true := fun x hx =>
    inv.right_black (inBlacks x hx)
  have aM : st.m2Pa d ∈ M := List.mem_append_left _ (List.mem_append_right _ List.mem_cons_self)
  have ha : st.S.right (st.m2Pa d) = ra := inv' _
  have gx : ∀ x, x ≠ st.m2Pa d → g x = st.cname (st.S.right x) := fun x hx => by
    simp only [g]
    rw [Function.update_of_ne]
    intro e
    apply hx
    rw [show st.m2Pa d = st.S.right ra from rfl, ← e, inv']
  have ga : g (st.m2Pa d) = st.cname rc := by simp only [g, ha, Function.update_self]
  have rcBlack := (m2_roots_black hd).2
  have raBlack := (m2_roots_black hd).1
  obtain ⟨k₁, -, -, k₄⟩ := m2_keep_ra move
  have rcRight : st.S.right rc = st.S.left d := inv' _
  have dRight : st.S.right (st.S.right d) = d := inv' _
  refine (List.perm_ext_iff_of_nodup ((inv.corners_nodup.erase _).erase _) (ndM.map_on ?_)).mpr fun y => ?_
  · intro x hx z hz e
    by_cases hxa : x = st.m2Pa d <;> by_cases hza : z = st.m2Pa d
    · rw [hxa, hza]
    · rw [hxa, ga, gx z hza] at e
      have := inv.cname_inj _ _ rcBlack (black z (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hz))) e
      rw [← inv' z, ← this, rcRight] at hz
      exact absurd hz cNot
    · rw [hza, ga, gx x hxa] at e
      have := inv.cname_inj _ _ (black x (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx))) rcBlack e
      rw [← inv' x, this, rcRight] at hx
      exact absurd hx cNot
    · rw [gx x hxa, gx z hza] at e
      have := inv.cname_inj _ _ (black x (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx)))
        (black z (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hz))) e
      rw [← inv' x, this, inv']
  · have ndC := inv.corners_nodup
    rw [(ndC.erase _).mem_erase_iff, ndC.mem_erase_iff, inv.corners.mem_iff, flatEq, List.mem_map, List.mem_map]
    constructor
    · rintro ⟨hyd, hyra, x, hx, rfl⟩
      rcases List.mem_cons.mp hx with h | h
      · rw [h, dRight] at hyd; exact absurd rfl hyd
      rcases List.mem_cons.mp h with h | h
      · exact ⟨st.m2Pa d, aM, by rw [ga, h]⟩
      · by_cases hxa : x = st.m2Pa d
        · rw [hxa, ha] at hyra; exact absurd rfl hyra
        · exact ⟨x, h, gx x hxa⟩
    · rintro ⟨x, hx, rfl⟩
      by_cases hxa : x = st.m2Pa d
      · rw [hxa, ga]
        refine ⟨fun e => ?_, fun e => ?_, st.S.left d, List.mem_cons_of_mem _ List.mem_cons_self, rfl⟩
        · have same := inv.cname_inj _ _ rcBlack hd e
          exact st.C.mate_at_differentVertex (st.S.left d) (by
            rw [same]; exact (TwoDartCycle.sameCycle_next).symm)
        · exact k₄ (inv.cname_inj _ _ raBlack rcBlack e.symm)
      · rw [gx x hxa]
        refine ⟨fun e => ?_, fun e => ?_, x, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx), rfl⟩
        · have := inv.cname_inj _ _ (black x (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx))) hd e
          rw [← inv' x, this] at hx
          exact bNot (List.mem_cons_of_mem _ hx)
        · have := inv.cname_inj _ _ (black x (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx))) raBlack e
          exact hxa (by rw [← inv' x, this]; rfl)

omit [Fintype D] [DecidableEq D] in
/-- A contour of legs only is the list of its legs. -/
theorem eq_map_inl_of_legs {l : List Item} (h : ∀ x ∈ l, ∃ n, x = Sum.inl n) : l = (itemLegs l).map Sum.inl := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    obtain ⟨n, rfl⟩ := h x List.mem_cons_self
    simp only [itemLegs, List.filterMap_cons, Sum.getLeft?_inl, List.map_cons]
    exact congrArg _ (ih fun y hy => h y (List.mem_cons_of_mem _ hy))

include inv move hd normal in
/-- **The white corner of `z` holds legs only**, the legs of the root tree of `z`, which has no leaves. -/
theorem m2_z_tree : (st.m2PZ d).tree.items = st.seg (st.S.left d) ∧
    st.seg (st.S.left d) = (st.m2PZ d).tree.legs.map Sum.inl ∧ (st.m2PZ d).tree.leaves = [] := by
  have cWhite : st.black (st.S.left d) = false := by
    change st.C.faceColour (st.S.left (st.S.left d)) = false
    rw [show st.S.left (st.S.left d) = d from move.1.second_to_first]
    exact (m2_colours hd).1
  have items : (st.m2PZ d).tree.items = st.seg (st.S.left d) := by
    rw [inv.items _ normal.mem_z, normal.dsZ]
    simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil]
    unfold OState.cornerItems
    rw [ite_eq_right (by rw [cWhite]; decide)]
  have noMark : ∀ x ∈ st.seg (st.S.left d), ∃ n, x = Sum.inl n := by
    intro x hx
    rcases inv.seg_items _ cWhite x hx with h | h | h
    · exact h
    · exact absurd ⟨st.m2PZ d, normal.mem_z, Or.inl normal.rootZ.symm, Or.inl (items ▸ h ▸ hx)⟩ move.2.1
    · exact absurd ⟨st.m2PZ d, normal.mem_z, Or.inl normal.rootZ.symm, Or.inr (items ▸ h ▸ hx)⟩ move.2.1
  have legs : st.seg (st.S.left d) = (st.m2PZ d).tree.legs.map Sum.inl := by
    rw [CTree.legs_eq_items, items]
    exact eq_map_inl_of_legs noMark
  refine ⟨items, legs, ?_⟩
  rw [CTree.leaves_eq_items, items, legs]
  exact filterMap_getRight_map_inl _

include inv move hd normal in
/-- **The merged white corner** reads the white corner of `x` at `b`, the old legs of the interval and the white
corner of `x'` at `rg`. -/
theorem m2_Sm_eq : st.m2Sm d = st.seg (st.S.right d) ++ (intervalLegs (st.m2Fz d)).map Sum.inl ++ st.seg (st.m2rg d) := by
  obtain ⟨-, legsC, -⟩ := m2_z_tree inv move hd normal
  simp only [OState.m2Sm, OState.m2Fz, intervalLegs, Deco.fringeLegs, OState.deco, List.flatMap_append,
    List.flatMap_cons, List.flatMap_nil, List.append_nil, List.map_append, legsC, List.append_assoc]

/-- The corner items after the `M2` move are the `M2` corner items at the image dart. -/
theorem m2_cornerItems (Kt' : OpenKit) (e : (move.cut st.C).Dart) :
    (st.m2Next Kt' d move yf ys).cornerItems e = st.m2CornerItems d ys ((move.cut st.C).flag e) := by
  rw [OState.m2Next, OState.onCut_cornerItems]
  rfl

/-- The corner contents after M2 agree with the old ones away from `ra`, `h` and `rg`. -/
theorem m2_cornerItems_eq {x : D} (h₁ : x ≠ st.S.left⁻¹ (st.S.right d)) (h₂ : x ≠ st.m2h d) (h₃ : x ≠ st.m2rg d) :
    st.m2CornerItems d ys x = st.cornerItems x := by
  unfold OState.m2CornerItems OState.cornerItems
  rw [Function.update_of_ne h₁]
  congr 1
  unfold OState.m2Seg
  by_cases hh : st.m2h d = st.m2rg d <;> simp [hh, h₂, h₃]

omit [Fintype D] [DecidableEq D] in
/-- If every member of `L` is an image, mapping `g` over the images of its pullback is mapping `g`
    over `L`. -/
theorem map_pullList_of_surv {E : Type} (f : E ↪ D) {β : Type} (g : D → β) {L : List D}
    (surv : ∀ x ∈ L, ∃ e, f e = x) : (pullList f L).map (fun e => g (f e)) = L.map g := by
  conv_rhs => rw [← pullList_map_of_surv f surv]
  rw [List.map_map]
  rfl

include inv normal in
/-- **The darts of the merged vertex**: those of `x` after `ra` before `b` (`t`), then `rg` and the other darts of
`x'` (`t'`); facts about them for the corner contents after M2. -/
theorem m2_merged_darts : ∃ t t', (st.m2PX d).ds = t ++ [st.S.right d] ∧ (st.m2PX' d).ds = st.m2rg d :: t' ∧
    st.S.left⁻¹ (st.S.right d) ∉ t ∧ st.S.right d ∉ t ∧ st.m2rg d ∉ t' ∧
    (∀ x ∈ t, x ∉ (st.m2PX' d).root :: (st.m2PX' d).ds) ∧
    (∀ x ∈ t', x ∉ (st.m2PX d).root :: (st.m2PX d).ds) ∧
    (t = [] → st.m2h d = st.m2rg d) ∧
    (∀ h₀ t₂, t = h₀ :: t₂ → h₀ = st.m2h d ∧ st.m2h d ≠ st.m2rg d) := by
  obtain ⟨t, ht⟩ := normal.x_list inv
  have hx' := normal.x'_head inv
  set t' := (st.m2PX' d).ds.tail
  have ndX := inv.vert_nodup normal.memX
  rw [normal.rootX, ht] at ndX
  have ndX' := inv.vert_nodup normal.mem_x'
  rw [normal.rootX', hx'] at ndX'
  have nd := inv.verts_nodup
  rw [normal.verts_eq] at nd
  have neXX' : st.m2PX d ≠ st.m2PX' d := fun e => (List.nodup_cons.mp nd).1 (by
    rw [e]; exact List.mem_cons_of_mem _ List.mem_cons_self)
  have disjoint : ∀ x, recordHas x (st.m2PX d) = true → recordHas x (st.m2PX' d) = true → False :=
    fun x h₁ h₂ => neXX' (inv.record_unique _ normal.memX _ normal.mem_x' h₁ h₂)
  have raNot : st.S.left⁻¹ (st.S.right d) ∉ t := fun h =>
    (List.nodup_cons.mp ndX).1 (List.mem_append_left _ h)
  have bNot : st.S.right d ∉ t := fun h => by
    have := (List.nodup_append.mp (List.nodup_cons.mp ndX).2).2.2 _ h _ List.mem_cons_self
    exact this rfl
  have rgNot : st.m2rg d ∉ t' := (List.nodup_cons.mp (List.nodup_cons.mp ndX').2).1
  have inX : ∀ x ∈ t, recordHas x (st.m2PX d) = true := fun x hx => by
    simp [recordHas, ht, hx]
  have inX' : ∀ x ∈ t', recordHas x (st.m2PX' d) = true := fun x hx => by
    simp only [recordHas, decide_eq_true_eq]
    rw [hx']
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx)
  refine ⟨t, t', ht, hx', raNot, bNot, rgNot, fun x hx h => disjoint x (inX x hx) (by simpa [recordHas] using h),
    fun x hx h => disjoint x (by simpa [recordHas] using h) (inX' x hx), fun h => ?_, fun h₀ t₂ h => ?_⟩
  · unfold OState.m2h
    rw [ite_eq_left (by rw [ht, h]; rfl)]
  · have cyc := inv.records.vertCycle ((st.m2PX d).root, (st.m2PX d).ds) (List.mem_map.mpr ⟨_, normal.memX, rfl⟩)
    change IsCycleList st.S.left⁻¹ ((st.m2PX d).root :: (st.m2PX d).ds) at cyc
    rw [normal.rootX, ht, h] at cyc
    have step := cyc.pow_head 1 (by simp)
    rw [pow_one] at step
    simp only [List.cons_append, List.getElem_cons_succ, List.getElem_cons_zero] at step
    have hlen : (st.m2PX d).ds.length ≠ 1 := by rw [ht, h]; simp
    have hh : st.m2h d = st.S.left⁻¹ (st.S.left⁻¹ (st.S.right d)) := by
      unfold OState.m2h
      rw [ite_eq_right hlen]
    refine ⟨by rw [hh, step], fun e => ?_⟩
    have h₀X : recordHas h₀ (st.m2PX d) = true := inX h₀ (by rw [h]; exact List.mem_cons_self)
    have rgX' : recordHas (st.m2rg d) (st.m2PX' d) = true := by
      simp only [recordHas, decide_eq_true_eq]
      rw [hx']
      exact List.mem_cons_of_mem _ List.mem_cons_self
    rw [← step, ← hh, e] at h₀X
    exact disjoint _ h₀X rgX'

end M2Names

end SymPlGH.Decision.Even.Open
