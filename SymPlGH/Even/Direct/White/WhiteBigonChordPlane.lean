module

public import SymPlGH.Even.Direct.White.WhiteBigonChordPlanar
public import SymPlGH.Even.Direct.ChordAtDisks
public import SymPlGH.Even.Direct.White.WhiteBigonBarePlanar
public import SymPlGH.Even.Direct.White.WhiteBigonChordWords

/-!
# The move on a white bigon read as one chord keeps a written state plane

See Section 14. In a written state whose COPY legs follow the
rotation, the legs of the COPY node of `x`, renamed by the move, read from the root of the deleted `P` continue with the
renamed leg of the surviving `P`; at `y` the root of the deleted `Q` is followed by the leg of the surviving `Q`
(`chordLegs_rotated`). An interior whose nodes are joined to `u` or to `w` through its own ribbons is one disk on `u`
and `w` or two disks, one on each (`chordAt_disks`), and the writer keeps the drawing plane (`tag3WriteChord_isPlanar`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Source SymPlGH.Record.Direct.LiveMap

/-- The ribbons `ℓ`, `yo` of every corner of a segment followed by the ribbons `y` are, up to order, the three ribbons
of each corner in turn. -/
theorem segTerms_perm : ∀ ts : List SegTerm,
    (ts.flatMap (fun t => [t.ℓ, t.yo]) ++ ts.map SegTerm.y).Perm (ts.flatMap fun t => [t.ℓ, t.yo, t.y])
  | [] => by simp
  | t :: l => by
      simp only [List.flatMap_cons, List.map_cons, List.cons_append, List.nil_append]
      exact .cons _ (.cons _ (List.perm_middle.trans (.cons _ (segTerms_perm l))))

/-- The ribbons `ℓ`, `yo`, `y` of the corners of a segment are among their names, in order. -/
theorem segTerms_sublist : ∀ ts : List SegTerm,
    (ts.flatMap fun t => [t.ℓ, t.yo, t.y]).Sublist (ts.flatMap SegTerm.names)
  | [] => by simp
  | t :: l => by
      simp only [List.flatMap_cons]
      exact List.Sublist.append (by simp [SegTerm.names]) (segTerms_sublist l)

/-- The new names of a segment that the unfolding reads twice are names of its corners. -/
theorem segNames_subperm (ts : List SegTerm) :
    (ts.flatMap (fun t => [t.ℓ, t.yo]) ++ ts.dropLast.map SegTerm.y).Subperm (ts.flatMap SegTerm.names) :=
  (((List.dropLast_sublist ts).map _).append_left _).subperm.trans
    ((segTerms_perm ts).subperm.trans (segTerms_sublist ts).subperm)

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

section Chord

variable {M : LiveMap} {m : Macro} {hostIn : ℕ → ℕ} {legs : ℕ → List ℕ} {physical old : List MacroVertex}
  {root : ℕ → ℕ} {stem : ℕ → List StripLink} {fringe : ℕ → List FringeLeaf}
  (W : WrittenData T M m hostIn legs physical old root stem fringe) {d : ℕ} (b : M.WhiteBigonAt d)

include W b in
/-- **The COPY legs of the two ends of the bigon after the renaming of the move** (Section 14): when the COPY
legs follow the rotation, at `x` the root of the deleted `P` is followed by the renamed leg of the surviving `P`, and at
`y` the root of the deleted `Q` by the leg of the surviving `Q`. -/
theorem chordLegs_rotated (base : ℕ) (below : ∀ x ∈ m.2.1.map Prod.fst, x < base) (mod : base % 3 = 2)
    {e₁ u w e₃ : ℕ} {IO : List ℕ} {Oold : List MacroVertex} (C : ChordAt M old stem fringe d e₁ u w e₃ IO Oold)
    (copy_rot : ∀ v ∈ M.vertexReps, ∃ bs : List ℕ, bs.Nodup ∧ bs.Perm (M.blackDarts.filter fun i => M.vertex i = v) ∧
      legs v = bs.map root ∧ ∀ i ∈ bs, bs.formPerm i = M.rot (M.rot i)) :
    (∃ LX, ((legs (M.vertex (M.bigonP d))).map (chordRename M fringe base d)).IsRotated
      (root (M.bigonP d) :: chordFresh base 0 4 :: LX)) ∧
    ∃ LY, ((legs (M.vertex (M.bigonQ d))).map (chordRename M fringe base d)).IsRotated
      (root (M.bigonQ d) :: legName (M.name (M.face (M.bigonP d))) :: LY) := by
  have col := W.coloured
  obtain ⟨⟨pB,qB,qSB,pSB⟩,-,nd4,-⟩ := b.byShore col W.shored
  obtain ⟨rr₁,rr₂⟩ := b.rot_rot col
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,List.nodup_nil,and_true] at nd4
  obtain ⟨-,-,-,-,-,DB,pD,qD,qS⟩ := chordDarts_facts col W.shored b
  obtain ⟨-,-,-,fix,headσ⟩ := chordRename_written T W b base mod
  obtain ⟨nd,-⟩ := W.slots_nodup T
  -- the roots of distinct black darts are distinct
  have rinj : ∀ i ∈ M.blackDarts, ∀ j ∈ M.blackDarts, root i = root j → i = j := by
    obtain ⟨ndG,-⟩ := shape_separation T M m W.wf hostIn legs physical old root stem fringe col W.nodes W.phys
      W.ends W.copyLegs W.paths
    intro i hi j hj e
    by_contra ne
    exact slot_apart (shapePiece M root stem fringe) (shapeSlots M) ndG (mem_shapeSlots M 0 i (by omega) hi)
      (mem_shapeSlots M 0 j (by omega) hj) (by simp [ne]) (ReplayTable.head_mem_linkLegs (root i) (stem i))
      (by rw [e]; exact ReplayTable.head_mem_linkLegs (root j) (stem j))
  -- a slot-0 name of a dart outside the segment is fixed by the renaming
  have fix0 : ∀ i ∈ M.blackDarts, i ∉ M.chordDarts d → ∀ e ∈ shapePiece M root stem fringe (0,i),
      chordRename M fringe base d e = e := by
    intro i hi iD e he
    refine fix e (fun o ho h => ?_) (fun k h => ?_)
    · subst h
      exact slot_ne M fringe nd hi (DB o ho) (k := 0) (k' := 0) (by omega) (by omega)
        (by simp; exact fun h => iD (h ▸ ho)) he (legName_slot M fringe W.ends (DB o ho))
    · have := below e (W.slot_names T hi 0 (by omega) e he)
      have := chordFresh_ge base k 4
      omega
  -- the roots of the bare surviving corners are their leg names
  have rootS : ∀ i, stem i = [] → i ∈ M.blackDarts → root i = legName (M.name i) := fun i hs hi => by
    have := W.ends i hi
    rw [hs] at this
    exact this
  have vx := col.vertex_mem_reps _ ((M.mem_blackDarts _).mp pB).1
  have vy := col.vertex_mem_reps _ ((M.mem_blackDarts _).mp qB).1
  obtain ⟨-,restX,adjX,-⟩ := legs_adjacent M legs root rinj copy_rot _ _ pB rr₁ nd4.1.2.2 vx
  obtain ⟨-,restY,adjY,-⟩ := legs_adjacent M legs root rinj copy_rot _ _ qB rr₂ nd4.2.1.1 vy
  refine ⟨⟨restX.map (chordRename M fringe base d),?_⟩,⟨restY.map (chordRename M fringe base d),?_⟩⟩
  · have h := adjX.map (chordRename M fringe base d)
    rwa [List.map_cons,List.map_cons,fix0 _ pB pD _ (root_slot M fringe _),rootS _ C.bareP pSB,headσ] at h
  · have h := adjY.map (chordRename M fringe base d)
    rwa [List.map_cons,List.map_cons,fix0 _ qB qD _ (root_slot M fringe _),rootS _ C.bareQ qSB,
      fix0 _ qSB qS _ (legName_slot M fringe W.ends qSB)] at h

include W b in
/-- **The move on a white bigon read as one chord keeps a written state plane** (Theorem 14.10 and
Lemma 14.23): the COPY legs
follow the rotation, and every node of the interior is joined to the inner side `u` of the deleted `P` stem or to the
inner side `w` of the deleted `Q` stem through the ribbons of the interior. -/
theorem tag3WriteChord_isPlanar (base : ℕ) (below : ∀ x ∈ m.2.1.map Prod.fst, x < base) (mod : base % 3 = 2)
    {e₁ u w e₃ : ℕ} {IO : List ℕ} {Oold : List MacroVertex} (C : ChordAt M old stem fringe d e₁ u w e₃ IO Oold)
    (copy_rot : ∀ v ∈ M.vertexReps, ∃ bs : List ℕ, bs.Nodup ∧ bs.Perm (M.blackDarts.filter fun i => M.vertex i = v) ∧
      legs v = bs.map root ∧ ∀ i ∈ bs, bs.formPerm i = M.rot (M.rot i))
    (attached : ∀ v ∈ Oold, ∃ q ∈ v.2, NamesLinked Oold u q.1 ∨ NamesLinked Oold w q.1)
    (planar : m.toMap.IsPlanar) :
    (T.tag3WriteChord M hostIn root legs fringe d e₁ u w e₃ IO Oold base m).toMap.IsPlanar := by
  obtain ⟨inj,-,-,-,-⟩ := chordRename_written T W b base mod
  obtain ⟨wf₀,last,sub,freshSeg,-,-,segNd⟩ := chordSeg_writer T W b base below mod C
  obtain ⟨ndX,-,-,ndY,-,-⟩ := chordLegs_written T W b base below mod C
  obtain ⟨⟨LX,rotX⟩,⟨LY,rotY⟩⟩ := chordLegs_rotated T W b base below mod C copy_rot
  have planar₀ : (chordPrepared M fringe base d m).toMap.IsPlanar :=
    Macro.rename_isPlanar m W.wf (chordRename M fringe base d) inj planar
  set legsX := (legs (M.vertex (M.bigonP d))).map (chordRename M fringe base d) with hlegsX
  set legsY := (legs (M.vertex (M.bigonQ d))).map (chordRename M fringe base d) with hlegsY
  set n := chordNamesOf M hostIn root d e₁ u w e₃ base with hn
  -- the interior: its names, and one disk on its inner sides or two
  have nd := chordAt_names_nodup T W b C
  have uIO : u ∉ IO := fun h => by simp [h] at nd
  have uw : u ≠ w := fun h => by simp [h] at nd
  have disk := chordAt_disks T W b C attached planar
  -- the names of the segment
  have namesNd := (List.nodup_cons.mp (List.nodup_cons.mp (List.nodup_cons.mp (List.nodup_cons.mp
    (List.nodup_cons.mp segNd).2).2).2).2).2
  obtain ⟨l',hl',hsub'⟩ := segNames_subperm (liveTerm M base 0 (M.face (M.bigonQ d)) :: chordRest M fringe base d)
  have segNd' := hl'.nodup_iff.mp (namesNd.sublist hsub')
  exact T.tag3WriteChordSeg_isPlanar (chordPrepared M fringe base d m) wf₀ planar₀ legsX legsY IO Oold n
    m.1.length (m.address e₃) (liveTerm M base 0 (M.face (M.bigonQ d))) (chordRest M fringe base d) rfl rfl last
    sub C.ports (fun t ht => ⟨(freshSeg t ht).1,(freshSeg t ht).2.2.1,(freshSeg t ht).2.2.2⟩) segNd' ndX rotX
    ndY rotY uw uIO disk

end Chord

end SymPlGH.Record.Direct
