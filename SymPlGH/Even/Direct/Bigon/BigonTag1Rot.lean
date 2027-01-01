module

public import SymPlGH.Even.Direct.Bigon.BigonPrepare
public import SymPlGH.Even.Direct.CopyRotCut
public import SymPlGH.Even.Direct.RotateAt

/-!
# The legs of the two endpoints of a black bigon read from its corners

See Section 14. In a written state the COPY node of a vertex lists the
roots of its black darts in the rotation (`WrittenData.copy_rot`). At a black bigon `d`, `e = face d`, the bare corner
`bx` is the black dart before `d` at `x` (`rot (rot bx) = d`), and `ay = rot (rot e)` the black dart after `e` at `y`.
So the black darts at `x` read in the rotation from `d` are `d`, the darts `midX` of the other legs, and `bx` last
(`WrittenData.tag1_rotX`), and those at `y` read from `e` are `e`, `ay`, then the darts `midY` of the other legs
(`WrittenData.tag1_rotY`); the legs of `x` read from the root of `d` end with the root of `bx` (`tag1_hrx`), and the
legs of `y` read from the root of `e` continue with the root of `ay` (`tag1_hry`): the two hypotheses on the legs of
the writer of tag 1.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Record.Direct.LiveMap SymPlGH.Record.Direct.ReplayTable

variable {K : Type} [Field K] [StarRing K] {T : ReplayTable K} {M : LiveMap} {m : Macro} {hostIn : ℕ → ℕ}
  {legs : ℕ → List ℕ} {physical old : List MacroVertex} {root : ℕ → ℕ} {stem : ℕ → List StripLink}
  {fringe : ℕ → List FringeLeaf}

/-- **The black darts at `x` in the rotation from `d`** (Lemma 14.9): `d`, the darts of the other legs, and the bare
corner `bx` last; the COPY node of `x` read from the root of `d` lists their roots. -/
theorem WrittenData.tag1_rotX (W : WrittenData T M m hostIn legs physical old root stem fringe) {d : ℕ}
    (bb : M.BlackBigonAt d) : ∃ midX : List ℕ,
      (d :: (midX ++ [M.rotBefore (M.pair (M.face d))])).Nodup ∧
      (∀ i ∈ d :: (midX ++ [M.rotBefore (M.pair (M.face d))]),
        (d :: (midX ++ [M.rotBefore (M.pair (M.face d))])).formPerm i = M.rot (M.rot i)) ∧
      (∀ k, k ∈ d :: (midX ++ [M.rotBefore (M.pair (M.face d))]) ↔ k ∈ M.blackDarts ∧ M.vertex k = M.vertex d) ∧
      rotateAt (root d) (legs (M.vertex d)) = (d :: (midX ++ [M.rotBefore (M.pair (M.face d))])).map root ∧
      tag1OthersX M legs root d = midX.map root := by
  have col := W.coloured
  obtain ⟨nd4,inB,vbx,-,-,-,-,-,-,vx,-⟩ := blackBigon_darts T m hostIn legs physical old root stem fringe W d bb
  obtain ⟨-,-,-,-,-,-,-,rpe,-,-⟩ := bb.facts col
  obtain ⟨-,rbx,-,-,-,-,-,-,-,-⟩ := bb.others col W.shored
  obtain ⟨bs,pbs,hl,fol⟩ := W.copy_rot (M.vertex d) vx
  have hbs : ∀ i ∈ bs, i ∈ M.blackDarts := fun i hi => (List.mem_filter.mp (pbs.subset hi)).1
  have ndbs : bs.Nodup := pbs.nodup_iff.mpr (M.blackDarts_nodup.filter _)
  have dIn : d ∈ bs := pbs.symm.subset (List.mem_filter.mpr ⟨inB d (by simp),by simp⟩)
  have bxIn : M.rotBefore (M.pair (M.face d)) ∈ bs :=
    pbs.symm.subset (List.mem_filter.mpr ⟨inB _ (by simp),by simp [vbx]⟩)
  have ne : d ≠ M.rotBefore (M.pair (M.face d)) := by
    have h := (List.nodup_cons.mp nd4).1
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at h
    exact h.2.1
  have two : 2 ≤ bs.length := by
    have sub : [d,M.rotBefore (M.pair (M.face d))].Subperm bs :=
      (List.nodup_cons.mpr ⟨by simpa using ne,List.nodup_singleton _⟩).subperm (by
        intro i hi
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
        rcases hi with rfl | rfl <;> assumption)
    simpa using sub.length_le
  have rr : M.rot (M.rot (M.rotBefore (M.pair (M.face d)))) = d := by rw [rbx,rpe]
  obtain ⟨mid,hmid⟩ := rotateAt_last ndbs (fun i => M.rot (M.rot i)) fol dIn _ bxIn rr two
  have rm : rotateAt (root d) (legs (M.vertex d)) = (rotateAt d bs).map root := by
    rw [hl]; exact rotateAt_map (fun i hi j hj e => W.root_inj (hbs i hi) (hbs j hj) e) dIn
  refine ⟨mid,?_,?_,fun k => ?_,by rw [rm,hmid],?_⟩
  · rw [← hmid]; exact rotateAt_nodup ndbs
  · rw [← hmid]
    intro i hi
    unfold rotateAt at hi ⊢
    rw [List.formPerm_rotate _ ndbs]
    exact fol i (List.mem_rotate.mp hi)
  · rw [← hmid]
    unfold rotateAt
    rw [List.mem_rotate]
    refine ⟨fun hk => ⟨hbs k hk,?_⟩,fun ⟨kB,kv⟩ => pbs.symm.subset (List.mem_filter.mpr ⟨kB,by simpa using kv⟩)⟩
    simpa using (List.mem_filter.mp (pbs.subset hk)).2
  · unfold tag1OthersX
    rw [rm,hmid]
    simp

/-- **The black darts at `y` in the rotation from `e = face d`** (Lemma 14.9): `e`, then `ay = rot (rot e)`, then the
darts of the other legs; the COPY node of `y` read from the root of `e` lists their roots. -/
theorem WrittenData.tag1_rotY (W : WrittenData T M m hostIn legs physical old root stem fringe) {d : ℕ}
    (bb : M.BlackBigonAt d) : ∃ midY : List ℕ,
      (M.face d :: M.rot (M.rot (M.face d)) :: midY).Nodup ∧
      (∀ i ∈ M.face d :: M.rot (M.rot (M.face d)) :: midY,
        (M.face d :: M.rot (M.rot (M.face d)) :: midY).formPerm i = M.rot (M.rot i)) ∧
      (∀ k, k ∈ M.face d :: M.rot (M.rot (M.face d)) :: midY ↔
        k ∈ M.blackDarts ∧ M.vertex k = M.vertex (M.face d)) ∧
      rotateAt (root (M.face d)) (legs (M.vertex (M.face d))) =
        (M.face d :: M.rot (M.rot (M.face d)) :: midY).map root ∧
      tag1OthersY M legs root d = midY.map root := by
  obtain ⟨nd4,inB,-,vay,-,-,-,-,-,-,vy⟩ := blackBigon_darts T m hostIn legs physical old root stem fringe W d bb
  obtain ⟨bs,pbs,hl,fol⟩ := W.copy_rot (M.vertex (M.face d)) vy
  have hbs : ∀ i ∈ bs, i ∈ M.blackDarts := fun i hi => (List.mem_filter.mp (pbs.subset hi)).1
  have ndbs : bs.Nodup := pbs.nodup_iff.mpr (M.blackDarts_nodup.filter _)
  have eIn : M.face d ∈ bs := pbs.symm.subset (List.mem_filter.mpr ⟨inB _ (by simp),by simp⟩)
  have ayIn : M.rot (M.rot (M.face d)) ∈ bs := pbs.symm.subset (List.mem_filter.mpr ⟨inB _ (by simp),by simp [vay]⟩)
  have ne : M.face d ≠ M.rot (M.rot (M.face d)) := by
    have h := (List.nodup_cons.mp (List.nodup_cons.mp nd4).2).1
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at h
    exact h.2
  have two : 2 ≤ bs.length := by
    have sub : [M.face d,M.rot (M.rot (M.face d))].Subperm bs :=
      (List.nodup_cons.mpr ⟨by simpa using ne,List.nodup_singleton _⟩).subperm (by
        intro i hi
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
        rcases hi with rfl | rfl <;> assumption)
    simpa using sub.length_le
  obtain ⟨rest,hrest⟩ := rotateAt_second ndbs (fun i => M.rot (M.rot i)) fol eIn two
  have rm : rotateAt (root (M.face d)) (legs (M.vertex (M.face d))) = (rotateAt (M.face d) bs).map root := by
    rw [hl]; exact rotateAt_map (fun i hi j hj e => W.root_inj (hbs i hi) (hbs j hj) e) eIn
  refine ⟨rest,?_,?_,fun k => ?_,by rw [rm,hrest],?_⟩
  · rw [← hrest]; exact rotateAt_nodup ndbs
  · rw [← hrest]
    intro i hi
    unfold rotateAt at hi ⊢
    rw [List.formPerm_rotate _ ndbs]
    exact fol i (List.mem_rotate.mp hi)
  · rw [← hrest]
    unfold rotateAt
    rw [List.mem_rotate]
    refine ⟨fun hk => ⟨hbs k hk,?_⟩,fun ⟨kB,kv⟩ => pbs.symm.subset (List.mem_filter.mpr ⟨kB,by simpa using kv⟩)⟩
    simpa using (List.mem_filter.mp (pbs.subset hk)).2
  · unfold tag1OthersY
    rw [rm,hrest]
    simp

/-- **The legs of `x` read from the corner of `d` end with the root of the bare corner `bx`** (Lemma 14.9). -/
theorem WrittenData.tag1_hrx (W : WrittenData T M m hostIn legs physical old root stem fringe) {d : ℕ}
    (bb : M.BlackBigonAt d) :
    rotateAt (root d) (legs (M.vertex d)) =
      root d :: (tag1OthersX M legs root d ++ [root (M.rotBefore (M.pair (M.face d)))]) := by
  obtain ⟨midX,-,-,-,rl,ox⟩ := W.tag1_rotX bb
  rw [rl,ox]
  simp

/-- **The legs of `y` read from the corner of `e` continue with the root of `ay`** (Lemma 14.9). -/
theorem WrittenData.tag1_hry (W : WrittenData T M m hostIn legs physical old root stem fringe) {d : ℕ}
    (bb : M.BlackBigonAt d) :
    rotateAt (root (M.face d)) (legs (M.vertex (M.face d))) =
      root (M.face d) :: root (M.rot (M.rot (M.face d))) :: tag1OthersY M legs root d := by
  obtain ⟨midY,-,-,-,rl,oy⟩ := W.tag1_rotY bb
  rw [rl,oy]
  simp

end SymPlGH.Record.Direct
