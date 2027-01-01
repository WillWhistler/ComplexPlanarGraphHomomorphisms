module

public import SymPlGH.Even.Direct.GatherBigonExit
public import SymPlGH.Even.Direct.CopyRotCut

/-!
# The exit of a vacuum from the far side of a white bigon

See Theorem 14.10 and Lemma 14.23. At the vertex of the deleted corner `P` of a
white bigon the next black dart in the rotation is the surviving corner after `Q` (`LiveMap.WhiteBigonAt.rot_rot_P`),
so the COPY node of that vertex reads the root of `P` and then the root of that corner (`copy_rotated_P`): a list
without repetition whose cyclic successor takes `x` to `y` is a rotation of `x :: y :: _`
(`List.isRotated_of_formPerm`). An owner on the inner side `u` of the strip of `P` reaches the last strip of the stem
of `Q` through the strip of `P`, the COPY node and the two corners, so the exit of its vacuum keeps the drawing plane
(`exitFar_planar`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Record.Direct.LiveMap SymPlGH.Record.Direct.ReplayTable

/-- **A list without repetition whose cyclic successor takes `x` to `y ≠ x` is a rotation of `x :: y :: _`.** -/
theorem List.isRotated_of_formPerm {α : Type} [DecidableEq α] {l : List α} (nd : l.Nodup) {x y : α} (hx : x ∈ l)
    (hy : l.formPerm x = y) (ne : x ≠ y) : ∃ L : List α, l.IsRotated (x :: y :: L) := by
  obtain ⟨s, t, rfl⟩ := List.append_of_mem hx
  have rot : (s ++ x :: t).IsRotated (x :: (t ++ s)) := by
    have := List.isRotated_append (l := s) (l' := x :: t)
    simpa using this
  have e := List.formPerm_eq_of_isRotated nd rot
  rw [e] at hy
  have nd' : (x :: (t ++ s)).Nodup := rot.nodup_iff.mp nd
  cases h : t ++ s with
  | nil =>
    rw [h] at hy
    simp at hy
    exact absurd hy ne
  | cons z L =>
    rw [h] at hy nd'
    rw [List.formPerm_apply_head x z L nd'] at hy
    subst hy
    exact ⟨L, h ▸ rot⟩

/-- **At the vertex of the deleted corner `P` the next black dart is the surviving corner after
`Q`** (Theorem 14.10). -/
theorem LiveMap.WhiteBigonAt.rot_rot_P {M : LiveMap} (col : M.Coloured) {d : ℕ} (b : M.WhiteBigonAt d) :
    M.rot (M.rot (M.bigonP d)) = M.face (M.bigonQ d) := by
  have elt : M.face d < M.count := col.face_lt d b.lt
  unfold LiveMap.bigonP LiveMap.bigonQ
  cases M.shore (M.pair d)
  · simp only [Bool.false_eq_true, ↓reduceIte]
    show M.rot (M.rot (M.pair d)) = M.rot (M.pair (M.pair (M.face d)))
    rw [col.pairPair _ elt]
    rfl
  · simp only [↓reduceIte]
    show M.rot (M.rot (M.pair (M.face d))) = M.rot (M.pair (M.pair d))
    rw [col.pairPair _ b.lt]
    show M.rot (M.face (M.face d)) = M.rot d
    rw [b.two]

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- **The COPY node at the vertex of `P` reads the root of `P` and then the root of the corner after
`Q`** (Theorem 14.10), its
legs without repetition. -/
theorem copy_rotated_P {M : LiveMap} {m : Macro} {hostIn : ℕ → ℕ} {legs : ℕ → List ℕ}
    {physical old : List MacroVertex} {root : ℕ → ℕ} {stem : ℕ → List StripLink} {fringe : ℕ → List FringeLeaf}
    (W : WrittenData T M m hostIn legs physical old root stem fringe) {d : ℕ} (bg : M.WhiteBigonAt d) :
    (legs (M.vertex (M.bigonP d))).Nodup ∧
      ∃ LX : List ℕ,
        (legs (M.vertex (M.bigonP d))).IsRotated (root (M.bigonP d) :: root (M.face (M.bigonQ d)) :: LX) := by
  have col := W.coloured
  obtain ⟨⟨pB, -, -, -⟩, -, nd4, -⟩ := bg.byShore col W.shored
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at nd4
  obtain ⟨⟨-, -, pfq⟩, -⟩ := nd4
  have vRep : M.vertex (M.bigonP d) ∈ M.vertexReps := col.vertex_mem_reps _ ((M.mem_blackDarts _).mp pB).1
  obtain ⟨bs, ndbs, hperm, hlegs, hrot⟩ := copyRot_nodup W.copy_rot _ vRep
  have Pin : M.bigonP d ∈ bs := hperm.symm.subset (List.mem_filter.mpr ⟨pB, by simp⟩)
  have hy : bs.formPerm (M.bigonP d) = M.face (M.bigonQ d) := (hrot _ Pin).trans (bg.rot_rot_P col)
  obtain ⟨L, hL⟩ := List.isRotated_of_formPerm ndbs Pin hy pfq
  have inB : ∀ i ∈ bs, i ∈ M.blackDarts := fun i hi => (List.mem_filter.mp (hperm.subset hi)).1
  have rootNd : (bs.map root).Nodup :=
    ndbs.map_on fun i hi j hj e => W.root_inj (inB i hi) (inB j hj) e
  refine ⟨hlegs ▸ rootNd, L.map root, ?_⟩
  rw [hlegs]
  simpa using hL.map root

/-- **The exit of the vacuum of an owner on the inner side of `P` keeps the drawing plane**
(Theorem 14.10 and Lemma 14.23): the
owner reads `u` and the wire of the vacuum; the region of the strip of `P`, the COPY node of its vertex, the two corners
and the last strip of the stem of `Q` reads one row before and after the exit. -/
theorem exitFar_planar (M : LiveMap) (D : ClearData) (hW : D.Written T M) {d : ℕ} (bg : M.WhiteBigonAt d) {e₁ u : ℕ}
    (stemP : D.stem (M.bigonP d) = [(e₁,u,legName (M.name (M.bigonP d)),true)])
    (bareP : D.stem (M.face (M.bigonQ d)) = []) (fringeQ : D.fringe (M.bigonQ d) = [])
    (pre : List StripLink) (y₁ y₂ : ℕ)
    (hstem : D.stem (M.bigonQ d) = pre ++ [(y₁,y₂,legName (M.name (M.bigonQ d)),false)]) {ω r : ℕ}
    (vac : (.inl ω,[(r,false)]) ∈ D.old) {owner : MacroVertex} (hown : owner ∈ D.old)
    (ne : owner ≠ (.inl ω,[(r,false)])) (hnames : owner.2.map Prod.fst = [u, r]) (x r'' : ℕ)
    (new : ∀ e ∈ [x,r''], e ∉ D.m.2.1.map Prod.fst) (xr'' : x ≠ r'') :
    D.m.toMap.IsPlanar → (T.exitD M D (M.bigonQ d) pre y₁ y₂ ω r x r'').m.toMap.IsPlanar := by
  intro planar
  have W : WrittenData T M D.m D.hostIn D.legs (T.stemPhysical M D.root D.stem D.fringe) D.old D.root D.stem
      D.fringe := hW
  have col := W.coloured
  obtain ⟨⟨pB, qB, -, fqB⟩, -, nd4, -⟩ := bg.byShore col W.shored
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at nd4
  obtain ⟨⟨pq, -, -⟩, ⟨-, qfq⟩, -⟩ := nd4
  set P := M.bigonP d with hP
  set Q := M.bigonQ d with hQ
  obtain ⟨hn₀, -⟩ := T.exitVac_layout M D.m D.hostIn D.legs _ D.old D.root D.stem D.fringe W qB pre y₁ y₂ hstem vac
  obtain ⟨ndX, LX, rotX⟩ := T.copy_rotated_P W bg
  have legS : D.root (M.face Q) = legName (M.name (M.face Q)) := by
    have := W.ends _ fqB
    rw [bareP] at this
    exact this
  have hostS : D.hostIn (M.face Q) = hostName (M.name Q) := by
    have := W.paths _ qB
    rw [fringeQ] at this
    exact this
  rw [legS] at rotX
  -- the nodes of the region beside the last strip of `Q`, the vacuum and the owner
  have corners₂ : [M.face Q, Q].Subperm M.blackDarts := by
    refine List.Nodup.subperm (List.nodup_cons.mpr ⟨by simpa using fun h => qfq h.symm, List.nodup_singleton _⟩) ?_
    intro k hk
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl
    · exact fqB
    · exact qB
  have subC : ([M.face Q, Q].map fun i => cornerNode (M.cornerLabel T.L i) (legName (M.name i)) (D.hostIn i)
      (hostName (M.name i))).Subperm (M.corners T.L D.hostIn) := by
    obtain ⟨l, hl, hs⟩ := corners₂
    exact ⟨_, hl.map _, hs.map _⟩
  have vRep : M.vertex P ∈ M.vertexReps := col.vertex_mem_reps _ ((M.mem_blackDarts _).mp pB).1
  have subX : [copyNode T.L (D.legs (M.vertex P))].Subperm (M.copies T.L D.legs) :=
    List.singleton_subperm_iff.mpr (List.mem_map_of_mem vRep)
  have spIn : stripNode (T.strip (M.shore P)) (D.root P) e₁ u (legName (M.name P)) ∈
      linkNodes (T.strip (M.shore Q)) (D.root Q) pre ++ ((D.fringe Q).flatMap (FringeLeaf.nodes T) ++
        (M.blackDarts.filter fun k => decide (k ≠ Q)).flatMap fun k =>
          linkNodes (T.strip (M.shore k)) (D.root k) (D.stem k) ++ (D.fringe k).flatMap (FringeLeaf.nodes T)) := by
    refine List.mem_append_right _ (List.mem_append_right _ (List.mem_flatMap.mpr
      ⟨P, List.mem_filter.mpr ⟨pB, by simpa using pq⟩, List.mem_append_left _ ?_⟩))
    rw [stemP]
    simp [linkNodes]
  have ownIn : owner ∈ D.old.erase (.inl ω,[(r,false)]) := (List.mem_erase_of_ne ne).mpr hown
  have sub := ((subC.append subX).append (List.singleton_subperm_iff.mpr spIn)).append
    (List.singleton_subperm_iff.mpr ownIn)
  obtain ⟨l, hl, hs⟩ := sub
  obtain ⟨Xr, hXr₀⟩ := hs.exists_perm_append
  have hXr := hXr₀.trans (hl.append_right Xr)
  have hn : D.m.2.2.Perm ([copyNode T.L (D.legs (M.vertex P)),
      stripNode (T.strip (M.shore P)) (D.root P) e₁ u (legName (M.name P)),
      cornerNode (M.cornerLabel T.L (M.face Q)) (legName (M.name (M.face Q))) (hostName (M.name Q))
        (hostName (M.name (M.face Q))),
      cornerNode (M.cornerLabel T.L Q) (legName (M.name Q)) (D.hostIn Q) (hostName (M.name Q))] ++
      (T.exitOld (M.shore Q) (legName (M.name Q)) (linkEnd (D.root Q) pre) y₁ y₂ ω r ++ owner :: Xr)) := by
    refine hn₀.trans (((List.Perm.refl _).append hXr).trans ?_)
    rw [List.perm_iff_count]
    intro z
    simp only [List.map_cons, List.map_nil, hostS, List.count_append, List.count_cons, List.count_nil]
    omega
  exact T.exitVac_isPlanar_far D.m W.wf planar (M.shore Q) (legName (M.name Q)) (linkEnd (D.root Q) pre) y₁ y₂ ω r x
    r'' owner u hnames (D.legs (M.vertex P)) ndX rotX (T.strip (M.shore P)) e₁ (legName (M.name P))
    (M.cornerLabel T.L (M.face Q)) (hostName (M.name Q)) (hostName (M.name (M.face Q))) (M.cornerLabel T.L Q)
    (D.hostIn Q) Xr hn new xr''

end ReplayTable

end SymPlGH.Record.Direct
