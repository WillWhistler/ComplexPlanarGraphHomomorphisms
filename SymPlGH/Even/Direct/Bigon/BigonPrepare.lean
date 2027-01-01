module

public import SymPlGH.Even.Direct.Bigon.BigonTag1
public import SymPlGH.Even.Direct.Bigon.BigonPassSep
public import SymPlGH.Even.Direct.White.WhiteBigonLayout
public import SymPlGH.Even.Direct.Degree.DegreeTwoShape
public import SymPlGH.Even.Direct.Compile.CompileAssembly
public import SymPlGH.Even.Direct.Bigon.BigonSideTyped
public import SymPlGH.Even.Direct.Bigon.BigonSideWords
public import SymPlGH.Even.Direct.Bigon.BigonOldSteps
public import SymPlGH.Even.Direct.OppositeSweep
public import SymPlGH.Even.Direct.Bigon.BigonSideReplay
public import SymPlGH.Even.Direct.Bigon.BigonSidePlanar
public import SymPlGH.Even.Direct.Bigon.BigonSideBased

/-!
# The preparation of the black bigon move on a written state

See Lemma 14.9. The nodes of a written state at a black bigon `d`, `e = face d`
(`blackBigon_layout`): the COPY nodes of the two vertices, the corners of `d`, `e` and of the bare corners `bx` (just
before `d`) and `ay` (just after `e`), the stems of these four darts, the fringe leaves of `d` and of `e`, and the rest.
The facts of the darts of the bigon (`blackBigon_darts`). The preparations of the endpoints `x` (`sidesX_spec`,
`sidesX_words`) and `y` (`sidesY_spec`, `sidesY_words`) on a drawing: the strips moved onto the other legs carry the
strand letter on their legs and one old word based at the source one on the wires of each clearing. The stages of the
preparation on a written state read these: the pass (`ReplayTable.tag1_passStage`), the endpoint `x`
(`ReplayTable.tag1_xStage`) and the endpoint `y` (`ReplayTable.tag1_yStage`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Record.Direct.LiveMap SymPlGH.Record.Direct.ReplayTable

variable {M : LiveMap}

/-- **The darts of a black bigon in a written state** (Lemma 14.9): the four darts are distinct
black darts; `bx` lies at
the vertex of `d` and `ay = rot (rot e)` at the vertex of `e`, and these vertices differ; `d` and `bx` lie on the shore
of `d`, `e` and `ay` on the other shore. -/
theorem blackBigon_darts {K : Type} [Field K] [StarRing K] (T : ReplayTable K) (m : Macro) (hostIn : ℕ → ℕ)
    (legs : ℕ → List ℕ) (physical old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink)
    (fringe : ℕ → List FringeLeaf) (W : WrittenData T M m hostIn legs physical old root stem fringe) (d : ℕ)
    (b : M.BlackBigonAt d) :
    let e := M.face d
    let bx := M.rotBefore (M.pair e)
    let ay := M.rot (M.rot e)
    [d,e,bx,ay].Nodup ∧ (∀ i ∈ [d,e,bx,ay], i ∈ M.blackDarts) ∧ M.vertex bx = M.vertex d ∧
      M.vertex ay = M.vertex e ∧ M.vertex d ≠ M.vertex e ∧ M.face e = d ∧
      M.shore e = !M.shore d ∧ M.shore bx = M.shore d ∧ M.shore ay = M.shore e ∧
      M.vertex d ∈ M.vertexReps ∧ M.vertex e ∈ M.vertexReps := by
  intro e bx ay
  have col := W.coloured
  have sh := W.shored
  obtain ⟨elt,eb,fe,-,pe,-,-,rpe,-,ed⟩ := b.facts col
  obtain ⟨bxlt,rbx,bxb,bxE,-,-,-,-,vbx,-⟩ := b.others col sh
  obtain ⟨ayB,vay,aye,ayd,say⟩ := b.afterFace col sh
  have memB : ∀ i, i < M.count → M.black i = true → i ∈ M.blackDarts := fun i hi hb =>
    (M.mem_blackDarts i).mpr ⟨hi,hb⟩
  have vde := bigon_vertices col sh b
  simp only [LiveMap.bigonErased,List.mem_cons,List.not_mem_nil,or_false,not_or] at bxE
  obtain ⟨bxd,bxe,-,-⟩ := bxE
  have bxay : bx ≠ ay := fun h => vde (vbx.symm.trans ((congrArg M.vertex h).trans vay))
  have se : M.shore e = !M.shore d := by
    have h1 := (sh (M.pair e) pe).1
    rw [rpe] at h1
    rw [h1,(sh e elt).2,Bool.not_not]
  have sbx : M.shore bx = M.shore d := by
    have h1 := (sh bx bxlt).1
    rw [rbx,(sh e elt).2,se,Bool.not_not] at h1
    exact h1.symm
  refine ⟨?_,?_,vbx,vay,vde,fe,se,sbx,say,col.vertex_mem_reps _ b.lt,col.vertex_mem_reps _ elt⟩
  · simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,List.nodup_nil,and_true,
      not_false_eq_true]
    exact ⟨⟨Ne.symm ed,Ne.symm bxd,Ne.symm ayd⟩,⟨Ne.symm bxe,Ne.symm aye⟩,bxay⟩
  · intro i hi
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl
    · exact memB _ b.lt b.black
    · exact memB _ elt eb
    · exact memB _ bxlt bxb
    · exact ayB

/-- The nodes of a written state outside the region of a black bigon. -/
def blackBigonRest {K : Type} [Field K] [StarRing K] (T : ReplayTable K) (M : LiveMap) (hostIn : ℕ → ℕ)
    (legs : ℕ → List ℕ) (old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink)
    (fringe : ℕ → List FringeLeaf) (d : ℕ) : List MacroVertex :=
  let ds := [d,M.face d,M.rotBefore (M.pair (M.face d)),M.rot (M.rot (M.face d))]
  (fringe (M.rotBefore (M.pair (M.face d)))).flatMap (FringeLeaf.nodes T) ++
    (fringe (M.rot (M.rot (M.face d)))).flatMap (FringeLeaf.nodes T) ++
    (M.blackDarts.filter fun i => decide (i ∉ ds)).map (M.cornerOf T.L hostIn) ++
    (M.vertexReps.filter fun v => decide (v ∉ [M.vertex d,M.vertex (M.face d)])).map (fun v => copyNode T.L (legs v)) ++
    (M.blackDarts.filter fun i => decide (i ∉ ds)).flatMap (fun i =>
      linkNodes (T.strip (M.shore i)) (root i) (stem i) ++ (fringe i).flatMap (FringeLeaf.nodes T)) ++
    old

/-- **The node layout at a black bigon** (Section 14). -/
theorem blackBigon_layout {K : Type} [Field K] [StarRing K] (T : ReplayTable K) (m : Macro) (hostIn : ℕ → ℕ)
    (legs : ℕ → List ℕ) (physical old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink)
    (fringe : ℕ → List FringeLeaf) (W : WrittenData T M m hostIn legs physical old root stem fringe) (d : ℕ)
    (b : M.BlackBigonAt d) :
    let e := M.face d
    let bx := M.rotBefore (M.pair e)
    let ay := M.rot (M.rot e)
    let S := fun i => linkNodes (T.strip (M.shore i)) (root i) (stem i)
    let F := fun i => (fringe i).flatMap (FringeLeaf.nodes T)
    m.2.2.Perm (copyNode T.L (legs (M.vertex d)) :: copyNode T.L (legs (M.vertex e)) ::
      M.cornerOf T.L hostIn d :: M.cornerOf T.L hostIn e :: M.cornerOf T.L hostIn bx :: M.cornerOf T.L hostIn ay ::
      (S d ++ S bx ++ S e ++ S ay ++ F d ++ F e ++ blackBigonRest T M hostIn legs old root stem fringe d)) := by
  unfold blackBigonRest
  dsimp only
  obtain ⟨nd4,inB,-,-,vde,-,-,-,-,vx,vy⟩ := blackBigon_darts T m hostIn legs physical old root stem fringe W d b
  set e := M.face d with he
  set bx := M.rotBefore (M.pair e) with hbx
  set ay := M.rot (M.rot e) with hay
  have L := whiteBigon_nodes T M m.2.2 hostIn legs physical old root stem fringe W.nodes W.phys d e bx ay nd4 inB
  dsimp only at L
  have vs := perm_split M.vertexReps [M.vertex d,M.vertex e] M.vertexReps_nodup (by
    simp only [List.nodup_cons,List.mem_singleton,List.not_mem_nil,List.nodup_nil,and_true,not_false_eq_true]
    exact vde) (by
    intro v hv; simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl <;> assumption)
  have copies := vs.map (fun v => copyNode T.L (legs v))
  refine L.trans ?_
  unfold LiveMap.copies
  rw [List.perm_iff_count]; intro v
  have cc := copies.count_eq v
  simp only [List.map_append,List.map_cons,List.map_nil,List.count_append,List.count_cons,List.count_nil,
    List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.append_nil] at cc ⊢
  omega

section Written

variable {K : Type} [Field K] [StarRing K] {T : ReplayTable K} {m : Macro} {hostIn : ℕ → ℕ} {legs : ℕ → List ℕ}
  {physical old : List MacroVertex} {root : ℕ → ℕ} {stem : ℕ → List StripLink} {fringe : ℕ → List FringeLeaf}

/-- The nodes of the strip and fringe at a black dart are nodes of the written state. -/
theorem WrittenData.nodeIn (W : WrittenData T M m hostIn legs physical old root stem fringe) {i : ℕ}
    (hi : i ∈ M.blackDarts) : ∀ v ∈ linkNodes (T.strip (M.shore i)) (root i) (stem i) ++
      (fringe i).flatMap (FringeLeaf.nodes T), v ∈ m.2.2 := fun _ hv =>
  W.nodes.symm.subset (List.mem_append_left _ (List.mem_append_right _ (W.phys.symm.subset
    (List.mem_flatMap.mpr ⟨i,hi,hv⟩))))

/-- The ports of the strip and fringe at a black dart are ports of the written state. -/
theorem WrittenData.port_in (W : WrittenData T M m hostIn legs physical old root stem fringe) {i : ℕ}
    (hi : i ∈ M.blackDarts) : ∀ x ∈ portList (linkNodes (T.strip (M.shore i)) (root i) (stem i) ++
      (fringe i).flatMap (FringeLeaf.nodes T)), x ∈ m.2.1.map Prod.fst := by
  intro x hx
  obtain ⟨v,hv,hp⟩ := List.mem_flatMap.mp hx
  obtain ⟨p,hp',rfl⟩ := List.mem_map.mp hp
  exact W.wf.ports v (W.nodeIn hi v hv) p hp'

/-- The legs of the COPY node of a vertex are ribbons of a written drawing. -/
theorem WrittenData.copy_leg_names (W : WrittenData T M m hostIn legs physical old root stem fringe) {v : ℕ}
    (hv : v ∈ M.vertexReps) : ∀ x ∈ legs v, x ∈ m.2.1.map Prod.fst := by
  intro x hx
  have mem : copyNode T.L (legs v) ∈ m.2.2 := W.nodes.symm.subset (by
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inr (List.mem_map_of_mem hv)))))
  exact W.wf.ports _ mem (x,false) (by simp [copyNode,hx])

/-- The root of a black dart is a leg of the COPY node of its vertex. -/
theorem WrittenData.root_mem (W : WrittenData T M m hostIn legs physical old root stem fringe) {i : ℕ}
    (hi : i ∈ M.blackDarts) : root i ∈ legs (M.vertex i) :=
  (W.copyLegs _ (W.coloured.vertex_mem_reps i ((M.mem_blackDarts i).mp hi).1)).symm.subset
    (List.mem_map_of_mem (List.mem_filter.mpr ⟨hi,by simp⟩))

/-- The legs and `Y` ribbons of the stem of a black dart are ribbons of a written drawing. -/
theorem WrittenData.stemNames (W : WrittenData T M m hostIn legs physical old root stem fringe) {i : ℕ}
    (hi : i ∈ M.blackDarts) : ∀ x ∈ linkLegs (root i) (stem i) ++ chainYs (stem i), x ∈ m.2.1.map Prod.fst := by
  intro x hx
  by_cases hL : stem i = []
  · have hx' : x = root i := by
      simp only [hL,linkLegs,chainYs,List.flatMap_nil,List.append_nil,List.mem_singleton] at hx; exact hx
    subst hx'
    exact W.copy_leg_names (W.coloured.vertex_mem_reps i ((M.mem_blackDarts i).mp hi).1) _ (W.root_mem hi)
  · refine W.port_in hi x ?_
    rw [portList_append]
    refine List.mem_append_left _ ?_
    rcases List.mem_append.mp hx with hx | hx
    · exact linkLegs_mem_portList _ _ _ hL x hx
    · exact (linkNodes_portList _ (root i) (stem i)).symm.subset (List.mem_append_right _ (List.mem_append_right _ hx))

/-- The ribbons of the fringe leaves of a black dart are ribbons of a written drawing. -/
theorem WrittenData.fringe_names (W : WrittenData T M m hostIn legs physical old root stem fringe) {i : ℕ}
    (hi : i ∈ M.blackDarts) : ∀ x ∈ (fringe i).flatMap leafRibbons, x ∈ m.2.1.map Prod.fst := by
  intro x hx
  obtain ⟨f,hf,hx⟩ := List.mem_flatMap.mp hx
  refine W.port_in hi x ?_
  rw [portList_append]
  refine List.mem_append_right _ ?_
  obtain ⟨v,hv,hp⟩ := List.mem_flatMap.mp (leafRibbons_ports T f x hx)
  exact List.mem_flatMap.mpr ⟨v,List.mem_flatMap.mpr ⟨f,hf,hv⟩,hp⟩

/-- The legs of the COPY node of the vertex of a black dart carry the strand of its shore. -/
theorem WrittenData.copy_leg_word (W : WrittenData T M m hostIn legs physical old root stem fringe) {i : ℕ}
    (hi : i ∈ M.blackDarts) : ∀ o ∈ legs (M.vertex i), macroWord m o = [(T.L.strand (M.shore i),false)] := by
  intro o ho
  have col := W.coloured
  have ilt := ((M.mem_blackDarts i).mp hi).1
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp ((W.copyLegs _ (col.vertex_mem_reps i ilt)).subset ho)
  obtain ⟨jB,vj⟩ := List.mem_filter.mp hj
  have vj' : M.vertex j = M.vertex i := by simpa using vj
  rw [(W.chains j jB).1 _ (head_mem_linkLegs _ _),shore_of_vertex col W.shored ((M.mem_blackDarts j).mp jB).1 ilt vj']

end Written

/-- The legs of the COPY nodes at the two endpoints of the bigon, read from the corners of the face: the corner of the
face, its bare corner, and the other legs. -/
theorem tag1_legsPerm (M : LiveMap) (legs : ℕ → List ℕ) (root : ℕ → ℕ) (d : ℕ)
    (hrx : rotateAt (root d) (legs (M.vertex d)) =
      root d :: (tag1OthersX M legs root d ++ [root (M.rotBefore (M.pair (M.face d)))]))
    (hry : rotateAt (root (M.face d)) (legs (M.vertex (M.face d))) =
      root (M.face d) :: root (M.rot (M.rot (M.face d))) :: tag1OthersY M legs root d) :
    (legs (M.vertex d)).Perm (root d :: root (M.rotBefore (M.pair (M.face d))) :: tag1OthersX M legs root d) ∧
    (legs (M.vertex (M.face d))).Perm
      (root (M.face d) :: root (M.rot (M.rot (M.face d))) :: tag1OthersY M legs root d) := by
  constructor
  · have p := (rotateAt_perm (root d) (legs (M.vertex d))).symm
    rw [hrx] at p
    exact p.trans (List.Perm.cons _ (List.perm_append_singleton _ _))
  · have p := (rotateAt_perm (root (M.face d)) (legs (M.vertex (M.face d)))).symm
    rw [hry] at p
    exact p

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- A list counted inside a list without repetition and a list without repetition outside it make a list without
repetition. -/
theorem nodup_inside_outside {A Y L : List ℕ} (nd : L.Nodup) (hA : ∀ x, A.count x ≤ L.count x) (ndY : Y.Nodup)
    (out : ∀ y ∈ Y, y ∉ L) : (A ++ Y).Nodup :=
  List.nodup_append.mpr ⟨nodup_of_count_le nd hA,ndY,fun a ha c hc e => by
    subst e; exact out a hc (List.count_pos_iff.mp (lt_of_lt_of_le (List.count_pos_iff.mpr ha) (hA a)))⟩

/-- A listing `A ++ (c :: (Le ++ Lay ++ R))` read with `c :: Le` first and `Lay` next: the block `A` moves before the
rest `R`. -/
theorem perm_bringFront {α : Type} [DecidableEq α] {N : List α} (A R Le Lay : List α) (c : α)
    (h : N.Perm (A ++ (c :: (Le ++ Lay ++ R)))) : N.Perm ((c :: Le) ++ (Lay ++ (A ++ R))) := by
  refine h.trans ?_
  rw [List.perm_iff_count]; intro v
  simp only [List.cons_append, List.count_append, List.count_cons]
  omega

/-- **The preparation of the endpoint `x`** (Section 14): the two halves `sideA` at the step `K` and `sideBX`
at the step `K + 2`, chained, for the COPY node read from the corner of the face `ra`, the bare corner `rb` last. -/
theorem sidesX_spec (m : Macro) (wf : m.WellFormed) (t : Bool) (ra rb : ℕ) (os : List ℕ) (La Lb : List StripLink)
    (Y : List MacroVertex) (base K e₀ : ℕ)
    (hn : m.2.2.Perm ((copyNode T.L (ra :: (os ++ [rb])) :: linkNodes (T.strip t) ra La) ++
      (linkNodes (T.strip t) rb Lb ++ Y)))
    (ndL₁ : (os ++ linkLegs ra La ++ chainYs La ++ linkLegs rb Lb).Nodup)
    (ndL₂ : (os ++ linkLegs ra La ++ linkLegs rb Lb ++ chainYs Lb).Nodup)
    (cwA : ChainWords (macroWord m) T.oldLetters T.letterPath (T.L.strand t) ra La)
    (cwB : ChainWords (macroWord m) T.oldLetters T.letterPath (T.L.strand t) rb Lb)
    (wO : ∀ o ∈ os, macroWord m o = [(T.L.strand t,false)])
    (fresh : ∀ e ∈ m.2.1.map Prod.fst, e < base ∨ ∃ k' j, k' < K ∧ e = sweepName base k' j)
    (empty : m.1.word e₀ = []) (helen : e₀ < m.1.length)
    (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W) :
    let rest := ((clearChain base (K+1) os.reverse 2).map (·.2.1)).reverse
    let m' := T.sideBX (T.sideA m t ra (os ++ [rb]) La base K e₀) t (linkEnd ra La) (sweepName base (K+1) 1) rest
      ((sweepName base (K+1) 0,sweepName base (K+1) 2,rb,false) :: Lb) base (K+2) e₀
    let n := sweepName base (K+2) (2 * rest.length + 1)
    let y₁ := sweepName base (K+2) (2 * rest.length)
    let y₂ := sweepName base (K+2) (2 * rest.length + 2)
    let oth := ((clearChain base (K+2) rest.reverse 0).map (·.2.1)).reverse
    macroDenote T.alphabet m = macroDenote T.alphabet m' ∧ m'.WellFormed ∧
    (∃ J, m'.2.2.Perm ([copyNode T.L (n :: (oth ++ [linkEnd rb Lb])),
      stripNode (T.strip t) (linkEnd ra La) y₁ y₂ n] ++ (Y ++ J))) ∧
    (∀ x ∈ m.2.1.map Prod.fst, x ∉ (linkLegs ra La).dropLast ++ sweepName base (K+1) 1 :: linkLegs rb Lb →
      x ∈ m'.2.1.map Prod.fst ∧ macroWord m' x = macroWord m x) ∧
    (∀ x ∈ m'.2.1.map Prod.fst, x < base ∨ ∃ k' j, k' < K + 3 ∧ x = sweepName base k' j) ∧
    (∀ x ∈ n :: linkEnd rb Lb :: linkEnd ra La :: oth, macroWord m' x = [(T.L.strand t,false)]) ∧
    macroWord m' y₂ = macroWord m' y₁ ∧
    (∀ a ∈ macroWord m' y₁, a.1 ∈ T.oldLetters) ∧ PathChain T.letterPath 1 (macroWord m' y₁) ∧
    (∀ x ∈ oth, ∃ j, x = sweepName base (K+2) j) ∧ (y₁ :: n :: y₂ :: oth).Nodup ∧
    m'.1.word e₀ = [] ∧ e₀ < m'.1.length ∧
    ∀ (R : RouteTyping), T.PhysicalOne R → TypedStep T R m m' := by
  intro rest m' n y₁ y₂ oth
  obtain ⟨v₅,wf₅,⟨J₅,n₅⟩,keep₅,fresh₅,cwLB,wleg₅,ndOut₅,-,emp₅,len₅⟩ :=
    T.sideAX_spec m wf t ra rb os La Lb Y base K e₀ hn ndL₁ ndL₂ cwA cwB wO fresh empty helen mates
  obtain ⟨v₆,wf₆,⟨J₆,n₆⟩,keep₆,fresh₆,words₆,wy₆,old₆,based₆,othJ,othNd,emp₆,len₆⟩ :=
    T.sideBX_spec _ wf₅ t (linkEnd ra La) (sweepName base (K+1) 1) rest
      ((sweepName base (K+1) 0,sweepName base (K+1) 2,rb,false) :: Lb) _ base (K+2) e₀ (List.cons_ne_nil _ _) n₅
      ndOut₅ cwLB wleg₅ fresh₅ emp₅ len₅ mates
  have nd : ((os ++ [rb]) ++ linkLegs ra La ++ chainYs La).Nodup := nodup_of_count_le ndL₁ fun x => by
    rw [linkLegs_eq_cons_tail rb Lb]
    simp only [List.count_append,List.count_cons,List.count_nil]
    omega
  refine ⟨v₅.trans v₆,wf₆,⟨J₅ ++ J₆,n₆.trans ?_⟩,fun x hx hR => ?_,fun x hx => (fresh₆ x hx).imp_right
    fun ⟨k',j,hk,h⟩ => ⟨k',j,by omega,h⟩,words₆,wy₆,old₆,based₆,othJ,othNd,emp₆,len₆,fun R P =>
      (T.sideA_typed R P m wf t ra (os ++ [rb]) La (linkNodes (T.strip t) rb Lb ++ Y) base K e₀ (by simp) hn nd cwA
        fresh empty helen).trans T
        (T.sideBX_typed R P _ wf₅ t (linkEnd ra La) (sweepName base (K+1) 1) rest
          ((sweepName base (K+1) 0,sweepName base (K+1) 2,rb,false) :: Lb) _ base (K+2) e₀ n₅ ndOut₅ cwLB fresh₅
          emp₅ len₅)⟩
  · simp only [List.append_assoc]; exact List.Perm.refl _
  · have k₅ := keep₅ x hx fun h => hR (List.mem_append_left _ h)
    have k₆ := keep₆ x k₅.1 fun h => hR (List.mem_append_right _ (by simpa [linkLegs] using List.dropLast_subset _ h))
    exact ⟨k₆.1,k₆.2.trans k₅.2⟩

/-- **The preparation of the endpoint `y`** (Section 14): the two halves `sideA` at the step `K` and `sideBY`
at the step `K + 2`, chained, for the COPY node read from the corner of the face `ra`, the bare corner `rb` second. -/
theorem sidesY_spec (m : Macro) (wf : m.WellFormed) (t : Bool) (ra rb : ℕ) (os : List ℕ) (La Lb : List StripLink)
    (Y : List MacroVertex) (base K e₀ : ℕ)
    (hn : m.2.2.Perm ((copyNode T.L (ra :: rb :: os) :: linkNodes (T.strip t) ra La) ++
      (linkNodes (T.strip t) rb Lb ++ Y)))
    (ndL₁ : (os ++ linkLegs ra La ++ chainYs La ++ linkLegs rb Lb).Nodup)
    (ndL₂ : (os ++ linkLegs ra La ++ linkLegs rb Lb ++ chainYs Lb).Nodup)
    (cwA : ChainWords (macroWord m) T.oldLetters T.letterPath (T.L.strand t) ra La)
    (cwB : ChainWords (macroWord m) T.oldLetters T.letterPath (T.L.strand t) rb Lb)
    (wO : ∀ o ∈ os, macroWord m o = [(T.L.strand t,false)])
    (fresh : ∀ e ∈ m.2.1.map Prod.fst, e < base ∨ ∃ k' j, k' < K ∧ e = sweepName base k' j)
    (empty : m.1.word e₀ = []) (helen : e₀ < m.1.length)
    (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W) :
    let rest := ((clearChain base (K+1) os.reverse 0).map (·.2.1)).reverse
    let f := sweepName base (K+1) (2 * os.length + 1)
    let LB := (sweepName base (K+1) (2 * os.length),sweepName base (K+1) (2 * os.length + 2),rb,false) :: Lb
    let m' := T.sideBY (T.sideA m t ra (rb :: os) La base K e₀) t (linkEnd ra La) f rest LB base (K+2) e₀
    let oth := ((clearChain base (K+2) rest.reverse 2).map (·.2.1)).reverse
    macroDenote T.alphabet m = macroDenote T.alphabet m' ∧ m'.WellFormed ∧
    (∃ J, m'.2.2.Perm ([copyNode T.L (sweepName base (K+2) 1 :: linkEnd rb Lb :: oth),
      stripNode (T.strip t) (linkEnd ra La) (sweepName base (K+2) 0) (sweepName base (K+2) 2)
        (sweepName base (K+2) 1)] ++ (Y ++ J))) ∧
    (∀ x ∈ m.2.1.map Prod.fst, x ∉ (linkLegs ra La).dropLast ++ f :: linkLegs rb Lb →
      x ∈ m'.2.1.map Prod.fst ∧ macroWord m' x = macroWord m x) ∧
    (∀ x ∈ m'.2.1.map Prod.fst, x < base ∨ ∃ k' j, k' < K + 3 ∧ x = sweepName base k' j) ∧
    (∀ x ∈ sweepName base (K+2) 1 :: linkEnd rb Lb :: linkEnd ra La :: oth,
      macroWord m' x = [(T.L.strand t,false)]) ∧
    macroWord m' (sweepName base (K+2) 2) = macroWord m' (sweepName base (K+2) 0) ∧
    (∀ a ∈ macroWord m' (sweepName base (K+2) 0), a.1 ∈ T.oldLetters) ∧
    PathChain T.letterPath 1 (macroWord m' (sweepName base (K+2) 0)) ∧
    (∀ x ∈ oth, ∃ j, 2 < j ∧ x = sweepName base (K+2) j) ∧ oth.Nodup ∧
    m'.1.word e₀ = [] ∧ e₀ < m'.1.length ∧
    ∀ (R : RouteTyping), T.PhysicalOne R → TypedStep T R m m' := by
  intro rest f LB m' oth
  obtain ⟨v₅,wf₅,⟨J₅,n₅⟩,keep₅,fresh₅,cwLB,wleg₅,ndOut₅,-,emp₅,len₅⟩ :=
    T.sideAY_spec m wf t ra rb os La Lb Y base K e₀ hn ndL₁ ndL₂ cwA cwB wO fresh empty helen mates
  obtain ⟨v₆,wf₆,⟨J₆,n₆⟩,keep₆,fresh₆,words₆,wy₆,old₆,based₆,othJ,othNd,emp₆,len₆⟩ :=
    T.sideBY_spec _ wf₅ t (linkEnd ra La) f rest LB _ base (K+2) e₀ (List.cons_ne_nil _ _) n₅ ndOut₅ cwLB wleg₅ fresh₅
      emp₅ len₅ mates
  have nd : ((rb :: os) ++ linkLegs ra La ++ chainYs La).Nodup := nodup_of_count_le ndL₁ fun x => by
    rw [linkLegs_eq_cons_tail rb Lb]
    simp only [List.cons_append,List.count_append,List.count_cons,List.count_nil]
    omega
  refine ⟨v₅.trans v₆,wf₆,⟨J₅ ++ J₆,n₆.trans ?_⟩,fun x hx hR => ?_,fun x hx => (fresh₆ x hx).imp_right
    fun ⟨k',j,hk,h⟩ => ⟨k',j,by omega,h⟩,words₆,wy₆,old₆,based₆,othJ,othNd,emp₆,len₆,fun R P =>
      (T.sideA_typed R P m wf t ra (rb :: os) La (linkNodes (T.strip t) rb Lb ++ Y) base K e₀ (List.cons_ne_nil _ _)
        hn nd cwA fresh empty helen).trans T
        (T.sideBY_typed R P _ wf₅ t (linkEnd ra La) f rest LB _ base (K+2) e₀ n₅ ndOut₅ cwLB fresh₅ emp₅ len₅)⟩
  · simp only [List.append_assoc]; exact List.Perm.refl _
  · have k₅ := keep₅ x hx fun h => hR (List.mem_append_left _ h)
    have k₆ := keep₆ x k₅.1 fun h =>
      hR (List.mem_append_right _ (by simpa [LB,linkLegs] using List.dropLast_subset _ h))
    exact ⟨k₆.1,k₆.2.trans k₅.2⟩

/-- The legs of a stem whose first leg is a leg of a COPY node of the drawing are ribbons of the drawing. -/
theorem stemLegs_mem (m : Macro) (wf : m.WellFormed) (t : Bool) (legsC : List ℕ) (rb : ℕ) (Lb : List StripLink)
    (hc : rb ∈ legsC)
    (hn : ∀ v ∈ copyNode T.L legsC :: linkNodes (T.strip t) rb Lb, v ∈ m.2.2) :
    ∀ x ∈ linkLegs rb Lb, x ∈ m.2.1.map Prod.fst := by
  intro x hx
  by_cases hL : Lb = []
  · subst hL
    simp only [linkLegs,List.mem_singleton] at hx
    rw [hx]
    exact wf.ports _ (hn _ List.mem_cons_self) (rb,false) (by simp [copyNode,hc])
  · obtain ⟨v,hv,hp⟩ := List.mem_flatMap.mp (linkLegs_mem_portList (T.strip t) rb Lb hL x hx)
    obtain ⟨p,hp',rfl⟩ := List.mem_map.mp hp
    exact wf.ports v (hn v (List.mem_cons_of_mem _ hv)) p hp'

set_option maxHeartbeats 800000 in
/-- **The wires of the preparation of the endpoint `x`** (Section 14): the new legs that the first clearing
puts on the other legs carry the strand letter, and the wires of each of the two clearings, their bundles included,
read one word of old letters based at the source one. -/
theorem sidesX_words (m : Macro) (wf : m.WellFormed) (t : Bool) (ra rb : ℕ) (os : List ℕ) (La Lb : List StripLink)
    (Y : List MacroVertex) (base K e₀ : ℕ)
    (hn : m.2.2.Perm ((copyNode T.L (ra :: (os ++ [rb])) :: linkNodes (T.strip t) ra La) ++
      (linkNodes (T.strip t) rb Lb ++ Y)))
    (ndL₁ : (os ++ linkLegs ra La ++ chainYs La ++ linkLegs rb Lb).Nodup)
    (ndL₂ : (os ++ linkLegs ra La ++ linkLegs rb Lb ++ chainYs Lb).Nodup)
    (cwA : ChainWords (macroWord m) T.oldLetters T.letterPath (T.L.strand t) ra La)
    (cwB : ChainWords (macroWord m) T.oldLetters T.letterPath (T.L.strand t) rb Lb)
    (wO : ∀ o ∈ os, macroWord m o = [(T.L.strand t,false)])
    (fresh : ∀ e ∈ m.2.1.map Prod.fst, e < base ∨ ∃ k' j, k' < K ∧ e = sweepName base k' j)
    (empty : m.1.word e₀ = []) (helen : e₀ < m.1.length)
    (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W) :
    let rest := ((clearChain base (K+1) os.reverse 2).map (·.2.1)).reverse
    let m' := T.sideBX (T.sideA m t ra (os ++ [rb]) La base K e₀) t (linkEnd ra La) (sweepName base (K+1) 1) rest
      ((sweepName base (K+1) 0,sweepName base (K+1) 2,rb,false) :: Lb) base (K+2) e₀
    (∀ x ∈ rest, x ∈ m'.2.1.map Prod.fst ∧ macroWord m' x = [(T.L.strand t,false)]) ∧
    (∀ y ∈ sweepName base (K+1) 0 :: (clearChain base (K+1) (os ++ [rb]).reverse 0).map (·.2.2),
      y ∈ m'.2.1.map Prod.fst ∧ macroWord m' y = macroWord m' (sweepName base (K+1) 0)) ∧
    (∀ a ∈ macroWord m' (sweepName base (K+1) 0), a.1 ∈ T.oldLetters) ∧
    PathChain T.letterPath 1 (macroWord m' (sweepName base (K+1) 0)) ∧
    (∀ y ∈ sweepName base (K+2) 0 :: (clearChain base (K+2) (linkEnd ra La :: rest).reverse 0).map (·.2.2),
      y ∈ m'.2.1.map Prod.fst ∧ macroWord m' y = macroWord m' (sweepName base (K+2) 0)) ∧
    (∀ a ∈ macroWord m' (sweepName base (K+2) 0), a.1 ∈ T.oldLetters) ∧
    PathChain T.letterPath 1 (macroWord m' (sweepName base (K+2) 0)) := by
  intro rest m'
  have nd : ((os ++ [rb]) ++ linkLegs ra La ++ chainYs La).Nodup := nodup_of_count_le ndL₁ fun x => by
    rw [linkLegs_eq_cons_tail rb Lb]
    simp only [List.count_append,List.count_cons,List.count_nil]
    omega
  have wO' : ∀ o ∈ os ++ [rb], macroWord m o = [(T.L.strand t,false)] := fun o ho => by
    rcases List.mem_append.mp ho with ho | ho
    · exact wO o ho
    · rw [List.mem_singleton.mp ho]; exact cwB.1 rb (by cases Lb <;> simp [linkLegs])
  obtain ⟨-,wf₂,⟨J,n₂⟩,-,-,-,wires,oldW,pathW,-,-,-⟩ := T.sideA_core m wf t ra (os ++ [rb]) La
    (linkNodes (T.strip t) rb Lb ++ Y) base K e₀ (by simp) hn nd cwA wO' fresh empty helen mates
  obtain ⟨-,-,⟨J₅,n₅⟩,-,fresh₅,cwLB,wleg₅,ndOut₅,-,emp₅,len₅⟩ :=
    T.sideAX_spec m wf t ra rb os La Lb Y base K e₀ hn ndL₁ ndL₂ cwA cwB wO fresh empty helen mates
  obtain ⟨-,-,-,keep₆,-,-,-,-,-,-,-,-,-⟩ := T.sideBX_spec _ wf₂ t (linkEnd ra La) (sweepName base (K+1) 1) rest
    ((sweepName base (K+1) 0,sweepName base (K+1) 2,rb,false) :: Lb) _ base (K+2) e₀ (List.cons_ne_nil _ _) n₅
    ndOut₅ cwLB wleg₅ fresh₅ emp₅ len₅ mates
  obtain ⟨wB,oB,pB⟩ := T.sideBX_words _ wf₂ t (linkEnd ra La) (sweepName base (K+1) 1) rest
    ((sweepName base (K+1) 0,sweepName base (K+1) 2,rb,false) :: Lb) _ base (K+2) e₀ (List.cons_ne_nil _ _) n₅
    ndOut₅ cwLB wleg₅ fresh₅ emp₅ len₅ mates
  -- the wires of the first clearing are no legs of the stem of `rb` it ends on
  have hcs : clearChain base (K+1) (os ++ [rb]).reverse 0 =
      (rb,sweepName base (K+1) 1,sweepName base (K+1) 2) :: clearChain base (K+1) os.reverse 2 := by
    simp [clearChain]
  have fresh' : ∀ e ∈ m.2.1.map Prod.fst, e < base ∨ ∃ k' j, k' < K + 1 ∧ e = sweepName base k' j := fun e he =>
    (fresh e he).imp_right fun ⟨k',j,hk,h⟩ => ⟨k',j,by omega,h⟩
  have newK := sweepName_not_mem m base (K+1) fresh'
  have legIn := T.stemLegs_mem m wf t (ra :: (os ++ [rb])) rb Lb (by simp) fun v hv => hn.symm.subset (by
    rcases List.mem_cons.mp hv with rfl | hv
    · exact List.mem_append_left _ List.mem_cons_self
    · exact List.mem_append_right _ (List.mem_append_left _ hv))
  obtain ⟨csNd,csJ⟩ := clearChain_fresh base (K+1) (os ++ [rb]).reverse 0
  have wireJ : ∀ y ∈ sweepName base (K+1) 0 :: (clearChain base (K+1) (os ++ [rb]).reverse 0).map (·.2.2),
      (∃ j, y = sweepName base (K+1) j) ∧ y ≠ sweepName base (K+1) 1 := by
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact ⟨⟨0,rfl⟩,fun h => by have := (sweepName_injective base h).2; omega⟩
    · obtain ⟨j,-,e⟩ := csJ y (List.mem_append_right _ hy)
      refine ⟨⟨j,e⟩,fun h => ?_⟩
      have m₁ : sweepName base (K+1) 1 ∈ (clearChain base (K+1) (os ++ [rb]).reverse 0).map (·.2.1) := by
        rw [hcs]; exact List.mem_cons_self
      exact List.disjoint_of_nodup_append csNd m₁ (by rw [← h]; exact hy)
  have notRem : ∀ y ∈ sweepName base (K+1) 0 :: (clearChain base (K+1) (os ++ [rb]).reverse 0).map (·.2.2),
      y ∉ (linkLegs (sweepName base (K+1) 1)
        ((sweepName base (K+1) 0,sweepName base (K+1) 2,rb,false) :: Lb)).dropLast := by
    intro y hy hr
    obtain ⟨⟨j,rfl⟩,ne⟩ := wireJ y hy
    have hr' := List.dropLast_subset _ hr
    simp only [linkLegs,List.mem_cons] at hr'
    rcases hr' with h | h
    · exact ne h
    · exact newK j (legIn _ h)
  have wIn : ∀ y ∈ sweepName base (K+1) 0 :: (clearChain base (K+1) (os ++ [rb]).reverse 0).map (·.2.2),
      y ∈ (T.sideA m t ra (os ++ [rb]) La base K e₀).2.1.map Prod.fst := by
    intro y hy
    obtain ⟨v,hv,hp⟩ := List.mem_flatMap.mp (stripChain_wire_mem (T.strip t) (sweepName base (K+1) 0) _
      (by rw [hcs]; exact List.cons_ne_nil _ _) y hy)
    obtain ⟨p,hp',rfl⟩ := List.mem_map.mp hp
    exact wf₂.ports v (n₂.symm.subset (List.mem_append_left _ (List.mem_cons_of_mem _ hv))) p hp'
  have kw : ∀ y ∈ sweepName base (K+1) 0 :: (clearChain base (K+1) (os ++ [rb]).reverse 0).map (·.2.2),
      macroWord m' y = macroWord (T.sideA m t ra (os ++ [rb]) La base K e₀) y :=
    fun y hy => (keep₆ y (wIn y hy) (notRem y hy)).2
  -- the new legs of the first clearing on the other legs
  have restOut : ∀ x ∈ rest, x ∉ (linkLegs (sweepName base (K+1) 1)
      ((sweepName base (K+1) 0,sweepName base (K+1) 2,rb,false) :: Lb)).dropLast := fun x hx hr =>
    List.disjoint_of_nodup_append ndOut₅ (List.mem_cons_of_mem _ hx)
      (List.mem_append_left _ (List.dropLast_subset _ hr))
  have restIn : ∀ x ∈ rest, x ∈ (T.sideA m t ra (os ++ [rb]) La base K e₀).2.1.map Prod.fst := fun x hx =>
    wf₂.ports _ (n₅.symm.subset (List.mem_append_left _ List.mem_cons_self)) (x,false)
      (List.mem_map_of_mem (List.mem_cons_of_mem _ (List.mem_append_left _ hx)))
  have s₀ : sweepName base (K+1) 0 ∈ sweepName base (K+1) 0 :: (clearChain base (K+1) (os ++ [rb]).reverse 0).map
      (·.2.2) := List.mem_cons_self
  refine ⟨fun x hx => ?_,fun y hy => ?_,?_,?_,wB,oB,pB⟩
  · exact ⟨(keep₆ x (restIn x hx) (restOut x hx)).1,
      (keep₆ x (restIn x hx) (restOut x hx)).2.trans (wleg₅ x (List.mem_cons_of_mem _ hx))⟩
  · exact ⟨(keep₆ y (wIn y hy) (notRem y hy)).1,by rw [kw y hy,kw _ s₀]; exact wires y hy⟩
  · rw [kw _ s₀]; exact oldW
  · rw [kw _ s₀]; exact pathW

set_option maxHeartbeats 800000 in
/-- **The wires of the preparation of the endpoint `y`** (Section 14): the new legs that the first clearing
puts on the other legs carry the strand letter, and the wires of each of the two clearings, their bundles included,
read one word of old letters based at the source one. -/
theorem sidesY_words (m : Macro) (wf : m.WellFormed) (t : Bool) (ra rb : ℕ) (os : List ℕ) (La Lb : List StripLink)
    (Y : List MacroVertex) (base K e₀ : ℕ)
    (hn : m.2.2.Perm ((copyNode T.L (ra :: rb :: os) :: linkNodes (T.strip t) ra La) ++
      (linkNodes (T.strip t) rb Lb ++ Y)))
    (ndL₁ : (os ++ linkLegs ra La ++ chainYs La ++ linkLegs rb Lb).Nodup)
    (ndL₂ : (os ++ linkLegs ra La ++ linkLegs rb Lb ++ chainYs Lb).Nodup)
    (cwA : ChainWords (macroWord m) T.oldLetters T.letterPath (T.L.strand t) ra La)
    (cwB : ChainWords (macroWord m) T.oldLetters T.letterPath (T.L.strand t) rb Lb)
    (wO : ∀ o ∈ os, macroWord m o = [(T.L.strand t,false)])
    (fresh : ∀ e ∈ m.2.1.map Prod.fst, e < base ∨ ∃ k' j, k' < K ∧ e = sweepName base k' j)
    (empty : m.1.word e₀ = []) (helen : e₀ < m.1.length)
    (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W) :
    let rest := ((clearChain base (K+1) os.reverse 0).map (·.2.1)).reverse
    let f := sweepName base (K+1) (2 * os.length + 1)
    let LB := (sweepName base (K+1) (2 * os.length),sweepName base (K+1) (2 * os.length + 2),rb,false) :: Lb
    let m' := T.sideBY (T.sideA m t ra (rb :: os) La base K e₀) t (linkEnd ra La) f rest LB base (K+2) e₀
    (∀ x ∈ rest, x ∈ m'.2.1.map Prod.fst ∧ macroWord m' x = [(T.L.strand t,false)]) ∧
    (∀ y ∈ sweepName base (K+1) 0 :: (clearChain base (K+1) (rb :: os).reverse 0).map (·.2.2),
      y ∈ m'.2.1.map Prod.fst ∧ macroWord m' y = macroWord m' (sweepName base (K+1) 0)) ∧
    (∀ a ∈ macroWord m' (sweepName base (K+1) 0), a.1 ∈ T.oldLetters) ∧
    PathChain T.letterPath 1 (macroWord m' (sweepName base (K+1) 0)) ∧
    (∀ y ∈ sweepName base (K+2) 0 :: (clearChain base (K+2) (rest ++ [linkEnd ra La]).reverse 0).map (·.2.2),
      y ∈ m'.2.1.map Prod.fst ∧ macroWord m' y = macroWord m' (sweepName base (K+2) 0)) ∧
    (∀ a ∈ macroWord m' (sweepName base (K+2) 0), a.1 ∈ T.oldLetters) ∧
    PathChain T.letterPath 1 (macroWord m' (sweepName base (K+2) 0)) := by
  intro rest f LB m'
  have nd : ((rb :: os) ++ linkLegs ra La ++ chainYs La).Nodup := nodup_of_count_le ndL₁ fun x => by
    rw [linkLegs_eq_cons_tail rb Lb]
    simp only [List.cons_append,List.count_append,List.count_cons,List.count_nil]
    omega
  have wO' : ∀ o ∈ rb :: os, macroWord m o = [(T.L.strand t,false)] := fun o ho => by
    rcases List.mem_cons.mp ho with rfl | ho
    · exact cwB.1 o (by cases Lb <;> simp [linkLegs])
    · exact wO o ho
  obtain ⟨-,wf₂,⟨J,n₂⟩,-,-,-,wires,oldW,pathW,-,-,-⟩ := T.sideA_core m wf t ra (rb :: os) La
    (linkNodes (T.strip t) rb Lb ++ Y) base K e₀ (List.cons_ne_nil _ _) hn nd cwA wO' fresh empty helen mates
  obtain ⟨-,-,⟨J₅,n₅⟩,-,fresh₅,cwLB,wleg₅,ndOut₅,-,emp₅,len₅⟩ :=
    T.sideAY_spec m wf t ra rb os La Lb Y base K e₀ hn ndL₁ ndL₂ cwA cwB wO fresh empty helen mates
  obtain ⟨-,-,-,keep₆,-,-,-,-,-,-,-,-,-⟩ := T.sideBY_spec _ wf₂ t (linkEnd ra La) f rest LB _ base (K+2) e₀
    (List.cons_ne_nil _ _) n₅ ndOut₅ cwLB wleg₅ fresh₅ emp₅ len₅ mates
  obtain ⟨wB,oB,pB⟩ := T.sideBY_words _ wf₂ t (linkEnd ra La) f rest LB _ base (K+2) e₀
    (List.cons_ne_nil _ _) n₅ ndOut₅ cwLB wleg₅ fresh₅ emp₅ len₅ mates
  -- the wires of the first clearing are no legs of the stem of `rb` it ends on
  have hcs : clearChain base (K+1) (rb :: os).reverse 0 =
      clearChain base (K+1) os.reverse 0 ++ [(rb,f,sweepName base (K+1) (2 * os.length + 2))] := by
    rw [List.reverse_cons,clearChain_append_single]; simp [f]
  have fresh' : ∀ e ∈ m.2.1.map Prod.fst, e < base ∨ ∃ k' j, k' < K + 1 ∧ e = sweepName base k' j := fun e he =>
    (fresh e he).imp_right fun ⟨k',j,hk,h⟩ => ⟨k',j,by omega,h⟩
  have newK := sweepName_not_mem m base (K+1) fresh'
  have legIn := T.stemLegs_mem m wf t (ra :: rb :: os) rb Lb (by simp) fun v hv => hn.symm.subset (by
    rcases List.mem_cons.mp hv with rfl | hv
    · exact List.mem_append_left _ List.mem_cons_self
    · exact List.mem_append_right _ (List.mem_append_left _ hv))
  obtain ⟨csNd,csJ⟩ := clearChain_fresh base (K+1) (rb :: os).reverse 0
  have wireJ : ∀ y ∈ sweepName base (K+1) 0 :: (clearChain base (K+1) (rb :: os).reverse 0).map (·.2.2),
      (∃ j, y = sweepName base (K+1) j) ∧ y ≠ f := by
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact ⟨⟨0,rfl⟩,fun h => by have := (sweepName_injective base h).2; omega⟩
    · obtain ⟨j,-,e⟩ := csJ y (List.mem_append_right _ hy)
      refine ⟨⟨j,e⟩,fun h => ?_⟩
      have m₁ : f ∈ (clearChain base (K+1) (rb :: os).reverse 0).map (·.2.1) := by rw [hcs]; simp
      exact List.disjoint_of_nodup_append csNd m₁ (by rw [← h]; exact hy)
  have notRem : ∀ y ∈ sweepName base (K+1) 0 :: (clearChain base (K+1) (rb :: os).reverse 0).map (·.2.2),
      y ∉ (linkLegs f LB).dropLast := by
    intro y hy hr
    obtain ⟨⟨j,rfl⟩,ne⟩ := wireJ y hy
    have hr' := List.dropLast_subset _ hr
    simp only [LB,linkLegs,List.mem_cons] at hr'
    rcases hr' with h | h
    · exact ne h
    · exact newK j (legIn _ h)
  have wIn : ∀ y ∈ sweepName base (K+1) 0 :: (clearChain base (K+1) (rb :: os).reverse 0).map (·.2.2),
      y ∈ (T.sideA m t ra (rb :: os) La base K e₀).2.1.map Prod.fst := by
    intro y hy
    obtain ⟨v,hv,hp⟩ := List.mem_flatMap.mp (stripChain_wire_mem (T.strip t) (sweepName base (K+1) 0) _
      (by rw [hcs]; simp) y hy)
    obtain ⟨p,hp',rfl⟩ := List.mem_map.mp hp
    exact wf₂.ports v (n₂.symm.subset (List.mem_append_left _ (List.mem_cons_of_mem _ hv))) p hp'
  have kw : ∀ y ∈ sweepName base (K+1) 0 :: (clearChain base (K+1) (rb :: os).reverse 0).map (·.2.2),
      macroWord m' y = macroWord (T.sideA m t ra (rb :: os) La base K e₀) y :=
    fun y hy => (keep₆ y (wIn y hy) (notRem y hy)).2
  -- the new legs of the first clearing on the other legs
  have restOut : ∀ x ∈ rest, x ∉ (linkLegs f LB).dropLast := fun x hx hr =>
    List.disjoint_of_nodup_append ndOut₅ (List.mem_cons_of_mem _ hx)
      (List.mem_append_left _ (List.dropLast_subset _ hr))
  have restIn : ∀ x ∈ rest, x ∈ (T.sideA m t ra (rb :: os) La base K e₀).2.1.map Prod.fst := fun x hx =>
    wf₂.ports _ (n₅.symm.subset (List.mem_append_left _ List.mem_cons_self)) (x,false)
      (List.mem_map_of_mem (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx)))
  have s₀ : sweepName base (K+1) 0 ∈ sweepName base (K+1) 0 :: (clearChain base (K+1) (rb :: os).reverse 0).map
      (·.2.2) := List.mem_cons_self
  refine ⟨fun x hx => ?_,fun y hy => ?_,?_,?_,wB,oB,pB⟩
  · exact ⟨(keep₆ x (restIn x hx) (restOut x hx)).1,
      (keep₆ x (restIn x hx) (restOut x hx)).2.trans (wleg₅ x (List.mem_cons_of_mem _ hx))⟩
  · exact ⟨(keep₆ y (wIn y hy) (notRem y hy)).1,by rw [kw y hy,kw _ s₀]; exact wires y hy⟩
  · rw [kw _ s₀]; exact oldW
  · rw [kw _ s₀]; exact pathW

end ReplayTable

end SymPlGH.Record.Direct
