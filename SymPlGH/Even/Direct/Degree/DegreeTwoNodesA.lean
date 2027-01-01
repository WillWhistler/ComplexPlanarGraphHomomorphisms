module

public import SymPlGH.Even.Direct.Degree.DegreeTwoWordsA
public import SymPlGH.Even.Direct.Degree.DegreeTwoNextCNodes

/-!
# The nodes of the drawing after the degree-two move of case A

See Section 14. The nodes written by each step of the move of case A follow
from the node layout before the step alone: the contraction of a stem removes its region and renames the other nodes
(`mergeRegion_nodes_perm`), the corner pass replaces the corner and the passed leaves by the bundled strip, the two
junctions, the shifted leaves and the corner (`passOpt_layout`), the clearing of a stem replaces its COPY node and
strips by the junctions, the moved chain and the new COPY node (`clearOpt_layout`). Composed along the writer, the
nodes of the new drawing are the renamed nodes outside the region, the junctions and shifted leaves of the pass, the
junctions and moved chains of the two clearings, the fused COPY node and the fused corner, all renamed by the
exchange of the two legs of the fusion (`tag0WriteASwept_nodes`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner

/-- Merging a region of a permutation `R ++ X` gives the renamed `X`, up to permutation. -/
alias mergeRegion_nodes_perm := SymPlGH.Record.Direct.Macro.mergeRegion_nodes

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- **The nodes after a corner pass** (Section 14). -/
theorem passOpt_layout (m : Macro) (s : Bool) (σ : ℕ → ℕ) (fs : List FringeLeaf) (rx : ℕ) (Lx : List StripLink)
    (a b h g B B' e₀ : ℕ) (X : List MacroVertex)
    (hn : m.2.2.Perm ((cornerNode (T.L.corner s) (linkEnd rx Lx) a h :: fs.flatMap (FringeLeaf.nodes T)) ++ X))
    (hb : fs = [] → b = h) :
    (T.passOpt m s σ fs (linkEnd rx Lx) a b h g B B' e₀).2.2.Perm
      (X ++ (T.passExtra m σ fs a h B B' e₀ ++ (T.passStrip s fs (linkEnd rx Lx) g B B' ++
        [cornerNode (T.L.corner s) (linkEnd rx (passLinks fs Lx g B B')) (passIn fs a h) b]))) := by
  by_cases hfs : fs = []
  · subst hfs
    have := hb rfl
    subst this
    simp only [passOpt,passExtra,passStrip,passLinks,passIn,↓reduceIte,List.nil_append,List.flatMap_nil,
      List.append_nil] at hn ⊢
    exact hn.trans List.perm_append_comm
  · simp only [passOpt,passExtra,passStrip,passLinks,passIn,hfs,↓reduceIte]
    unfold passStep
    refine (Macro.replaceRegion_nodes _ _ _ _ _ X hn).trans ?_
    rw [linkEnd_append_single]
    simp only [bundlePassNodes,Macro.crossAt,Macro.withCross,Macro.extendWords]
    rw [List.perm_iff_count]; intro v
    simp only [List.count_append,List.count_cons,List.count_nil,List.cons_append,List.nil_append]
    omega

/-- **The nodes after a clearing** (Section 14). -/
theorem clearOpt_layout (m : Macro) (s : Bool) (root : ℕ) (others : List ℕ) (links : List StripLink)
    (ts : List (ℕ × ℕ × ℕ)) (B B' e₀ : ℕ) (X : List MacroVertex)
    (hn : m.2.2.Perm ((copyNode T.L (root :: others) :: linkNodes (T.strip s) root links) ++ X))
    (tsO : ts.map (·.1) = others) (tsOut : chainOut B ts = B') :
    (T.clearOpt m s root links ts B B' e₀).2.2.Perm
      (X ++ (T.clearExtra m s links ts B B' e₀ ++ [copyNode T.L (linkEnd root links :: clearOthers links others ts)])) := by
  by_cases hl : links = []
  · subst hl
    simp only [clearOpt,clearExtra,clearOthers,↓reduceIte,List.nil_append,linkEnd,linkNodes,List.append_nil] at hn ⊢
    exact hn.trans List.perm_append_comm
  · subst tsO
    simp only [clearOpt,clearExtra,clearOthers,hl,↓reduceIte]
    unfold permCopy clearStep bundleChainStep
    -- the COPY node read from its last other leg
    have n₀ := Macro.replaceRegion_nodes m [copyNode T.L (root :: ts.map (·.1))]
      [copyNode T.L (root :: (ts.map (·.1)).reverse)] [] [] (linkNodes (T.strip s) root links ++ X)
      (hn.trans (by simp))
    set m₁ := m.replaceRegion [copyNode T.L (root :: ts.map (·.1))]
      [copyNode T.L (root :: (ts.map (·.1)).reverse)] [] [] with hm₁
    have h₁ : (m₁.withCross (chainCross links)).2.2.Perm
        (linkNodes (T.strip s) root links ++ (copyNode T.L (root :: (ts.map (·.1)).reverse) :: X)) := by
      refine (n₀ : (m₁.withCross (chainCross links)).2.2.Perm _).trans ?_
      rw [List.perm_iff_count]; intro v
      simp only [List.count_append,List.count_cons,List.count_nil]
      omega
    have n₁ := Macro.replaceRegion_nodes (m₁.withCross (chainCross links)) _
      [bundleNode e₀ (m₁.crossAt (chainCross links)) B' (chainCross links),
        stripNode (T.strip s) root B B' (linkEnd root links),
        unbundleNode e₀ (m₁.crossAt (chainCross links)) B (chainPartner links) (chainCross links)]
      ((linkLegs root links).tail.dropLast) [(B,m₁.crossAt (chainCross links)),(B',m₁.crossAt (chainCross links))]
      (copyNode T.L (root :: (ts.map (·.1)).reverse) :: X) h₁
    have hout : chainOut B (revChain ts) = B' := by rw [chainOut_of_outs B _ _ (revChain_out ts)]; exact tsOut
    have h₂ := n₁.trans (show ((copyNode T.L (root :: (ts.map (·.1)).reverse) :: X) ++
        [bundleNode e₀ (m₁.crossAt (chainCross links)) B' (chainCross links),
          stripNode (T.strip s) root B B' (linkEnd root links),
          unbundleNode e₀ (m₁.crossAt (chainCross links)) B (chainPartner links) (chainCross links)]).Perm
        ([copyNode T.L (root :: (revChain ts).map (·.1)),
          stripNode (T.strip s) root B (chainOut B (revChain ts)) (linkEnd root links)] ++
          (X ++ [bundleNode e₀ (m₁.crossAt (chainCross links)) B' (chainCross links),
            unbundleNode e₀ (m₁.crossAt (chainCross links)) B (chainPartner links) (chainCross links)])) by
      rw [revChain_fst,hout,List.perm_iff_count]; intro v
      simp only [List.count_append,List.count_cons,List.count_nil,List.cons_append,List.nil_append]
      omega)
    refine (Macro.replaceRegion_nodes _ [copyNode T.L (linkEnd root links :: (ts.map (·.2.1)).reverse)]
      [copyNode T.L (linkEnd root links :: ts.map (·.2.1))] [] []
      ((X ++ [bundleNode e₀ (m₁.crossAt (chainCross links)) B' (chainCross links),
            unbundleNode e₀ (m₁.crossAt (chainCross links)) B (chainPartner links) (chainCross links)]) ++
        stripChain (T.strip s) B (revChain ts)) ?_).trans ?_
    · refine (Macro.replaceRegion_nodes _ _ _ _ _ _ h₂).trans ?_
      rw [revChain_new, List.perm_iff_count]; intro v
      simp only [List.count_append,List.count_cons,List.count_nil,List.cons_append,List.nil_append]
      omega
    have cross₁ : m₁.crossAt (chainCross links) = m.crossAt (chainCross links) := by
      unfold Macro.crossAt Macro.address; rw [show m₁.2.1 = m.2.1 by simp [hm₁, Macro.replaceRegion]]; rfl
    rw [cross₁, List.perm_iff_count]; intro v
    simp only [List.count_append,List.count_cons,List.count_nil,List.cons_append,List.nil_append]
    omega

/-- The drawing of case A after the contraction of the stem of `z`. -/
def tag0ZA (M : LiveMap) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ) (root : ℕ → ℕ) (stem : ℕ → List StripLink) (d : ℕ)
    (m : Macro) : Macro :=
  let dz := M.degreeTwoBlack d
  let dx := M.pair (M.rot dz)
  let dx' := M.face dz
  ((m.extendWords [.empty]).replaceRegion [copyNode T.L (legs (M.vertex dx))]
      [copyNode T.L (root dx :: (rotateAt (root dx) (legs (M.vertex dx))).tail)] [] [] |>.replaceRegion
    [copyNode T.L (legs (M.vertex dx'))] [copyNode T.L (root dx' :: (rotateAt (root dx') (legs (M.vertex dx'))).tail)] [] []).mergeRegion
    (T.stemRegion (!M.shore dx) (root dz) (hostIn dz) (hostName (M.name dz)) (stem dz))
    (linkLegs (root dz) (stem dz)) (stemPairs (hostIn dz) (hostName (M.name dz)) (stem dz))

/-- The drawing of case A after the clearing of the stem of `x`. -/
def tag0ClearXA (M : LiveMap) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ) (root : ℕ → ℕ) (stem : ℕ → List StripLink)
    (fringe : ℕ → List FringeLeaf) (d b : ℕ) (m : Macro) : Macro :=
  let dx := M.pair (M.rot (M.degreeTwoBlack d))
  T.clearOpt (T.tag0PassA M hostIn legs root stem fringe d b m) (M.shore dx) (root dx)
    (passLinks (tag0PathA M hostIn stem fringe d) (stem dx) (sweepName b 0 0) (sweepName b 0 1) (sweepName b 0 2))
    (clearChain b 2 ((rotateAt (root dx) (legs (M.vertex dx))).tail) 0) (sweepName b 2 0)
    (chainOut (sweepName b 2 0) (clearChain b 2 ((rotateAt (root dx) (legs (M.vertex dx))).tail) 0)) m.1.length

/-- The nodes of a written state outside the region of the move of case A: the fringe leaves of `dx'` and the
corners, COPY nodes, stems and fringe leaves away from the three darts, and the old nodes. -/
def tag0RestA (M : LiveMap) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ) (root : ℕ → ℕ) (stem : ℕ → List StripLink)
    (fringe : ℕ → List FringeLeaf) (old : List MacroVertex) (d : ℕ) : List MacroVertex :=
  let dz := M.degreeTwoBlack d
  let dx := M.pair (M.rot dz)
  let dx' := M.face dz
  (fringe dx').flatMap (FringeLeaf.nodes T) ++
    ((M.blackDarts.filter fun i => decide (i ∉ [dz,dx,dx'])).map (M.cornerOf T.L hostIn) ++
      (M.vertexReps.filter fun v => decide (v ∉ [M.vertex dz,M.vertex dx,M.vertex dx'])).map
        (fun v => copyNode T.L (legs v)) ++
      (M.blackDarts.filter fun i => decide (i ∉ [dz,dx,dx'])).flatMap (fun i =>
        linkNodes (T.strip (M.shore i)) (root i) (stem i) ++ (fringe i).flatMap (FringeLeaf.nodes T)) ++ old)

/-- The leg of the corner of `x` after the pass. -/
def tag0LegA (M : LiveMap) (hostIn : ℕ → ℕ) (root : ℕ → ℕ) (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf)
    (d b : ℕ) : ℕ :=
  linkEnd (root (M.pair (M.rot (M.degreeTwoBlack d))))
    (passLinks (tag0PathA M hostIn stem fringe d) (stem (M.pair (M.rot (M.degreeTwoBlack d)))) (sweepName b 0 0)
      (sweepName b 0 1) (sweepName b 0 2))

/-- **The nodes of the drawing after the move of case A**: the renamed nodes outside the region, the junctions and
shifted leaves of the pass, the junctions and moved chains of the two clearings, the fused COPY node and the fused
corner, all renamed by the exchange of the leg of the fused corner with the leg of `x'`. -/
def tag0NodesA (M : LiveMap) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ) (root : ℕ → ℕ) (stem : ℕ → List StripLink)
    (fringe : ℕ → List FringeLeaf) (old : List MacroVertex) (d b : ℕ) (m : Macro) : List MacroVertex :=
  let dz := M.degreeTwoBlack d
  let dx := M.pair (M.rot dz)
  let dx' := M.face dz
  let fs := tag0PathA M hostIn stem fringe d
  let Lx₁ := passLinks fs (stem dx) (sweepName b 0 0) (sweepName b 0 1) (sweepName b 0 2)
  let tx := clearChain b 2 ((rotateAt (root dx) (legs (M.vertex dx))).tail) 0
  let tx' := clearChain b 3 ((rotateAt (root dx') (legs (M.vertex dx'))).tail) 0
  let ℓA := tag0LegA M hostIn root stem fringe d b
  ((T.tag0RestA M hostIn legs root stem fringe old d).map
      (renameNode (mergeRename (stemPairs (hostIn dz) (hostName (M.name dz)) (stem dz)))) ++
    T.passExtra (T.tag0ZA M hostIn legs root stem d m) (tag0Rename M hostIn stem fringe d b) fs (hostIn dx)
      (hostName (M.name dx)) (sweepName b 0 1) (sweepName b 0 2) m.1.length ++
    T.clearExtra (T.tag0PassA M hostIn legs root stem fringe d b m) (M.shore dx) Lx₁ tx (sweepName b 2 0)
      (chainOut (sweepName b 2 0) tx) m.1.length ++
    T.clearExtra (T.tag0ClearXA M hostIn legs root stem fringe d b m) (M.shore dx) (stem dx') tx' (sweepName b 3 0)
      (chainOut (sweepName b 3 0) tx') m.1.length ++
    [copyNode T.L (ℓA :: (clearOthers (stem dx') ((rotateAt (root dx') (legs (M.vertex dx'))).tail) tx' ++
        clearOthers Lx₁ ((rotateAt (root dx) (legs (M.vertex dx))).tail) tx)),
      cornerNode (T.L.corner (M.shore dx)) ℓA (passIn fs (hostIn dx) (hostName (M.name dx))) (hostName (M.name dx'))]).map
    (renameNode (Equiv.swap ℓA (linkEnd (root dx') (stem dx'))))

/-- **The node layout after the move of case A** (Section 14). -/
theorem tag0WriteASwept_nodes (M : LiveMap) (m : Macro) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ)
    (physical old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf)
    (W : WrittenData T M m hostIn legs physical old root stem fringe) (d : ℕ) (z : M.DegreeTwoAt d) (b : ℕ) :
    (T.tag0WriteASwept M hostIn legs root stem fringe d b m).2.2.Perm
      (T.tag0NodesA M hostIn legs root stem fringe old d b m) := by
  have col := W.coloured
  obtain ⟨-,-,-,-,-,-,sFixed,-,-,-,-⟩ := degreeTwo_separation T M m W.wf hostIn legs physical old
    root stem fringe W.coloured W.nodes W.phys W.ends W.copyLegs W.paths W.shored W.stemOld W.stemYs W.stemsApart
    W.leafOlds d z
  obtain ⟨shZ,shX',-⟩ := z.shores col W.shored
  have D := tagB_darts col z
  dsimp only at D
  obtain ⟨dzB,dxB,dx'B,vzx,vzx',vxx',facedx,-,-,rr,-,-⟩ := D
  have pathEq := tag0PathA_eq T M m hostIn legs physical old root stem fringe W d z
  set dz := M.degreeTwoBlack d with hdz
  set dx := M.pair (M.rot dz) with hdx
  set dx' := M.face dz with hdx'
  set s := M.shore dx with hs
  set Ox := (rotateAt (root dx) (legs (M.vertex dx))).tail with hOx
  set Ox' := (rotateAt (root dx') (legs (M.vertex dx'))).tail with hOx'
  set fs := tag0PathA M hostIn stem fringe d with hfs
  set ρz := mergeRename (stemPairs (hostIn dz) (hostName (M.name dz)) (stem dz)) with hρz
  set g := sweepName b 0 0
  set B := sweepName b 0 1
  set B' := sweepName b 0 2
  set Lx₁ := passLinks fs (stem dx) g B B' with hLx₁
  set tx := clearChain b 2 Ox 0 with htx
  set tx' := clearChain b 3 Ox' 0 with htx'
  have dzx : dz ≠ dx := fun e => vzx (congrArg M.vertex e)
  have dzx' : dz ≠ dx' := fun e => vzx' (congrArg M.vertex e)
  have dxx' : dx ≠ dx' := fun e => vxx' (congrArg M.vertex e)
  have darts : [dz,dx,dx'].Nodup := by simp [dzx,dzx',dxx']
  have inV : ∀ v ∈ [M.vertex dz,M.vertex dx,M.vertex dx'], v ∈ M.vertexReps := by
    intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl
    · exact col.vertex_mem_reps _ ((M.mem_blackDarts _).mp dzB).1
    · exact col.vertex_mem_reps _ ((M.mem_blackDarts _).mp dxB).1
    · exact col.vertex_mem_reps _ ((M.mem_blackDarts _).mp dx'B).1
  have inB : ∀ i ∈ [dz,dx,dx'], i ∈ M.blackDarts := by
    intro i hi
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
    rcases hi with rfl | rfl | rfl <;> assumption
  have vertsNd : [M.vertex dz,M.vertex dx,M.vertex dx'].Nodup := by
    simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,List.nodup_nil,and_true,
      not_false_eq_true]
    exact ⟨⟨vzx,vzx'⟩,vxx'⟩
  -- the layout of the state
  have layout := degreeTwo_nodes T M (m.extendWords [.empty]).2.2 hostIn legs physical old root stem fringe W.nodes
    W.phys dz dx dx' (M.vertex dz) (M.vertex dx) (M.vertex dx') darts inB vertsNd inV
  dsimp only at layout
  set Sf := fun i => linkNodes (T.strip (M.shore i)) (root i) (stem i) with hSf
  set Ff := fun i => (fringe i).flatMap (FringeLeaf.nodes T) with hFf
  set Rest := T.tag0RestA M hostIn legs root stem fringe old d with hRest
  have RestEq : Rest = Ff dx' ++ ((M.blackDarts.filter fun i => decide (i ∉ [dz,dx,dx'])).map (M.cornerOf T.L hostIn) ++
      (M.vertexReps.filter fun v => decide (v ∉ [M.vertex dz,M.vertex dx,M.vertex dx'])).map
        (fun v => copyNode T.L (legs v)) ++
      (M.blackDarts.filter fun i => decide (i ∉ [dz,dx,dx'])).flatMap (fun i => Sf i ++ Ff i) ++ old) := rfl
  have rootIn : ∀ i ∈ [dx,dx'], root i ∈ legs (M.vertex i) := by
    intro i hi
    have iB : i ∈ M.blackDarts := inB i (by simp only [List.mem_cons] at hi ⊢; tauto)
    have p := W.copyLegs (M.vertex i) (col.vertex_mem_reps i ((M.mem_blackDarts i).mp iB).1)
    exact p.symm.subset (List.mem_map_of_mem (List.mem_filter.mpr ⟨iB,by simp⟩))

  have legsZ := legs_degreeTwo M legs root col W.copyLegs dz dzB rr
  have eZ : copyNode T.L (legs (M.vertex dz)) :: (Sf dz ++ [M.cornerOf T.L hostIn dz]) =
      T.stemRegion (!s) (root dz) (hostIn dz) (hostName (M.name dz)) (stem dz) := by
    simp only [stemRegion,hSf,legsZ,LiveMap.cornerOf,LiveMap.cornerLabel_eq,shZ,W.ends dz dzB]
  have hn₁ : (m.extendWords [.empty]).2.2.Perm ([copyNode T.L (legs (M.vertex dx))] ++
      ((copyNode T.L (legs (M.vertex dz)) :: (Sf dz ++ [M.cornerOf T.L hostIn dz])) ++
        ((M.cornerOf T.L hostIn dx :: (Ff dx ++ Ff dz)) ++ (Sf dx ++ ((copyNode T.L (legs (M.vertex dx')) :: Sf dx') ++
          ([M.cornerOf T.L hostIn dx'] ++ Rest)))))) := by
    refine layout.trans ?_
    rw [RestEq]
    simp only [hSf,hFf]
    rw [List.perm_iff_count]; intro v
    simp only [List.count_append,List.count_cons,List.count_nil,List.cons_append,List.nil_append]
    omega
  have n₁ := Macro.replaceRegion_nodes (m.extendWords [.empty]) [copyNode T.L (legs (M.vertex dx))]
    [copyNode T.L (root dx :: Ox)] [] [] _ hn₁
  set m₁a := (m.extendWords [.empty]).replaceRegion [copyNode T.L (legs (M.vertex dx))] [copyNode T.L (root dx :: Ox)] [] []
    with hm₁a
  have hn₂ : m₁a.2.2.Perm ([copyNode T.L (legs (M.vertex dx'))] ++
      ((copyNode T.L (legs (M.vertex dz)) :: (Sf dz ++ [M.cornerOf T.L hostIn dz])) ++
        ((M.cornerOf T.L hostIn dx :: (Ff dx ++ Ff dz)) ++ ((copyNode T.L (root dx :: Ox) :: Sf dx) ++ (Sf dx' ++
          ([M.cornerOf T.L hostIn dx'] ++ Rest)))))) := by
    refine n₁.trans ?_
    rw [List.perm_iff_count]; intro v
    simp only [List.count_append,List.count_cons,List.count_nil,List.cons_append,List.nil_append]
    omega
  have n₂ := Macro.replaceRegion_nodes m₁a [copyNode T.L (legs (M.vertex dx'))] [copyNode T.L (root dx' :: Ox')] [] [] _ hn₂
  set m₁ := m₁a.replaceRegion [copyNode T.L (legs (M.vertex dx'))] [copyNode T.L (root dx' :: Ox')] [] [] with hm₁
  have hn₃ : m₁.2.2.Perm (T.stemRegion (!s) (root dz) (hostIn dz) (hostName (M.name dz)) (stem dz) ++
      ((M.cornerOf T.L hostIn dx :: (fringe dx ++ fringe dz).flatMap (FringeLeaf.nodes T)) ++
        ((copyNode T.L (root dx :: Ox) :: Sf dx) ++ ((copyNode T.L (root dx' :: Ox') :: Sf dx') ++
          ([M.cornerOf T.L hostIn dx'] ++ Rest))))) := by
    rw [← eZ,List.flatMap_append]
    refine n₂.trans ?_
    rw [List.perm_iff_count]; intro v
    simp only [hFf,List.count_append,List.count_cons,List.count_nil,List.cons_append,List.nil_append]
    omega
  -- the contraction of `z`
  have nz := mergeRegion_nodes_perm m₁ _ (linkLegs (root dz) (stem dz)) (stemPairs (hostIn dz) (hostName (M.name dz)) (stem dz))
    _ hn₃
  set mz := T.tag0ZA M hostIn legs root stem d m with hmz
  have mzEq : mz = m₁.mergeRegion (T.stemRegion (!s) (root dz) (hostIn dz) (hostName (M.name dz)) (stem dz))
      (linkLegs (root dz) (stem dz)) (stemPairs (hostIn dz) (hostName (M.name dz)) (stem dz)) := rfl
  rw [← mzEq] at nz
  have fixP : ∀ e ∈ hostIn dx :: hostName (M.name dx) :: (fringe dx ++ fringe dz).flatMap leafRibbons ++
      (Ox ++ (linkLegs (root dx) (stem dx) ++ chainYs (stem dx))) ++
      (Ox' ++ (linkLegs (root dx') (stem dx') ++ chainYs (stem dx'))) ++ [hostName (M.name dx')], ρz e = e :=
    fun e he => mergeRename_off_snd _ e (sFixed e he).2
  have fixA : ∀ e ∈ hostIn dx :: hostName (M.name dx) :: (fringe dx ++ fringe dz).flatMap leafRibbons, ρz e = e :=
    fun e he => fixP e (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ he)))
  have fixB : ∀ e ∈ Ox ++ (linkLegs (root dx) (stem dx) ++ chainYs (stem dx)), ρz e = e :=
    fun e he => fixP e (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ he)))
  have fixC : ∀ e ∈ Ox' ++ (linkLegs (root dx') (stem dx') ++ chainYs (stem dx')), ρz e = e :=
    fun e he => fixP e (List.mem_append_left _ (List.mem_append_right _ he))
  have fixH : ρz (hostName (M.name dx')) = hostName (M.name dx') :=
    fixP _ (List.mem_append_right _ (List.mem_singleton.mpr rfl))
  have chainFix : ∀ (r : ℕ) (L : List StripLink) (O : List ℕ),
      (∀ e, e ∈ O ∨ e ∈ linkLegs r L ∨ e ∈ chainYs L → ρz e = e) →
      (copyNode T.L (r :: O) :: linkNodes (T.strip s) r L).map (renameNode ρz) =
        copyNode T.L (r :: O) :: linkNodes (T.strip s) r L := by
    intro r L O h
    refine map_renameNode_eq_self _ _ fun x hx => h x ?_
    simp only [portList_cons,copyNode,List.map_map,List.mem_append,List.mem_map,Function.comp_def] at hx
    rcases hx with ⟨y,hy,rfl⟩ | hx
    · rcases List.mem_cons.mp hy with rfl | hy
      · exact Or.inr (Or.inl (head_mem_linkLegs _ _))
      · exact Or.inl hy
    · have := (linkNodes_portList (T.strip s) r L).subset hx
      rcases List.mem_append.mp this with h' | h'
      · exact Or.inr (Or.inl (List.dropLast_subset _ h'))
      · rcases List.mem_append.mp h' with h' | h'
        · exact Or.inr (Or.inl (List.mem_of_mem_tail h'))
        · exact Or.inr (Or.inr h')
  have eSx : Sf dx = linkNodes (T.strip s) (root dx) (stem dx) := rfl
  have eSx' : Sf dx' = linkNodes (T.strip s) (root dx') (stem dx') := by simp only [hSf,shX']
  have cX : renameNode ρz (M.cornerOf T.L hostIn dx) =
      cornerNode (T.L.corner s) (linkEnd (root dx) (stem dx)) (hostIn dx) (hostName (M.name dx)) := by
    have e₁ : ρz (legName (M.name dx)) = legName (M.name dx) := fixB _ (List.mem_append_right _ (List.mem_append_left _
      (by rw [← W.ends dx dxB]; exact linkEnd_mem _ _)))
    have e₂ : ρz (hostIn dx) = hostIn dx := fixA _ List.mem_cons_self
    have e₃ : ρz (hostName (M.name dx)) = hostName (M.name dx) := fixA _ (List.mem_cons_of_mem _ List.mem_cons_self)
    simp only [LiveMap.cornerOf,LiveMap.cornerLabel_eq,renameNode_cornerNode,e₁,e₂,e₃,W.ends dx dxB]
    rfl
  have cX' : renameNode ρz (M.cornerOf T.L hostIn dx') =
      cornerNode (T.L.corner s) (linkEnd (root dx') (stem dx')) (ρz (hostIn dx')) (hostName (M.name dx')) := by
    have e₁ : ρz (legName (M.name dx')) = legName (M.name dx') := fixC _ (List.mem_append_right _ (List.mem_append_left _
      (by rw [← W.ends dx' dx'B]; exact linkEnd_mem _ _)))
    have e₃ : ρz (hostName (M.name dx')) = hostName (M.name dx') := fixH
    simp only [LiveMap.cornerOf,LiveMap.cornerLabel_eq,renameNode_cornerNode,e₁,e₃,W.ends dx' dx'B,shX']
  have fsNodes : ((fringe dx ++ fringe dz).flatMap (FringeLeaf.nodes T)).map (renameNode ρz) =
      fs.flatMap (FringeLeaf.nodes T) := by
    rw [pathEq,List.map_flatMap,List.flatMap_map]
    refine List.flatMap_congr fun f hf => ?_
    rw [fringeNodes_renameAll,FringeLeaf.renameAll_eq_hostIn ρz f fun x hx => fixA x
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨f,hf,hx⟩)))]
  have cpX := chainFix (root dx) (stem dx) Ox fun e he => fixB e (by
    rcases he with h | h | h
    · exact List.mem_append_left _ h
    · exact List.mem_append_right _ (List.mem_append_left _ h)
    · exact List.mem_append_right _ (List.mem_append_right _ h))
  have cpX' := chainFix (root dx') (stem dx') Ox' fun e he => fixC e (by
    rcases he with h | h | h
    · exact List.mem_append_left _ h
    · exact List.mem_append_right _ (List.mem_append_left _ h)
    · exact List.mem_append_right _ (List.mem_append_right _ h))
  rw [← eSx] at cpX
  rw [← eSx'] at cpX'
  simp only [List.map_cons,List.cons.injEq] at cpX cpX'
  have hnz : mz.2.2.Perm ((cornerNode (T.L.corner s) (linkEnd (root dx) (stem dx)) (hostIn dx) (hostName (M.name dx)) ::
      fs.flatMap (FringeLeaf.nodes T)) ++ (((copyNode T.L (root dx :: Ox) :: Sf dx) ++
        ((copyNode T.L (root dx' :: Ox') :: Sf dx') ++
          ([cornerNode (T.L.corner s) (linkEnd (root dx') (stem dx')) (ρz (hostIn dx')) (hostName (M.name dx'))] ++
            Rest.map (renameNode ρz)))))) := by
    rw [← hρz] at nz
    refine nz.trans (List.Perm.of_eq ?_)
    simp only [List.map_append,List.map_cons,List.map_nil,cX,cX',fsNodes,cpX.1,cpX.2,cpX'.1,cpX'.2,List.cons_append,
      List.nil_append]
  have hb : fs = [] → ρz (hostIn dx') = hostName (M.name dx) := by
    intro hfs
    have hfx : fringe dx = [] := by
      have := congrArg List.length hfs; simp [hfs,tag0PathA] at this ⊢
      exact (List.append_eq_nil_iff.mp hfs).1
    have hfz : fringe dz = [] := by
      have := (List.append_eq_nil_iff.mp hfs).2; simpa using this
    have p₁ := W.paths dx dxB
    have p₂ := W.paths dz dzB
    rw [hfx,facedx] at p₁
    rw [hfz] at p₂
    simp only [HostPath] at p₁ p₂
    rw [p₂]
    have hz : mergeRename (stemPairs (hostIn dz) (hostName (M.name dz)) (stem dz)) (hostName (M.name dz)) =
        hostIn dz := mergeRename_head _ _ _
    exact hz.trans p₁
  have nP := T.passOpt_layout mz s (tag0Rename M hostIn stem fringe d b) fs (root dx) (stem dx) (hostIn dx) (ρz (hostIn dx'))
    (hostName (M.name dx)) g B B' m.1.length _ hnz hb
  rw [← hLx₁] at nP
  set mP := T.tag0PassA M hostIn legs root stem fringe d b m with hmP
  have mPeq : mP = T.passOpt mz s (tag0Rename M hostIn stem fringe d b) fs (linkEnd (root dx) (stem dx)) (hostIn dx)
      (ρz (hostIn dx')) (hostName (M.name dx)) g B B' m.1.length := rfl
  rw [← mPeq] at nP
  have hP : mP.2.2.Perm ((copyNode T.L (root dx :: Ox) :: linkNodes (T.strip s) (root dx) Lx₁) ++
      ((copyNode T.L (root dx' :: Ox') :: Sf dx') ++
        ([cornerNode (T.L.corner s) (linkEnd (root dx') (stem dx')) (ρz (hostIn dx')) (hostName (M.name dx'))] ++
          (Rest.map (renameNode ρz) ++
            (T.passExtra mz (tag0Rename M hostIn stem fringe d b) fs (hostIn dx) (hostName (M.name dx)) B B' m.1.length ++
              [cornerNode (T.L.corner s) (linkEnd (root dx) Lx₁) (passIn fs (hostIn dx) (hostName (M.name dx)))
                (ρz (hostIn dx'))]))))) := by
    refine nP.trans ?_
    rw [hLx₁,linkNodes_passLinks,← eSx]
    rw [List.perm_iff_count]; intro v
    simp only [List.count_append,List.count_cons,List.count_nil,List.cons_append,List.nil_append]
    omega
  have nX := T.clearOpt_layout mP s (root dx) Ox Lx₁ tx (sweepName b 2 0) (chainOut (sweepName b 2 0) tx) m.1.length _
    hP (clearChain_fst b 2 Ox 0) rfl
  set m₂ := T.tag0ClearXA M hostIn legs root stem fringe d b m with hm₂
  have m₂eq : m₂ = T.clearOpt mP s (root dx) Lx₁ tx (sweepName b 2 0) (chainOut (sweepName b 2 0) tx) m.1.length := rfl
  rw [← m₂eq] at nX
  have h₂ : m₂.2.2.Perm ((copyNode T.L (root dx' :: Ox') :: linkNodes (T.strip s) (root dx') (stem dx')) ++
      ([cornerNode (T.L.corner s) (linkEnd (root dx') (stem dx')) (ρz (hostIn dx')) (hostName (M.name dx'))] ++
        (Rest.map (renameNode ρz) ++
          (T.passExtra mz (tag0Rename M hostIn stem fringe d b) fs (hostIn dx) (hostName (M.name dx)) B B' m.1.length ++
            ([cornerNode (T.L.corner s) (linkEnd (root dx) Lx₁) (passIn fs (hostIn dx) (hostName (M.name dx)))
                (ρz (hostIn dx'))] ++
              (T.clearExtra mP s Lx₁ tx (sweepName b 2 0) (chainOut (sweepName b 2 0) tx) m.1.length ++
                [copyNode T.L (linkEnd (root dx) Lx₁ :: clearOthers Lx₁ Ox tx)])))))) := by
    refine nX.trans ?_
    rw [← eSx']
    rw [List.perm_iff_count]; intro v
    simp only [List.count_append,List.count_cons,List.count_nil,List.cons_append,List.nil_append]
    omega
  have nX' := T.clearOpt_layout m₂ s (root dx') Ox' (stem dx') tx' (sweepName b 3 0) (chainOut (sweepName b 3 0) tx')
    m.1.length _ h₂ (clearChain_fst b 3 Ox' 0) rfl
  set m₃ := T.clearOpt m₂ s (root dx') (stem dx') tx' (sweepName b 3 0) (chainOut (sweepName b 3 0) tx') m.1.length
    with hm₃
  have h₃ : m₃.2.2.Perm ([copyNode T.L (linkEnd (root dx) Lx₁ :: clearOthers Lx₁ Ox tx),
      copyNode T.L (linkEnd (root dx') (stem dx') :: clearOthers (stem dx') Ox' tx'),
      cornerNode (T.L.corner s) (linkEnd (root dx) Lx₁) (passIn fs (hostIn dx) (hostName (M.name dx))) (ρz (hostIn dx')),
      cornerNode (T.L.corner s) (linkEnd (root dx') (stem dx')) (ρz (hostIn dx')) (hostName (M.name dx'))] ++
      (Rest.map (renameNode ρz) ++
        T.passExtra mz (tag0Rename M hostIn stem fringe d b) fs (hostIn dx) (hostName (M.name dx)) B B' m.1.length ++
        T.clearExtra mP s Lx₁ tx (sweepName b 2 0) (chainOut (sweepName b 2 0) tx) m.1.length ++
        T.clearExtra m₂ s (stem dx') tx' (sweepName b 3 0) (chainOut (sweepName b 3 0) tx') m.1.length)) := by
    refine nX'.trans ?_
    rw [List.perm_iff_count]; intro v
    simp only [List.count_append,List.count_cons,List.count_nil,List.cons_append,List.nil_append]
    omega
  have nF := Macro.replaceRegion_nodes m₃ _
    [copyNode T.L (linkEnd (root dx) Lx₁ :: (clearOthers Lx₁ Ox tx ++ clearOthers (stem dx') Ox' tx')),
      cornerNode (T.L.corner s) (linkEnd (root dx) Lx₁) (passIn fs (hostIn dx) (hostName (M.name dx)))
        (hostName (M.name dx'))]
    [linkEnd (root dx) Lx₁,linkEnd (root dx') (stem dx'),ρz (hostIn dx')]
    [(linkEnd (root dx) Lx₁,(m₃.2.1.lookup (linkEnd (root dx) Lx₁)).getD 0)] _ h₃
  set m₄ := m₃.replaceRegion [copyNode T.L (linkEnd (root dx) Lx₁ :: clearOthers Lx₁ Ox tx),
          copyNode T.L (linkEnd (root dx') (stem dx') :: clearOthers (stem dx') Ox' tx'),
          cornerNode (T.L.corner s) (linkEnd (root dx) Lx₁) (passIn fs (hostIn dx) (hostName (M.name dx)))
            (ρz (hostIn dx')),
          cornerNode (T.L.corner s) (linkEnd (root dx') (stem dx')) (ρz (hostIn dx')) (hostName (M.name dx'))]
          [copyNode T.L (linkEnd (root dx) Lx₁ :: (clearOthers Lx₁ Ox tx ++ clearOthers (stem dx') Ox' tx')),
            cornerNode (T.L.corner s) (linkEnd (root dx) Lx₁) (passIn fs (hostIn dx) (hostName (M.name dx)))
              (hostName (M.name dx'))]
          [linkEnd (root dx) Lx₁,linkEnd (root dx') (stem dx'),ρz (hostIn dx')]
          [(linkEnd (root dx) Lx₁,(m₃.2.1.lookup (linkEnd (root dx) Lx₁)).getD 0)] with hm₄
  have nP₄ := Macro.replaceRegion_nodes m₄
    [copyNode T.L (linkEnd (root dx) Lx₁ :: (clearOthers Lx₁ Ox tx ++ clearOthers (stem dx') Ox' tx'))]
    [copyNode T.L (linkEnd (root dx) Lx₁ :: (clearOthers (stem dx') Ox' tx' ++ clearOthers Lx₁ Ox tx))] [] []
    ((Rest.map (renameNode ρz) ++
        T.passExtra mz (tag0Rename M hostIn stem fringe d b) fs (hostIn dx) (hostName (M.name dx)) B B' m.1.length ++
        T.clearExtra mP s Lx₁ tx (sweepName b 2 0) (chainOut (sweepName b 2 0) tx) m.1.length ++
        T.clearExtra m₂ s (stem dx') tx' (sweepName b 3 0) (chainOut (sweepName b 3 0) tx') m.1.length) ++
      [cornerNode (T.L.corner s) (linkEnd (root dx) Lx₁) (passIn fs (hostIn dx) (hostName (M.name dx)))
        (hostName (M.name dx'))]) (nF.trans (by
          rw [List.perm_iff_count]; intro v
          simp only [List.count_append,List.count_cons,List.count_nil,List.cons_append,List.nil_append]
          omega))
  have eqd : (T.tag0WriteASwept M hostIn legs root stem fringe d b m).2.2 =
      (List.map (renameNode (Equiv.swap (linkEnd (root dx) Lx₁) (linkEnd (root dx') (stem dx'))))
        (m₄.replaceRegion
          [copyNode T.L (linkEnd (root dx) Lx₁ :: (clearOthers Lx₁ Ox tx ++ clearOthers (stem dx') Ox' tx'))]
          [copyNode T.L (linkEnd (root dx) Lx₁ :: (clearOthers (stem dx') Ox' tx' ++ clearOthers Lx₁ Ox tx))] [] []).2.2) :=
    rfl
  rw [eqd]
  have swapEnd : ∀ (A : List MacroVertex) (x y : MacroVertex), ((A ++ [x]) ++ [y]).Perm (A ++ [y, x]) := by
    intro A x y
    simp only [List.append_assoc, List.singleton_append]
    exact List.Perm.append_left _ (List.Perm.swap _ _ _)
  exact (nP₄.map _).trans ((List.Perm.map _ (swapEnd _ _ _)).trans (List.Perm.of_eq rfl))

end ReplayTable

end SymPlGH.Record.Direct
