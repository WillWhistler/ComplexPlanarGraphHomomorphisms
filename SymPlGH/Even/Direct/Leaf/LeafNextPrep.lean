module

public import SymPlGH.Even.Direct.Leaf.LeafNextData
public import SymPlGH.Even.Direct.Bigon.BigonNextPrep
public import SymPlGH.Even.Direct.Degree.DegreeTwoNextALayout
public import SymPlGH.Even.Direct.Leaf.LeafPetalOldNodes

/-!
# The physical nodes after the preparation of the black leaf petal

See Lemma 14.9. Through the preparation of the black leaf petal at a hub of degree
at least three the physical nodes of a written state become the hub as the endpoint `U` of the sweep, the leaf as the
endpoint of degree two (`graftSideNodes`), the interval of leaves, and the rest `tag2PrepRest`: the physical nodes away
from the three darts `d`, `e`, `ay` of the move, the two-leg COPY node of the bare corner `ay` and the strips that the
two clearings of the preparation of the hub moved onto its other legs (`tag2Prepare_physOf`). The contraction of the
chain on the stem of `d` at the one-leg COPY node of the leaf renames only ribbons of that stem and the second wire of
the pass strip, so it fixes every other physical node (`tag2Rest_fix`, `tag2_leafFix`). So the physical nodes among the
other nodes of the state of the sweep are those of `tag2PrepRest` (`tag2Prepare_restPhys`).

* `physOf_renameStep`, `physOf_dropChain`, `physOf_leafPrepare`.
* `tag2PrepRest`, `tag2Pre₃`, `tag2Pre₄`, `tag2Pre₅`, `tag2Pre₇`: the drawings along the preparation.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Record.Direct.LiveMap SymPlGH.Record.Direct.ReplayTable

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- **A step on a physical region that renames the other nodes, on the physical nodes**: when the physical nodes are
the region followed by `P`, and the step on any drawing whose nodes are the region followed by `X` writes the physical
nodes of `X` renamed by `σ`, followed by `N`, the physical nodes after the step are `P` renamed, followed by `N`. -/
theorem physOf_renameStep {m m' : Macro} {R N P : List MacroVertex} (σ : ℕ → ℕ) (hR : ∀ v ∈ R, T.physNode v = true)
    (h : (T.physOf m.2.2).Perm (R ++ P))
    (step : ∀ X, m.2.2.Perm (R ++ X) → (T.physOf m'.2.2).Perm ((T.physOf X).map (renameNode σ) ++ N)) :
    (T.physOf m'.2.2).Perm (P.map (renameNode σ) ++ N) := by
  have sub : R.Subperm m.2.2 :=
    ((List.sublist_append_left R P).subperm.trans h.symm.subperm).trans (T.physOf_sublist m.2.2).subperm
  have hn : m.2.2.Perm (R ++ eraseAll m.2.2 R) :=
    (eraseAll_append_perm m.2.2 R sub).symm.trans List.perm_append_comm
  have hX : (T.physOf (eraseAll m.2.2 R)).Perm P := by
    have e := T.physOf_perm hn
    rw [T.physOf_append,T.physOf_of_phys R hR] at e
    exact (List.perm_append_left_iff R).mp (e.symm.trans h)
  exact (step _ hn).trans ((hX.map _).append_right N)

/-- **The preparation of an endpoint of degree two, on the physical nodes** (Lemma 14.9): its COPY node of one leg and
the chain on the stem give way to the COPY node on the new leg of the step and the one strip on the empty word; the
other physical nodes are renamed by the merge of the `Y` pairs of the chain. -/
theorem physOf_leafPrepare (m : Macro) (s : Bool) (r₀ : ℕ) (La : List StripLink) (base K e₀ : ℕ)
    (X : List MacroVertex) (hn : m.2.2.Perm ((copyNode T.L [r₀] :: linkNodes (T.strip s) r₀ La) ++ X)) :
    (T.physOf (T.leafPrepare m s r₀ La base K e₀).2.2).Perm
      ((T.physOf X).map (renameNode (mergeRename (chainPairs La))) ++
        [copyNode T.L [sweepName base K 0],stripNode (T.strip s) (linkEnd r₀ La) (sweepName base K 1)
          (sweepName base K 2) (sweepName base K 0)]) := by
  have hD : (T.dropChain m s r₀ La).2.2.Perm (copyNode T.L [linkEnd r₀ La] ::
      X.map (renameNode (mergeRename (chainPairs La)))) :=
    (T.dropChain_spec m s r₀ La X hn).1.trans List.perm_append_comm
  have e := T.physOf_insertStrip (T.dropChain m s r₀ La) s (linkEnd r₀ La) (sweepName base K 0) (sweepName base K 1)
    (sweepName base K 2) e₀ [] _ hD
  rw [T.physOf_map_rename] at e
  exact e

end ReplayTable

/-! ## The rest of a written state at a black leaf petal -/

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- The rest of the black leaf petal with old nodes is the rest with no old nodes followed by the
old nodes. -/
theorem blackLeafRest_old (M : LiveMap) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ) (old : List MacroVertex)
    (root : ℕ → ℕ) (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf) (d : ℕ) :
    blackLeafRest T M hostIn legs old root stem fringe d =
      blackLeafRest T M hostIn legs [] root stem fringe d ++ old := by
  simp only [blackLeafRest,List.append_nil]

/-- The nodes of the rest of a written state at a black leaf petal, its old nodes left out, are physical. -/
theorem physNode_blackLeafRest (M : LiveMap) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ) (root : ℕ → ℕ)
    (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf) (d : ℕ)
    (dec : ∀ i ∈ M.blackDarts, ∀ f ∈ fringe i, f.decoder ∈ T.decoders f.shore)
    (ayB : M.rot (M.rot (M.face d)) ∈ M.blackDarts) :
    ∀ v ∈ blackLeafRest T M hostIn legs [] root stem fringe d, T.physNode v = true := by
  intro v hv
  simp only [blackLeafRest,List.append_nil,List.mem_append] at hv
  rcases hv with ((h | h) | h) | h
  · exact T.physNode_path _ (dec _ ayB) v h
  · obtain ⟨i,-,rfl⟩ := List.mem_map.mp h
    exact T.physNode_corner (M.shore i) _ _ _
  · obtain ⟨w,-,rfl⟩ := List.mem_map.mp h
    exact T.physNode_copy _
  · obtain ⟨i,hi,h⟩ := List.mem_flatMap.mp h
    rcases List.mem_append.mp h with h | h
    · exact T.physNode_linkNodes _ _ _ v h
    · exact T.physNode_path _ (dec i (List.mem_filter.mp hi).1) v h

/-- A ribbon kept by the contraction of the stem of the leaf and below the base is not renamed by the merge of the
chain on the stem of `d` after the pass. -/
theorem keptZ_chainPairs (M : LiveMap) (hostIn : ℕ → ℕ) (root : ℕ → ℕ) (stem : ℕ → List StripLink)
    (fringe : ℕ → List FringeLeaf) (d b x : ℕ) (bd : M.black d = true) (hx : KeptZ M hostIn root stem d x)
    (lt : x < b) :
    mergeRename (chainPairs (passLinks (fringe d) (stem d) (sweepName b 0 0) (sweepName b 0 1) (sweepName b 0 2)))
      x = x := by
  have dz : M.degreeTwoBlack d = d := by simp [LiveMap.degreeTwoBlack,bd]
  refine mergeRename_off_snd _ x fun h => ?_
  obtain ⟨p,hp,e⟩ := List.mem_map.mp h
  obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hp
  have hl' : l ∈ stem d ∨ l = (sweepName b 0 1,sweepName b 0 2,sweepName b 0 0,true) := by
    unfold passLinks at hl
    split_ifs at hl
    · exact Or.inl hl
    · rcases List.mem_append.mp hl with hl | hl
      · exact Or.inl hl
      · exact Or.inr (List.mem_singleton.mp hl)
  rcases hl' with hl | rfl
  · refine hx.2 ?_
    rw [dz]
    simp only [stemPairs,List.map_cons,List.map_map,List.mem_cons]
    exact Or.inr (List.mem_map.mpr ⟨l,hl,e⟩)
  · have := sweepName_ge b 0 2
    simp only at e
    omega

/-- **The material away from a black leaf petal is not renamed by the contraction of the chain on the stem of the
leaf**: the fringe leaves of `ay`, and the corners, COPY nodes, stems and fringe leaves away from the three darts. -/
theorem tag2Rest_fix (M : LiveMap) (m : Macro) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ)
    (physical old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf)
    (W : WrittenData T M m hostIn legs physical old root stem fringe) (d : ℕ) (bl : M.BlackLeafAt d)
    (hub : M.rot (M.rot (M.face d)) ≠ M.face d) (b : ℕ) (hb : ∀ x ∈ m.2.1.map Prod.fst, x < b) :
    ∀ x ∈ portList (blackLeafRest T M hostIn legs [] root stem fringe d),
      mergeRename (chainPairs (passLinks (fringe d) (stem d) (sweepName b 0 0) (sweepName b 0 1)
        (sweepName b 0 2))) x = x := by
  have col := W.coloured
  obtain ⟨-,inB,vay,vde,-,-,-,-,-,only⟩ := blackLeaf_darts T m hostIn legs physical old root stem fringe W d bl hub
  have dz : M.degreeTwoBlack d = d := by simp [LiveMap.degreeTwoBlack,bl.black]
  have dB := inB d (by simp)
  have ayB := inB _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  have dzB : M.degreeTwoBlack d ∈ M.blackDarts := by rw [dz]; exact dB
  have rr : M.rot (M.rot (M.degreeTwoBlack d)) = M.degreeTwoBlack d := by rw [dz,bl.rotRot]
  have K₀ := keptZ_of_written T M m hostIn legs physical old root stem fringe W d dzB rr
  have ayd : M.rot (M.rot (M.face d)) ≠ M.degreeTwoBlack d := by
    rw [dz]; intro h; exact vde (by rw [← vay,h])
  -- every port of the rest is a name of the drawing, below the base
  have restIn : ∀ v ∈ blackLeafRest T M hostIn legs [] root stem fringe d, v ∈ m.2.2 := by
    intro v hv
    have L := (blackLeaf_layout T m hostIn legs physical old root stem fringe W d bl hub).2
    rw [T.blackLeafRest_old] at L
    refine L.symm.subset ?_
    simp only [List.mem_cons,List.mem_append,hv,true_or,or_true]
  intro x hx
  have lt : x < b := by
    obtain ⟨v,hv,hx⟩ := List.mem_flatMap.mp hx
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hx
    exact hb _ (W.wf.ports v (restIn v hv) p hp)
  suffices h : KeptZ M hostIn root stem d x from keptZ_chainPairs M hostIn root stem fringe d b x bl.black h lt
  simp only [blackLeafRest,List.append_nil,portList_append,List.mem_append] at hx
  rcases hx with ((h | h) | h) | h
  · exact T.fringe_fixZ M m hostIn legs physical old root stem fringe W d dzB rr _ ayB ayd x h
  · obtain ⟨v,hv,hx⟩ := List.mem_flatMap.mp h
    obtain ⟨o,ho,rfl⟩ := List.mem_map.mp hv
    obtain ⟨oB,hon⟩ := List.mem_filter.mp ho
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or,decide_eq_true_eq] at hon
    have oz : o ≠ M.degreeTwoBlack d := by rw [dz]; exact hon.1
    simp only [LiveMap.cornerOf,cornerNode,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact (K₀.2.2 o oB oz).1
    · exact T.hostIn_keptZ M m hostIn legs physical old root stem fringe W d dzB rr o oB (by rw [dz]; exact hon.2.1)
    · exact (K₀.2.2 o oB oz).2
  · obtain ⟨v,hv,hx⟩ := List.mem_flatMap.mp h
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hv
    obtain ⟨cR,hcn⟩ := List.mem_filter.mp hc
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or,decide_eq_true_eq] at hcn
    simp only [copyNode,List.map_map,List.mem_map,Function.comp_def] at hx
    obtain ⟨l,hl,rfl⟩ := hx
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp ((W.copyLegs c cR).subset hl)
    obtain ⟨jB,jv⟩ := List.mem_filter.mp hj
    have jv' : M.vertex j = c := by simpa using jv
    have jz : j ≠ M.degreeTwoBlack d := fun h => hcn.1 (by rw [← jv',h,dz])
    exact K₀.2.1 j jB jz _ (List.mem_append_left _ (head_mem_linkLegs _ _))
  · rw [portList_flatMap] at h
    obtain ⟨i,hi,hx⟩ := List.mem_flatMap.mp h
    obtain ⟨iB,hin⟩ := List.mem_filter.mp hi
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or,decide_eq_true_eq] at hin
    have iz : i ≠ M.degreeTwoBlack d := by rw [dz]; exact hin.1
    rw [portList_append] at hx
    rcases List.mem_append.mp hx with hx | hx
    · exact T.stem_fixZ M m hostIn legs physical old root stem fringe W d dzB rr _ i iB iz x hx
    · exact T.fringe_fixZ M m hostIn legs physical old root stem fringe W d dzB rr i iB iz x hx


section Pre

variable (M : LiveMap) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ) (root : ℕ → ℕ) (stem : ℕ → List StripLink)
  (fringe : ℕ → List FringeLeaf) (d b : ℕ)

/-- **The physical other nodes after the preparation of the black leaf petal**: the physical nodes away from the three
darts, the two-leg COPY node of the bare corner `ay`, and the strips moved onto the other legs of the hub. -/
def tag2PrepRest : List MacroVertex :=
  blackLeafRest T M hostIn legs [] root stem fringe d ++
    [copyNode T.L [hostIn (M.rot (M.rot (M.face d))),sweepName b 0 4]] ++
    T.tag1StripsAY M legs root d b ++ T.tag1StripsBY M legs root d b

/-- The drawing after the two-leg COPY node of the bare corner `ay` and the reading of the COPY node of the hub from the
corner of the face. -/
def tag2Pre₃ (m : Macro) : Macro :=
  T.permCopy (T.insertHostCopy (m.extendWords [.empty]) (T.L.corner (M.shore (M.face d)))
      (legName (M.name (M.rot (M.rot (M.face d))))) (hostIn (M.rot (M.rot (M.face d))))
      (hostName (M.name (M.rot (M.rot (M.face d))))) (sweepName b 0 4))
    (legs (M.vertex (M.face d))) (rotateAt (root (M.face d)) (legs (M.vertex (M.face d))))

/-- The drawing after the pass of the corner of `d`. -/
def tag2Pre₄ (m : Macro) : Macro :=
  T.passOpt (T.tag2Pre₃ M hostIn legs root d b m) (M.shore d) (passName b 0 5 ((fringe d).flatMap leafOld)) (fringe d)
    (linkEnd (root d) (stem d)) (hostIn d) (hostIn (M.face d)) (hostName (M.name d)) (sweepName b 0 0)
    (sweepName b 0 1) (sweepName b 0 2) m.1.length

/-- The drawing after the preparation of the leaf. -/
def tag2Pre₅ (m : Macro) : Macro :=
  T.leafPrepare (T.tag2Pre₄ M hostIn legs root stem fringe d b m) (M.shore d) (root d)
    (passLinks (fringe d) (stem d) (sweepName b 0 0) (sweepName b 0 1) (sweepName b 0 2)) b 1 m.1.length

/-- The drawing after the first half of the preparation of the hub. -/
def tag2Pre₇ (m : Macro) : Macro :=
  T.sideA (T.tag2Pre₅ M hostIn legs root stem fringe d b m) (M.shore (M.face d)) (root (M.face d))
    (root (M.rot (M.rot (M.face d))) :: tag1OthersY M legs root d) (stem (M.face d)) b 4 m.1.length

end Pre

/-- **The physical nodes of a written state at a black leaf petal** (Section 14): the COPY nodes of the leaf and the
hub, the three corners of the move, the stems of the three darts, the fringe leaves of `d` and `e`, and the physical
rest. -/
theorem tag2_physOf_start (M : LiveMap) (m : Macro) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ)
    (physical old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf)
    (W : WrittenData T M m hostIn legs physical old root stem fringe) (d : ℕ) (bl : M.BlackLeafAt d)
    (hub : M.rot (M.rot (M.face d)) ≠ M.face d) (oldNP : ∀ v ∈ old, T.physNode v = false) :
    (T.physOf m.2.2).Perm (copyNode T.L [root d] :: copyNode T.L (legs (M.vertex (M.face d))) ::
      M.cornerOf T.L hostIn d :: M.cornerOf T.L hostIn (M.face d) :: M.cornerOf T.L hostIn (M.rot (M.rot (M.face d))) ::
      (linkNodes (T.strip (M.shore d)) (root d) (stem d) ++
        linkNodes (T.strip (M.shore (M.face d))) (root (M.face d)) (stem (M.face d)) ++
        linkNodes (T.strip (M.shore (M.rot (M.rot (M.face d))))) (root (M.rot (M.rot (M.face d))))
          (stem (M.rot (M.rot (M.face d)))) ++
        (fringe d).flatMap (FringeLeaf.nodes T) ++ (fringe (M.face d)).flatMap (FringeLeaf.nodes T) ++
        blackLeafRest T M hostIn legs [] root stem fringe d)) := by
  obtain ⟨one,L⟩ := blackLeaf_layout T m hostIn legs physical old root stem fringe W d bl hub
  dsimp only at L
  obtain ⟨-,inB,-⟩ := blackLeaf_darts T m hostIn legs physical old root stem fringe W d bl hub
  have dec : ∀ i ∈ M.blackDarts, ∀ f ∈ fringe i, f.decoder ∈ T.decoders f.shore := fun i hi f hf =>
    (W.leaves i hi f hf).1
  have dB := inB d (by simp)
  have eB := inB _ (List.mem_cons_of_mem _ List.mem_cons_self)
  have ayB := inB _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  have rest := T.physNode_blackLeafRest M hostIn legs root stem fringe d dec ayB
  rw [List.perm_singleton.mp one,T.blackLeafRest_old] at L
  refine (T.physOf_perm L).trans (List.Perm.of_eq ?_)
  rw [show ∀ (A B C : List MacroVertex) (v₁ v₂ v₃ v₄ v₅ : MacroVertex),
      v₁ :: v₂ :: v₃ :: v₄ :: v₅ :: (A ++ (B ++ C)) = (v₁ :: v₂ :: v₃ :: v₄ :: v₅ :: (A ++ B)) ++ C from
    fun A B C v₁ v₂ v₃ v₄ v₅ => by simp,T.physOf_append,T.physOf_of_nonPhys old oldNP,List.append_nil]
  refine T.physOf_of_phys _ fun v hv => ?_
  simp only [List.mem_cons,List.mem_append] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl | (((((h | h) | h) | h) | h) | h)
  · exact T.physNode_copy _
  · exact T.physNode_copy _
  · exact T.physNode_corner (M.shore d) _ _ _
  · exact T.physNode_corner (M.shore (M.face d)) _ _ _
  · exact T.physNode_corner (M.shore (M.rot (M.rot (M.face d)))) _ _ _
  · exact T.physNode_linkNodes _ _ _ v h
  · exact T.physNode_linkNodes _ _ _ v h
  · exact T.physNode_linkNodes _ _ _ v h
  · exact T.physNode_path _ (dec d dB) v h
  · exact T.physNode_path _ (dec _ eB) v h
  · exact rest v h


/-- A ribbon that is no `Y` ribbon of the stem of `d` and not the second wire of the pass strip is not renamed by the
merge of the chain on the stem of `d` after the pass. -/
theorem tag2_chainFix (fringe : ℕ → List FringeLeaf) (stem : ℕ → List StripLink) (d b x : ℕ)
    (h₁ : x ∉ chainYs (stem d)) (h₂ : x ≠ sweepName b 0 2) :
    mergeRename (chainPairs (passLinks (fringe d) (stem d) (sweepName b 0 0) (sweepName b 0 1) (sweepName b 0 2)))
      x = x := by
  refine mergeRename_off_snd _ x fun h => ?_
  obtain ⟨p,hp,e⟩ := List.mem_map.mp h
  obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hp
  unfold passLinks at hl
  split_ifs at hl
  · exact h₁ (List.mem_flatMap.mpr ⟨l,hl,by simp only at e; simp [e]⟩)
  · rcases List.mem_append.mp hl with hl | hl
    · exact h₁ (List.mem_flatMap.mpr ⟨l,hl,by simp only at e; simp [e]⟩)
    · rw [List.mem_singleton.mp hl] at e
      exact h₂ e.symm

/-- The nodes kept by the contraction of the chain at the leaf, rearranged in the order of `tag2_leafFix`. -/
theorem tag2Prepare_mem {α : Type} {v ce cay idy cy cd : α} {se say fe r x : List α}
    (hv : v ∈ ce :: (se ++ say ++ fe ++ r ++ [cay, idy] ++ [cy] ++ x ++ [cd])) (hR : v ∉ r) (hI : ¬ v = idy) :
    v ∈ cy :: (se ++ say ++ (ce :: cay :: cd :: (fe ++ x))) := by
  simp only [List.mem_cons,List.mem_append,List.not_mem_nil,or_false] at hv ⊢
  tauto

/-- **The physical nodes after the preparation of the black leaf petal** (Lemma 14.9): the hub as the endpoint of the
sweep, the leaf as the endpoint of degree two, the interval of leaves, and `tag2PrepRest`. -/
theorem tag2Prepare_physOf (M : LiveMap) (m : Macro) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ)
    (physical old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf)
    (W : WrittenData T M m hostIn legs physical old root stem fringe) (d : ℕ) (bl : M.BlackLeafAt d)
    (hub : M.rot (M.rot (M.face d)) ≠ M.face d) (b : ℕ) (hb : ∀ x ∈ m.2.1.map Prod.fst, x < b)
    (hry : rotateAt (root (M.face d)) (legs (M.vertex (M.face d))) =
      root (M.face d) :: root (M.rot (M.rot (M.face d))) :: tag1OthersY M legs root d)
    (oldNP : ∀ v ∈ old, T.physNode v = false) :
    (T.physOf (T.tag2Prepare M hostIn legs root stem fringe d b m).2.2).Perm
      (T.sideNodes (M.shore (M.face d)) (tag1SideY M legs root stem d b) (hostIn (M.face d))
          (hostName (M.name (M.face d))) ++
        T.graftSideNodes (!M.shore (M.face d))
          (leafSide (root d) (passLinks (fringe d) (stem d) (sweepName b 0 0) (sweepName b 0 1) (sweepName b 0 2)) b 1)
          (passIn (fringe d) (hostIn d) (hostName (M.name d))) (hostIn (M.face d)) ++
        (tag1Interval M hostIn fringe d b).flatMap (FringeLeaf.nodes T) ++
        T.tag2PrepRest M hostIn legs root stem fringe d b) := by
  obtain ⟨-,inB,vay,-,-,se',say,-,-,-⟩ := blackLeaf_darts T m hostIn legs physical old root stem fringe W d bl hub
  have dB := inB d (by simp)
  have eB := inB _ (List.mem_cons_of_mem _ List.mem_cons_self)
  have ayB := inB _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  have hse : (!M.shore (M.face d)) = M.shore d := by rw [se']; simp
  have p₀ := T.tag2_physOf_start M m hostIn legs physical old root stem fringe W d bl hub oldNP
  have fixL := T.tag2_leafFix M m hostIn legs physical old root stem fringe W d bl hub b hb hry
  dsimp only at fixL
  have fixR := T.tag2Rest_fix M m hostIn legs physical old root stem fringe W d bl hub b hb
  obtain ⟨-,-,ayYs,-⟩ := leaf_hostIn_apart T m hostIn legs physical old root stem fringe W d bl hub
  -- the corners in the form of the legs of their stems
  have cdEq : M.cornerOf T.L hostIn d = cornerNode (T.L.corner (M.shore d)) (linkEnd (root d) (stem d)) (hostIn d)
      (hostName (M.name d)) := by
    unfold LiveMap.cornerOf; rw [LiveMap.cornerLabel_eq,W.ends d dB]
  have ceEq : M.cornerOf T.L hostIn (M.face d) = cornerNode (T.L.corner (M.shore (M.face d)))
      (linkEnd (root (M.face d)) (stem (M.face d))) (hostIn (M.face d)) (hostName (M.name (M.face d))) := by
    unfold LiveMap.cornerOf; rw [LiveMap.cornerLabel_eq,W.ends _ eB]
  have cayEq : M.cornerOf T.L hostIn (M.rot (M.rot (M.face d))) = cornerNode (T.L.corner (M.shore (M.face d)))
      (legName (M.name (M.rot (M.rot (M.face d))))) (hostIn (M.rot (M.rot (M.face d))))
      (hostName (M.name (M.rot (M.rot (M.face d))))) := by
    unfold LiveMap.cornerOf; rw [LiveMap.cornerLabel_eq,say]
  rw [cdEq,cayEq,say] at p₀
  -- names
  set e := M.face d with he
  set ay := M.rot (M.rot e) with hay
  set sd := M.shore d with hsd
  set se := M.shore e with hseD
  set osy := tag1OthersY M legs root d with hosy
  set La := passLinks (fringe d) (stem d) (sweepName b 0 0) (sweepName b 0 1) (sweepName b 0 2) with hLa
  set resty := ((clearChain b 5 osy.reverse 0).map (·.2.1)).reverse with hresty
  set Sd := linkNodes (T.strip sd) (root d) (stem d) with hSd
  set Se := linkNodes (T.strip se) (root e) (stem e) with hSe
  set Say := linkNodes (T.strip se) (root ay) (stem ay) with hSay
  set Fd := (fringe d).flatMap (FringeLeaf.nodes T) with hFd
  set Fe := (fringe e).flatMap (FringeLeaf.nodes T) with hFe
  set R0 := blackLeafRest T M hostIn legs [] root stem fringe d with hR0
  set ce := M.cornerOf T.L hostIn e with hce
  set cay₀ := cornerNode (T.L.corner se) (legName (M.name ay)) (hostIn ay) (hostName (M.name ay)) with hcay₀
  set cay₁ := cornerNode (T.L.corner se) (legName (M.name ay)) (sweepName b 0 4) (hostName (M.name ay)) with hcay₁
  set idy := copyNode T.L [hostIn ay,sweepName b 0 4] with hidy
  set Cy := copyNode T.L (legs (M.vertex e)) with hCy
  set CY := copyNode T.L (root e :: root ay :: osy) with hCY
  set Cv := copyNode T.L [root d] with hCv
  set cdP := cornerNode (T.L.corner sd) (linkEnd (root d) (stem d)) (hostIn d) (hostName (M.name d)) with hcdP
  set m₁ := T.insertHostCopy (m.extendWords [.empty]) (T.L.corner se) (legName (M.name ay)) (hostIn ay)
    (hostName (M.name ay)) (sweepName b 0 4) with hm₁
  -- the two-leg COPY node of `ay`
  have p₁ : (T.physOf m₁.2.2).Perm ((Cv :: Cy :: cdP :: ce :: (Sd ++ Se ++ Say ++ Fd ++ Fe ++ R0)) ++ [cay₁,idy]) :=
    T.physOf_step (R := [cay₀]) (fun v hv => by
      rw [List.mem_singleton.mp hv]; exact T.physNode_corner _ _ _ _)
      (p₀.trans (List.perm_iff_count.mpr fun v => by
        simp only [List.count_append,List.count_cons,List.count_nil,List.cons_append,List.nil_append]; omega))
      (fun X hn => T.physOf_insertHostCopy (m.extendWords [.empty]) se _ _ _ _ X hn)
  -- the COPY node of the hub read from the corner of the face
  have p₃ : (T.physOf (T.tag2Pre₃ M hostIn legs root d b m).2.2).Perm
      ((Cv :: cdP :: ce :: (Sd ++ Se ++ Say ++ Fd ++ Fe ++ R0 ++ [cay₁,idy])) ++ [CY]) := by
    have h := T.physOf_step (m := m₁) (m' := T.tag2Pre₃ M hostIn legs root d b m) (R := [Cy])
      (P := Cv :: cdP :: ce :: (Sd ++ Se ++ Say ++ Fd ++ Fe ++ R0 ++ [cay₁,idy]))
      (fun v hv => by rw [List.mem_singleton.mp hv]; exact T.physNode_copy _)
      (p₁.trans (List.perm_iff_count.mpr fun v => by
        simp only [List.count_append,List.count_cons,List.count_nil,List.cons_append,List.nil_append]; omega))
      (fun X hn => T.physOf_permCopy m₁ _ _ X hn)
    rw [hry] at h
    exact h
  -- the pass of the corner of `d`
  have hb₀ : fringe d = [] → hostIn e = hostName (M.name d) := fun h => by
    have p := W.paths d dB; rw [h] at p; exact p
  have decD : ∀ f ∈ fringe d, f.decoder ∈ T.decoders f.shore := fun f hf => (W.leaves d dB f hf).1
  set σ := passName b 0 5 ((fringe d).flatMap leafOld) with hσ
  set vIn := passIn (fringe d) (hostIn d) (hostName (M.name d)) with hvIn
  set sh := shiftPath (hostIn d) (hostName (M.name d)) ((fringe d).map (renameLeaf σ)) with hsh
  set pS := T.passStrip sd (fringe d) (linkEnd (root d) (stem d)) (sweepName b 0 0) (sweepName b 0 1)
    (sweepName b 0 2) with hpS
  set cd₄ := cornerNode (T.L.corner sd) (linkEnd (root d) La) vIn (hostIn e) with hcd₄
  have p₄ : (T.physOf (T.tag2Pre₄ M hostIn legs root stem fringe d b m).2.2).Perm
      ((Cv :: ce :: (Sd ++ Se ++ Say ++ Fe ++ R0 ++ [cay₁,idy] ++ [CY])) ++
        (sh.flatMap (FringeLeaf.nodes T) ++ (pS ++ [cd₄]))) :=
    T.physOf_step (R := cdP :: Fd) (fun v hv => by
        rcases List.mem_cons.mp hv with rfl | hv
        · exact T.physNode_corner _ _ _ _
        · exact T.physNode_path _ decD v hv)
      (p₃.trans (List.perm_iff_count.mpr fun v => by
        simp only [List.count_append,List.count_cons,List.count_nil,List.cons_append,List.nil_append]; omega))
      (fun X hn => T.physOf_passOpt _ sd σ (fringe d) (root d) (stem d) (hostIn d) (hostIn e) (hostName (M.name d))
        (sweepName b 0 0) (sweepName b 0 1) (sweepName b 0 2) m.1.length X hn hb₀ decD)
  -- the preparation of the leaf: the chain on the stem of `d` contracts and one strip is inserted
  have hLaN : linkNodes (T.strip sd) (root d) La = Sd ++ pS := T.linkNodes_passLinks _ _ _ _ _ _ _
  set Pl := ce :: (Se ++ Say ++ Fe ++ R0 ++ [cay₁,idy] ++ [CY] ++ sh.flatMap (FringeLeaf.nodes T) ++ [cd₄]) with hPl
  have p₅' := T.physOf_renameStep (m := T.tag2Pre₄ M hostIn legs root stem fringe d b m)
    (m' := T.tag2Pre₅ M hostIn legs root stem fringe d b m) (mergeRename (chainPairs La))
    (R := Cv :: linkNodes (T.strip sd) (root d) La) (P := Pl)
    (fun v hv => by
      rcases List.mem_cons.mp hv with rfl | hv
      · exact T.physNode_copy _
      · exact T.physNode_linkNodes _ _ _ v hv)
    (p₄.trans (by
      rw [hLaN,List.perm_iff_count]; intro v
      simp only [hPl,List.count_append,List.count_cons,List.count_nil,List.cons_append,List.nil_append]; omega))
    (fun X hn => T.physOf_leafPrepare _ sd (root d) La b 1 m.1.length X hn)
  have fy : mergeRename (chainPairs La) (hostIn ay) = hostIn ay :=
    tag2_chainFix fringe stem d b _ ayYs (fun h => by
      have := hb _ (W.wf.ports _ (W.nodes.symm.subset (by
        simp only [List.mem_append]; exact Or.inl (Or.inl (Or.inl (Or.inl (List.mem_map_of_mem ayB))))))
        (hostIn ay,false) (by simp [LiveMap.cornerOf,cornerNode]))
      have := sweepName_ge b 0 2
      omega)
  have f4 : mergeRename (chainPairs La) (sweepName b 0 4) = sweepName b 0 4 :=
    tag2_chainFix fringe stem d b _ (fun h => by
      have := hb _ (W.stemNames dB _ (List.mem_append_right _ h))
      have := sweepName_ge b 0 4
      omega) (fun h => by have := (sweepName_injective b h).2; omega)
  have fixP : Pl.map (renameNode (mergeRename (chainPairs La))) = Pl := by
    conv_rhs => rw [← List.map_id Pl]
    refine List.map_congr_left fun v hv => ?_
    by_cases hR : v ∈ R0
    · exact renameNode_eq_self _ v fun p hp => fixR p.1 (List.mem_flatMap.mpr ⟨v,hR,List.mem_map_of_mem hp⟩)
    by_cases hI : v = idy
    · rw [hI,hidy,renameNode_copyNode_two,fy,f4]; rfl
    exact fixL v (tag2Prepare_mem hv hR hI)
  set Cv' := copyNode T.L [sweepName b 1 0] with hCv'
  set stV := stripNode (T.strip sd) (linkEnd (root d) La) (sweepName b 1 1) (sweepName b 1 2) (sweepName b 1 0)
    with hstV
  have p₅ : (T.physOf (T.tag2Pre₅ M hostIn legs root stem fringe d b m).2.2).Perm (Pl ++ [Cv',stV]) := by
    rw [fixP] at p₅'; exact p₅'
  -- the first half of the preparation of the hub
  have p₇' := T.physOf_sideA (T.tag2Pre₅ M hostIn legs root stem fringe d b m) se (root e) (root ay :: osy) (stem e) b
    4 m.1.length (ce :: (Say ++ Fe ++ R0 ++ [cay₁,idy] ++ sh.flatMap (FringeLeaf.nodes T) ++ [cd₄] ++ [Cv',stV]))
    (p₅.trans (by
      rw [List.perm_iff_count]; intro v
      simp only [hPl,hSe,hCY,List.count_append,List.count_cons,List.count_nil,List.cons_append,List.nil_append]
      omega))
  rw [stripChain_clearRev_first,clearChainRev_new_first,← hresty] at p₇'
  have p₇ : (T.physOf (T.tag2Pre₇ M hostIn legs root stem fringe d b m).2.2).Perm
      ((ce :: (Say ++ Fe ++ R0 ++ [cay₁,idy] ++ sh.flatMap (FringeLeaf.nodes T) ++ [cd₄] ++ [Cv',stV])) ++
        ((T.tag1StripsAY M legs root d b ++ [stripNode (T.strip se) (root ay) (sweepName b 5 (2 * osy.length))
          (sweepName b 5 (2 * osy.length + 2)) (sweepName b 5 (2 * osy.length + 1))]) ++
          [copyNode T.L (linkEnd (root e) (stem e) :: sweepName b 5 (2 * osy.length + 1) :: resty)])) := p₇'
  -- the second half of the preparation of the hub
  have hLBy : linkNodes (T.strip se) (sweepName b 5 (2 * osy.length + 1))
      ((sweepName b 5 (2 * osy.length),sweepName b 5 (2 * osy.length + 2),root ay,false) :: stem ay) =
      stripNode (T.strip se) (root ay) (sweepName b 5 (2 * osy.length)) (sweepName b 5 (2 * osy.length + 2))
        (sweepName b 5 (2 * osy.length + 1)) :: Say := by
    simp only [linkNodes,Bool.false_eq_true,↓reduceIte,hSay]
  have p₈ := T.physOf_sideBY (T.tag2Pre₇ M hostIn legs root stem fringe d b m) se (linkEnd (root e) (stem e))
    (sweepName b 5 (2 * osy.length + 1)) resty
    ((sweepName b 5 (2 * osy.length),sweepName b 5 (2 * osy.length + 2),root ay,false) :: stem ay) b 6 m.1.length
    (ce :: (Fe ++ R0 ++ [cay₁,idy] ++ sh.flatMap (FringeLeaf.nodes T) ++ [cd₄] ++ [Cv',stV] ++
      T.tag1StripsAY M legs root d b)) (List.cons_ne_nil _ _)
    (p₇.trans (by
      rw [hLBy,List.perm_iff_count]; intro v
      simp only [List.count_append,List.count_cons,List.count_nil,List.cons_append,List.nil_append]; omega))
  rw [stripChain_clearRev_last] at p₈
  have p₉ : (T.physOf (T.tag2Prepare M hostIn legs root stem fringe d b m).2.2).Perm
      ((ce :: (Fe ++ R0 ++ [cay₁,idy] ++ sh.flatMap (FringeLeaf.nodes T) ++ [cd₄] ++ [Cv',stV] ++
        T.tag1StripsAY M legs root d b)) ++
        ((stripNode (T.strip se) (linkEnd (root e) (stem e)) (sweepName b 6 0) (sweepName b 6 2) (sweepName b 6 1) ::
          T.tag1StripsBY M legs root d b) ++
          [copyNode T.L (sweepName b 6 1 :: linkEnd (root ay) (stem ay) ::
            ((clearChain b 6 resty.reverse 2).map (·.2.1)).reverse)])) := p₈
  rw [ceEq,hcay₁,← W.ends _ ayB] at p₉
  refine p₉.trans (List.perm_iff_count.mpr fun v => ?_)
  simp only [sideNodes,graftSideNodes,tag1SideY,leafSide,tag1Interval,tag2PrepRest,hse,List.flatMap_append,
    List.count_append,List.count_cons,List.count_nil,List.cons_append,List.nil_append,hFe,hsh,hσ,hR0,hidy,hcd₄,
    hvIn,hCv',hstV,hresty,hosy,hLa,tag1RestY,← he,← hay]
  omega

/-- **The physical other nodes of the state of the sweep after the preparation** are those of `tag2PrepRest`. -/
theorem tag2Prepare_restPhys (M : LiveMap) (m : Macro) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ)
    (physical old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf)
    (W : WrittenData T M m hostIn legs physical old root stem fringe) (d : ℕ) (bl : M.BlackLeafAt d)
    (hub : M.rot (M.rot (M.face d)) ≠ M.face d) (b : ℕ) (hb : ∀ x ∈ m.2.1.map Prod.fst, x < b)
    (hry : rotateAt (root (M.face d)) (legs (M.vertex (M.face d))) =
      root (M.face d) :: root (M.rot (M.rot (M.face d))) :: tag1OthersY M legs root d)
    (oldNP : ∀ v ∈ old, T.physNode v = false) (X : List MacroVertex)
    (St : T.SweepState2 (T.tag2Prepare M hostIn legs root stem fringe d b m) (M.shore (M.face d))
      (tag1SideY M legs root stem d b)
      (leafSide (root d) (passLinks (fringe d) (stem d) (sweepName b 0 0) (sweepName b 0 1) (sweepName b 0 2)) b 1)
      (hostIn (M.face d)) (hostName (M.name (M.face d))) (passIn (fringe d) (hostIn d) (hostName (M.name d)))
      (tag1Interval M hostIn fringe d b) b m.1.length 8 X) :
    (T.physOf X).Perm (T.tag2PrepRest M hostIn legs root stem fringe d b) := by
  obtain ⟨-,inB,-⟩ := blackLeaf_darts T m hostIn legs physical old root stem fringe W d bl hub
  have dB := inB d (by simp)
  have eB := inB _ (List.mem_cons_of_mem _ List.mem_cons_self)
  have decI := T.tag1Interval_decoders M hostIn fringe d b (fun f hf => (W.leaves d dB f hf).1)
    (fun f hf => (W.leaves _ eB f hf).1)
  have ph := T.tag2Prepare_physOf M m hostIn legs physical old root stem fringe W d bl hub b hb hry oldNP
  have e := T.physOf_perm St.core.nodes
  rw [T.physOf_append,T.physOf_append,T.physOf_append,T.physOf_of_phys _ (T.physNode_sideNodes _ _ _ _),
    T.physOf_of_phys _ (T.physNode_graftSideNodes _ _ _ _),T.physOf_of_phys _ (T.physNode_path _ decI)] at e
  exact (List.perm_append_left_iff _).mp (e.symm.trans ph)

end ReplayTable

end SymPlGH.Record.Direct
