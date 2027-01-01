module

public import SymPlGH.Even.Direct.Tag3.Tag3Grow
public import SymPlGH.Even.Direct.Bigon.BigonTag1

/-!
# The growth of the drawing through the black bigon move

Lemmas 14.9 and 14.23 (the count). Every step of the
writer of tag 1 replaces a few nodes by a few others and adds a few fresh ribbons (`Grows`): a two-leg COPY node before
a bare corner, a grouping junction after a strip, a plane slide that rewrites a leaf with one more strip, the
preparation of an endpoint (an empty strip and a clearing through the COPY node), the deletion of the face; the merges
of the two-leg COPY nodes only remove. A pass of a leaf over the rest of the interval rewrites the rest
(`passOpt_grows`), so the sweep of an interval of `N` leaves of weight at most `L` grows the drawing by at most `N`
times a multiple of `L` and a constant (`sweep_grows`), and the whole move by that and a multiple of the stems and the
legs at the two vertices (`tag1Write_grows`).
-/

@[expose] public section

set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Record.Direct.LiveMap SymPlGH.Record.Direct.ReplayTable

namespace Grows

/-- **Merging ribbons and removing a region does not grow the drawing.** -/
theorem mergeRegion (m : Macro) (R : List MacroVertex) (I : List ℕ) (pairs : List (ℕ × ℕ)) :
    Grows m (m.mergeRegion R I pairs) 0 0 0 0 where
  nodes := by
    simp only [Macro.mergeRegion, List.length_map, Nat.add_zero]
    exact length_eraseAll_le _ _
  ribbons := by
    simp only [Macro.mergeRegion, Nat.add_zero]
    exact List.length_filter_le _ _
  words := by simp [Macro.mergeRegion]
  recipes := by
    simp only [Macro.mergeRegion, Nat.add_zero]
    unfold recipeSum
    rw [nodeSum_map MacroVertex.recipeCount (renameNode (mergeRename pairs)) (fun v => rfl)]
    exact nodeSum_eraseAll_le _ _ _

end Grows

/-- A list of coupon nodes has recipe sum zero. -/
theorem recipeSum_eq_zero_of_inl (l : List MacroVertex) (h : ∀ v ∈ l, ∃ x, v.1 = .inl x) : recipeSum l = 0 :=
  nodeSum_eq_zero _ _ fun v hv => by
    obtain ⟨x, hx⟩ := h v hv
    exact recipeCount_inl hx

/-- Passing links adds at most one link. -/
theorem length_passLinks_le (fs : List FringeLeaf) (Lx : List StripLink) (g B B' : ℕ) :
    (passLinks fs Lx g B B').length ≤ Lx.length + 1 := by
  unfold passLinks
  split_ifs <;> simp

/-- The reversed clearing chain has one entry per name. -/
theorem length_clearChainRev (base K : ℕ) (os : List ℕ) : (clearChainRev base K os).length = os.length := by
  simp [clearChainRev, length_revChain, length_clearChain]

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- The nodes of a fringe leaf are coupon nodes. -/
theorem leafNodes_inl (f : FringeLeaf) : ∀ v ∈ FringeLeaf.nodes T f, ∃ x, v.1 = .inl x :=
  SymPlGH.Record.Direct.FringeLeaf.nodes_inl f

/-- A fringe leaf has one node per link plus two. -/
theorem length_leafNodes (f : FringeLeaf) : (FringeLeaf.nodes T f).length = f.links.length + 2 := by
  simp [FringeLeaf.nodes, length_linkNodes]

/-- A two-leg COPY node before a bare corner adds two nodes and one ribbon. -/
theorem insertHostCopy_grows (m : Macro) (label r bin bout u : ℕ) :
    Grows m (T.insertHostCopy m label r bin bout u) 2 1 0 0 := by
  unfold insertHostCopy
  refine (Grows.replaceRegion m _ _ _ _).mono (by simp) (by simp) le_rfl ?_
  rw [recipeSum_eq_zero_of_inl _ fun v hv => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl <;> exact ⟨_, rfl⟩]

/-- A grouping junction after a strip adds two nodes, one ribbon and the five constructors of the junction. -/
theorem junctionAfter_grows (m : Macro) (label legIn yIn y legOut yo e₀ : ℕ) :
    Grows m (m.junctionAfter label legIn yIn y legOut yo e₀) 2 1 0 5 := by
  unfold Macro.junctionAfter
  exact (Grows.replaceRegion m _ _ _ _).mono (by simp) (by simp) le_rfl (le_of_eq rfl)

/-- The plane slide of a leaf after the corner of `A` rewrites the leaf with one more strip. -/
theorem slideAfterPlane_grows (m : Macro) (s : Bool) (f : FringeLeaf)
    (ℓA nA rB y₁ y₂ ym hin hmid hout bin bout b₀ g : ℕ) (others : List ℕ) :
    Grows m (T.slideAfterPlane m s f ℓA nA rB y₁ y₂ ym hin hmid hout bin bout b₀ g others)
      (f.links.length + 7) (f.links.length + 7) 0 0 := by
  unfold slideAfterPlane
  refine ((Grows.replaceRegion m _ _ _ _).trans (Grows.rename _ _)).mono ?_ ?_ le_rfl ?_
  · simp [slideNewNodesAfterPlane, length_leafNodes, slideLeafBefore]
  · simp [slideFresh, length_linkLegs]
  · rw [recipeSum_eq_zero_of_inl _ fun v hv => by
      simp only [slideNewNodesAfterPlane, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl | rfl | hv | rfl
      · exact ⟨_, rfl⟩
      · exact ⟨_, rfl⟩
      · exact ⟨_, rfl⟩
      · exact T.leafNodes_inl _ v hv
      · exact ⟨_, rfl⟩]

/-- The plane slide of a leaf before the corner of `A` rewrites the leaf with one more strip. -/
theorem slideBeforePlane_grows (m : Macro) (s : Bool) (f : FringeLeaf)
    (ℓA nA rB y₁ y₂ ym hin hmid hout bin bout b₀ g : ℕ) (others : List ℕ) :
    Grows m (T.slideBeforePlane m s f ℓA nA rB y₁ y₂ ym hin hmid hout bin bout b₀ g others)
      (f.links.length + 7) (f.links.length + 7) 0 0 := by
  unfold slideBeforePlane
  refine ((Grows.replaceRegion m _ _ _ _).trans (Grows.rename _ _)).mono ?_ ?_ le_rfl ?_
  · simp [slideNewNodesPlane, length_leafNodes, slideLeaf]
  · simp [slideFresh, length_linkLegs]
  · rw [recipeSum_eq_zero_of_inl _ fun v hv => by
      simp only [slideNewNodesPlane, List.mem_cons] at hv
      rcases hv with rfl | rfl | rfl | rfl | hv
      · exact ⟨_, rfl⟩
      · exact ⟨_, rfl⟩
      · exact ⟨_, rfl⟩
      · exact ⟨_, rfl⟩
      · exact T.leafNodes_inl _ v hv]

/-- A slide after the corner of `U` with its junction. -/
theorem slideAfterJ_grows (m : Macro) (s : Bool) (f : FringeLeaf) (U : SlideSide) (uIn base k e₀ : ℕ) :
    Grows m (T.slideAfterJ m s f U uIn base k e₀) (f.links.length + 9) (f.links.length + 8) 0 5 := by
  unfold slideAfterJ
  exact ((T.slideAfterPlane_grows ..).trans (junctionAfter_grows ..)).mono le_rfl le_rfl le_rfl le_rfl

/-- A slide before the corner of `V` with its junction. -/
theorem slideBeforeJ_grows (m : Macro) (s : Bool) (f' : FringeLeaf) (V : SlideSide) (uIn vIn base k e₀ : ℕ) :
    Grows m (T.slideBeforeJ m s f' V uIn vIn base k e₀) (f'.links.length + 9) (f'.links.length + 8) 0 5 := by
  unfold slideBeforeJ
  exact ((T.slideBeforePlane_grows ..).trans (junctionAfter_grows ..)).mono le_rfl le_rfl le_rfl le_rfl

/-- **The sweep of an interval of leaves of weight at most `L`** grows the drawing by at most the number of leaves
times a multiple of `L` and a constant: every step slides one leaf, or passes it over the rest and slides it. -/
theorem sweep_grows (s : Bool) (base e₀ L : ℕ) : ∀ (n k : ℕ) (fs : List FringeLeaf) (m : Macro) (U V : SlideSide)
    (uIn vIn : ℕ), (fs.map fun f => f.links.length + 2).sum ≤ L →
    Grows m (T.sweep s base e₀ n k fs m U V uIn vIn) (fs.length * (L + 13)) (fs.length * (3 * L + 13))
      (fs.length * (4 * L + 1)) (fs.length * 15) := by
  intro n
  induction n with
  | zero =>
      intro k fs m U V uIn vIn _
      exact (Grows.refl m).mono (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _)
  | succ n ih =>
      intro k fs m U V uIn vIn hL
      rcases fs with _ | ⟨f, rest⟩
      · exact (Grows.refl m).mono (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _)
      have hL' : (rest.map fun f => f.links.length + 2).sum + (f.links.length + 2) ≤ L := by
        simp only [List.map_cons, List.sum_cons] at hL
        omega
      simp only [List.length_cons, add_one_mul]
      by_cases hf : f.shore = s
      · simp only [sweep, hf, ↓reduceIte]
        have g₁ := T.slideAfterJ_grows m s f U uIn base k e₀
        have g₂ := ih (k+1) rest (T.slideAfterJ m s f U uIn base k e₀) { U with y₁ := sweepName base k 0 } V uIn
          vIn (by omega)
        exact (g₁.trans g₂).mono (by omega) (by omega) (by omega) (by omega)
      · simp only [sweep, hf, ↓reduceIte]
        have g₁ := T.passOpt_grows m (!s) (sweepPassName base k rest) rest (linkEnd f.leg f.links) f.hostIn vIn
          f.hostOut (sweepName base k 3) (sweepName base k 4) (sweepName base k 5) e₀
        have hf' := length_passLinks_le rest f.links (sweepName base k 3) (sweepName base k 4) (sweepName base k 5)
        have g₂ := T.slideBeforeJ_grows (T.passOpt m (!s) (sweepPassName base k rest) rest (linkEnd f.leg f.links)
          f.hostIn vIn f.hostOut (sweepName base k 3) (sweepName base k 4) (sweepName base k 5) e₀) s
          (passedLeaf rest f (sweepName base k 3) (sweepName base k 4) (sweepName base k 5) vIn) V uIn vIn base k e₀
        have hs : ((shiftPath f.hostIn f.hostOut (rest.map (renameLeaf (sweepPassName base k rest)))).map
            fun f => f.links.length + 2).sum = (rest.map fun f => f.links.length + 2).sum := by
          rw [sum_shiftPath (fun n => n + 2), sum_renameLeaf (fun n => n + 2)]
        have hn : (shiftPath f.hostIn f.hostOut (rest.map (renameLeaf (sweepPassName base k rest)))).length =
            rest.length := by
          rw [shiftPath_length, List.length_map]
        have g₃ := ih (k+2) (shiftPath f.hostIn f.hostOut (rest.map (renameLeaf (sweepPassName base k rest))))
          (T.slideBeforeJ (T.passOpt m (!s) (sweepPassName base k rest) rest (linkEnd f.leg f.links) f.hostIn vIn
            f.hostOut (sweepName base k 3) (sweepName base k 4) (sweepName base k 5) e₀) s
            (passedLeaf rest f (sweepName base k 3) (sweepName base k 4) (sweepName base k 5) vIn) V uIn vIn base k e₀)
          U { V with y₂ := sweepName base (k+1) 0 } uIn
          (passedLeaf rest f (sweepName base k 3) (sweepName base k 4) (sweepName base k 5) vIn).hostIn (by omega)
        rw [hn] at g₃
        have e : (passedLeaf rest f (sweepName base k 3) (sweepName base k 4) (sweepName base k 5) vIn).links =
            passLinks rest f.links (sweepName base k 3) (sweepName base k 4) (sweepName base k 5) := rfl
        rw [e] at g₂
        exact ((g₁.trans g₂).trans g₃).mono (by omega) (by omega) (by omega) (by omega)

/-- The first half of the preparation of an endpoint: an empty strip and a clearing through the COPY node. -/
theorem sideA_grows (m : Macro) (t : Bool) (ra : ℕ) (others : List ℕ) (La : List StripLink) (base K e₀ : ℕ) :
    Grows m (T.sideA m t ra others La base K e₀) (others.length + 10) (2 * others.length + 5)
      (2 * La.length + 3) 20 := by
  unfold sideA
  have g₁ := T.insertStrip_grows m t ra (sweepName base K 0) (sweepName base K 1) (sweepName base K 2) e₀ others
  have g₂ := T.clearOpt_grows (T.insertStrip m t ra (sweepName base K 0) (sweepName base K 1) (sweepName base K 2) e₀
    others) t (sweepName base K 0) ((sweepName base K 1, sweepName base K 2, ra, false) :: La)
    (clearChainRev base (K+1) others) (sweepName base (K+1) 0)
    (chainOut (sweepName base (K+1) 0) (clearChainRev base (K+1) others)) e₀
  rw [length_clearChainRev, List.length_cons] at g₂
  exact (g₁.trans g₂).mono (by omega) (by omega) (by omega) (by omega)

/-- The second half of the preparation of the endpoint `x`: the bare corner is cleared through the COPY node. -/
theorem sideBX_grows (m : Macro) (t : Bool) (ℓ f : ℕ) (rest : List ℕ) (L : List StripLink) (base K e₀ : ℕ) :
    Grows m (T.sideBX m t ℓ f rest L base K e₀) (rest.length + 9) (2 * rest.length + 4) (2 * L.length + 1) 10 := by
  unfold sideBX
  have g₁ := T.permCopy_grows m (ℓ :: (rest ++ [f])) (f :: ℓ :: rest)
  have g₂ := T.clearOpt_grows (T.permCopy m (ℓ :: (rest ++ [f])) (f :: ℓ :: rest)) t f L
    (clearChainRev base K (ℓ :: rest)) (sweepName base K 0) (chainOut (sweepName base K 0)
      (clearChainRev base K (ℓ :: rest))) e₀
  have g₃ := T.permCopy_grows (T.clearOpt (T.permCopy m (ℓ :: (rest ++ [f])) (f :: ℓ :: rest)) t f L
    (clearChainRev base K (ℓ :: rest)) (sweepName base K 0) (chainOut (sweepName base K 0)
      (clearChainRev base K (ℓ :: rest))) e₀)
    (linkEnd f L :: (clearChainRev base K (ℓ :: rest)).map (·.2.1))
    (sweepName base K (2 * rest.length + 1) :: (((clearChain base K rest.reverse 0).map (·.2.1)).reverse ++
      [linkEnd f L]))
  rw [length_clearChainRev, List.length_cons] at g₂
  exact ((g₁.trans g₂).trans g₃).mono (by omega) (by omega) (by omega) (by omega)

/-- The second half of the preparation of the endpoint `y`: the bare corner is cleared through the COPY node. -/
theorem sideBY_grows (m : Macro) (t : Bool) (ℓ f : ℕ) (rest : List ℕ) (L : List StripLink) (base K e₀ : ℕ) :
    Grows m (T.sideBY m t ℓ f rest L base K e₀) (rest.length + 9) (2 * rest.length + 4) (2 * L.length + 1) 10 := by
  unfold sideBY
  have g₁ := T.permCopy_grows m (ℓ :: f :: rest) (f :: (rest ++ [ℓ]))
  have g₂ := T.clearOpt_grows (T.permCopy m (ℓ :: f :: rest) (f :: (rest ++ [ℓ]))) t f L
    (clearChainRev base K (rest ++ [ℓ])) (sweepName base K 0) (chainOut (sweepName base K 0)
      (clearChainRev base K (rest ++ [ℓ]))) e₀
  have g₃ := T.permCopy_grows (T.clearOpt (T.permCopy m (ℓ :: f :: rest) (f :: (rest ++ [ℓ]))) t f L
    (clearChainRev base K (rest ++ [ℓ])) (sweepName base K 0) (chainOut (sweepName base K 0)
      (clearChainRev base K (rest ++ [ℓ]))) e₀)
    (linkEnd f L :: (clearChainRev base K (rest ++ [ℓ])).map (·.2.1))
    (sweepName base K 1 :: linkEnd f L :: ((clearChain base K rest.reverse 2).map (·.2.1)).reverse)
  rw [length_clearChainRev, List.length_append, List.length_singleton] at g₂
  exact ((g₁.trans g₂).trans g₃).mono (by omega) (by omega) (by omega) (by omega)

/-- The deletion of the face replaces its four nodes by the two COPY nodes. -/
theorem deleteFace_grows (m : Macro) (s : Bool) (ℓA ℓQ h₁ h₂ : ℕ) (ox oy : List ℕ) :
    Grows m (T.deleteFace m s ℓA ℓQ h₁ h₂ ox oy) 2 0 0 0 := by
  unfold deleteFace
  refine (Grows.replaceRegion m _ _ _ _).mono (by simp) (by simp) le_rfl ?_
  rw [recipeSum_eq_zero_of_inl _ fun v hv => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl <;> exact ⟨_, rfl⟩]

/-- **The closing of the face**: the clearings of the two endpoints and the deletion of the face. -/
theorem closeFace_grows (m : Macro) (s : Bool) (U V : SlideSide) (uIn w base k e₀ : ℕ) :
    Grows m (T.closeFace m s U V uIn w base k e₀) (U.others.length + V.others.length + 16)
      (2 * (U.others.length + V.others.length) + 8) 6 20 := by
  unfold closeFace
  have g₁ := T.clearOpt_grows m (!s) V.n [(V.y₁,V.y₂,V.ℓ,false)] (clearChain base k (V.others ++ [V.r]) 0)
    (sweepName base k 0) (chainOut (sweepName base k 0) (clearChain base k (V.others ++ [V.r]) 0)) e₀
  have g₂ := T.clearOpt_grows (T.clearOpt m (!s) V.n [(V.y₁,V.y₂,V.ℓ,false)]
    (clearChain base k (V.others ++ [V.r]) 0) (sweepName base k 0)
    (chainOut (sweepName base k 0) (clearChain base k (V.others ++ [V.r]) 0)) e₀) s U.n [(U.y₁,U.y₂,U.ℓ,false)]
    (clearChain base (k+1) (U.r :: U.others) 0) (sweepName base (k+1) 0)
    (chainOut (sweepName base (k+1) 0) (clearChain base (k+1) (U.r :: U.others) 0)) e₀
  have g₃ := T.deleteFace_grows (T.clearOpt (T.clearOpt m (!s) V.n [(V.y₁,V.y₂,V.ℓ,false)]
      (clearChain base k (V.others ++ [V.r]) 0) (sweepName base k 0)
      (chainOut (sweepName base k 0) (clearChain base k (V.others ++ [V.r]) 0)) e₀) s U.n [(U.y₁,U.y₂,U.ℓ,false)]
      (clearChain base (k+1) (U.r :: U.others) 0) (sweepName base (k+1) 0)
      (chainOut (sweepName base (k+1) 0) (clearChain base (k+1) (U.r :: U.others) 0)) e₀)
    (!s) V.ℓ U.ℓ uIn w ((clearChain base k (V.others ++ [V.r]) 0).map (·.2.1))
    ((clearChain base (k+1) (U.r :: U.others) 0).map (·.2.1))
  simp only [length_clearChain, List.length_append, List.length_cons, List.length_nil] at g₁ g₂
  exact ((g₁.trans g₂).trans g₃).mono (by omega) (by omega) (by omega) (by omega)


/-- The material read by the preparation of the black bigon move: the passed leaves of `d`, the other legs at the two
vertices and the stems of `d`, `e = face d` and the two bare corners. -/
def tag1PrepCount (M : LiveMap) (legs : ℕ → List ℕ) (root : ℕ → ℕ) (stem : ℕ → List StripLink)
    (fringe : ℕ → List FringeLeaf) (d : ℕ) : ℕ :=
  ((fringe d).map fun f => f.links.length + 2).sum + (tag1OthersX M legs root d).length +
    (tag1OthersY M legs root d).length + (stem d).length + (stem (M.face d)).length +
    (stem (M.rotBefore (M.pair (M.face d)))).length + (stem (M.rot (M.rot (M.face d)))).length + 20

/-- **The preparation of the black bigon move** grows the drawing by at most four times the material it reads. -/
theorem tag1Prepare_grows (M : LiveMap) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ) (root : ℕ → ℕ)
    (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf) (d b : ℕ) (m : Macro) :
    Grows m (T.tag1Prepare M hostIn legs root stem fringe d b m) (4 * tag1PrepCount M legs root stem fringe d)
      (4 * tag1PrepCount M legs root stem fringe d) (4 * tag1PrepCount M legs root stem fringe d)
      (4 * tag1PrepCount M legs root stem fringe d) := by
  dsimp only [tag1Prepare]
  refine ((((((((((Grows.extendWords m [WordNode.empty]).trans (T.insertHostCopy_grows _ _ _ _ _ _)).trans
    (T.insertHostCopy_grows _ _ _ _ _ _)).trans (T.permCopy_grows _ _ _)).trans (T.permCopy_grows _ _ _)).trans
    (T.passOpt_grows _ _ _ _ _ _ _ _ _ _ _ _)).trans (T.sideA_grows _ _ _ _ _ _ _ _)).trans
    (T.sideBX_grows _ _ _ _ _ _ _ _ _)).trans (T.sideA_grows _ _ _ _ _ _ _ _)).trans
    (T.sideBY_grows _ _ _ _ _ _ _ _ _)).mono ?_ ?_ ?_ ?_ <;>
  · have hLa := length_passLinks_le (fringe d) (stem d) (sweepName b 0 0) (sweepName b 0 1) (sweepName b 0 2)
    simp only [List.length_append, List.length_cons, List.length_nil, List.length_reverse, List.length_map,
      length_clearChain, tag1PrepCount]
    omega

/-- The `X` side has as many other ribbons as the move. -/
theorem tag1SideX_others_length (M : LiveMap) (legs : ℕ → List ℕ) (root : ℕ → ℕ) (stem : ℕ → List StripLink)
    (fringe : ℕ → List FringeLeaf) (d b : ℕ) :
    (tag1SideX M legs root stem fringe d b).others.length = (tag1OthersX M legs root d).length := by
  simp [tag1SideX, length_clearChain]

/-- The `Y` side has as many other ribbons as the move. -/
theorem tag1SideY_others_length (M : LiveMap) (legs : ℕ → List ℕ) (root : ℕ → ℕ) (stem : ℕ → List StripLink)
    (d b : ℕ) : (tag1SideY M legs root stem d b).others.length = (tag1OthersY M legs root d).length := by
  simp [tag1SideY, length_clearChain]

/-- The bound on the growth of the drawing by the black bigon move: the leaves of the interval plus four, times a
multiple of the weight of the interval and of the material read by the preparation. -/
def tag1GrowBound (M : LiveMap) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ) (root : ℕ → ℕ) (stem : ℕ → List StripLink)
    (fringe : ℕ → List FringeLeaf) (d b : ℕ) : ℕ :=
  ((tag1Interval M hostIn fringe d b).length + 4) *
    (4 * ((tag1Interval M hostIn fringe d b).map fun f => f.links.length + 2).sum +
      4 * tag1PrepCount M legs root stem fringe d + 30)

/-- If `k ≤ Z` and `A ≤ 4 * Z`, then `A + N * k ≤ (N + 4) * Z`. -/
theorem le_grow_bound {N Z A k : ℕ} (hk : k ≤ Z) (hA : A ≤ 4 * Z) : A + N * k ≤ (N + 4) * Z := by
  have h := Nat.mul_le_mul_left N hk
  rw [add_mul]
  omega

/-- **The black bigon move grows the drawing** by at most `tag1GrowBound` nodes, ribbons, words and constructors. -/
theorem tag1Write_grows (M : LiveMap) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ) (root : ℕ → ℕ)
    (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf) (d b : ℕ) (m : Macro) :
    Grows m (T.tag1Write M hostIn legs root stem fringe d b m) (tag1GrowBound M hostIn legs root stem fringe d b)
      (tag1GrowBound M hostIn legs root stem fringe d b) (tag1GrowBound M hostIn legs root stem fringe d b)
      (tag1GrowBound M hostIn legs root stem fringe d b) := by
  dsimp only [tag1Write]
  obtain ⟨-, eU, -, eV⟩ := sweepEnd_sides (M.shore (M.face d)) b (tag1Interval M hostIn fringe d b).length 8
    (tag1Interval M hostIn fringe d b) (tag1SideY M legs root stem d b) (tag1SideX M legs root stem fringe d b)
    (hostName (M.name (M.face d))) (passIn (fringe d) (hostIn d) (hostName (M.name d)))
  have hY : (tag1OthersX M legs root d).length + (tag1OthersY M legs root d).length + 20 ≤
      tag1PrepCount M legs root stem fringe d := by
    unfold tag1PrepCount
    omega
  refine (((((T.tag1Prepare_grows M hostIn legs root stem fringe d b m).trans
    (T.sweep_grows _ _ _ _ _ _ _ _ _ _ _ _ le_rfl)).trans (T.closeFace_grows _ _ _ _ _ _ _ _ _)).trans
    (Grows.mergeRegion _ _ _ _)).trans (Grows.mergeRegion _ _ _ _)).mono ?_ ?_ ?_ ?_ <;>
    (try rw [eU, eV, tag1SideX_others_length, tag1SideY_others_length]) <;> unfold tag1GrowBound
  · have := le_grow_bound (N := (tag1Interval M hostIn fringe d b).length)
      (Z := 4 * ((tag1Interval M hostIn fringe d b).map fun f => f.links.length + 2).sum +
        4 * tag1PrepCount M legs root stem fringe d + 30)
      (A := 4 * tag1PrepCount M legs root stem fringe d + ((tag1OthersY M legs root d).length +
        (tag1OthersX M legs root d).length + 16))
      (show ((tag1Interval M hostIn fringe d b).map fun f => f.links.length + 2).sum + 13 ≤ _ by omega) (by omega)
    omega
  · have := le_grow_bound (N := (tag1Interval M hostIn fringe d b).length)
      (Z := 4 * ((tag1Interval M hostIn fringe d b).map fun f => f.links.length + 2).sum +
        4 * tag1PrepCount M legs root stem fringe d + 30)
      (A := 4 * tag1PrepCount M legs root stem fringe d + (2 * ((tag1OthersY M legs root d).length +
        (tag1OthersX M legs root d).length) + 8))
      (show 3 * ((tag1Interval M hostIn fringe d b).map fun f => f.links.length + 2).sum + 13 ≤ _ by omega)
      (by omega)
    omega
  · have := le_grow_bound (N := (tag1Interval M hostIn fringe d b).length)
      (Z := 4 * ((tag1Interval M hostIn fringe d b).map fun f => f.links.length + 2).sum +
        4 * tag1PrepCount M legs root stem fringe d + 30)
      (A := 4 * tag1PrepCount M legs root stem fringe d + 6)
      (show 4 * ((tag1Interval M hostIn fringe d b).map fun f => f.links.length + 2).sum + 1 ≤ _ by omega)
      (by omega)
    omega
  · have := le_grow_bound (N := (tag1Interval M hostIn fringe d b).length)
      (Z := 4 * ((tag1Interval M hostIn fringe d b).map fun f => f.links.length + 2).sum +
        4 * tag1PrepCount M legs root stem fringe d + 30)
      (A := 4 * tag1PrepCount M legs root stem fringe d + 20) (show 15 ≤ _ by omega) (by omega)
    omega

end ReplayTable

end SymPlGH.Record.Direct
