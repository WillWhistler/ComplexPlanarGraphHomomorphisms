module

public import SymPlGH.Even.Direct.Tag1Grows
public import SymPlGH.Even.Direct.Leaf.LeafDigonState

/-!
# The growth of the drawing through the move of tag 2

Lemmas 14.9, 14.11 and 14.23 (the count). Every step
of the writers of the black leaf petal replaces a few nodes by a few others and adds a few fresh ribbons (`Grows`): the
contraction of a chain at a COPY node of one leg, the preparation of an endpoint of degree two, a graft of a leaf before
or after a corner (the leaf with one more strip), the deletion of a corner reading its own host ribbon or of a lone
corner, and the closings by the endpoints that received grafts. So the sweep of an interval of `N` leaves of weight at
most `L` grows the drawing by at most `N` times a multiple of `L` and a constant (`sweep2_grows`, `sweepT_grows`), and
each writer by at most `tag2GrowBound`, the product of the leaves of the interval plus four with a multiple of the
weight of the interval and of the material read by the preparation (`tag2Write_grows`, `tag2WriteBare_grows`,
`tag2WriteDigon_grows`, `tag2WriteHub_grows`).
-/

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Record.Direct.LiveMap SymPlGH.Record.Direct.ReplayTable

/-- The sides after the sweep of the black leaf petal: the endpoint at the hub keeps its other legs, the endpoint at
the leaf gains at most one leg per leaf. -/
theorem sweepEnd2_othersCount (s : Bool) (base : ℕ) : ∀ (n k : ℕ) (fs : List FringeLeaf) (U : SlideSide) (V : GraftSide)
    (vIn : ℕ), (sweepEnd2 s base n k fs U V vIn).1.others = U.others ∧
      (sweepEnd2 s base n k fs U V vIn).2.1.others.length ≤ V.others.length + fs.length
  | 0, _, _, _, _, _ => ⟨rfl, Nat.le_add_right _ _⟩
  | _ + 1, _, [], _, _, _ => ⟨rfl, Nat.le_add_right _ _⟩
  | n + 1, k, f :: rest, U, V, vIn => by
      simp only [sweepEnd2]
      split_ifs
      · obtain ⟨h₂, h₃⟩ := sweepEnd2_othersCount s base n (k+1) rest { U with y₁ := sweepName base k 0 } V vIn
        exact ⟨h₂, h₃.trans (by simp)⟩
      · obtain ⟨h₂, h₃⟩ := sweepEnd2_othersCount s base n (k+2)
          (shiftPath f.hostIn f.hostOut (rest.map (renameLeaf (sweepPassName base k rest)))) U
          { V with y₂ := sweepName base (k+1) 0, others := V.others ++ [sweepName base (k+1) 1] }
          (passedLeaf rest f (sweepName base k 3) (sweepName base k 4) (sweepName base k 5) vIn).hostIn
        refine ⟨h₂, h₃.trans ?_⟩
        simp [shiftPath_length]
        omega

/-- The sides after the sweep of the digon gain at most one leg per leaf together. -/
theorem sweepEndT_others (s : Bool) (base : ℕ) : ∀ (n k : ℕ) (fs : List FringeLeaf) (U V : GraftSide) (uOut vIn : ℕ),
    (sweepEndT s base n k fs U V uOut vIn).1.others.length + (sweepEndT s base n k fs U V uOut vIn).2.1.others.length ≤
      U.others.length + V.others.length + fs.length
  | 0, _, _, _, _, _, _ => Nat.le_add_right _ _
  | _ + 1, _, [], _, _, _, _ => Nat.le_add_right _ _
  | n + 1, k, f :: rest, U, V, uOut, vIn => by
      simp only [sweepEndT]
      split_ifs
      · refine (sweepEndT_others s base n (k+1) rest
          { U with y₁ := sweepName base k 0, others := sweepName base k 1 :: U.others } V f.hostOut vIn).trans ?_
        simp
        omega
      · refine (sweepEndT_others s base n (k+2)
          (shiftPath f.hostIn f.hostOut (rest.map (renameLeaf (sweepPassName base k rest)))) U
          { V with y₂ := sweepName base (k+1) 0, others := V.others ++ [sweepName base (k+1) 1] } uOut
          (passedLeaf rest f (sweepName base k 3) (sweepName base k 4) (sweepName base k 5) vIn).hostIn).trans ?_
        simp [shiftPath_length]
        omega

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- The contraction of a chain at a COPY node of one leg adds one node. -/
theorem dropChain_grows (m : Macro) (s : Bool) (r₀ : ℕ) (links : List StripLink) :
    Grows m (T.dropChain m s r₀ links) 1 0 0 0 := by
  have g := Grows.mergeRegion m (copyNode T.L [r₀] :: linkNodes (T.strip s) r₀ links) (linkLegs r₀ links).dropLast
    (chainPairs links)
  refine ⟨?_, g.ribbons, g.words, ?_⟩
  · have := g.nodes
    simp only [dropChain, List.length_append, List.length_singleton]
    omega
  · have := g.recipes
    simp only [dropChain, recipeSum, nodeSum_append]
    have h0 : nodeSum MacroVertex.recipeCount [copyNode T.L [linkEnd r₀ links]] = 0 := by
      simp [nodeSum, copyNode, MacroVertex.recipeCount]
    unfold recipeSum at this
    omega

/-- The preparation of an endpoint of degree two: the contraction of its chain and an empty strip. -/
theorem leafPrepare_grows (m : Macro) (s : Bool) (r : ℕ) (La : List StripLink) (base K₀ e₀ : ℕ) :
    Grows m (T.leafPrepare m s r La base K₀ e₀) 5 3 0 10 := by
  unfold leafPrepare
  exact ((T.dropChain_grows m s r La).trans (T.insertStrip_grows _ _ _ _ _ _ _ _)).mono le_rfl le_rfl le_rfl le_rfl

/-- A graft of a leaf before the corner of `A` rewrites the leaf with one more strip. -/
theorem graftBefore_grows (m : Macro) (s : Bool) (f : FringeLeaf) (ℓA nA y₁ y₂ ym hin hmid hout g : ℕ)
    (others : List ℕ) :
    Grows m (T.graftBefore m s f ℓA nA y₁ y₂ ym hin hmid hout g others) (f.links.length + 5) (f.links.length + 5)
      0 0 := by
  unfold graftBefore
  refine (Grows.replaceRegion m _ _ _ _).mono ?_ ?_ le_rfl ?_
  · simp [graftBeforeNew, graftNodes, length_linkNodes]
  · simp [graftFresh, length_linkLegs]
  · rw [recipeSum_eq_zero_of_inl _ fun v hv => by
      simp only [graftBeforeNew, graftNodes, List.mem_cons] at hv
      rcases hv with rfl | rfl | rfl | rfl | hv
      · exact ⟨_, rfl⟩
      · exact ⟨_, rfl⟩
      · exact ⟨_, rfl⟩
      · exact ⟨_, rfl⟩
      · exact ⟨_, linkNodes_fst_inl _ _ _ v hv⟩]

/-- A graft of a leaf after the corner of `A` rewrites the leaf with one more strip. -/
theorem graftAfter_grows (m : Macro) (s : Bool) (f : FringeLeaf) (ℓA nA y₁ y₂ ym hin hmid hout g : ℕ)
    (others : List ℕ) :
    Grows m (T.graftAfter m s f ℓA nA y₁ y₂ ym hin hmid hout g others) (f.links.length + 5) (f.links.length + 5)
      0 0 := by
  unfold graftAfter
  refine (Grows.replaceRegion m _ _ _ _).mono ?_ ?_ le_rfl ?_
  · simp [graftAfterNew, graftNodes, length_linkNodes]
  · simp [graftFresh, length_linkLegs]
  · rw [recipeSum_eq_zero_of_inl _ fun v hv => by
      simp only [graftAfterNew, graftNodes, List.mem_cons] at hv
      rcases hv with rfl | rfl | rfl | rfl | hv
      · exact ⟨_, rfl⟩
      · exact ⟨_, rfl⟩
      · exact ⟨_, rfl⟩
      · exact ⟨_, rfl⟩
      · exact ⟨_, linkNodes_fst_inl _ _ _ v hv⟩]

/-- The deletion of a corner that reads its own host ribbon leaves the COPY node on the other legs. -/
theorem deleteLoop_grows (m : Macro) (s : Bool) (ℓA h : ℕ) (ox : List ℕ) :
    Grows m (T.deleteLoop m s ℓA h ox) 1 0 0 0 := by
  unfold deleteLoop
  refine (Grows.replaceRegion m _ _ _ _).mono (by simp) (by simp) le_rfl ?_
  rw [recipeSum_eq_zero_of_inl _ fun v hv => by
    rw [List.mem_singleton] at hv
    subst hv
    exact ⟨_, rfl⟩]

/-- The deletion of a lone corner with its COPY node adds nothing. -/
theorem deleteLoneCorner_grows (m : Macro) (s : Bool) (ℓA h : ℕ) :
    Grows m (T.deleteLoneCorner m s ℓA h) 0 0 0 0 := by
  unfold deleteLoneCorner
  exact (Grows.replaceRegion m _ _ _ _).mono (by simp) (by simp) le_rfl (by simp [recipeSum, nodeSum])

/-- The closing of an endpoint on its host loop: the clearing of its stem and the deletion of its corner. -/
theorem closeLoopSide_grows (m : Macro) (t : Bool) (B : GraftSide) (a base K₀ e₀ : ℕ) :
    Grows m (T.closeLoopSide m t B a base K₀ e₀) (B.others.length + 7) (2 * B.others.length + 2) 3 10 := by
  unfold closeLoopSide
  have g₁ := T.clearOpt_grows m t B.n [(B.y₁, B.y₂, B.ℓ, false)] (clearChain base K₀ B.others 0)
    (sweepName base K₀ 0) (chainOut (sweepName base K₀ 0) (clearChain base K₀ B.others 0)) e₀
  have g₂ := T.deleteLoop_grows (T.clearOpt m t B.n [(B.y₁, B.y₂, B.ℓ, false)] (clearChain base K₀ B.others 0)
    (sweepName base K₀ 0) (chainOut (sweepName base K₀ 0) (clearChain base K₀ B.others 0)) e₀) t B.ℓ a
    ((clearChain base K₀ B.others 0).map (·.2.1))
  simp only [length_clearChain, List.length_cons, List.length_nil] at g₁
  exact (g₁.trans g₂).mono (by omega) (by omega) (by omega) (by omega)

/-- **The closing of the black leaf petal with grafts**: the clearings of the two endpoints and the deletion of the
face. -/
theorem close2_grows (m : Macro) (s : Bool) (U : SlideSide) (V : GraftSide) (uIn w base k e₀ : ℕ) :
    Grows m (T.close2 m s U V uIn w base k e₀) (U.others.length + V.others.length + 16)
      (2 * (U.others.length + V.others.length) + 8) 6 20 := by
  unfold close2
  have g₁ := T.clearOpt_grows m (!s) V.n [(V.y₁, V.y₂, V.ℓ, false)] (clearChain base k V.others 0)
    (sweepName base k 0) (chainOut (sweepName base k 0) (clearChain base k V.others 0)) e₀
  have g₂ := T.clearOpt_grows (T.clearOpt m (!s) V.n [(V.y₁, V.y₂, V.ℓ, false)] (clearChain base k V.others 0)
    (sweepName base k 0) (chainOut (sweepName base k 0) (clearChain base k V.others 0)) e₀) s U.n
    [(U.y₁, U.y₂, U.ℓ, false)] (clearChain base (k+1) (U.r :: U.others) 0) (sweepName base (k+1) 0)
    (chainOut (sweepName base (k+1) 0) (clearChain base (k+1) (U.r :: U.others) 0)) e₀
  have g₃ := T.deleteFace_grows (T.clearOpt (T.clearOpt m (!s) V.n [(V.y₁, V.y₂, V.ℓ, false)]
      (clearChain base k V.others 0) (sweepName base k 0)
      (chainOut (sweepName base k 0) (clearChain base k V.others 0)) e₀) s U.n [(U.y₁, U.y₂, U.ℓ, false)]
      (clearChain base (k+1) (U.r :: U.others) 0) (sweepName base (k+1) 0)
      (chainOut (sweepName base (k+1) 0) (clearChain base (k+1) (U.r :: U.others) 0)) e₀)
    (!s) V.ℓ U.ℓ uIn w ((clearChain base k V.others 0).map (·.2.1))
    ((clearChain base (k+1) (U.r :: U.others) 0).map (·.2.1))
  simp only [length_clearChain, List.length_cons, List.length_nil] at g₁ g₂
  exact ((g₁.trans g₂).trans g₃).mono (by omega) (by omega) (by omega) (by omega)

/-- **The closing of the black leaf petal without grafts**: the merge of the endpoint at the leaf into the host
identity, the clearing of the endpoint at the hub and the deletion of its corner. -/
theorem closeBare_grows (m : Macro) (s : Bool) (U : SlideSide) (V : GraftSide) (uIn w base k e₀ : ℕ) :
    Grows m (T.closeBare m s U V uIn w base k e₀) (U.others.length + 8) (2 * U.others.length + 4) 3 10 := by
  unfold closeBare
  have g₀ := Grows.mergeRegion m (T.stemRegion (!s) V.n w uIn [(V.y₁, V.y₂, V.ℓ, false)])
    (linkLegs V.n [(V.y₁, V.y₂, V.ℓ, false)]) (stemPairs w uIn [(V.y₁, V.y₂, V.ℓ, false)])
  have g₁ := T.clearOpt_grows (m.mergeRegion (T.stemRegion (!s) V.n w uIn [(V.y₁, V.y₂, V.ℓ, false)])
      (linkLegs V.n [(V.y₁, V.y₂, V.ℓ, false)]) (stemPairs w uIn [(V.y₁, V.y₂, V.ℓ, false)])) s U.n
    [(U.y₁, U.y₂, U.ℓ, false)] (clearChain base k (U.r :: U.others) 0) (sweepName base k 0)
    (chainOut (sweepName base k 0) (clearChain base k (U.r :: U.others) 0)) e₀
  have g₂ := T.deleteLoop_grows (T.clearOpt (m.mergeRegion (T.stemRegion (!s) V.n w uIn [(V.y₁, V.y₂, V.ℓ, false)])
      (linkLegs V.n [(V.y₁, V.y₂, V.ℓ, false)]) (stemPairs w uIn [(V.y₁, V.y₂, V.ℓ, false)])) s U.n
      [(U.y₁, U.y₂, U.ℓ, false)] (clearChain base k (U.r :: U.others) 0) (sweepName base k 0)
      (chainOut (sweepName base k 0) (clearChain base k (U.r :: U.others) 0)) e₀) s U.ℓ w
    ((clearChain base k (U.r :: U.others) 0).map (·.2.1))
  simp only [length_clearChain, List.length_cons, List.length_nil] at g₁
  exact ((g₀.trans g₁).trans g₂).mono (by omega) (by omega) (by omega) (by omega)

/-- **The closing of the digon** by the endpoints that received grafts. -/
theorem closeDigon_grows (m : Macro) (s : Bool) (U V : GraftSide) (uIn w base k e₀ : ℕ) :
    Grows m (T.closeDigon m s U V uIn w base k e₀) (U.others.length + V.others.length + 16)
      (2 * (U.others.length + V.others.length) + 8) 6 20 := by
  unfold closeDigon closeDigonNone closeDigonU closeDigonV closeDigonBoth
  split_ifs
  · exact (((Grows.mergeRegion _ _ _ _).trans (T.dropChain_grows _ _ _ _)).trans
      (T.deleteLoneCorner_grows _ _ _ _)).mono (by omega) (by omega) (by omega) (by omega)
  · exact ((Grows.mergeRegion _ _ _ _).trans (T.closeLoopSide_grows _ _ _ _ _ _ _)).mono (by omega) (by omega)
      (by omega) (by omega)
  · exact ((Grows.mergeRegion _ _ _ _).trans (T.closeLoopSide_grows _ _ _ _ _ _ _)).mono (by omega) (by omega)
      (by omega) (by omega)
  · have g₁ := T.clearOpt_grows m (!s) V.n [(V.y₁, V.y₂, V.ℓ, false)] (clearChain base k V.others 0)
      (sweepName base k 0) (chainOut (sweepName base k 0) (clearChain base k V.others 0)) e₀
    have g₂ := T.clearOpt_grows (T.clearOpt m (!s) V.n [(V.y₁, V.y₂, V.ℓ, false)] (clearChain base k V.others 0)
      (sweepName base k 0) (chainOut (sweepName base k 0) (clearChain base k V.others 0)) e₀) s U.n
      [(U.y₁, U.y₂, U.ℓ, false)] (clearChain base (k+1) U.others 0) (sweepName base (k+1) 0)
      (chainOut (sweepName base (k+1) 0) (clearChain base (k+1) U.others 0)) e₀
    have g₃ := T.deleteFace_grows (T.clearOpt (T.clearOpt m (!s) V.n [(V.y₁, V.y₂, V.ℓ, false)]
        (clearChain base k V.others 0) (sweepName base k 0)
        (chainOut (sweepName base k 0) (clearChain base k V.others 0)) e₀) s U.n [(U.y₁, U.y₂, U.ℓ, false)]
        (clearChain base (k+1) U.others 0) (sweepName base (k+1) 0)
        (chainOut (sweepName base (k+1) 0) (clearChain base (k+1) U.others 0)) e₀)
      (!s) V.ℓ U.ℓ uIn w ((clearChain base k V.others 0).map (·.2.1))
      ((clearChain base (k+1) U.others 0).map (·.2.1))
    simp only [length_clearChain, List.length_cons, List.length_nil] at g₁ g₂
    exact ((g₁.trans g₂).trans g₃).mono (by omega) (by omega) (by omega) (by omega)

/-- **The sweep of the black leaf petal over an interval of leaves of weight at most `L`** grows the drawing by at most
the number of leaves times a multiple of `L` and a constant: every step slides one leaf, or passes it over the rest
and grafts it. -/
theorem sweep2_grows (s : Bool) (base e₀ L : ℕ) : ∀ (n k : ℕ) (fs : List FringeLeaf) (m : Macro) (U : SlideSide)
    (V : GraftSide) (uIn vIn : ℕ), (fs.map fun f => f.links.length + 2).sum ≤ L →
    Grows m (T.sweep2 s base e₀ n k fs m U V uIn vIn) (fs.length * (L + 13)) (fs.length * (3 * L + 13))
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
      · simp only [sweep2, hf, ↓reduceIte]
        have g₁ := T.slideAfterJ_grows m s f U uIn base k e₀
        have g₂ := ih (k+1) rest (T.slideAfterJ m s f U uIn base k e₀) { U with y₁ := sweepName base k 0 } V uIn
          vIn (by omega)
        exact (g₁.trans g₂).mono (by omega) (by omega) (by omega) (by omega)
      · simp only [sweep2, hf, ↓reduceIte]
        have g₁ := T.passOpt_grows m (!s) (sweepPassName base k rest) rest (linkEnd f.leg f.links) f.hostIn vIn
          f.hostOut (sweepName base k 3) (sweepName base k 4) (sweepName base k 5) e₀
        have hf' := length_passLinks_le rest f.links (sweepName base k 3) (sweepName base k 4) (sweepName base k 5)
        have g₂ := T.graftBefore_grows (T.passOpt m (!s) (sweepPassName base k rest) rest (linkEnd f.leg f.links)
          f.hostIn vIn f.hostOut (sweepName base k 3) (sweepName base k 4) (sweepName base k 5) e₀) (!s)
          (passedLeaf rest f (sweepName base k 3) (sweepName base k 4) (sweepName base k 5) vIn) V.ℓ V.n V.y₁ V.y₂
          (sweepName base (k+1) 0)
          (passedLeaf rest f (sweepName base k 3) (sweepName base k 4) (sweepName base k 5) vIn).hostIn vIn uIn
          (sweepName base (k+1) 1) V.others
        have hs : ((shiftPath f.hostIn f.hostOut (rest.map (renameLeaf (sweepPassName base k rest)))).map
            fun f => f.links.length + 2).sum = (rest.map fun f => f.links.length + 2).sum := by
          rw [sum_shiftPath (fun n => n + 2), sum_renameLeaf (fun n => n + 2)]
        have hn : (shiftPath f.hostIn f.hostOut (rest.map (renameLeaf (sweepPassName base k rest)))).length =
            rest.length := by
          rw [shiftPath_length, List.length_map]
        have g₃ := ih (k+2) (shiftPath f.hostIn f.hostOut (rest.map (renameLeaf (sweepPassName base k rest))))
          (T.graftBefore (T.passOpt m (!s) (sweepPassName base k rest) rest (linkEnd f.leg f.links) f.hostIn vIn
            f.hostOut (sweepName base k 3) (sweepName base k 4) (sweepName base k 5) e₀) (!s)
            (passedLeaf rest f (sweepName base k 3) (sweepName base k 4) (sweepName base k 5) vIn) V.ℓ V.n V.y₁ V.y₂
            (sweepName base (k+1) 0)
            (passedLeaf rest f (sweepName base k 3) (sweepName base k 4) (sweepName base k 5) vIn).hostIn vIn uIn
            (sweepName base (k+1) 1) V.others)
          U { V with y₂ := sweepName base (k+1) 0, others := V.others ++ [sweepName base (k+1) 1] } uIn
          (passedLeaf rest f (sweepName base k 3) (sweepName base k 4) (sweepName base k 5) vIn).hostIn (by omega)
        rw [hn] at g₃
        have e : (passedLeaf rest f (sweepName base k 3) (sweepName base k 4) (sweepName base k 5) vIn).links =
            passLinks rest f.links (sweepName base k 3) (sweepName base k 4) (sweepName base k 5) := rfl
        rw [e] at g₂
        exact ((g₁.trans g₂).trans g₃).mono (by omega) (by omega) (by omega) (by omega)

/-- **The sweep of the digon over an interval of leaves of weight at most `L`** grows the drawing by at most the number
of leaves times a multiple of `L` and a constant: every step grafts one leaf, or passes it over the rest and grafts
it. -/
theorem sweepT_grows (s : Bool) (base e₀ L : ℕ) : ∀ (n k : ℕ) (fs : List FringeLeaf) (m : Macro) (U V : GraftSide)
    (uIn vIn : ℕ), (fs.map fun f => f.links.length + 2).sum ≤ L →
    Grows m (T.sweepT s base e₀ n k fs m U V uIn vIn) (fs.length * (L + 13)) (fs.length * (3 * L + 13))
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
      · simp only [sweepT, hf, ↓reduceIte]
        have g₁ := T.graftAfter_grows m s f U.ℓ U.n U.y₁ U.y₂ (sweepName base k 0) uIn f.hostIn f.hostOut
          (sweepName base k 1) U.others
        have g₂ := ih (k+1) rest (T.graftAfter m s f U.ℓ U.n U.y₁ U.y₂ (sweepName base k 0) uIn f.hostIn f.hostOut
          (sweepName base k 1) U.others) { U with y₁ := sweepName base k 0, others := sweepName base k 1 :: U.others }
          V uIn vIn (by omega)
        exact (g₁.trans g₂).mono (by omega) (by omega) (by omega) (by omega)
      · simp only [sweepT, hf, ↓reduceIte]
        have g₁ := T.passOpt_grows m (!s) (sweepPassName base k rest) rest (linkEnd f.leg f.links) f.hostIn vIn
          f.hostOut (sweepName base k 3) (sweepName base k 4) (sweepName base k 5) e₀
        have hf' := length_passLinks_le rest f.links (sweepName base k 3) (sweepName base k 4) (sweepName base k 5)
        have g₂ := T.graftBefore_grows (T.passOpt m (!s) (sweepPassName base k rest) rest (linkEnd f.leg f.links)
          f.hostIn vIn f.hostOut (sweepName base k 3) (sweepName base k 4) (sweepName base k 5) e₀) (!s)
          (passedLeaf rest f (sweepName base k 3) (sweepName base k 4) (sweepName base k 5) vIn) V.ℓ V.n V.y₁ V.y₂
          (sweepName base (k+1) 0)
          (passedLeaf rest f (sweepName base k 3) (sweepName base k 4) (sweepName base k 5) vIn).hostIn vIn uIn
          (sweepName base (k+1) 1) V.others
        have hn : (shiftPath f.hostIn f.hostOut (rest.map (renameLeaf (sweepPassName base k rest)))).length =
            rest.length := by
          rw [shiftPath_length, List.length_map]
        have hs : ((shiftPath f.hostIn f.hostOut (rest.map (renameLeaf (sweepPassName base k rest)))).map
            fun f => f.links.length + 2).sum = (rest.map fun f => f.links.length + 2).sum := by
          rw [sum_shiftPath (fun n => n + 2), sum_renameLeaf (fun n => n + 2)]
        have g₃ := ih (k+2) (shiftPath f.hostIn f.hostOut (rest.map (renameLeaf (sweepPassName base k rest))))
          (T.graftBefore (T.passOpt m (!s) (sweepPassName base k rest) rest (linkEnd f.leg f.links) f.hostIn vIn
            f.hostOut (sweepName base k 3) (sweepName base k 4) (sweepName base k 5) e₀) (!s)
            (passedLeaf rest f (sweepName base k 3) (sweepName base k 4) (sweepName base k 5) vIn) V.ℓ V.n V.y₁ V.y₂
            (sweepName base (k+1) 0)
            (passedLeaf rest f (sweepName base k 3) (sweepName base k 4) (sweepName base k 5) vIn).hostIn vIn uIn
            (sweepName base (k+1) 1) V.others)
          U { V with y₂ := sweepName base (k+1) 0, others := V.others ++ [sweepName base (k+1) 1] } uIn
          (passedLeaf rest f (sweepName base k 3) (sweepName base k 4) (sweepName base k 5) vIn).hostIn (by omega)
        rw [hn] at g₃
        have e : (passedLeaf rest f (sweepName base k 3) (sweepName base k 4) (sweepName base k 5) vIn).links =
            passLinks rest f.links (sweepName base k 3) (sweepName base k 4) (sweepName base k 5) := rfl
        rw [e] at g₂
        exact ((g₁.trans g₂).trans g₃).mono (by omega) (by omega) (by omega) (by omega)

/-- The material read by the preparations of the black leaf petal: the passed leaves of `d`, the other legs at the hub
and the stems of `d`, `e = face d` and the bare corner of the hub. -/
def tag2PrepCount (M : LiveMap) (legs : ℕ → List ℕ) (root : ℕ → ℕ) (stem : ℕ → List StripLink)
    (fringe : ℕ → List FringeLeaf) (d : ℕ) : ℕ :=
  ((fringe d).map fun f => f.links.length + 2).sum + (tag1OthersY M legs root d).length + (stem d).length +
    (stem (M.face d)).length + (stem (M.rot (M.rot (M.face d)))).length + 20

/-- **The preparation of the black leaf petal at a hub of degree at least three** grows the drawing by at most four
times the material it reads. -/
theorem tag2Prepare_grows (M : LiveMap) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ) (root : ℕ → ℕ)
    (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf) (d b : ℕ) (m : Macro) :
    Grows m (T.tag2Prepare M hostIn legs root stem fringe d b m) (4 * tag2PrepCount M legs root stem fringe d)
      (4 * tag2PrepCount M legs root stem fringe d) (4 * tag2PrepCount M legs root stem fringe d)
      (4 * tag2PrepCount M legs root stem fringe d) := by
  dsimp only [tag2Prepare]
  refine (((((((Grows.extendWords m [WordNode.empty]).trans (T.insertHostCopy_grows _ _ _ _ _ _)).trans
    (T.permCopy_grows _ _ _)).trans (T.passOpt_grows _ _ _ _ _ _ _ _ _ _ _ _)).trans
    (T.leafPrepare_grows _ _ _ _ _ _ _)).trans (T.sideA_grows _ _ _ _ _ _ _ _)).trans
    (T.sideBY_grows _ _ _ _ _ _ _ _ _)).mono ?_ ?_ ?_ ?_ <;>
  · simp only [List.length_append, List.length_cons, List.length_nil, List.length_reverse, List.length_map,
      length_clearChain, tag2PrepCount]
    omega

/-- **The preparation of the digon** grows the drawing by at most four times the material it reads. -/
theorem tag2PrepareT_grows (M : LiveMap) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ) (root : ℕ → ℕ)
    (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf) (d b : ℕ) (m : Macro) :
    Grows m (T.tag2PrepareT M hostIn root stem fringe d b m) (4 * tag2PrepCount M legs root stem fringe d)
      (4 * tag2PrepCount M legs root stem fringe d) (4 * tag2PrepCount M legs root stem fringe d)
      (4 * tag2PrepCount M legs root stem fringe d) := by
  unfold tag2PrepareT
  refine ((((Grows.extendWords m [WordNode.empty]).trans (T.passOpt_grows _ _ _ _ _ _ _ _ _ _ _ _)).trans
    (T.leafPrepare_grows _ _ _ _ _ _ _)).trans (T.leafPrepare_grows _ _ _ _ _ _ _)).mono ?_ ?_ ?_ ?_ <;>
  · simp only [List.length_cons, List.length_nil, tag2PrepCount]
    omega

/-- The bound on the growth of the drawing by the move of tag 2: the leaves of the interval plus four, times a multiple
of the weight of the interval and of the material read by the preparation. -/
def tag2GrowBound (M : LiveMap) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ) (root : ℕ → ℕ) (stem : ℕ → List StripLink)
    (fringe : ℕ → List FringeLeaf) (d b : ℕ) : ℕ :=
  ((tag1Interval M hostIn fringe d b).length + 4) *
    (4 * ((tag1Interval M hostIn fringe d b).map fun f => f.links.length + 2).sum +
      4 * tag2PrepCount M legs root stem fringe d + 30)

/-- The other ribbons of the `Y` side plus twenty are at most the preparation count. -/
theorem tag1SideY_others_le_prep (M : LiveMap) (legs : ℕ → List ℕ) (root : ℕ → ℕ) (stem : ℕ → List StripLink)
    (fringe : ℕ → List FringeLeaf) (d b : ℕ) :
    (tag1SideY M legs root stem d b).others.length + 20 ≤ tag2PrepCount M legs root stem fringe d := by
  rw [tag1SideY_others_length]
  unfold tag2PrepCount
  omega

/-- The growth of a step bounded by `A`, a multiple `k` of the leaves and `x ≤ c` per leaf fits the bound
`(N + 4) · Z` when `k + c ≤ Z` and `A ≤ 4 Z`. -/
theorem le_grow_bound₂ {N Z A k x c : ℕ} (hx : x ≤ c * N) (hk : k + c ≤ Z) (hA : A ≤ 4 * Z) :
    A + N * k + x ≤ (N + 4) * Z := by
  have h := Nat.mul_le_mul_left N hk
  have e₁ : N * (k + c) = N * k + c * N := by ring
  have e₂ : (N + 4) * Z = N * Z + 4 * Z := by ring
  omega

/-- **The writer of the black leaf petal with grafts grows the drawing** by at most `tag2GrowBound`. -/
theorem tag2Write_grows (M : LiveMap) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ) (root : ℕ → ℕ)
    (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf) (d b : ℕ) (m : Macro) :
    Grows m (T.tag2Write M hostIn legs root stem fringe d b m) (tag2GrowBound M hostIn legs root stem fringe d b)
      (tag2GrowBound M hostIn legs root stem fringe d b) (tag2GrowBound M hostIn legs root stem fringe d b)
      (tag2GrowBound M hostIn legs root stem fringe d b) := by
  dsimp only [tag2Write]
  obtain ⟨eU, eV⟩ := sweepEnd2_othersCount (M.shore (M.face d)) b (tag1Interval M hostIn fringe d b).length 8
    (tag1Interval M hostIn fringe d b) (tag1SideY M legs root stem d b)
    (leafSide (root d) (passLinks (fringe d) (stem d) (sweepName b 0 0) (sweepName b 0 1) (sweepName b 0 2)) b 1)
    (passIn (fringe d) (hostIn d) (hostName (M.name d)))
  have hY := tag1SideY_others_le_prep M legs root stem fringe d b
  have hl : (leafSide (root d) (passLinks (fringe d) (stem d) (sweepName b 0 0) (sweepName b 0 1) (sweepName b 0 2)) b
      1).others.length = 0 := rfl
  refine ((((T.tag2Prepare_grows M hostIn legs root stem fringe d b m).trans
    (T.sweep2_grows _ _ _ _ _ _ _ _ _ _ _ _ le_rfl)).trans (T.close2_grows _ _ _ _ _ _ _ _ _)).trans
    (Grows.mergeRegion _ _ _ _)).mono ?_ ?_ ?_ ?_ <;> (try rw [eU]) <;> unfold tag2GrowBound
  · have := le_grow_bound₂ (N := (tag1Interval M hostIn fringe d b).length)
      (Z := 4 * ((tag1Interval M hostIn fringe d b).map fun f => f.links.length + 2).sum +
        4 * tag2PrepCount M legs root stem fringe d + 30)
      (A := 4 * tag2PrepCount M legs root stem fringe d + ((tag1SideY M legs root stem d b).others.length + 16))
      (k := ((tag1Interval M hostIn fringe d b).map fun f => f.links.length + 2).sum + 13) (c := 1)
      (x := (sweepEnd2 (M.shore (M.face d)) b (tag1Interval M hostIn fringe d b).length 8
        (tag1Interval M hostIn fringe d b) (tag1SideY M legs root stem d b)
        (leafSide (root d) (passLinks (fringe d) (stem d) (sweepName b 0 0) (sweepName b 0 1) (sweepName b 0 2)) b 1)
        (passIn (fringe d) (hostIn d) (hostName (M.name d)))).2.1.others.length) (by omega) (by omega) (by omega)
    omega
  · have := le_grow_bound₂ (N := (tag1Interval M hostIn fringe d b).length)
      (Z := 4 * ((tag1Interval M hostIn fringe d b).map fun f => f.links.length + 2).sum +
        4 * tag2PrepCount M legs root stem fringe d + 30)
      (A := 4 * tag2PrepCount M legs root stem fringe d + (2 * (tag1SideY M legs root stem d b).others.length + 8))
      (k := 3 * ((tag1Interval M hostIn fringe d b).map fun f => f.links.length + 2).sum + 13) (c := 2)
      (x := 2 * (sweepEnd2 (M.shore (M.face d)) b (tag1Interval M hostIn fringe d b).length 8
        (tag1Interval M hostIn fringe d b) (tag1SideY M legs root stem d b)
        (leafSide (root d) (passLinks (fringe d) (stem d) (sweepName b 0 0) (sweepName b 0 1) (sweepName b 0 2)) b 1)
        (passIn (fringe d) (hostIn d) (hostName (M.name d)))).2.1.others.length) (by omega) (by omega) (by omega)
    omega
  · have := le_grow_bound₂ (N := (tag1Interval M hostIn fringe d b).length)
      (Z := 4 * ((tag1Interval M hostIn fringe d b).map fun f => f.links.length + 2).sum +
        4 * tag2PrepCount M legs root stem fringe d + 30)
      (A := 4 * tag2PrepCount M legs root stem fringe d + 6)
      (k := 4 * ((tag1Interval M hostIn fringe d b).map fun f => f.links.length + 2).sum + 1) (c := 0) (x := 0)
      (by omega) (by omega) (by omega)
    omega
  · have := le_grow_bound₂ (N := (tag1Interval M hostIn fringe d b).length)
      (Z := 4 * ((tag1Interval M hostIn fringe d b).map fun f => f.links.length + 2).sum +
        4 * tag2PrepCount M legs root stem fringe d + 30)
      (A := 4 * tag2PrepCount M legs root stem fringe d + 20) (k := 15) (c := 0) (x := 0) (by omega) (by omega)
      (by omega)
    omega

/-- **The writer of the black leaf petal without grafts grows the drawing** by at most `tag2GrowBound`. -/
theorem tag2WriteBare_grows (M : LiveMap) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ) (root : ℕ → ℕ)
    (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf) (d b : ℕ) (m : Macro) :
    Grows m (T.tag2WriteBare M hostIn legs root stem fringe d b m) (tag2GrowBound M hostIn legs root stem fringe d b)
      (tag2GrowBound M hostIn legs root stem fringe d b) (tag2GrowBound M hostIn legs root stem fringe d b)
      (tag2GrowBound M hostIn legs root stem fringe d b) := by
  dsimp only [tag2WriteBare]
  obtain ⟨eU, -⟩ := sweepEnd2_othersCount (M.shore (M.face d)) b (tag1Interval M hostIn fringe d b).length 8
    (tag1Interval M hostIn fringe d b) (tag1SideY M legs root stem d b)
    (leafSide (root d) (passLinks (fringe d) (stem d) (sweepName b 0 0) (sweepName b 0 1) (sweepName b 0 2)) b 1)
    (passIn (fringe d) (hostIn d) (hostName (M.name d)))
  have hY := tag1SideY_others_le_prep M legs root stem fringe d b
  refine ((((T.tag2Prepare_grows M hostIn legs root stem fringe d b m).trans
    (T.sweep2_grows _ _ _ _ _ _ _ _ _ _ _ _ le_rfl)).trans (T.closeBare_grows _ _ _ _ _ _ _ _ _)).trans
    (Grows.mergeRegion _ _ _ _)).mono ?_ ?_ ?_ ?_ <;> (try rw [eU]) <;> unfold tag2GrowBound
  · have := le_grow_bound₂ (N := (tag1Interval M hostIn fringe d b).length)
      (Z := 4 * ((tag1Interval M hostIn fringe d b).map fun f => f.links.length + 2).sum +
        4 * tag2PrepCount M legs root stem fringe d + 30)
      (A := 4 * tag2PrepCount M legs root stem fringe d + ((tag1SideY M legs root stem d b).others.length + 8))
      (k := ((tag1Interval M hostIn fringe d b).map fun f => f.links.length + 2).sum + 13) (c := 0) (x := 0)
      (by omega) (by omega) (by omega)
    omega
  · have := le_grow_bound₂ (N := (tag1Interval M hostIn fringe d b).length)
      (Z := 4 * ((tag1Interval M hostIn fringe d b).map fun f => f.links.length + 2).sum +
        4 * tag2PrepCount M legs root stem fringe d + 30)
      (A := 4 * tag2PrepCount M legs root stem fringe d + (2 * (tag1SideY M legs root stem d b).others.length + 4))
      (k := 3 * ((tag1Interval M hostIn fringe d b).map fun f => f.links.length + 2).sum + 13) (c := 0) (x := 0)
      (by omega) (by omega) (by omega)
    omega
  · have := le_grow_bound₂ (N := (tag1Interval M hostIn fringe d b).length)
      (Z := 4 * ((tag1Interval M hostIn fringe d b).map fun f => f.links.length + 2).sum +
        4 * tag2PrepCount M legs root stem fringe d + 30)
      (A := 4 * tag2PrepCount M legs root stem fringe d + 3)
      (k := 4 * ((tag1Interval M hostIn fringe d b).map fun f => f.links.length + 2).sum + 1) (c := 0) (x := 0)
      (by omega) (by omega) (by omega)
    omega
  · have := le_grow_bound₂ (N := (tag1Interval M hostIn fringe d b).length)
      (Z := 4 * ((tag1Interval M hostIn fringe d b).map fun f => f.links.length + 2).sum +
        4 * tag2PrepCount M legs root stem fringe d + 30)
      (A := 4 * tag2PrepCount M legs root stem fringe d + 10) (k := 15) (c := 0) (x := 0) (by omega) (by omega)
      (by omega)
    omega

/-- **The writer of the black leaf petal whose hub has degree two grows the drawing** by at most `tag2GrowBound`. -/
theorem tag2WriteDigon_grows (M : LiveMap) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ) (root : ℕ → ℕ)
    (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf) (d b : ℕ) (m : Macro) :
    Grows m (T.tag2WriteDigon M hostIn root stem fringe d b m) (tag2GrowBound M hostIn legs root stem fringe d b)
      (tag2GrowBound M hostIn legs root stem fringe d b) (tag2GrowBound M hostIn legs root stem fringe d b)
      (tag2GrowBound M hostIn legs root stem fringe d b) := by
  dsimp only [tag2WriteDigon]
  have eO := sweepEndT_others (M.shore (M.face d)) b (tag1Interval M hostIn fringe d b).length 8
    (tag1Interval M hostIn fringe d b) (leafSide (root (M.face d)) (stem (M.face d)) b 4)
    (leafSide (root d) (passLinks (fringe d) (stem d) (sweepName b 0 0) (sweepName b 0 1) (sweepName b 0 2)) b 1)
    (hostName (M.name (M.face d))) (passIn (fringe d) (hostIn d) (hostName (M.name d)))
  have hl₁ : (leafSide (root (M.face d)) (stem (M.face d)) b 4).others.length = 0 := rfl
  have hl₂ : (leafSide (root d) (passLinks (fringe d) (stem d) (sweepName b 0 0) (sweepName b 0 1) (sweepName b 0 2)) b
      1).others.length = 0 := rfl
  refine (((T.tag2PrepareT_grows M hostIn legs root stem fringe d b m).trans
    (T.sweepT_grows _ _ _ _ _ _ _ _ _ _ _ _ le_rfl)).trans (T.closeDigon_grows _ _ _ _ _ _ _ _ _)).mono ?_ ?_ ?_ ?_ <;>
    unfold tag2GrowBound
  · have := le_grow_bound₂ (N := (tag1Interval M hostIn fringe d b).length)
      (Z := 4 * ((tag1Interval M hostIn fringe d b).map fun f => f.links.length + 2).sum +
        4 * tag2PrepCount M legs root stem fringe d + 30)
      (A := 4 * tag2PrepCount M legs root stem fringe d + 16)
      (k := ((tag1Interval M hostIn fringe d b).map fun f => f.links.length + 2).sum + 13) (c := 1)
      (x := (sweepEndT (M.shore (M.face d)) b (tag1Interval M hostIn fringe d b).length 8
        (tag1Interval M hostIn fringe d b) (leafSide (root (M.face d)) (stem (M.face d)) b 4)
        (leafSide (root d) (passLinks (fringe d) (stem d) (sweepName b 0 0) (sweepName b 0 1) (sweepName b 0 2)) b 1)
        (hostName (M.name (M.face d))) (passIn (fringe d) (hostIn d) (hostName (M.name d)))).1.others.length +
        (sweepEndT (M.shore (M.face d)) b (tag1Interval M hostIn fringe d b).length 8
        (tag1Interval M hostIn fringe d b) (leafSide (root (M.face d)) (stem (M.face d)) b 4)
        (leafSide (root d) (passLinks (fringe d) (stem d) (sweepName b 0 0) (sweepName b 0 1) (sweepName b 0 2)) b 1)
        (hostName (M.name (M.face d))) (passIn (fringe d) (hostIn d) (hostName (M.name d)))).2.1.others.length)
      (by omega) (by omega) (by omega)
    omega
  · have := le_grow_bound₂ (N := (tag1Interval M hostIn fringe d b).length)
      (Z := 4 * ((tag1Interval M hostIn fringe d b).map fun f => f.links.length + 2).sum +
        4 * tag2PrepCount M legs root stem fringe d + 30)
      (A := 4 * tag2PrepCount M legs root stem fringe d + 8)
      (k := 3 * ((tag1Interval M hostIn fringe d b).map fun f => f.links.length + 2).sum + 13) (c := 2)
      (x := 2 * ((sweepEndT (M.shore (M.face d)) b (tag1Interval M hostIn fringe d b).length 8
        (tag1Interval M hostIn fringe d b) (leafSide (root (M.face d)) (stem (M.face d)) b 4)
        (leafSide (root d) (passLinks (fringe d) (stem d) (sweepName b 0 0) (sweepName b 0 1) (sweepName b 0 2)) b 1)
        (hostName (M.name (M.face d))) (passIn (fringe d) (hostIn d) (hostName (M.name d)))).1.others.length +
        (sweepEndT (M.shore (M.face d)) b (tag1Interval M hostIn fringe d b).length 8
        (tag1Interval M hostIn fringe d b) (leafSide (root (M.face d)) (stem (M.face d)) b 4)
        (leafSide (root d) (passLinks (fringe d) (stem d) (sweepName b 0 0) (sweepName b 0 1) (sweepName b 0 2)) b 1)
        (hostName (M.name (M.face d))) (passIn (fringe d) (hostIn d) (hostName (M.name d)))).2.1.others.length))
      (by omega) (by omega) (by omega)
    omega
  · have := le_grow_bound₂ (N := (tag1Interval M hostIn fringe d b).length)
      (Z := 4 * ((tag1Interval M hostIn fringe d b).map fun f => f.links.length + 2).sum +
        4 * tag2PrepCount M legs root stem fringe d + 30)
      (A := 4 * tag2PrepCount M legs root stem fringe d + 6)
      (k := 4 * ((tag1Interval M hostIn fringe d b).map fun f => f.links.length + 2).sum + 1) (c := 0) (x := 0)
      (by omega) (by omega) (by omega)
    omega
  · have := le_grow_bound₂ (N := (tag1Interval M hostIn fringe d b).length)
      (Z := 4 * ((tag1Interval M hostIn fringe d b).map fun f => f.links.length + 2).sum +
        4 * tag2PrepCount M legs root stem fringe d + 30)
      (A := 4 * tag2PrepCount M legs root stem fringe d + 20) (k := 15) (c := 0) (x := 0) (by omega) (by omega)
      (by omega)
    omega

/-- **The writer of the black leaf petal with a hub of degree at least three grows the drawing** by at most
`tag2GrowBound`. -/
theorem tag2WriteHub_grows (M : LiveMap) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ) (root : ℕ → ℕ)
    (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf) (d b : ℕ) (m : Macro) :
    Grows m (T.tag2WriteHub M hostIn legs root stem fringe d b m) (tag2GrowBound M hostIn legs root stem fringe d b)
      (tag2GrowBound M hostIn legs root stem fringe d b) (tag2GrowBound M hostIn legs root stem fringe d b)
      (tag2GrowBound M hostIn legs root stem fringe d b) := by
  unfold tag2WriteHub
  split_ifs
  · exact T.tag2WriteBare_grows M hostIn legs root stem fringe d b m
  · exact T.tag2Write_grows M hostIn legs root stem fringe d b m

end ReplayTable

end SymPlGH.Record.Direct
