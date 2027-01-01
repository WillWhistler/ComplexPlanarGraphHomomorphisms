module

public import SymPlGH.Even.Direct.Leaf.LeafNextClose
public import SymPlGH.Even.Direct.Degree.DegreeTwoNextAWords

/-!
# The grafted decoders after the closing of the black leaf petal

See Section 14. The sweep of the black leaf
petal grafts the leaves of the shore of the leaf onto the COPY node of the leaf, in the order of its legs: the other
legs of the leaf at the end of the sweep are the roots of the decoders of `sweepGraftsV` (`sweepEnd2_others_grafts`),
all of the shore of the leaf (`sweepGraftsV_shore`). The closing clears the strip of the leaf through its COPY node onto
these legs; the strip moved onto a leg leads the chain of the decoder grafted there (`clearGraft`), so the moved chain
and the grafted decoders are the grafted decoders after the clearing (`clearGrafts_nodes_of_perm`,
`graftsPetal_nodes`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Record.Direct.LiveMap SymPlGH.Record.Direct.ReplayTable

/-- **The other legs of the leaf at the end of the sweep are the roots of the grafted decoders**, in their order. -/
theorem sweepEnd2_others_grafts (s : Bool) (base : ℕ) : ∀ (n k : ℕ) (fs : List FringeLeaf) (U : SlideSide)
    (V : GraftSide) (vIn : ℕ), (sweepEnd2 s base n k fs U V vIn).2.1.others =
      V.others ++ (sweepGraftsV s base n k fs V.y₂ vIn).map GraftedDecoder.root
  | 0, _, _, _, _, _ => by simp [sweepEnd2,sweepGraftsV]
  | _ + 1, _, [], _, _, _ => by simp [sweepEnd2,sweepGraftsV]
  | n + 1, k, f :: rest, U, V, vIn => by
      simp only [sweepEnd2,sweepGraftsV]
      split_ifs with hf
      · exact sweepEnd2_others_grafts s base n (k+1) rest _ V vIn
      · rw [sweepEnd2_others_grafts s base n (k+2) _ U _ _]
        simp [graftOf]

/-- **The decoders grafted by the sweep have the other shore.** -/
theorem sweepGraftsV_shore (s : Bool) (base : ℕ) : ∀ (n k : ℕ) (fs : List FringeLeaf) (y₂ vIn : ℕ),
    ∀ g ∈ sweepGraftsV s base n k fs y₂ vIn, g.shore = !s
  | 0, _, _, _, _, g, hg => by simp [sweepGraftsV] at hg
  | _ + 1, _, [], _, _, g, hg => by simp [sweepGraftsV] at hg
  | n + 1, k, f :: rest, y₂, vIn, g, hg => by
      simp only [sweepGraftsV] at hg
      split_ifs at hg with hf
      · exact sweepGraftsV_shore s base n (k+1) rest y₂ vIn g hg
      · rcases List.mem_cons.mp hg with rfl | hg
        · simp only [graftOf,passedLeaf]
          cases hs : f.shore <;> cases s <;> simp_all
        · exact sweepGraftsV_shore s base n (k+2) _ _ _ g hg

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- **A grafted decoder after a clearing of its COPY node** is the strip moved onto its leg followed by the decoder. -/
theorem clearGraft_nodes (B : ℕ) (ts : List (ℕ × ℕ × ℕ)) (g : GraftedDecoder) (hg : g.root ∈ ts.map (·.1)) :
    (clearGraft B ts g).nodes T =
      linkNodes (T.strip g.shore) (clearLeg ts g.root) ((clearLinks B ts).lookup g.root).toList ++ g.nodes T := by
  obtain ⟨l,hl,lr,lf,-⟩ := clearLinks_lookup B ts g.root hg
  obtain ⟨y₁,y₂,nx,fr⟩ := l
  simp only at lr lf
  subst lr lf
  simp only [clearGraft,GraftedDecoder.nodes,hl,Option.toList_some,List.singleton_append,linkNodes,
    Bool.false_eq_true,↓reduceIte,linkEnd,List.append_assoc,List.cons_append,List.nil_append]

/-- **The grafted decoders after a clearing of their COPY node** (Section 14): the moved chain of strips and
the grafted decoders before the clearing. -/
theorem clearGrafts_nodes_of_perm (label B : ℕ) (ts : List (ℕ × ℕ × ℕ)) (grafts : List GraftedDecoder)
    (nd : (ts.map (·.1)).Nodup) (roots : (grafts.map GraftedDecoder.root).Perm (ts.map (·.1)))
    (shores : ∀ g ∈ grafts, T.strip g.shore = label) :
    ((grafts.map (clearGraft B ts)).flatMap (GraftedDecoder.nodes T)).Perm
      (stripChain label B ts ++ grafts.flatMap (GraftedDecoder.nodes T)) := by
  have hmem : ∀ g ∈ grafts, g.root ∈ ts.map (·.1) := fun g hg =>
    roots.subset (List.mem_map_of_mem hg)
  have e₁ : (grafts.map (clearGraft B ts)).flatMap (GraftedDecoder.nodes T) =
      grafts.flatMap (fun g => linkNodes label (clearLeg ts g.root) ((clearLinks B ts).lookup g.root).toList ++
        g.nodes T) := by
    rw [List.flatMap_map]
    refine List.flatMap_congr fun g hg => ?_
    rw [T.clearGraft_nodes B ts g (hmem g hg),shores g hg]
  have e₂ : grafts.flatMap (fun g => linkNodes label (clearLeg ts g.root) ((clearLinks B ts).lookup g.root).toList) =
      (grafts.map GraftedDecoder.root).flatMap
        (fun o => linkNodes label (clearLeg ts o) ((clearLinks B ts).lookup o).toList) := by
    rw [List.flatMap_map]
  have split : ∀ l : List GraftedDecoder, (l.flatMap fun g =>
      linkNodes label (clearLeg ts g.root) ((clearLinks B ts).lookup g.root).toList ++ g.nodes T).Perm
      (l.flatMap (fun g => linkNodes label (clearLeg ts g.root) ((clearLinks B ts).lookup g.root).toList) ++
        l.flatMap (GraftedDecoder.nodes T)) := by
    intro l
    induction l with
    | nil => simp
    | cons g l ih =>
        rw [List.perm_iff_count] at ih ⊢
        intro v
        have := ih v
        simp only [List.flatMap_cons,List.count_append] at this ⊢
        omega
  rw [e₁,stripChain_clearLinks label B ts nd]
  refine (split grafts).trans ?_
  rw [e₂]
  exact (roots.flatMap_right _).append_right _

/-- **The grafted decoders after the black leaf petal** (Lemma 14.9): the chain moved by the clearing of the stem of the
leaf onto the legs of the grafts, and the decoders grafted by the sweep, are the decoders of `graftsPetal`. -/
theorem graftsPetal_nodes (M : LiveMap) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ) (root : ℕ → ℕ)
    (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf) (d b : ℕ)
    (nd : (petalLegsV M hostIn legs root stem fringe d b).Nodup) :
    ((graftsPetal M hostIn legs root stem fringe d b).flatMap (GraftedDecoder.nodes T)).Perm
      (stripChain (T.strip (!M.shore (M.face d))) (sweepName b (8 + 2 * (tag1Interval M hostIn fringe d b).length) 0)
          (revChain (clearChain b (8 + 2 * (tag1Interval M hostIn fringe d b).length)
            (petalLegsV M hostIn legs root stem fringe d b) 0)) ++
        (sweepGraftsV (M.shore (M.face d)) b (tag1Interval M hostIn fringe d b).length 8
          (tag1Interval M hostIn fringe d b) (sweepName b 1 2)
          (passIn (fringe d) (hostIn d) (hostName (M.name d)))).flatMap (GraftedDecoder.nodes T)) := by
  have hroots : (sweepGraftsV (M.shore (M.face d)) b (tag1Interval M hostIn fringe d b).length 8
      (tag1Interval M hostIn fringe d b) (sweepName b 1 2) (passIn (fringe d) (hostIn d) (hostName (M.name d)))).map
        GraftedDecoder.root = petalLegsV M hostIn legs root stem fringe d b := by
    unfold petalLegsV
    rw [sweepEnd2_others_grafts]
    simp [leafSide]
  refine T.clearGrafts_nodes_of_perm _ _ _ _ ?_ ?_ ?_
  · rw [revChain_fst,clearChain_fst]; exact List.nodup_reverse.mpr nd
  · rw [hroots,revChain_fst,clearChain_fst]; exact List.reverse_perm _ |>.symm
  · intro g hg
    rw [sweepGraftsV_shore _ _ _ _ _ _ _ g hg]

end ReplayTable

end SymPlGH.Record.Direct
