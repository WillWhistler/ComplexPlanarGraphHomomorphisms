module

public import SymPlGH.Even.Direct.Tag1Names
public import SymPlGH.Even.Direct.Tag3.Tag3NamesRun
public import SymPlGH.Even.Direct.Tag2Grows

/-!
# The names of the move of tag 2

Lemmas 14.9, 14.11 and 14.23 (the count). The steps of the writers of the
black leaf petal name their new ribbons by slots `sweepName b k j` of the move, or by names of the drawing and of the
written data the move reads; so every property of names that the drawing, these data and the slots have is kept by
every step (`names_graftBefore_in`, `names_graftAfter_in`, `names_closeDigon_in`, …), by the sweeps
(`names_sweep2_in`, `names_sweepT_in`) and by the writers (`names_tag2Write_in`, `names_tag2WriteBare_in`,
`names_tag2WriteDigon_in`, `names_tag2WriteHub_in`).
-/

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Record.Direct.LiveMap SymPlGH.Record.Direct.ReplayTable

/-- An interval has at most as many leaves as its weight. -/
theorem length_le_weight : ∀ fs : List FringeLeaf, fs.length ≤ (fs.map fun f => f.links.length + 2).sum
  | [] => le_rfl
  | f :: fs => by
      simp only [List.length_cons, List.map_cons, List.sum_cons]
      have := length_le_weight fs
      omega

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- Dropping a chain keeps all names in `P`. -/
theorem names_dropChain_in {m : Macro} {s : Bool} {r₀ : ℕ} {links : List StripLink} {P : ℕ → Prop}
    (hm : NamesIn P m) : NamesIn P (T.dropChain m s r₀ links) := by
  unfold dropChain
  exact names_mergeRegion_in (R := copyNode T.L [r₀] :: linkNodes (T.strip s) r₀ links)
    (I := (linkLegs r₀ links).dropLast) (pairs := chainPairs links) hm

/-- The leaf preparation keeps all names in `P`, when its sweep names are in `P`. -/
theorem names_leafPrepare_in {m : Macro} {s : Bool} {r : ℕ} {La : List StripLink} {base K₀ e₀ : ℕ} {P : ℕ → Prop}
    (hm : NamesIn P m) (hs : ∀ j ≤ 2, P (sweepName base K₀ j)) : NamesIn P (T.leafPrepare m s r La base K₀ e₀) := by
  unfold leafPrepare
  exact T.names_insertStrip_in (T.names_dropChain_in hm) (hs 0 (by omega)) (hs 1 (by omega)) (hs 2 (by omega))

/-- The fresh ribbons of a graft with names in `P` are in `P`. -/
theorem graftFresh_in {m : Macro} {f : FringeLeaf} {nA ℓA ym y g : ℕ} {P : ℕ → Prop} (hn : P nA) (hℓ : P ℓA)
    (hym : P ym) (hg : P g) (hleg : P f.leg) (hl : ∀ l ∈ f.links, P l.2.2.1) :
    ∀ p ∈ graftFresh m f nA ℓA ym y g, P p.1 := by
  intro p hp
  simp only [graftFresh, List.mem_append, List.mem_cons, List.mem_map, List.not_mem_nil, or_false] at hp
  rcases hp with ((rfl | rfl | rfl) | ⟨e, he, rfl⟩) | rfl
  · exact hn
  · exact hℓ
  · exact hym
  · exact linkLegs_in _ _ hleg hl e he
  · exact hg

/-- Grafting before a plane keeps all names in `P`, when its new names are in `P`. -/
theorem names_graftBefore_in {m : Macro} {s : Bool} {f : FringeLeaf} {ℓA nA y₁ y₂ ym hin hmid hout g : ℕ}
    {others : List ℕ} {P : ℕ → Prop} (hm : NamesIn P m) (hn : P nA) (hℓ : P ℓA) (hym : P ym) (hg : P g)
    (hleg : P f.leg) (hl : ∀ l ∈ f.links, P l.2.2.1) :
    NamesIn P (T.graftBefore m s f ℓA nA y₁ y₂ ym hin hmid hout g others) := by
  unfold graftBefore
  exact names_replaceRegion_in hm (graftFresh_in hn hℓ hym hg hleg hl)

/-- Grafting after a plane keeps all names in `P`, when its new names are in `P`. -/
theorem names_graftAfter_in {m : Macro} {s : Bool} {f : FringeLeaf} {ℓA nA y₁ y₂ ym hin hmid hout g : ℕ}
    {others : List ℕ} {P : ℕ → Prop} (hm : NamesIn P m) (hn : P nA) (hℓ : P ℓA) (hym : P ym) (hg : P g)
    (hleg : P f.leg) (hl : ∀ l ∈ f.links, P l.2.2.1) :
    NamesIn P (T.graftAfter m s f ℓA nA y₁ y₂ ym hin hmid hout g others) := by
  unfold graftAfter
  exact names_replaceRegion_in hm (graftFresh_in hn hℓ hym hg hleg hl)

/-- Deleting a loop keeps all names in `P`. -/
theorem names_deleteLoop_in {m : Macro} {s : Bool} {ℓA h : ℕ} {ox : List ℕ} {P : ℕ → Prop} (hm : NamesIn P m) :
    NamesIn P (T.deleteLoop m s ℓA h ox) := by
  unfold deleteLoop
  exact names_replaceRegion_in hm fun p hp => absurd hp List.not_mem_nil

/-- Deleting a lone corner keeps all names in `P`. -/
theorem names_deleteLoneCorner_in {m : Macro} {s : Bool} {ℓA h : ℕ} {P : ℕ → Prop} (hm : NamesIn P m) :
    NamesIn P (T.deleteLoneCorner m s ℓA h) := by
  unfold deleteLoneCorner
  exact names_replaceRegion_in hm fun p hp => absurd hp List.not_mem_nil

/-- Closing a loop side keeps all names in `P`, when its sweep names are in `P`. -/
theorem names_closeLoopSide_in {m : Macro} {t : Bool} {B : GraftSide} {a base K₀ e₀ : ℕ} {P : ℕ → Prop}
    (hm : NamesIn P m) (hs : ∀ j ≤ 2 * B.others.length, P (sweepName base K₀ j)) :
    NamesIn P (T.closeLoopSide m t B a base K₀ e₀) := by
  unfold closeLoopSide
  have tB := clearChain_in (base := base) (K := K₀) (os := B.others) hs le_rfl
  exact T.names_deleteLoop_in (T.names_clearOpt_in hm (hs 0 (by omega)) (chainOut_in (hs 0 (by omega)) tB) tB)

/-- The double closing keeps all names in `P`, when its sweep names are in `P`. -/
theorem names_close2_in {m : Macro} {s : Bool} {U : SlideSide} {V : GraftSide} {uIn w base k e₀ : ℕ} {P : ℕ → Prop}
    (hm : NamesIn P m)
    (hs : ∀ j ≤ 2 * (U.others.length + V.others.length) + 4, P (sweepName base k j) ∧ P (sweepName base (k+1) j)) :
    NamesIn P (T.close2 m s U V uIn w base k e₀) := by
  unfold close2
  have tV := clearChain_in (base := base) (K := k) (os := V.others) (fun j hj => (hs j hj).1) (by omega)
  have tU := clearChain_in (base := base) (K := k+1) (os := U.r :: U.others) (fun j hj => (hs j hj).2)
    (by simp only [List.length_cons]; omega)
  exact T.names_deleteFace_in (T.names_clearOpt_in (T.names_clearOpt_in hm (hs 0 (by omega)).1
    (chainOut_in (hs 0 (by omega)).1 tV) tV) (hs 0 (by omega)).2 (chainOut_in (hs 0 (by omega)).2 tU) tU)

/-- The bare closing keeps all names in `P`, when its sweep names are in `P`. -/
theorem names_closeBare_in {m : Macro} {s : Bool} {U : SlideSide} {V : GraftSide} {uIn w base k e₀ : ℕ}
    {P : ℕ → Prop} (hm : NamesIn P m) (hs : ∀ j ≤ 2 * U.others.length + 2, P (sweepName base k j)) :
    NamesIn P (T.closeBare m s U V uIn w base k e₀) := by
  unfold closeBare
  have tU := clearChain_in (base := base) (K := k) (os := U.r :: U.others) hs (by simp only [List.length_cons]; omega)
  exact T.names_deleteLoop_in (T.names_clearOpt_in (names_mergeRegion_in hm) (hs 0 (by omega))
    (chainOut_in (hs 0 (by omega)) tU) tU)

/-- Closing a digon keeps all names in `P`, when its sweep names are in `P`. -/
theorem names_closeDigon_in {m : Macro} {s : Bool} {U V : GraftSide} {uIn w base k e₀ : ℕ} {P : ℕ → Prop}
    (hm : NamesIn P m)
    (hs : ∀ j ≤ 2 * (U.others.length + V.others.length) + 4, P (sweepName base k j) ∧ P (sweepName base (k+1) j)) :
    NamesIn P (T.closeDigon m s U V uIn w base k e₀) := by
  unfold closeDigon closeDigonNone closeDigonU closeDigonV closeDigonBoth
  split_ifs
  · exact T.names_deleteLoneCorner_in (T.names_dropChain_in (names_mergeRegion_in hm))
  · exact T.names_closeLoopSide_in (names_mergeRegion_in hm) fun j hj => (hs j (by omega)).1
  · exact T.names_closeLoopSide_in (names_mergeRegion_in hm) fun j hj => (hs j (by omega)).1
  · have tV := clearChain_in (base := base) (K := k) (os := V.others) (fun j hj => (hs j hj).1) (by omega)
    have tU := clearChain_in (base := base) (K := k+1) (os := U.others) (fun j hj => (hs j hj).2) (by omega)
    exact T.names_deleteFace_in (T.names_clearOpt_in (T.names_clearOpt_in hm (hs 0 (by omega)).1
      (chainOut_in (hs 0 (by omega)).1 tV) tV) (hs 0 (by omega)).2 (chainOut_in (hs 0 (by omega)).2 tU) tU)

/-- The legs of a leaf passed over the rest of the interval: those of the leaf and the slot `3` of the step. -/
theorem passedLeaf_links_in {f : FringeLeaf} {rest : List FringeLeaf} {g B B' vIn : ℕ} {P : ℕ → Prop}
    (hl : ∀ l ∈ f.links, P l.2.2.1) (hg : P g) : ∀ l ∈ (passedLeaf rest f g B B' vIn).links, P l.2.2.1 := by
  intro l hl'
  simp only [passedLeaf, passLinks] at hl'
  split_ifs at hl'
  · exact hl l hl'
  · rcases List.mem_append.mp hl' with hl' | hl'
    · exact hl l hl'
    · rw [List.mem_singleton] at hl'
      rw [hl']
      exact hg

/-- **The sweep of the black leaf petal keeps a property of the names** that the names of the leaves of the interval,
of the two endpoints and the slots of the sweep have. -/
theorem names_sweep2_in (s : Bool) (base e₀ K₀ J : ℕ) (P : ℕ → Prop)
    (hs : ∀ k' ≤ K₀, ∀ j ≤ J, P (sweepName base k' j)) :
    ∀ (n k : ℕ) (fs : List FringeLeaf) (m : Macro) (U : SlideSide) (V : GraftSide) (uIn vIn : ℕ),
      k + 2 * fs.length ≤ K₀ → 6 + 4 * (fs.map fun f => f.links.length + 2).sum ≤ J → NamesIn P m →
      (∀ f ∈ fs, LeafNamesIn P f) → (P U.n ∧ P U.r ∧ P U.ℓ ∧ P U.bin) → (P V.n ∧ P V.ℓ) →
      NamesIn P (T.sweep2 s base e₀ n k fs m U V uIn vIn) := by
  intro n
  induction n with
  | zero => intro k fs m U V uIn vIn _ _ hm _ _ _; exact hm
  | succ n ih =>
      intro k fs m U V uIn vIn hK hJ hm hfs hU hV
      rcases fs with _ | ⟨f, rest⟩
      · exact hm
      simp only [List.length_cons, List.map_cons, List.sum_cons] at hK hJ
      have hf := hfs f List.mem_cons_self
      have hrest : ∀ g ∈ rest, LeafNamesIn P g := fun g hg => hfs g (List.mem_cons_of_mem _ hg)
      by_cases hsh : f.shore = s
      · simp only [sweep2, hsh, ↓reduceIte]
        exact ih (k+1) rest _ { U with y₁ := sweepName base k 0 } V uIn vIn (by omega) (by omega)
          (T.names_slideAfterJ_in hm hU hf fun j hj => hs k (by omega) j (by omega)) hrest hU hV
      · simp only [sweep2, hsh, ↓reduceIte]
        have hσ : ∀ e, P (sweepPassName base k rest e) := sweepPassName_in hs (by omega) (by omega)
        have hp : NamesIn P (T.passOpt m (!s) (sweepPassName base k rest) rest (linkEnd f.leg f.links) f.hostIn vIn
            f.hostOut (sweepName base k 3) (sweepName base k 4) (sweepName base k 5) e₀) :=
          T.names_passOpt_in hm (fun e _ => hσ e) (hs k (by omega) 3 (by omega)) (hs k (by omega) 4 (by omega))
            (hs k (by omega) 5 (by omega)) hf.2.2.2.1 hrest
        refine ih (k+2) _ _ U { V with y₂ := sweepName base (k+1) 0, others := V.others ++ [sweepName base (k+1) 1] }
          uIn _ ?_ ?_ (T.names_graftBefore_in hp hV.1 hV.2 (hs (k+1) (by omega) 0 (by omega))
            (hs (k+1) (by omega) 1 (by omega)) hf.2.1
            (passedLeaf_links_in (fun l hl => (hf.2.2.2.2 l hl).2.2) (hs k (by omega) 3 (by omega)))) ?_ hU hV
        · rw [shiftPath_length, List.length_map]
          omega
        · rw [sum_shiftPath (fun n => n + 2), sum_renameLeaf (fun n => n + 2)]
          omega
        · refine shiftPath_leafNamesIn hf.2.2.1 hf.2.2.2.1 fun g hg => ?_
          obtain ⟨g', hg', rfl⟩ := List.mem_map.mp hg
          exact renameLeaf_leafNamesIn (hrest g' hg') hσ

/-- **The sweep of the digon keeps a property of the names** that the names of the leaves of the interval, of the two
endpoints and the slots of the sweep have. -/
theorem names_sweepT_in (s : Bool) (base e₀ K₀ J : ℕ) (P : ℕ → Prop)
    (hs : ∀ k' ≤ K₀, ∀ j ≤ J, P (sweepName base k' j)) :
    ∀ (n k : ℕ) (fs : List FringeLeaf) (m : Macro) (U V : GraftSide) (uIn vIn : ℕ),
      k + 2 * fs.length ≤ K₀ → 6 + 4 * (fs.map fun f => f.links.length + 2).sum ≤ J → NamesIn P m →
      (∀ f ∈ fs, LeafNamesIn P f) → (P U.n ∧ P U.ℓ) → (P V.n ∧ P V.ℓ) →
      NamesIn P (T.sweepT s base e₀ n k fs m U V uIn vIn) := by
  intro n
  induction n with
  | zero => intro k fs m U V uIn vIn _ _ hm _ _ _; exact hm
  | succ n ih =>
      intro k fs m U V uIn vIn hK hJ hm hfs hU hV
      rcases fs with _ | ⟨f, rest⟩
      · exact hm
      simp only [List.length_cons, List.map_cons, List.sum_cons] at hK hJ
      have hf := hfs f List.mem_cons_self
      have hrest : ∀ g ∈ rest, LeafNamesIn P g := fun g hg => hfs g (List.mem_cons_of_mem _ hg)
      by_cases hsh : f.shore = s
      · simp only [sweepT, hsh, ↓reduceIte]
        exact ih (k+1) rest _ { U with y₁ := sweepName base k 0, others := sweepName base k 1 :: U.others } V uIn vIn
          (by omega) (by omega) (T.names_graftAfter_in hm hU.1 hU.2 (hs k (by omega) 0 (by omega))
            (hs k (by omega) 1 (by omega)) hf.2.1 fun l hl => (hf.2.2.2.2 l hl).2.2) hrest hU hV
      · simp only [sweepT, hsh, ↓reduceIte]
        have hσ : ∀ e, P (sweepPassName base k rest e) := sweepPassName_in hs (by omega) (by omega)
        have hp : NamesIn P (T.passOpt m (!s) (sweepPassName base k rest) rest (linkEnd f.leg f.links) f.hostIn vIn
            f.hostOut (sweepName base k 3) (sweepName base k 4) (sweepName base k 5) e₀) :=
          T.names_passOpt_in hm (fun e _ => hσ e) (hs k (by omega) 3 (by omega)) (hs k (by omega) 4 (by omega))
            (hs k (by omega) 5 (by omega)) hf.2.2.2.1 hrest
        refine ih (k+2) _ _ U { V with y₂ := sweepName base (k+1) 0, others := V.others ++ [sweepName base (k+1) 1] }
          uIn _ ?_ ?_ (T.names_graftBefore_in hp hV.1 hV.2 (hs (k+1) (by omega) 0 (by omega))
            (hs (k+1) (by omega) 1 (by omega)) hf.2.1
            (passedLeaf_links_in (fun l hl => (hf.2.2.2.2 l hl).2.2) (hs k (by omega) 3 (by omega)))) ?_ hU hV
        · rw [shiftPath_length, List.length_map]
          omega
        · rw [sum_shiftPath (fun n => n + 2), sum_renameLeaf (fun n => n + 2)]
          omega
        · refine shiftPath_leafNamesIn hf.2.2.1 hf.2.2.2.1 fun g hg => ?_
          obtain ⟨g', hg', rfl⟩ := List.mem_map.mp hg
          exact renameLeaf_leafNamesIn (hrest g' hg') hσ

/-- **The preparation of the black leaf petal at a hub of degree at least three keeps a property of the names** that
the host ribbon written by `d`, the leaves of `d` and the slots of the steps up to six have. -/
theorem names_tag2Prepare_in (M : LiveMap) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ) (root : ℕ → ℕ)
    (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf) (d b : ℕ) (m : Macro) {J : ℕ} {P : ℕ → Prop}
    (hm : NamesIn P m) (hd : P (hostName (M.name d))) (hfd : ∀ f ∈ fringe d, LeafNamesIn P f)
    (hs : ∀ k ≤ 6, ∀ j ≤ J, P (sweepName b k j))
    (hJ : 2 * ((fringe d).map fun f => f.links.length + 2).sum + 2 * (tag1OthersY M legs root d).length + 6 ≤ J) :
    NamesIn P (T.tag2Prepare M hostIn legs root stem fringe d b m) := by
  dsimp only [tag2Prepare]
  have hO := length_leafOld_le_sum (fringe d)
  refine T.names_sideBY_in (T.names_sideA_in (T.names_leafPrepare_in (T.names_passOpt_in
    (T.names_permCopy_in (T.names_insertHostCopy_in (names_extendWords_in hm) (hs 0 (by omega) 4 (by omega))))
    (fun e _ => ?_) (hs 0 (by omega) 0 (by omega)) (hs 0 (by omega) 1 (by omega)) (hs 0 (by omega) 2 (by omega)) hd
    hfd) fun j hj => hs 1 (by omega) j (by omega)) ?_) ?_
  · unfold passName
    have := List.idxOf_le_length (l := (fringe d).flatMap leafOld) (a := e)
    exact hs 0 (by omega) _ (by omega)
  · intro j hj
    simp only [List.length_cons] at hj
    exact ⟨hs 4 (by omega) j (by omega), hs 5 (by omega) j (by omega)⟩
  · intro j hj
    simp only [List.length_reverse, List.length_map, length_clearChain] at hj
    exact hs 6 (by omega) j (by omega)

/-- **The preparation of the digon keeps a property of the names** that the host ribbon written by `d`, the leaves of
`d` and the slots of the steps up to four have. -/
theorem names_tag2PrepareT_in (M : LiveMap) (hostIn : ℕ → ℕ) (root : ℕ → ℕ) (stem : ℕ → List StripLink)
    (fringe : ℕ → List FringeLeaf) (d b : ℕ) (m : Macro) {J : ℕ} {P : ℕ → Prop}
    (hm : NamesIn P m) (hd : P (hostName (M.name d))) (hfd : ∀ f ∈ fringe d, LeafNamesIn P f)
    (hs : ∀ k ≤ 6, ∀ j ≤ J, P (sweepName b k j)) (hJ : 2 * ((fringe d).map fun f => f.links.length + 2).sum + 6 ≤ J) :
    NamesIn P (T.tag2PrepareT M hostIn root stem fringe d b m) := by
  unfold tag2PrepareT
  have hO := length_leafOld_le_sum (fringe d)
  refine T.names_leafPrepare_in (T.names_leafPrepare_in (T.names_passOpt_in (names_extendWords_in hm)
    (fun e _ => ?_) (hs 0 (by omega) 0 (by omega)) (hs 0 (by omega) 1 (by omega)) (hs 0 (by omega) 2 (by omega)) hd
    hfd) fun j hj => hs 1 (by omega) j (by omega)) fun j hj => hs 4 (by omega) j (by omega)
  unfold passName
  have := List.idxOf_le_length (l := (fringe d).flatMap leafOld) (a := e)
  exact hs 0 (by omega) _ (by omega)

/-- The legs of the endpoint at the leaf: its leg from the stem of `d` passed over its leaves. -/
theorem passLinks_end_in (root : ℕ → ℕ) (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf)
    (d b : ℕ) {P : ℕ → Prop} (hr : P (root d)) (hst : ∀ l ∈ stem d, P l.2.2.1) (h₀ : P (sweepName b 0 0)) :
    P (linkEnd (root d) (passLinks (fringe d) (stem d) (sweepName b 0 0) (sweepName b 0 1) (sweepName b 0 2))) := by
  refine linkEnd_in _ _ hr fun l hl => ?_
  unfold passLinks at hl
  split_ifs at hl
  · exact hst l hl
  · rcases List.mem_append.mp hl with hl | hl
    · exact hst l hl
    · rw [List.mem_singleton] at hl
      rw [hl]
      exact h₀

/-- **The names of the drawing after the black leaf petal with grafts** have every property that the names of the
drawing, of the data the move reads and of its slots have. -/
theorem names_tag2Write_in (M : LiveMap) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ) (root : ℕ → ℕ)
    (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf) (d b : ℕ) (m : Macro) {K₀ J : ℕ} {P : ℕ → Prop}
    (hm : NamesIn P m) (hhd : P (hostIn d)) (hnd : P (hostName (M.name d)))
    (hfd : ∀ f ∈ fringe d, LeafNamesIn P f) (hfe : ∀ f ∈ fringe (M.face d), LeafNamesIn P f)
    (hst : ∀ o ∈ [d, M.face d, M.rot (M.rot (M.face d))], P (root o) ∧ ∀ l ∈ stem o, P l.2.2.1)
    (hs : ∀ k ≤ K₀, ∀ j ≤ J, P (sweepName b k j))
    (hK : 10 + 2 * (tag1Interval M hostIn fringe d b).length ≤ K₀)
    (hJ : 4 * ((tag1Interval M hostIn fringe d b).map fun f => f.links.length + 2).sum +
      4 * tag2PrepCount M legs root stem fringe d ≤ J) :
    NamesIn P (T.tag2Write M hostIn legs root stem fringe d b m) := by
  dsimp only [tag2Write]
  have hY : ((fringe d).map fun f => f.links.length + 2).sum + (tag1OthersY M legs root d).length + 20 ≤
      tag2PrepCount M legs root stem fringe d := by
    unfold tag2PrepCount
    omega
  obtain ⟨eU, eV⟩ := sweepEnd2_othersCount (M.shore (M.face d)) b (tag1Interval M hostIn fringe d b).length 8
    (tag1Interval M hostIn fringe d b) (tag1SideY M legs root stem d b)
    (leafSide (root d) (passLinks (fringe d) (stem d) (sweepName b 0 0) (sweepName b 0 1) (sweepName b 0 2)) b 1)
    (passIn (fringe d) (hostIn d) (hostName (M.name d)))
  have hl0 : (leafSide (root d) (passLinks (fringe d) (stem d) (sweepName b 0 0) (sweepName b 0 1) (sweepName b 0 2))
      b 1).others.length = 0 := rfl
  have hIw := length_le_weight (tag1Interval M hostIn fringe d b)
  have hO := length_leafOld_le_sum (fringe d)
  have hP := T.names_tag2Prepare_in M hostIn legs root stem fringe d b m hm hnd hfd
    (fun k hk j hj => hs k (by omega) j hj) (J := J) (by omega)
  have hint := tag1Interval_leafNamesIn M hostIn fringe d b hhd hnd hfd hfe (fun j hj => hs 0 (by omega) j hj)
    (J := J) (by omega)
  have hd := hst d (by simp)
  have he := hst (M.face d) (by simp)
  have hay := hst (M.rot (M.rot (M.face d))) (by simp)
  have hU : P ((tag1SideY M legs root stem d b).n) ∧ P ((tag1SideY M legs root stem d b).r) ∧
      P ((tag1SideY M legs root stem d b).ℓ) ∧ P ((tag1SideY M legs root stem d b).bin) :=
    ⟨hs 6 (by omega) 1 (by omega), linkEnd_in _ _ hay.1 hay.2, linkEnd_in _ _ he.1 he.2, hs 0 (by omega) 4 (by omega)⟩
  have hV : P ((leafSide (root d) (passLinks (fringe d) (stem d) (sweepName b 0 0) (sweepName b 0 1)
      (sweepName b 0 2)) b 1).n) ∧ P ((leafSide (root d) (passLinks (fringe d) (stem d) (sweepName b 0 0)
      (sweepName b 0 1) (sweepName b 0 2)) b 1).ℓ) :=
    ⟨hs 1 (by omega) 0 (by omega), passLinks_end_in root stem fringe d b hd.1 hd.2 (hs 0 (by omega) 0 (by omega))⟩
  have hSw := T.names_sweep2_in (M.shore (M.face d)) b m.1.length K₀ J P hs (tag1Interval M hostIn fringe d b).length 8
    (tag1Interval M hostIn fringe d b) (T.tag2Prepare M hostIn legs root stem fringe d b m)
    (tag1SideY M legs root stem d b)
    (leafSide (root d) (passLinks (fringe d) (stem d) (sweepName b 0 0) (sweepName b 0 1) (sweepName b 0 2)) b 1)
    (hostIn (M.face d)) (passIn (fringe d) (hostIn d) (hostName (M.name d))) (by omega) (by omega) hP hint hU hV
  refine names_mergeRegion_in (T.names_close2_in hSw fun j hj => ?_)
  rw [eU, tag1SideY_others_length] at hj
  exact ⟨hs _ (by omega) j (by omega), hs _ (by omega) j (by omega)⟩

/-- **The names of the drawing after the black leaf petal without grafts** have every property that the names of the
drawing, of the data the move reads and of its slots have. -/
theorem names_tag2WriteBare_in (M : LiveMap) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ) (root : ℕ → ℕ)
    (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf) (d b : ℕ) (m : Macro) {K₀ J : ℕ} {P : ℕ → Prop}
    (hm : NamesIn P m) (hhd : P (hostIn d)) (hnd : P (hostName (M.name d)))
    (hfd : ∀ f ∈ fringe d, LeafNamesIn P f) (hfe : ∀ f ∈ fringe (M.face d), LeafNamesIn P f)
    (hst : ∀ o ∈ [d, M.face d, M.rot (M.rot (M.face d))], P (root o) ∧ ∀ l ∈ stem o, P l.2.2.1)
    (hs : ∀ k ≤ K₀, ∀ j ≤ J, P (sweepName b k j))
    (hK : 10 + 2 * (tag1Interval M hostIn fringe d b).length ≤ K₀)
    (hJ : 4 * ((tag1Interval M hostIn fringe d b).map fun f => f.links.length + 2).sum +
      4 * tag2PrepCount M legs root stem fringe d ≤ J) :
    NamesIn P (T.tag2WriteBare M hostIn legs root stem fringe d b m) := by
  dsimp only [tag2WriteBare]
  have hY : ((fringe d).map fun f => f.links.length + 2).sum + (tag1OthersY M legs root d).length + 20 ≤
      tag2PrepCount M legs root stem fringe d := by
    unfold tag2PrepCount
    omega
  obtain ⟨eU, -⟩ := sweepEnd2_othersCount (M.shore (M.face d)) b (tag1Interval M hostIn fringe d b).length 8
    (tag1Interval M hostIn fringe d b) (tag1SideY M legs root stem d b)
    (leafSide (root d) (passLinks (fringe d) (stem d) (sweepName b 0 0) (sweepName b 0 1) (sweepName b 0 2)) b 1)
    (passIn (fringe d) (hostIn d) (hostName (M.name d)))
  have hO := length_leafOld_le_sum (fringe d)
  have hP := T.names_tag2Prepare_in M hostIn legs root stem fringe d b m hm hnd hfd
    (fun k hk j hj => hs k (by omega) j hj) (J := J) (by omega)
  have hint := tag1Interval_leafNamesIn M hostIn fringe d b hhd hnd hfd hfe (fun j hj => hs 0 (by omega) j hj)
    (J := J) (by omega)
  have hd := hst d (by simp)
  have he := hst (M.face d) (by simp)
  have hay := hst (M.rot (M.rot (M.face d))) (by simp)
  have hU : P ((tag1SideY M legs root stem d b).n) ∧ P ((tag1SideY M legs root stem d b).r) ∧
      P ((tag1SideY M legs root stem d b).ℓ) ∧ P ((tag1SideY M legs root stem d b).bin) :=
    ⟨hs 6 (by omega) 1 (by omega), linkEnd_in _ _ hay.1 hay.2, linkEnd_in _ _ he.1 he.2, hs 0 (by omega) 4 (by omega)⟩
  have hV : P ((leafSide (root d) (passLinks (fringe d) (stem d) (sweepName b 0 0) (sweepName b 0 1)
      (sweepName b 0 2)) b 1).n) ∧ P ((leafSide (root d) (passLinks (fringe d) (stem d) (sweepName b 0 0)
      (sweepName b 0 1) (sweepName b 0 2)) b 1).ℓ) :=
    ⟨hs 1 (by omega) 0 (by omega), passLinks_end_in root stem fringe d b hd.1 hd.2 (hs 0 (by omega) 0 (by omega))⟩
  have hSw := T.names_sweep2_in (M.shore (M.face d)) b m.1.length K₀ J P hs (tag1Interval M hostIn fringe d b).length 8
    (tag1Interval M hostIn fringe d b) (T.tag2Prepare M hostIn legs root stem fringe d b m)
    (tag1SideY M legs root stem d b)
    (leafSide (root d) (passLinks (fringe d) (stem d) (sweepName b 0 0) (sweepName b 0 1) (sweepName b 0 2)) b 1)
    (hostIn (M.face d)) (passIn (fringe d) (hostIn d) (hostName (M.name d))) (by omega) (by omega) hP hint hU hV
  refine names_mergeRegion_in (T.names_closeBare_in hSw fun j hj => ?_)
  rw [eU, tag1SideY_others_length] at hj
  exact hs _ (by omega) j (by omega)

/-- **The names of the drawing after the black leaf petal whose hub has degree two** have every property that the
names of the drawing, of the data the move reads and of its slots have. -/
theorem names_tag2WriteDigon_in (M : LiveMap) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ) (root : ℕ → ℕ)
    (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf) (d b : ℕ) (m : Macro) {K₀ J : ℕ} {P : ℕ → Prop}
    (hm : NamesIn P m) (hhd : P (hostIn d)) (hnd : P (hostName (M.name d)))
    (hfd : ∀ f ∈ fringe d, LeafNamesIn P f) (hfe : ∀ f ∈ fringe (M.face d), LeafNamesIn P f)
    (hst : ∀ o ∈ [d, M.face d, M.rot (M.rot (M.face d))], P (root o) ∧ ∀ l ∈ stem o, P l.2.2.1)
    (hs : ∀ k ≤ K₀, ∀ j ≤ J, P (sweepName b k j))
    (hK : 10 + 2 * (tag1Interval M hostIn fringe d b).length ≤ K₀)
    (hJ : 4 * ((tag1Interval M hostIn fringe d b).map fun f => f.links.length + 2).sum +
      4 * tag2PrepCount M legs root stem fringe d ≤ J) :
    NamesIn P (T.tag2WriteDigon M hostIn root stem fringe d b m) := by
  dsimp only [tag2WriteDigon]
  have hY : ((fringe d).map fun f => f.links.length + 2).sum + 20 ≤ tag2PrepCount M legs root stem fringe d := by
    unfold tag2PrepCount
    omega
  have eO := sweepEndT_others (M.shore (M.face d)) b (tag1Interval M hostIn fringe d b).length 8
    (tag1Interval M hostIn fringe d b) (leafSide (root (M.face d)) (stem (M.face d)) b 4)
    (leafSide (root d) (passLinks (fringe d) (stem d) (sweepName b 0 0) (sweepName b 0 1) (sweepName b 0 2)) b 1)
    (hostName (M.name (M.face d))) (passIn (fringe d) (hostIn d) (hostName (M.name d)))
  have hl₁ : (leafSide (root (M.face d)) (stem (M.face d)) b 4).others.length = 0 := rfl
  have hl₂ : (leafSide (root d) (passLinks (fringe d) (stem d) (sweepName b 0 0) (sweepName b 0 1) (sweepName b 0 2))
      b 1).others.length = 0 := rfl
  have hIw := length_le_weight (tag1Interval M hostIn fringe d b)
  have hO := length_leafOld_le_sum (fringe d)
  have hP := T.names_tag2PrepareT_in M hostIn root stem fringe d b m hm hnd hfd
    (fun k hk j hj => hs k (by omega) j hj) (J := J) (by omega)
  have hint := tag1Interval_leafNamesIn M hostIn fringe d b hhd hnd hfd hfe (fun j hj => hs 0 (by omega) j hj)
    (J := J) (by omega)
  have hd := hst d (by simp)
  have he := hst (M.face d) (by simp)
  have hU : P ((leafSide (root (M.face d)) (stem (M.face d)) b 4).n) ∧
      P ((leafSide (root (M.face d)) (stem (M.face d)) b 4).ℓ) :=
    ⟨hs 4 (by omega) 0 (by omega), linkEnd_in _ _ he.1 he.2⟩
  have hV : P ((leafSide (root d) (passLinks (fringe d) (stem d) (sweepName b 0 0) (sweepName b 0 1)
      (sweepName b 0 2)) b 1).n) ∧ P ((leafSide (root d) (passLinks (fringe d) (stem d) (sweepName b 0 0)
      (sweepName b 0 1) (sweepName b 0 2)) b 1).ℓ) :=
    ⟨hs 1 (by omega) 0 (by omega), passLinks_end_in root stem fringe d b hd.1 hd.2 (hs 0 (by omega) 0 (by omega))⟩
  have hSw := T.names_sweepT_in (M.shore (M.face d)) b m.1.length K₀ J P hs (tag1Interval M hostIn fringe d b).length 8
    (tag1Interval M hostIn fringe d b) (T.tag2PrepareT M hostIn root stem fringe d b m)
    (leafSide (root (M.face d)) (stem (M.face d)) b 4)
    (leafSide (root d) (passLinks (fringe d) (stem d) (sweepName b 0 0) (sweepName b 0 1) (sweepName b 0 2)) b 1)
    (hostIn (M.face d)) (passIn (fringe d) (hostIn d) (hostName (M.name d))) (by omega) (by omega) hP hint hU hV
  exact T.names_closeDigon_in hSw fun j hj => ⟨hs _ (by omega) j (by omega), hs _ (by omega) j (by omega)⟩

/-- **The names of the drawing after the black leaf petal with a hub of degree at least three** have every property
that the names of the drawing, of the data the move reads and of its slots have. -/
theorem names_tag2WriteHub_in (M : LiveMap) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ) (root : ℕ → ℕ)
    (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf) (d b : ℕ) (m : Macro) {K₀ J : ℕ} {P : ℕ → Prop}
    (hm : NamesIn P m) (hhd : P (hostIn d)) (hnd : P (hostName (M.name d)))
    (hfd : ∀ f ∈ fringe d, LeafNamesIn P f) (hfe : ∀ f ∈ fringe (M.face d), LeafNamesIn P f)
    (hst : ∀ o ∈ [d, M.face d, M.rot (M.rot (M.face d))], P (root o) ∧ ∀ l ∈ stem o, P l.2.2.1)
    (hs : ∀ k ≤ K₀, ∀ j ≤ J, P (sweepName b k j))
    (hK : 10 + 2 * (tag1Interval M hostIn fringe d b).length ≤ K₀)
    (hJ : 4 * ((tag1Interval M hostIn fringe d b).map fun f => f.links.length + 2).sum +
      4 * tag2PrepCount M legs root stem fringe d ≤ J) :
    NamesIn P (T.tag2WriteHub M hostIn legs root stem fringe d b m) := by
  unfold tag2WriteHub
  split_ifs
  · exact T.names_tag2WriteBare_in M hostIn legs root stem fringe d b m hm hhd hnd hfd hfe hst hs hK hJ
  · exact T.names_tag2Write_in M hostIn legs root stem fringe d b m hm hhd hnd hfd hfe hst hs hK hJ

end ReplayTable

end SymPlGH.Record.Direct
