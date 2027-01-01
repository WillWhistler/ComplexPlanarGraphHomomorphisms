module

public import SymPlGH.Even.Direct.Tag1Names

/-!
# The record of the black bigon move

Lemma 14.23 (the count). The events of the black bigon move are the
pass of the corner of `d`, the four clearings of the preparation, the events of the sweep and the two clearings that
close the face (`tag1Events`). A slide continues one wire (`evSize_slideEvents`), and a pass of a leaf over the rest of
the interval adds the events of a corner pass over the rest, so the record of the sweep grows by at most the leaves of
the interval times a multiple of its weight (`evSize_sweepEvents`), and the record of the move by at most ten times
the bound on the growth of its drawing (`evSize_tag1Events`). The events touch names of the written data and slots of
the move (`names_tag1Events_le`).
-/

@[expose] public section

set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Record.Direct.LiveMap SymPlGH.Record.Direct.ReplayTable

/-- The slide events have three intervals. -/
theorem evSize_slideEvents (len : ℕ → ℕ) (y₂ ym : ℕ) : evSize (slideEvents len y₂ ym) = 3 := rfl

/-- The names of the slide events are at most `X`. -/
theorem names_slideEvents_le (len : ℕ → ℕ) {y₂ ym X : ℕ} (hy : y₂ ≤ X) (hm : ym ≤ X) :
    ∀ e ∈ recordNames (slideEvents len y₂ ym), e ≤ X := by
  refine names_le_cons (fun iv hiv => ?_) names_le_nil
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hiv
  rcases hiv with rfl | rfl
  · exact hy
  · exact hm

/-- The size of the reversed clearing step events is linear in the links and names. -/
theorem evSize_clearStepEventsRev (m : Macro) (base k : ℕ) (os : List ℕ) (links : List StripLink) :
    evSize (clearStepEventsRev m base k os links) ≤ 7 * links.length + 3 * os.length + 6 := by
  rw [clearStepEventsRev_eq]
  have := evSize_clearStepEvents m base k os.reverse links
  rwa [List.length_reverse] at this

/-- The names of the reversed clearing step events are at most `X`. -/
theorem names_clearStepEventsRev_le (m : Macro) (base k : ℕ) (os : List ℕ) (links : List StripLink) {X : ℕ}
    (hl : ∀ l ∈ links, l.1 ≤ X ∧ l.2.1 ≤ X) (hs : ∀ j ≤ 2 * os.length + 2 * links.length, sweepName base k j ≤ X) :
    ∀ e ∈ recordNames (clearStepEventsRev m base k os links), e ≤ X := by
  rw [clearStepEventsRev_eq]
  exact clearStepEvents_names_le m base k os.reverse links hl (by rw [List.length_reverse]; exact hs)

/-- The ends of the two strips at the end of the sweep are names of the endpoints or slots of the sweep. -/
theorem sweepEnd_y_le (s : Bool) (base K X : ℕ) (hs : ∀ k' ≤ K, sweepName base k' 0 ≤ X) :
    ∀ (n k : ℕ) (fs : List FringeLeaf) (U V : SlideSide) (uOut vIn : ℕ), k + 2 * fs.length ≤ K → U.y₁ ≤ X →
      V.y₂ ≤ X → (sweepEnd s base n k fs U V uOut vIn).1.y₁ ≤ X ∧ (sweepEnd s base n k fs U V uOut vIn).2.1.y₂ ≤ X
  | 0, _, _, _, _, _, _, _, hU, hV => ⟨hU, hV⟩
  | _ + 1, _, [], _, _, _, _, _, hU, hV => ⟨hU, hV⟩
  | n + 1, k, f :: rest, U, V, uOut, vIn, hK, hU, hV => by
      simp only [List.length_cons] at hK
      simp only [sweepEnd]
      split_ifs
      · exact sweepEnd_y_le s base K X hs n (k+1) rest _ V _ vIn (by omega) (hs k (by omega)) hV
      · refine sweepEnd_y_le s base K X hs n (k+2) _ U _ uOut _ ?_ hU (hs (k+1) (by omega))
        rw [shiftPath_length, List.length_map]
        omega

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- **The record of the sweep** grows by at most the leaves of the interval times a multiple of its weight. -/
theorem evSize_sweepEvents (s : Bool) (base e₀ L : ℕ) : ∀ (n k : ℕ) (fs : List FringeLeaf) (m : Macro)
    (U V : SlideSide) (uIn vIn : ℕ), (fs.map fun f => f.links.length + 2).sum ≤ L →
    evSize (T.sweepEvents s base e₀ n k fs m U V uIn vIn) ≤ fs.length * (20 * L + 12) := by
  intro n
  induction n with
  | zero => intro k fs m U V uIn vIn _; simp [sweepEvents]
  | succ n ih =>
      intro k fs m U V uIn vIn hL
      rcases fs with _ | ⟨f, rest⟩
      · simp [sweepEvents]
      have hL' : (rest.map fun f => f.links.length + 2).sum + (f.links.length + 2) ≤ L := by
        simp only [List.map_cons, List.sum_cons] at hL
        omega
      simp only [List.length_cons, add_one_mul]
      by_cases hf : f.shore = s
      · simp only [sweepEvents, hf, ↓reduceIte, evSize_append, evSize_slideEvents]
        have := ih (k+1) rest (T.slideAfterJ m s f U uIn base k e₀) { U with y₁ := sweepName base k 0 } V uIn vIn
          (by omega)
        omega
      · simp only [sweepEvents, hf, ↓reduceIte, evSize_append, evSize_slideEvents]
        have hp : evSize (if rest = [] then [] else passEvents (fun e => (macroWord m e).length)
            (fun j => sweepName base (k+1) (3 + j)) (sweepPassName base k rest) rest (sweepName base k 4)
            (sweepName base k 5)) ≤ 20 * L + 6 := by
          split_ifs
          · simp
          · exact (evSize_passEvents _ _ _ _ _ _).trans (by omega)
        have := ih (k+2) (shiftPath f.hostIn f.hostOut (rest.map (renameLeaf (sweepPassName base k rest))))
          (T.slideBeforeJ (T.passOpt m (!s) (sweepPassName base k rest) rest (linkEnd f.leg f.links) f.hostIn vIn
            f.hostOut (sweepName base k 3) (sweepName base k 4) (sweepName base k 5) e₀) s
            (passedLeaf rest f (sweepName base k 3) (sweepName base k 4) (sweepName base k 5) vIn) V uIn vIn base k
            e₀) U { V with y₂ := sweepName base (k+1) 0 } uIn
          (passedLeaf rest f (sweepName base k 3) (sweepName base k 4) (sweepName base k 5) vIn).hostIn
          (by rw [sum_shiftPath (fun n => n + 2), sum_renameLeaf (fun n => n + 2)]; omega)
        rw [shiftPath_length, List.length_map] at this
        omega

/-- **The names of the events of the sweep** are names of the leaves of the interval, of the two strips and slots of
the sweep. -/
theorem names_sweepEvents_le (s : Bool) (base e₀ K J X : ℕ) (hs : ∀ k' ≤ K, ∀ j ≤ J, sweepName base k' j ≤ X) :
    ∀ (n k : ℕ) (fs : List FringeLeaf) (m : Macro) (U V : SlideSide) (uIn vIn : ℕ),
      k + 2 * fs.length ≤ K → 6 + 4 * (fs.map fun f => f.links.length + 2).sum ≤ J →
      (∀ f ∈ fs, LeafNamesLe X f) → U.y₁ ≤ X → V.y₂ ≤ X →
      ∀ e ∈ recordNames (T.sweepEvents s base e₀ n k fs m U V uIn vIn), e ≤ X := by
  intro n
  induction n with
  | zero => intro k fs m U V uIn vIn _ _ _ _ _; simp [sweepEvents, recordNames]
  | succ n ih =>
      intro k fs m U V uIn vIn hK hJ hfs hU hV
      rcases fs with _ | ⟨f, rest⟩
      · simp [sweepEvents, recordNames]
      simp only [List.length_cons, List.map_cons, List.sum_cons] at hK hJ
      have hrest : ∀ g ∈ rest, LeafNamesLe X g := fun g hg => hfs g (List.mem_cons_of_mem _ hg)
      have hf := hfs f List.mem_cons_self
      by_cases hsh : f.shore = s
      · simp only [sweepEvents, hsh, ↓reduceIte]
        exact names_le_append (names_le_append (names_slideEvents_le _ hU (hs k (by omega) 0 (by omega)))
          (names_slideEvents_le _ (hs k (by omega) 0 (by omega)) (hs k (by omega) 3 (by omega))))
          (ih (k+1) rest _ { U with y₁ := sweepName base k 0 } V uIn vIn (by omega) (by omega) hrest
            (hs k (by omega) 0 (by omega)) hV)
      · simp only [sweepEvents, hsh, ↓reduceIte]
        have hσ : ∀ e, sweepPassName base k rest e ≤ X := sweepPassName_le hs (by omega) (by omega)
        have hc := length_pathCrossings rest
        have hd := sum_double_le rest
        refine names_le_append (names_le_append (names_le_append ?_
          (names_slideEvents_le _ hV (hs (k+1) (by omega) 0 (by omega))))
          (names_slideEvents_le _ hV (hs k (by omega) 0 (by omega))))
          (ih (k+2) _ _ U { V with y₂ := sweepName base (k+1) 0 } uIn _ ?_ ?_ ?_ hU
            (hs (k+1) (by omega) 0 (by omega)))
        · split_ifs
          · exact names_le_nil
          · refine passEvents_names_le _ _ _ _ _ _ (hs k (by omega) 4 (by omega)) (hs k (by omega) 5 (by omega))
              (fun e he => ⟨?_, hσ e⟩) (fun j hj => hs (k+1) (by omega) _ (by omega))
            obtain ⟨g, hg, he'⟩ := List.mem_flatMap.mp he
            exact leafOld_le (hrest g hg) e he'
        · rw [shiftPath_length, List.length_map]
          omega
        · rw [sum_shiftPath (fun n => n + 2), sum_renameLeaf (fun n => n + 2)]
          omega
        · refine shiftPath_leafNames hf.2.2.1 hf.2.2.2.1 fun g hg => ?_
          obtain ⟨g', hg', rfl⟩ := List.mem_map.mp hg
          exact renameLeaf_leafNames (hrest g' hg') hσ


/-- The two endpoints and the host ribbon between them at the end of the sweep of the black bigon move. -/
def tag1End (M : LiveMap) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ) (root : ℕ → ℕ) (stem : ℕ → List StripLink)
    (fringe : ℕ → List FringeLeaf) (d b : ℕ) : SlideSide × SlideSide × ℕ :=
  sweepEnd (M.shore (M.face d)) b (tag1Interval M hostIn fringe d b).length 8 (tag1Interval M hostIn fringe d b)
    (tag1SideY M legs root stem d b) (tag1SideX M legs root stem fringe d b) (hostName (M.name (M.face d)))
    (passIn (fringe d) (hostIn d) (hostName (M.name d)))

/-- **The events of the black bigon move**, with the drawings their word lengths are read from left open. -/
theorem tag1Events_shape (M : LiveMap) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ) (root : ℕ → ℕ)
    (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf) (d b : ℕ) (m : Macro) :
    ∃ m₀ m₁ m₂ m₃ m₄ m₅ m₆ m₇ : Macro, T.tag1Events M hostIn legs root stem fringe d b m =
      (if fringe d = [] then [] else passEvents (fun x => (macroWord m₀ x).length) (fun j => sweepName b 1 (3 + j))
        (passName b 0 5 ((fringe d).flatMap leafOld)) (fringe d) (sweepName b 0 1) (sweepName b 0 2)) ++
      clearStepEventsRev m₁ b 2 (tag1OthersX M legs root d ++ [root (M.rotBefore (M.pair (M.face d)))])
        ((sweepName b 1 1, sweepName b 1 2, root d, false) ::
          passLinks (fringe d) (stem d) (sweepName b 0 0) (sweepName b 0 1) (sweepName b 0 2)) ++
      clearStepEventsRev m₂ b 3 (linkEnd (root d) (passLinks (fringe d) (stem d) (sweepName b 0 0) (sweepName b 0 1)
        (sweepName b 0 2)) :: ((clearChain b 2 (tag1OthersX M legs root d).reverse 2).map (·.2.1)).reverse)
        ((sweepName b 2 0, sweepName b 2 2, root (M.rotBefore (M.pair (M.face d))), false) ::
          stem (M.rotBefore (M.pair (M.face d)))) ++
      clearStepEventsRev m₃ b 5 (root (M.rot (M.rot (M.face d))) :: tag1OthersY M legs root d)
        ((sweepName b 4 1, sweepName b 4 2, root (M.face d), false) :: stem (M.face d)) ++
      clearStepEventsRev m₄ b 6 (((clearChain b 5 (tag1OthersY M legs root d).reverse 0).map (·.2.1)).reverse ++
        [linkEnd (root (M.face d)) (stem (M.face d))])
        ((sweepName b 5 (2 * (tag1OthersY M legs root d).length),
          sweepName b 5 (2 * (tag1OthersY M legs root d).length + 2), root (M.rot (M.rot (M.face d))), false) ::
          stem (M.rot (M.rot (M.face d)))) ++
      T.sweepEvents (M.shore (M.face d)) b m.1.length (tag1Interval M hostIn fringe d b).length 8
        (tag1Interval M hostIn fringe d b) m₅ (tag1SideY M legs root stem d b) (tag1SideX M legs root stem fringe d b)
        (hostIn (M.face d)) (passIn (fringe d) (hostIn d) (hostName (M.name d))) ++
      clearStepEvents m₆ b (8 + 2 * (tag1Interval M hostIn fringe d b).length)
        ((tag1End M hostIn legs root stem fringe d b).2.1.others ++
          [(tag1End M hostIn legs root stem fringe d b).2.1.r])
        [((tag1End M hostIn legs root stem fringe d b).2.1.y₁, (tag1End M hostIn legs root stem fringe d b).2.1.y₂,
          (tag1End M hostIn legs root stem fringe d b).2.1.ℓ, false)] ++
      clearStepEvents m₇ b (8 + 2 * (tag1Interval M hostIn fringe d b).length + 1)
        ((tag1End M hostIn legs root stem fringe d b).1.r :: (tag1End M hostIn legs root stem fringe d b).1.others)
        [((tag1End M hostIn legs root stem fringe d b).1.y₁, (tag1End M hostIn legs root stem fringe d b).1.y₂,
          (tag1End M hostIn legs root stem fringe d b).1.ℓ, false)] :=
  ⟨_, _, _, _, _, _, _, _, rfl⟩


/-- The other ribbons of the end of the move are those of the `Y` side. -/
theorem tag1End_others (M : LiveMap) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ) (root : ℕ → ℕ)
    (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf) (d b : ℕ) :
    (tag1End M hostIn legs root stem fringe d b).1.others.length = (tag1OthersY M legs root d).length ∧
      (tag1End M hostIn legs root stem fringe d b).2.1.others.length = (tag1OthersX M legs root d).length := by
  obtain ⟨-, eU, -, eV⟩ := sweepEnd_sides (M.shore (M.face d)) b (tag1Interval M hostIn fringe d b).length 8
    (tag1Interval M hostIn fringe d b) (tag1SideY M legs root stem d b) (tag1SideX M legs root stem fringe d b)
    (hostName (M.name (M.face d))) (passIn (fringe d) (hostIn d) (hostName (M.name d)))
  unfold tag1End
  rw [eU, eV, tag1SideX_others_length, tag1SideY_others_length]
  exact ⟨rfl, rfl⟩

/-- **The record of the black bigon move** grows by at most ten times the bound on the growth of its drawing. -/
theorem evSize_tag1Events (M : LiveMap) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ) (root : ℕ → ℕ)
    (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf) (d b : ℕ) (m : Macro) :
    evSize (T.tag1Events M hostIn legs root stem fringe d b m) ≤
      10 * tag1GrowBound M hostIn legs root stem fringe d b := by
  obtain ⟨m₀, m₁, m₂, m₃, m₄, m₅, m₆, m₇, e⟩ := T.tag1Events_shape M hostIn legs root stem fringe d b m
  rw [e]
  simp only [evSize_append]
  have h₀ : evSize (if fringe d = [] then [] else passEvents (fun x => (macroWord m₀ x).length)
      (fun j => sweepName b 1 (3 + j)) (passName b 0 5 ((fringe d).flatMap leafOld)) (fringe d) (sweepName b 0 1)
      (sweepName b 0 2)) ≤ 20 * ((fringe d).map fun f => f.links.length + 2).sum + 6 := by
    split_ifs
    · simp
    · exact evSize_passEvents _ _ _ _ _ _
  have h₁ := evSize_clearStepEventsRev m₁ b 2 (tag1OthersX M legs root d ++ [root (M.rotBefore (M.pair (M.face d)))])
    ((sweepName b 1 1, sweepName b 1 2, root d, false) ::
      passLinks (fringe d) (stem d) (sweepName b 0 0) (sweepName b 0 1) (sweepName b 0 2))
  have h₂ := evSize_clearStepEventsRev m₂ b 3 (linkEnd (root d) (passLinks (fringe d) (stem d) (sweepName b 0 0)
    (sweepName b 0 1) (sweepName b 0 2)) :: ((clearChain b 2 (tag1OthersX M legs root d).reverse 2).map
      (·.2.1)).reverse)
    ((sweepName b 2 0, sweepName b 2 2, root (M.rotBefore (M.pair (M.face d))), false) ::
      stem (M.rotBefore (M.pair (M.face d))))
  have h₃ := evSize_clearStepEventsRev m₃ b 5 (root (M.rot (M.rot (M.face d))) :: tag1OthersY M legs root d)
    ((sweepName b 4 1, sweepName b 4 2, root (M.face d), false) :: stem (M.face d))
  have h₄ := evSize_clearStepEventsRev m₄ b 6 (((clearChain b 5 (tag1OthersY M legs root d).reverse 0).map
      (·.2.1)).reverse ++ [linkEnd (root (M.face d)) (stem (M.face d))])
    ((sweepName b 5 (2 * (tag1OthersY M legs root d).length),
      sweepName b 5 (2 * (tag1OthersY M legs root d).length + 2), root (M.rot (M.rot (M.face d))), false) ::
      stem (M.rot (M.rot (M.face d))))
  have hS := T.evSize_sweepEvents (M.shore (M.face d)) b m.1.length _ (tag1Interval M hostIn fringe d b).length 8
    (tag1Interval M hostIn fringe d b) m₅ (tag1SideY M legs root stem d b) (tag1SideX M legs root stem fringe d b)
    (hostIn (M.face d)) (passIn (fringe d) (hostIn d) (hostName (M.name d))) le_rfl
  have h₆ := evSize_clearStepEvents m₆ b (8 + 2 * (tag1Interval M hostIn fringe d b).length)
    ((tag1End M hostIn legs root stem fringe d b).2.1.others ++ [(tag1End M hostIn legs root stem fringe d b).2.1.r])
    [((tag1End M hostIn legs root stem fringe d b).2.1.y₁, (tag1End M hostIn legs root stem fringe d b).2.1.y₂,
      (tag1End M hostIn legs root stem fringe d b).2.1.ℓ, false)]
  have h₇ := evSize_clearStepEvents m₇ b (8 + 2 * (tag1Interval M hostIn fringe d b).length + 1)
    ((tag1End M hostIn legs root stem fringe d b).1.r :: (tag1End M hostIn legs root stem fringe d b).1.others)
    [((tag1End M hostIn legs root stem fringe d b).1.y₁, (tag1End M hostIn legs root stem fringe d b).1.y₂,
      (tag1End M hostIn legs root stem fringe d b).1.ℓ, false)]
  obtain ⟨oU, oV⟩ := tag1End_others M hostIn legs root stem fringe d b
  have hLa := length_passLinks_le (fringe d) (stem d) (sweepName b 0 0) (sweepName b 0 1) (sweepName b 0 2)
  simp only [List.length_append, List.length_cons, List.length_nil, List.length_reverse, List.length_map,
    length_clearChain, oU, oV] at h₁ h₂ h₃ h₄ h₆ h₇
  have hY : ((fringe d).map fun f => f.links.length + 2).sum + (tag1OthersX M legs root d).length +
      (tag1OthersY M legs root d).length + (stem d).length + (stem (M.face d)).length +
      (stem (M.rotBefore (M.pair (M.face d)))).length + (stem (M.rot (M.rot (M.face d)))).length + 20 =
      tag1PrepCount M legs root stem fringe d := rfl
  have hk : (tag1Interval M hostIn fringe d b).length *
      (20 * ((tag1Interval M hostIn fringe d b).map fun f => f.links.length + 2).sum + 12) ≤
      10 * ((tag1Interval M hostIn fringe d b).length *
        (4 * ((tag1Interval M hostIn fringe d b).map fun f => f.links.length + 2).sum +
          4 * tag1PrepCount M legs root stem fringe d + 30)) := by
    rw [← Nat.mul_left_comm]
    exact Nat.mul_le_mul_left _ (by omega)
  unfold tag1GrowBound
  rw [add_mul, Nat.mul_add]
  omega


/-- **The names of the events of the black bigon move** are below every bound of the names of the data it reads and
of its slots. -/
theorem names_tag1Events_le (M : LiveMap) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ) (root : ℕ → ℕ)
    (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf) (d b : ℕ) (m : Macro) {X K J : ℕ}
    (hhd : hostIn d ≤ X) (hnd : hostName (M.name d) ≤ X) (hfd : ∀ f ∈ fringe d, LeafNamesLe X f)
    (hfe : ∀ f ∈ fringe (M.face d), LeafNamesLe X f)
    (hst : ∀ o ∈ [d, M.face d, M.rotBefore (M.pair (M.face d)), M.rot (M.rot (M.face d))],
      root o ≤ X ∧ ∀ l ∈ stem o, l.1 ≤ X ∧ l.2.1 ≤ X ∧ l.2.2.1 ≤ X)
    (hs : ∀ k ≤ K, ∀ j ≤ J, sweepName b k j ≤ X)
    (hK : 10 + 2 * (tag1Interval M hostIn fringe d b).length ≤ K)
    (hJ : 4 * ((tag1Interval M hostIn fringe d b).map fun f => f.links.length + 2).sum +
      4 * tag1PrepCount M legs root stem fringe d ≤ J) :
    ∀ e ∈ recordNames (T.tag1Events M hostIn legs root stem fringe d b m), e ≤ X := by
  obtain ⟨m₀, m₁, m₂, m₃, m₄, m₅, m₆, m₇, e⟩ := T.tag1Events_shape M hostIn legs root stem fringe d b m
  rw [e]
  have hY : ((fringe d).map fun f => f.links.length + 2).sum + (tag1OthersX M legs root d).length +
      (tag1OthersY M legs root d).length + (stem d).length + (stem (M.face d)).length +
      (stem (M.rotBefore (M.pair (M.face d)))).length + (stem (M.rot (M.rot (M.face d)))).length + 20 =
      tag1PrepCount M legs root stem fringe d := rfl
  have hO := length_leafOld_le_sum (fringe d)
  have hc := length_pathCrossings (fringe d)
  have hdb := sum_double_le (fringe d)
  have hLa := length_passLinks_le (fringe d) (stem d) (sweepName b 0 0) (sweepName b 0 1) (sweepName b 0 2)
  obtain ⟨oU, oV⟩ := tag1End_others M hostIn legs root stem fringe d b
  have hd := hst d (by simp)
  have he := hst (M.face d) (by simp)
  have hbx := hst (M.rotBefore (M.pair (M.face d))) (by simp)
  have hay := hst (M.rot (M.rot (M.face d))) (by simp)
  have hint := tag1Interval_leafNames M hostIn fringe d b hhd hnd hfd hfe (fun j hj => hs 0 (by omega) j hj) (J := J)
    (by omega)
  have links₁ : ∀ l ∈ passLinks (fringe d) (stem d) (sweepName b 0 0) (sweepName b 0 1) (sweepName b 0 2),
      l.1 ≤ X ∧ l.2.1 ≤ X := by
    intro l hl
    unfold passLinks at hl
    split_ifs at hl
    · exact ⟨(hd.2 l hl).1, (hd.2 l hl).2.1⟩
    · rcases List.mem_append.mp hl with hl | hl
      · exact ⟨(hd.2 l hl).1, (hd.2 l hl).2.1⟩
      · rw [List.mem_singleton] at hl
        rw [hl]
        exact ⟨hs 0 (by omega) 1 (by omega), hs 0 (by omega) 2 (by omega)⟩
  have stemL : ∀ o ∈ [d, M.face d, M.rotBefore (M.pair (M.face d)), M.rot (M.rot (M.face d))],
      ∀ (a c : ℕ) (r : ℕ) (fr : Bool), a ≤ X → c ≤ X → ∀ l ∈ (a, c, r, fr) :: stem o, l.1 ≤ X ∧ l.2.1 ≤ X :=
    fun o ho a c r fr ha hc l hl => by
      rcases List.mem_cons.mp hl with rfl | hl
      · exact ⟨ha, hc⟩
      · exact ⟨((hst o ho).2 l hl).1, ((hst o ho).2 l hl).2.1⟩
  obtain ⟨-, -, eU2, -, -, -, -, eV1, -, -⟩ := sweepEnd_fixed (M.shore (M.face d)) b
    (tag1Interval M hostIn fringe d b).length 8 (tag1Interval M hostIn fringe d b) (tag1SideY M legs root stem d b)
    (tag1SideX M legs root stem fringe d b) (hostName (M.name (M.face d)))
    (passIn (fringe d) (hostIn d) (hostName (M.name d)))
  have hyU : (tag1SideY M legs root stem d b).y₁ ≤ X := hs 6 (by omega) 0 (by omega)
  have hyV : (tag1SideX M legs root stem fringe d b).y₂ ≤ X := by
    simp only [tag1SideX]
    exact hs 3 (by omega) _ (by simp only [List.length_reverse, List.length_map, length_clearChain]; omega)
  obtain ⟨eU1, eV2⟩ := sweepEnd_y_le (M.shore (M.face d)) b K X (fun k hk => hs k hk 0 (by omega))
    (tag1Interval M hostIn fringe d b).length 8 (tag1Interval M hostIn fringe d b) (tag1SideY M legs root stem d b)
    (tag1SideX M legs root stem fringe d b) (hostName (M.name (M.face d)))
    (passIn (fringe d) (hostIn d) (hostName (M.name d))) (by omega) hyU hyV
  refine names_le_append (names_le_append (names_le_append (names_le_append (names_le_append (names_le_append
    (names_le_append ?_ ?_) ?_) ?_) ?_) ?_) ?_) ?_
  · split_ifs
    · exact names_le_nil
    · refine passEvents_names_le _ _ _ _ _ _ (hs 0 (by omega) 1 (by omega)) (hs 0 (by omega) 2 (by omega))
        (fun e he => ⟨?_, ?_⟩) (fun j hj => hs 1 (by omega) _ (by omega))
      · obtain ⟨g, hg, he'⟩ := List.mem_flatMap.mp he
        exact leafOld_le (hfd g hg) e he'
      · unfold passName
        have := List.idxOf_le_length (l := (fringe d).flatMap leafOld) (a := e)
        exact hs 0 (by omega) _ (by omega)
  · refine names_clearStepEventsRev_le _ _ _ _ _ (fun l hl => ?_) (fun j hj => hs 2 (by omega) j ?_)
    · rcases List.mem_cons.mp hl with rfl | hl
      · exact ⟨hs 1 (by omega) 1 (by omega), hs 1 (by omega) 2 (by omega)⟩
      · exact links₁ l hl
    · simp only [List.length_append, List.length_cons, List.length_nil] at hj
      omega
  · refine names_clearStepEventsRev_le _ _ _ _ _
      (stemL _ (by simp) _ _ _ _ (hs 2 (by omega) 0 (by omega)) (hs 2 (by omega) 2 (by omega)))
      (fun j hj => hs 3 (by omega) j ?_)
    simp only [List.length_cons, List.length_reverse, List.length_map, length_clearChain] at hj
    omega
  · refine names_clearStepEventsRev_le _ _ _ _ _
      (stemL _ (by simp) _ _ _ _ (hs 4 (by omega) 1 (by omega)) (hs 4 (by omega) 2 (by omega)))
      (fun j hj => hs 5 (by omega) j ?_)
    simp only [List.length_cons] at hj
    omega
  · refine names_clearStepEventsRev_le _ _ _ _ _
      (stemL _ (by simp) _ _ _ _ (hs 5 (by omega) _ (by omega)) (hs 5 (by omega) _ (by omega)))
      (fun j hj => hs 6 (by omega) j ?_)
    simp only [List.length_append, List.length_cons, List.length_reverse, List.length_map, length_clearChain,
      List.length_nil] at hj
    omega
  · exact T.names_sweepEvents_le (M.shore (M.face d)) b m.1.length K J X hs _ 8 _ m₅ _ _ _ _ (by omega) (by omega)
      hint hyU hyV
  · refine clearStepEvents_names_le _ _ _ _ _ (fun l hl => ?_) (fun j hj => hs _ (by omega) j ?_)
    · rw [List.mem_singleton] at hl
      rw [hl]
      refine ⟨?_, eV2⟩
      unfold tag1End
      rw [eV1]
      simp only [tag1SideX]
      exact hs 3 (by omega) _ (by simp only [List.length_reverse, List.length_map, length_clearChain]; omega)
    · simp only [List.length_append, List.length_cons, List.length_nil, oV] at hj
      omega
  · refine clearStepEvents_names_le _ _ _ _ _ (fun l hl => ?_) (fun j hj => hs _ (by omega) j ?_)
    · rw [List.mem_singleton] at hl
      rw [hl]
      refine ⟨eU1, ?_⟩
      unfold tag1End
      rw [eU2]
      exact hs 6 (by omega) 2 (by omega)
    · simp only [List.length_cons, List.length_nil, oU] at hj
      omega

end ReplayTable

end SymPlGH.Record.Direct
