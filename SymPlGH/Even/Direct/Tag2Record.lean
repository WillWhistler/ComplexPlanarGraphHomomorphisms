module

public import SymPlGH.Even.Direct.Tag1Record
public import SymPlGH.Even.Direct.Tag2Names

/-!
# The record of the move of tag 2

Lemma 14.23 (the count). The events of the black leaf petal are the pass
of the corner of `d`, the clearings of the preparation, the events of the sweep and the clearings that close the face
(`tag2Events`, `tag2EventsBare`, `tag2EventsDigon`). A slide continues one wire, a graft continues one wire, and a pass
of a leaf over the rest of the interval adds the events of a corner pass over the rest, so the record of a sweep grows
by at most the leaves of the interval times a multiple of its weight (`evSize_sweepEvents2`, `evSize_sweepEventsT`),
and the record of the move by at most ten times the bound on the growth of its drawing (`evSize_tag2EventsHub`,
`evSize_tag2EventsDigon`). The events touch names of the written data and slots of the move (`names_tag2EventsHub_le`,
`names_tag2EventsDigon_le`).
-/

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Record.Direct.LiveMap SymPlGH.Record.Direct.ReplayTable

/-! ## The ends of the strips after the sweeps -/

/-- The outer ends of the strips of the two endpoints are kept by the sweep of the black leaf petal. -/
theorem sweepEnd2_ys (s : Bool) (base : ℕ) : ∀ (n k : ℕ) (fs : List FringeLeaf) (U : SlideSide) (V : GraftSide)
    (vIn : ℕ), (sweepEnd2 s base n k fs U V vIn).1.y₂ = U.y₂ ∧ (sweepEnd2 s base n k fs U V vIn).2.1.y₁ = V.y₁
  | 0, _, _, _, _, _ => ⟨rfl, rfl⟩
  | _ + 1, _, [], _, _, _ => ⟨rfl, rfl⟩
  | n + 1, k, f :: rest, U, V, vIn => by
      simp only [sweepEnd2]
      split_ifs
      · exact sweepEnd2_ys s base n (k+1) rest _ V vIn
      · exact sweepEnd2_ys s base n (k+2) _ U _ _

/-- The inner ends of the strips after the sweep of the black leaf petal are those before or slots of the sweep. -/
theorem sweepEnd2_ys_le (s : Bool) (base K₀ X : ℕ) (hs : ∀ k' ≤ K₀, sweepName base k' 0 ≤ X) :
    ∀ (n k : ℕ) (fs : List FringeLeaf) (U : SlideSide) (V : GraftSide) (vIn : ℕ), k + 2 * fs.length ≤ K₀ →
      U.y₁ ≤ X → V.y₂ ≤ X →
      (sweepEnd2 s base n k fs U V vIn).1.y₁ ≤ X ∧ (sweepEnd2 s base n k fs U V vIn).2.1.y₂ ≤ X
  | 0, _, _, _, _, _, _, hU, hV => ⟨hU, hV⟩
  | _ + 1, _, [], _, _, _, _, hU, hV => ⟨hU, hV⟩
  | n + 1, k, f :: rest, U, V, vIn, hK, hU, hV => by
      simp only [List.length_cons] at hK
      simp only [sweepEnd2]
      split_ifs
      · exact sweepEnd2_ys_le s base K₀ X hs n (k+1) rest _ V vIn (by omega) (hs k (by omega)) hV
      · refine sweepEnd2_ys_le s base K₀ X hs n (k+2) _ U _ _ ?_ hU (hs (k+1) (by omega))
        rw [shiftPath_length, List.length_map]
        omega

/-- The outer ends of the strips of the two endpoints are kept by the sweep of the digon. -/
theorem sweepEndT_ys (s : Bool) (base : ℕ) : ∀ (n k : ℕ) (fs : List FringeLeaf) (U V : GraftSide) (uOut vIn : ℕ),
    (sweepEndT s base n k fs U V uOut vIn).1.y₂ = U.y₂ ∧ (sweepEndT s base n k fs U V uOut vIn).2.1.y₁ = V.y₁
  | 0, _, _, _, _, _, _ => ⟨rfl, rfl⟩
  | _ + 1, _, [], _, _, _, _ => ⟨rfl, rfl⟩
  | n + 1, k, f :: rest, U, V, uOut, vIn => by
      simp only [sweepEndT]
      split_ifs
      · exact sweepEndT_ys s base n (k+1) rest _ V _ vIn
      · exact sweepEndT_ys s base n (k+2) _ U _ uOut _

/-- The inner ends of the strips after the sweep of the digon are those before or slots of the sweep. -/
theorem sweepEndT_ys_le (s : Bool) (base K₀ X : ℕ) (hs : ∀ k' ≤ K₀, sweepName base k' 0 ≤ X) :
    ∀ (n k : ℕ) (fs : List FringeLeaf) (U V : GraftSide) (uOut vIn : ℕ), k + 2 * fs.length ≤ K₀ →
      U.y₁ ≤ X → V.y₂ ≤ X →
      (sweepEndT s base n k fs U V uOut vIn).1.y₁ ≤ X ∧ (sweepEndT s base n k fs U V uOut vIn).2.1.y₂ ≤ X
  | 0, _, _, _, _, _, _, _, hU, hV => ⟨hU, hV⟩
  | _ + 1, _, [], _, _, _, _, _, hU, hV => ⟨hU, hV⟩
  | n + 1, k, f :: rest, U, V, uOut, vIn, hK, hU, hV => by
      simp only [List.length_cons] at hK
      simp only [sweepEndT]
      split_ifs
      · exact sweepEndT_ys_le s base K₀ X hs n (k+1) rest _ V _ vIn (by omega) (hs k (by omega)) hV
      · refine sweepEndT_ys_le s base K₀ X hs n (k+2) _ U _ uOut _ ?_ hU (hs (k+1) (by omega))
        rw [shiftPath_length, List.length_map]
        omega

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-! ## The sizes of the records of the sweeps -/

/-- **The record of the sweep of the black leaf petal** grows by at most the leaves of the interval times a multiple
of its weight. -/
theorem evSize_sweepEvents2 (s : Bool) (base e₀ L : ℕ) : ∀ (n k : ℕ) (fs : List FringeLeaf) (m : Macro)
    (U : SlideSide) (V : GraftSide) (uIn vIn : ℕ), (fs.map fun f => f.links.length + 2).sum ≤ L →
    evSize (T.sweepEvents2 s base e₀ n k fs m U V uIn vIn) ≤ fs.length * (20 * L + 12) := by
  intro n
  induction n with
  | zero => intro k fs m U V uIn vIn _; simp [sweepEvents2]
  | succ n ih =>
      intro k fs m U V uIn vIn hL
      rcases fs with _ | ⟨f, rest⟩
      · simp [sweepEvents2]
      have hL' : (rest.map fun f => f.links.length + 2).sum + (f.links.length + 2) ≤ L := by
        simp only [List.map_cons, List.sum_cons] at hL
        omega
      simp only [List.length_cons, add_one_mul]
      by_cases hf : f.shore = s
      · simp only [sweepEvents2, hf, ↓reduceIte, evSize_append, evSize_slideEvents]
        have := ih (k+1) rest (T.slideAfterJ m s f U uIn base k e₀) { U with y₁ := sweepName base k 0 } V uIn vIn
          (by omega)
        omega
      · simp only [sweepEvents2, hf, ↓reduceIte, evSize_append, evSize_slideEvents]
        have hp : evSize (if rest = [] then [] else passEvents (fun e => (macroWord m e).length)
            (fun j => sweepName base (k+1) (3 + j)) (sweepPassName base k rest) rest (sweepName base k 4)
            (sweepName base k 5)) ≤ 20 * L + 6 := by
          split_ifs
          · simp
          · exact (evSize_passEvents _ _ _ _ _ _).trans (by omega)
        have := ih (k+2) (shiftPath f.hostIn f.hostOut (rest.map (renameLeaf (sweepPassName base k rest))))
          (T.graftBefore (T.passOpt m (!s) (sweepPassName base k rest) rest (linkEnd f.leg f.links) f.hostIn vIn
            f.hostOut (sweepName base k 3) (sweepName base k 4) (sweepName base k 5) e₀) (!s)
            (passedLeaf rest f (sweepName base k 3) (sweepName base k 4) (sweepName base k 5) vIn) V.ℓ V.n V.y₁ V.y₂
            (sweepName base (k+1) 0)
            (passedLeaf rest f (sweepName base k 3) (sweepName base k 4) (sweepName base k 5) vIn).hostIn vIn uIn
            (sweepName base (k+1) 1) V.others) U
          { V with y₂ := sweepName base (k+1) 0, others := V.others ++ [sweepName base (k+1) 1] } uIn
          (passedLeaf rest f (sweepName base k 3) (sweepName base k 4) (sweepName base k 5) vIn).hostIn
          (by rw [sum_shiftPath (fun n => n + 2), sum_renameLeaf (fun n => n + 2)]; omega)
        rw [shiftPath_length, List.length_map] at this
        omega

/-- **The record of the sweep of the digon** grows by at most the leaves of the interval times a multiple of its
weight. -/
theorem evSize_sweepEventsT (s : Bool) (base e₀ L : ℕ) : ∀ (n k : ℕ) (fs : List FringeLeaf) (m : Macro)
    (U V : GraftSide) (uIn vIn : ℕ), (fs.map fun f => f.links.length + 2).sum ≤ L →
    evSize (T.sweepEventsT s base e₀ n k fs m U V uIn vIn) ≤ fs.length * (20 * L + 12) := by
  intro n
  induction n with
  | zero => intro k fs m U V uIn vIn _; simp [sweepEventsT]
  | succ n ih =>
      intro k fs m U V uIn vIn hL
      rcases fs with _ | ⟨f, rest⟩
      · simp [sweepEventsT]
      have hL' : (rest.map fun f => f.links.length + 2).sum + (f.links.length + 2) ≤ L := by
        simp only [List.map_cons, List.sum_cons] at hL
        omega
      simp only [List.length_cons, add_one_mul]
      by_cases hf : f.shore = s
      · simp only [sweepEventsT, hf, ↓reduceIte, evSize_append, evSize_slideEvents]
        have := ih (k+1) rest (T.graftAfter m s f U.ℓ U.n U.y₁ U.y₂ (sweepName base k 0) uIn f.hostIn f.hostOut
          (sweepName base k 1) U.others) { U with y₁ := sweepName base k 0, others := sweepName base k 1 :: U.others }
          V uIn vIn (by omega)
        omega
      · simp only [sweepEventsT, hf, ↓reduceIte, evSize_append, evSize_slideEvents]
        have hp : evSize (if rest = [] then [] else passEvents (fun e => (macroWord m e).length)
            (fun j => sweepName base (k+1) (3 + j)) (sweepPassName base k rest) rest (sweepName base k 4)
            (sweepName base k 5)) ≤ 20 * L + 6 := by
          split_ifs
          · simp
          · exact (evSize_passEvents _ _ _ _ _ _).trans (by omega)
        have := ih (k+2) (shiftPath f.hostIn f.hostOut (rest.map (renameLeaf (sweepPassName base k rest))))
          (T.graftBefore (T.passOpt m (!s) (sweepPassName base k rest) rest (linkEnd f.leg f.links) f.hostIn vIn
            f.hostOut (sweepName base k 3) (sweepName base k 4) (sweepName base k 5) e₀) (!s)
            (passedLeaf rest f (sweepName base k 3) (sweepName base k 4) (sweepName base k 5) vIn) V.ℓ V.n V.y₁ V.y₂
            (sweepName base (k+1) 0)
            (passedLeaf rest f (sweepName base k 3) (sweepName base k 4) (sweepName base k 5) vIn).hostIn vIn uIn
            (sweepName base (k+1) 1) V.others) U
          { V with y₂ := sweepName base (k+1) 0, others := V.others ++ [sweepName base (k+1) 1] } uIn
          (passedLeaf rest f (sweepName base k 3) (sweepName base k 4) (sweepName base k 5) vIn).hostIn
          (by rw [sum_shiftPath (fun n => n + 2), sum_renameLeaf (fun n => n + 2)]; omega)
        rw [shiftPath_length, List.length_map] at this
        omega

/-! ## The names of the records of the sweeps -/

/-- **The names of the events of the sweep of the black leaf petal** are names of the leaves of the interval, of the
two strips and slots of the sweep. -/
theorem names_sweepEvents2_le (s : Bool) (base e₀ K₀ J X : ℕ) (hs : ∀ k' ≤ K₀, ∀ j ≤ J, sweepName base k' j ≤ X) :
    ∀ (n k : ℕ) (fs : List FringeLeaf) (m : Macro) (U : SlideSide) (V : GraftSide) (uIn vIn : ℕ),
      k + 2 * fs.length ≤ K₀ → 6 + 4 * (fs.map fun f => f.links.length + 2).sum ≤ J →
      (∀ f ∈ fs, LeafNamesLe X f) → U.y₁ ≤ X → V.y₂ ≤ X →
      ∀ e ∈ recordNames (T.sweepEvents2 s base e₀ n k fs m U V uIn vIn), e ≤ X := by
  intro n
  induction n with
  | zero => intro k fs m U V uIn vIn _ _ _ _ _; simp [sweepEvents2, recordNames]
  | succ n ih =>
      intro k fs m U V uIn vIn hK hJ hfs hU hV
      rcases fs with _ | ⟨f, rest⟩
      · simp [sweepEvents2, recordNames]
      simp only [List.length_cons, List.map_cons, List.sum_cons] at hK hJ
      have hrest : ∀ g ∈ rest, LeafNamesLe X g := fun g hg => hfs g (List.mem_cons_of_mem _ hg)
      have hf := hfs f List.mem_cons_self
      by_cases hsh : f.shore = s
      · simp only [sweepEvents2, hsh, ↓reduceIte]
        exact names_le_append (names_le_append (names_slideEvents_le _ hU (hs k (by omega) 0 (by omega)))
          (names_slideEvents_le _ (hs k (by omega) 0 (by omega)) (hs k (by omega) 3 (by omega))))
          (ih (k+1) rest _ { U with y₁ := sweepName base k 0 } V uIn vIn (by omega) (by omega) hrest
            (hs k (by omega) 0 (by omega)) hV)
      · simp only [sweepEvents2, hsh, ↓reduceIte]
        have hσ : ∀ e, sweepPassName base k rest e ≤ X := sweepPassName_le hs (by omega) (by omega)
        have hc := length_pathCrossings rest
        have hd := sum_double_le rest
        refine names_le_append (names_le_append ?_
          (names_slideEvents_le _ hV (hs (k+1) (by omega) 0 (by omega))))
          (ih (k+2) _ _ U { V with y₂ := sweepName base (k+1) 0, others := V.others ++ [sweepName base (k+1) 1] } uIn
            _ ?_ ?_ ?_ hU (hs (k+1) (by omega) 0 (by omega)))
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

/-- **The names of the events of the sweep of the digon** are names of the leaves of the interval, of the two strips
and slots of the sweep. -/
theorem names_sweepEventsT_le (s : Bool) (base e₀ K₀ J X : ℕ) (hs : ∀ k' ≤ K₀, ∀ j ≤ J, sweepName base k' j ≤ X) :
    ∀ (n k : ℕ) (fs : List FringeLeaf) (m : Macro) (U V : GraftSide) (uIn vIn : ℕ),
      k + 2 * fs.length ≤ K₀ → 6 + 4 * (fs.map fun f => f.links.length + 2).sum ≤ J →
      (∀ f ∈ fs, LeafNamesLe X f) → U.y₁ ≤ X → V.y₂ ≤ X →
      ∀ e ∈ recordNames (T.sweepEventsT s base e₀ n k fs m U V uIn vIn), e ≤ X := by
  intro n
  induction n with
  | zero => intro k fs m U V uIn vIn _ _ _ _ _; simp [sweepEventsT, recordNames]
  | succ n ih =>
      intro k fs m U V uIn vIn hK hJ hfs hU hV
      rcases fs with _ | ⟨f, rest⟩
      · simp [sweepEventsT, recordNames]
      simp only [List.length_cons, List.map_cons, List.sum_cons] at hK hJ
      have hrest : ∀ g ∈ rest, LeafNamesLe X g := fun g hg => hfs g (List.mem_cons_of_mem _ hg)
      have hf := hfs f List.mem_cons_self
      by_cases hsh : f.shore = s
      · simp only [sweepEventsT, hsh, ↓reduceIte]
        exact names_le_append (names_slideEvents_le _ hU (hs k (by omega) 0 (by omega)))
          (ih (k+1) rest _ { U with y₁ := sweepName base k 0, others := sweepName base k 1 :: U.others } V uIn vIn
            (by omega) (by omega) hrest (hs k (by omega) 0 (by omega)) hV)
      · simp only [sweepEventsT, hsh, ↓reduceIte]
        have hσ : ∀ e, sweepPassName base k rest e ≤ X := sweepPassName_le hs (by omega) (by omega)
        have hc := length_pathCrossings rest
        have hd := sum_double_le rest
        refine names_le_append (names_le_append ?_
          (names_slideEvents_le _ hV (hs (k+1) (by omega) 0 (by omega))))
          (ih (k+2) _ _ U { V with y₂ := sweepName base (k+1) 0, others := V.others ++ [sweepName base (k+1) 1] } uIn
            _ ?_ ?_ ?_ hU (hs (k+1) (by omega) 0 (by omega)))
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

/-! ## The sizes of the records of the move -/

/-- If `a ≤ 10 * (4 * L + 4 * P + 30)`, then `n * a ≤ 10 * (n * (4 * L + 4 * P + 30))`. -/
theorem le_ten_bound {n L P a : ℕ} (h : a ≤ 10 * (4 * L + 4 * P + 30)) :
    n * a ≤ 10 * (n * (4 * L + 4 * P + 30)) :=
  calc n * a ≤ n * (10 * (4 * L + 4 * P + 30)) := Nat.mul_le_mul_left n h
    _ = 10 * (n * (4 * L + 4 * P + 30)) := by ring

/-- The record of the pass of the corner of `d` and of the preparation of the hub grows by at most ten times four times
the material it reads. -/
theorem evSize_tag2PrepEvents (M : LiveMap) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ) (root : ℕ → ℕ)
    (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf) (d b : ℕ) (m : Macro) :
    evSize (T.tag2PrepEvents M hostIn legs root stem fringe d b m) ≤ 40 * tag2PrepCount M legs root stem fringe d := by
  dsimp only [tag2PrepEvents]
  rw [evSize_append, evSize_append]
  have h₀ : ∀ m₃ : Macro, evSize (if fringe d = [] then [] else passEvents (fun x => (macroWord m₃ x).length)
      (fun j => sweepName b 1 (3 + j)) (passName b 0 5 ((fringe d).flatMap leafOld)) (fringe d) (sweepName b 0 1)
      (sweepName b 0 2)) ≤ 20 * ((fringe d).map fun f => f.links.length + 2).sum + 6 := fun m₃ => by
    split_ifs
    · simp
    · exact evSize_passEvents _ _ _ _ _ _
  have h₁ := fun m' : Macro => evSize_clearStepEventsRev m' b 5
    (root (M.rot (M.rot (M.face d))) :: tag1OthersY M legs root d)
    ((sweepName b 4 1, sweepName b 4 2, root (M.face d), false) :: stem (M.face d))
  have h₂ := fun m' : Macro => evSize_clearStepEventsRev m' b 6
    (((clearChain b 5 (tag1OthersY M legs root d).reverse 0).map (·.2.1)).reverse ++
      [linkEnd (root (M.face d)) (stem (M.face d))])
    ((sweepName b 5 (2 * (tag1OthersY M legs root d).length),
      sweepName b 5 (2 * (tag1OthersY M legs root d).length + 2), root (M.rot (M.rot (M.face d))), false) ::
      stem (M.rot (M.rot (M.face d))))
  refine (add_le_add (add_le_add (h₀ _) (h₁ _)) (h₂ _)).trans ?_
  simp only [List.length_append, List.length_cons, List.length_nil, List.length_reverse, List.length_map,
    length_clearChain, tag2PrepCount]
  omega

/-- The record of the preparation and of the sweep of the black leaf petal. -/
theorem evSize_tag2SweptEvents (M : LiveMap) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ) (root : ℕ → ℕ)
    (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf) (d b : ℕ) (m : Macro) :
    evSize (T.tag2SweptEvents M hostIn legs root stem fringe d b m) ≤ 40 * tag2PrepCount M legs root stem fringe d +
      (tag1Interval M hostIn fringe d b).length *
        (20 * ((tag1Interval M hostIn fringe d b).map fun f => f.links.length + 2).sum + 12) := by
  dsimp only [tag2SweptEvents]
  rw [evSize_append]
  exact add_le_add (T.evSize_tag2PrepEvents M hostIn legs root stem fringe d b m)
    (T.evSize_sweepEvents2 _ _ _ _ _ _ _ _ _ _ _ _ le_rfl)

/-- **The record of the black leaf petal with grafts** grows by at most ten times the bound on the growth of its
drawing. -/
theorem evSize_tag2Events (M : LiveMap) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ) (root : ℕ → ℕ)
    (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf) (d b : ℕ) (m : Macro) :
    evSize (T.tag2Events M hostIn legs root stem fringe d b m) ≤
      10 * tag2GrowBound M hostIn legs root stem fringe d b := by
  have hS := T.evSize_tag2SweptEvents M hostIn legs root stem fringe d b m
  obtain ⟨eU, eV⟩ := sweepEnd2_othersCount (M.shore (M.face d)) b (tag1Interval M hostIn fringe d b).length 8
    (tag1Interval M hostIn fringe d b) (tag1SideY M legs root stem d b)
    (leafSide (root d) (passLinks (fringe d) (stem d) (sweepName b 0 0) (sweepName b 0 1) (sweepName b 0 2)) b 1)
    (passIn (fringe d) (hostIn d) (hostName (M.name d)))
  have hl0 : (leafSide (root d) (passLinks (fringe d) (stem d) (sweepName b 0 0) (sweepName b 0 1) (sweepName b 0 2))
      b 1).others.length = 0 := rfl
  have hY := tag1SideY_others_le_prep M legs root stem fringe d b
  dsimp only [tag2Events]
  rw [evSize_append, evSize_append]
  have h₁ := fun m' : Macro => evSize_clearStepEvents m' b (8 + 2 * (tag1Interval M hostIn fringe d b).length)
    (sweepEnd2 (M.shore (M.face d)) b (tag1Interval M hostIn fringe d b).length 8 (tag1Interval M hostIn fringe d b)
      (tag1SideY M legs root stem d b)
      (leafSide (root d) (passLinks (fringe d) (stem d) (sweepName b 0 0) (sweepName b 0 1) (sweepName b 0 2)) b 1)
      (passIn (fringe d) (hostIn d) (hostName (M.name d)))).2.1.others
    [((sweepEnd2 (M.shore (M.face d)) b (tag1Interval M hostIn fringe d b).length 8
        (tag1Interval M hostIn fringe d b) (tag1SideY M legs root stem d b)
        (leafSide (root d) (passLinks (fringe d) (stem d) (sweepName b 0 0) (sweepName b 0 1) (sweepName b 0 2)) b 1)
        (passIn (fringe d) (hostIn d) (hostName (M.name d)))).2.1.y₁,
      (sweepEnd2 (M.shore (M.face d)) b (tag1Interval M hostIn fringe d b).length 8
        (tag1Interval M hostIn fringe d b) (tag1SideY M legs root stem d b)
        (leafSide (root d) (passLinks (fringe d) (stem d) (sweepName b 0 0) (sweepName b 0 1) (sweepName b 0 2)) b 1)
        (passIn (fringe d) (hostIn d) (hostName (M.name d)))).2.1.y₂,
      (sweepEnd2 (M.shore (M.face d)) b (tag1Interval M hostIn fringe d b).length 8
        (tag1Interval M hostIn fringe d b) (tag1SideY M legs root stem d b)
        (leafSide (root d) (passLinks (fringe d) (stem d) (sweepName b 0 0) (sweepName b 0 1) (sweepName b 0 2)) b 1)
        (passIn (fringe d) (hostIn d) (hostName (M.name d)))).2.1.ℓ, false)]
  have h₂ := fun (m' : Macro) (r : ℕ) (y₁ y₂ ℓ : ℕ) => evSize_clearStepEvents m' b
    (8 + 2 * (tag1Interval M hostIn fringe d b).length + 1)
    (r :: (sweepEnd2 (M.shore (M.face d)) b (tag1Interval M hostIn fringe d b).length 8
      (tag1Interval M hostIn fringe d b) (tag1SideY M legs root stem d b)
      (leafSide (root d) (passLinks (fringe d) (stem d) (sweepName b 0 0) (sweepName b 0 1) (sweepName b 0 2)) b 1)
      (passIn (fringe d) (hostIn d) (hostName (M.name d)))).1.others) [(y₁, y₂, ℓ, false)]
  refine (add_le_add (add_le_add hS (h₁ _)) (h₂ _ _ _ _ _)).trans ?_
  simp only [List.length_cons, List.length_nil]
  rw [eU]
  have hk := le_ten_bound (n := (tag1Interval M hostIn fringe d b).length)
    (L := ((tag1Interval M hostIn fringe d b).map fun f => f.links.length + 2).sum)
    (P := tag2PrepCount M legs root stem fringe d) (a := 20 * ((tag1Interval M hostIn fringe d b).map
      fun f => f.links.length + 2).sum + 15) (by omega)
  have e₁ : (tag1Interval M hostIn fringe d b).length *
      (20 * ((tag1Interval M hostIn fringe d b).map fun f => f.links.length + 2).sum + 12) +
      3 * (tag1Interval M hostIn fringe d b).length = (tag1Interval M hostIn fringe d b).length *
      (20 * ((tag1Interval M hostIn fringe d b).map fun f => f.links.length + 2).sum + 15) := by ring
  have e₂ : 10 * (((tag1Interval M hostIn fringe d b).length + 4) *
      (4 * ((tag1Interval M hostIn fringe d b).map fun f => f.links.length + 2).sum +
        4 * tag2PrepCount M legs root stem fringe d + 30)) =
      10 * ((tag1Interval M hostIn fringe d b).length *
        (4 * ((tag1Interval M hostIn fringe d b).map fun f => f.links.length + 2).sum +
          4 * tag2PrepCount M legs root stem fringe d + 30)) +
      40 * (4 * ((tag1Interval M hostIn fringe d b).map fun f => f.links.length + 2).sum +
        4 * tag2PrepCount M legs root stem fringe d + 30) := by ring
  unfold tag2GrowBound
  omega

/-- **The record of the black leaf petal without grafts** grows by at most ten times the bound on the growth of its
drawing. -/
theorem evSize_tag2EventsBare (M : LiveMap) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ) (root : ℕ → ℕ)
    (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf) (d b : ℕ) (m : Macro) :
    evSize (T.tag2EventsBare M hostIn legs root stem fringe d b m) ≤
      10 * tag2GrowBound M hostIn legs root stem fringe d b := by
  have hS := T.evSize_tag2SweptEvents M hostIn legs root stem fringe d b m
  obtain ⟨eU, -⟩ := sweepEnd2_othersCount (M.shore (M.face d)) b (tag1Interval M hostIn fringe d b).length 8
    (tag1Interval M hostIn fringe d b) (tag1SideY M legs root stem d b)
    (leafSide (root d) (passLinks (fringe d) (stem d) (sweepName b 0 0) (sweepName b 0 1) (sweepName b 0 2)) b 1)
    (passIn (fringe d) (hostIn d) (hostName (M.name d)))
  have hY := tag1SideY_others_le_prep M legs root stem fringe d b
  dsimp only [tag2EventsBare]
  rw [evSize_append]
  have h₂ := fun (m' : Macro) (r : ℕ) (y₁ y₂ ℓ : ℕ) => evSize_clearStepEvents m' b
    (8 + 2 * (tag1Interval M hostIn fringe d b).length)
    (r :: (sweepEnd2 (M.shore (M.face d)) b (tag1Interval M hostIn fringe d b).length 8
      (tag1Interval M hostIn fringe d b) (tag1SideY M legs root stem d b)
      (leafSide (root d) (passLinks (fringe d) (stem d) (sweepName b 0 0) (sweepName b 0 1) (sweepName b 0 2)) b 1)
      (passIn (fringe d) (hostIn d) (hostName (M.name d)))).1.others) [(y₁, y₂, ℓ, false)]
  refine (add_le_add hS (h₂ _ _ _ _ _)).trans ?_
  simp only [List.length_cons, List.length_nil]
  rw [eU]
  have hk := le_ten_bound (n := (tag1Interval M hostIn fringe d b).length)
    (L := ((tag1Interval M hostIn fringe d b).map fun f => f.links.length + 2).sum)
    (P := tag2PrepCount M legs root stem fringe d) (a := 20 * ((tag1Interval M hostIn fringe d b).map
      fun f => f.links.length + 2).sum + 12) (by omega)
  have e₂ : 10 * (((tag1Interval M hostIn fringe d b).length + 4) *
      (4 * ((tag1Interval M hostIn fringe d b).map fun f => f.links.length + 2).sum +
        4 * tag2PrepCount M legs root stem fringe d + 30)) =
      10 * ((tag1Interval M hostIn fringe d b).length *
        (4 * ((tag1Interval M hostIn fringe d b).map fun f => f.links.length + 2).sum +
          4 * tag2PrepCount M legs root stem fringe d + 30)) +
      40 * (4 * ((tag1Interval M hostIn fringe d b).map fun f => f.links.length + 2).sum +
        4 * tag2PrepCount M legs root stem fringe d + 30) := by ring
  unfold tag2GrowBound
  omega

/-- The record of the closing of the digon. -/
theorem evSize_closeDigonEvents (m : Macro) (s : Bool) (U V : GraftSide) (uIn w base k e₀ : ℕ) :
    evSize (T.closeDigonEvents m s U V uIn w base k e₀) ≤ 26 + 3 * (U.others.length + V.others.length) := by
  unfold closeDigonEvents
  split_ifs
  · simp
  · have := evSize_clearStepEvents (m.mergeRegion (T.stemRegion s U.n uIn w [(U.y₁, U.y₂, U.ℓ, false)])
      (linkLegs U.n [(U.y₁, U.y₂, U.ℓ, false)]) (stemPairs uIn w [(U.y₁, U.y₂, U.ℓ, false)])) base k V.others
      [(V.y₁, V.y₂, V.ℓ, false)]
    simp only [List.length_cons, List.length_nil] at this
    omega
  · have := evSize_clearStepEvents (m.mergeRegion (T.stemRegion (!s) V.n w uIn [(V.y₁, V.y₂, V.ℓ, false)])
      (linkLegs V.n [(V.y₁, V.y₂, V.ℓ, false)]) (stemPairs w uIn [(V.y₁, V.y₂, V.ℓ, false)])) base k U.others
      [(U.y₁, U.y₂, U.ℓ, false)]
    simp only [List.length_cons, List.length_nil] at this
    omega
  · rw [evSize_append]
    have h₁ := evSize_clearStepEvents m base k V.others [(V.y₁, V.y₂, V.ℓ, false)]
    have h₂ := evSize_clearStepEvents (T.clearOpt m (!s) V.n [(V.y₁, V.y₂, V.ℓ, false)]
      (clearChain base k V.others 0) (sweepName base k 0) (chainOut (sweepName base k 0) (clearChain base k V.others 0))
      e₀) base (k+1) U.others [(U.y₁, U.y₂, U.ℓ, false)]
    simp only [List.length_cons, List.length_nil] at h₁ h₂
    omega

/-- **The record of the black leaf petal whose hub has degree two** grows by at most ten times the bound on the growth
of its drawing. -/
theorem evSize_tag2EventsDigon (M : LiveMap) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ) (root : ℕ → ℕ)
    (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf) (d b : ℕ) (m : Macro) :
    evSize (T.tag2EventsDigon M hostIn root stem fringe d b m) ≤
      10 * tag2GrowBound M hostIn legs root stem fringe d b := by
  have eO := sweepEndT_others (M.shore (M.face d)) b (tag1Interval M hostIn fringe d b).length 8
    (tag1Interval M hostIn fringe d b) (leafSide (root (M.face d)) (stem (M.face d)) b 4)
    (leafSide (root d) (passLinks (fringe d) (stem d) (sweepName b 0 0) (sweepName b 0 1) (sweepName b 0 2)) b 1)
    (hostName (M.name (M.face d))) (passIn (fringe d) (hostIn d) (hostName (M.name d)))
  have hl₁ : (leafSide (root (M.face d)) (stem (M.face d)) b 4).others.length = 0 := rfl
  have hl₂ : (leafSide (root d) (passLinks (fringe d) (stem d) (sweepName b 0 0) (sweepName b 0 1) (sweepName b 0 2))
      b 1).others.length = 0 := rfl
  have hP : ((fringe d).map fun f => f.links.length + 2).sum + 20 ≤ tag2PrepCount M legs root stem fringe d := by
    unfold tag2PrepCount
    omega
  dsimp only [tag2EventsDigon]
  rw [evSize_append, evSize_append]
  have h₀ : evSize (if fringe d = [] then [] else passEvents (fun x => (macroWord (m.extendWords [.empty]) x).length)
      (fun j => sweepName b 1 (3 + j)) (passName b 0 5 ((fringe d).flatMap leafOld)) (fringe d) (sweepName b 0 1)
      (sweepName b 0 2)) ≤ 20 * ((fringe d).map fun f => f.links.length + 2).sum + 6 := by
    split_ifs
    · simp
    · exact evSize_passEvents _ _ _ _ _ _
  refine (add_le_add (add_le_add h₀ (T.evSize_sweepEventsT _ _ _ _ _ _ _ _ _ _ _ _ le_rfl))
    (T.evSize_closeDigonEvents _ _ _ _ _ _ _ _ _)).trans ?_
  have hk := le_ten_bound (n := (tag1Interval M hostIn fringe d b).length)
    (L := ((tag1Interval M hostIn fringe d b).map fun f => f.links.length + 2).sum)
    (P := tag2PrepCount M legs root stem fringe d) (a := 20 * ((tag1Interval M hostIn fringe d b).map
      fun f => f.links.length + 2).sum + 15) (by omega)
  have e₁ : (tag1Interval M hostIn fringe d b).length *
      (20 * ((tag1Interval M hostIn fringe d b).map fun f => f.links.length + 2).sum + 12) +
      3 * (tag1Interval M hostIn fringe d b).length = (tag1Interval M hostIn fringe d b).length *
      (20 * ((tag1Interval M hostIn fringe d b).map fun f => f.links.length + 2).sum + 15) := by ring
  have e₂ : 10 * (((tag1Interval M hostIn fringe d b).length + 4) *
      (4 * ((tag1Interval M hostIn fringe d b).map fun f => f.links.length + 2).sum +
        4 * tag2PrepCount M legs root stem fringe d + 30)) =
      10 * ((tag1Interval M hostIn fringe d b).length *
        (4 * ((tag1Interval M hostIn fringe d b).map fun f => f.links.length + 2).sum +
          4 * tag2PrepCount M legs root stem fringe d + 30)) +
      40 * (4 * ((tag1Interval M hostIn fringe d b).map fun f => f.links.length + 2).sum +
        4 * tag2PrepCount M legs root stem fringe d + 30) := by ring
  unfold tag2GrowBound
  omega

/-- **The record of the black leaf petal with a hub of degree at least three** grows by at most ten times the bound on
the growth of its drawing. -/
theorem evSize_tag2EventsHub (M : LiveMap) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ) (root : ℕ → ℕ)
    (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf) (d b : ℕ) (m : Macro) :
    evSize (T.tag2EventsHub M hostIn legs root stem fringe d b m) ≤
      10 * tag2GrowBound M hostIn legs root stem fringe d b := by
  unfold tag2EventsHub
  split_ifs
  · exact T.evSize_tag2EventsBare M hostIn legs root stem fringe d b m
  · exact T.evSize_tag2Events M hostIn legs root stem fringe d b m

/-! ## The names of the records of the move -/

/-- The names of the strips added to a stem before its clearing: two slots and the strips of the stem. -/
theorem stem_links_le {X a c r : ℕ} {fr : Bool} {L : List StripLink} (ha : a ≤ X) (hc : c ≤ X)
    (hL : ∀ l ∈ L, l.1 ≤ X ∧ l.2.1 ≤ X ∧ l.2.2.1 ≤ X) : ∀ l ∈ (a, c, r, fr) :: L, l.1 ≤ X ∧ l.2.1 ≤ X := by
  intro l hl
  rcases List.mem_cons.mp hl with rfl | hl
  · exact ⟨ha, hc⟩
  · exact ⟨(hL l hl).1, (hL l hl).2.1⟩

/-- **The names of the events of the pass of the corner of `d` and of the preparation of the hub** are names of the
data the move reads and slots of the steps up to six. -/
theorem names_tag2PrepEvents_le (M : LiveMap) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ) (root : ℕ → ℕ)
    (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf) (d b : ℕ) (m : Macro) {X J : ℕ}
    (hfd : ∀ f ∈ fringe d, LeafNamesLe X f)
    (hst : ∀ o ∈ [d, M.face d, M.rot (M.rot (M.face d))], root o ≤ X ∧ ∀ l ∈ stem o, l.1 ≤ X ∧ l.2.1 ≤ X ∧ l.2.2.1 ≤ X)
    (hs : ∀ k ≤ 6, ∀ j ≤ J, sweepName b k j ≤ X) (hJ : 4 * tag2PrepCount M legs root stem fringe d ≤ J) :
    ∀ e ∈ recordNames (T.tag2PrepEvents M hostIn legs root stem fringe d b m), e ≤ X := by
  have hY : ((fringe d).map fun f => f.links.length + 2).sum + (tag1OthersY M legs root d).length + (stem d).length +
      (stem (M.face d)).length + (stem (M.rot (M.rot (M.face d)))).length + 20 =
      tag2PrepCount M legs root stem fringe d := rfl
  have hO := length_leafOld_le_sum (fringe d)
  have hc := length_pathCrossings (fringe d)
  have hdb := sum_double_le (fringe d)
  have he := hst (M.face d) (by simp)
  have hay := hst (M.rot (M.rot (M.face d))) (by simp)
  dsimp only [tag2PrepEvents]
  refine names_le_append (names_le_append ?_ ?_) ?_
  · split_ifs
    · exact names_le_nil
    · refine passEvents_names_le _ _ _ _ _ _ (hs 0 (by omega) 1 (by omega)) (hs 0 (by omega) 2 (by omega))
        (fun e he => ⟨?_, ?_⟩) (fun j hj => hs 1 (by omega) _ (by omega))
      · obtain ⟨g, hg, he'⟩ := List.mem_flatMap.mp he
        exact leafOld_le (hfd g hg) e he'
      · unfold passName
        have := List.idxOf_le_length (l := (fringe d).flatMap leafOld) (a := e)
        exact hs 0 (by omega) _ (by omega)
  · refine names_clearStepEventsRev_le _ _ _ _ _
      (stem_links_le (hs 4 (by omega) 1 (by omega)) (hs 4 (by omega) 2 (by omega)) he.2)
      (fun j hj => hs 5 (by omega) j ?_)
    simp only [List.length_cons] at hj
    omega
  · refine names_clearStepEventsRev_le _ _ _ _ _
      (stem_links_le (hs 5 (by omega) _ (by omega)) (hs 5 (by omega) _ (by omega)) hay.2)
      (fun j hj => hs 6 (by omega) j ?_)
    simp only [List.length_append, List.length_cons, List.length_reverse, List.length_map, length_clearChain,
      List.length_nil] at hj
    omega

/-- The names of the events of the preparation and of the sweep of the black leaf petal. -/
theorem names_tag2SweptEvents_le (M : LiveMap) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ) (root : ℕ → ℕ)
    (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf) (d b : ℕ) (m : Macro) {X K₀ J : ℕ}
    (hhd : hostIn d ≤ X) (hnd : hostName (M.name d) ≤ X) (hfd : ∀ f ∈ fringe d, LeafNamesLe X f)
    (hfe : ∀ f ∈ fringe (M.face d), LeafNamesLe X f)
    (hst : ∀ o ∈ [d, M.face d, M.rot (M.rot (M.face d))], root o ≤ X ∧ ∀ l ∈ stem o, l.1 ≤ X ∧ l.2.1 ≤ X ∧ l.2.2.1 ≤ X)
    (hs : ∀ k ≤ K₀, ∀ j ≤ J, sweepName b k j ≤ X)
    (hK : 10 + 2 * (tag1Interval M hostIn fringe d b).length ≤ K₀)
    (hJ : 4 * ((tag1Interval M hostIn fringe d b).map fun f => f.links.length + 2).sum +
      4 * tag2PrepCount M legs root stem fringe d ≤ J) :
    ∀ e ∈ recordNames (T.tag2SweptEvents M hostIn legs root stem fringe d b m), e ≤ X := by
  have hY : ((fringe d).map fun f => f.links.length + 2).sum + 20 ≤ tag2PrepCount M legs root stem fringe d := by
    unfold tag2PrepCount
    omega
  have hint := tag1Interval_leafNames M hostIn fringe d b hhd hnd hfd hfe (fun j hj => hs 0 (by omega) j hj) (J := J)
    (by omega)
  dsimp only [tag2SweptEvents]
  exact names_le_append (T.names_tag2PrepEvents_le M hostIn legs root stem fringe d b m hfd hst
      (fun k hk j hj => hs k (by omega) j hj) (by omega))
    (T.names_sweepEvents2_le _ _ _ K₀ J X hs _ 8 _ _ _ _ _ _ (by omega) (by omega) hint
      (hs 6 (by omega) 0 (by omega)) (hs 1 (by omega) 2 (by omega)))

/-- **The names of the events of the black leaf petal with grafts** are below every bound of the names of the data it
reads and of its slots. -/
theorem names_tag2Events_le (M : LiveMap) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ) (root : ℕ → ℕ)
    (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf) (d b : ℕ) (m : Macro) {X K₀ J : ℕ}
    (hhd : hostIn d ≤ X) (hnd : hostName (M.name d) ≤ X) (hfd : ∀ f ∈ fringe d, LeafNamesLe X f)
    (hfe : ∀ f ∈ fringe (M.face d), LeafNamesLe X f)
    (hst : ∀ o ∈ [d, M.face d, M.rot (M.rot (M.face d))], root o ≤ X ∧ ∀ l ∈ stem o, l.1 ≤ X ∧ l.2.1 ≤ X ∧ l.2.2.1 ≤ X)
    (hs : ∀ k ≤ K₀, ∀ j ≤ J, sweepName b k j ≤ X)
    (hK : 10 + 2 * (tag1Interval M hostIn fringe d b).length ≤ K₀)
    (hJ : 4 * ((tag1Interval M hostIn fringe d b).map fun f => f.links.length + 2).sum +
      4 * tag2PrepCount M legs root stem fringe d ≤ J) :
    ∀ e ∈ recordNames (T.tag2Events M hostIn legs root stem fringe d b m), e ≤ X := by
  have hS := T.names_tag2SweptEvents_le M hostIn legs root stem fringe d b m hhd hnd hfd hfe hst hs hK hJ
  have hY := tag1SideY_others_le_prep M legs root stem fringe d b
  have hIw := length_le_weight (tag1Interval M hostIn fringe d b)
  obtain ⟨eU, eV⟩ := sweepEnd2_othersCount (M.shore (M.face d)) b (tag1Interval M hostIn fringe d b).length 8
    (tag1Interval M hostIn fringe d b) (tag1SideY M legs root stem d b)
    (leafSide (root d) (passLinks (fringe d) (stem d) (sweepName b 0 0) (sweepName b 0 1) (sweepName b 0 2)) b 1)
    (passIn (fringe d) (hostIn d) (hostName (M.name d)))
  have hl0 : (leafSide (root d) (passLinks (fringe d) (stem d) (sweepName b 0 0) (sweepName b 0 1) (sweepName b 0 2))
      b 1).others.length = 0 := rfl
  obtain ⟨y₂U, y₁V⟩ := sweepEnd2_ys (M.shore (M.face d)) b (tag1Interval M hostIn fringe d b).length 8
    (tag1Interval M hostIn fringe d b) (tag1SideY M legs root stem d b)
    (leafSide (root d) (passLinks (fringe d) (stem d) (sweepName b 0 0) (sweepName b 0 1) (sweepName b 0 2)) b 1)
    (passIn (fringe d) (hostIn d) (hostName (M.name d)))
  obtain ⟨y₁U, y₂V⟩ := sweepEnd2_ys_le (M.shore (M.face d)) b K₀ X (fun k hk => hs k hk 0 (by omega))
    (tag1Interval M hostIn fringe d b).length 8 (tag1Interval M hostIn fringe d b) (tag1SideY M legs root stem d b)
    (leafSide (root d) (passLinks (fringe d) (stem d) (sweepName b 0 0) (sweepName b 0 1) (sweepName b 0 2)) b 1)
    (passIn (fringe d) (hostIn d) (hostName (M.name d))) (by omega) (hs 6 (by omega) 0 (by omega))
    (hs 1 (by omega) 2 (by omega))
  dsimp only [tag2Events]
  refine names_le_append (names_le_append hS ?_) ?_
  · refine clearStepEvents_names_le _ _ _ _ _ (fun l hl => ?_) (fun j hj => hs _ (by omega) j ?_)
    · rw [List.mem_singleton] at hl
      rw [hl]
      refine ⟨?_, y₂V⟩
      rw [y₁V]
      exact hs 1 (by omega) 1 (by omega)
    · simp only [List.length_cons, List.length_nil] at hj
      omega
  · refine clearStepEvents_names_le _ _ _ _ _ (fun l hl => ?_) (fun j hj => hs _ (by omega) j ?_)
    · rw [List.mem_singleton] at hl
      rw [hl]
      refine ⟨y₁U, ?_⟩
      rw [y₂U]
      exact hs 6 (by omega) 2 (by omega)
    · simp only [List.length_cons, List.length_nil] at hj
      rw [eU, tag1SideY_others_length] at hj
      rw [tag1SideY_others_length] at hY
      omega

/-- **The names of the events of the black leaf petal without grafts** are below every bound of the names of the data
it reads and of its slots. -/
theorem names_tag2EventsBare_le (M : LiveMap) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ) (root : ℕ → ℕ)
    (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf) (d b : ℕ) (m : Macro) {X K₀ J : ℕ}
    (hhd : hostIn d ≤ X) (hnd : hostName (M.name d) ≤ X) (hfd : ∀ f ∈ fringe d, LeafNamesLe X f)
    (hfe : ∀ f ∈ fringe (M.face d), LeafNamesLe X f)
    (hst : ∀ o ∈ [d, M.face d, M.rot (M.rot (M.face d))], root o ≤ X ∧ ∀ l ∈ stem o, l.1 ≤ X ∧ l.2.1 ≤ X ∧ l.2.2.1 ≤ X)
    (hs : ∀ k ≤ K₀, ∀ j ≤ J, sweepName b k j ≤ X)
    (hK : 10 + 2 * (tag1Interval M hostIn fringe d b).length ≤ K₀)
    (hJ : 4 * ((tag1Interval M hostIn fringe d b).map fun f => f.links.length + 2).sum +
      4 * tag2PrepCount M legs root stem fringe d ≤ J) :
    ∀ e ∈ recordNames (T.tag2EventsBare M hostIn legs root stem fringe d b m), e ≤ X := by
  have hS := T.names_tag2SweptEvents_le M hostIn legs root stem fringe d b m hhd hnd hfd hfe hst hs hK hJ
  have hY := tag1SideY_others_le_prep M legs root stem fringe d b
  obtain ⟨eU, -⟩ := sweepEnd2_othersCount (M.shore (M.face d)) b (tag1Interval M hostIn fringe d b).length 8
    (tag1Interval M hostIn fringe d b) (tag1SideY M legs root stem d b)
    (leafSide (root d) (passLinks (fringe d) (stem d) (sweepName b 0 0) (sweepName b 0 1) (sweepName b 0 2)) b 1)
    (passIn (fringe d) (hostIn d) (hostName (M.name d)))
  obtain ⟨y₂U, -⟩ := sweepEnd2_ys (M.shore (M.face d)) b (tag1Interval M hostIn fringe d b).length 8
    (tag1Interval M hostIn fringe d b) (tag1SideY M legs root stem d b)
    (leafSide (root d) (passLinks (fringe d) (stem d) (sweepName b 0 0) (sweepName b 0 1) (sweepName b 0 2)) b 1)
    (passIn (fringe d) (hostIn d) (hostName (M.name d)))
  obtain ⟨y₁U, -⟩ := sweepEnd2_ys_le (M.shore (M.face d)) b K₀ X (fun k hk => hs k hk 0 (by omega))
    (tag1Interval M hostIn fringe d b).length 8 (tag1Interval M hostIn fringe d b) (tag1SideY M legs root stem d b)
    (leafSide (root d) (passLinks (fringe d) (stem d) (sweepName b 0 0) (sweepName b 0 1) (sweepName b 0 2)) b 1)
    (passIn (fringe d) (hostIn d) (hostName (M.name d))) (by omega) (hs 6 (by omega) 0 (by omega))
    (hs 1 (by omega) 2 (by omega))
  dsimp only [tag2EventsBare]
  refine names_le_append hS ?_
  refine clearStepEvents_names_le _ _ _ _ _ (fun l hl => ?_) (fun j hj => hs _ (by omega) j ?_)
  · rw [List.mem_singleton] at hl
    rw [hl]
    refine ⟨y₁U, ?_⟩
    rw [y₂U]
    exact hs 6 (by omega) 2 (by omega)
  · simp only [List.length_cons, List.length_nil] at hj
    rw [eU, tag1SideY_others_length] at hj
    rw [tag1SideY_others_length] at hY
    omega

/-- The names of the events of the closing of the digon are the ends of the strips of the endpoints and slots. -/
theorem names_closeDigonEvents_le (m : Macro) (s : Bool) (U V : GraftSide) (uIn w base k e₀ : ℕ) {X : ℕ}
    (hU : U.y₁ ≤ X ∧ U.y₂ ≤ X) (hV : V.y₁ ≤ X ∧ V.y₂ ≤ X)
    (hs : ∀ j ≤ 2 * (U.others.length + V.others.length) + 2, sweepName base k j ≤ X ∧ sweepName base (k+1) j ≤ X) :
    ∀ e ∈ recordNames (T.closeDigonEvents m s U V uIn w base k e₀), e ≤ X := by
  unfold closeDigonEvents
  split_ifs
  · exact names_le_nil
  · refine clearStepEvents_names_le _ _ _ _ _ (fun l hl => ?_) (fun j hj => (hs j ?_).1)
    · rw [List.mem_singleton] at hl
      rw [hl]
      exact hV
    · simp only [List.length_cons, List.length_nil] at hj
      omega
  · refine clearStepEvents_names_le _ _ _ _ _ (fun l hl => ?_) (fun j hj => (hs j ?_).1)
    · rw [List.mem_singleton] at hl
      rw [hl]
      exact hU
    · simp only [List.length_cons, List.length_nil] at hj
      omega
  · refine names_le_append ?_ ?_
    · refine clearStepEvents_names_le _ _ _ _ _ (fun l hl => ?_) (fun j hj => (hs j ?_).1)
      · rw [List.mem_singleton] at hl
        rw [hl]
        exact hV
      · simp only [List.length_cons, List.length_nil] at hj
        omega
    · refine clearStepEvents_names_le _ _ _ _ _ (fun l hl => ?_) (fun j hj => (hs j ?_).2)
      · rw [List.mem_singleton] at hl
        rw [hl]
        exact hU
      · simp only [List.length_cons, List.length_nil] at hj
        omega

/-- **The names of the events of the black leaf petal whose hub has degree two** are below every bound of the names
of the data it reads and of its slots. -/
theorem names_tag2EventsDigon_le (M : LiveMap) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ) (root : ℕ → ℕ)
    (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf) (d b : ℕ) (m : Macro) {X K₀ J : ℕ}
    (hhd : hostIn d ≤ X) (hnd : hostName (M.name d) ≤ X) (hfd : ∀ f ∈ fringe d, LeafNamesLe X f)
    (hfe : ∀ f ∈ fringe (M.face d), LeafNamesLe X f)
    (hs : ∀ k ≤ K₀, ∀ j ≤ J, sweepName b k j ≤ X)
    (hK : 10 + 2 * (tag1Interval M hostIn fringe d b).length ≤ K₀)
    (hJ : 4 * ((tag1Interval M hostIn fringe d b).map fun f => f.links.length + 2).sum +
      4 * tag2PrepCount M legs root stem fringe d ≤ J) :
    ∀ e ∈ recordNames (T.tag2EventsDigon M hostIn root stem fringe d b m), e ≤ X := by
  have hY : ((fringe d).map fun f => f.links.length + 2).sum + 20 ≤ tag2PrepCount M legs root stem fringe d := by
    unfold tag2PrepCount
    omega
  have hO := length_leafOld_le_sum (fringe d)
  have hc := length_pathCrossings (fringe d)
  have hdb := sum_double_le (fringe d)
  have hIw := length_le_weight (tag1Interval M hostIn fringe d b)
  have hint := tag1Interval_leafNames M hostIn fringe d b hhd hnd hfd hfe (fun j hj => hs 0 (by omega) j hj) (J := J)
    (by omega)
  have eO := sweepEndT_others (M.shore (M.face d)) b (tag1Interval M hostIn fringe d b).length 8
    (tag1Interval M hostIn fringe d b) (leafSide (root (M.face d)) (stem (M.face d)) b 4)
    (leafSide (root d) (passLinks (fringe d) (stem d) (sweepName b 0 0) (sweepName b 0 1) (sweepName b 0 2)) b 1)
    (hostName (M.name (M.face d))) (passIn (fringe d) (hostIn d) (hostName (M.name d)))
  have hl₁ : (leafSide (root (M.face d)) (stem (M.face d)) b 4).others.length = 0 := rfl
  have hl₂ : (leafSide (root d) (passLinks (fringe d) (stem d) (sweepName b 0 0) (sweepName b 0 1) (sweepName b 0 2))
      b 1).others.length = 0 := rfl
  obtain ⟨y₂U, y₁V⟩ := sweepEndT_ys (M.shore (M.face d)) b (tag1Interval M hostIn fringe d b).length 8
    (tag1Interval M hostIn fringe d b) (leafSide (root (M.face d)) (stem (M.face d)) b 4)
    (leafSide (root d) (passLinks (fringe d) (stem d) (sweepName b 0 0) (sweepName b 0 1) (sweepName b 0 2)) b 1)
    (hostName (M.name (M.face d))) (passIn (fringe d) (hostIn d) (hostName (M.name d)))
  obtain ⟨y₁U, y₂V⟩ := sweepEndT_ys_le (M.shore (M.face d)) b K₀ X (fun k hk => hs k hk 0 (by omega))
    (tag1Interval M hostIn fringe d b).length 8 (tag1Interval M hostIn fringe d b)
    (leafSide (root (M.face d)) (stem (M.face d)) b 4)
    (leafSide (root d) (passLinks (fringe d) (stem d) (sweepName b 0 0) (sweepName b 0 1) (sweepName b 0 2)) b 1)
    (hostName (M.name (M.face d))) (passIn (fringe d) (hostIn d) (hostName (M.name d))) (by omega)
    (hs 4 (by omega) 1 (by omega)) (hs 1 (by omega) 2 (by omega))
  dsimp only [tag2EventsDigon]
  refine names_le_append (names_le_append ?_ ?_) ?_
  · split_ifs
    · exact names_le_nil
    · refine passEvents_names_le _ _ _ _ _ _ (hs 0 (by omega) 1 (by omega)) (hs 0 (by omega) 2 (by omega))
        (fun e he => ⟨?_, ?_⟩) (fun j hj => hs 1 (by omega) _ (by omega))
      · obtain ⟨g, hg, he'⟩ := List.mem_flatMap.mp he
        exact leafOld_le (hfd g hg) e he'
      · unfold passName
        have := List.idxOf_le_length (l := (fringe d).flatMap leafOld) (a := e)
        exact hs 0 (by omega) _ (by omega)
  · exact T.names_sweepEventsT_le _ _ _ K₀ J X hs _ 8 _ _ _ _ _ _ (by omega) (by omega) hint
      (hs 4 (by omega) 1 (by omega)) (hs 1 (by omega) 2 (by omega))
  · refine T.names_closeDigonEvents_le _ _ _ _ _ _ _ _ _ ⟨y₁U, ?_⟩ ⟨?_, y₂V⟩ fun j hj =>
      ⟨hs _ (by omega) j (by omega), hs _ (by omega) j (by omega)⟩
    · rw [y₂U]
      exact hs 4 (by omega) 2 (by omega)
    · rw [y₁V]
      exact hs 1 (by omega) 1 (by omega)

/-- **The names of the events of the black leaf petal with a hub of degree at least three** are below every bound of
the names of the data it reads and of its slots. -/
theorem names_tag2EventsHub_le (M : LiveMap) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ) (root : ℕ → ℕ)
    (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf) (d b : ℕ) (m : Macro) {X K₀ J : ℕ}
    (hhd : hostIn d ≤ X) (hnd : hostName (M.name d) ≤ X) (hfd : ∀ f ∈ fringe d, LeafNamesLe X f)
    (hfe : ∀ f ∈ fringe (M.face d), LeafNamesLe X f)
    (hst : ∀ o ∈ [d, M.face d, M.rot (M.rot (M.face d))], root o ≤ X ∧ ∀ l ∈ stem o, l.1 ≤ X ∧ l.2.1 ≤ X ∧ l.2.2.1 ≤ X)
    (hs : ∀ k ≤ K₀, ∀ j ≤ J, sweepName b k j ≤ X)
    (hK : 10 + 2 * (tag1Interval M hostIn fringe d b).length ≤ K₀)
    (hJ : 4 * ((tag1Interval M hostIn fringe d b).map fun f => f.links.length + 2).sum +
      4 * tag2PrepCount M legs root stem fringe d ≤ J) :
    ∀ e ∈ recordNames (T.tag2EventsHub M hostIn legs root stem fringe d b m), e ≤ X := by
  unfold tag2EventsHub
  split_ifs
  · exact T.names_tag2EventsBare_le M hostIn legs root stem fringe d b m hhd hnd hfd hfe hst hs hK hJ
  · exact T.names_tag2Events_le M hostIn legs root stem fringe d b m hhd hnd hfd hfe hst hs hK hJ

end ReplayTable

end SymPlGH.Record.Direct
