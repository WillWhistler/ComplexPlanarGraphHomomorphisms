module

public import SymPlGH.Algorithm.Bands.CodedNegTurns
public import SymPlGH.Algorithm.Bands.Runs

/-!
# Run steps of the coded reduction

Section 14, a complete turn repeated `k` times reconstructed at once: the run steps of `Runs.lean` with
codes in a monoid (`rstepC`). For a winner keeping its order, its `k` whole turns at once, recorded by one record
(`CRecord.batch`: `k`, the code of the winner, the slices with their codes, and whether the winner is on the image
line), then its wins over the bands at the end of the other line; for a reversing winner, these wins alone. With the
codes forgotten a run step is the marked run step (`rstepC_boolView`), so the bound on the number of run steps of the
marked reduction (`RunBound.lean`) holds for the coded one.
-/

@[expose] public section

set_option autoImplicit false

namespace SymPlGH.Algorithm.Bands

/-! ## The splits, for any codes -/

section Splits

variable {N : Type}

/-- The total length of the bands after `a` on a line. -/
def sufLenC (S : System N) (l : List ℕ) (a : ℕ) : ℕ := ((afterOf l a).map S.lenOf).sum

/-- The length of a winner keeping its order after its whole turns. -/
def posLenC (S : System N) (l : List ℕ) (a : ℕ) : ℕ :=
  S.lenOf a - batchK (sufLenC S l a) (S.lenOf a) * sufLenC S l a

/-- The bands won after the whole turns, and the others. -/
def posSplitC (S : System N) (l : List ℕ) (a : ℕ) : List ℕ × List ℕ :=
  trailSplit S.lenOf (posLenC S l a) (afterOf l a)

/-- The bands won by a reversing winner, and the others. -/
def negSplitC (S : System N) (l : List ℕ) (a : ℕ) : List ℕ × List ℕ :=
  trailSplit S.lenOf (S.lenOf a) (afterOf l a)

/-- The suffix length of the Boolean view of a coded system is the coded suffix length. -/
theorem sufLen_boolView (S : System N) (l : List ℕ) (a : ℕ) : sufLen (boolView S) l a = sufLenC S l a := by
  unfold sufLen sufLenC
  rw [show (boolView S).lenOf = S.lenOf from funext System.lenOf_boolView]

/-- The positive run length of the Boolean view of a coded system is the coded positive run length. -/
theorem posLen_boolView (S : System N) (l : List ℕ) (a : ℕ) : posLen (boolView S) l a = posLenC S l a := by
  unfold posLen posLenC
  rw [sufLen_boolView, System.lenOf_boolView]

/-- The positive split of the Boolean view of a coded system is the coded positive split. -/
theorem posSplit_boolView (S : System N) (l : List ℕ) (a : ℕ) : posSplit (boolView S) l a = posSplitC S l a := by
  unfold posSplit posSplitC
  rw [posLen_boolView, show (boolView S).lenOf = S.lenOf from funext System.lenOf_boolView]

/-- The negative split of the Boolean view of a coded system is the coded negative split. -/
theorem negSplit_boolView (S : System N) (l : List ℕ) (a : ℕ) : negSplit (boolView S) l a = negSplitC S l a := by
  unfold negSplit negSplitC
  rw [System.lenOf_boolView, show (boolView S).lenOf = S.lenOf from funext System.lenOf_boolView]

end Splits

variable {M : Type} [Monoid M]

/-! ## The four runs -/

/-- **A source run of the band `a` keeping its order**: its `k` whole turns, then its wins over the end of the image
line, each won band coded by the power of the code of `a` for its moves times its own code. -/
def srcRunPosC (S : System M) (a : ℕ) : System M × List (CRecord M) :=
  (turnSysC S a (posLenC S S.img a - ((posSplitC S S.img a).2.map S.lenOf).sum)
      (fun i => (if i ∈ afterOf S.img a then batchK (sufLenC S S.img a) (S.lenOf a) else 0) +
        if i ∈ (posSplitC S S.img a).2 then 1 else 0)
      (S.img.take (S.img.idxOf a) ++ a :: ((posSplitC S S.img a).2 ++ (posSplitC S S.img a).1)),
    (posSplitC S S.img a).2.map (fun c => turnRecC S a (batchK (sufLenC S S.img a) (S.lenOf a)) c) ++
      if 0 < batchK (sufLenC S S.img a) (S.lenOf a) then
        [.batch (batchK (sufLenC S S.img a) (S.lenOf a)) (S.codeOf a)
          ((afterOf S.img a).map fun c => (S.srcStart c, S.lenOf c, S.revOf c, S.codeOf c)) false]
      else [])

/-- **A source run of the reversing band `a`**: its wins over the end of the image line. -/
def srcRunNegC (S : System M) (a : ℕ) : System M × List (CRecord M) :=
  (turnSysNC S a (S.lenOf a - ((negSplitC S S.img a).2.map S.lenOf).sum)
      (fun i => decide (i ∈ (negSplitC S S.img a).2))
      (S.img.take (S.img.idxOf a) ++ (negSplitC S S.img a).2.reverse ++ a :: (negSplitC S S.img a).1),
    (negSplitC S S.img a).2.map (turnRecN S))

/-- **An image run of the band `b` keeping its order**: its `k` whole turns, then its wins over the end of the source
line. -/
def imgRunPosC (S : System M) (b : ℕ) : System M × List (CRecord M) :=
  (turnSysCI S b (posLenC S S.src b - ((posSplitC S S.src b).2.map S.lenOf).sum)
      (fun i => (if i ∈ afterOf S.src b then batchK (sufLenC S S.src b) (S.lenOf b) else 0) +
        if i ∈ (posSplitC S S.src b).2 then 1 else 0)
      (S.src.take (S.src.idxOf b) ++ b :: ((posSplitC S S.src b).2 ++ (posSplitC S S.src b).1)),
    consecMovesC S b (((S.src.take (S.src.idxOf b)).map S.lenOf).sum +
        (posLenC S S.src b - ((posSplitC S S.src b).2.map S.lenOf).sum)) (posSplitC S S.src b).2 ++
      if 0 < batchK (sufLenC S S.src b) (S.lenOf b) then
        [.batch (batchK (sufLenC S S.src b) (S.lenOf b)) (S.codeOf b)
          [(S.srcStart b + posLenC S S.src b, sufLenC S S.src b, false, S.codeOf b)] true]
      else [])

/-- **An image run of the reversing band `b`**: its wins over the end of the source line. -/
def imgRunNegC (S : System M) (b : ℕ) : System M × List (CRecord M) :=
  (turnSysNIC S b (S.lenOf b - ((negSplitC S S.src b).2.map S.lenOf).sum)
      (fun i => decide (i ∈ (negSplitC S S.src b).2))
      (S.src.take (S.src.idxOf b) ++ (negSplitC S S.src b).2.reverse ++ b :: (negSplitC S S.src b).1),
    negMovesIC S b ((S.src.take (S.src.idxOf b)).map S.lenOf).sum (negSplitC S S.src b).2)

/-- **One run step of the coded reduction**: a whole maximal run of wins of one band, or an isolation or a tie. -/
def rstepC (S : System M) : Option (System M × List (CRecord M)) :=
  match S.src.getLast?, S.img.getLast? with
  | some a, some b =>
      if a ≠ b ∧ S.lenOf b < S.lenOf a then
        some (if S.revOf a then srcRunNegC S a else srcRunPosC S a)
      else if a ≠ b ∧ S.lenOf a < S.lenOf b then
        some (if S.revOf b then imgRunNegC S b else imgRunPosC S b)
      else (cstep S).map fun x => (x.1, [x.2])
  | _, _ => (cstep S).map fun x => (x.1, [x.2])

/-! ## The codes forgotten -/

/-- The Boolean view of a coded turn is the marked turn of the Boolean view. -/
theorem boolView_turnSysC (S : System M) (a L : ℕ) (cnt : ℕ → ℕ) (img : List ℕ) (B : ℕ → Bool) :
    boolView (turnSysC S a L cnt img) = turnSys (boolView S) a L B img := by
  have hm : System.markOf (List.map (fun b => (b.1, b.2.1, false)) S.1, S.2) a = false :=
    System.markOf_boolView (S := S) a
  refine Prod.ext ?_ rfl
  refine List.ext_getElem (by simp [boolView, turnSysC, turnSys, System.bands]) fun i h1 h2 => ?_
  simp only [boolView, turnSysC, turnSys, System.bands, List.getElem_map, List.getElem_mapIdx]
  split_ifs <;> simp [hm]

/-- The Boolean view of a coded inverse turn is the marked inverse turn of the Boolean view. -/
theorem boolView_turnSysCI (S : System M) (b L : ℕ) (cnt : ℕ → ℕ) (src : List ℕ) (B : ℕ → Bool) :
    boolView (turnSysCI S b L cnt src) = turnSysI (boolView S) b L B src := by
  have hm : System.markOf (List.map (fun b => (b.1, b.2.1, false)) S.1, S.2) b = false :=
    System.markOf_boolView (S := S) b
  refine Prod.ext ?_ rfl
  refine List.ext_getElem (by simp [boolView, turnSysCI, turnSysI, System.bands]) fun i h1 h2 => ?_
  simp only [boolView, turnSysCI, turnSysI, System.bands, List.getElem_map, List.getElem_mapIdx]
  split_ifs <;> simp [hm]

/-- The Boolean view commutes with the coded negative turn. -/
theorem boolView_turnSysNC (S : System M) (a L : ℕ) (B : ℕ → Bool) (img : List ℕ) :
    boolView (turnSysNC S a L B img) = turnSysN (boolView S) a L B img := by
  have hm : System.markOf (List.map (fun b => (b.1, b.2.1, false)) S.1, S.2) a = false :=
    System.markOf_boolView (S := S) a
  refine Prod.ext ?_ rfl
  refine List.ext_getElem (by simp [boolView, turnSysNC, turnSysN, System.bands]) fun i h1 h2 => ?_
  simp only [boolView, turnSysNC, turnSysN, System.bands, List.getElem_map, List.getElem_mapIdx]
  split_ifs <;> simp [hm]

/-- The Boolean view commutes with the coded negative image turn. -/
theorem boolView_turnSysNIC (S : System M) (b L : ℕ) (B : ℕ → Bool) (src : List ℕ) :
    boolView (turnSysNIC S b L B src) = turnSysNI (boolView S) b L B src := by
  have hm : System.markOf (List.map (fun b => (b.1, b.2.1, false)) S.1, S.2) b = false :=
    System.markOf_boolView (S := S) b
  refine Prod.ext ?_ rfl
  refine List.ext_getElem (by simp [boolView, turnSysNIC, turnSysNI, System.bands]) fun i h1 h2 => ?_
  simp only [boolView, turnSysNIC, turnSysNI, System.bands, List.getElem_map, List.getElem_mapIdx]
  split_ifs <;> simp [hm]

/-- The Boolean record of a coded turn record is the turn record of the Boolean view. -/
theorem toMRecB_turnRecC (S : System M) (a j c : ℕ) : toMRecB (turnRecC S a j c) = turnRec (boolView S) c := by
  simp only [turnRecC, toMRecB, turnRec, System.lenOf_boolView, System.revOf_boolView, System.srcStart_boolView]

/-- The Boolean record of a coded negative turn record is the turn record of the Boolean view. -/
theorem toMRecB_turnRecN (S : System M) (c : ℕ) : toMRecB (turnRecN S c) = turnRec (boolView S) c := by
  simp only [turnRecN, toMRecB, turnRec, System.lenOf_boolView, System.revOf_boolView, System.srcStart_boolView]

/-- The Boolean records of the coded consecutive moves are the consecutive moves of the Boolean
    view. -/
theorem toMRecB_consecMovesC (S : System M) (b : ℕ) : ∀ (st : ℕ) (D : List ℕ),
    (consecMovesC S b st D).map toMRecB = consecMoves (boolView S) st D
  | _, [] => rfl
  | st, d :: D => by
      simp only [consecMovesC, consecMoves, List.map_cons, toMRecB, System.lenOf_boolView,
        toMRecB_consecMovesC S b (st + S.lenOf d) D]

/-- The Boolean records of the coded negative image moves are the negative image moves of the
    Boolean view. -/
theorem toMRecB_negMovesIC (S : System M) (b s0 : ℕ) : ∀ D : List ℕ,
    (negMovesIC S b s0 D).map toMRecB = negMovesI (boolView S) s0 D
  | [] => rfl
  | d :: D => by
      simp only [negMovesIC, negMovesI, List.map_cons, toMRecB, System.lenOf_boolView,
        toMRecB_negMovesIC S b s0 D]
      rw [show (boolView S).lenOf = S.lenOf from funext System.lenOf_boolView]

/-- **With the codes forgotten a run step of the coded reduction is the run step of the marked reduction.** -/
theorem rstepC_boolView (S : System M) :
    rstep (boolView S) = (rstepC S).map fun x => (boolView x.1, x.2.map toMRecB) := by
  have hlen : (boolView S).lenOf = S.lenOf := funext System.lenOf_boolView
  have hrev : (boolView S).revOf = S.revOf := funext System.revOf_boolView
  have hst : (boolView S).srcStart = S.srcStart := funext System.srcStart_boolView
  have hsrc : (boolView S).src = S.src := rfl
  have himg : (boolView S).img = S.img := rfl
  unfold rstep rstepC
  rw [show (boolView S).src = S.src from rfl, show (boolView S).img = S.img from rfl, hlen, hrev]
  have hm : ∀ o : Option (System M × CRecord M), (o.map fun x => (x.1, [x.2])).map
      (fun x => (boolView x.1, x.2.map toMRecB)) = (o.map fun x => (boolView x.1, toMRecB x.2)).map
        fun x => (x.1, [x.2]) := by
    intro o
    cases o <;> rfl
  cases S.src.getLast? with
  | none => rw [cstep_boolView, hm]
  | some a =>
    cases S.img.getLast? with
    | none => rw [cstep_boolView, hm]
    | some b =>
      simp only
      split_ifs with h1 h2 h3 h4
      · simp only [Option.map_some, srcRunNeg, srcRunNegC, boolView_turnSysNC, negSplit_boolView, List.map_map, hlen,
          himg]
        refine congrArg some (Prod.ext rfl ?_)
        refine List.map_congr_left fun c _ => ?_
        exact (toMRecB_turnRecN S c).symm
      · simp only [Option.map_some, srcRunPos, srcRunPosC, sufLen_boolView, posLen_boolView, posSplit_boolView, hlen,
          hst, himg]
        rw [boolView_turnSysC]
        congr 2
        rw [List.map_append, List.map_map]
        congr 1
        · exact List.map_congr_left fun c _ => (toMRecB_turnRecC S a _ c).symm
        · split_ifs <;> simp [toMRecB, List.map_map, hrev]
      · simp only [Option.map_some, imgRunNeg, imgRunNegC, boolView_turnSysNIC, negSplit_boolView, hlen,
          toMRecB_negMovesIC, hsrc]
      · simp only [Option.map_some, imgRunPos, imgRunPosC, sufLen_boolView, posLen_boolView, posSplit_boolView, hlen,
          hst, hsrc]
        rw [boolView_turnSysCI]
        congr 2
        rw [List.map_append, toMRecB_consecMovesC]
        congr 1
        split_ifs <;> simp [toMRecB]
      · rw [cstep_boolView, hm]


end SymPlGH.Algorithm.Bands
