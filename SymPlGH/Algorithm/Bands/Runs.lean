module

public import SymPlGH.Algorithm.Bands.NegTurns

/-!
# Run steps of the marked reduction

Section 14, the binary lengths of the interval calculation: the strict wins are grouped into maximal
runs. A run step (`rstep`) performs a whole maximal run of wins of one band: for a winner keeping its order, its whole
turns at once (`MRecord.batch`) and then the wins over the bands at the end of the other line while their lengths add up
to less than its remaining length (`trailSplit`); for a reversing winner, these wins alone. Every run step is a sequence
of steps of the marked reduction (`rstep_msteps`), so the records of a run of run steps expand to the identifier word
and the number of unmarked orbits (`rruns_expand`).
-/

@[expose] public section

set_option autoImplicit false

namespace SymPlGH.Algorithm.Bands

/-! ## The trailing part taken by a winner -/

/-- The bands taken from the front of a list while their lengths add up to less than `L`. -/
def trailAux (len : ℕ → ℕ) : ℕ → List ℕ → List ℕ
  | _, [] => []
  | L, x :: rest => if len x < L then x :: trailAux len (L - len x) rest else []

/-- For positive `L`, the trail of `R` is a prefix of `R` of total length less than `L`, and the
    next element after it, if any, has length at least `L` minus that total. -/
theorem trailAux_spec (len : ℕ → ℕ) : ∀ (R : List ℕ) (L : ℕ), 0 < L →
    ∃ rest, R = trailAux len L R ++ rest ∧ ((trailAux len L R).map len).sum < L ∧
      (rest = [] ∨ ∃ x rest', rest = x :: rest' ∧ L - ((trailAux len L R).map len).sum ≤ len x)
  | [], L, _ => ⟨[], by simp [trailAux], by simp [trailAux]; omega, Or.inl rfl⟩
  | x :: R, L, hL => by
      by_cases hx : len x < L
      · obtain ⟨rest, h1, h2, h3⟩ := trailAux_spec len R (L - len x) (by omega)
        refine ⟨rest, ?_, ?_, ?_⟩
        · rw [trailAux, ite_eq_left hx, List.cons_append, ← h1]
        · rw [trailAux, ite_eq_left hx, List.map_cons, List.sum_cons]
          omega
        · rcases h3 with h3 | ⟨y, rest', rfl, hy⟩
          · exact Or.inl h3
          · refine Or.inr ⟨y, rest', rfl, ?_⟩
            rw [trailAux, ite_eq_left hx, List.map_cons, List.sum_cons]
            omega
      · refine ⟨x :: R, ?_, ?_, Or.inr ⟨x, R, rfl, ?_⟩⟩
        · rw [trailAux, ite_eq_right hx]
          rfl
        · rw [trailAux, ite_eq_right hx]
          simp only [List.map_nil, List.sum_nil]
          exact hL
        · rw [trailAux, ite_eq_right hx]
          simp only [List.map_nil, List.sum_nil, Nat.sub_zero]
          omega

/-- **The split of a list taken by a winner of length `L`**: the rest and the trailing part. -/
def trailSplit (len : ℕ → ℕ) (L : ℕ) (C : List ℕ) : List ℕ × List ℕ :=
  ((C.reverse.drop (trailAux len L C.reverse).length).reverse, (trailAux len L C.reverse).reverse)

/-- The trailing split cuts a line into a front part and a trailing part of total length below `L`,
    the split being maximal. -/
theorem trailSplit_spec (len : ℕ → ℕ) {L : ℕ} (hL : 0 < L) (C : List ℕ) :
    C = (trailSplit len L C).1 ++ (trailSplit len L C).2 ∧ ((trailSplit len L C).2.map len).sum < L ∧
      ((trailSplit len L C).1 = [] ∨ ∃ V' x, (trailSplit len L C).1 = V' ++ [x] ∧
        L - ((trailSplit len L C).2.map len).sum ≤ len x) := by
  obtain ⟨rest, h1, h2, h3⟩ := trailAux_spec len C.reverse L hL
  unfold trailSplit
  generalize trailAux len L C.reverse = t at h1 h2 h3 ⊢
  have hdrop : C.reverse.drop t.length = rest := by rw [h1, List.drop_left]
  rw [hdrop]
  refine ⟨?_, by rw [List.map_reverse, List.sum_reverse]; exact h2, ?_⟩
  · rw [← List.reverse_append, ← h1, List.reverse_reverse]
  · rcases h3 with h3 | ⟨x, rest', rfl, hx⟩
    · exact Or.inl (by rw [h3]; rfl)
    · refine Or.inr ⟨rest'.reverse, x, by simp, ?_⟩
      rw [List.map_reverse, List.sum_reverse]
      exact hx

/-- The number of whole turns of a winner of length `l` over bands of total length `s`. -/
def batchK (s l : ℕ) : ℕ := if s < l then (l - 1) / s else 0

/-- The batch count satisfies `batchK s l * s < l` unless `l = 0`. -/
theorem batchK_spec {s l : ℕ} (hs : 0 < s) : batchK s l * s < l ∨ l = 0 := by
  unfold batchK
  split_ifs with h
  · left
    have := Nat.div_mul_le_self (l - 1) s
    omega
  · by_cases hl : l = 0
    · exact Or.inr hl
    · left
      simp only [Nat.zero_mul]
      omega

/-- After removing `batchK s l` batches of size `s` from `l`, at most `s` remain. -/
theorem batchK_le {s l : ℕ} (hs : 0 < s) (hl : 0 < l) : l - batchK s l * s ≤ s := by
  unfold batchK
  by_cases h : s < l
  · rw [ite_eq_left h]
    have := Nat.lt_mul_div_succ (l - 1) hs
    rw [Nat.mul_succ, Nat.mul_comm s] at this
    omega
  · rw [ite_eq_right h]
    omega

/-! ## The four runs -/

/-- The total length of the bands after `a` on a line. -/
def sufLen (S : System Bool) (l : List ℕ) (a : ℕ) : ℕ := ((afterOf l a).map S.lenOf).sum

/-- The length of a winner keeping its order after its whole turns. -/
def posLen (S : System Bool) (l : List ℕ) (a : ℕ) : ℕ :=
  S.lenOf a - batchK (sufLen S l a) (S.lenOf a) * sufLen S l a

/-- The bands won after the whole turns, and the others. -/
def posSplit (S : System Bool) (l : List ℕ) (a : ℕ) : List ℕ × List ℕ :=
  trailSplit S.lenOf (posLen S l a) (afterOf l a)

/-- The bands won by a reversing winner, and the others. -/
def negSplit (S : System Bool) (l : List ℕ) (a : ℕ) : List ℕ × List ℕ :=
  trailSplit S.lenOf (S.lenOf a) (afterOf l a)

/-- **A source run of the band `a` keeping its order**: its whole turns, then its wins over the end of the image
line. -/
def srcRunPos (S : System Bool) (a : ℕ) : System Bool × List MRecord :=
  (turnSys S a (posLen S S.img a - ((posSplit S S.img a).2.map S.lenOf).sum)
      (fun i => (decide (0 < batchK (sufLen S S.img a) (S.lenOf a)) && decide (i ∈ afterOf S.img a)) ||
        decide (i ∈ (posSplit S S.img a).2))
      (S.img.take (S.img.idxOf a) ++ a :: ((posSplit S S.img a).2 ++ (posSplit S S.img a).1)),
    (posSplit S S.img a).2.map (turnRec S) ++
      if 0 < batchK (sufLen S S.img a) (S.lenOf a) then
        [.batch (batchK (sufLen S S.img a) (S.lenOf a))
          ((afterOf S.img a).map fun c => (S.srcStart c, S.lenOf c, S.revOf c))]
      else [])

/-- **A source run of the reversing band `a`**: its wins over the end of the image line. -/
def srcRunNeg (S : System Bool) (a : ℕ) : System Bool × List MRecord :=
  (turnSysN S a (S.lenOf a - ((negSplit S S.img a).2.map S.lenOf).sum) (fun i => decide (i ∈ (negSplit S S.img a).2))
      (S.img.take (S.img.idxOf a) ++ (negSplit S S.img a).2.reverse ++ a :: (negSplit S S.img a).1),
    (negSplit S S.img a).2.map (turnRec S))

/-- **An image run of the band `b` keeping its order**: its whole turns, then its wins over the end of the source
line. -/
def imgRunPos (S : System Bool) (b : ℕ) : System Bool × List MRecord :=
  (turnSysI S b (posLen S S.src b - ((posSplit S S.src b).2.map S.lenOf).sum)
      (fun i => (decide (0 < batchK (sufLen S S.src b) (S.lenOf b)) && decide (i ∈ afterOf S.src b)) ||
        decide (i ∈ (posSplit S S.src b).2))
      (S.src.take (S.src.idxOf b) ++ b :: ((posSplit S S.src b).2 ++ (posSplit S S.src b).1)),
    consecMoves S (((S.src.take (S.src.idxOf b)).map S.lenOf).sum +
        (posLen S S.src b - ((posSplit S S.src b).2.map S.lenOf).sum)) (posSplit S S.src b).2 ++
      if 0 < batchK (sufLen S S.src b) (S.lenOf b) then
        [.batch (batchK (sufLen S S.src b) (S.lenOf b))
          [(S.srcStart b + posLen S S.src b, sufLen S S.src b, false)]]
      else [])

/-- **An image run of the reversing band `b`**: its wins over the end of the source line. -/
def imgRunNeg (S : System Bool) (b : ℕ) : System Bool × List MRecord :=
  (turnSysNI S b (S.lenOf b - ((negSplit S S.src b).2.map S.lenOf).sum) (fun i => decide (i ∈ (negSplit S S.src b).2))
      (S.src.take (S.src.idxOf b) ++ (negSplit S S.src b).2.reverse ++ b :: (negSplit S S.src b).1),
    negMovesI S ((S.src.take (S.src.idxOf b)).map S.lenOf).sum (negSplit S S.src b).2)

/-- **One run step**: a whole maximal run of wins of one band, or an isolation or a tie. -/
def rstep (S : System Bool) : Option (System Bool × List MRecord) :=
  match S.src.getLast?, S.img.getLast? with
  | some a, some b =>
      if a ≠ b ∧ S.lenOf b < S.lenOf a then
        some (if S.revOf a then srcRunNeg S a else srcRunPos S a)
      else if a ≠ b ∧ S.lenOf a < S.lenOf b then
        some (if S.revOf b then imgRunNeg S b else imgRunPos S b)
      else (mstep S).map fun x => (x.1, [x.2])
  | _, _ => (mstep S).map fun x => (x.1, [x.2])

end SymPlGH.Algorithm.Bands
