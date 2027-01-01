module

public import SymPlGH.Paper.Section14PlusDiscFamilyCupSize
public import SymPlGH.Evaluation.Odd.Record.Even.EvenProgramFold

/-! Iterating the insertion of one cup along a list of symbolic strings. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH SymPlGH.Record.Direct SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Complexity.TM2ThreadedListFold (stateAfter)
open SymPlGH.Record.Direct.CoreProg (wordLens)
open SymPlGH.Evaluation.Odd.Record.EvenProg (boundedFold boundedFold_run)
open SymPlGH.Paper.Section14Composite

/-- Keep the expanded program and length table fixed. Only the offset and tokens change. -/
abbrev CupsState (P : PlusData) := WordProgram × List ℕ × ℕ × List (DTok P)

abbrev cupsStateB (P : PlusData) : BitEncoding (CupsState P) :=
  prodBitEncoding programBits (prodBitEncoding LNB (prodBitEncoding NB (dtoksBits P)))

variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram)

def cupsState (d : SDisc P) (n : ℕ) : CupsState P :=
  (Cat.plusProgram ws, wordLens (Cat.plusProgram ws), n, Disc.stoks Cat ws d)

variable (tick : Program (CupsState P × List SItem) (CupsState P)
    (prodBitEncoding (cupsStateB P) swBits) (cupsStateB P))

/-- The bound depends on the initial data and the whole list of cups. -/
def cupsFoldP : Program (CupsState P × List (List SItem)) (CupsState P)
    (prodBitEncoding (cupsStateB P) (listBitEncoding swBits)) (cupsStateB P) :=
  boundedFold (cupsStateB P) swBits tick ([], [], 0, []) 100000 4

/-- A prefix can be charged directly to the original disc. The bound for a
single insertion therefore does not get iterated as a polynomial. -/
private theorem cupsState_prefix (d : SDisc P) (n : ℕ) (ys zs : List (List SItem)) :
    (cupsStateB P).size (cupsState Cat ws (sInsertCups Cat ws d n ys)
      (n + (ys.map (sWLen Cat ws)).sum)) ≤
    100000 * ((prodBitEncoding (cupsStateB P) (listBitEncoding swBits)).size
      (cupsState Cat ws d n, ys ++ zs) + 1)^4 := by
  let B := (prodBitEncoding (cupsStateB P) (listBitEncoding swBits)).size
    (cupsState Cat ws d n, ys ++ zs)
  have h0 : programBits.size (Cat.plusProgram ws) ≤ B ∧
      LNB.size (wordLens (Cat.plusProgram ws)) ≤ B ∧ NB.size n ≤ B ∧
      (dtoksBits P).size (Disc.stoks Cat ws d) ≤ B ∧
      (listBitEncoding swBits).size (ys ++ zs) ≤ B := by
    simp only [B, cupsState, cupsStateB, prodBitEncoding_size]
    omega
  obtain ⟨hw, hl, hn, hd, hx⟩ := h0
  have hy := (listBitEncoding_size_append_le swBits ys zs).trans hx
  have ht := sInsertCups_size_tight Cat ws d n ys B hw hl hd hy
  have hu := sum_sWLen_cash_le Cat ws ys
  have hsum := cup_nb_add_max n (ys.map (sWLen Cat ws)).sum
  have hpow := Nat.le_self_pow (n := 4) (by decide) (B + 1)
  change _ ≤ 100000 * (B + 1)^4
  simp only [cupsState, cupsStateB, prodBitEncoding_size]
  omega

/-- A correct insertion step yields a bounded program for a nested list of cups. -/
theorem cupsFoldP_run
    (htick : ∀ (d : SDisc P) (n : ℕ) (X : List SItem),
      tick.run (cupsState Cat ws d n, X) =
        cupsState Cat ws (sInsertCup Cat ws d n X) (n + sWLen Cat ws X))
    (d : SDisc P) (n : ℕ) (Xs : List (List SItem)) :
    (cupsFoldP tick).run (cupsState Cat ws d n, Xs) =
      cupsState Cat ws (sInsertCups Cat ws d n Xs) (n + (Xs.map (sWLen Cat ws)).sum) := by
  have hfold (l : List (List SItem)) (a : SDisc P) (k : ℕ) :
      l.foldl (fun s X => tick.run (s, X)) (cupsState Cat ws a k) =
        cupsState Cat ws (sInsertCups Cat ws a k l) (k + (l.map (sWLen Cat ws)).sum) := by
    induction l generalizing a k with
    | nil => rfl
    | cons X l ih =>
      rw [List.foldl_cons, htick, ih, sInsertCups, List.map_cons, List.sum_cons, Nat.add_assoc]
  rw [cupsFoldP, boundedFold_run]
  · exact hfold Xs d n
  intro ys zs he
  unfold stateAfter
  rw [hfold, he]
  exact cupsState_prefix Cat ws d n ys zs

end SymPlGH.Paper.Section14Record
