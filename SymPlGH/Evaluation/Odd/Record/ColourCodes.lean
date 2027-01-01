module

public import SymPlGH.Evaluation.Odd.Record.EntriesProgram
public import SymPlGH.Evaluation.Odd.Record.JoinTop

/-!
# The colour codes of a word of pieces with two basis tuples as a program

Lemma 15.24 (the colour class map), Theorem 15.20.

The code of the colour `(a, r, c)` of a position is `pair a (pair r c)` (`VerShared.colourCode`). From the
codes of the pieces and the two lists of basis indices, `colourCodesProgram` prints the codes of the colours of all
positions and `colourPairsProgram` the pairs of the piece and the colour code of every position
(`colourCodesProgram_run`, `colourPairsProgram_run`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured
open KeyProg

local notation "NB" => natBitEncoding
local notation "NL" => listBitEncoding natBitEncoding

/-- **The pairing of two naturals as a program** (`Nat.pair`). -/
def natPairProgram : Program (ℕ × ℕ) ℕ (prodBitEncoding NB NB) NB :=
  let x := projectFirst NB NB
  let y := projectSecond NB NB
  kIf NB (kLt x y) (kAdd (kMul y y) x) (kAdd (kAdd (kMul x x) x) y)

/-- The pairing program computes `Nat.pair`. -/
theorem natPairProgram_run (a b : ℕ) : natPairProgram.run (a, b) = Nat.pair a b := by
  simp only [natPairProgram, kIf_run, kLt_run, kAdd_run, kMul_run, projectFirst_run, projectSecond_run]
  unfold Nat.pair
  by_cases h : a < b
  · rw [Nat.blt_eq.mpr h, ite_eq_left h]
    rfl
  · rw [show Nat.blt a b = false from Bool.eq_false_iff.mpr fun h' => h (Nat.blt_eq.mp h'), ite_eq_right h]
    rfl

/-- The code of a colour from the code of its piece and its two indices. -/
def colourTripleProgram : Program (ℕ × (ℕ × ℕ)) ℕ (prodBitEncoding NB (prodBitEncoding NB NB)) NB :=
  natPairProgram.comp ((projectFirst NB (prodBitEncoding NB NB)).fanout
    (natPairProgram.comp (projectSecond NB (prodBitEncoding NB NB))))

/-- The triple program computes the nested pairing. -/
theorem colourTripleProgram_run (p a b : ℕ) : colourTripleProgram.run (p, (a, b)) = Nat.pair p (Nat.pair a b) := by
  simp only [colourTripleProgram, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
    natPairProgram_run]

/-- The triples of the code of the piece and the two indices of the positions. -/
def colourTriplesProgram : Program (List ℕ × (List ℕ × List ℕ)) (List (ℕ × (ℕ × ℕ)))
    (prodBitEncoding NL (prodBitEncoding NL NL)) (listBitEncoding (prodBitEncoding NB (prodBitEncoding NB NB))) :=
  (zipFramedListsWithDefault NB (prodBitEncoding NB NB) (0, 0)).comp
    ((projectFirst NL (prodBitEncoding NL NL)).fanout
      ((zipFramedListsWithDefault NB NB 0).comp (projectSecond NL (prodBitEncoding NL NL))))

/-- **The codes of the colours of the positions as a program.** -/
def colourCodesProgram : Program (List ℕ × (List ℕ × List ℕ)) (List ℕ)
    (prodBitEncoding NL (prodBitEncoding NL NL)) NL :=
  (mapFramedList colourTripleProgram).comp colourTriplesProgram

/-- **The pairs of the code of the piece and the code of the colour of the positions as a program.** -/
def colourPairsProgram : Program (List ℕ × (List ℕ × List ℕ)) (List (ℕ × ℕ))
    (prodBitEncoding NL (prodBitEncoding NL NL)) (listBitEncoding (prodBitEncoding NB NB)) :=
  (mapFramedList ((projectFirst NB (prodBitEncoding NB NB)).fanout colourTripleProgram)).comp colourTriplesProgram

/-- The triples program computes the triples of three lists of equal length. -/
theorem colourTriplesProgram_run (ps xs ys : List ℕ) (h₁ : ps.length = xs.length) (h₂ : xs.length = ys.length) :
    colourTriplesProgram.run (ps, (xs, ys)) = ps.zip (xs.zip ys) := by
  simp only [colourTriplesProgram, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run]
  rw [zipFramedListsWithDefault_eq_zip_of_length_eq _ _ _ _ _ h₂,
    zipFramedListsWithDefault_eq_zip_of_length_eq _ _ _ _ _ (by simp [h₁, h₂])]

/-- Mapping to pairs is zipping with the mapped list. -/
theorem map_pair_eq_zip {α β γ : Type} (l : List (α × β)) (g : α × β → γ) :
    l.map (fun e => (e.1, g e)) = (l.map Prod.fst).zip (l.map g) := by
  induction l with
  | nil => rfl
  | cons e l ih => simp [ih]

namespace VerShared

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {V : VerShared R laws}

/-- The colour codes as a zip. -/
theorem zip_colourCodes (U : List (Fin V.pieces)) (sx sy : WordIdx V.spin U) :
    ((U.map Fin.val).zip ((wordIdxNats sx).zip (wordIdxNats sy))).map (fun e => Nat.pair e.1 (Nat.pair e.2.1 e.2.2)) =
      List.ofFn fun i => V.colourCode (V.colourOf U sx sy i) := by
  apply List.ext_getElem (by simp [length_wordIdxNats])
  intro k h₁ h₂
  have hk : k < U.length := by simpa using h₂
  simp only [List.getElem_map, List.getElem_zip, List.getElem_ofFn, colourCode, colourOf]
  rw [wordFun_val, wordFun_val, idxAt_eq_getD, idxAt_eq_getD,
    List.getD_eq_getElem _ _ (by rw [length_wordIdxNats]; exact hk),
    List.getD_eq_getElem _ _ (by rw [length_wordIdxNats]; exact hk)]
  rfl

/-- **The colour codes of a word with two basis tuples.** -/
theorem colourCodesProgram_run (U : List (Fin V.pieces)) (sx sy : WordIdx V.spin U) :
    colourCodesProgram.run (U.map Fin.val, (wordIdxNats sx, wordIdxNats sy)) =
      List.ofFn fun i => V.colourCode (V.colourOf U sx sy i) := by
  rw [← zip_colourCodes]
  simp only [colourCodesProgram, Program.comp_run, mapFramedList_run]
  rw [colourTriplesProgram_run _ _ _ (by simp [length_wordIdxNats]) (by simp [length_wordIdxNats])]
  exact List.map_congr_left fun e _ => colourTripleProgram_run e.1 e.2.1 e.2.2

/-- **The pairs of the pieces and the colour codes of a word with two basis tuples.** -/
theorem colourPairsProgram_run (U : List (Fin V.pieces)) (sx sy : WordIdx V.spin U) :
    colourPairsProgram.run (U.map Fin.val, (wordIdxNats sx, wordIdxNats sy)) =
      (U.map Fin.val).zip (List.ofFn fun i => V.colourCode (V.colourOf U sx sy i)) := by
  have hl : ((U.map Fin.val).zip ((wordIdxNats sx).zip (wordIdxNats sy))).map Prod.fst = U.map Fin.val :=
    List.map_fst_zip (by simp [length_wordIdxNats])
  have hf : ((projectFirst NB (prodBitEncoding NB NB)).fanout colourTripleProgram).run =
      fun e => (e.1, colourTripleProgram.run e) :=
    funext fun e => by simp only [Program.fanout_run, projectFirst_run]
  rw [← zip_colourCodes]
  simp only [colourPairsProgram, Program.comp_run, mapFramedList_run]
  rw [colourTriplesProgram_run _ _ _ (by simp [length_wordIdxNats]) (by simp [length_wordIdxNats]), hf, map_pair_eq_zip,
    hl]
  exact congrArg _ (List.map_congr_left fun e _ => colourTripleProgram_run e.1 e.2.1 e.2.2)

end VerShared

end SymPlGH.Evaluation.Odd.Record
