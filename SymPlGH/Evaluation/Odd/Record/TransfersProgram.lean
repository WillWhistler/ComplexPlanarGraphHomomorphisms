module

public import SymPlGH.Evaluation.Odd.Record.TransfersBounds

/-!
# The coordinates along a list of bounded exchanges as a program with its own cap

Lemma 15.24 (an adjacent exchange is performed by contracting with the two inclusion trees upwards along the
common path; all resulting bit lengths are polynomial).

Along the exchanges the coordinates keep one coordinate bound: each exchange multiplies it by the bound of the rows of
its event (`row_bd`) and the binary sizes grow additively (`trSteps_bd`), so every state of the fold fits a cap that is
a fixed polynomial of the encoded size of the input (`trCapPoly`, `trCap_le`). The program `transfersP` computes this
cap from the encoded size of its input and runs the capped fold of `trStepP` (`transfersProgram_run`, for every input), and
on the events of a list of exchanges between records of words of one length it returns the coordinates `transfers`
(`transfersP_eq`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Statement
open JoinProg
open scoped BigOperators

namespace CChain

variable {dP : ℕ} (P : Presentation dP) (d : ℕ)

local notation "C" => commonDenominator P.structureValues
local notation "S" => commonNumeratorBound P.structureValues
local notation "KB" => P.bitEncoding
local notation "KL" => listBitEncoding P.bitEncoding
local notation "KLL" => listBitEncoding (listBitEncoding P.bitEncoding)

/-- The encoding of the input of a list of exchanges: the coordinates and the events. -/
abbrev trInBits : BitEncoding (List P.K × List (TrEv P.K)) := prodBitEncoding KL (listBitEncoding (trEvBits P))

/-! ## The bound along the exchanges -/

/-- **Along the exchanges the coordinates keep one bound**, the binary sizes growing by the sizes of the bounds of the
rows of the events. -/
theorem trSteps_bd (ζ₀ : List P.K) (evs : List (TrEv P.K)) {s : ℕ} (hs : (trInBits P).size (ζ₀, evs) ≤ s) :
    ∀ m ≤ evs.length, ∃ D B : ℕ, LBd P D B ((evs.take m).foldl (trStep d) ζ₀) ∧
      ((evs.take m).foldl (trStep d) ζ₀).length ≤ s + 1 ∧
      Nat.size D ≤ (2 * P.dimension + 8) * s + 1 + m * (rowD P d s + Nat.size C) ∧
      Nat.size B ≤ (2 * P.dimension + 8) * s + 1 + m * ((s + 1) + Nat.size (P.dimension * P.dimension * S) + rowB P d s)
  | 0, _ => by
    have hsz : 2 * (listBitEncoding P.bitEncoding).size ζ₀ + 1 + (listBitEncoding (trEvBits P)).size evs ≤ s := by
      simp only [trInBits, prodBitEncoding_size] at hs
      exact hs
    obtain ⟨D₀, B₀, hl, hD, hB⟩ := exists_lbd ζ₀
    have ht := tsz_le_size ζ₀
    have hlen := length_le_listSize P.bitEncoding ζ₀
    refine ⟨D₀, B₀, hl, by simp only [List.take_zero, List.foldl_nil]; omega, ?_, ?_⟩
    · have := Nat.mul_le_mul_left (2 * P.dimension + 8) (show (listBitEncoding P.bitEncoding).size ζ₀ ≤ s by omega)
      omega
    · have := Nat.mul_le_mul_left (2 * P.dimension + 8) (show (listBitEncoding P.bitEncoding).size ζ₀ ≤ s by omega)
      omega
  | m + 1, hm => by
    have hC : 0 < C := commonDenominator_pos _
    obtain ⟨D, B, hl, hlen, hD, hB⟩ := trSteps_bd ζ₀ evs hs m (by omega)
    have hlt : m < evs.length := by omega
    rw [List.take_add_one, List.getElem?_eq_getElem hlt, Option.toList_some, List.foldl_append, List.foldl_cons,
      List.foldl_nil]
    have hev : (trEvBits P).size evs[m] ≤ s := by
      have h1 := size_le_listSize_of_mem (trEvBits P) (List.getElem_mem hlt)
      simp only [trInBits, prodBitEncoding_size] at hs
      omega
    set ζ := (evs.take m).foldl (trStep d) ζ₀
    set ev := evs[m]
    simp only [trEvBits, recPairBits, prodBitEncoding_size] at hev
    obtain ⟨DR, BR, hDR, hrow, hsD, hsB⟩ := row_bd P d ev.1.1 ev.1.2 ev.2.1 ev.2.2.1 ev.2.2.2 (s := s) (by omega)
      (by omega) (by omega) (by omega)
    rw [trStep_eq]
    have hnew := lcomb_bd (nAt ev.1.2 ev.1.2.length) ζ (trRow P d ev.1.1 ev.1.2 ev.2.1 ev.2.2.1 ev.2.2.2) hl hlen hrow
      hDR
    refine ⟨D * DR * C, (s + 1) * (P.dimension * P.dimension * B * BR * S), hnew, ?_, ?_, ?_⟩
    · rw [length_lcomb, nAt_length_eq]
      have := length_lastFlags_le P ev.1.2
      omega
    · have h1 := size_mul_le' (D * DR) C
      have h2 := size_mul_le' D DR
      rw [Nat.succ_mul m]
      omega
    · have e1 : (s + 1) * (P.dimension * P.dimension * B * BR * S) =
          B * ((s + 1) * ((P.dimension * P.dimension * S) * BR)) := by ring
      rw [e1, Nat.succ_mul m]
      have h1 := size_mul_le' B ((s + 1) * ((P.dimension * P.dimension * S) * BR))
      have h2 := size_mul_le' (s + 1) ((P.dimension * P.dimension * S) * BR)
      have h3 := size_mul_le' (P.dimension * P.dimension * S) BR
      have h4 := size_le_self (s + 1)
      omega

/-! ## The cap -/

/-- The binary size budget of the states of the fold of the exchanges, for an input of encoded size `s`. -/
def trZ (s : ℕ) : ℕ :=
  ((2 * P.dimension + 8) * s + 1 + s * (rowD P d s + Nat.size C)) +
    ((2 * P.dimension + 8) * s + 1 + s * ((s + 1) + Nat.size (P.dimension * P.dimension * S) + rowB P d s))

/-- The cap of the fold of the exchanges, for an input of encoded size `s`. -/
def trCap (s : ℕ) : ℕ :=
  2 * ((s + 1) * (2 * (P.dimension * (3 * (trZ P d s + trZ P d s + 1) + 4) + 1) + 1) + 1)

/-- **Every state of the fold of the exchanges fits the cap.** -/
theorem trCap_le (ζ₀ : List P.K) (evs : List (TrEv P.K)) {s : ℕ} (hs : (trInBits P).size (ζ₀, evs) ≤ s) :
    ∀ m ≤ evs.length, (listBitEncoding P.bitEncoding).size ((evs.take m).foldl (trStep d) ζ₀) ≤ trCap P d s := by
  intro m hm
  obtain ⟨D, B, hl, hlen, hD, hB⟩ := trSteps_bd P d ζ₀ evs hs m hm
  have hevs : evs.length ≤ s := by
    have := length_le_listSize (trEvBits P) evs
    simp only [trInBits, prodBitEncoding_size] at hs
    omega
  have hD' : Nat.size D ≤ trZ P d s := by
    have := Nat.mul_le_mul_right (rowD P d s + Nat.size C) (hm.trans hevs)
    unfold trZ
    omega
  have hB' : Nat.size B ≤ trZ P d s := by
    have := Nat.mul_le_mul_right ((s + 1) + Nat.size (P.dimension * P.dimension * S) + rowB P d s) (hm.trans hevs)
    unfold trZ
    omega
  refine (listBitEncoding_size_le _ _ (2 * (P.dimension * (3 * (trZ P d s + trZ P d s + 1) + 4) + 1))
    fun x hx => ?_).trans ?_
  · refine (P.fieldSize_le_of_coordinateBound (hl.2 x hx)).trans ?_
    have h2 : 3 * (Nat.size B + Nat.size D + 1) + 4 ≤ 3 * (trZ P d s + trZ P d s + 1) + 4 := by omega
    have h3 := Nat.mul_le_mul_left P.dimension h2
    omega
  · unfold trCap
    have := Nat.mul_le_mul_right (2 * (P.dimension * (3 * (trZ P d s + trZ P d s + 1) + 4) + 1) + 1) hlen
    omega

/-- **The polynomial of the cap of the fold of the exchanges** in the encoded size of the input. -/
def trCapPoly : Polynomial ℕ :=
  let X : Polynomial ℕ := Polynomial.X
  let c := fun n : ℕ => (Polynomial.C n : Polynomial ℕ)
  let acs := c 2 * ((X + c 2) * c (d * d + 1) * (chainSizePoly P d + c 1) + c 1)
  let rD := c (2 * P.dimension + 8) * (X + c (coeffExtra P)) + c 1 + (c (2 * P.dimension + 8) * acs + c 1) +
    c (Nat.size C)
  let rB := c (Nat.size (d * d + 1)) + c (Nat.size (P.dimension * P.dimension * S)) +
    (c (2 * P.dimension + 8) * (X + c (coeffExtra P)) + c 1) + (c (2 * P.dimension + 8) * acs + c 1)
  let z := (c (2 * P.dimension + 8) * X + c 1 + X * (rD + c (Nat.size C))) +
    (c (2 * P.dimension + 8) * X + c 1 + X * ((X + c 1) + c (Nat.size (P.dimension * P.dimension * S)) + rB))
  c 2 * ((X + c 1) * (c 2 * (c P.dimension * (c 3 * (z + z + c 1) + c 4) + c 1) + c 1) + c 1)

/-- The transfer cap polynomial evaluates to the transfer cap. -/
theorem trCapPoly_eval (s : ℕ) : (trCapPoly P d).eval s = trCap P d s := by
  simp only [trCapPoly, trCap, trZ, rowD, rowB, allChainsSize, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_X]

/-! ## The program -/

/-- **The capped fold of the exchanges.** -/
def transfersFoldProgram : Program ((ℕ × List P.K) × List (TrEv P.K)) (ℕ × List P.K)
    (TM2ThreadedListFold.inputEncoding (cappedThreadStateEncoding KL) (trEvBits P)) (cappedThreadStateEncoding KL) :=
  cappedThreadFold KL (trEvBits P) (trStepP P d) []

/-- Running the transfers fold program with a sufficient cap folds the transfer step. -/
theorem transfersFoldProgram_run (hd : 0 < d) (cap : ℕ) (ζ₀ : List P.K) (evs : List (TrEv P.K))
    (hcap : ∀ m ≤ evs.length, (listBitEncoding P.bitEncoding).size ((evs.take m).foldl (trStep d) ζ₀) ≤ cap) :
    (transfersFoldProgram P d).run ((cap, ζ₀), evs) = (cap, evs.foldl (trStep d) ζ₀) := by
  have hstep : (fun state entry => (trStepP P d).run (state, entry)) = trStep d := by
    funext ζ ev
    exact trStepProgram_run P d hd ζ ev
  rw [transfersFoldProgram, cappedThreadFold_run_of_prefixBound _ _ _ _ _ _ _ fun consumed remaining h => by
    have hc : consumed = evs.take consumed.length := by rw [h, List.take_left]
    have := hcap consumed.length (by rw [h, List.length_append]; omega)
    rw [← hc] at this
    unfold TM2ThreadedListFold.stateAfter
    rw [hstep]
    exact this]
  unfold TM2ThreadedListFold.foldWords
  rw [hstep]

/-- The encoded size of the input of a list of exchanges, in unary. -/
def transfersSizeProgram : Program (List P.K × List (TrEv P.K)) ℕ (trInBits P) unaryNatBitEncoding :=
  (framedListLengthUnary boolBitEncoding).comp (frameBoolList.comp (encodeAsBits (trInBits P)))

/-- Running `transfersSizeProgram` gives the encoded size of the input. -/
theorem transfersSizeProgram_run (x : List P.K × List (TrEv P.K)) : (transfersSizeProgram P).run x = (trInBits P).size x := by
  simp [transfersSizeProgram, BitEncoding.size]

/-- The input of the capped fold of the exchanges: the cap from the encoded size, the coordinates, the events. -/
def transfersInProgram : Program (List P.K × List (TrEv P.K)) ((ℕ × List P.K) × List (TrEv P.K)) (trInBits P)
    (TM2ThreadedListFold.inputEncoding (cappedThreadStateEncoding KL) (trEvBits P)) :=
  (((fixedNaturalPolynomialEval (trCapPoly P d)).comp (transfersSizeProgram P)).fanout
    (projectFirst KL (listBitEncoding (trEvBits P)))).fanout (projectSecond KL (listBitEncoding (trEvBits P)))

/-- Running `transfersInProgram` pairs the input with its cap. -/
theorem transfersInProgram_run (ζ₀ : List P.K) (evs : List (TrEv P.K)) :
    (transfersInProgram P d).run (ζ₀, evs) = (((trCapPoly P d).eval ((trInBits P).size (ζ₀, evs)), ζ₀), evs) := by
  simp only [transfersInProgram, Program.fanout_run, Program.comp_run, fixedNaturalPolynomialEval_run, transfersSizeProgram_run,
    projectFirst_run, projectSecond_run]

/-- The capped fold of the exchanges on its input. -/
def transfersCoreProgram : Program (List P.K × List (TrEv P.K)) (ℕ × List P.K) (trInBits P)
    (prodBitEncoding unaryNatBitEncoding KL) :=
  (transfersFoldProgram P d).comp (transfersInProgram P d)

/-- Running `transfersCoreProgram` gives the cap and the folded transfers. -/
theorem transfersCoreProgram_run (hd : 0 < d) (ζ₀ : List P.K) (evs : List (TrEv P.K)) :
    (transfersCoreProgram P d).run (ζ₀, evs) =
      ((trCapPoly P d).eval ((trInBits P).size (ζ₀, evs)), evs.foldl (trStep d) ζ₀) := by
  rw [transfersCoreProgram, Program.comp_run, transfersInProgram_run]
  refine transfersFoldProgram_run P d hd _ _ _ fun m hm => ?_
  rw [trCapPoly_eval]
  exact trCap_le P d ζ₀ evs le_rfl m hm

/-- **The coordinates along a list of exchanges as a program** (Section 15). -/
def transfersP : Program (List P.K × List (TrEv P.K)) (List P.K) (trInBits P) KL :=
  (projectSecond unaryNatBitEncoding KL).comp (transfersCoreProgram P d)

/-- **The program folds the exchanges** for every input. -/
theorem transfersProgram_run (hd : 0 < d) (ζ₀ : List P.K) (evs : List (TrEv P.K)) :
    (transfersP P d).run (ζ₀, evs) = evs.foldl (trStep d) ζ₀ := by
  rw [transfersP, Program.comp_run, transfersCoreProgram_run P d hd, projectSecond_run]

end CChain

end SymPlGH.Evaluation.Odd.Record
