module

public import SymPlGH.Bridge.XZZExplicitPhysicalEndpointRows
public import SymPlGH.Complexity.Structured.IntegerListSum
public import SymPlGH.Complexity.Structured.FixedIntegerPolynomialEval
public import SymPlGH.Encoding.FinitePi
public import SymPlGH.Complexity.Structured.ThreadedListFold
public import SymPlGH.Complexity.Structured.FixedIntegerVectorCircuit
public import SymPlGH.Complexity.Structured.IntegerToRational
public import Mathlib.Tactic

/-!
# Integral recurrence for the physical XZZ cap rows

The three cap values are integers.  This file represents the rational
matrix-power rows by a fixed-width integer state, preparing a costed
printer driven by the physical row markers.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.XZZ
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured
open SymPlGH.Complexity.TM2ThreadedListFold

abbrev CapVector (K : Type) := Fin 3 → K
abbrev XZZCapTripleIntegerRecurrence.CapState (K : Type) :=
  (CapVector K × CapVector K) × CapVector K
open XZZCapTripleIntegerRecurrence

def capStateCast (state : CapState ℤ) : CapState ℚ :=
  (((fun i => (state.1.1 i : ℚ)),
    (fun i => (state.1.2 i : ℚ))),
    fun i => (state.2 i : ℚ))

/-- Three consecutive integral cap rows, with the first row at time zero. -/
def xzzCapTripleInitialState : CapState ℤ :=
  ((![(3 : ℤ), 5, 8], ![(567 : ℤ), 866, 1272]),
    ![(110337 : ℤ), 166366, 242036])

/-- One step of the cubic recurrence of the capped Fig. 3 transfer. -/
def xzzCapTripleIntegerStep (state : CapState ℤ) : CapState ℤ :=
  ((state.1.2, state.2),
    fun i => 235 * state.2 i - 8156 * state.1.2 i +
      70772 * state.1.1 i)

private def capTripleRationalStep (state : CapState ℚ) : CapState ℚ :=
  ((state.1.2, state.2),
    fun i => 235 * state.2 i - 8156 * state.1.2 i +
      70772 * state.1.1 i)

private theorem capStateCast_step (state : CapState ℤ) :
    capStateCast (xzzCapTripleIntegerStep state) =
      capTripleRationalStep (capStateCast state) := by
  apply Prod.ext
  · apply Prod.ext <;> rfl
  · funext i
    simp [capStateCast, xzzCapTripleIntegerStep,
      capTripleRationalStep]

/-- The state after `n` unit steps. -/
def xzzCapTripleIntegerState (n : ℕ) : CapState ℤ :=
  xzzCapTripleIntegerStep^[n] xzzCapTripleInitialState

private theorem capStateCast_initial :
    capStateCast xzzCapTripleInitialState =
      ((xzzCappedTransfer 0, xzzCappedTransfer 1),
        xzzCappedTransfer 2) := by
  have h0 : xzzCappedTransfer 0 = ![3, 5, 8] := by
    simpa using xzzCappedTransfer_initial 0
  have h1 : xzzCappedTransfer 1 = ![567, 866, 1272] := by
    simpa using xzzCappedTransfer_initial 1
  have h2 : xzzCappedTransfer 2 =
      ![110337, 166366, 242036] := by
    simpa using xzzCappedTransfer_initial 2
  simp only [h0, h1, h2]
  apply Prod.ext
  · apply Prod.ext <;> funext i <;> fin_cases i <;>
      norm_num [capStateCast, xzzCapTripleInitialState]
  · funext i
    fin_cases i <;>
      norm_num [capStateCast, xzzCapTripleInitialState]

/-- The exact rational transfer is the cast of an integral fixed-width
state at every source-paid row index. -/
theorem xzzCapTripleIntegerState_exact (n : ℕ) :
    capStateCast (xzzCapTripleIntegerState n) =
      ((xzzCappedTransfer n, xzzCappedTransfer (n + 1)),
        xzzCappedTransfer (n + 2)) := by
  induction n with
  | zero =>
      simpa [xzzCapTripleIntegerState] using
        capStateCast_initial
  | succ n ih =>
      rw [xzzCapTripleIntegerState,
        Function.iterate_succ_apply', ← xzzCapTripleIntegerState,
        capStateCast_step, ih]
      apply Prod.ext
      · apply Prod.ext <;> simp [capTripleRationalStep]
      · funext i
        simp only [capTripleRationalStep]
        have h := congrFun (xzzCappedTransfer_cubic_recurrence n) i
        simpa only [Pi.smul_apply, Pi.sub_apply,
          Pi.add_apply, smul_eq_mul, Nat.succ_eq_add_one,
          Nat.add_assoc] using h.symm

/-- The cap triple at a positive row is printed by the middle component
of the integer recurrence state. -/
theorem xzzCapTripleIntegerState_middle (n : ℕ) (i : Fin 3) :
    ((xzzCapTripleIntegerState n).1.2 i : ℚ) =
      xzzCappedTransfer (n + 1) i := by
  have h := congrArg (fun state : CapState ℚ => state.1.2 i)
    (xzzCapTripleIntegerState_exact n)
  exact h

/-- A fixed integer recurrence gate adds a constant number of bits
to the largest of its three inputs. -/
theorem xzzCapTripleIntegerStep_size_le
    (a b c : ℤ) (bound : ℕ)
    (ha : intBitEncoding.size a ≤ bound)
    (hb : intBitEncoding.size b ≤ bound)
    (hc : intBitEncoding.size c ≤ bound) :
    intBitEncoding.size (235 * c - 8156 * b + 70772 * a) ≤
      bound + 18 := by
  have haAbs : a.natAbs < 2 ^ bound :=
    Nat.size_le.mp ((natAbsSize_le_integerSize a).trans ha)
  have hbAbs : b.natAbs < 2 ^ bound :=
    Nat.size_le.mp ((natAbsSize_le_integerSize b).trans hb)
  have hcAbs : c.natAbs < 2 ^ bound :=
    Nat.size_le.mp ((natAbsSize_le_integerSize c).trans hc)
  have hsub := Int.natAbs_sub_le (235 * c) (8156 * b)
  have hadd := Int.natAbs_add_le
    (235 * c - 8156 * b) (70772 * a)
  have hresult :
      (235 * c - 8156 * b + 70772 * a).natAbs ≤
        235 * c.natAbs + 8156 * b.natAbs +
          70772 * a.natAbs := by
    norm_num [Int.natAbs_mul] at hsub hadd
    omega
  have hstrict :
      (235 * c - 8156 * b + 70772 * a).natAbs <
        2 ^ (bound + 17) := by
    calc
      _ ≤ 235 * c.natAbs + 8156 * b.natAbs +
            70772 * a.natAbs := hresult
      _ < 79163 * 2 ^ bound := by omega
      _ < 2 ^ 17 * 2 ^ bound := by
        exact Nat.mul_lt_mul_of_pos_right (by norm_num)
          (by positivity)
      _ = 2 ^ (bound + 17) := by ring
  have hnat :
      Nat.size (235 * c - 8156 * b + 70772 * a).natAbs ≤
        bound + 17 := Nat.size_le.mpr hstrict
  exact (integerSize_le_natAbsSize_add_one _).trans
    (by omega)

abbrev capVectorEncoding :=
  finitePiBitEncoding (fun _ : Fin 3 => intBitEncoding)

abbrev capStateEncoding :=
  prodBitEncoding
    (prodBitEncoding capVectorEncoding capVectorEncoding)
    capVectorEncoding

private def CapStateBound (state : CapState ℤ) (bound : ℕ) : Prop :=
  ∀ i : Fin 3,
    intBitEncoding.size (state.1.1 i) ≤ bound ∧
    intBitEncoding.size (state.1.2 i) ≤ bound ∧
    intBitEncoding.size (state.2 i) ≤ bound

private theorem capStateBound_of_encodingSize
    (state : CapState ℤ) :
    CapStateBound state (capStateEncoding.size state) := by
  intro i
  have ha := finitePiBitEncoding_entry_size_le
    (fun _ : Fin 3 => intBitEncoding) state.1.1 i
  have hb := finitePiBitEncoding_entry_size_le
    (fun _ : Fin 3 => intBitEncoding) state.1.2 i
  have hc := finitePiBitEncoding_entry_size_le
    (fun _ : Fin 3 => intBitEncoding) state.2 i
  dsimp only [capStateEncoding, capVectorEncoding] at ⊢
  simp only [prodBitEncoding_size] at ⊢
  omega

private theorem capStateBound_step
    (state : CapState ℤ) (bound : ℕ)
    (h : CapStateBound state bound) :
    CapStateBound (xzzCapTripleIntegerStep state) (bound + 18) := by
  intro i
  rcases h i with ⟨ha, hb, hc⟩
  constructor
  · simpa [xzzCapTripleIntegerStep] using hb.trans
      (Nat.le_add_right bound 18)
  constructor
  · simpa [xzzCapTripleIntegerStep] using hc.trans
      (Nat.le_add_right bound 18)
  · simpa [xzzCapTripleIntegerStep] using
      xzzCapTripleIntegerStep_size_le
        (state.1.1 i) (state.1.2 i) (state.2 i)
        bound ha hb hc

private theorem capStateBound_iterate
    (state : CapState ℤ) (bound n : ℕ)
    (h : CapStateBound state bound) :
    CapStateBound (xzzCapTripleIntegerStep^[n] state)
      (bound + 18 * n) := by
  induction n with
  | zero => simpa using h
  | succ n ih =>
      rw [Function.iterate_succ_apply']
      simpa [Nat.mul_succ, Nat.add_assoc] using
        capStateBound_step _ _ ih

private theorem capStateEncoding_size_le
    (state : CapState ℤ) (bound : ℕ)
    (h : CapStateBound state bound) :
    capStateEncoding.size state ≤ 54 * (bound + 2) := by
  have ha := finitePiBitEncoding_size_le
    (fun _ : Fin 3 => intBitEncoding) state.1.1 bound
    (fun i => (h i).1)
  have hb := finitePiBitEncoding_size_le
    (fun _ : Fin 3 => intBitEncoding) state.1.2 bound
    (fun i => (h i).2.1)
  have hc := finitePiBitEncoding_size_le
    (fun _ : Fin 3 => intBitEncoding) state.2 bound
    (fun i => (h i).2.2)
  dsimp only [capStateEncoding, capVectorEncoding] at ⊢
  simp only [prodBitEncoding_size] at ⊢
  omega

private theorem capStateAfter_unit
    (initial : CapState ℤ) (entries : List Unit) :
    stateAfter
      (fun pair : CapState ℤ × Unit =>
        xzzCapTripleIntegerStep pair.1)
      initial entries =
      xzzCapTripleIntegerStep^[entries.length] initial := by
  induction entries generalizing initial with
  | nil => simp [stateAfter]
  | cons entry entries ih =>
      simpa [stateAfter, Function.iterate_succ_apply] using
        ih (xzzCapTripleIntegerStep initial)

/-- Every prefix of an arbitrary physically framed input has a linear
binary-size envelope, including arbitrary initial integer states. -/
theorem xzzCapTripleIntegerStep_prefixBound :
    IntermediateStateSizeBound
      capStateEncoding unitBitEncoding
      (fun pair : CapState ℤ × Unit =>
        xzzCapTripleIntegerStep pair.1)
      (monomialMajorant 2000 1) := by
  intro initial entries consumed remaining hsplit
  have hlen : consumed.length ≤ entries.length := by
    rw [hsplit]
    simp
  have hentries := entriesLength_le_inputSize
    capStateEncoding unitBitEncoding initial entries
  have hbound := capStateBound_iterate
    initial (capStateEncoding.size initial)
      consumed.length (capStateBound_of_encodingSize initial)
  have hsize := capStateEncoding_size_le _ _ hbound
  let N :=
    (inputEncoding capStateEncoding unitBitEncoding).size
      (initial, entries)
  have hinitial : capStateEncoding.size initial ≤ N := by
    simp only [N, prodBitEncoding_size]
    omega
  rw [capStateAfter_unit]
  simp only [monomialMajorant_eval, pow_one] at ⊢
  change capStateEncoding.size
      (xzzCapTripleIntegerStep^[consumed.length] initial) ≤
    2000 * (N + 1)
  omega

/-- A fixed-width integer circuit performs one cubic cap-row update. -/
noncomputable def xzzCapTripleIntegerStepProgram :
    Program (CapState ℤ × Unit) (CapState ℤ)
      (prodBitEncoding capStateEncoding unitBitEncoding)
      capStateEncoding := by
  let V := capVectorEncoding
  let S := capStateEncoding
  let P := prodBitEncoding S unitBitEncoding
  let state := projectFirst S unitBitEncoding
  let firstTwo :=
    (projectFirst (prodBitEncoding V V) V).comp state
  let a := (projectFirst V V).comp firstTwo
  let b := (projectSecond V V).comp firstTwo
  let c := (projectSecond (prodBitEncoding V V) V).comp state
  let nextCoordinate (i : Fin 3) :
      Program (CapState ℤ × Unit) ℤ P intBitEncoding := by
    let ai := (integerVectorGet 3 i).comp a
    let bi := (integerVectorGet 3 i).comp b
    let ci := (integerVectorGet 3 i).comp c
    let mul235 := integerMultiplication.comp
      ((constant P intBitEncoding 235).fanout ci)
    let mul8156 := integerMultiplication.comp
      ((constant P intBitEncoding 8156).fanout bi)
    let mul70772 := integerMultiplication.comp
      ((constant P intBitEncoding 70772).fanout ai)
    exact integerAddition.comp
      ((integerSubtraction.comp
        (mul235.fanout mul8156)).fanout mul70772)
  let next := vectorFixedIntegerPrograms P 3 nextCoordinate
  exact ((b.fanout c).fanout next).transport
    (fun input => xzzCapTripleIntegerStep input.1)
    (by rintro ⟨s, entry⟩;
        apply Prod.ext
        · apply Prod.ext <;> rfl
        · funext i
          simp [next, nextCoordinate, a, b, c, firstTwo,
            state, xzzCapTripleIntegerStep])

/-- `xzzCapTripleIntegerStepProgram` computes `xzzCapTripleIntegerStep`. -/
@[simp] theorem xzzCapTripleIntegerStepProgram_run
    (state : CapState ℤ) (entry : Unit) :
    xzzCapTripleIntegerStepProgram.run (state, entry) =
      xzzCapTripleIntegerStep state := rfl

/-- Source-paid integer cap-state fold. -/
noncomputable def xzzCapTripleIntegerFoldProgram :
    Program (CapState ℤ × List Unit) (CapState ℤ)
      (inputEncoding capStateEncoding unitBitEncoding)
      capStateEncoding :=
  threadedListFold capStateEncoding unitBitEncoding
    xzzCapTripleIntegerStepProgram 2000 1
    xzzCapTripleIntegerStep_prefixBound

/-- The integer fold iterates the recurrence once per marker. -/
@[simp] theorem xzzCapTripleIntegerFoldProgram_run
    (initial : CapState ℤ) (markers : List Unit) :
    xzzCapTripleIntegerFoldProgram.run (initial, markers) =
      xzzCapTripleIntegerStep^[markers.length] initial := by
  change stateAfter
    (fun pair : CapState ℤ × Unit =>
      xzzCapTripleIntegerStep pair.1)
    initial markers = _
  exact capStateAfter_unit initial markers

/-- One rational cap triple is computed from the number of physically
supplied unit markers. -/
noncomputable def xzzCapTripleAtMarkersProgram :
    Program (List Unit) ((ℚ × ℚ) × ℚ)
      (listBitEncoding unitBitEncoding)
      (prodBitEncoding
        (prodBitEncoding ratBitEncoding ratBitEncoding)
        ratBitEncoding) := by
  let U := listBitEncoding unitBitEncoding
  let V := capVectorEncoding
  let folded := xzzCapTripleIntegerFoldProgram.comp
    ((constant U capStateEncoding
      xzzCapTripleInitialState).fanout (Program.identity U))
  let middle := (projectSecond V V).comp
    ((projectFirst (prodBitEncoding V V) V).comp folded)
  let coordinate (i : Fin 3) :=
    integerToRational.comp ((integerVectorGet 3 i).comp middle)
  exact ((coordinate 0).fanout (coordinate 1)).fanout
    (coordinate 2)

/-- The cap triple at a marker list is the triple of capped transfers. -/
@[simp] theorem xzzCapTripleAtMarkersProgram_run
    (markers : List Unit) :
    xzzCapTripleAtMarkersProgram.run markers =
      ((xzzCappedTransfer (markers.length + 1) 0,
        xzzCappedTransfer (markers.length + 1) 1),
        xzzCappedTransfer (markers.length + 1) 2) := by
  have h0 := xzzCapTripleIntegerState_middle markers.length 0
  have h1 := xzzCapTripleIntegerState_middle markers.length 1
  have h2 := xzzCapTripleIntegerState_middle markers.length 2
  simp only [xzzCapTripleIntegerState] at h0 h1 h2
  simp [xzzCapTripleAtMarkersProgram,
    xzzCapTripleIntegerFoldProgram_run, h0, h1, h2]

end SymPlGH.Bridge
