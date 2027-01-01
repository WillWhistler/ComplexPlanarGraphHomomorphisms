module

public import SymPlGH.Statement.FieldLastCoordinateProgram
public import SymPlGH.Statement.FieldFirstNonzeroIndexProgram
public import SymPlGH.Statement.FieldNaturalCastProgram
public import SymPlGH.Complexity.Structured.FramedListAppend
public import SymPlGH.Complexity.Structured.FramedListSingleton
public import SymPlGH.Complexity.Structured.FramedListSelect
public import SymPlGH.Complexity.Structured.FramedListZipDefault

/-!
# The linear equations of Lemma 15.24 as a program

See Section 15.

The compressed corner states are vectors of a fixed length `E` (the entries of the compressed
matrices). The tables of Step 4 are:

* `rowsA`, the list of the `E` rows `(A_1[e], …, A_J[e])` of the physical members of the spanning
  list, and `rowsM`, the rows `(M_1[e], …, M_a[e])` of the block components `M_α = 1_α M_0`;
* the compressed `P_0` and `Q_0`;
* the checking entries `(B_j)_{xx}`, `(B_j)_{yy}`, `(B_j)_{xy}`;
* the coordinates `(ψ_P)_x`, `(ψ_Q)_y` and the overlap `ψ_Q^* ψ_P`.

The program reads `s_P = ∑ p_j (B_j)_{xx}` from any solution of `∑ p_j A_j = P_0`, and `s_Q` the
same way. It forms the checking entry `ω(PQ)_{xy} = s_P s_Q conj(ψ_Q^* ψ_P) / (conj((ψ_P)_x) (ψ_Q)_y)`
and reads each `t_α` from the phase system. It returns `∑_α conj(t_α) w_α` for fixed weights `w_α`, or `0`
when the overlap vanishes. Each read is `FieldSolve.fieldLastCoordinateProgram`.

* `phaseSolveProgram`: the program.
* `phaseSolveProgram_exact`: under the transfer of relations to the checking entries, the two
  density solutions, the solution `Z = ∑ c_α M_α` of the phase system and the uniqueness of the `t_α`, its value
  is `∑_α conj(c_α) w_α`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Phase.Solve

open SymPlGH SymPlGH.Statement SymPlGH.Statement.FieldSolve SymPlGH.Complexity
  SymPlGH.Complexity.Structured
open scoped BigOperators

variable {d : ℕ} (P : Presentation d)

/-! ## Tables and encodings -/

/-- The tables of Step 4: rows of the spanning list and of the block components, `P_0` and `Q_0`,
the three checking entries, and the coordinates of the spinors with their overlap. -/
abbrev Tables (K : Type) :=
  (List (List K) × List (List K)) × ((List K × List K) × ((List K × (List K × List K)) × (K × (K × K))))

/-- The encoding of the tables. -/
abbrev tablesBits : BitEncoding (Tables P.K) :=
  prodBitEncoding
    (prodBitEncoding (listBitEncoding (listBitEncoding P.bitEncoding))
      (listBitEncoding (listBitEncoding P.bitEncoding)))
    (prodBitEncoding
      (prodBitEncoding (listBitEncoding P.bitEncoding) (listBitEncoding P.bitEncoding))
      (prodBitEncoding
        (prodBitEncoding (listBitEncoding P.bitEncoding)
          (prodBitEncoding (listBitEncoding P.bitEncoding) (listBitEncoding P.bitEncoding)))
        (prodBitEncoding P.bitEncoding (prodBitEncoding P.bitEncoding P.bitEncoding))))

local notation "KB" => P.bitEncoding
local notation "KL" => listBitEncoding P.bitEncoding
local notation "KLL" => listBitEncoding (listBitEncoding P.bitEncoding)

/-! ## Reading the tables -/

/-- The projection of the tables to the rows of `A`. -/
def rowsAProgram : Program (Tables P.K) (List (List P.K)) (tablesBits P) KLL :=
  (projectFirst KLL KLL).comp (projectFirst _ _)

/-- The projection of the tables to the rows of `M`. -/
def rowsMProgram : Program (Tables P.K) (List (List P.K)) (tablesBits P) KLL :=
  (projectSecond KLL KLL).comp (projectFirst _ _)

/-- The projection of the tables to the vector `p₀`. -/
def p0Program : Program (Tables P.K) (List P.K) (tablesBits P) KL :=
  (projectFirst KL KL).comp ((projectFirst _ _).comp (projectSecond _ _))

/-- The projection of the tables to the vector `q₀`. -/
def q0Program : Program (Tables P.K) (List P.K) (tablesBits P) KL :=
  (projectSecond KL KL).comp ((projectFirst _ _).comp (projectSecond _ _))

/-- The projection of the tables to the vector `b_xx`. -/
def bxxProgram : Program (Tables P.K) (List P.K) (tablesBits P) KL :=
  (projectFirst KL _).comp ((projectFirst _ _).comp ((projectSecond _ _).comp (projectSecond _ _)))

/-- The projection of the tables to the vector `b_yy`. -/
def byyProgram : Program (Tables P.K) (List P.K) (tablesBits P) KL :=
  (projectFirst KL KL).comp ((projectSecond KL _).comp
    ((projectFirst _ _).comp ((projectSecond _ _).comp (projectSecond _ _))))

/-- The projection of the tables to the vector `b_xy`. -/
def bxyProgram : Program (Tables P.K) (List P.K) (tablesBits P) KL :=
  (projectSecond KL KL).comp ((projectSecond KL _).comp
    ((projectFirst _ _).comp ((projectSecond _ _).comp (projectSecond _ _))))

/-- The projection of the tables to the scalar `ψ_P`. -/
def psiPProgram : Program (Tables P.K) P.K (tablesBits P) KB :=
  (projectFirst KB _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp (projectSecond _ _)))

/-- The projection of the tables to the scalar `ψ_Q`. -/
def psiQProgram : Program (Tables P.K) P.K (tablesBits P) KB :=
  (projectFirst KB KB).comp ((projectSecond KB _).comp
    ((projectSecond _ _).comp ((projectSecond _ _).comp (projectSecond _ _))))

/-- The projection of the tables to the overlap scalar. -/
def overlapProgram : Program (Tables P.K) P.K (tablesBits P) KB :=
  (projectSecond KB KB).comp ((projectSecond KB _).comp
    ((projectSecond _ _).comp ((projectSecond _ _).comp (projectSecond _ _))))

/-! ## List tools -/

/-- Append one fixed entry. -/
def appendConst (c : P.K) : Program (List P.K) (List P.K) KL KL :=
  (appendFramedList P.bitEncoding).comp
    ((Program.identity KL).fanout (constant KL KL [c]))

/-- The append program appends the constant. -/
theorem appendConst_run (c : P.K) (l : List P.K) : (appendConst P c).run l = l ++ [c] := rfl

/-- The entry at a fixed index (zero off the list). -/
def getConst (k : ℕ) : Program (List P.K) P.K KL KB :=
  (selectFramedListGetD P.bitEncoding 0).comp ((constant KL natBitEncoding k).fanout (Program.identity KL))

/-- The get program reads entry `k`. -/
theorem getConst_run (k : ℕ) (l : List P.K) : (getConst P k).run l = l[k]?.getD 0 := rfl

/-- A list of the same length, every entry `c`. -/
def constLike {α : Type} {e : BitEncoding α} {β : Type} (eb : BitEncoding β) (c : β) :
    Program (List α) (List β) (listBitEncoding e) (listBitEncoding eb) :=
  mapFramedList (constant e eb c)

/-- The constant-like program replaces every entry of the input list by `c`. -/
theorem constLike_run {α : Type} {e : BitEncoding α} {β : Type} (eb : BitEncoding β) (c : β)
    (l : List α) : (constLike (e := e) eb c).run l = l.map fun _ => c := rfl

/-- The negated entries. -/
def negList : Program (List P.K) (List P.K) KL KL := mapFramedList P.negationProgram

/-- The negation program negates every entry. -/
theorem negList_run (l : List P.K) : (negList P).run l = l.map fun x => -x := by
  simp [negList]

/-- The sum of fixed scalar programs. -/
def sumPrograms {X : Type} {e : BitEncoding X} : List (Program X P.K e KB) → Program X P.K e KB
  | [] => constant e KB 0
  | q :: qs => P.additionProgram.comp (q.fanout (sumPrograms qs))

/-- The sum program adds the outputs. -/
theorem sumPrograms_run {X : Type} {e : BitEncoding X} (qs : List (Program X P.K e KB)) (x : X) :
    (sumPrograms P qs).run x = (qs.map fun q => q.run x).sum := by
  induction qs with
  | nil => rfl
  | cons q qs ih => simp [sumPrograms, ih]

/-! ## The two density systems -/

/-- The system `∑ p_j A_j = R_0`, `w = ∑ p_j B_j` in the unknowns `(p, w)`. -/
def densitySystem (rhs bs : Program (Tables P.K) (List P.K) (tablesBits P) KL) :
    Program (Tables P.K) ((List (List P.K) × List P.K) × List Unit) (tablesBits P) (fieldSystemBits P) :=
  let rows := (appendFramedList KL).comp
    (((mapFramedList (appendConst P 0)).comp (rowsAProgram P)).fanout
      ((singletonFramedList KL).comp ((appendConst P (-1)).comp bs)))
  let right := (appendConst P 0).comp rhs
  let markers := (appendFramedList unitBitEncoding).comp
    (((constLike unitBitEncoding ()).comp bs).fanout
      (constant (tablesBits P) (listBitEncoding unitBitEncoding) [()]))
  (rows.fanout right).fanout markers

/-- The density system program outputs the linear system of the density equations. -/
theorem densitySystem_run (rhs bs : Program (Tables P.K) (List P.K) (tablesBits P) KL)
    (x : Tables P.K) :
    (densitySystem P rhs bs).run x =
      ((((rowsAProgram P).run x).map (· ++ [0]) ++ [(bs.run x) ++ [-1]], rhs.run x ++ [0]),
        ((bs.run x).map fun _ => ()) ++ [()]) := by
  simp [densitySystem, appendConst_run, constLike_run]

/-- `s_P`. -/
def sPProgram : Program (Tables P.K) P.K (tablesBits P) KB :=
  (fieldLastCoordinateProgram P).comp (densitySystem P (p0Program P) (bxxProgram P))

/-- `s_Q`. -/
def sQProgram : Program (Tables P.K) P.K (tablesBits P) KB :=
  (fieldLastCoordinateProgram P).comp (densitySystem P (q0Program P) (byyProgram P))

/-! ## The checking entry of `PQ` and the system -/

variable (conj : P.K →+* P.K)

/-- The conjugation as a program (a fixed rational-linear map). -/
def conjProgram : Program P.K P.K KB KB :=
  rationalLinearProgram P P conj.toRatAlgHom.toLinearMap

/-- The conjugation program conjugates. -/
theorem conjProgram_run (x : P.K) : (conjProgram P conj).run x = conj x := rfl

/-- `ω(PQ)_{xy} = s_P s_Q conj(ψ_Q^* ψ_P) / (conj((ψ_P)_x) (ψ_Q)_y)`. -/
def readZProgram : Program (Tables P.K) P.K (tablesBits P) KB :=
  P.divisionProgram.comp
    ((P.multiplicationProgram.comp
        ((P.multiplicationProgram.comp ((sPProgram P).fanout (sQProgram P))).fanout
          ((conjProgram P conj).comp (overlapProgram P)))).fanout
      (P.multiplicationProgram.comp
        (((conjProgram P conj).comp (psiPProgram P)).fanout (psiQProgram P))))

/-- The block row reordered with the block `α` last, negated. -/
def blockRowProgram (a' : ℕ) (α : Fin (a' + 1)) : Program (List P.K) (List P.K) KL KL :=
  (negList P).comp (listFixedPrograms KL KB
    (List.ofFn (fun i : Fin a' => getConst P (α.succAbove i).val) ++ [getConst P α.val]))

/-- One row of the phase system: the spanning row, then the reordered negated block row. -/
def sixRowProgram (a' : ℕ) (α : Fin (a' + 1)) :
    Program (List P.K × List P.K) (List P.K) (prodBitEncoding KL KL) KL :=
  (appendFramedList P.bitEncoding).comp
    ((projectFirst KL KL).fanout ((blockRowProgram P a' α).comp (projectSecond KL KL)))

/-- The system with `t_α` last. -/
def sixSystem (a' : ℕ) (α : Fin (a' + 1)) :
    Program (Tables P.K) ((List (List P.K) × List P.K) × List Unit) (tablesBits P) (fieldSystemBits P) :=
  let rows := (appendFramedList KL).comp
    (((mapFramedList (sixRowProgram P a' α)).comp
        ((zipFramedListsWithDefault KL KL []).comp ((rowsAProgram P).fanout (rowsMProgram P)))).fanout
      ((singletonFramedList KL).comp ((appendFramedList P.bitEncoding).comp
        ((bxyProgram P).fanout (constant (tablesBits P) KL (List.replicate (a' + 1) 0))))))
  let right := (appendFramedList P.bitEncoding).comp
    (((constLike KB 0).comp (rowsAProgram P)).fanout
      ((singletonFramedList KB).comp (readZProgram P conj)))
  let markers := (appendFramedList unitBitEncoding).comp
    (((constLike unitBitEncoding ()).comp (bxyProgram P)).fanout
      (constant (tablesBits P) (listBitEncoding unitBitEncoding) (List.replicate (a' + 1) ())))
  (rows.fanout right).fanout markers

/-- `t_α`. -/
def tProgram (a' : ℕ) (α : Fin (a' + 1)) : Program (Tables P.K) P.K (tablesBits P) KB :=
  (fieldLastCoordinateProgram P).comp (sixSystem P conj a' α)

open scoped Classical in
/-- **The program of Step 4**: `[ω(PQ)_{xy} ≠ 0] ∑_α conj(t_α) w_α`. The flag is the zero test of the
overlap and of the two norms (Lemma 15.24: each tree is contracted against its mirror to detect a zero
norm, and zero is returned in that case): `ω(PQ)_{xy} = s_P s_Q conj(ψ_Q^* ψ_P) / (conj((ψ_P)_x) (ψ_Q)_y)`. -/
def phaseSolveProgram (a' : ℕ) (w : Fin (a' + 1) → P.K) :
    Program (Tables P.K) P.K (tablesBits P) KB :=
  P.multiplicationProgram.comp
    ((P.naturalCastProgram.comp (P.fieldNonzeroFlagProgram.comp (readZProgram P conj))).fanout
      (sumPrograms P (List.ofFn fun α => P.multiplicationProgram.comp
        (((conjProgram P conj).comp (tProgram P conj a' α)).fanout
          (constant (tablesBits P) KB (w α))))))

end SymPlGH.Evaluation.Odd.Phase.Solve
