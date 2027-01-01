module

public import SymPlGH.Evaluation.Odd.Record.KeyMembers
public import SymPlGH.Evaluation.Odd.Record.JoinFoldX
public import SymPlGH.Evaluation.Odd.Record.Tree.TreePrintStepProgram
public import SymPlGH.Complexity.Structured.FramedListCartesian
public import SymPlGH.Complexity.Structured.FramedListPrefixRange
public import SymPlGH.Complexity.Structured.NaturalMultiplication

/-!
# The schemes and the test codes of a join as programs

Lemma 15.24 and Theorem 15.20 (polynomially many keys, each scheme printed from the lengths of the halves).

The schemes of a join depend only on the lengths `nl`, `nr` of its halves (`schOf`), and its test codes on the pieces
and class codes of its positions (`testCodesOf`). Both are printed from the extra components of the two children of
the fold, the lists `e₁`, `e₂` of `(piece, class code)` of their positions (`schProgram`, `testCodesProgram`):
the positions run over `range (nl + nr + 1)` (the cartesian cube of `framedRangeSucc` of the concatenation), the other
digits of each block over a fixed list, and every term is arithmetic on the digits.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured
open RecordDatum JoinProg
open scoped BigOperators

/-! ## Boxes of digits as cartesian products -/

/-- A box list is the box list of the points mapped by its function. -/
theorem boxList_eq_map {α : Type} : ∀ (Rs : List ℕ) (F : List ℕ → α), boxList Rs F = (boxList Rs id).map F
  | [], _ => rfl
  | r :: Rs, F => by
    simp only [boxList, List.map_flatMap, id]
    congr 1
    funext x
    rw [boxList_eq_map Rs (fun xs => F (x :: xs)), boxList_eq_map Rs (fun xs => x :: xs), List.map_map]
    rfl

/-- The box list over `Rs₁ ++ Rs₂` lists the values at the concatenations of points of the two boxes, in lexicographic
order. -/
theorem boxList_append {α : Type} : ∀ (Rs₁ Rs₂ : List ℕ) (F : List ℕ → α),
    boxList (Rs₁ ++ Rs₂) F = (boxList Rs₁ id).flatMap fun xs => (boxList Rs₂ id).map fun ys => F (xs ++ ys)
  | [], Rs₂, F => by
    simp only [List.nil_append, boxList, List.flatMap_cons, List.flatMap_nil, List.append_nil, id]
    exact boxList_eq_map Rs₂ F
  | r :: Rs₁, Rs₂, F => by
    simp only [List.cons_append, boxList, List.flatMap_assoc, id]
    congr 1
    funext x
    rw [boxList_append Rs₁ Rs₂ (fun xs => F (x :: xs)), boxList_eq_map Rs₁ (fun xs => x :: xs), List.flatMap_map]
    rfl

/-- The points of the box `[q, …, q]` of dimension `d` are the `d`-fold Cartesian power of `0, …, q - 1`. -/
theorem boxList_replicate_power (q : ℕ) :
    ∀ d : ℕ, boxList (List.replicate d q) id = (fixedCartesianPowerFramedList natBitEncoding d).run (List.range q)
  | 0 => rfl
  | d + 1 => by
    rw [fixedCartesianPowerFramedList_run_succ, ← boxList_replicate_power q d, List.replicate_succ',
      boxList_append]
    congr 1
    funext xs
    simp only [boxList, List.map_flatMap, List.map_cons, List.map_nil, id]
    exact List.map_eq_flatMap.symm

/-- The range terms are the box list over `[M, |Reg|, |Reg|]` of the terms at its points. -/
theorem rangeTerms_eq_map {L : ExactFieldPresentation} (R : RecordDatum L) (M : ℕ) (i₁ : ℕ → ℕ)
    (i₂ : ℕ → ℕ → ℕ → ℕ) :
    VerificationData.rangeTerms R M i₁ i₂ = (boxList [M, Fintype.card R.Reg, Fintype.card R.Reg] id).map fun ms =>
      (i₁ (ms.getD 0 0), ms.getD 1 0, ms.getD 2 0, i₂ (ms.getD 0 0) (ms.getD 1 0) (ms.getD 2 0)) := by
  simp only [VerificationData.rangeTerms, boxList, List.map_flatMap, List.map_cons, List.map_nil, id,
    List.getD_cons_zero, List.getD_cons_succ]
  congr 1
  funext m
  congr 1
  funext s
  exact List.map_eq_flatMap

/-- Flattening the singletons of the entries satisfying `b` is filtering by `b` and mapping. -/
theorem flatten_map_ite_bool {α β : Type} (l : List α) (b : α → Bool) (f : α → β) :
    (l.map fun x => if b x = true then [f x] else []).flatten = (l.filter b).map f := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    by_cases hx : b x = true
    · simp [hx, ih]
    · simp [hx, ih]

/-- Flattening the singletons of the entries failing `b` is filtering by `!b` and mapping. -/
theorem flatten_map_ite_bool' {α β : Type} (l : List α) (b : α → Bool) (f : α → β) :
    (l.map fun x => if b x = true then [] else [f x]).flatten = (l.filter fun x => !b x).map f := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    by_cases hx : b x = true
    · simp [hx, ih]
    · simp [hx, ih]

/-! ## Arithmetic and list programs -/

local notation "NB" => natBitEncoding
local notation "NL" => listBitEncoding natBitEncoding
local notation "BB" => boolBitEncoding

namespace KeyProg

variable {I : Type} {IE : BitEncoding I}

/-- A fixed natural. -/
abbrev kConst (n : ℕ) : Program I ℕ IE NB := constant IE NB n

/-- The sum. -/
def kAdd (x y : Program I ℕ IE NB) : Program I ℕ IE NB := add.comp (x.fanout y)

/-- The product. -/
def kMul (x y : Program I ℕ IE NB) : Program I ℕ IE NB := multiplication.comp (x.fanout y)

/-- The truncated difference. -/
def kSub (x y : Program I ℕ IE NB) : Program I ℕ IE NB := subtract.comp (x.fanout y)

/-- The quotient. -/
def kDiv (x y : Program I ℕ IE NB) : Program I ℕ IE NB :=
  (projectFirst NB NB).comp (naturalDivMod.comp (x.fanout y))

/-- The remainder. -/
def kMod (x y : Program I ℕ IE NB) : Program I ℕ IE NB :=
  (projectSecond NB NB).comp (naturalDivMod.comp (x.fanout y))

/-- The comparison `x < y`. -/
def kLt (x y : Program I ℕ IE NB) : Program I Bool IE BB := lessThan.comp (x.fanout y)

/-- The equality `x = y`. -/
def kEq (x y : Program I ℕ IE NB) : Program I Bool IE BB := equal.comp (x.fanout y)

/-- The conjunction. -/
def kAnd (x y : Program I Bool IE BB) : Program I Bool IE BB := andBoolProgram.comp (x.fanout y)

/-- The disjunction. -/
def kOr (x y : Program I Bool IE BB) : Program I Bool IE BB := orBoolProgram.comp (x.fanout y)

/-- The selection by a condition. -/
def kIf {α : Type} (E : BitEncoding α) (b : Program I Bool IE BB) (x y : Program I α IE E) : Program I α IE E :=
  (selectByBool E).comp (b.fanout (x.fanout y))

/-- The digit `i` of a list of naturals, `0` beyond its end. -/
def kDigit (xs : Program I (List ℕ) IE NL) (i : ℕ) : Program I ℕ IE NB := (getAt NB 0).comp ((kConst i).fanout xs)

/-- The entry of a list at a computed index, `0` beyond its end. -/
def kAt (xs : Program I (List ℕ) IE NL) (i : Program I ℕ IE NB) : Program I ℕ IE NB := (getAt NB 0).comp (i.fanout xs)

/-- The program `kAt` reads the list at the index, with default `0`. -/
@[simp] theorem kAt_run (xs : Program I (List ℕ) IE NL) (i : Program I ℕ IE NB) (v : I) :
    (kAt xs i).run v = (xs.run v).getD (i.run v) 0 := by
  simp [kAt, List.getD_eq_getElem?_getD]

/-- The list `[a, b, c]`. -/
def kList3 (a b c : Program I ℕ IE NB) : Program I (List ℕ) IE NL :=
  (consFramedList NB).comp (a.fanout ((consFramedList NB).comp (b.fanout ((singletonFramedList NB).comp c))))

/-- The program `kAdd` adds its two inputs. -/
@[simp] theorem kAdd_run (x y : Program I ℕ IE NB) (v : I) : (kAdd x y).run v = x.run v + y.run v := by
  simp [kAdd]

/-- The program `kMul` multiplies its two inputs. -/
@[simp] theorem kMul_run (x y : Program I ℕ IE NB) (v : I) : (kMul x y).run v = x.run v * y.run v := by
  simp [kMul]

/-- The program `kSub` subtracts its inputs, truncated at zero. -/
@[simp] theorem kSub_run (x y : Program I ℕ IE NB) (v : I) : (kSub x y).run v = x.run v - y.run v := by
  simp [kSub]

/-- The program `kDiv` divides its inputs. -/
@[simp] theorem kDiv_run (x y : Program I ℕ IE NB) (v : I) : (kDiv x y).run v = x.run v / y.run v := by
  simp [kDiv]

/-- The program `kMod` takes the remainder of its inputs. -/
@[simp] theorem kMod_run (x y : Program I ℕ IE NB) (v : I) : (kMod x y).run v = x.run v % y.run v := by
  simp [kMod]

/-- The program `kLt` decides strict order of its inputs. -/
@[simp] theorem kLt_run (x y : Program I ℕ IE NB) (v : I) : (kLt x y).run v = Nat.blt (x.run v) (y.run v) := by
  simp only [kLt, Program.comp_run, Program.fanout_run, lessThan_run]
  rw [Bool.eq_iff_iff, decide_eq_true_iff, Nat.blt_eq]

/-- The program `kEq` decides equality of its inputs. -/
@[simp] theorem kEq_run (x y : Program I ℕ IE NB) (v : I) : (kEq x y).run v = Nat.beq (x.run v) (y.run v) := by
  simp only [kEq, Program.comp_run, Program.fanout_run, equal_run]
  rw [Bool.eq_iff_iff, decide_eq_true_iff, Nat.beq_eq]

/-- The program `kAnd` is the conjunction of its inputs. -/
@[simp] theorem kAnd_run (x y : Program I Bool IE BB) (v : I) : (kAnd x y).run v = (x.run v && y.run v) := by
  simp [kAnd]

/-- The program `kOr` is the disjunction of its inputs. -/
@[simp] theorem kOr_run (x y : Program I Bool IE BB) (v : I) : (kOr x y).run v = (x.run v || y.run v) := by
  simp [kOr]

/-- Filtering by `Nat.blt x n` is filtering by `x < n`. -/
theorem filter_blt (l : List ℕ) (n : ℕ) : l.filter (fun x => Nat.blt x n) = l.filter (· < n) :=
  List.filter_congr fun x _ => by rw [Bool.eq_iff_iff, decide_eq_true_iff, Nat.blt_eq]

/-- Filtering by the negation of `Nat.blt x n` is filtering by `n ≤ x`. -/
theorem filter_not_blt (l : List ℕ) (n : ℕ) : l.filter (fun x => !Nat.blt x n) = l.filter (n ≤ ·) :=
  List.filter_congr fun x _ => by
    by_cases h : x < n
    · rw [Nat.blt_eq.mpr h, decide_eq_false (Nat.not_le.mpr h)]
      rfl
    · rw [Bool.eq_false_iff.mpr (fun h' => h (Nat.blt_eq.mp h')), decide_eq_true (Nat.le_of_not_lt h)]
      rfl

/-- The program `kIf` selects between its branches by its condition. -/
@[simp] theorem kIf_run {α : Type} (E : BitEncoding α) (b : Program I Bool IE BB) (x y : Program I α IE E) (v : I) :
    (kIf E b x y).run v = if b.run v then x.run v else y.run v := by
  simp [kIf]

/-- The program `kDigit` reads a fixed digit of the list, with default `0`. -/
@[simp] theorem kDigit_run (xs : Program I (List ℕ) IE NL) (i : ℕ) (v : I) :
    (kDigit xs i).run v = (xs.run v).getD i 0 := by
  simp [kDigit, List.getD_eq_getElem?_getD]

/-- The program `kList3` lists its three inputs. -/
@[simp] theorem kList3_run (a b c : Program I ℕ IE NB) (v : I) : (kList3 a b c).run v = [a.run v, b.run v, c.run v] := by
  simp [kList3, singletonFramedList_run]

/-- The first `k` entries of a list. -/
def kTake (k : Program I ℕ IE NB) (l : Program I (List ℕ) IE NL) : Program I (List ℕ) IE NL :=
  (takeFramedList NB).comp (k.fanout l)

/-- The length of a list. -/
def kLength (l : Program I (List ℕ) IE NL) : Program I ℕ IE NB := (lengthFramedList NB).comp l

/-- The program `kTake` takes an initial segment of the list. -/
@[simp] theorem kTake_run (k : Program I ℕ IE NB) (l : Program I (List ℕ) IE NL) (v : I) :
    (kTake k l).run v = (l.run v).take (k.run v) := by
  simp [kTake]

/-- The program `kLength` computes the length of the list. -/
@[simp] theorem kLength_run (l : Program I (List ℕ) IE NL) (v : I) : (kLength l).run v = (l.run v).length := by
  simp [kLength]

/-- **The entries of a list below a bound**, `l.filter (· < n)`. -/
def kFilterLt (l : Program I (List ℕ) IE NL) (n : Program I ℕ IE NB) : Program I (List ℕ) IE NL :=
  (flattenFramedList NB).comp (mapOver l (kIf NL (kLt (projectFirst NB IE) (n.comp (projectSecond NB IE)))
    ((singletonFramedList NB).comp (projectFirst NB IE)) (constant _ NL [])))

/-- **The entries of a list from a bound on, shifted by the bound**, `(l.filter (n ≤ ·)).map (· - n)`. -/
def kFilterGeSub (l : Program I (List ℕ) IE NL) (n : Program I ℕ IE NB) : Program I (List ℕ) IE NL :=
  (flattenFramedList NB).comp (mapOver l (kIf NL (kLt (projectFirst NB IE) (n.comp (projectSecond NB IE)))
    (constant _ NL []) ((singletonFramedList NB).comp (kSub (projectFirst NB IE) (n.comp (projectSecond NB IE))))))

/-- The program `kFilterLt` keeps the entries below the bound. -/
@[simp] theorem kFilterLt_run (l : Program I (List ℕ) IE NL) (n : Program I ℕ IE NB) (v : I) :
    (kFilterLt l n).run v = (l.run v).filter fun x => Nat.blt x (n.run v) := by
  simp only [kFilterLt, Program.comp_run, mapOver_run, kIf_run, kLt_run, projectFirst_run, projectSecond_run,
    singletonFramedList_run, constant_run, flattenFramedList_run]
  exact (flatten_map_ite_bool (l.run v) (fun x => Nat.blt x (n.run v)) id).trans (List.map_id _)

/-- The program `kFilterGeSub` keeps the entries at least the bound and subtracts the bound from them. -/
@[simp] theorem kFilterGeSub_run (l : Program I (List ℕ) IE NL) (n : Program I ℕ IE NB) (v : I) :
    (kFilterGeSub l n).run v = ((l.run v).filter fun x => !Nat.blt x (n.run v)).map (· - n.run v) := by
  simp only [kFilterGeSub, Program.comp_run, mapOver_run, kIf_run, kLt_run, projectFirst_run, projectSecond_run,
    singletonFramedList_run, constant_run, flattenFramedList_run, kSub_run]
  exact flatten_map_ite_bool' (l.run v) (fun x => Nat.blt x (n.run v)) (· - n.run v)

end KeyProg

/-! ## The numbers of the codes as programs -/

namespace VerificationData

open KeyProg

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {V : VerificationData R laws}

section Idx

variable {I : Type} {IE : BitEncoding I}

variable (V) in
/-- **The number of a carried three-cycle state** at a node of `n` positions, its selection given by the list of
selected positions. -/
def kIdxTL (n : Program I ℕ IE NB) (Ls : Program I (List ℕ) IE NL) (o a m : Program I ℕ IE NB) :
    Program I ℕ IE NB :=
  let q := kAdd n (kConst 1)
  let h := kAdd (kMul (kAdd (kMul (kAdd (kMul (kAdd (kMul (kAdd (kMul (kAdd (kMul
    (kDigit Ls 0) q) (kDigit Ls 1)) q) (kDigit Ls 2)) (kConst 4)) ((lengthFramedList NB).comp Ls)) (kConst 2)) o)
    (kConst V.pieces)) a) (kConst V.winBound)) m
  kAdd (kConst (1 + Fintype.card R.Reg * Fintype.card R.Reg))
    (kAdd (kMul (kMul q (kMul q q)) (kConst (2 * V.pieces))) h)

variable (V) in
/-- **The number of a routing** at a node of `n` positions, its selection given by the list of selected positions. -/
def kIdxRM (n g b : Program I ℕ IE NB) (Ls : Program I (List ℕ) IE NL) (w a mi mo : Program I ℕ IE NB) :
    Program I ℕ IE NB :=
  let q := kAdd n (kConst 1)
  let h := kAdd (kMul (kAdd (kMul (kAdd (kMul (kAdd (kMul (kAdd (kMul (kAdd (kMul (kAdd (kMul (kAdd (kMul
    (kAdd (kMul (kDigit Ls 0) q) (kDigit Ls 1)) q) (kDigit Ls 2))
    (kConst (1 + Fintype.card R.Reg * Fintype.card R.Reg))) g) (kConst 2)) b) (kConst 4))
    ((lengthFramedList NB).comp Ls)) (kConst 4)) w) (kConst V.pieces)) a) (kConst V.winBound)) mi)
    (kConst V.winBound)) mo
  kAdd (kConst (1 + Fintype.card R.Reg * Fintype.card R.Reg))
    (kAdd (kMul (kMul q (kMul q q)) (kConst (2 * V.pieces)))
      (kAdd (kMul (kMul q (kMul q q)) (kConst (4 * (2 * (V.pieces * V.winBound))))) h))

end Idx
end VerificationData

namespace VerShared

open KeyProg
variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {V : VerShared R laws}
section Idx
variable {I : Type} {IE : BitEncoding I}

variable (V) in
/-- **The number of a three-cycle test** at a node of `n` positions. -/
def kIdxTest (n p₁ p₂ p₃ o a : Program I ℕ IE NB) : Program I ℕ IE NB :=
  let q := kAdd n (kConst 1)
  kAdd (kConst (1 + Fintype.card R.Reg * Fintype.card R.Reg))
    (kAdd (kMul (kAdd (kMul (kAdd (kMul (kAdd (kMul p₁ q) p₂) q) p₃) (kConst 2)) o) (kConst V.pieces)) a)

end Idx
end VerShared

namespace VerificationData
open VerShared (testR)

open KeyProg
variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {V : VerificationData R laws}
section Idx
variable {I : Type} {IE : BitEncoding I}

/-- The tail index program computes the tail index of its inputs. -/
theorem kIdxTL_run (n : Program I ℕ IE NB) (Ls : Program I (List ℕ) IE NL) (o a m : Program I ℕ IE NB) (v : I) :
    (V.kIdxTL n Ls o a m).run v =
      V.idxTL (n.run v) (Sel3.ofList (Ls.run v)) (o.run v) (a.run v) (m.run v) := by
  simp only [kIdxTL, kAdd_run, kMul_run, kDigit_run, Program.comp_run, lengthFramedList_run, constant_run]
  simp only [idxTL, Sel3.ofList, lineR, testR, boxIdx, List.prod_cons, List.prod_nil, List.headD_cons,
    List.tail_cons]
  ring

/-- The removal index program computes the removal index of its inputs. -/
theorem kIdxRM_run (n g b : Program I ℕ IE NB) (Ls : Program I (List ℕ) IE NL) (w a mi mo : Program I ℕ IE NB)
    (v : I) :
    (V.kIdxRM n g b Ls w a mi mo).run v =
      V.idxRM (n.run v) (g.run v) (b.run v) (Sel3.ofList (Ls.run v)) (w.run v) (a.run v) (mi.run v) (mo.run v) := by
  simp only [kIdxRM, kAdd_run, kMul_run, kDigit_run, Program.comp_run, lengthFramedList_run, constant_run]
  simp only [idxRM, Sel3.ofList, lineR, testR, tlR, boxIdx, List.prod_cons, List.prod_nil, List.headD_cons,
    List.tail_cons]
  ring

end Idx
end VerificationData

namespace VerShared

open KeyProg
variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {V : VerShared R laws}
open VerificationData (lineR)
section Idx
variable {I : Type} {IE : BitEncoding I}

/-- The test index program computes the test index of its inputs. -/
theorem kIdxTest_run (n p₁ p₂ p₃ o a : Program I ℕ IE NB) (v : I) :
    (V.kIdxTest n p₁ p₂ p₃ o a).run v =
      V.idxTest (n.run v) (p₁.run v) (p₂.run v) (p₃.run v) (o.run v) (a.run v) := by
  simp only [kIdxTest, kAdd_run, kMul_run, constant_run]
  simp only [idxTest, lineR, boxIdx, List.prod_cons, List.prod_nil, List.headD_cons, List.tail_cons]
  ring

end Idx
end VerShared

namespace VerificationData

open KeyProg
variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {V : VerificationData R laws}
section Idx
variable {I : Type} {IE : BitEncoding I}

end Idx

end VerificationData

/-! ## The schemes of the codes as programs -/

namespace VerificationData

open KeyProg

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {V : VerificationData R laws}

/-- The encoding of a term. -/
abbrev termBits : BitEncoding Term := prodBitEncoding NB (prodBitEncoding NB (prodBitEncoding NB NB))

/-- The encoding of the digits of a code with the lengths of the two halves. -/
abbrev tinBits : BitEncoding (List ℕ × (ℕ × ℕ)) := prodBitEncoding NL (prodBitEncoding NB NB)

/-- The encoding of the extra components of the key system: `(piece, class code)` of each position. -/
abbrev keyEBits : BitEncoding (List (ℕ × ℕ)) := listBitEncoding (prodBitEncoding NB NB)

section Canon

variable {I : Type} {IE : BitEncoding I}

/-- **The test of canonical selections** `(k, p₁, p₂, p₃)` below `n`. -/
def kCanon (k p₁ p₂ p₃ n : Program I ℕ IE NB) : Program I Bool IE BB :=
  kOr (kAnd (kEq k (kConst 0)) (kAnd (kEq p₁ (kConst 0)) (kAnd (kEq p₂ (kConst 0)) (kEq p₃ (kConst 0)))))
    (kOr (kAnd (kEq k (kConst 1)) (kAnd (kLt p₁ n) (kAnd (kEq p₂ (kConst 0)) (kEq p₃ (kConst 0)))))
      (kOr (kAnd (kEq k (kConst 2)) (kAnd (kLt p₁ p₂) (kAnd (kLt p₂ n) (kEq p₃ (kConst 0)))))
        (kAnd (kEq k (kConst 3)) (kAnd (kLt p₁ p₂) (kAnd (kLt p₂ p₃) (kLt p₃ n))))))

/-- The canonicity program returns `true` exactly when its inputs form a canonical selection. -/
theorem kCanon_run (k p₁ p₂ p₃ n : Program I ℕ IE NB) (v : I) :
    (kCanon k p₁ p₂ p₃ n).run v = true ↔ (Sel3.mk (k.run v) (p₁.run v) (p₂.run v) (p₃.run v)).Canon (n.run v) := by
  simp only [kCanon, kOr_run, kAnd_run, kEq_run, kLt_run, constant_run, Sel3.Canon, Bool.or_eq_true,
    Bool.and_eq_true, Nat.beq_eq, Nat.blt_eq]

end Canon

variable (V) in
/-- **The scheme of a three-cycle test as a program**, from its digits and the lengths of the halves. -/
def testTermsP : Program (List ℕ × (ℕ × ℕ)) (List Term) tinBits (listBitEncoding termBits) :=
  let xs : Program _ (List ℕ) tinBits NL := projectFirst NL (prodBitEncoding NB NB)
  let nl : Program _ ℕ tinBits NB := (projectFirst NB NB).comp (projectSecond NL (prodBitEncoding NB NB))
  let nr : Program _ ℕ tinBits NB := (projectSecond NB NB).comp (projectSecond NL (prodBitEncoding NB NB))
  let ps := kList3 (kDigit xs 0) (kDigit xs 1) (kDigit xs 2)
  let CB := prodBitEncoding tinBits (prodBitEncoding NL NL)
  let ctx : Program _ _ tinBits CB := (Program.identity tinBits).fanout ((kFilterLt ps nl).fanout (kFilterGeSub ps nl))
  let IB := prodBitEncoding NL CB
  let ms : Program _ (List ℕ) IB NL := projectFirst NL CB
  let x0 : Program _ _ IB tinBits := (projectFirst tinBits _).comp (projectSecond NL CB)
  let LL : Program _ (List ℕ) IB NL := (projectFirst NL NL).comp ((projectSecond tinBits _).comp (projectSecond NL CB))
  let LR : Program _ (List ℕ) IB NL := (projectSecond NL NL).comp ((projectSecond tinBits _).comp (projectSecond NL CB))
  let m0 := kDigit ms 0
  let W : Program _ ℕ IB NB := kConst V.winBound
  let i₁ := V.kIdxTL (nl.comp x0) LL (kDigit (xs.comp x0) 3) (kDigit (xs.comp x0) 4) (kMod m0 W)
  let g := kAdd (kAdd (kConst 1) (kMul (kDigit ms 1) (kConst (Fintype.card R.Reg)))) (kDigit ms 2)
  let i₂ := V.kIdxRM (nr.comp x0) g (kConst 0) LR (kConst 0) (kDigit (xs.comp x0) 4) (kMod m0 W)
    (kAdd (kMul (kDiv m0 W) (kConst (Fintype.card R.Reg))) (kDiv m0 W))
  let inner : Program _ Term IB termBits := i₁.fanout ((kDigit ms 1).fanout ((kDigit ms 2).fanout i₂))
  let terms := (mapOver (constant CB (listBitEncoding NL)
    (boxList [Fintype.card R.Reg * V.winBound, Fintype.card R.Reg, Fintype.card R.Reg] id)) inner).comp ctx
  let valid := kAnd (kLt (kDigit xs 0) (kDigit xs 1)) (kAnd (kLt (kDigit xs 1) (kDigit xs 2))
    (kLt (kDigit xs 2) (kAdd nl nr)))
  kIf _ valid terms (constant _ _ [])

/-- The test terms program computes the test terms `testTermsD`. -/
theorem testTermsP_run (xs : List ℕ) (nl nr : ℕ) : (V.testTermsP).run (xs, (nl, nr)) = V.testTermsD nl nr xs := by
  simp only [testTermsP, kIf_run, kAnd_run, kLt_run, kDigit_run, kAdd_run, projectFirst_run, projectSecond_run,
    Program.comp_run, Program.fanout_run, mapOver_run, constant_run, Program.identity_run, kFilterLt_run,
    kFilterGeSub_run, kList3_run, kIdxTL_run, kIdxRM_run, kMod_run, kDiv_run, kMul_run, filter_blt, filter_not_blt]
  unfold testTermsD
  rw [rangeTerms_eq_map]
  simp only [Bool.and_eq_true, Nat.blt_eq]
  by_cases hv : xs.getD 0 0 < xs.getD 1 0 ∧ xs.getD 1 0 < xs.getD 2 0 ∧ xs.getD 2 0 < nl + nr
  · rw [ite_eq_left hv, ite_eq_left hv]
    rfl
  · rw [ite_eq_right hv, ite_eq_right hv]

variable (V) in
/-- **The scheme of a carried three-cycle state as a program**, from its digits and the lengths of the halves. -/
def tlTermsP : Program (List ℕ × (ℕ × ℕ)) (List Term) tinBits (listBitEncoding termBits) :=
  let xs : Program _ (List ℕ) tinBits NL := projectFirst NL (prodBitEncoding NB NB)
  let nl : Program _ ℕ tinBits NB := (projectFirst NB NB).comp (projectSecond NL (prodBitEncoding NB NB))
  let nr : Program _ ℕ tinBits NB := (projectSecond NB NB).comp (projectSecond NL (prodBitEncoding NB NB))
  let ps := kTake (kDigit xs 3) (kList3 (kDigit xs 0) (kDigit xs 1) (kDigit xs 2))
  let CB := prodBitEncoding tinBits (prodBitEncoding NL NL)
  let ctx : Program _ _ tinBits CB := (Program.identity tinBits).fanout ((kFilterLt ps nl).fanout (kFilterGeSub ps nl))
  let IB := prodBitEncoding NL CB
  let ms : Program _ (List ℕ) IB NL := projectFirst NL CB
  let x0 : Program _ _ IB tinBits := (projectFirst tinBits _).comp (projectSecond NL CB)
  let LL : Program _ (List ℕ) IB NL := (projectFirst NL NL).comp ((projectSecond tinBits _).comp (projectSecond NL CB))
  let LR : Program _ (List ℕ) IB NL := (projectSecond NL NL).comp ((projectSecond tinBits _).comp (projectSecond NL CB))
  let d := fun i => kDigit (xs.comp x0) i
  let i₁ := V.kIdxTL (nl.comp x0) LL (d 4) (d 5) (kDigit ms 0)
  let g := kAdd (kAdd (kConst 1) (kMul (kDigit ms 1) (kConst (Fintype.card R.Reg)))) (kDigit ms 2)
  let i₂ := V.kIdxRM (nr.comp x0) g (kConst 1) LR (kSub (kConst 3) (d 3)) (d 5) (kDigit ms 0) (d 6)
  let inner : Program _ Term IB termBits := i₁.fanout ((kDigit ms 1).fanout ((kDigit ms 2).fanout i₂))
  let terms := (mapOver (constant CB (listBitEncoding NL)
    (boxList [V.winBound, Fintype.card R.Reg, Fintype.card R.Reg] id)) inner).comp ctx
  kIf _ (kCanon (kDigit xs 3) (kDigit xs 0) (kDigit xs 1) (kDigit xs 2) (kAdd nl nr)) terms (constant _ _ [])

/-- The tail terms program computes the tail terms `tlTermsD`. -/
theorem tlTermsP_run (xs : List ℕ) (nl nr : ℕ) : (V.tlTermsP).run (xs, (nl, nr)) = V.tlTermsD nl nr xs := by
  have hc := kCanon_run (I := List ℕ × (ℕ × ℕ)) (IE := tinBits) (kDigit (projectFirst NL (prodBitEncoding NB NB)) 3)
    (kDigit (projectFirst NL (prodBitEncoding NB NB)) 0) (kDigit (projectFirst NL (prodBitEncoding NB NB)) 1)
    (kDigit (projectFirst NL (prodBitEncoding NB NB)) 2)
    (kAdd ((projectFirst NB NB).comp (projectSecond NL (prodBitEncoding NB NB)))
      ((projectSecond NB NB).comp (projectSecond NL (prodBitEncoding NB NB)))) (xs, (nl, nr))
  simp only [kDigit_run, kAdd_run, projectFirst_run, projectSecond_run, Program.comp_run] at hc
  simp only [tlTermsP, kIf_run, kDigit_run, kAdd_run, projectFirst_run, projectSecond_run,
    Program.comp_run, Program.fanout_run, mapOver_run, constant_run, Program.identity_run, kFilterLt_run,
    kFilterGeSub_run, kList3_run, kTake_run, kIdxTL_run, kIdxRM_run, kSub_run, kMul_run, filter_blt, filter_not_blt]
  unfold tlTermsD
  rw [rangeTerms_eq_map]
  by_cases hv : (selD xs 3).Canon (nl + nr)
  · rw [ite_eq_left (hc.mpr hv), ite_eq_left hv]
    rfl
  · rw [ite_eq_right (fun h => hv (hc.mp h)), ite_eq_right hv]

variable (V) in
/-- **The scheme of a routing as a program**, from its digits and the lengths of the halves. -/
def rmTermsP : Program (List ℕ × (ℕ × ℕ)) (List Term) tinBits (listBitEncoding termBits) :=
  let xs : Program _ (List ℕ) tinBits NL := projectFirst NL (prodBitEncoding NB NB)
  let nl : Program _ ℕ tinBits NB := (projectFirst NB NB).comp (projectSecond NL (prodBitEncoding NB NB))
  let nr : Program _ ℕ tinBits NB := (projectSecond NB NB).comp (projectSecond NL (prodBitEncoding NB NB))
  let ps := kTake (kDigit xs 5) (kList3 (kDigit xs 0) (kDigit xs 1) (kDigit xs 2))
  let CB := prodBitEncoding tinBits (prodBitEncoding NL NL)
  let ctx : Program _ _ tinBits CB := (Program.identity tinBits).fanout ((kFilterLt ps nl).fanout (kFilterGeSub ps nl))
  let IB := prodBitEncoding NL CB
  let ms : Program _ (List ℕ) IB NL := projectFirst NL CB
  let x0 : Program _ _ IB tinBits := (projectFirst tinBits _).comp (projectSecond NL CB)
  let LL : Program _ (List ℕ) IB NL := (projectFirst NL NL).comp ((projectSecond tinBits _).comp (projectSecond NL CB))
  let LR : Program _ (List ℕ) IB NL := (projectSecond NL NL).comp ((projectSecond tinBits _).comp (projectSecond NL CB))
  let d := fun i => kDigit (xs.comp x0) i
  let i₁ := V.kIdxRM (nl.comp x0) (d 3) (kConst 1) LL (kAdd (kLength LR) (d 6)) (d 7) (d 8) (kDigit ms 0)
  let g := kAdd (kAdd (kConst 1) (kMul (kDigit ms 1) (kConst (Fintype.card R.Reg)))) (kDigit ms 2)
  let i₂ := V.kIdxRM (nr.comp x0) g (d 4) LR (d 6) (d 7) (kDigit ms 0) (d 9)
  let inner : Program _ Term IB termBits := i₁.fanout ((kDigit ms 1).fanout ((kDigit ms 2).fanout i₂))
  let terms := (mapOver (constant CB (listBitEncoding NL)
    (boxList [V.winBound, Fintype.card R.Reg, Fintype.card R.Reg] id)) inner).comp ctx
  let valid := kAnd (kCanon (kDigit xs 5) (kDigit xs 0) (kDigit xs 1) (kDigit xs 2) (kAdd nl nr))
    (kAnd (kLt (kAdd (kDigit xs 5) (kDigit xs 6)) (kConst 4)) (kOr (kLt (kConst 0) (kDigit xs 4))
      (kEq (kDigit xs 6) (kConst 0))))
  kIf _ valid terms (constant _ _ [])

/-- The removal terms program computes the removal terms `rmTermsD`. -/
theorem rmTermsP_run (xs : List ℕ) (nl nr : ℕ) : (V.rmTermsP).run (xs, (nl, nr)) = V.rmTermsD nl nr xs := by
  have hc := kCanon_run (I := List ℕ × (ℕ × ℕ)) (IE := tinBits) (kDigit (projectFirst NL (prodBitEncoding NB NB)) 5)
    (kDigit (projectFirst NL (prodBitEncoding NB NB)) 0) (kDigit (projectFirst NL (prodBitEncoding NB NB)) 1)
    (kDigit (projectFirst NL (prodBitEncoding NB NB)) 2)
    (kAdd ((projectFirst NB NB).comp (projectSecond NL (prodBitEncoding NB NB)))
      ((projectSecond NB NB).comp (projectSecond NL (prodBitEncoding NB NB)))) (xs, (nl, nr))
  simp only [kDigit_run, kAdd_run, projectFirst_run, projectSecond_run, Program.comp_run] at hc
  simp only [rmTermsP, kIf_run, kAnd_run, kOr_run, kLt_run, kEq_run, kDigit_run, kAdd_run, projectFirst_run,
    projectSecond_run, Program.comp_run, Program.fanout_run, mapOver_run, constant_run, Program.identity_run,
    kFilterLt_run, kFilterGeSub_run, kList3_run, kTake_run, kLength_run, kIdxRM_run, kMul_run, filter_blt,
    filter_not_blt]
  unfold rmTermsD
  rw [rangeTerms_eq_map]
  by_cases hv : (selD xs 5).Canon (nl + nr) ∧ (selD xs 5).k + xs.getD 6 0 ≤ 3 ∧ (xs.getD 4 0 = 0 → xs.getD 6 0 = 0)
  · have hk : (selD xs 5).k = xs.getD 5 0 := rfl
    rw [ite_eq_left hv, ite_eq_left (by
      simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.blt_eq, Nat.beq_eq]
      refine ⟨hc.mpr hv.1, by omega, ?_⟩
      by_cases hb : xs.getD 4 0 = 0
      · exact Or.inr (hv.2.2 hb)
      · exact Or.inl (Nat.pos_of_ne_zero hb))]
    rfl
  · rw [ite_eq_right hv, ite_eq_right (by
      simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.blt_eq, Nat.beq_eq]
      rintro ⟨h1, h2, h3⟩
      have hk : (selD xs 5).k = xs.getD 5 0 := rfl
      refine hv ⟨hc.mp h1, by omega, fun hb => ?_⟩
      rcases h3 with h3 | h3
      · omega
      · exact h3)]

/-! ## The blocks of codes and the schemes of a join -/

/-- **A block of codes as a program**: for every code of the box `[q, q, q] ++ Cs` (the positions with radix
`q = |e₁| + |e₂| + 1`), the value of `inner` at its digits and the extra components. -/
def blockP {β : Type} {EB : BitEncoding β} (Cs : List ℕ)
    (inner : Program (List ℕ × (List (ℕ × ℕ) × List (ℕ × ℕ))) β (prodBitEncoding NL (prodBitEncoding keyEBits keyEBits))
      EB) :
    Program (List (ℕ × ℕ) × List (ℕ × ℕ)) (List β) (prodBitEncoding keyEBits keyEBits) (listBitEncoding EB) :=
  let XB := prodBitEncoding keyEBits keyEBits
  let both := (appendFramedList (prodBitEncoding NB NB)).comp (Program.identity XB)
  let Q := (framedRangeSucc (prodBitEncoding NB NB)).comp both
  let P3 := (fixedCartesianPowerFramedList NB 3).comp Q
  let pairs := (cartesianFramedList NL NL).comp (P3.fanout (constant XB (listBitEncoding NL) (boxList Cs id)))
  let PB := prodBitEncoding (prodBitEncoding NL NL) XB
  let pc : Program _ (List ℕ × List ℕ) PB (prodBitEncoding NL NL) := projectFirst _ XB
  let dig : Program _ (List ℕ) PB NL := (appendFramedList NB).comp pc
  mapOver pairs (inner.comp (dig.fanout (projectSecond _ XB)))

/-- The block program evaluates `inner` at all points of the box with three position ranges of size `|e₁| + |e₂| + 1`
followed by `Cs`. -/
theorem blockP_run {β : Type} {EB : BitEncoding β} (Cs : List ℕ)
    (inner : Program (List ℕ × (List (ℕ × ℕ) × List (ℕ × ℕ))) β (prodBitEncoding NL (prodBitEncoding keyEBits keyEBits))
      EB) (e₁ e₂ : List (ℕ × ℕ)) :
    (blockP Cs inner).run (e₁, e₂) =
      boxList ([e₁.length + e₂.length + 1, e₁.length + e₂.length + 1, e₁.length + e₂.length + 1] ++ Cs)
        fun xs => inner.run (xs, (e₁, e₂)) := by
  simp only [blockP, mapOver_run, Program.comp_run, Program.fanout_run, cartesianFramedList_run,
    framedRangeSucc_run, appendFramedList_run, Program.identity_run, constant_run, projectFirst_run,
    projectSecond_run, List.length_append]
  rw [boxList_append, show [e₁.length + e₂.length + 1, e₁.length + e₂.length + 1, e₁.length + e₂.length + 1] =
    List.replicate 3 (e₁.length + e₂.length + 1) from rfl, boxList_replicate_power, List.map_flatMap]
  simp only [List.map_map, Function.comp_def, appendFramedList_run]

/-- The digits and the lengths of the two extra components. -/
def lensP : Program (List ℕ × (List (ℕ × ℕ) × List (ℕ × ℕ))) (List ℕ × (ℕ × ℕ))
    (prodBitEncoding NL (prodBitEncoding keyEBits keyEBits)) tinBits :=
  let XB := prodBitEncoding keyEBits keyEBits
  (projectFirst NL XB).fanout ((((lengthFramedList _).comp (projectFirst keyEBits keyEBits)).comp
    (projectSecond NL XB)).fanout (((lengthFramedList _).comp (projectSecond keyEBits keyEBits)).comp
      (projectSecond NL XB)))

/-- The program `lensP` keeps the digits and replaces the two leaf lists by their lengths. -/
@[simp] theorem lensP_run (xs : List ℕ) (e₁ e₂ : List (ℕ × ℕ)) :
    lensP.run (xs, (e₁, e₂)) = (xs, (e₁.length, e₂.length)) := by
  simp [lensP]

variable (V) in
/-- **The schemes of a join as a program** from the extra components of its children. -/
def schP : Program (List (ℕ × ℕ) × List (ℕ × ℕ)) (List (List Term)) (prodBitEncoding keyEBits keyEBits)
    (listBitEncoding (listBitEncoding termBits)) :=
  let XB := prodBitEncoding keyEBits keyEBits
  let TLL := listBitEncoding termBits
  let head := constant XB (listBitEncoding TLL) ([gramTerms R] ++ boxList (lineR R) (lineTermsD R))
  let T := blockP [2, V.pieces] ((V.testTermsP).comp lensP)
  let TL := blockP [4, 2, V.pieces, V.winBound] ((V.tlTermsP).comp lensP)
  let RM := blockP [1 + Fintype.card R.Reg * Fintype.card R.Reg, 2, 4, 4, V.pieces, V.winBound, V.winBound]
    ((V.rmTermsP).comp lensP)
  (appendFramedList TLL).comp (((appendFramedList TLL).comp (((appendFramedList TLL).comp (head.fanout T)).fanout
    TL)).fanout RM)

/-- **The schemes of a join are printed from the extra components of its children.** -/
theorem schP_run (e₁ e₂ : List (ℕ × ℕ)) : (V.schP).run (e₁, e₂) = V.schOf e₁.length e₂.length := by
  simp only [schP, Program.comp_run, Program.fanout_run, appendFramedList_run, constant_run, blockP_run,
    lensP_run, testTermsP_run, tlTermsP_run, rmTermsP_run]
  rfl

/-! ## The test codes of a join -/

/-- The pieces of a list of `(piece, class code)`. -/
def firstsProgram : Program (List (ℕ × ℕ)) (List ℕ) keyEBits NL := mapFramedList (projectFirst NB NB)

/-- The class codes of a list of `(piece, class code)`. -/
def secondsProgram : Program (List (ℕ × ℕ)) (List ℕ) keyEBits NL := mapFramedList (projectSecond NB NB)

/-- The program `firstsProgram` takes the first components. -/
@[simp] theorem firstsProgram_run (e : List (ℕ × ℕ)) : firstsProgram.run e = e.map Prod.fst := by simp [firstsProgram]

/-- The program `secondsProgram` takes the second components. -/
@[simp] theorem secondsProgram_run (e : List (ℕ × ℕ)) : secondsProgram.run e = e.map Prod.snd := by simp [secondsProgram]

end VerificationData

namespace VerShared

open KeyProg
variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {V : VerShared R laws}
open VerificationData (blockP blockP_run firstsProgram firstsProgram_run keyEBits secondsProgram secondsProgram_run)

variable (V) in
/-- **The test code of a digit list** at the concatenation of two extra components: the code of the test when its
three positions increase, have one class and the piece of the first is its piece digit. -/
def testCheckProgram : Program (List ℕ × (List (ℕ × ℕ) × List (ℕ × ℕ))) (List ℕ)
    (prodBitEncoding NL (prodBitEncoding keyEBits keyEBits)) NL :=
  let XB := prodBitEncoding keyEBits keyEBits
  let xs : Program _ (List ℕ) _ NL := projectFirst NL XB
  let both := (appendFramedList (prodBitEncoding NB NB)).comp (projectSecond NL XB)
  let ws := firstsProgram.comp both
  let cs := secondsProgram.comp both
  let n := kLength ws
  let d := fun i => kDigit xs i
  let valid := kAnd (kLt (d 0) (d 1)) (kAnd (kLt (d 1) (d 2)) (kAnd (kLt (d 2) n) (kAnd (kEq (kAt cs (d 0))
    (kAt cs (d 1))) (kAnd (kEq (kAt cs (d 1)) (kAt cs (d 2))) (kEq (kAt ws (d 0)) (d 4))))))
  kIf _ valid ((singletonFramedList NB).comp (V.kIdxTest n (d 0) (d 1) (d 2) (d 3) (d 4))) (constant _ _ [])

/-- The test check program returns the index of the test when the three positions increase, lie in the word, carry the
same colour and the first carries the given piece; otherwise it returns nothing. -/
theorem testCheckProgram_run (xs : List ℕ) (e₁ e₂ : List (ℕ × ℕ)) :
    (V.testCheckProgram).run (xs, (e₁, e₂)) =
      if xs.getD 0 0 < xs.getD 1 0 ∧ xs.getD 1 0 < xs.getD 2 0 ∧ xs.getD 2 0 < ((e₁ ++ e₂).map Prod.fst).length ∧
          ((e₁ ++ e₂).map Prod.snd).getD (xs.getD 0 0) 0 = ((e₁ ++ e₂).map Prod.snd).getD (xs.getD 1 0) 0 ∧
          ((e₁ ++ e₂).map Prod.snd).getD (xs.getD 1 0) 0 = ((e₁ ++ e₂).map Prod.snd).getD (xs.getD 2 0) 0 ∧
          ((e₁ ++ e₂).map Prod.fst).getD (xs.getD 0 0) 0 = xs.getD 4 0 then
        [V.idxTest ((e₁ ++ e₂).map Prod.fst).length (xs.getD 0 0) (xs.getD 1 0) (xs.getD 2 0) (xs.getD 3 0)
          (xs.getD 4 0)]
      else [] := by
  simp only [testCheckProgram, kIf_run, kAnd_run, kLt_run, kEq_run, kAt_run, kDigit_run, kLength_run, projectFirst_run,
    projectSecond_run, Program.comp_run, firstsProgram_run, secondsProgram_run, appendFramedList_run, singletonFramedList_run,
    constant_run, kIdxTest_run, Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq]

variable (V) in
/-- **The test codes of a join as a program** from the extra components of its children. -/
def testsProgram : Program (List (ℕ × ℕ) × List (ℕ × ℕ)) (List ℕ) (prodBitEncoding keyEBits keyEBits) NL :=
  (flattenFramedList NB).comp (blockP [2, V.pieces] V.testCheckProgram)

/-- **The test codes of a join are printed from the extra components of its children.** -/
theorem testsProgram_run (e₁ e₂ : List (ℕ × ℕ)) :
    (V.testsProgram).run (e₁, e₂) = V.testCodesOf ((e₁ ++ e₂).map Prod.fst) ((e₁ ++ e₂).map Prod.snd) := by
  simp only [testsProgram, Program.comp_run, flattenFramedList_run, blockP_run, testCheckProgram_run]
  unfold testCodesOf
  simp only [List.length_map, List.length_append]
  rfl

end VerShared

namespace VerificationData
open VerShared (testR testsProgram testsProgram_run)

open KeyProg
variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {V : VerificationData R laws}

/-! ## The schemes and test codes of all members -/

section CodeCount

variable {I : Type} {IE : BitEncoding I}

variable (V) in
/-- **The number of codes of a node** as a program of its number of positions. -/
def kCodeCount (n : Program I ℕ IE NB) : Program I ℕ IE NB :=
  let q := kAdd n (kConst 1)
  let q3 := kMul q (kMul q q)
  kAdd (kAdd (kAdd (kAdd (kConst 1) (kConst (Fintype.card R.Reg * Fintype.card R.Reg)))
    (kMul q3 (kConst (2 * V.pieces)))) (kMul q3 (kConst (4 * (2 * (V.pieces * V.winBound))))))
    (kMul q3 (kConst ((1 + Fintype.card R.Reg * Fintype.card R.Reg) * (2 * (4 * (4 * (V.pieces *
      (V.winBound * V.winBound))))))))

/-- The code count program computes the code count. -/
theorem kCodeCount_run (n : Program I ℕ IE NB) (v : I) : (V.kCodeCount n).run v = V.codeCount (n.run v) := by
  simp only [kCodeCount, kAdd_run, kMul_run, constant_run]
  simp only [codeCount, lineR, testR, tlR, rmR, List.prod_cons, List.prod_nil]
  ring

end CodeCount

/-- The encoding of the extra components of the key system with members: the code of the member read at the node and
the `(piece, class code)` of its positions. -/
abbrev keyMBits : BitEncoding (ℕ × List (ℕ × ℕ)) := prodBitEncoding NB keyEBits

/-- The positions of two extra components with members. -/
def listsProgram : Program ((ℕ × List (ℕ × ℕ)) × (ℕ × List (ℕ × ℕ))) (List (ℕ × ℕ) × List (ℕ × ℕ))
    (prodBitEncoding keyMBits keyMBits) (prodBitEncoding keyEBits keyEBits) :=
  ((projectSecond NB keyEBits).comp (projectFirst keyMBits keyMBits)).fanout
    ((projectSecond NB keyEBits).comp (projectSecond keyMBits keyMBits))

/-- The program `listsProgram` drops the member indices and keeps the two leaf lists. -/
@[simp] theorem listsProgram_run (m₁ m₂ : ℕ) (l₁ l₂ : List (ℕ × ℕ)) : listsProgram.run ((m₁, l₁), (m₂, l₂)) = (l₁, l₂) := by
  simp [listsProgram]

variable (V) in
/-- **The schemes of a join for every member as a program** from the extra components of its children. -/
def allSchProgram (M : ℕ) : Program ((ℕ × List (ℕ × ℕ)) × (ℕ × List (ℕ × ℕ))) (List (List Term))
    (prodBitEncoding keyMBits keyMBits) (listBitEncoding (listBitEncoding termBits)) :=
  let XB := prodBitEncoding keyMBits keyMBits
  let TLL := listBitEncoding termBits
  let base : Program _ (List (List Term)) XB (listBitEncoding TLL) := (V.schP).comp listsProgram
  let nl : Program _ ℕ XB NB := (lengthFramedList _).comp ((projectFirst keyEBits keyEBits).comp listsProgram)
  let nr : Program _ ℕ XB NB := (lengthFramedList _).comp ((projectSecond keyEBits keyEBits).comp listsProgram)
  let MB := prodBitEncoding NB XB
  let TB2 := prodBitEncoding TLL MB
  let EB3 := prodBitEncoding termBits TB2
  let m3 : Program _ ℕ EB3 NB := (projectFirst NB XB).comp ((projectSecond TLL MB).comp (projectSecond termBits TB2))
  let x3 : Program _ _ EB3 XB := (projectSecond NB XB).comp ((projectSecond TLL MB).comp (projectSecond termBits TB2))
  let e3 : Program _ Term EB3 termBits := projectFirst termBits TB2
  let a3 := kMul m3 (V.kCodeCount (nl.comp x3))
  let b3 := kMul m3 (V.kCodeCount (nr.comp x3))
  let shiftP : Program _ Term EB3 termBits :=
    (kAdd a3 ((projectFirst NB _).comp e3)).fanout
      (((projectFirst NB _).comp ((projectSecond NB _).comp e3)).fanout
        (((projectFirst NB NB).comp ((projectSecond NB _).comp ((projectSecond NB _).comp e3))).fanout
          (kAdd b3 ((projectSecond NB NB).comp ((projectSecond NB _).comp ((projectSecond NB _).comp e3))))))
  let perTerms : Program _ (List Term) TB2 TLL := mapOver (projectFirst TLL MB) shiftP
  let perMember : Program _ (List (List Term)) MB (listBitEncoding TLL) :=
    mapOver (base.comp (projectSecond NB XB)) perTerms
  (flattenFramedList TLL).comp (mapOver (constant XB NL (List.range M)) perMember)

/-- The program `allSchProgram` computes the schemes of a node at all `M` members. -/
theorem allSchProgram_run (M m₁ m₂ : ℕ) (l₁ l₂ : List (ℕ × ℕ)) :
    (V.allSchProgram M).run ((m₁, l₁), (m₂, l₂)) = V.allSchOf M l₁.length l₂.length := by
  simp only [allSchProgram, Program.comp_run, flattenFramedList_run, mapOver_run, constant_run, projectFirst_run,
    projectSecond_run, schP_run, listsProgram_run, lengthFramedList_run, kMul_run, kAdd_run, kCodeCount_run,
    Program.fanout_run]
  unfold allSchOf
  rw [List.flatMap_def]
  rfl

variable (V) in
/-- **The test codes of a join read at a member as a program**: the test codes of its positions in the block of the
member of its left child. -/
def testsAtProgram : Program ((ℕ × List (ℕ × ℕ)) × (ℕ × List (ℕ × ℕ))) (List ℕ) (prodBitEncoding keyMBits keyMBits) NL :=
  let XB := prodBitEncoding keyMBits keyMBits
  let m₁ : Program _ ℕ XB NB := (projectFirst NB keyEBits).comp (projectFirst keyMBits keyMBits)
  let n : Program _ ℕ XB NB := (lengthFramedList _).comp ((appendFramedList (prodBitEncoding NB NB)).comp listsProgram)
  let off := kMul m₁ (V.kCodeCount n)
  mapOver ((V.testsProgram).comp listsProgram) (kAdd (off.comp (projectSecond NB XB)) (projectFirst NB XB))

/-- The program `testsAtProgram` computes the test codes of a node, shifted to the block of the first member index. -/
theorem testsAtProgram_run (m₁ m₂ : ℕ) (l₁ l₂ : List (ℕ × ℕ)) :
    (V.testsAtProgram).run ((m₁, l₁), (m₂, l₂)) =
      (V.testCodesOf ((l₁ ++ l₂).map Prod.fst) ((l₁ ++ l₂).map Prod.snd)).map
        fun c => m₁ * V.codeCount (l₁ ++ l₂).length + c := by
  simp only [testsAtProgram, mapOver_run, Program.comp_run, testsProgram_run, listsProgram_run, kAdd_run, kMul_run, kCodeCount_run,
    projectFirst_run, projectSecond_run, lengthFramedList_run, appendFramedList_run]

/-! ## The extension of the fold by the key system -/

variable (V) in
/-- **The key system as an extension of the fold**: the extra component of a node is the code of the member read at it
and the list of `(piece, class code)` of its positions; the schemes of a join are those of all `M` members
(`allSchProgram_run`), its test codes those of the member of its left child (`testsAtProgram_run`); a join has no derived tables,
the member of its left child and the concatenated positions. -/
def keyExt (M : ℕ) : FoldExt (recPres L) where
  E := ℕ × List (ℕ × ℕ)
  bits := keyMBits
  dflt := (0, [])
  schP := V.allSchProgram M
  testsProgram := V.testsAtProgram
  postP := (constant _ _ []).fanout
    (((projectFirst NB keyEBits).comp ((projectFirst keyMBits keyMBits).comp ((projectFirst _ NB).comp
      (projectFirst _ _)))).fanout ((appendFramedList (prodBitEncoding NB NB)).comp
        (listsProgram.comp ((projectFirst _ NB).comp (projectFirst _ _)))))

/-- The post-processing of the key extension returns no output and the first member index with the concatenated leaf
lists. -/
theorem keyExt_postP (M m₁ m₂ : ℕ) (l₁ l₂ : List (ℕ × ℕ)) (k : ℕ) (T : Tab (recPres L).K) :
    (V.keyExt M).postP.run ((((m₁, l₁), (m₂, l₂)), k), T) = ([], (m₁, l₁ ++ l₂)) := by
  simp [keyExt]

end VerificationData

end SymPlGH.Evaluation.Odd.Record
