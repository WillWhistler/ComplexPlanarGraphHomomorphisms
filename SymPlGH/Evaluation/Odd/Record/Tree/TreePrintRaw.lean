module

public import SymPlGH.Evaluation.Odd.Record.Tree.TreePrintVProgram
public import SymPlGH.Evaluation.Odd.Record.LabelDecode
public import SymPlGH.Complexity.EncodingTransport
public import SymPlGH.Complexity.Structured.OfPolytime
public import SymPlGH.Complexity.Structured.OptionMap
public import SymPlGH.Complexity.Structured.Option
public import SymPlGH.Util.SharedFacts

/-!
# The printed trees and the label test as programs

Theorem 15.20 (the two trees are printed in polynomial time),
Theorem 12.10 (invalid label words have value zero).

* `rawPrintProgram`: the node numbers of the two printed trees (`rawPrintN`) from the coded vertices,
  the word and the two coded trees.
* `toFinProgram`, `finToNatProgram`: numbers and symbols of a fixed finite alphabet.
* `checkKProgram`: the test of a label word against the label positions (`checkK`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

namespace TreePrint

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured TreeFold

local notation "NB" => natBitEncoding
local notation "NL" => listBitEncoding natBitEncoding
local notation "BB" => boolBitEncoding
local notation "AB" => prodBitEncoding (listBitEncoding natBitEncoding) (listBitEncoding natBitEncoding)
local notation "OA" => optionBitEncoding (prodBitEncoding (listBitEncoding natBitEncoding)
  (listBitEncoding natBitEncoding))
local notation "XL" => listBitEncoding (prodBitEncoding (prodBitEncoding natBitEncoding (prodBitEncoding
  (listBitEncoding natBitEncoding)
  (listBitEncoding (optionBitEncoding (prodBitEncoding natBitEncoding (listBitEncoding natBitEncoding))))))
  (prodBitEncoding (optionBitEncoding natBitEncoding) (listBitEncoding (listBitEncoding natBitEncoding))))

/-- The number of a symbol of `Fin N`. -/
def toFinVal (N : ℕ) (hN : 0 < N) (n : ℕ) : Fin N := if h : n < N then ⟨n, h⟩ else ⟨0, hN⟩

/-- **A number as a symbol of `Fin N`** (`0` off range). -/
def toFinProgram (N : ℕ) (hN : 0 < N) : Program ℕ (Fin N) NB (finBitEncoding N) := by
  let clamp : Program ℕ ℕ NB NB := (selectByBool NB).comp ((lessThan.comp ((Program.identity NB).fanout
    (constant NB NB N))).fanout ((Program.identity NB).fanout (constant NB NB 0)))
  exact Program.ofPolytime _ _ (toFinVal N hN) (by
    apply PolytimeComputable.transport_encoding (inputMap := id) (raw := clamp.polytime)
    · intro _; rfl
    · intro n
      simp only [clamp, Program.comp_run, Program.fanout_run, Program.identity_run, constant_run,
        lessThan_run, selectByBool_run, id, toFinVal]
      by_cases h : n < N
      · simp only [h, decide_true, ↓reduceIte, ↓reduceDIte]; rfl
      · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte, ↓reduceDIte]; rfl)

/-- Running `toFinProgram` decodes a value below `N`. -/
@[simp] theorem toFinProgram_run (N : ℕ) (hN : 0 < N) (n : ℕ) : (toFinProgram N hN).run n = toFinVal N hN n := rfl

/-- **A symbol of `Fin N` as a number.** -/
def finToNatProgram (N : ℕ) : Program (Fin N) ℕ (finBitEncoding N) NB :=
  Program.ofPolytime _ _ Fin.val (by
    apply PolytimeComputable.transport_encoding (inputMap := Fin.val) (raw := (Program.identity NB).polytime)
    · intro _; rfl
    · intro _; rfl)

/-- Running `finToNatProgram` gives the value. -/
@[simp] theorem finToNatProgram_run (N : ℕ) (x : Fin N) : (finToNatProgram N).run x = x.val := rfl

/-- The physical node number of a flat token. -/
def physNProgram (s : ℕ) : Program ℕ ℕ NB NB :=
  (selectByBool NB).comp (evenB.fanout ((affine (2 + 6 * s) 12 divTwo).fanout (affine (1 + 6 * s) 12 divTwo)))

/-- Running `physNProgram` computes the physical code. -/
@[simp] theorem physNProgram_run (s t : ℕ) : (physNProgram s).run t = physN s t := by
  simp only [physNProgram, Program.comp_run, Program.fanout_run, evenB_run, affine_run, divTwo_run,
    selectByBool_run, physN, decide_eq_true_eq]
  split_ifs <;> ring

/-- The zero tree in numbers. -/
def zeroNProgram (s : ℕ) : Program (List ℕ) (List ℕ) NL NL :=
  (consFramedList NB).comp ((constant NL NB (6 * s)).fanout ((appendFramedList NB).comp
    (((flattenFramedList NB).comp (mapFramedList (listFixedPrograms NB NB [constant NB NB 3, affine 5 6 (Program.identity NB)]))).fanout
      (constant NL NL [4]))))

/-- Running `zeroNProgram` computes the zero tree code. -/
@[simp] theorem zeroNProgram_run (s : ℕ) (w : List ℕ) : (zeroNProgram s).run w = zeroN s w := by
  have hc : (listFixedPrograms NB NB [constant NB NB 3, affine 5 6 (Program.identity NB)]).run =
      fun a => [3, 5 + 6 * a] := by
    funext a
    simp [listFixedPrograms_run, constant_run, Program.identity_run]
  simp [zeroNProgram, zeroN, consFramedList_run, appendFramedList_run, flattenFramedList_run,
    mapFramedList_run, hc, List.flatMap]

/-- Whether an optional coded tree is present. -/
def isSomeA : Program (Option (List ℕ × List ℕ)) Bool OA BB :=
  (optionGetD BB false).comp (mapOptionProgram (constant AB BB true) ([], []))

/-- Running `isSomeA` tests whether the option is filled. -/
@[simp] theorem isSomeA_run (o : Option (List ℕ × List ℕ)) : isSomeA.run o = o.isSome := by
  cases o <;> simp [isSomeA, optionGetD_run, mapOptionProgram_run, constant_run]

variable (T : PTables) {M₀ B : ℕ}

local notation "RI" => prodBitEncoding (prodBitEncoding (listBitEncoding (prodBitEncoding (prodBitEncoding
  natBitEncoding (prodBitEncoding (listBitEncoding natBitEncoding) (listBitEncoding (optionBitEncoding
  (prodBitEncoding natBitEncoding (listBitEncoding natBitEncoding))))))
  (prodBitEncoding (optionBitEncoding natBitEncoding) (listBitEncoding (listBitEncoding natBitEncoding)))))
  (listBitEncoding natBitEncoding)) (prodBitEncoding (optionBitEncoding (prodBitEncoding
  (listBitEncoding natBitEncoding) (listBitEncoding natBitEncoding))) (optionBitEncoding (prodBitEncoding
  (listBitEncoding natBitEncoding) (listBitEncoding natBitEncoding))))

/-- **The node numbers of the two printed trees** as a program. -/
def rawPrintProgram (hT : PTBound T M₀ B) :
    Program ((List XCode × List ℕ) × (Option (List ℕ × List ℕ) × Option (List ℕ × List ℕ)))
      (List ℕ × List ℕ) RI AB := by
  let ctx : Program ((List XCode × List ℕ) × (Option (List ℕ × List ℕ) × Option (List ℕ × List ℕ)))
      (List XCode × List ℕ) RI (prodBitEncoding XL NL) := projectFirst _ _
  let w := (projectSecond XL NL).comp ctx
  let tu := (projectFirst OA OA).comp (projectSecond (prodBitEncoding XL NL) (prodBitEncoding OA OA))
  let cu := (projectSecond OA OA).comp (projectSecond (prodBitEncoding XL NL) (prodBitEncoding OA OA))
  let A := (optionGetD AB ([], [])).comp tu
  let Bc := (optionGetD AB ([], [])).comp cu
  let vp := (vFoldProgram hT).comp (Bc.fanout (vEntriesProgram.comp ctx))
  let uL := (consFramedList NB).comp ((constant RI NB 0).fanout
    ((mapFramedList (physNProgram 0)).comp ((projectFirst NL NL).comp A)))
  let vL := (consFramedList NB).comp ((constant RI NB 6).fanout
    ((mapFramedList (physNProgram 1)).comp ((projectFirst NL NL).comp vp)))
  let zero := ((zeroNProgram 0).comp w).fanout ((zeroNProgram 1).comp w)
  exact (selectByBool AB).comp ((andB (isSomeA.comp tu) (isSomeA.comp cu)).fanout ((uL.fanout vL).fanout zero))

/-- Running `rawPrintProgram` computes the raw print. -/
theorem rawPrintProgram_run (hT : PTBound T M₀ B) (vsc : List XCode) (w : List ℕ)
    (tu cu : Option (List ℕ × List ℕ)) :
    (rawPrintProgram T hT).run ((vsc, w), (tu, cu)) = rawPrintN T vsc w tu cu := by
  have hp0 : (physNProgram 0).run = physN 0 := funext (physNProgram_run 0)
  have hp1 : (physNProgram 1).run = physN 1 := funext (physNProgram_run 1)
  simp only [rawPrintProgram, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
    optionGetD_run, vFoldProgram_run, vEntriesProgram_run, consFramedList_run, constant_run,
    mapFramedList_run, hp0, hp1, zeroNProgram_run, andB_run, isSomeA_run, selectByBool_run]
  cases tu <;> cases cu <;> simp [rawPrintN, vPrimeN_eq_foldl]

/-! ## The label test -/

/-- A symbol fits a label position, the valid codes and slot counts read from tables. -/
def okKindProgram (valid : List ℕ) (rc : List ℕ) : Program (ℕ × ℕ) Bool (prodBitEncoding NB NB) BB := by
  let I := prodBitEncoding NB NB
  let k : Program (ℕ × ℕ) ℕ I NB := projectFirst NB NB
  let c : Program (ℕ × ℕ) ℕ I NB := projectSecond NB NB
  let mem := lessThan.comp (((firstIndexFramedList NB).comp (c.fanout (constant I NL valid))).fanout
    (constant I NB valid.length))
  let slot := lessThan.comp (c.fanout ((selectFramedListGetD NB 0).comp ((subtract.comp (k.fanout
    (constant I NB 1))).fanout (constant I NL rc))))
  exact (selectByBool BB).comp ((isNat 0 k).fanout (mem.fanout slot))

/-- Running `okKindProgram` checks the kind. -/
theorem okKindProgram_run (valid rc : List ℕ) (k c : ℕ) :
    (okKindProgram valid rc).run (k, c) = okKind valid (fun a => rc.getD a 0) k c := by
  simp only [okKindProgram, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
    constant_run, firstIndexFramedList_run, lessThan_run, selectFramedListGetD_run, subtract_run,
    isNat_run, selectByBool_run, okKind]
  by_cases hk : k = 0
  · simp [hk, List.idxOf_lt_length_iff]
  · simp [hk, List.getD_eq_getElem?_getD]

/-- **The test of a label word.** -/
def checkKProgram (valid rc : List ℕ) : Program (List ℕ × List ℕ) Bool (prodBitEncoding NL NL) BB := by
  let I := prodBitEncoding NL NL
  let K : Program (List ℕ × List ℕ) (List ℕ) I NL := projectFirst NL NL
  let cs : Program (List ℕ × List ℕ) (List ℕ) I NL := projectSecond NL NL
  let lenEq := eqNat ((lengthFramedList NB).comp K) ((lengthFramedList NB).comp cs)
  let pairs := (zipFramedListsWithDefault NB NB 0).comp (K.fanout cs)
  let all := allBoolFramedListProgram.comp ((mapFramedList (okKindProgram valid rc)).comp pairs)
  exact andB lenEq all

/-- Folding conjunction from `true` is `all`. -/
alias foldl_and_eq_all := SymPlGH.Shared.foldl_and_eq_all

/-- Running `checkKProgram` checks the kinds. -/
theorem checkKProgram_run (valid rc K cs : List ℕ) :
    (checkKProgram valid rc).run (K, cs) = checkK valid (fun a => rc.getD a 0) K cs := by
  simp only [checkKProgram, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
    lengthFramedList_run, eqNat_run, andB_run, allBoolFramedListProgram_run, mapFramedList_run, checkK]
  by_cases h : K.length = cs.length
  · rw [zipFramedListsWithDefault_eq_zip_of_length_eq _ _ _ _ _ h, foldl_and_eq_all]
    simp only [h, decide_true, Bool.true_and, List.all_map]
    congr 1
    funext p
    rcases p with ⟨k, c⟩
    simp only [Function.comp_apply, id]
    rw [okKindProgram_run]
  · simp [h]

end TreePrint

end SymPlGH.Evaluation.Odd.Record
