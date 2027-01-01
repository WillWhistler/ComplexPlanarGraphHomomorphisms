module

public import SymPlGH.Evaluation.Odd.Record.JoinSemantic

@[expose] public section

attribute [local simp] Function.swap

/-!
# The corner tables from the tables of the root

Lemma 15.24 (the computation is restricted to the requested starting component at the output).

The tables of the root of the tree of intervals at an operator `X` are the blocks `(f_a^* X f_b)(t, t')` of the
root family. Read row by row in the order `((a, t), (b, t'))`, they are the pairing chart of the family applied to
`X` (`chartVec_encBlk`), which is the chart of the corner tables (`cornerTablesAtL_of_nodeFamily`).

* `chartVec`: the entries of a nested block list in the order `((a, t), (b, t'))`.
* `assembleProgram`: from the tables of the root at the keys `[P, Q] ++ blocks ++ members ++ …`, the corner
  tables read into `L′` (`assembleProgram_run`).
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record.JoinProg

open SymPlGH SymPlGH.Statement SymPlGH.Complexity SymPlGH.Complexity.Structured
open JoinCore
open scoped BigOperators

/-- **The entries of a nested block list** in the order `((a, t), (b, t'))`. -/
def chartVec {K : Type} (B : Blk K) : List K := (B.flatten.map List.flatten).flatten

/-- The chart vector of encoded blocks lists the block entries in the order of the flattened member and colour
indices. -/
theorem chartVec_encBlk {K : Type} {c n : ℕ} (B : Blocks K c n) :
    chartVec (encBlk B) = List.ofFn fun e : Fin (n * c * (n * c)) =>
      B (finProdFinEquiv.symm (finProdFinEquiv.symm e).1).1 (finProdFinEquiv.symm (finProdFinEquiv.symm e).2).1
        (finProdFinEquiv.symm (finProdFinEquiv.symm e).1).2 (finProdFinEquiv.symm (finProdFinEquiv.symm e).2).2 := by
  rw [ofFn_finProd (g := fun x : Fin (n * c) × Fin (n * c) =>
    B (finProdFinEquiv.symm x.1).1 (finProdFinEquiv.symm x.2).1 (finProdFinEquiv.symm x.1).2
      (finProdFinEquiv.symm x.2).2)]
  rw [ofFn_finProd (g := fun y : Fin n × Fin c => List.ofFn fun j : Fin (n * c) =>
    B y.1 (finProdFinEquiv.symm j).1 y.2 (finProdFinEquiv.symm j).2)]
  simp only [chartVec, encBlk, List.map_flatten, List.map_ofFn, Function.comp_def]
  congr 1
  congr 1
  refine congrArg List.ofFn (funext fun a => congrArg List.ofFn (funext fun t => ?_))
  rw [ofFn_finProd (g := fun z : Fin n × Fin c => B a z.1 t z.2)]

variable {d : ℕ} (P : Presentation d)

local notation "KB" => P.bitEncoding
local notation "KL" => listBitEncoding P.bitEncoding
local notation "KLL" => listBitEncoding (listBitEncoding P.bitEncoding)
local notation "K3" => listBitEncoding (listBitEncoding (listBitEncoding P.bitEncoding))
local notation "K4" => listBitEncoding (listBitEncoding (listBitEncoding (listBitEncoding P.bitEncoding)))
local notation "K5" => listBitEncoding (listBitEncoding (listBitEncoding (listBitEncoding (listBitEncoding P.bitEncoding))))
local notation "NB" => natBitEncoding

/-- The entries of a nested block list, as a program. -/
def chartVecProgram : Program (Blk P.K) (List P.K) K4 KL :=
  (flattenFramedList P.bitEncoding).comp ((mapFramedList (flattenFramedList P.bitEncoding)).comp
    (flattenFramedList KLL))

/-- The chart vector program computes `chartVec`. -/
theorem chartVecProgram_run_eq : (chartVecProgram P).run = chartVec := by
  funext B
  simp [chartVecProgram, chartVec, flattenFramedList_run,
    show (flattenFramedList P.bitEncoding).run = List.flatten from funext (flattenFramedList_run _)]

variable (Q : Presentation d) (ι : P.K →ₗ[ℚ] Q.K)

/-- A fixed rational-linear map entrywise on lists of rows. -/
def mapRows : Program (List (List P.K)) (List (List Q.K)) KLL (listBitEncoding (listBitEncoding Q.bitEncoding)) :=
  mapFramedList (mapFramedList (rationalLinearProgram P Q ι))

/-- **The corner tables from the tables of the root**: the keys are `[P, Q]`, then `nb` block components, then
the members (their number is the second input), then further keys. -/
def assembleProgram (nb : ℕ) : Program (Tab P.K × ℕ)
    ((List (List Q.K) × List (List Q.K)) × (List Q.K × List Q.K)) (prodBitEncoding K5 NB)
    (prodBitEncoding (prodBitEncoding (listBitEncoding (listBitEncoding Q.bitEncoding))
      (listBitEncoding (listBitEncoding Q.bitEncoding)))
      (prodBitEncoding (listBitEncoding Q.bitEncoding) (listBitEncoding Q.bitEncoding))) :=
  let I := prodBitEncoding K5 NB
  let vecs : Program _ (List (List P.K)) I KLL := (mapFramedList (chartVecProgram P)).comp (projectFirst K5 NB)
  let pv : Program _ (List P.K) I KL := (getAt KL []).comp ((constant I NB 0).fanout vecs)
  let qv : Program _ (List P.K) I KL := (getAt KL []).comp ((constant I NB 1).fanout vecs)
  let idx : Program _ (List ℕ) I (listBitEncoding NB) := (rangeLen P.bitEncoding).comp pv
  let blocks : Program _ (List (List P.K)) I KLL := (takeFramedList KL).comp
    ((constant I NB nb).fanout ((dropPrefixFramedList KL 2).comp vecs))
  let mems : Program _ (List (List P.K)) I KLL := (takeFramedList KL).comp
    ((projectSecond K5 NB).fanout ((dropPrefixFramedList KL (nb + 2)).comp vecs))
  let one : Program (List P.K) (List Q.K) KL (listBitEncoding Q.bitEncoding) :=
    mapFramedList (rationalLinearProgram P Q ι)
  ((((mapRows P Q ι).comp ((transposeBy P).comp (mems.fanout idx))).fanout
      ((mapRows P Q ι).comp ((transposeBy P).comp (blocks.fanout idx)))).fanout
    ((one.comp pv).fanout (one.comp qv)))

/-- Running the assembly program on a table and a count `J` gives the transposed chart vectors of the cut members and
of the cap blocks, mapped into the target field, together with the two corner vectors. -/
theorem assembleProgram_run (nb : ℕ) (T : Tab P.K) (J : ℕ) :
    (assembleProgram P Q ι nb).run (T, J) =
      let vecs := T.map chartVec
      let pv := vecs[0]?.getD []
      let qv := vecs[1]?.getD []
      ((((List.range pv.length).map fun e => ((vecs.drop (nb + 2)).take J).map fun row => row[e]?.getD 0).map
          (List.map ι),
        ((List.range pv.length).map fun e => ((vecs.drop 2).take nb).map fun row => row[e]?.getD 0).map
          (List.map ι)),
        (pv.map ι, qv.map ι)) := by
  simp [assembleProgram, mapRows, transposeBy_run, Function.comp_def, chartVecProgram_run_eq]

end SymPlGH.Evaluation.Odd.Record.JoinProg
