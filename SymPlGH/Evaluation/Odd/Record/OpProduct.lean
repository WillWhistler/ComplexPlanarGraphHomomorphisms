module

public import SymPlGH.Evaluation.Odd.Record.OpJoinProgram

@[expose] public section

attribute [local simp] Function.swap

/-!
# The tables of a product of operators on the span of a family

Section 15 (in the join of the compressed algebras the tables of a product of operators multiply
through the inverse Gram; for a compressed basis matrix $B$ an operator stored by matrix elements $F=B^*TB$ has
action matrix $G^{-1}F$, so the inverse Gram is multiplied in at each joined index when matrix elements are
used).

When `B` maps the span of a family `f` to itself, `B f_j = ∑_l λ^j_l h_l` over the flagged members `h` of `f` with
`λ^j = G⁻¹ (tr(h_k^* B f_j))_k` (`eq_sum_coord`), so the block table of `A B` on `f` is
`(f_i^* A B f_j)(t, t') = ∑_l λ^j_l (f_i^* A h_l)(t, t')` (`blocksOf_mul_eq`): it is read from the block tables of `A`
and `B` on `f`. The program `OpProd.mulTabProgram` computes these tables for a list of pairs of keys
(`mulTabProgram_correct`).
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Statement
open RecordDatum JoinAlg JoinCore JoinProg
open scoped BigOperators

section Mul

variable {L : ExactFieldPresentation} {R : RecordDatum L} (laws : R.Laws) {w : List (Fin R.letters)}

end Mul

namespace OpProd

variable {d : ℕ} (P : Presentation d) (c : ℕ)

local notation "KB" => P.bitEncoding
local notation "KL" => listBitEncoding P.bitEncoding
local notation "KLL" => listBitEncoding (listBitEncoding P.bitEncoding)
local notation "K3" => listBitEncoding (listBitEncoding (listBitEncoding P.bitEncoding))
local notation "K4" => listBitEncoding (listBitEncoding (listBitEncoding (listBitEncoding P.bitEncoding)))
local notation "K5" => listBitEncoding (listBitEncoding (listBitEncoding (listBitEncoding (listBitEncoding P.bitEncoding))))
local notation "NB" => natBitEncoding
local notation "NL" => listBitEncoding natBitEncoding
local notation "XO" => OpJoin.opInBits P

/-- **The product tables**, as lists: for the pair `(a, b)` of keys, `[i][t][j][t'] ↦ ∑_l λ^j_l T_a[i][t][σ_l][t']` with
`λ^j = Γ⁻¹ (∑_s T_b[σ_k][s][j][s])_k`. -/
def mulTab (T : Tab P.K) (σ : List ℕ) (Γ : List (List P.K)) (pairs : List (ℕ × ℕ)) : Tab P.K :=
  pairs.map fun ab => (List.range ((T[ab.1]?.getD []).length)).map fun i => (List.range c).map fun t =>
    (List.range ((T[ab.1]?.getD []).length)).map fun j => (List.range c).map fun t' =>
      let lamj := (solveSquare P).run (Γ, σ.map fun k => gtrValue c (T[ab.2]?.getD []) k j)
      ((List.range σ.length).map fun l => lamj[l]?.getD 0 * blkAt (T[ab.1]?.getD []) i t (σ[l]?.getD 0) t').sum

/-- The input of the product tables: the tables of a family with the index of its Gram key, and the pairs of keys. -/
abbrev MulIn (K : Type) := (Tab K × ℕ) × List (ℕ × ℕ)

/-- The encoding of the input of the product tables. -/
abbrev mulInBits : BitEncoding (MulIn P.K) := prodBitEncoding XO (listBitEncoding (prodBitEncoding NB NB))

local notation "XM" => mulInBits P

/-- **The product tables** (`mulTab`), as a program. -/
def mulTabProgram : Program (MulIn P.K) (Tab P.K) XM K5 :=
  let PB := prodBitEncoding NB NB
  -- context (l, (t', (j, (t, (i, (ab, x))))))
  let Z1 := prodBitEncoding PB XM
  let Z2 := prodBitEncoding NB Z1
  let Z3 := prodBitEncoding NB Z2
  let Z4 := prodBitEncoding NB Z3
  let Z5 := prodBitEncoding NB Z4
  let Z6 := prodBitEncoding NB Z5
  let d6 : Program (ℕ × (ℕ × (ℕ × (ℕ × (ℕ × ((ℕ × ℕ) × MulIn P.K)))))) ((ℕ × ℕ) × MulIn P.K) Z6 Z1 :=
    (projectSecond NB Z1).comp ((projectSecond NB Z2).comp ((projectSecond NB Z3).comp
      ((projectSecond NB Z4).comp (projectSecond NB Z5))))
  let l6 : Program _ ℕ Z6 NB := projectFirst NB Z5
  let t'6 : Program _ ℕ Z6 NB := (projectFirst NB Z4).comp (projectSecond NB Z5)
  let j6 : Program _ ℕ Z6 NB := (projectFirst NB Z3).comp ((projectSecond NB Z4).comp (projectSecond NB Z5))
  let t6 : Program _ ℕ Z6 NB := (projectFirst NB Z2).comp ((projectSecond NB Z3).comp ((projectSecond NB Z4).comp
    (projectSecond NB Z5)))
  let i6 : Program _ ℕ Z6 NB := (projectFirst NB Z1).comp ((projectSecond NB Z2).comp ((projectSecond NB Z3).comp
    ((projectSecond NB Z4).comp (projectSecond NB Z5))))
  let ab6 : Program _ (ℕ × ℕ) Z6 PB := (projectFirst PB XM).comp d6
  let x6 : Program _ (OpJoin.OpIn P.K) Z6 XO := (projectFirst XO (listBitEncoding PB)).comp ((projectSecond PB XM).comp d6)
  let T6 : Program _ (Tab P.K) Z6 K5 := (projectFirst K5 NB).comp x6
  let σ6 := (s1Program P c).comp ((OpJoin.coreP P).comp x6)
  let Γ6 := (gtrSP P c).comp ((OpJoin.coreP P).comp x6)
  let Ta6 := (getAt K4 []).comp (((projectFirst NB NB).comp ab6).fanout T6)
  let Tb6 := (getAt K4 []).comp (((projectSecond NB NB).comp ab6).fanout T6)
  -- the right side of the solve: (∑_s T_b[σ_k][s][j][s])_k, context (s, (k, z6))
  let W1 := prodBitEncoding NB Z6
  let W2 := prodBitEncoding NB W1
  let s2 : Program (ℕ × (ℕ × (ℕ × (ℕ × (ℕ × (ℕ × (ℕ × ((ℕ × ℕ) × MulIn P.K)))))))) ℕ W2 NB := projectFirst NB W1
  let k2 : Program (ℕ × (ℕ × (ℕ × (ℕ × (ℕ × (ℕ × (ℕ × ((ℕ × ℕ) × MulIn P.K)))))))) ℕ W2 NB :=
    (projectFirst NB Z6).comp (projectSecond NB W1)
  let z2 : Program (ℕ × (ℕ × (ℕ × (ℕ × (ℕ × (ℕ × (ℕ × ((ℕ × ℕ) × MulIn P.K)))))))) _ W2 Z6 :=
    (projectSecond NB Z6).comp (projectSecond NB W1)
  let rEntry := (blkAtProgram P).comp ((k2.fanout (s2.fanout ((j6.comp z2).fanout s2))).fanout (Tb6.comp z2))
  let rk1 := P.fieldListSum.comp (mapOver (constant W1 NL (List.range c)) rEntry)
  let rhs6 := mapOver σ6 rk1
  let lam6 := (solveSquare P).comp (Γ6.fanout rhs6)
  let lamAt := (getAt KB 0).comp (l6.fanout lam6)
  let σl6 := (getAt NB 0).comp (l6.fanout σ6)
  let blk6 := (blkAtProgram P).comp ((i6.fanout (t6.fanout (σl6.fanout t'6))).fanout Ta6)
  let term6 := P.multiplicationProgram.comp (lamAt.fanout blk6)
  let z5 : Program (ℕ × (ℕ × (ℕ × (ℕ × ((ℕ × ℕ) × MulIn P.K))))) _ Z5 Z1 :=
    (projectSecond NB Z1).comp ((projectSecond NB Z2).comp ((projectSecond NB Z3).comp (projectSecond NB Z4)))
  let σ5 := (s1Program P c).comp ((OpJoin.coreP P).comp ((projectFirst XO (listBitEncoding PB)).comp
    ((projectSecond PB XM).comp z5)))
  let entry5 := P.fieldListSum.comp (mapOver ((rangeLen NB).comp σ5) term6)
  let row4 := mapOver (constant Z4 NL (List.range c)) entry5
  let Ta3 : Program (ℕ × (ℕ × ((ℕ × ℕ) × MulIn P.K))) (Blk P.K) Z3 K4 :=
    (getAt K4 []).comp (((projectFirst NB NB).comp ((projectFirst PB XM).comp ((projectSecond NB Z1).comp
      (projectSecond NB Z2)))).fanout ((projectFirst K5 NB).comp ((projectFirst XO (listBitEncoding PB)).comp
        ((projectSecond PB XM).comp ((projectSecond NB Z1).comp (projectSecond NB Z2))))))
  let lvl3 := mapOver ((rangeLen K3).comp Ta3) row4
  let lvl2 := mapOver (constant Z2 NL (List.range c)) lvl3
  let Ta1 : Program ((ℕ × ℕ) × MulIn P.K) (Blk P.K) Z1 K4 :=
    (getAt K4 []).comp (((projectFirst NB NB).comp (projectFirst PB XM)).fanout
      ((projectFirst K5 NB).comp ((projectFirst XO (listBitEncoding PB)).comp (projectSecond PB XM))))
  let lvl1 := mapOver ((rangeLen K3).comp Ta1) lvl2
  mapOver (projectSecond XO (listBitEncoding PB)) lvl1

/-- Running `mulTabProgram` computes the product table of the operators on the span of the family.
-/
theorem mulTabProgram_run (T : Tab P.K) (gi : ℕ) (pairs : List (ℕ × ℕ)) :
    (mulTabProgram P c).run ((T, gi), pairs) =
      mulTab P c T ((s1Program P c).run (T, ([], gi))) ((gtrSP P c).run (T, ([], gi))) pairs := by
  simp [mulTabProgram, mulTab, gtrValue, OpJoin.coreP]

end OpProd

section Correct

variable {L : ExactFieldPresentation} {R : RecordDatum L} (laws : R.Laws) {w : List (Fin R.letters)}

local notation "c₀" => Fintype.card R.Reg

end Correct

end SymPlGH.Evaluation.Odd.Record
