module

public import SymPlGH.Bridge.TwoMatrixRowPowerConvolutionProgram
public import SymPlGH.Core.BoundedMonomialExecutableProduct
public import SymPlGH.Complexity.Structured.FramedListDropPrefix
public import SymPlGH.Complexity.Structured.FramedListSelect

/-!
# Fixed-factor matrix row-power coefficient machine

The matrix and factor-row list are compiled constants. A changing
input supplies one unary degree per factor, a unary common exponent
bound, and a binary positional target row. The recursive program
convolves one fixed row-power factor at each construction-time step.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Complexity
open SymPlGH.Complexity.Structured
open SymPlGH.Statement

variable {C : Type} [Fintype C] [DecidableEq C]

/-- Read the first unary factor degree, defaulting to zero. -/
noncomputable def fixedPowerHeadProgram :
    Program (List ℕ) ℕ
      (listBitEncoding unaryNatBitEncoding)
      unaryNatBitEncoding := by
  let E := listBitEncoding unaryNatBitEncoding
  let index := constant E natBitEncoding 0
  exact (selectFramedListGetD unaryNatBitEncoding 0).comp
    (index.fanout (Program.identity E))

/-- The head program returns the first power, or zero. -/
@[simp] theorem fixedPowerHeadProgram_run
    (powers : List ℕ) :
    fixedPowerHeadProgram.run powers =
      powers[0]?.getD 0 := by
  simp [fixedPowerHeadProgram]

/-- The exact constant coefficient after every factor has been
consumed. It is one precisely at the zero exponent. -/
noncomputable def fixedRowPowerBaseProgram
    {d : ℕ} (P : Presentation d) :
    Program ((List ℕ × ℕ) × List ℕ) P.K
      (prodBitEncoding
        (prodBitEncoding
          (listBitEncoding unaryNatBitEncoding)
          unaryNatBitEncoding)
        (listBitEncoding natBitEncoding)) P.bitEncoding := by
  let V := listBitEncoding unaryNatBitEncoding
  let U := unaryNatBitEncoding
  let N := listBitEncoding natBitEncoding
  let Context := prodBitEncoding V U
  let I := prodBitEncoding Context N
  let target := projectSecond Context N
  let count := naturalListSum.comp target
  let zeroNat := constant I natBitEncoding 0
  let valid := equal.comp (count.fanout zeroNat)
  let one := constant I P.bitEncoding (1 : P.K)
  let zero := constant I P.bitEncoding (0 : P.K)
  exact (selectByBool P.bitEncoding).comp
    (valid.fanout (one.fanout zero))

/-- The base row power is one for the zero target and zero otherwise. -/
@[simp] theorem fixedRowPowerBaseProgram_run
    {d : ℕ} (P : Presentation d)
    (powers : List ℕ) (bound : ℕ) (target : List ℕ) :
    (fixedRowPowerBaseProgram P).run ((powers, bound), target) =
      if target.sum = 0 then 1 else 0 := by
  simp [fixedRowPowerBaseProgram]

/-- One fixed matrix-row factor reads the first unary degree from
the retained context and delegates to the exact guarded row client. -/
noncomputable def fixedRowPowerHeadClient
    {d : ℕ} (P : Presentation d)
    (G : Matrix C C P.K) (row : C) :
    Program ((List ℕ × ℕ) × List ℕ) P.K
      (prodBitEncoding
        (prodBitEncoding
          (listBitEncoding unaryNatBitEncoding)
          unaryNatBitEncoding)
        (listBitEncoding natBitEncoding)) P.bitEncoding := by
  let V := listBitEncoding unaryNatBitEncoding
  let U := unaryNatBitEncoding
  let N := listBitEncoding natBitEncoding
  let Context := prodBitEncoding V U
  let context := projectFirst Context N
  let target := projectSecond Context N
  let powers := (projectFirst V U).comp context
  let power := fixedPowerHeadProgram.comp powers
  exact (exactPositionalMatrixRowPowerProgram P G row).comp
    (target.fanout power)

/-- The head client computes the row power for the first row. -/
@[simp] theorem fixedRowPowerHeadClient_run
    {d : ℕ} (P : Presentation d)
    (G : Matrix C C P.K) (row : C)
    (powers : List ℕ) (bound : ℕ) (target : List ℕ) :
    (fixedRowPowerHeadClient P G row).run
      ((powers, bound), target) =
      (exactPositionalMatrixRowPowerProgram P G row).run
        (target, powers[0]?.getD 0) := by
  simp [fixedRowPowerHeadClient]

/-- Pass the tail of the physical unary power list to the remaining
fixed factors, keeping the same unary split bound. -/
noncomputable def fixedRowPowerTailClient
    {d : ℕ} (P : Presentation d)
    (rest : Program ((List ℕ × ℕ) × List ℕ) P.K
      (prodBitEncoding
        (prodBitEncoding
          (listBitEncoding unaryNatBitEncoding)
          unaryNatBitEncoding)
        (listBitEncoding natBitEncoding)) P.bitEncoding) :
    Program ((List ℕ × ℕ) × List ℕ) P.K
      (prodBitEncoding
        (prodBitEncoding
          (listBitEncoding unaryNatBitEncoding)
          unaryNatBitEncoding)
        (listBitEncoding natBitEncoding)) P.bitEncoding := by
  let V := listBitEncoding unaryNatBitEncoding
  let U := unaryNatBitEncoding
  let N := listBitEncoding natBitEncoding
  let Context := prodBitEncoding V U
  let context := projectFirst Context N
  let target := projectSecond Context N
  let powers := (projectFirst V U).comp context
  let bound := (projectSecond V U).comp context
  let tail := (dropFirstFramedList U).comp powers
  exact rest.comp ((tail.fanout bound).fanout target)

/-- The tail client passes the remaining powers to the rest. -/
@[simp] theorem fixedRowPowerTailClient_run
    {d : ℕ} (P : Presentation d)
    (rest : Program ((List ℕ × ℕ) × List ℕ) P.K
      (prodBitEncoding
        (prodBitEncoding
          (listBitEncoding unaryNatBitEncoding)
          unaryNatBitEncoding)
        (listBitEncoding natBitEncoding)) P.bitEncoding)
    (powers : List ℕ) (bound : ℕ) (target : List ℕ) :
    (fixedRowPowerTailClient P rest).run
      ((powers, bound), target) =
      rest.run ((powers.drop 1, bound), target) := by
  simp [fixedRowPowerTailClient]

/-- Compile any construction-time fixed factor-row list to one
standard-TM2 coefficient program. The recursive depth is the fixed
row-list length. -/
noncomputable def fixedMatrixRowPowerFoldProgram
    {d : ℕ} (P : Presentation d)
    (G : Matrix C C P.K) :
    (rows : List C) →
    Program ((List ℕ × ℕ) × List ℕ) P.K
      (prodBitEncoding
        (prodBitEncoding
          (listBitEncoding unaryNatBitEncoding)
          unaryNatBitEncoding)
        (listBitEncoding natBitEncoding)) P.bitEncoding
  | [] => fixedRowPowerBaseProgram P
  | row :: rest => by
      let V := listBitEncoding unaryNatBitEncoding
      let U := unaryNatBitEncoding
      let N := listBitEncoding natBitEncoding
      let Context := prodBitEncoding V U
      let context := projectFirst Context N
      let target := projectSecond Context N
      let bound := (projectSecond V U).comp context
      let splitInput := context.fanout (target.fanout bound)
      let left := fixedRowPowerHeadClient P G row
      let right := fixedRowPowerTailClient P
        (fixedMatrixRowPowerFoldProgram P G rest)
      exact (boundedTwoFactorConvolutionProgram P Context
        (Fintype.card C) left right).comp splitInput

/-- Exact recurrence exposed by the compiled fixed-factor program. -/
theorem fixedMatrixRowPowerFoldProgram_run_cons
    {d : ℕ} (P : Presentation d)
    (G : Matrix C C P.K)
    (row : C) (rest : List C)
    (powers : List ℕ) (bound : ℕ) (target : List ℕ) :
    (fixedMatrixRowPowerFoldProgram P G (row :: rest)).run
      ((powers, bound), target) =
    (((boundedPositionalSplitsProgram (Fintype.card C)).run
      (target, bound)).map (fun pair =>
      (exactPositionalMatrixRowPowerProgram P G row).run
          (pair.1, powers[0]?.getD 0) *
        (fixedMatrixRowPowerFoldProgram P G rest).run
          ((powers.drop 1, bound), pair.2))).sum := by
  simp [fixedMatrixRowPowerFoldProgram,
    boundedTwoFactorConvolutionProgram_run]

/-- The fixed row list paired with the supplied unary factor powers.
Absent power entries have the same default zero as the physical head
client. -/
def fixedMatrixRowPowerFactors
    {F : Type} [Field F] (G : Matrix C C F) :
    List C → List ℕ → List ((C → F) × ℕ)
  | [], _ => []
  | row :: rest, powers =>
      ((fun column => G row column), powers[0]?.getD 0) ::
        fixedMatrixRowPowerFactors G rest (powers.drop 1)

omit [DecidableEq C] in
/-- Every emitted right allocation has total degree at most the
unary bound of its canonical target. -/
theorem boundedPositionalSplit_right_sum_le
    (bound : ℕ) (target : BoundedMonomialExponent C bound)
    (pair : List ℕ × List ℕ)
    (hpair : pair ∈
      (boundedPositionalSplitsProgram (Fintype.card C)).run
        (boundedExponentBinaryCoordinates bound target, bound)) :
    pair.2.sum ≤ bound := by
  have hlength :=
    (boundedPositionalSplit_rows_length bound target pair hpair).2
  have hsplit := boundedPositionalSplits_sound bound target pair hpair
  let right := positionalExponentFinsupp (C := C) pair.2
  let total := boundedExponentFinsupp C bound target
  have hcoord (c : C) : right c ≤ total c := by
    have hc := congrArg (fun s : C →₀ ℕ => s c) hsplit
    simp only [Finsupp.add_apply] at hc
    change _ + right c = total c at hc
    omega
  have hsum : right.sum (fun _ value => value) ≤
      total.sum (fun _ value => value) := by
    rw [Finsupp.sum_fintype _ _ (by simp),
      Finsupp.sum_fintype _ _ (by simp)]
    exact Finset.sum_le_sum (fun c _ => hcoord c)
  have htotal : total.sum (fun _ value => value) ≤ bound := by
    rw [Finsupp.sum_fintype _ _ (by simp)]
    exact target.2
  rw [positionalExponentFinsupp_sum pair.2 hlength] at hsum
  exact hsum.trans htotal

/-- The fixed-depth standard-TM2 fold computes the exact coefficient
of the product of the supplied linear-form powers. The row list and
matrix are compiled constants; the degree list and common bound are
physically unary in the input encoding. -/
theorem fixedMatrixRowPowerFoldProgram_run_eq_coeff
    {d : ℕ} (P : Presentation d)
    (G : Matrix C C P.K)
    (rows : List C) (powers : List ℕ)
    (bound : ℕ) (target : BoundedMonomialExponent C bound) :
    (fixedMatrixRowPowerFoldProgram P G rows).run
      ((powers, bound),
        boundedExponentBinaryCoordinates bound target) =
      (linearPowerFactorProduct
          (fixedMatrixRowPowerFactors G rows powers)).coeff
        (boundedExponentFinsupp C bound target) := by
  induction rows generalizing powers bound target with
  | nil =>
      rw [fixedMatrixRowPowerFoldProgram,
        fixedRowPowerBaseProgram_run]
      simp only [fixedMatrixRowPowerFactors,
        linearPowerFactorProduct,
        MvPolynomial.coeff_one]
      have hsum :
          (boundedExponentFinsupp C bound target).sum
            (fun _ value => value) =
              (boundedExponentBinaryCoordinates bound target).sum := by
        rw [boundedExponentBinaryCoordinates_eq_finsuppRow]
        have h := positionalExponentFinsupp_sum
          (finsuppExponentRow
            (boundedExponentFinsupp C bound target))
          (finsuppExponentRow_length
            (boundedExponentFinsupp C bound target))
        simpa [positionalExponentFinsupp_finsuppExponentRow]
          using h
      have hzero :
          (boundedExponentBinaryCoordinates bound target).sum = 0 ↔
            boundedExponentFinsupp C bound target = 0 := by
        constructor
        · intro hz
          apply Finsupp.ext
          intro c
          have hc := Finsupp.single_eval_le_sum
            (boundedExponentFinsupp C bound target)
            (g := fun value : ℕ => value) rfl
            (fun _ => Nat.zero_le _) c
          rw [hsum, hz] at hc
          simp only [Finsupp.zero_apply]
          omega
        · intro hz
          rw [← hsum, hz]
          simp
      simp [hzero, eq_comm]
  | cons row rest ih =>
      rw [fixedMatrixRowPowerFoldProgram_run_cons]
      have hmap := List.map_congr_left
        (l := (boundedPositionalSplitsProgram
          (Fintype.card C)).run
            (boundedExponentBinaryCoordinates bound target, bound))
        (f := fun pair =>
          (exactPositionalMatrixRowPowerProgram P G row).run
              (pair.1, powers[0]?.getD 0) *
            (fixedMatrixRowPowerFoldProgram P G rest).run
              ((powers.drop 1, bound), pair.2))
        (g := fun pair =>
          directLinearPowerCoefficient (fun c => G row c)
              (powers[0]?.getD 0)
              (positionalExponentFinsupp (C := C) pair.1) *
            (linearPowerFactorProduct
                (fixedMatrixRowPowerFactors G rest
                  (powers.drop 1))).coeff
              (positionalExponentFinsupp (C := C) pair.2))
        (fun pair hpair => by
          have hlength :=
            boundedPositionalSplit_rows_length bound target pair hpair
          rw [exactPositionalMatrixRowPowerProgram_run_eq_direct
            P G row pair.1 _ hlength.1]
          obtain ⟨rightTarget, hrow, hfs⟩ :=
            positionalRow_boundedExponent bound pair.2 hlength.2
              (boundedPositionalSplit_right_sum_le
                bound target pair hpair)
          have hrest := ih (powers.drop 1) bound rightTarget
          rw [hrow, hfs] at hrest
          rw [hrest])
      rw [hmap]
      have hsumEq := boundedPositionalSplits_sum_eq_convolution
        bound target
        (directLinearPowerCoefficient (fun c : C => G row c)
          (powers[0]?.getD 0))
        (fun s => (linearPowerFactorProduct
            (fixedMatrixRowPowerFactors G rest
              (powers.drop 1))).coeff s)
      rw [hsumEq]
      change directCoefficientConvolution
          (directLinearPowerCoefficient (fun c => G row c)
            (powers[0]?.getD 0))
          (fun s => (linearPowerFactorProduct
              (fixedMatrixRowPowerFactors G rest
                (powers.drop 1))).coeff s)
          (boundedExponentFinsupp C bound target) =
        (((∑ c : C, G row c • MvPolynomial.X c) ^
            (powers[0]?.getD 0)) *
            linearPowerFactorProduct
              (fixedMatrixRowPowerFactors G rest
                (powers.drop 1))).coeff
          (boundedExponentFinsupp C bound target)
      exact directCoefficientConvolution_spec _ _ _ _
        (fun s => (coeff_linearForm_pow_eq_direct
          (fun c => G row c) (powers[0]?.getD 0) s).symm)
        (fun _ => rfl) _

end SymPlGH.Bridge
