module

public import SymPlGH.Evaluation.Odd.Structure.OuterConjCharts
public import SymPlGH.Evaluation.Odd.Structure.FineCopyBank
public import SymPlGH.Evaluation.Odd.Structure.FineFamily
public import SymPlGH.Problem.Masked.MaskedFineFourCycle
public import SymPlGH.Problem.Placed.PlacedDoubleFineCycle
public import SymPlGH.Problem.Native.NativeExchangeBraid
public import SymPlGH.Evaluation.Odd.Fine.SHostLaws
public import SymPlGH.Core.ProbeHalfBraidRestriction

/-!
# The Step-2 braid of the S-host (Section 13)

See Section 13.

* `braid_of_probeHalfBraid`: the coefficient half-braid `ProbeHalfBraid s r u` is the matrix braid;
* `fineFourCycle_eq_fourCycleS`: the four-cycle placed on the fine carrier at the charts `(L J_L, K)` is
  `S` (Lemma 15.16);
* `transitS_blocks`, `fourCycleS_blocks`, `transitS_mem_bank`, `exists_transitExchange`,
  `exists_fourCycleExchange`: `S` and `T` are placed exchanges of `D_L` and `A_R` with their COPY and
  unit laws; `T^*` is the reflected exchange of `T`;
* `braid_of_fineSelfPassage`, `SupportFinePalette.braid`: the braid from the half-braid of the three
  placed exchanges at finite raw type (`NativeProbeExchange.probeHalfBraid_of_finiteRays`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Positions SymPlGH.TwoSorted
  SymPlGH.TwoSorted.MaskedDoubleHadamardForm
open scoped ComplexConjugate

section Index

open SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine
open scoped Kronecker

variable {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

/-- Entry formula for the left side of the Step-2 braid identity as a triple sum over intermediate
    indices. -/
theorem braidLHS_apply (r : Matrix (X × X) (X × X) ℂ) (s : Matrix (Y × X) (X × Y) ℂ)
    (u : Matrix (X × Y) (Y × X) ℂ) (a2 : X) (y3 : Y) (b3 : X) (a : X) (y : Y) (b : X) :
    (((1 : Matrix X X ℂ) ⊗ₖ s) * (Carrier.assocMat X X Y)ᴴ * (r ⊗ₖ (1 : Matrix Y Y ℂ)) *
      Carrier.assocMat X X Y * ((1 : Matrix X X ℂ) ⊗ₖ u)) (a2, (y3, b3)) (a, (y, b)) =
      ∑ b2 : X, ∑ y1 : Y, ∑ b1 : X, s (y3, b3) (b2, y1) * (r (a2, b2) (a, b1) * u (b1, y1) (y, b)) := by
  simp only [Matrix.mul_assoc]
  rw [oneKronMul_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun b2 _ => Finset.sum_congr rfl fun y1 _ => ?_
  rw [assocAdjMul_apply, kronOneMul_apply, Fintype.sum_prod_type, Finset.mul_sum]
  rw [Finset.sum_eq_single a]
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b1 _ => ?_
    rw [Carrier.assocMat_mul_apply]
    simp [kroneckerMap_apply]
  · intro a' _ ha'
    simp [Carrier.assocMat_mul_apply, kroneckerMap_apply, Matrix.one_apply, ha']
  · simp

/-- Entry formula for the right side of the Step-2 braid identity as a triple sum over intermediate
    indices. -/
theorem braidRHS_apply (r : Matrix (X × X) (X × X) ℂ) (s : Matrix (Y × X) (X × Y) ℂ)
    (u : Matrix (X × Y) (Y × X) ℂ) (a3 : X) (y3 : Y) (b2 : X) (a : X) (y : Y) (b : X) :
    ((Carrier.assocMat X Y X)ᴴ * (u ⊗ₖ (1 : Matrix X X ℂ)) * Carrier.assocMat Y X X *
      ((1 : Matrix Y Y ℂ) ⊗ₖ r) * (Carrier.assocMat Y X X)ᴴ * (s ⊗ₖ (1 : Matrix X X ℂ)) *
      Carrier.assocMat X Y X) (a3, (y3, b2)) (a, (y, b)) =
      ∑ y1 : Y, ∑ a2 : X, ∑ a1 : X, u (a3, y3) (y1, a2) * (r (a2, b2) (a1, b) * s (y1, a1) (a, y)) := by
  simp only [Matrix.mul_assoc]
  rw [assocAdjMul_apply, kronOneMul_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun y1 _ => Finset.sum_congr rfl fun a2 _ => ?_
  rw [Carrier.assocMat_mul_apply, oneKronMul_apply, Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a1 _ => ?_
  rw [Finset.mul_sum, Finset.sum_eq_single b]
  · rw [assocAdjMul_apply, kronOneMul_apply, Fintype.sum_prod_type, Finset.sum_eq_single a]
    · rw [Finset.sum_eq_single y]
      · simp [Carrier.assocMat]
      · intro y' _ hy'; simp [Carrier.assocMat, hy']
      · simp
    · intro a' _ ha'
      refine Finset.sum_eq_zero fun y' _ => ?_
      simp [Carrier.assocMat, ha']
    · simp
  · intro b' _ hb'
    rw [assocAdjMul_apply, kronOneMul_apply]
    simp [Carrier.assocMat, hb']
  · simp

/-- **The braid of the S-host from the half-braid of its three exchanges**: the coefficient form
`ProbeHalfBraid s r u` (exchange `s` of the two strands, passages `r` and `u` of the host) is the
matrix braid `(1 ⊗ s)(r ⊗ 1)(1 ⊗ u) = (u ⊗ 1)(1 ⊗ r)(s ⊗ 1)` on `X ⊗ Y ⊗ X`. -/
theorem braid_of_probeHalfBraid {r : Matrix (X × X) (X × X) ℂ} {s : Matrix (Y × X) (X × Y) ℂ}
    {u : Matrix (X × Y) (Y × X) ℂ} (h : ProbeHalfBraid s r u) :
    ((1 : Matrix X X ℂ) ⊗ₖ s) * (Carrier.assocMat X X Y)ᴴ * (r ⊗ₖ (1 : Matrix Y Y ℂ)) *
        Carrier.assocMat X X Y * ((1 : Matrix X X ℂ) ⊗ₖ u) =
      (Carrier.assocMat X Y X)ᴴ * (u ⊗ₖ (1 : Matrix X X ℂ)) * Carrier.assocMat Y X X *
        ((1 : Matrix Y Y ℂ) ⊗ₖ r) * (Carrier.assocMat Y X X)ᴴ * (s ⊗ₖ (1 : Matrix X X ℂ)) *
        Carrier.assocMat X Y X := by
  ext ⟨a2, y3, b3⟩ ⟨a, y, b⟩
  rw [braidLHS_apply, braidRHS_apply]
  have e := congrFun (congrFun (h a b3 y y3) a2) b
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, passageBlock,
    Fintype.sum_prod_type] at e
  convert e using 1
  · simp only [Finset.mul_sum]
  · refine Finset.sum_congr rfl fun y1 _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a1 _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a2' _ => ?_
    ring


end Index

section Bridge

variable {q : ℕ} {H : Matrix (Fin q) (Fin q) ℂ} {S : Finset (Fin q)}
  (C : MaskedHadamardClassNumbering H S) (F : MaskedDoubleHadamardForm C) (hadamard : H.IsHadamard)
  [Nonempty S]

include C in
/-- The square of the flat normalizing scalar `1/√q` times the number of cosets `q/|S|` is `1/|S|`. -/
theorem flatScale_sq :
    ((((Real.sqrt (Fintype.card (Fin q) : ℝ))⁻¹ : ℝ) : ℂ)) ^ 2 *
        (Fintype.card (Fin (Fintype.card (Fin q) / S.card)) : ℂ) = (Fintype.card S : ℂ)⁻¹ := by
  have hq := card_eq_card_mul C.column
  have hD : (Fintype.card (Fin (Fintype.card (Fin q) / S.card)) : ℂ) ≠ 0 := by
    have : Nonempty (Fin (Fintype.card (Fin q) / S.card)) := ⟨C.referenceClass⟩
    exact Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hS : (Fintype.card S : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hsq : ((((Real.sqrt (Fintype.card (Fin q) : ℝ))⁻¹ : ℝ) : ℂ)) ^ 2 = (Fintype.card (Fin q) : ℂ)⁻¹ := by
    rw [← Complex.ofReal_pow, inv_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    push_cast
    rfl
  rw [hsq, hq]
  field_simp

/-- **The four-cycle of the core on the original fine carrier is the four-cycle `S` of the S-host**:
`fineFourCycle = fourCycleS` (Lemma 15.16). -/
theorem fineFourCycle_eq_fourCycleS : F.fineFourCycle = fourCycleS C F hadamard := by
  ext ⟨z, l'⟩ ⟨l, y⟩
  simp only [fourCycleS, map_apply, transitS_apply]
  rw [show (sFlat C F hadamard).transit (C.column z, l') (l, C.column y) = _ from
    FlatForm.transit_apply _ (C.column y).1 (C.column z).1 (C.column y).2 (C.column z).2 l' l]
  simp only [fineFourCycle, of_apply]
  have hA : (sFlat C F hadamard).A = F.columnFactor := rfl
  have hc : ((sFlat C F hadamard).c : ℂ) = (((Real.sqrt (Fintype.card (Fin q) : ℝ))⁻¹ : ℝ) : ℂ) := rfl
  rw [hA, hc, flatScale_sq C]
  split_ifs with h
  · rw [h]
    simp only [star_mul', star_inv₀, star_natCast, Complex.star_def, Complex.conj_conj]
    ring
  · simp


end Bridge

section Laws

variable {I : Type} [Fintype I] [DecidableEq I] {H : Matrix I I ℂ} {S' : Finset I}
  (C : MaskedHadamardClassNumbering H S') (F : MaskedDoubleHadamardForm C) (hadamard : H.IsHadamard)
  [Nonempty S']

/-- The blocks of the second probe exchange of the transit matrix `S` are orthogonal idempotents. -/
theorem transitS_second_mul (k b c : I) :
    passageBlock (secondProbeExchange (transitS C F hadamard)) k b *
        passageBlock (secondProbeExchange (transitS C F hadamard)) k c =
      if b = c then passageBlock (secondProbeExchange (transitS C F hadamard)) k b else 0 := by
  ext a a''
  rw [Matrix.mul_apply]
  simp only [passageBlock, secondProbeExchange, Matrix.submatrix_apply, Equiv.prodComm_apply,
    Prod.swap_prod_mk, transitS_apply]
  have h := (sFlat C F hadamard).transit_mul_outer (C.column k) (C.column c) (C.column b) a'' a
  simp only [C.column.injective.eq_iff] at h
  rw [show (∑ a', (sFlat C F hadamard).transit (C.column k, a) (a', C.column b) *
      (sFlat C F hadamard).transit (C.column k, a') (a'', C.column c)) =
      ∑ a', (sFlat C F hadamard).transit (C.column k, a') (a'', C.column c) *
      (sFlat C F hadamard).transit (C.column k, a) (a', C.column b) from
    Finset.sum_congr rfl fun _ _ => mul_comm _ _, h]
  by_cases hbc : b = c
  · subst hbc; simp [passageBlock, transitS_apply]
  · simp [hbc, Ne.symm hbc]

/-- The transit matrix `S` and its second probe exchange both have checkerboard block projections. -/
theorem transitS_blocks :
    CheckerboardBlockProjections (transitS C F hadamard) ∧
      CheckerboardBlockProjections (secondProbeExchange (transitS C F hadamard)) := by
  have iso := transitS_isometry C F hadamard
  have coiso := transitS_coisometry C F hadamard
  have copyL : MatrixPassNatural (successiveCablePassage (transitS C F hadamard) (transitS C F hadamard))
      (transitS C F hadamard) (coordinateCopy (C := S'))ᴴ :=
    (matrixPassNatural_copyProduct_iff _).mpr (transitS_mul_fine C F hadamard)
  have copyR := (matrixPassNatural_copyProduct_iff _).mpr (transitS_second_mul C F hadamard)
  have sw := reindexPassage_unitary (Equiv.prodComm S' I) (Equiv.prodComm I S') (transitS C F hadamard) iso coiso
  refine ⟨checkerboardBlockProjections_of_unitary_blocks _ iso coiso
      (fun b a => (passageBlock_projection_of_copyNatural _ coiso copyL b a).1)
      (fun b a => (passageBlock_projection_of_copyNatural _ coiso copyL b a).2),
    checkerboardBlockProjections_of_unitary_blocks _ sw.1 sw.2
      (fun b a => (passageBlock_projection_of_copyNatural _ sw.2 copyR b a).1)
      (fun b a => (passageBlock_projection_of_copyNatural _ sw.2 copyR b a).2)⟩

/-- Entrywise conjugation preserves the property of having checkerboard block projections. -/
theorem blocks_map_star {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    {T : Matrix (B × A) (A × B) ℂ} (blocks : CheckerboardBlockProjections T) :
    CheckerboardBlockProjections (T.map (starRingEnd ℂ)) := by
  have adjoint {X Y : Type} (Q : Matrix X Y ℂ) : (Q.map (starRingEnd ℂ))ᴴ = Qᴴ.map (starRingEnd ℂ) :=
    (Matrix.conjTranspose_map (starRingEnd ℂ) (fun _ => rfl)).symm
  have identity {X : Type} [DecidableEq X] : (1 : Matrix X X ℂ).map (starRingEnd ℂ) = 1 :=
    Matrix.map_one (starRingEnd ℂ) (map_zero _) (map_one _)
  apply checkerboardBlockProjections_of_unitary_blocks
  · rw [adjoint, ← Matrix.map_mul, blocks.unitary.1, identity]
  · rw [adjoint, ← Matrix.map_mul, blocks.unitary.2, identity]
  · intro a b
    change ((passageBlock T a b).map (starRingEnd ℂ))ᴴ = (passageBlock T a b).map (starRingEnd ℂ)
    rw [adjoint, (blocks.hermitian a b).eq]
  · intro a b
    change (passageBlock T a b).map (starRingEnd ℂ) * (passageBlock T a b).map (starRingEnd ℂ) =
      (passageBlock T a b).map (starRingEnd ℂ)
    rw [← Matrix.map_mul, (blocks.idempotent a b).eq]

/-- The four-cycle of the S-host and its second probe exchange have checkerboard block projections. -/
theorem fourCycleS_blocks :
    CheckerboardBlockProjections (fourCycleS C F hadamard) ∧
      CheckerboardBlockProjections (secondProbeExchange (fourCycleS C F hadamard)) := by
  obtain ⟨tL, tR⟩ := transitS_blocks C F hadamard
  exact ⟨blocks_map_star tL, blocks_map_star tR⟩

end Laws

section Exchange

open SymPlGH.TwoSorted.FieldReaderCycle (leftColourEmbedding controlEmbedding)
open SymPlGH.TwoSorted.MarkedRectangularOperator
open SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine
open scoped Kronecker

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P} {S : Finset (Fin q)}

local notation "emb" => P.field.complexEmbedding
local notation "Hm" => (Matrix.of fun i j : Fin q => P.field.complexEmbedding (P.block i j))
local notation "L" => physicalPinChart (leftColourEmbedding q q)
local notation "K" => physicalPinChart (controlEmbedding q q)
local notation "ls" => (fun _ : Fin 1 => false)
local notation "rs" => (fun _ : Fin 1 => true)
local notation "zero" => (0 : Fin 1 → R.PortCurrent)

/-- Entrywise conjugation commutes with ordered product charts. -/
theorem orderedProductChart_map_star {X Y : Type} {l r n m : ℕ}
    (J : Matrix (Fin n → Fin l ⊕ Fin r) X ℂ) (K' : Matrix (Fin m → Fin l ⊕ Fin r) Y ℂ) :
    (orderedProductChart J K').map (starRingEnd ℂ) =
      orderedProductChart (J.map (starRingEnd ℂ)) (K'.map (starRingEnd ℂ)) := by
  ext a ⟨x, y⟩
  exact star_mul' _ _

/-- The control pin chart has real entries. -/
theorem controlPinChart_real : (K).map (starRingEnd ℂ) = K := by
  ext a i
  simp [physicalPinChart, apply_ite]

/-- **The transition `T` placed between `D_L` and `A_R`.** -/
theorem transitS_mem_bank
    {C : MaskedHadamardClassNumbering Hm S} [Nonempty S]
    (QL : PlacedFineClassProjection R C) (F : MaskedDoubleHadamardForm C)
    (hadamard : Matrix.IsHadamard Hm) (M : MarkedMirrorPlacement R)
    (power : ∀ a b, P.block a b ^ M.period = 1)
    (edge : ∀ a b, emb (P.block a b ^ (M.period - 1)) = star (emb (P.block a b)))
    (left : ∀ i a, emb (P.leftFields.get (M.leftLabel i) a) = star (emb (P.leftFields.get i a)))
    (right : ∀ i b, emb (P.rightFields.get (M.rightLabel i) b) = star (emb (P.rightFields.get i b)))
    (cj : P.field.K →+* P.field.K) (keep : ∀ a, emb (cj a) = star (emb a))
    (wire : (1 : Matrix (Fin q) (Fin q) ℂ) ∈ R.currentCodeMapBank rs rs zero zero K K) :
    transitS C F hadamard ∈ R.currentCodeMapBank (Fin.append ls rs) (Fin.append rs ls) 0 0
      (orderedProductChart (L * C.fineInclusion) K) (orderedProductChart K (L * C.fineInclusion)) := by
  have raw := QL.paid_fineFourCycle F hadamard M power edge wire
  have actual := R.currentCodeMapBank_conjugate M cj keep edge left right raw
  have lReal : (L * C.fineInclusion).map (starRingEnd ℂ) = L * C.fineInclusion :=
    SymmetricCycleRead.finePhysicalChart_real C (leftColourEmbedding q q)
  have neutral : Fin.append zero zero = (0 : Fin 2 → R.PortCurrent) := by funext i; fin_cases i <;> rfl
  have hT : (F.fineFourCycle).map (starRingEnd ℂ) = transitS C F hadamard := by
    rw [fineFourCycle_eq_fourCycleS C F hadamard, fourCycleS]
    ext i j
    simp
  rw [orderedProductChart_map_star, orderedProductChart_map_star, lReal, controlPinChart_real, neutral,
    neg_zero, hT] at actual
  exact actual

/-- **The transition `T` as a placed exchange of `D_L` and `A_R`**, with its COPY and unit laws. -/
theorem exists_transitExchange
    {C : MaskedHadamardClassNumbering Hm S} [Nonempty S]
    (QL : PlacedFineClassProjection R C) (F : MaskedDoubleHadamardForm C)
    (hadamard : Matrix.IsHadamard Hm) (M : MarkedMirrorPlacement R)
    (power : ∀ a b, P.block a b ^ M.period = 1)
    (edge : ∀ a b, emb (P.block a b ^ (M.period - 1)) = star (emb (P.block a b)))
    (left : ∀ i a, emb (P.leftFields.get (M.leftLabel i) a) = star (emb (P.leftFields.get i a)))
    (right : ∀ i b, emb (P.rightFields.get (M.rightLabel i) b) = star (emb (P.rightFields.get i b)))
    (cj : P.field.K →+* P.field.K) (keep : ∀ a, emb (cj a) = star (emb a))
    (wire : (1 : Matrix (Fin q) (Fin q) ℂ) ∈ R.currentCodeMapBank rs rs zero zero K K) :
    ∃ X : NativeProbeExchange R emb ls rs (L * C.fineInclusion) K, X.exchange = transitS C F hadamard := by
  obtain ⟨B, s, live, read⟩ :=
    transitS_mem_bank QL F hadamard M power edge left right cj keep wire
  obtain ⟨tL, tR⟩ := transitS_blocks C F hadamard
  have units : ProbeExchangeUnits (transitS C F hadamard) := by
    constructor
    · intro a b c
      simpa only [Matrix.sum_apply, Matrix.one_apply, passageBlock] using congrFun₂ (tL.rowSum b) a c
    · intro a b c
      simpa only [Matrix.sum_apply, Matrix.one_apply, passageBlock, secondProbeExchange,
        Matrix.submatrix_apply, Equiv.prodComm_apply, Prod.swap_prod_mk] using congrFun₂ (tR.rowSum a) b c
  exact ⟨⟨transitS C F hadamard, tL.unitary.1, tL.unitary.2,
    (matrixPassNatural_copyProduct_iff _).mpr tL.rowProduct,
    (matrixPassNatural_copyProduct_iff _).mpr tR.rowProduct, units, B, s, live, read⟩, rfl⟩

/-- **The four-cycle `S` as a placed exchange of `D_L` and `A_R`**, with its COPY and unit laws. -/
theorem exists_fourCycleExchange
    {C : MaskedHadamardClassNumbering Hm S} [Nonempty S]
    (QL : PlacedFineClassProjection R C) (F : MaskedDoubleHadamardForm C)
    (hadamard : Matrix.IsHadamard Hm) (M : MarkedMirrorPlacement R)
    (power : ∀ a b, P.block a b ^ M.period = 1)
    (edge : ∀ a b, emb (P.block a b ^ (M.period - 1)) = star (emb (P.block a b)))
    (wire : (1 : Matrix (Fin q) (Fin q) ℂ) ∈ R.currentCodeMapBank rs rs zero zero K K) :
    ∃ X : NativeProbeExchange R emb ls rs (L * C.fineInclusion) K, X.exchange = fourCycleS C F hadamard := by
  have raw := QL.paid_fineFourCycle F hadamard M power edge wire
  have neutral : Fin.append zero zero = (0 : Fin 2 → R.PortCurrent) := by funext i; fin_cases i <;> rfl
  rw [neutral, fineFourCycle_eq_fourCycleS C F hadamard] at raw
  obtain ⟨B, s, live, read⟩ := raw
  obtain ⟨tL, tR⟩ := fourCycleS_blocks C F hadamard
  have units : ProbeExchangeUnits (fourCycleS C F hadamard) := by
    constructor
    · intro a b c
      simpa only [Matrix.sum_apply, Matrix.one_apply, passageBlock] using congrFun₂ (tL.rowSum b) a c
    · intro a b c
      simpa only [Matrix.sum_apply, Matrix.one_apply, passageBlock, secondProbeExchange,
        Matrix.submatrix_apply, Equiv.prodComm_apply, Prod.swap_prod_mk] using congrFun₂ (tR.rowSum a) b c
  exact ⟨⟨fourCycleS C F hadamard, tL.unitary.1, tL.unitary.2,
    (matrixPassNatural_copyProduct_iff _).mpr tL.rowProduct,
    (matrixPassNatural_copyProduct_iff _).mpr tR.rowProduct, units, B, s, live, read⟩, rfl⟩

/-- **The Step-2 braid of the S-host (for Lemma 13.28)** for a fine self-passage `R_L`
placed on `D_L`: `(1 ⊗ S)(R_L ⊗ 1)(1 ⊗ T^*) = (T^* ⊗ 1)(1 ⊗ R_L)(S ⊗ 1)` on `D_L ⊗ A_R ⊗ D_L`, from the
half-braid of the three placed exchanges at finite raw type. -/
theorem braid_of_fineSelfPassage
    {C : MaskedHadamardClassNumbering Hm S} [Nonempty S]
    (QL : PlacedFineClassProjection R C) (F : MaskedDoubleHadamardForm C)
    (hadamard : Matrix.IsHadamard Hm) (M : MarkedMirrorPlacement R) (positive : 0 < q)
    (power : ∀ a b, P.block a b ^ M.period = 1)
    (edge : ∀ a b, emb (P.block a b ^ (M.period - 1)) = star (emb (P.block a b)))
    (left : ∀ i a, emb (P.leftFields.get (M.leftLabel i) a) = star (emb (P.leftFields.get i a)))
    (right : ∀ i b, emb (P.rightFields.get (M.rightLabel i) b) = star (emb (P.rightFields.get i b)))
    (cj : P.field.K →+* P.field.K) (keep : ∀ a, emb (cj a) = star (emb a))
    {p : Fin 1 → Bool} {J : Matrix (Fin 1 → Fin q ⊕ Fin q) S ℂ} (hp : p = ls)
    (hJ : J = L * C.fineInclusion) (G : NativeProbeExchange R emb p p J J)
    (copyA : coordinateCopy (C := S) ∈ R.currentCodeMapBank p (Fin.append p p) 0 (Fin.append 0 0) J
      (orderedProductChart J J))
    (wireA : (1 : Matrix S S ℂ) ∈ R.currentCodeMapBank p p 0 0 J J)
    (copyB : coordinateCopy (C := Fin q) ∈ R.currentCodeMapBank rs (Fin.append rs rs) 0 (Fin.append 0 0) K
      (orderedProductChart K K))
    (finite : (ResidueBoundaryGadget.rays R
      (operatorContour (fiveRailWord ls rs ls) (fiveRailWord ls rs ls))).Finite) :
    ((1 : Matrix S S ℂ) ⊗ₖ fourCycleS C F hadamard) * (Carrier.assocMat S S (Fin q))ᴴ *
        (G.exchange ⊗ₖ (1 : Matrix (Fin q) (Fin q) ℂ)) * Carrier.assocMat S S (Fin q) *
        ((1 : Matrix S S ℂ) ⊗ₖ (transitS C F hadamard)ᴴ) =
      (Carrier.assocMat S (Fin q) S)ᴴ * ((transitS C F hadamard)ᴴ ⊗ₖ (1 : Matrix S S ℂ)) *
        Carrier.assocMat (Fin q) S S * ((1 : Matrix (Fin q) (Fin q) ℂ) ⊗ₖ G.exchange) *
        (Carrier.assocMat (Fin q) S S)ᴴ * (fourCycleS C F hadamard ⊗ₖ (1 : Matrix S S ℂ)) *
        Carrier.assocMat S (Fin q) S := by
  subst hp
  subst hJ
  have : Nonempty (Fin q) := ⟨⟨0, positive⟩⟩
  have wire := R.paid_neutralRightBankIdentity M positive power hadamard
  obtain ⟨Fs, hFs⟩ := exists_fourCycleExchange QL F hadamard M power edge wire
  obtain ⟨FT, hFT⟩ := exists_transitExchange QL F hadamard M power edge left right cj keep wire
  have jIso : (L * C.fineInclusion)ᴴ * (L * C.fineInclusion) = 1 := by
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (physicalPinChart (leftColourEmbedding q q))ᴴ, physicalPinChart_isometry,
      Matrix.one_mul, C.fineInclusion_isometry]
  have kIso := physicalPinChart_isometry (controlEmbedding q q)
  have h := Fs.probeHalfBraid_of_finiteRays G (FT.inverse M cj keep edge left right) jIso kIso jIso
    copyA copyB wireA wire wireA M edge left right cj keep finite
  have hE : (FT.inverse M cj keep edge left right).exchange = (transitS C F hadamard)ᴴ := by
    rw [← hFT]
    rfl
  rw [hFs, hE] at h
  exact braid_of_probeHalfBraid h

/-- `braid_of_fineSelfPassage` for class charts of a matrix equal to the core. -/
theorem braid_of_fineSelfPassage_of_core {H : Matrix (Fin q) (Fin q) ℂ} (hcore : Hm = H)
    {C : MaskedHadamardClassNumbering H S} [Nonempty S] (F : MaskedDoubleHadamardForm C)
    (hadamard : H.IsHadamard)
    (mk : ∀ C' : MaskedHadamardClassNumbering Hm S, MaskedDoubleHadamardForm C' →
      Nonempty (PlacedFineClassProjection R C'))
    (M : MarkedMirrorPlacement R) (positive : 0 < q)
    (power : ∀ a b, P.block a b ^ M.period = 1)
    (edge : ∀ a b, emb (P.block a b ^ (M.period - 1)) = star (emb (P.block a b)))
    (left : ∀ i a, emb (P.leftFields.get (M.leftLabel i) a) = star (emb (P.leftFields.get i a)))
    (right : ∀ i b, emb (P.rightFields.get (M.rightLabel i) b) = star (emb (P.rightFields.get i b)))
    (cj : P.field.K →+* P.field.K) (keep : ∀ a, emb (cj a) = star (emb a))
    {p : Fin 1 → Bool} {J : Matrix (Fin 1 → Fin q ⊕ Fin q) S ℂ} (hp : p = ls)
    (hJ : J = L * (hadamardClassIncidence :
      Matrix (Fin (Fintype.card (Fin q) / S.card) × S) S ℂ).submatrix C.row (Equiv.refl _)) (G : NativeProbeExchange R emb p p J J)
    (copyA : coordinateCopy (C := S) ∈ R.currentCodeMapBank p (Fin.append p p) 0 (Fin.append 0 0) J
      (orderedProductChart J J))
    (wireA : (1 : Matrix S S ℂ) ∈ R.currentCodeMapBank p p 0 0 J J)
    (copyB : coordinateCopy (C := Fin q) ∈ R.currentCodeMapBank rs (Fin.append rs rs) 0 (Fin.append 0 0) K
      (orderedProductChart K K))
    (finite : (ResidueBoundaryGadget.rays R
      (operatorContour (fiveRailWord ls rs ls) (fiveRailWord ls rs ls))).Finite) :
    ((1 : Matrix S S ℂ) ⊗ₖ fourCycleS C F hadamard) * (Carrier.assocMat S S (Fin q))ᴴ *
        (G.exchange ⊗ₖ (1 : Matrix (Fin q) (Fin q) ℂ)) * Carrier.assocMat S S (Fin q) *
        ((1 : Matrix S S ℂ) ⊗ₖ (transitS C F hadamard)ᴴ) =
      (Carrier.assocMat S (Fin q) S)ᴴ * ((transitS C F hadamard)ᴴ ⊗ₖ (1 : Matrix S S ℂ)) *
        Carrier.assocMat (Fin q) S S * ((1 : Matrix (Fin q) (Fin q) ℂ) ⊗ₖ G.exchange) *
        (Carrier.assocMat (Fin q) S S)ᴴ * (fourCycleS C F hadamard ⊗ₖ (1 : Matrix S S ℂ)) *
        Carrier.assocMat S (Fin q) S := by
  subst hcore
  obtain ⟨QL⟩ := mk C F
  exact braid_of_fineSelfPassage QL F hadamard M positive power edge left right cj keep hp hJ G copyA wireA
    copyB finite

end Exchange

section Palette

open SymPlGH.TwoSorted.FieldReaderCycle (leftColourEmbedding controlEmbedding)
open SymPlGH.TwoSorted.MarkedRectangularOperator
open SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine
open scoped Kronecker

variable {q : ℕ}

/-- **The Step-2 braid of the S-host at a fine palette of a support pair (for Lemma 13.28)**: for a
fine family whose left chart is the class chart of `C_R`, the exchange `R_L` of the left fine strand,
the four-cycle `S` and `T^*` satisfy the braid on `D_L ⊗ A_R ⊗ D_L`. -/
theorem SupportFinePalette.braid {H : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)}
    (X : SupportFinePalette H S T) (CR : MaskedHadamardClassNumbering H S)
    (FR : MaskedDoubleHadamardForm CR) (hadamard : H.IsHadamard) [Nonempty S]
    (F : NativeNeutralProbeFamily X.palette (FineProbeLabel S T)) (h1 : F.shore = id)
    (h2 : F.chart false = physicalPinChart (leftColourEmbedding q q) * (hadamardClassIncidence :
      Matrix (Fin (Fintype.card (Fin q) / S.card) × S) S ℂ).submatrix CR.row (Equiv.refl _)) :
    ((1 : Matrix S S ℂ) ⊗ₖ fourCycleS CR FR hadamard) * (Carrier.assocMat S S (Fin q))ᴴ *
        ((F.exchange false false).exchange ⊗ₖ (1 : Matrix (Fin q) (Fin q) ℂ)) *
        Carrier.assocMat S S (Fin q) * ((1 : Matrix S S ℂ) ⊗ₖ (transitS CR FR hadamard)ᴴ) =
      (Carrier.assocMat S (Fin q) S)ᴴ * ((transitS CR FR hadamard)ᴴ ⊗ₖ (1 : Matrix S S ℂ)) *
        Carrier.assocMat (Fin q) S S * ((1 : Matrix (Fin q) (Fin q) ℂ) ⊗ₖ (F.exchange false false).exchange) *
        (Carrier.assocMat (Fin q) S S)ᴴ * (fourCycleS CR FR hadamard ⊗ₖ (1 : Matrix S S ℂ)) *
        Carrier.assocMat S (Fin q) S := by
  have positive : 0 < q := (Nat.zero_le _).trans_lt (Classical.arbitrary S).val.isLt
  obtain ⟨Gr⟩ := nonempty_placedMaskedReturn (R := X.palette) X.common X.periodic X.maskR X.placedMaskR S
    X.readMaskR
  have copyA := F.copy false
  have wireA := F.wire false
  have hp : (fun _ : Fin 1 => F.shore false) = (fun _ : Fin 1 => false) := by
    funext i
    simp [h1]
  have copyB := SymPlGH.Evaluation.Odd.SupportFinePalette.right_copy X
  exact braid_of_fineSelfPassage_of_core X.core FR hadamard
    (fun C' F' => Gr.nonempty_fineClassProjection C' F' X.hadamard X.mirror X.edge X.left X.right)
    X.mirror positive X.power X.edge X.left X.right X.conj X.keep hp h2 (F.exchange false false) copyA wireA
    copyB (X.finite _)

end Palette

end SymPlGH.Evaluation.Odd
