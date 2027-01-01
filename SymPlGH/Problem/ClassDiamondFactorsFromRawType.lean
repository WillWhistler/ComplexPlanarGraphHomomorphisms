module

public import SymPlGH.Problem.Native.NativeClassDiamondRawType
public import SymPlGH.Problem.ClassDiamondPhysicalExtraction
public import SymPlGH.Problem.PoweredHadamardBlowupFibres
public import SymPlGH.Problem.WeightedSupportHadamard

/-!
# Local Hadamard factors at finite native raw type

The actual diamond saturates the restricted pairings jointly.
Each powered column class then has the restricted Hadamard table
on its own original columns, with the same row relation at every
class. The class-diamond factorization consumes them.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open SymPlGH
open scoped Classical BigOperators Matrix

variable {q : ℕ} {P : Presentation q q} (R : ResiduePalette P)

set_option Elab.async false in
set_option backward.isDefEq.respectTransparency false in
/-- The two powered charts and one literal opposite diamond supply
the same partition of the physical rows on every powered column
class. The inside Hadamard has the original powered class width. -/
theorem exists_classDiamondFactorization_of_finiteRawType_withOuterPeriod
    (H : Matrix (Fin q) (Fin q) ℂ) (hadamard : H.IsHadamard) (qPositive : 0 < q)
    (read : ∀ i x, P.field.complexEmbedding (P.block x i) = H i x)
    (power period : ℕ) (positive : 0 < period) (roots : ∀ i x, H i x ^ period = 1)
    (leftPeriod : R.leftOrder ∣ period) (rightPeriod : R.rightOrder ∣ period)
    (B : HadamardBlowup (fun i j => H i j ^ power))
    (Bt : HadamardBlowup (fun i j => H j i ^ power))
    (onto : Function.Surjective B.rowClass)
    (finite : (ResidueBoundaryGadget.rays R (fun _ : Fin 2 => true)).Finite) :
    ∃ D : ClassDiamondFactorization (t := B.order) (b := B.columnMultiplicity) H power,
      ∀ rootPeriod : ℕ, (∀ i j, H i j ^ rootPeriod = 1) →
        ∀ r i w, D.outer r i w ^ rootPeriod = 1 := by
  let t := B.order
  let b := B.columnMultiplicity
  let base : Fin q := ⟨0,qPositive⟩
  let : Nonempty (Fin t) := ⟨B.columnClass base⟩
  have tPositive : 0 < t := (Nat.zero_le _).trans_lt (B.columnClass base).isLt
  have bPositive : 0 < b := B.columnMultiplicity_pos qPositive
  have proportional (x y : Fin q) (same : B.columnClass x = B.columnClass y) :
      ∃ u : ℂ, u ∈ unitary ℂ ∧ ∀ i, H i y ^ power = u * H i x ^ power :=
    B.columnProportional_of_sameClass y x same.symm
  have orthogonal (x y : Fin q) (apart : B.columnClass x ≠ B.columnClass y) :
      poweredColumnPairing H power x y = 0 := by
    have diff : Bt.rowClass y ≠ Bt.rowClass x := fun equal => apart
      ((B.columnClass_eq_iff_proportional onto y x).mpr ((Bt.rowClass_eq_iff_proportional y x).mp equal)).symm
    have pair : poweredColumnPairing H power x y = complexRowPairing (fun i j => H j i ^ power) y x :=
      Finset.sum_congr rfl (fun _ _ => mul_comm _ _)
    exact pair.trans (Bt.pairing_of_distinct_rows y x diff)
  have saturated := restrictedPairings_saturated_of_finiteRawType R H hadamard read power period positive roots
    leftPeriod rightPeriod B.columnClass b bPositive B.columnCard proportional orthogonal finite
  obtain ⟨columns,columnRead⟩ := B.exists_columnFibreIndex
  have total : q = t * b := by simpa only [Fintype.card_fin,Fintype.card_prod] using Fintype.card_congr columns
  have quotient : q / b = t := by rw [total,Nat.mul_div_cancel _ bPositive]
  let : DecidableEq (Fin t) := fun u v => Classical.propDecidable (u = v)
  let sites (w : Fin t) := Finset.univ.filter (fun y => B.columnClass y = w)
  let index (w : Fin t) : Fin b ≃ sites w := {
    toFun y := ⟨columns.symm (w,y),Finset.mem_filter.mpr ⟨Finset.mem_univ _,by
      rw [← columnRead,columns.apply_symm_apply]⟩⟩
    invFun y := (columns y.val).2
    left_inv y := by simp only [columns.apply_symm_apply]
    right_inv y := by
      have h : (columns y.val).1 = w := (columnRead _).trans (Finset.mem_filter.mp y.property).2
      apply Subtype.ext
      have pair : (w,(columns y.val).2) = columns y.val := Prod.ext h.symm rfl
      exact (congrArg columns.symm pair).trans (columns.symm_apply_apply y.val) }
  have siteCount (w : Fin t) : (sites w).card = b := by
    rw [← Fintype.card_coe,(Fintype.card_congr (index w)).symm,Fintype.card_fin]
  have mass (w : Fin t) : (∑ _ : sites w, (1 : ℝ)) = b := by simp [siteCount]
  have massPositive (w : Fin t) : 0 < ∑ _ : sites w, (1 : ℝ) := by
    rw [mass]
    exact Nat.cast_pos.mpr bPositive
  have pairRead (w : Fin t) (i j : Fin q) :
      weightedSupportPairing Hᵀ (sites w) (fun _ => 1) i j = classRowPairing H B.columnClass w i j := by
    simp only [weightedSupportPairing,Complex.ofReal_one,Matrix.transpose_apply,one_mul,classRowPairing]
    exact (Finset.sum_subtype (sites w) (fun _ => Iff.rfl) (fun x => H i x * star (H j x))).symm
  have maximal (w : Fin t) (i j : Fin q) (live : weightedSupportPairing Hᵀ (sites w) (fun _ => 1) i j ≠ 0) :
      ‖weightedSupportPairing Hᵀ (sites w) (fun _ => 1) i j‖ = ∑ _ : sites w, (1 : ℝ) := by
    rcases saturated i j with zero | full
    · exact (live ((pairRead w i j).trans (zero w))).elim
    · rw [pairRead,mass,full]
  let S (w : Fin t) := selectedSupportColumns Hᵀ (sites w)
  have frame (w : Fin t) := weightedSupport_hadamardClass_of_saturatedPairings Hᵀ hadamard.transpose
    (sites w) (fun _ => 1) (fun _ => one_pos) (massPositive w) (maximal w)
  choose phase label phaseNorm phaseRead _ classSize _ coreHadamard using frame
  let classes (w : Fin t) : ProportionalRowClass (S w) ≃ Fin b := (label w).trans (index w).symm
  let rowBlock (w : Fin t) (i : Fin q) : Fin b := classes w (proportionalRowClassOf (S w) i)
  let core (w : Fin t) : Matrix (Fin b) (Fin b) ℂ := fun i j =>
    H (Quotient.out ((classes w).symm i)) (columns.symm (w,j))
  have localHadamard (w : Fin t) : (core w).IsHadamard :=
    (coreHadamard w).transpose.reindex (index w).symm (index w).symm
  have samePair (w : Fin t) (i j : Fin q) : rowBlock w i = rowBlock w j ↔
      classRowPairing H B.columnClass w i j ≠ 0 := by
    let : Nonempty (sites w) := ⟨index w ⟨0,bPositive⟩⟩
    have unit (x : sites w) (y : Fin q) : ‖Hᵀ x.val y‖ = 1 :=
      Complex.norm_eq_one_of_pow_eq_one (roots y x.val) positive.ne'
    have maximalIff := weightedSupportPairing_norm_eq_mass_iff Hᵀ (sites w) (fun _ => 1)
      (fun _ => one_pos) unit i j
    rw [pairRead,mass] at maximalIff
    change classes w (proportionalRowClassOf (S w) i) = classes w (proportionalRowClassOf (S w) j) ↔ _
    rw [(classes w).injective.eq_iff]
    change (Quotient.mk (proportionalRowsSetoid (S w)) i = Quotient.mk _ j) ↔ _
    rw [Quotient.eq]
    change FlatRowsProportional (selectedSupportColumns Hᵀ (sites w)) i j ↔ _
    rw [← maximalIff]
    constructor
    · intro moduli zero
      rw [zero,norm_zero] at moduli
      exact (Nat.cast_ne_zero.mpr bPositive.ne') moduli.symm
    · intro live
      have full := (maximal w i j ((pairRead w i j).symm ▸ live)).trans (mass w)
      rw [pairRead] at full
      exact full
  have agreement (w z : Fin t) : SamePartition (rowBlock w) (rowBlock z) := by
    intro i j
    rw [samePair,samePair]
    rcases saturated i j with none | full
    · rw [none w,none z]
    · have live (a : Fin t) : classRowPairing H B.columnClass a i j ≠ 0 :=
        norm_ne_zero_iff.mp ((full a).trans_ne (Nat.cast_ne_zero.mpr bPositive.ne'))
      exact ⟨fun _ => live z,fun _ => live w⟩
  let C : ColumnClassHadamardFactors (t := t) (b := b) H power := {
    columns := columns
    rowBlock := rowBlock
    blockSize := fun w c => by
      let raw := (classes w).symm c
      have indexEq : {x // rowBlock w x = c} ≃ {x // proportionalRowClassOf (S w) x = raw} :=
        Equiv.subtypeEquivRight fun _ => (classes w).eq_symm_apply.symm
      rw [Nat.card_congr indexEq,Nat.card_eq_fintype_card]
      have count := classSize w raw
      rw [Fintype.card_fin,siteCount,quotient] at count
      exact count
    rowFactor := phase
    columnFactor := fun _ _ => 1
    rowUnit := fun w i => by
      have live := norm_ne_zero_iff.mp ((phaseNorm w i).trans_ne one_ne_zero)
      exact (isUnit_iff_ne_zero.mpr live).mem_unitary_of_mul_star_self (unitPhase_mul_star _ (phaseNorm w i))
    columnUnit := fun _ _ => one_mem _
    localTable := core
    localHadamard := localHadamard
    rankOnePower := fun w => by
      let start : Fin b := ⟨0,bPositive⟩
      have same (j : Fin b) : B.columnClass (columns.symm (w,start)) = B.columnClass (columns.symm (w,j)) := by
        rw [← columnRead,← columnRead,columns.apply_symm_apply,columns.apply_symm_apply]
      choose shift _ equation using fun j => proportional (columns.symm (w,start)) (columns.symm (w,j)) (same j)
      exact ⟨fun i => core w i start ^ power,shift,fun i j => (equation j _).trans (mul_comm _ _)⟩
    table := fun i w y => by
      rw [mul_one,mul_comm]
      change H i (columns.symm (w,y)) = core w (rowBlock w i) y * phase w i
      unfold core rowBlock
      rw [Equiv.symm_apply_apply]
      exact phaseRead w (index w y) i }
  obtain ⟨D,outerRead⟩ := C.exists_classDiamondFactorization_withOuterRead tPositive bPositive hadamard agreement
  refine ⟨D,?_⟩
  intro rootPeriod fullRoots
  have phasePeriod (w : Fin t) (i : Fin q) : phase w i ^ rootPeriod = 1 := by
    let x := index w ⟨0,bPositive⟩
    have source (i : Fin q) : Hᵀ x.val i ^ rootPeriod = 1 := fullRoots i x.val
    have same := congrArg (· ^ rootPeriod) (phaseRead w x i)
    first | rw [source,mul_pow,source,one_mul] at same | (rw [source] at same; dsimp only at same; rw [mul_pow, source, one_mul] at same)
    exact same.symm
  exact fun r i w => (congrArg (· ^ rootPeriod) (outerRead r i w)).trans (phasePeriod w _)

end SymPlGH.TwoSorted
