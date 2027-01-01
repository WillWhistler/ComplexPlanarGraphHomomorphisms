module

public import SymPlGH.Problem.Placed.PlacedFineCarrierExchange
public import SymPlGH.Problem.Native.NativePaidCutColourExchange

/-!
# Literal exchange of the two original outer classes

The opposite outer class chart is contained in the fine chart.
Place its original class mean on both sides of the fine exchange.
The physical table is the literal exchange on the two outer codes.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option Elab.async false

namespace SymPlGH.TwoSorted

open SymPlGH.CopyPartition Matrix SymPlGH.TwoSorted.MarkedRectangularOperator
open SymPlGH.TwoSorted.FieldReaderCycle (controlEmbedding leftColourEmbedding)
open scoped Classical Matrix Kronecker

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P} {S T : Finset (Fin q)}
local notation "read" => P.field.complexEmbedding
local notation "H" => (Matrix.of fun a b : Fin q => P.field.complexEmbedding (P.block a b))
local notation "Rsite" => (fun _ : Fin 1 => true)
local notation "Lsite" => (fun _ : Fin 1 => false)
local notation "K" => physicalPinChart (controlEmbedding q q)
local notation "L" => physicalPinChart (leftColourEmbedding q q)
local notation "RightCode" => Fin (Fintype.card (Fin q) / S.card)

private theorem inputWord : (![true,false] : Fin 2 → Bool) = Fin.append Rsite Lsite := by
  funext i
  fin_cases i <;> rfl

private theorem outputWord : (![false,true] : Fin 2 → Bool) = Fin.append Lsite Rsite := by
  funext i
  fin_cases i <;> rfl

private theorem neutral_current : (0 : Fin 2 → R.PortCurrent) =
    Fin.append (0 : Fin 1 → R.PortCurrent) (0 : Fin 1 → R.PortCurrent) := by
  funext i
  fin_cases i <;> rfl

private theorem swap_rightChart : swapPacketChart (physicalPinChart (controlEmbedding q q)) = L := by
  ext x i
  change (if (swapPacketPins 1).symm x = (controlEmbedding q q) i then (1 : ℂ) else 0) =
    if x = (leftColourEmbedding q q) i then 1 else 0
  have pins : swapPacketPins 1 (controlEmbedding q q i) = leftColourEmbedding q q i := rfl
  simp only [← pins,Equiv.symm_apply_eq]

private theorem swap_rightClassChart {Y : Type} [Fintype Y] (J : Matrix (Fin q) Y ℂ) :
    swapPacketChart (K * J) = L * J := by
  ext a b
  rw [Matrix.mul_apply]
  change (K * J) ((swapPacketPins 1).symm a) b = _
  rw [Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [← swap_rightChart]
  rfl

/-- The left class mean is the same original paid rectangle
with the shore names exchanged. -/
def PlacedClassMean.leftRectangular (A : PlacedClassMean R.transpose P.transpose.field.complexEmbedding T) :
    UniformNeutralMarkedOperator R false 1 1 :=
  A.rectangular.swapShores

/-- Read the exchanged mean in the original left colour order. -/
theorem PlacedClassMean.leftRectangular_table
    (A : PlacedClassMean R.transpose P.transpose.field.complexEmbedding T)
    (C : MaskedHadamardClassNumbering
      (Matrix.of fun a b : Fin q => P.transpose.field.complexEmbedding (P.transpose.block a b)) T) :
    A.leftRectangular.table.map read = read (A.scalar⁻¹) •
      ((L * C.classInclusion) * (L * C.classInclusion)ᴴ) := by
  let J := K * C.classInclusion
  let I : Matrix (Fin (Fintype.card (Fin q) / T.card)) (Fin (Fintype.card (Fin q) / T.card)) ℂ := 1
  have value : A.rectangular.table.map P.transpose.field.complexEmbedding =
      P.transpose.field.complexEmbedding (A.scalar⁻¹) • (J * I * Jᴴ) := by
    dsimp only [I]
    rw [Matrix.mul_one,PlacedClassMean.rectangular_table C A,show J = K*C.classInclusion from rfl,
      Matrix.conjTranspose_mul]
    simp only [Matrix.mul_assoc]
    rfl
  have swapped := A.rectangular.table_map_swapShores (embed := P.transpose.field.complexEmbedding)
  rw [value,swapPacketChart_sandwich,show J = K * C.classInclusion from rfl,
    swap_rightClassChart,show I = 1 from rfl,Matrix.mul_one] at swapped
  exact swapped


private theorem table_map_restrictMixedExchange
    {A B F : Type} [Fintype A] [Fintype B] [Fintype F] [DecidableEq A] [DecidableEq B] [DecidableEq F]
    (rightOp : UniformNeutralMarkedOperator R true 1 1)
    (leftOp : UniformNeutralMarkedOperator R false 1 1)
    (fine : MarkedRectangularOperator R (Fin.append Rsite Lsite) (Fin.append Lsite Rsite)
      (Fin.append (0 : Fin 1 → R.PortCurrent) (0 : Fin 1 → R.PortCurrent))
      (Fin.append (0 : Fin 1 → R.PortCurrent) (0 : Fin 1 → R.PortCurrent)))
    (J : Matrix (Fin 1 → Fin q ⊕ Fin q) A ℂ)
    (W : Matrix (Fin 1 → Fin q ⊕ Fin q) B ℂ)
    (V : Matrix (Fin 1 → Fin q ⊕ Fin q) F ℂ)
    (f : Matrix F B ℂ) (jIso : Jᴴ*J = 1) (vIso : Vᴴ*V = 1)
    (fIso : fᴴ*f = 1) (contains : V*f = W)
    (s t p : P.field.K)
    (aRead : rightOp.table.map read = read s • (J*Jᴴ))
    (bRead : leftOp.table.map read = read t • (W*Wᴴ))
    (fineRead : fine.table.map read = read p •
      (orderedProductChart V J * coordinateCodeExchange (D := A) (X := F) * (orderedProductChart J V)ᴴ)) :
    (((MarkedRectangularOperator.parallel rightOp leftOp).series fine).series
        (MarkedRectangularOperator.parallel leftOp rightOp)).table.map read =
      read ((t*s)*(p*(s*t))) •
        (orderedProductChart W J * coordinateCodeExchange (D := A) (X := B) * (orderedProductChart J W)ᴴ) := by
  let I := (1 : Matrix A A ℂ)
  let fineFlip : Matrix (F × A) (A × F) ℂ := coordinateCodeExchange
  let outerFlip : Matrix (B × A) (A × B) ℂ := coordinateCodeExchange
  have into : leftOp.table.map read = read t • (V * f * Wᴴ) := by rw [contains,bRead]
  have out : leftOp.table.map read = read t • (W * fᴴ * Vᴴ) := by
    rw [Matrix.mul_assoc,← Matrix.conjTranspose_mul,contains]
    exact bRead
  have aRead' : rightOp.table.map read = read s • (J * I * Jᴴ) := by
    simpa only [I,Matrix.mul_one] using aRead
  have before := table_map_parallel_supported rightOp leftOp read J J W V I f s t aRead' into
  have after := table_map_parallel_supported leftOp rightOp read V W J J fᴴ I t s out aRead'
  have first := table_map_series_supported (MarkedRectangularOperator.parallel rightOp leftOp) fine read
    (orderedProductChart J W) (orderedProductChart J V) (orderedProductChart V J)
    (I ⊗ₖ f) fineFlip (s*t) p (orderedProductChart_isometry J V jIso vIso)
    before fineRead
  have all := table_map_series_supported ((MarkedRectangularOperator.parallel rightOp leftOp).series
      fine) (MarkedRectangularOperator.parallel leftOp rightOp) read
    (orderedProductChart J W) (orderedProductChart V J) (orderedProductChart W J)
    (fineFlip * (I ⊗ₖ f)) (fᴴ ⊗ₖ I) (p*(s*t)) (t*s)
    (orderedProductChart_isometry V J vIso jIso) first after
  have exchange : (fᴴ ⊗ₖ I) * (fineFlip * (I ⊗ₖ f)) = outerFlip := by
    rw [show fineFlip * (I ⊗ₖ f) = (f ⊗ₖ I) * outerFlip from coordinateCodeExchange_carrierNatural f,
      ← Matrix.mul_assoc,← Matrix.mul_kronecker_mul,fIso,show I*I = I by simp [I],
      show I = 1 from rfl,Matrix.one_kronecker_one,Matrix.one_mul]
  change _ = read ((t*s)*(p*(s*t))) • (orderedProductChart W J * outerFlip * (orderedProductChart J W)ᴴ)
  rw [all,exchange]

set_option backward.isDefEq.respectTransparency false in
/-- The right and left outer codes exchange literally, at their
original physical neutral cuts and with a nonzero field scale. -/
theorem PlacedMaskedHadamardForm.exists_placedMixedClassExchange
    (A : PlacedMaskedHadamardForm R read S)
    (B : PlacedMaskedHadamardForm R.transpose P.transpose.field.complexEmbedding T)
    (Q : PlacedFineClassProjection R A.numbering)
    (refines : ∀ a b, (A.numbering.row a).2 = (A.numbering.row b).2 →
      (B.numbering.column a).1 = (B.numbering.column b).1)
    (hadamard : Matrix.IsHadamard H) (common : R.rightOrder = R.leftOrder)
    (periodic : ∀ a b, P.block a b ^ R.leftOrder = 1) (M : MarkedMirrorPlacement R)
    (edge : ∀ a b, read (P.block a b ^ (M.period - 1)) = star (read (P.block a b)))
    (left : ∀ m a, read (P.leftFields.get (M.leftLabel m) a) = star (read (P.leftFields.get m a)))
    (right : ∀ m b, read (P.rightFields.get (M.rightLabel m) b) = star (read (P.rightFields.get m b))) :
    let J := K * A.numbering.classInclusion
    let W := L * B.numbering.classInclusion
    ∃ G : MarkedRectangularOperator R (Fin.append Rsite Lsite) (Fin.append Lsite Rsite)
      (Fin.append (0 : Fin 1 → R.PortCurrent) (0 : Fin 1 → R.PortCurrent))
      (Fin.append (0 : Fin 1 → R.PortCurrent) (0 : Fin 1 → R.PortCurrent)),
      ∃ s : P.field.K, s ≠ 0 ∧ G.table.map read = read s •
        (orderedProductChart W J *
          coordinateCodeExchange (D := RightCode) (X := Fin (Fintype.card (Fin q) / T.card)) *
          (orderedProductChart J W)ᴴ) := by
  let C := A.numbering
  let E := B.numbering
  let J := K * C.classInclusion
  let W := L * E.classInclusion
  let V := L * C.fineInclusion
  let f := Vᴴ * W
  let A₀ := A.classMean.rectangular
  let B₀ := B.classMean.leftRectangular
  let s := A.classMean.scalar⁻¹
  let t : P.field.K := B.classMean.scalar⁻¹
  have kIso := physicalPinChart_isometry (controlEmbedding q q)
  have lIso := physicalPinChart_isometry (leftColourEmbedding q q)
  have jIso : Jᴴ * J = 1 := by
    rw [show J = K*C.classInclusion from rfl,Matrix.conjTranspose_mul,
      Matrix.mul_assoc,← Matrix.mul_assoc Kᴴ,kIso,Matrix.one_mul,C.classInclusion_isometry]
  have wIso : Wᴴ * W = 1 := by
    rw [show W = L*E.classInclusion from rfl,Matrix.conjTranspose_mul,
      Matrix.mul_assoc,← Matrix.mul_assoc Lᴴ,lIso,Matrix.one_mul,E.classInclusion_isometry]
  have vIso : Vᴴ * V = 1 := by
    rw [show V = L*C.fineInclusion from rfl,Matrix.conjTranspose_mul,
      Matrix.mul_assoc,← Matrix.mul_assoc Lᴴ,lIso,Matrix.one_mul,C.fineInclusion_isometry]
  have contains : V * f = W := by
    calc
      _ = L * ((C.fineInclusion * C.fineInclusionᴴ) * ((Lᴴ * L) * E.classInclusion)) := by
        simp only [f,V,W,Matrix.conjTranspose_mul,Matrix.mul_assoc]
      _ = _ := by rw [lIso,Matrix.one_mul,C.fineInclusion_fixes_classInclusion E refines]
  have fIso : fᴴ * f = 1 := by
    have same := congrArg (fun Z => Zᴴ * Z) contains
    rw [Matrix.conjTranspose_mul,Matrix.mul_assoc fᴴ,← Matrix.mul_assoc Vᴴ,vIso,Matrix.one_mul,wIso] at same
    exact same
  obtain ⟨F,p,pLive,fineRead⟩ := A.charged.exists_placedFineCarrierExchange A.classMean C Q A.form hadamard
    common periodic M edge left right
  let middle := F.castWordsAndCurrents inputWord outputWord neutral_current neutral_current
  have aRead : A₀.table.map read = read s • (J * Jᴴ) := by
    rw [PlacedClassMean.rectangular_table C A.classMean,
      show J = K*C.classInclusion from rfl,Matrix.conjTranspose_mul]
    simp only [Matrix.mul_assoc]
    rfl
  have bRead : B₀.table.map read = read t • (W * Wᴴ) := B.classMean.leftRectangular_table E
  have middleRead : middle.table.map read =
      read p • (orderedProductChart V J * coordinateCodeExchange (D := RightCode) (X := S) *
        (orderedProductChart J V)ᴴ) := by
    rw [show middle.table = F.table from table_castWordsAndCurrents _ _ _ _ _]
    exact fineRead
  let G := ((MarkedRectangularOperator.parallel A₀ B₀).series middle).series (MarkedRectangularOperator.parallel B₀ A₀)
  refine ⟨G,(t*s)*(p*(s*t)),mul_ne_zero
    (mul_ne_zero (inv_ne_zero B.classMean.scalarLive) (inv_ne_zero A.classMean.scalarLive))
    (mul_ne_zero pLive (mul_ne_zero (inv_ne_zero A.classMean.scalarLive) (inv_ne_zero B.classMean.scalarLive))),?_⟩
  exact table_map_restrictMixedExchange A₀ B₀ middle J W V f jIso vIso fIso contains s t p aRead bRead middleRead

end SymPlGH.TwoSorted
