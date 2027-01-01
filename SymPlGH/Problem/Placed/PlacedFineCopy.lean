module

public import SymPlGH.Problem.Marked.MarkedNeutralClassProduct
public import SymPlGH.Problem.Masked.MaskedOwnFinePassage

/-!
# COPY on the original fine classes

The product of two original fine projectors identifies their output
colours. Its genuine adjoint is coordinate COPY in the normalized
fine chart, with the supplied exact class-size root.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.TwoSorted.ResiduePalette

open Matrix SymPlGH.CopyPartition SymPlGH.TwoSorted.MarkedRectangularOperator
open SymPlGH.TwoSorted.FieldReaderCycle (leftColourEmbedding leftColourEmbedding_complete controlEmbedding controlEmbedding_complete)
open scoped Classical Matrix

section NeutralProduct

variable {l r : ℕ} {P : Presentation l r} (R : ResiduePalette P)
  {I A : Type} [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A] {side : Bool}

local notation "emb" => P.field.complexEmbedding
local notation "site" => (fun _ : Fin 1 => side)
local notation "zero" => (0 : Fin 1 → R.PortCurrent)

/-- The original coordinate product on a normalized class chart
pays its two projector factors and the supplied root. -/
theorem currentCodeMapBank_classProduct
    (pin : I ↪ (Fin 1 → Fin l ⊕ Fin r))
    (complete : ∀ x, (∀ i, shoreSide (x i) = side) → x ∈ Set.range pin)
    (label : I → A) (width : ℕ) (liveWidth : 0 < width)
    (root : P.field.K) (readRoot : emb root = balancedCopyScale width)
    (wire : (1 : Matrix A A ℂ) ∈ R.currentCodeMapBank site site zero zero
      (physicalPinChart pin * phasedClassChart label width (fun _ => 1))
      (physicalPinChart pin * phasedClassChart label width (fun _ => 1))) :
    let J := physicalPinChart pin * phasedClassChart label width (fun _ => 1)
    (coordinateCopy (C := A))ᴴ ∈ R.currentCodeMapBank (Fin.append site site) site (Fin.append zero zero) zero
      (orderedProductChart J J) J := by
  intro J
  obtain ⟨Q,s,live,read⟩ := wire
  have table : Q.table.map emb = emb s • (J * Jᴴ) := by simpa only [Matrix.mul_one] using read
  have product := table_map_neutralClassProduct Q pin complete emb s label width table
  have rootLive : root ≠ 0 := (map_ne_zero emb).mp (readRoot.symm ▸ balancedCopyScale_ne_zero width liveWidth)
  refine ⟨Q.decoderProduct Q,s*s/root,div_ne_zero (mul_ne_zero live live) rootLive,?_⟩
  rw [map_div₀,readRoot,div_eq_mul_inv,product]
  simp only [Matrix.mul_smul,Matrix.smul_mul,smul_smul]
  rfl

end NeutralProduct

variable {q : ℕ} {P : Presentation q q} (R : ResiduePalette P) {S : Finset (Fin q)}
  {C : MaskedHadamardClassNumbering (Matrix.of fun i j : Fin q => P.field.complexEmbedding (P.block i j)) S}

local notation "emb" => P.field.complexEmbedding
local notation "D" => Fin (Fintype.card (Fin q) / S.card)
local notation "ls" => (fun _ : Fin 1 => false)
local notation "rs" => (fun _ : Fin 1 => true)
local notation "zero" => (0 : Fin 1 → R.PortCurrent)
local notation "L" => physicalPinChart (leftColourEmbedding q q)
local notation "K" => physicalPinChart (controlEmbedding q q)

private theorem fineInclusion_phased :
    C.fineInclusion = phasedClassChart (fun x => (C.row x).2) (Fintype.card D) (fun _ => 1) := by
  ext x i
  simp [MaskedHadamardClassNumbering.fineInclusion,hadamardClassIncidence,phasedClassChart,
    balancedCopyScale,hadamardClassScale,Complex.ofReal_inv]

/-- The original fine left projection pays the normalized product. -/
theorem paid_leftFineClassProduct (Q : PlacedFineClassProjection R C)
    (root : P.field.K) (readRoot : emb root = balancedCopyScale (Fintype.card D)) :
    let J := L * C.fineInclusion
    (coordinateCopy (C := S))ᴴ ∈ R.currentCodeMapBank (Fin.append ls ls) ls (Fin.append zero zero) zero
      (orderedProductChart J J) J := by
  intro J
  let _ : Nonempty D := ⟨C.referenceClass⟩
  have wire : (1 : Matrix S S ℂ) ∈ R.currentCodeMapBank ls ls zero zero
      (L * C.fineInclusion) (L * C.fineInclusion) :=
    ⟨Q.rectangular,Q.scalar⁻¹,inv_ne_zero Q.scalarLive,by simpa only [Matrix.mul_one] using Q.rectangular_table⟩
  change _ ∈ R.currentCodeMapBank _ _ _ _ (orderedProductChart (L * C.fineInclusion) (L * C.fineInclusion))
    (L * C.fineInclusion)
  rw [fineInclusion_phased] at wire ⊢
  exact R.currentCodeMapBank_classProduct (leftColourEmbedding q q) leftColourEmbedding_complete
    (fun i => (C.row i).2) (Fintype.card D) Fintype.card_pos root readRoot wire

/-- Read the right fine projector from the exchanged left shore
and use the same normalized product on its original coordinates. -/
theorem paid_rightFineClassProduct
    {C' : MaskedHadamardClassNumbering
      (Matrix.of fun i j : Fin q => P.transpose.field.complexEmbedding (P.transpose.block i j)) S}
    (Q : PlacedFineClassProjection R.transpose C')
    (root : P.field.K) (readRoot : emb root = balancedCopyScale (Fintype.card D)) :
    let J := K * C'.fineInclusion
    (coordinateCopy (C := S))ᴴ ∈ R.currentCodeMapBank (Fin.append rs rs) rs (Fin.append zero zero) zero
      (orderedProductChart J J) J := by
  intro J
  let _ : Nonempty D := ⟨C'.referenceClass⟩
  obtain ⟨G,s,live,read⟩ := Q.right_mem_currentBank
  have wire : (1 : Matrix S S ℂ) ∈ R.currentCodeMapBank rs rs zero zero
      (K * C'.fineInclusion) (K * C'.fineInclusion) := by
    refine ⟨G,s,live,?_⟩
    rw [read, Matrix.mul_one, Matrix.conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  change _ ∈ R.currentCodeMapBank _ _ _ _ (orderedProductChart (K * C'.fineInclusion) (K * C'.fineInclusion))
    (K * C'.fineInclusion)
  rw [fineInclusion_phased] at wire ⊢
  exact R.currentCodeMapBank_classProduct (controlEmbedding q q) controlEmbedding_complete
    (fun i => (C'.row i).2) (Fintype.card D) Fintype.card_pos root readRoot wire

end SymPlGH.TwoSorted.ResiduePalette
