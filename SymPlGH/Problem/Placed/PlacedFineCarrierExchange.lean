module

public import SymPlGH.Problem.Placed.PlacedOppositeNeutralRead
public import SymPlGH.Problem.Masked.MaskedFineCarrierExchange

/-!
# The physical exchange on the fine carrier

Place the original class mean and the fine projection at both ends
of the neutral passage. They select the same original charts at each
join, and in those charts the resulting table is the literal exchange.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.TwoSorted.PairedSignedStars.PlacedChargedClassCorrelation

open SymPlGH SymPlGH.CopyPartition Matrix SymPlGH.TwoSorted.MarkedRectangularOperator
open SymPlGH.TwoSorted.FieldReaderCycle (controlEmbedding leftColourEmbedding)
open scoped Classical Matrix Kronecker

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P} {S : Finset (Fin q)}
local notation "read" => P.field.complexEmbedding
local notation "H" => (Matrix.of fun a b : Fin q => P.field.complexEmbedding (P.block a b))
local notation "Rsite" => (fun _ : Fin 1 => true)
local notation "Lsite" => (fun _ : Fin 1 => false)
local notation "K" => physicalPinChart (controlEmbedding q q)
local notation "L" => physicalPinChart (leftColourEmbedding q q)
local notation "Code" => Fin (Fintype.card (Fin q) / S.card)

private theorem code_host_word : (![true,false] : Fin 2 → Bool) = Fin.append Rsite Lsite := by
  funext i
  fin_cases i <;> rfl

private theorem host_code_word : (![false,true] : Fin 2 → Bool) = Fin.append Lsite Rsite := by
  funext i
  fin_cases i <;> rfl

private theorem neutral_currents : (0 : Fin 2 → R.PortCurrent) =
    Fin.append (0 : Fin 1 → R.PortCurrent) (0 : Fin 1 → R.PortCurrent) := by
  funext i
  fin_cases i <;> rfl

/-- An actual crossing of the right code with the opposite fine
carrier, supported on the two placed projections and paid in the
original number field. -/
theorem exists_placedFineCarrierExchange (G : PlacedChargedClassCorrelation R read S)
    (A : PlacedClassMean R read S) (C : MaskedHadamardClassNumbering H S)
    (Q : PlacedFineClassProjection R C) (F : MaskedDoubleHadamardForm C) (hadamard : Matrix.IsHadamard H)
    (common : R.rightOrder = R.leftOrder) (periodic : ∀ x y, P.block x y ^ R.leftOrder = 1)
    (M : MarkedMirrorPlacement R)
    (edge : ∀ x y, read (P.block x y ^ (M.period - 1)) = star (read (P.block x y)))
    (left : ∀ m x, read (P.leftFields.get (M.leftLabel m) x) = star (read (P.leftFields.get m x)))
    (right : ∀ m y, read (P.rightFields.get (M.rightLabel m) y) = star (read (P.rightFields.get m y))) :
    ∃ B : MarkedRectangularOperator R ![true,false] ![false,true] 0 0,
      ∃ s : P.field.K, s ≠ 0 ∧ B.table.map read = read s •
        (orderedProductChart (L * C.fineInclusion) (K * C.classInclusion) *
            coordinateCodeExchange (X := S) (D := Code) *
          (orderedProductChart (K * C.classInclusion) (L * C.fineInclusion))ᴴ) := by
  obtain ⟨N,n,nLive,neutralRead⟩ := G.exists_neutralOnOppositeShore A C F hadamard common periodic M edge left right
  let J := K * C.classInclusion
  let V := L * C.fineInclusion
  let Jf := C.fineInclusion
  let I : Matrix Code Code ℂ := 1
  let T := neutralCodePassage (transportCodePassage (MaskedDoubleHadamardForm.normalizedSource H) C.chargedPassage)
  let w := A.scalar⁻¹
  let v := Q.scalar⁻¹
  let before := MarkedRectangularOperator.parallel A.rectangular Q.rectangular
  let onCut := N.castWordsAndCurrents code_host_word host_code_word neutral_currents neutral_currents
  let after := MarkedRectangularOperator.parallel Q.rectangular A.rectangular
  let used := (before.series onCut).series after
  let B := used.castWordsAndCurrents code_host_word.symm host_code_word.symm neutral_currents.symm neutral_currents.symm
  have hIso := physicalPinChart_isometry (leftColourEmbedding q q)
  have kIso := physicalPinChart_isometry (controlEmbedding q q)
  have jIso : Jᴴ * J = 1 := by
    rw [show J = K * C.classInclusion from rfl, Matrix.conjTranspose_mul,
      Matrix.mul_assoc, ← Matrix.mul_assoc Kᴴ, kIso, Matrix.one_mul, C.classInclusion_isometry]
  have classRead : A.rectangular.table.map read = read w • (J * I * Jᴴ) := by
    rw [PlacedClassMean.rectangular_table C A,show I = 1 from rfl,Matrix.mul_one,
      show J = K * C.classInclusion from rfl,Matrix.conjTranspose_mul]
    simp only [Matrix.mul_assoc]
    rfl
  have into : Q.rectangular.table.map read = read v • (L * Jf * Vᴴ) := Q.rectangular_table
  have out : Q.rectangular.table.map read = read v • (V * Jfᴴ * Lᴴ) := by
    rw [Q.rectangular_table,show V = L * Jf from rfl,Matrix.conjTranspose_mul]
    simp only [Matrix.mul_assoc]
    rfl
  have start := table_map_parallel_supported A.rectangular Q.rectangular read J J V L I Jf w v classRead into
  have finish := table_map_parallel_supported Q.rectangular A.rectangular read L V J J Jfᴴ I v w out classRead
  have onCutRead : onCut.table.map read = read n • (orderedProductChart L J * T * (orderedProductChart J L)ᴴ) := by
    rw [show onCut.table = N.table from table_castWordsAndCurrents _ _ _ _ _]
    exact neutralRead
  have middle := table_map_series_supported before onCut read (orderedProductChart J V)
    (orderedProductChart J L) (orderedProductChart L J) (I ⊗ₖ Jf) T (w*v) n
    (orderedProductChart_isometry J L jIso hIso) start onCutRead
  have whole := table_map_series_supported (before.series onCut) after read (orderedProductChart J V)
    (orderedProductChart L J) (orderedProductChart V J) (T * (I ⊗ₖ Jf)) (Jfᴴ ⊗ₖ I) (n*(w*v)) (v*w)
    (orderedProductChart_isometry L J hIso jIso) middle finish
  refine ⟨B,(v*w)*(n*(w*v)),mul_ne_zero (mul_ne_zero (inv_ne_zero Q.scalarLive) (inv_ne_zero A.scalarLive))
    (mul_ne_zero nLive (mul_ne_zero (inv_ne_zero A.scalarLive) (inv_ne_zero Q.scalarLive))),?_⟩
  have exactExchange : (Jfᴴ ⊗ₖ I) * (T * (I ⊗ₖ Jf)) = coordinateCodeExchange := by
    rw [← Matrix.mul_assoc]
    exact F.fineCarrier_exchange_original hadamard
  rw [show B.table = used.table from table_castWordsAndCurrents _ _ _ _ _,whole,exactExchange]

end SymPlGH.TwoSorted.PairedSignedStars.PlacedChargedClassCorrelation
