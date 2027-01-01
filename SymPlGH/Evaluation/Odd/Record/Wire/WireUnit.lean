module

public import SymPlGH.Evaluation.Odd.Record.Wire.WireTensor
public import SymPlGH.Evaluation.Odd.Fine.OpenedUnit

/-!
# The wire of the empty word

Lemma 13.19 (the unit: `F(ℂ) ≅ 𝟙`), Lemmas 15.16 and 15.17.

The wire of the empty word of a family of letters with wires is the comparison `pullUnit` of the pulled unit of the
corner with the unit of the record reference, followed by the opened empty word (`openedUnitIso`). Through the opened
seed of an opened carrier with one coordinate (`OpenedCarrierData.unitIso`) it is the wire `V ⊗ w^*`
(`mat_unitWire`). In coordinates: the element of the reference whose coordinates are those of a basis element `b'_j`
of the corner under the adjoint coordinate change is `T p` for every preimage `T` of `b'_j` (`pullCoord_coef`), and
`T p = V b'_j Vᴴ` (`coe_mul_support`); read at the unit of the reference it is the column of the seed under `V ⊗ w^*`.
For the unit carrier (`w = 1`) this is a wire `V ⊗ 1` (`isWire_unitWire`), and the wire of the empty word factors
through the seed (`wireWord_nil_eq`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix MulOpposite SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Fine
  SymPlGH.Evaluation.Odd.Chains
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} (laws : R.Laws)
  {m : Matrix R.Reg (R.Reg × R.Reg) ℂ} {η : Matrix R.Reg Unit ℂ}
  {lawsC : SpecialDaggerFrobeniusMatrix m η 1}
  (hm : ∀ i a b, L.complexEmbedding (R.mul i (a, b)) = m i (a, b))
  {r : ℕ} {V : Matrix R.Reg (Fin r) ℂ} {hV : CornerData (regularAlg m lawsC) V}
  {hp : V * Vᴴ ∈ regularAlg m lawsC} {std : ∀ a, (ηᴴ * a) () () = (frobeniusLeftAction m a).trace}

variable (D : OpenedCarrierData lawsC std hV hp)

/-- The opened seed of an opened carrier, in coordinates: the column of a basis element `b'_j` of the corner is
`b'_j Vᴴ η ⊗ w`. -/
def seedMat (w : Matrix D.Y Unit ℂ) : Matrix (Fin r × D.Y) (Fin (cornerRefFrobenius hV).k) ℂ :=
  Matrix.of fun q j => (((cornerRefFrobenius hV).b j : Matrix (Fin r) (Fin r) ℂ) * (Vᴴ * η)) q.1 () * w q.2 ()

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
