module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuBinaryCoreSubstitution
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuHadamardRightResources
public import SymPlGH.Problem.Nonplanar.NonplanarPinHeredity

/-!
# Paid adjunction of a pin from a real Hadamard unary

The right Hadamard transform of a unit pin is half of the
corresponding real projective unary. Its actual gadget therefore
replaces each occurrence with a single nonzero scalar correction.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Problem SymPlGH.Reduction.Exact

/-- The right unary pin signature of a colour. -/
def caiFuRightUnitPinSignature {K : Type} [Field K] (colour : Fin 2) :
    SymPlGH.Statement.Signature K 2 :=
  ⟨1, pinSignature colour⟩

/-- The Hadamard transform of a unit pin of colour `c` has value `1/2` at bit `0` and value `1/2`
    or `-1/2` at bit `1` according as `c` is `0` or `1`. -/
theorem caiFuRightHadamard_unitPin_table {K : Type} [Field K] [CharZero K]
    (colour bit : Fin 2) :
    (Holographic.rightSignature (caiFuHadamardMatrix (F := K))
      (caiFuRightUnitPinSignature colour)).table ![bit] =
      (2 : K)⁻¹ * (if bit = 0 then 1 else if colour = 0 then 1 else -1) := by
  classical
  change (∑ word : Fin 1 → Fin 2,
    (if word 0 = colour then 1 else 0) *
      ∏ port : Fin 1, (caiFuHadamardMatrix (F := K))⁻¹ (![bit] port) (word port)) = _
  simp only [Fin.prod_univ_one, Matrix.cons_val_zero]
  rw [Finset.sum_eq_single (fun _ => colour)]
  · fin_cases colour <;> fin_cases bit <;>
      norm_num [caiFuHadamardMatrix_inv, caiFuHadamardMatrix, booleanHadamardEntry]
  · intro word _ different
    have other : word 0 ≠ colour := by
      intro same
      apply different
      funext port
      fin_cases port
      exact same
    simp [other]
  · simp

/-- The finite-query reduction adjoining a pin, paid by an actual right Hadamard unary. -/
noncomputable def caiFuActualRightUnaryHadamardPinFiniteQuery
    (P : Presentation 2) (colour : Fin 2)
    (actual : PaletteFormalBoundary P.palette (fun _ : Fin 1 => false))
    (scalar : P.K) (scalarNe : scalar ≠ 0)
    (table : ∀ bit : Fin 2, actual.sourceValue ![bit] =
      scalar * (if bit = 0 then 1 else if colour = 0 then 1 else -1)) :
    let pin := Holographic.rightSignature (caiFuHadamardMatrix (F := P.K))
      (caiFuRightUnitPinSignature colour)
    StructuredFiniteQuery (planeInputBitEncoding (P.extend [] [pin])) (planeInputBitEncoding P)
      (valueBitEncoding P) (valueBitEncoding P) (planarHolantTarget (P.extend [] [pin]))
      (planarHolantTarget P) := by
  let _ : CharZero P.K := algebraRat.charZero P.K
  let pin := Holographic.rightSignature (caiFuHadamardMatrix (F := P.K))
    (caiFuRightUnitPinSignature colour)
  refine caiFuRightSignatureStructuredFiniteQuery P pin actual (2 * scalar)
    (mul_ne_zero two_ne_zero scalarNe) ?_
  intro word
  change Fin 1 → Fin 2 at word
  have shape : ∀ word : Fin 1 → Fin 2, word = ![word 0] := by decide
  let phase := if word 0 = 0 then (1 : P.K) else if colour = 0 then 1 else -1
  have actualRead : actual.sourceValue word = scalar * phase :=
    (congrArg actual.sourceValue (shape word)).trans (table (word 0))
  have pinRead : pin.table word = (2 : P.K)⁻¹ * phase :=
    (congrArg (fun word : Fin 1 → Fin 2 => pin.table word) (shape word)).trans
      (caiFuRightHadamard_unitPin_table colour (word 0))
  exact actualRead.trans (by
    rw [pinRead]
    field_simp)

end SymPlGH.Bridge
