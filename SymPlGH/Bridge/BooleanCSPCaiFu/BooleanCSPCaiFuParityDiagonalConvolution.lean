module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuEvenDiagonalDoubledEdge

/-!
# The binary parity gadget of Cai–Fu Lemma 4.1

The doubled parity edge already joins the two ternary gates through
one diagonal weight. Capping its final two ports with a second
diagonal weight joins them through a second independent bit.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Diagram.OrderedGadget

variable {K : Type} [Field K] {palette : Palette K 2}
section ParityConvolution

variable (shore : Bool)
variable (diagonal : PaletteFormalBoundary palette (fun _ : Fin 2 => !shore))
variable (gate : PaletteFormalBoundary palette (fun _ : Fin 3 => shore))

/-- The parity convolution of a diagonal weight on the opposite shore. -/
def caiFuParityConvolution : PaletteFormalBoundary palette (fun _ : Fin 2 => shore) :=
  PaletteFormalBoundary.attachOppositeBinaryCapLast 2 shore
    (caiFuParityDoubledEdge shore diagonal gate) diagonal

/-- The parity convolution of a weight diagonal is the diagonal with entries `w 0 ^ 2 + w 1 ^ 2`
    and `2 * w 0 * w 1`. -/
theorem caiFuParityConvolution_value (weight : Fin 2 → K)
    (diagonalValue : ∀ u v : Fin 2, diagonal.sourceValue ![u,v] = if u = v then weight u else 0)
    (gateValue : gate.sourceValue = (caiFuEvenParitySignature (F := K) 3).table)
    (u v : Fin 2) :
    (caiFuParityConvolution shore diagonal gate).sourceValue ![u,v] =
      if u = v then
        if u = 0 then (weight 0) ^ 2 + (weight 1) ^ 2
        else 2 * weight 0 * weight 1
      else 0 := by
  rw [caiFuParityConvolution, PaletteFormalBoundary.sourceValue_attachOppositeBinaryCapLast]
  let term (ports : Fin 2 → Fin 2) :=
    (caiFuParityDoubledEdge shore diagonal gate).sourceValue
        (rectangularOperatorAssignment 2 2 ports ![u,v]) *
      diagonal.sourceValue
        (rectangularOperatorAssignment 2 0 Fin.elim0 ports)
  change (∑ ports : Fin 2 → Fin 2, term ports) = _
  have rowOrder (s t : Fin 2) : rectangularOperatorAssignment 2 2 ![s,t] ![u,v] =
      (![u,v,t,s] : Fin 4 → Fin 2) := by
    funext i
    fin_cases i <;> rfl
  have capOrder (s t : Fin 2) : rectangularOperatorAssignment 2 0 Fin.elim0 ![s,t] =
      (![s,t] : Fin 2 → Fin 2) := by
    funext i
    fin_cases i <;> rfl
  have sumPairs : (∑ ports : Fin 2 → Fin 2, term ports) =
      ∑ pair : Fin 2 × Fin 2, term ![pair.1,pair.2] := by
    apply Fintype.sum_equiv (finTwoArrowEquiv (Fin 2))
    intro ports
    change term ports = term (![ports 0,ports 1])
    congr 1
    funext i
    fin_cases i <;> rfl
  rw [sumPairs, Fintype.sum_prod_type]
  simp only [term, rowOrder, capOrder]
  simp_rw [caiFuParityDoubledEdge_sum shore diagonal gate weight diagonalValue,
    diagonalValue, gateValue, caiFuEvenParityThree_readout]
  fin_cases u <;> fin_cases v <;> norm_num [Fin.sum_univ_two] <;> ring

end ParityConvolution

variable (eqFour : PaletteFormalBoundary palette (fun _ : Fin 4 => true))
variable (cap : PaletteFormalBoundary palette (fun _ : Fin 2 => false))
variable (parity : PaletteFormalBoundary palette (fun _ : Fin 3 => false))

/-- The parity convolution on the right shore from an actual EQ₄ and cap. -/
def caiFuParityDiagonalConvolution : PaletteFormalBoundary palette (fun _ : Fin 2 => false) :=
  caiFuParityConvolution false (caiFuEvenDiagonalCopyPair eqFour cap) parity

/-- The parity diagonal convolution of a cap is diagonal, with entry `c₀₀ ^ 2 + c₁₁ ^ 2` at `0` and
    `2 * c₀₀ * c₁₁` at `1`, where `c₀₀` and `c₁₁` are the diagonal values of the cap. -/
theorem caiFuParityDiagonalConvolution_value
    (eqValue : eqFour.sourceValue = (caiFuCopySignature (F := K) 4).table)
    (parityValue : parity.sourceValue = (caiFuEvenParitySignature (F := K) 3).table)
    (u v : Fin 2) :
    (caiFuParityDiagonalConvolution eqFour cap parity).sourceValue ![u,v] =
      if u = v then
        if u = 0 then (cap.sourceValue ![0,0]) ^ 2 + (cap.sourceValue ![1,1]) ^ 2
        else 2 * cap.sourceValue ![0,0] * cap.sourceValue ![1,1]
      else 0 :=
  caiFuParityConvolution_value false (caiFuEvenDiagonalCopyPair eqFour cap) parity
    (fun bit => cap.sourceValue ![bit,bit]) (caiFuEvenDiagonalCopyPair_value eqFour cap eqValue) parityValue u v

/-- The parity diagonal convolution of a scaled cap is diagonal with scaled entries. -/
theorem caiFuParityDiagonalConvolution_scaled_value
    (eqValue : eqFour.sourceValue = (caiFuCopySignature (F := K) 4).table)
    (parityValue : parity.sourceValue = (caiFuEvenParitySignature (F := K) 3).table)
    (scale x : K) (first : cap.sourceValue ![0,0] = scale) (last : cap.sourceValue ![1,1] = scale * x)
    (u v : Fin 2) :
    (caiFuParityDiagonalConvolution eqFour cap parity).sourceValue ![u,v] =
      if u = v then scale ^ 2 * (if u = 0 then 1 + x ^ 2 else 2 * x) else 0 := by
  rw [caiFuParityDiagonalConvolution_value eqFour cap parity eqValue parityValue, first, last]
  split_ifs <;> ring

/-- When the normalized diagonal entry squares to −1, the parity
convolution gives the right double-one pin with its physical scalar. -/
theorem caiFuParityDiagonalConvolution_doubleOne
    (eqValue : eqFour.sourceValue = (caiFuCopySignature (F := K) 4).table)
    (parityValue : parity.sourceValue = (caiFuEvenParitySignature (F := K) 3).table)
    (scale x : K) (first : cap.sourceValue ![0,0] = scale) (last : cap.sourceValue ![1,1] = scale * x)
    (square : x ^ 2 = -1) (u v : Fin 2) :
    (caiFuParityDiagonalConvolution eqFour cap parity).sourceValue ![u,v] =
      if u = 1 ∧ v = 1 then scale ^ 2 * (2 * x) else 0 := by
  rw [caiFuParityDiagonalConvolution_scaled_value eqFour cap parity eqValue parityValue scale x first last, square]
  fin_cases u <;> fin_cases v <;> simp

end SymPlGH.Bridge
