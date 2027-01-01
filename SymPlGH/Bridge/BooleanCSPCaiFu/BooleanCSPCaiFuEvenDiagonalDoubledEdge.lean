module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuBoundedEQcResources
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuHadamardCopyParity
public import SymPlGH.Bridge.PaletteActual.PaletteActualAdjacentTwoPortBoxContraction
public import SymPlGH.Bridge.PaletteActual.PaletteActualAdjacentTwoPortBoxFirst
public import SymPlGH.Bridge.Palette.PaletteUniformMiddleCap

/-!
# A planar parity edge with two ports per bit

Two ternary even-parity vertices use the same auxiliary EQ₄ spin.
A right cap weights that spin at its two remaining incidences.
On doubled inputs `![u,u,v,v]`, the auxiliary spin is `u xor v`.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Diagram.HalfEdge SymPlGH.Diagram.OrderedGadget
open SymPlGH.Encoding.FinRemoval
open SymPlGH.Core.CaiFu (booleanHammingWeight)

variable {K : Type} [Field K] {palette : Palette K 2}
variable (eqFour : PaletteFormalBoundary palette (fun _ : Fin 4 => true))
variable (cap : PaletteFormalBoundary palette (fun _ : Fin 2 => false))
variable (parity : PaletteFormalBoundary palette (fun _ : Fin 3 => false))

/-- The parity edge with two ports per bit, obtained by attaching an opposite binary cap. -/
def caiFuEvenDiagonalCopyPair := PaletteFormalBoundary.attachOppositeBinaryCapLast 2 true eqFour cap

/-- Capping two ports of a four-port copy on either shore reads
the corresponding diagonal entries of the cap. -/
theorem caiFuCopyFour_binaryCapLast_value (side : Bool)
    (copy : PaletteFormalBoundary palette (fun _ : Fin 4 => side))
    (diagonal : PaletteFormalBoundary palette (fun _ : Fin 2 => !side))
    (table : copy.sourceValue = (caiFuCopySignature (F := K) 4).table)
    (u v : Fin 2) :
    (PaletteFormalBoundary.attachOppositeBinaryCapLast 2 side copy diagonal).sourceValue ![u,v] =
      if u = v then diagonal.sourceValue ![u,u] else 0 := by
  rw [PaletteFormalBoundary.sourceValue_attachOppositeBinaryCapLast]
  let term (bits : Fin 2 → Fin 2) :=
    copy.sourceValue (rectangularOperatorAssignment 2 2 bits ![u,v]) *
      diagonal.sourceValue (rectangularOperatorAssignment 2 0 Fin.elim0 bits)
  change (∑ bits : Fin 2 → Fin 2, term bits) = _
  have reorder : (∑ bits : Fin 2 → Fin 2, term bits) = ∑ ij : Fin 2 × Fin 2, term ![ij.1,ij.2] := by
    apply Fintype.sum_equiv (finTwoArrowEquiv (Fin 2))
    intro bits
    change term bits = term (![bits 0,bits 1])
    congr 1
    funext i
    fin_cases i <;> rfl
  rw [reorder, Fintype.sum_prod_type]
  fin_cases u <;> fin_cases v <;>
    simp [term, table, Fin.sum_univ_two, rectangularOperatorAssignment, caiFuCopySignature,
      funext_iff, Fin.forall_fin_succ, Fin.append, Fin.addCases, Fin.revPerm, Fin.rev] <;>
    congr 1 <;> funext i <;> fin_cases i <;> rfl

/-- If the `EQ₄` boundary has the four-port equality table, the doubled parity edge built from it
    and the cap is diagonal, with value at `(u, u)` the cap's value at `(u, u)`. -/
theorem caiFuEvenDiagonalCopyPair_value
    (eqValue : eqFour.sourceValue = (caiFuCopySignature (F := K) 4).table) (u v : Fin 2) :
    (caiFuEvenDiagonalCopyPair eqFour cap).sourceValue ![u,v] = if u = v then cap.sourceValue ![u,u] else 0 :=
  caiFuCopyFour_binaryCapLast_value true eqFour cap eqValue u v

section ParityEdge

variable (shore : Bool)
variable (diagonal : PaletteFormalBoundary palette (fun _ : Fin 2 => !shore))
variable (gate : PaletteFormalBoundary palette (fun _ : Fin 3 => shore))

def BooleanCSPCaiFuEvenDiagonalDoubledEdge.half : PaletteFormalBoundary palette ![shore,shore,!shore] :=
  ((gate.attachTwoPortAtLast diagonal (by cases shore <;> decide)).rotateBack).relabelColour (by
    funext i
    cases shore <;> fin_cases i <;> decide)
open BooleanCSPCaiFuEvenDiagonalDoubledEdge

private theorem half_value (weight : Fin 2 → K)
    (diagonalValue : ∀ u v : Fin 2, diagonal.sourceValue ![u,v] = if u = v then weight u else 0)
    (u v t : Fin 2) :
    (half shore diagonal gate).sourceValue ![u,v,t] = gate.sourceValue ![u,v,t] * weight t := by
  rw [half, PaletteFormalBoundary.sourceValue_relabelColour, PaletteFormalBoundary.sourceValue_rotateBack]
  have order : (![u,v,t] ∘ (finRotate 3).symm : Fin 3 → Fin 2) = ![t,u,v] := by
    funext i
    fin_cases i <;> rfl
  rw [order, PaletteFormalBoundary.sourceValue_attachTwoPortAtLast, PaletteFormalBoundary.twoPortLastContract]
  have host (s : Fin 2) : Fin.snoc (Fin.tail ![t,u,v]) s = (![u,v,s] : Fin 3 → Fin 2) := by
    funext i
    fin_cases i <;> rfl
  have box (s : Fin 2) : Fin.cons s (fun _ : Fin 1 => (![t,u,v] : Fin 3 → Fin 2) 0) =
      (![s,t] : Fin 2 → Fin 2) := by
    funext i
    fin_cases i <;> rfl
  simp_rw [host, box, diagonalValue]
  fin_cases t <;> simp

def BooleanCSPCaiFuEvenDiagonalDoubledEdge.join := (half shore diagonal gate).juxtapose gate

def BooleanCSPCaiFuEvenDiagonalDoubledEdge.closed := (join shore diagonal gate).closeAdjacentCanonical (2 : Fin 6) 3 1
  (by decide) (by decide) (by decide) (by decide) (by decide) (by cases shore <;> decide)

/-- Two ternary gates joined by an opposite-shore diagonal, with the
ports ordered for the doubled incidence edges. -/
def caiFuParityDoubledEdge : PaletteFormalBoundary palette (fun _ : Fin 4 => shore) :=
  ((closed shore diagonal gate).rotate).relabelColour (by
    funext i
    cases shore <;> fin_cases i <;> decide)

/-- The ternary even parity signature is `1` when `u + v + t` is even, and `0` otherwise. -/
theorem caiFuEvenParityThree_readout (u v t : Fin 2) :
    (caiFuEvenParitySignature (F := K) 3).table ![u,v,t] =
      if (u.val + v.val + t.val) % 2 = 0 then 1 else 0 := by
  simp only [caiFuEvenParitySignature, booleanHammingWeight, Fin.sum_univ_three]
  rfl

/-- The full four-port value before tying any ports to the same bit. -/
theorem caiFuParityDoubledEdge_sum (weight : Fin 2 → K)
    (diagonalValue : ∀ u v : Fin 2, diagonal.sourceValue ![u,v] = if u = v then weight u else 0)
    (a b c d : Fin 2) :
    (caiFuParityDoubledEdge shore diagonal gate).sourceValue ![a,b,c,d] =
      ∑ t : Fin 2, gate.sourceValue ![b,c,t] * weight t * gate.sourceValue ![t,d,a] := by
  rw [caiFuParityDoubledEdge, PaletteFormalBoundary.sourceValue_relabelColour,
    PaletteFormalBoundary.sourceValue_rotate]
  have rotateValue (value : (Fin 4 → Fin 2) → K) :
      rotateBoundaryTensorLinear 4 value ![a,b,c,d] = value (![a,b,c,d] ∘ finRotate 4) := rfl
  have order : (![a,b,c,d] ∘ finRotate 4 : Fin 4 → Fin 2) = ![b,c,d,a] := by
    funext i
    fin_cases i <;> rfl
  rw [rotateValue, order, closed, PaletteFormalBoundary.sourceValue_closeAdjacentCanonical]
  unfold contractBoundaryPair
  have assignment (t : Fin 2) : extendBoundaryAssignment (2 : Fin 6) 3
      (![b,c,d,a] ∘ removeTwoEquivOfDistinct 2 3 (by decide)) t = ![b,c,t,t,d,a] := by
    funext i
    fin_cases i <;> rfl
  have first (t : Fin 2) : (![b,c,t,t,d,a] ∘ Fin.castAdd 3 : Fin 3 → Fin 2) = ![b,c,t] := by
    funext i
    fin_cases i <;> rfl
  have last (t : Fin 2) : (![b,c,t,t,d,a] ∘ Fin.natAdd 3 : Fin 3 → Fin 2) = ![t,d,a] := by
    funext i
    fin_cases i <;> rfl
  simp_rw [assignment, join, PaletteFormalBoundary.sourceValue_juxtapose, juxtaposeBoundaryTensor,
    first, last, half_value shore diagonal gate weight diagonalValue]

end ParityEdge

/-- A weighted four-copy supplies the internal diagonal for two right
ternary parity gates. -/
def caiFuEvenDiagonalDoubledEdge : PaletteFormalBoundary palette (fun _ : Fin 4 => false) :=
  caiFuParityDoubledEdge false (caiFuEvenDiagonalCopyPair eqFour cap) parity

/-- The doubled-edge gadget sums over the middle state the product of the two parity boundaries
    with the cap on that state. -/
theorem caiFuEvenDiagonalDoubledEdge_sum
    (eqValue : eqFour.sourceValue = (caiFuCopySignature (F := K) 4).table)
    (a b c d : Fin 2) :
    (caiFuEvenDiagonalDoubledEdge eqFour cap parity).sourceValue ![a,b,c,d] =
      ∑ t : Fin 2, parity.sourceValue ![b,c,t] * cap.sourceValue ![t,t] * parity.sourceValue ![t,d,a] :=
  caiFuParityDoubledEdge_sum false (caiFuEvenDiagonalCopyPair eqFour cap) parity
    (fun t => cap.sourceValue ![t,t]) (caiFuEvenDiagonalCopyPair_value eqFour cap eqValue) a b c d

/-- With copy and parity gadgets, the even diagonal on a doubled edge at `![u, u, v, v]` is `cap
    ![0, 0]` when `u = v` and `cap ![1, 1]` otherwise. -/
theorem caiFuEvenDiagonalDoubledEdge_value
    (eqValue : eqFour.sourceValue = (caiFuCopySignature (F := K) 4).table)
    (parityValue : parity.sourceValue = (caiFuEvenParitySignature (F := K) 3).table)
    (u v : Fin 2) :
    (caiFuEvenDiagonalDoubledEdge eqFour cap parity).sourceValue ![u,u,v,v] =
      if u = v then cap.sourceValue ![0,0] else cap.sourceValue ![1,1] := by
  rw [caiFuEvenDiagonalDoubledEdge_sum eqFour cap parity eqValue]
  simp_rw [parityValue, caiFuEvenParityThree_readout]
  fin_cases u <;> fin_cases v <;> norm_num [Fin.sum_univ_two]

end SymPlGH.Bridge
