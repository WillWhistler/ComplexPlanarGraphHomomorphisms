module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuEvenDiagonalDoubledEdge
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuSymmetricBinaryUnaryDressing

/-!
# The dressed binary table on the doubled parity edge

One equality wire and one diagonal copy factor multiply a selected
port by its bit weight. Dress one port at each end of the doubled
edge. The resulting table on the repeated bits is proportional to
`[1,x²,x²]`.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Diagram.HalfEdge SymPlGH.Diagram.OrderedGadget

variable {K : Type} [Field K] {palette : Palette K 2}

abbrev FourRight (palette : Palette K 2) := PaletteFormalBoundary palette (fun _ : Fin 4 => false)
abbrev TwoLeft (palette : Palette K 2) := PaletteFormalBoundary palette (fun _ : Fin 2 => true)
abbrev TwoRight (palette : Palette K 2) := PaletteFormalBoundary palette (fun _ : Fin 2 => false)

def dressFirst (right : FourRight palette) (diagonal : TwoLeft palette) (wire : TwoRight palette) :
    FourRight palette :=
  (((right.attachTwoPortAtFirst diagonal (by decide)).attachTwoPortAtFirst wire
    (by decide))).relabelColour (by
      funext i
      fin_cases i <;> rfl)

private theorem front_assignment (r u v w z : Fin 2) :
    Fin.cons r (Fin.tail ![u,v,w,z]) = (![r,v,w,z] : Fin 4 → Fin 2) := by
  funext i
  fin_cases i <;> rfl

private theorem ordered_pair (x y : Fin 2) : Fin.cons x (fun _ : Fin 1 => y) = (![x,y] : Fin 2 → Fin 2) := by
  funext i
  fin_cases i <;> rfl

private theorem dressFirst_value (right : FourRight palette) (diagonal : TwoLeft palette) (wire : TwoRight palette)
    (mark : Fin 2 → K)
    (diagonalValue : ∀ u v : Fin 2, diagonal.sourceValue ![u,v] = if u = v then mark u else 0)
    (wireValue : ∀ u v : Fin 2, wire.sourceValue ![u,v] = if u = v then 1 else 0)
    (u v w z : Fin 2) :
    (dressFirst right diagonal wire).sourceValue ![u,v,w,z] = right.sourceValue ![u,v,w,z] * mark u := by
  rw [dressFirst, PaletteFormalBoundary.sourceValue_relabelColour, PaletteFormalBoundary.sourceValue_attachTwoPortAtFirst]
  simp only [PaletteFormalBoundary.sourceValue_attachTwoPortAtFirst, front_assignment, ordered_pair,
    diagonalValue, wireValue]
  fin_cases u <;> simp [Fin.sum_univ_two]

def halfTurn (right : FourRight palette) : FourRight palette :=
  (right.rotate.rotate).relabelColour (by funext i; rfl)

private theorem halfTurn_value (right : FourRight palette) (u v w z : Fin 2) :
    (halfTurn right).sourceValue ![u,v,w,z] = right.sourceValue ![w,z,u,v] := by
  rw [halfTurn, PaletteFormalBoundary.sourceValue_relabelColour,
    PaletteFormalBoundary.sourceValue_rotate, PaletteFormalBoundary.sourceValue_rotate]
  change right.sourceValue ((![u,v,w,z] ∘ finRotate 4) ∘ finRotate 4) = _
  congr 1
  funext i
  fin_cases i <;> rfl

/-- Apply the same left diagonal to the first port of each ordered
pair in a right quartic. -/
def caiFuDressRightFourOppositePorts (right : FourRight palette)
    (diagonal : TwoLeft palette) (wire : TwoRight palette) : FourRight palette :=
  halfTurn (dressFirst (halfTurn (dressFirst right diagonal wire)) diagonal wire)

/-- Dressing two opposite ports of a four-port boundary multiplies its value by the marks of those
    ports. -/
theorem caiFuDressRightFourOppositePorts_value (right : FourRight palette)
    (diagonal : TwoLeft palette) (wire : TwoRight palette) (mark : Fin 2 → K)
    (diagonalValue : ∀ u v : Fin 2, diagonal.sourceValue ![u,v] = if u=v then mark u else 0)
    (wireValue : ∀ u v : Fin 2, wire.sourceValue ![u,v] = if u=v then 1 else 0)
    (u v w z : Fin 2) :
    (caiFuDressRightFourOppositePorts right diagonal wire).sourceValue ![u,v,w,z] =
      right.sourceValue ![u,v,w,z]*mark u*mark w := by
  rw [caiFuDressRightFourOppositePorts,halfTurn_value,dressFirst_value _ diagonal wire mark diagonalValue wireValue,
    halfTurn_value,dressFirst_value _ diagonal wire mark diagonalValue wireValue]

variable (eqFour : PaletteFormalBoundary palette (fun _ : Fin 4 => true))
variable (cap wire : TwoRight palette)
variable (parity : PaletteFormalBoundary palette (fun _ : Fin 3 => false))

/-- A planar dressed right binary gadget with two ports for each bit. -/
def caiFuEvenDiagonalDressedEdge : FourRight palette :=
  let diagonal := caiFuEvenDiagonalCopyPair eqFour cap
  let base := caiFuEvenDiagonalDoubledEdge eqFour cap parity
  caiFuDressRightFourOppositePorts base diagonal wire

/-- With a cap of diagonal values `scale` and `scale * x`, the even diagonal on a dressed edge at
    `![u, u, v, v]` is `scale ^ 3` times the symmetric binary matrix with entries `1`, `x ^ 2`, `x
    ^ 2` at `(u, v)`. -/
theorem caiFuEvenDiagonalDressedEdge_value
    (eqValue : eqFour.sourceValue = (caiFuCopySignature (F := K) 4).table)
    (parityValue : parity.sourceValue = (caiFuEvenParitySignature (F := K) 3).table)
    (wireValue : ∀ u v : Fin 2, wire.sourceValue ![u,v] = if u = v then 1 else 0)
    (scale x : K) (first : cap.sourceValue ![0,0] = scale) (last : cap.sourceValue ![1,1] = scale * x)
    (u v : Fin 2) :
    (caiFuEvenDiagonalDressedEdge eqFour cap wire parity).sourceValue ![u,u,v,v] =
      scale ^ 3 * caiFuSymmetricBinaryMatrix 1 (x ^ 2) (x ^ 2) u v := by
  let diagonal := caiFuEvenDiagonalCopyPair eqFour cap
  let mark := fun state : Fin 2 => cap.sourceValue ![state,state]
  have hmark : ∀ u v : Fin 2, diagonal.sourceValue ![u,v] = if u = v then mark u else 0 :=
    caiFuEvenDiagonalCopyPair_value eqFour cap eqValue
  unfold caiFuEvenDiagonalDressedEdge
  rw [caiFuDressRightFourOppositePorts_value _ diagonal wire mark hmark wireValue,
    caiFuEvenDiagonalDoubledEdge_value eqFour cap parity eqValue parityValue]
  fin_cases u <;> fin_cases v <;> simp [mark, first, last, caiFuSymmetricBinaryMatrix] <;> ring

/-- For nonzero `x` with `x ^ 4 ≠ 1`, the binary signature with entries `1, x ^ 2, x ^ 2` is not in
    the easy classes. -/
theorem caiFuEvenDiagonalDressedEdge_outsideEasy (x : K) (nonzero : x ≠ 0) (fourth : x ^ 4 ≠ 1) :
    ¬ GuoWilliamsBinaryEasyEquations 1 (x ^ 2) (x ^ 2) := by
  have square_ne_one : x ^ 2 ≠ 1 := by
    intro equal
    apply fourth
    calc
      x ^ 4 = (x ^ 2) ^ 2 := by ring
      _ = 1 := by rw [equal, one_pow]
  have square_ne_neg_one : x ^ 2 ≠ -1 := by
    intro equal
    apply fourth
    calc
      x ^ 4 = (x ^ 2) ^ 2 := by ring
      _ = 1 := by rw [equal]; norm_num
  have square_nonzero : x ^ 2 ≠ 0 := pow_ne_zero _ nonzero
  rintro (rank | zero | ⟨anti, _⟩ | same)
  · rw [one_mul] at rank
    apply square_ne_one
    exact mul_left_cancel₀ square_nonzero (show x ^ 2 * x ^ 2 = x ^ 2 * 1 by simpa [pow_two] using rank.symm)
  · exact square_nonzero zero
  · rw [one_mul] at anti
    apply square_ne_neg_one
    exact mul_left_cancel₀ square_nonzero (show x ^ 2 * x ^ 2 = x ^ 2 * (-1) by
      linear_combination anti)
  · exact square_ne_one same.symm

end SymPlGH.Bridge
