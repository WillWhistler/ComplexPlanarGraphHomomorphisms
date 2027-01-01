module

public import SymPlGH.Bridge.BooleanCSPCaiFuGW.BooleanCSPCaiFuGWRecursiveBActualBoundary
public import SymPlGH.Bridge.PaletteActual.PaletteActualAnyWidthWordCappedMatrix

/-!
# Actual one-wire recursive transfers at equality degrees three and four

The same-shore two-port Bₖ gadget is joined to the named right binary
G. The surviving physical boundary has the standard one-input,
one-output colour word. In the repository's row/column convention its
operator matrix is Bₖ·G, with Bₖ(x,y)=G(x,y)^(k-1).
-/

@[expose] public section

namespace SymPlGH.Bridge
open SymPlGH.Statement SymPlGH.Diagram.OrderedGadget
variable {K : Type} [Field K]

/-- The one-wire recursive transfer at equality degree three. -/
def guoWilliamsThreeRecursiveTransferBoundary (a b : K) :
    PaletteFormalBoundary (guoWilliamsF2Palette a b)
      (PaletteFlagGadget.standardColour 1 1) :=
  ((guoWilliamsRecursiveBThree a b).attachTwoPortAtFirst
    (guoWilliamsF2GeneratorBoundary a b) (by decide)).relabelColour (by
      funext i
      fin_cases i <;> decide)

/-- The one-wire recursive transfer at equality degree four. -/
def guoWilliamsFourRecursiveTransferBoundary (a b : K) :
    PaletteFormalBoundary (guoWilliamsF2Palette a b)
      (PaletteFlagGadget.standardColour 1 1) :=
  ((guoWilliamsRecursiveBFour a b).attachTwoPortAtFirst
    (guoWilliamsF2GeneratorBoundary a b) (by decide)).relabelColour (by
      funext i
      fin_cases i <;> decide)

/-- The degree-four recursive transfer as a width-one operator. -/
def guoWilliamsFourRecursiveTransfer (a b : K) :
    ActualPaletteFixedWidthOperator (guoWilliamsF2Palette a b) 1 :=
  ⟨(guoWilliamsFourRecursiveTransferBoundary a b).gadget,
    ⟨(guoWilliamsFourRecursiveTransferBoundary a b).planar,
      ⟨(guoWilliamsFourRecursiveTransferBoundary a b).cert, by
        change (guoWilliamsFourRecursiveTransferBoundary a b).cert.typedColour =
          PaletteFlagGadget.standardColour 1 1
        exact (guoWilliamsFourRecursiveTransferBoundary a b).word⟩⟩⟩

/-- The degree-four recursive transfer boundary at `(u, v)` is `∑ z, G z v ^ 3 * G z u`, where `G`
    is the Guo–Williams generator. -/
theorem guoWilliamsFourRecursiveTransferBoundary_value (a b : K) (u v : Fin 2) :
    (guoWilliamsFourRecursiveTransferBoundary a b).sourceValue ![u,v] =
      ∑ z : Fin 2,
        guoWilliamsGenerator a b z v ^ 3 *
          guoWilliamsGenerator a b z u := by
  rw [guoWilliamsFourRecursiveTransferBoundary,
    PaletteFormalBoundary.sourceValue_relabelColour,
    PaletteFormalBoundary.sourceValue_attachTwoPortAtFirst]
  have hb (z : Fin 2) :
      Fin.cons z (Fin.tail ![u,v]) = ![z,v] := by
    funext i
    fin_cases i <;> rfl
  have hg (z : Fin 2) :
      Fin.cons z (fun _ : Fin 1 => (![u,v] : Fin 2 → Fin 2) 0) =
        ![z,u] := by
    funext i
    fin_cases i <;> rfl
  simp_rw [hb, hg, guoWilliamsRecursiveBFour_value,
    guoWilliamsF2GeneratorBoundary_sourceValue]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]

/-- The entrywise cube of the generator. -/
def guoWilliamsFourRecursiveBMatrix (a b : K) : Matrix (Fin 2) (Fin 2) K :=
  fun x y => guoWilliamsGenerator a b x y ^ 3

private theorem generator_symm (a b : K) (x y : Fin 2) :
    guoWilliamsGenerator a b x y = guoWilliamsGenerator a b y x := by
  fin_cases x <;> fin_cases y <;> simp [guoWilliamsGenerator]

/-- The operator matrix of the degree-four recursive transfer has entries those of `B * G`, with
    `B` the degree-four recursive `B` matrix and `G` the generator. -/
theorem guoWilliamsFourRecursiveTransfer_matrix (a b : K)
    (row column : Fin 1 → Fin 2) :
    (guoWilliamsFourRecursiveTransfer a b).val.operatorMatrix row column =
      (guoWilliamsFourRecursiveBMatrix a b * guoWilliamsGenerator a b)
        (row 0) (column 0) := by
  change (guoWilliamsFourRecursiveTransferBoundary a b).sourceValue
    (operatorAssignment 1 row column) = _
  have hassign : operatorAssignment 1 row column =
      ![column 0, row 0] := by
    funext i
    fin_cases i <;> rfl
  rw [hassign, guoWilliamsFourRecursiveTransferBoundary_value]
  rw [Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro z _
  rw [guoWilliamsFourRecursiveBMatrix, generator_symm a b z (row 0)]

end SymPlGH.Bridge
