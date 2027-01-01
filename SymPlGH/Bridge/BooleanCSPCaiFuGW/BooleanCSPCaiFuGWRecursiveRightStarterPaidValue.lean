module

public import SymPlGH.Bridge.PaletteActual.PaletteActualFixedWidthSourcePaidPower
public import SymPlGH.Bridge.BooleanCSPCaiFuGW.BooleanCSPCaiFuGWRecursiveActualStarterChain

@[expose] public section

attribute [local simp] Function.swap

/-!
# Right-shore recursive starter from a source-paid transfer power

A standard width-one actual operator has boundary colours `[false,true]`.
Rotating it exchanges those colours, allowing a first-port join to the
named right generator. The output has two right ports. The checked paid
power machine supplies an actual planar transfer with matrix `T^i`; the
physical join has exactly the ordered right-shore starter value
`(G * Bₖ)^i * G` for equality degrees three and four.

The final adjacent join is a semantic certified construction here. Its
source-paid labelled-code printer remains a separate reduction step.
-/

namespace SymPlGH.Bridge
open SymPlGH.Statement SymPlGH.Diagram.OrderedGadget
open scoped Matrix
variable {K : Type} [Field K]

/-- Recover the formal outer-plane boundary of an actual width-one operator. -/
noncomputable def actualWidthOneFormalBoundary
    {palette : Palette K 2}
    (op : ActualPaletteFixedWidthOperator palette 1) :
    PaletteFormalBoundary palette (PaletteFlagGadget.standardColour 1 1) :=
  ⟨op.val, op.property.1, op.property.2.choose, op.property.2.choose_spec⟩

/-- The transfer matrix of a width-one formal boundary is the operator matrix. -/
theorem actualWidthOneFormalBoundary_matrix
    {palette : Palette K 2}
    (op : ActualPaletteFixedWidthOperator palette 1)
    (row column : Fin 2) :
    guoWilliamsActualStarterTMatrix (actualWidthOneFormalBoundary op) row column =
      op.val.operatorMatrix ![row] ![column] := by
  change op.val.evaluate ![column,row] =
      op.val.evaluate (operatorAssignment 1 ![row] ![column])
  congr 1
  funext i
  fin_cases i <;> rfl

/-- Physically attach the paid width-one power to a same-shore starter. -/
noncomputable def actualWidthOnePoweredStarter
    {palette : Palette K 2}
    (B : PaletteFormalBoundary palette (fun _ : Fin 2 => true))
    (op : ActualPaletteFixedWidthOperator palette 1) :
    PaletteFormalBoundary palette (fun _ : Fin 2 => true) :=
  (B.attachTwoPortAtFirst (actualWidthOneFormalBoundary op)
    (by decide)).relabelColour (by
      funext i
      fin_cases i <;> decide)

/-- Rotate the standard powered operator so that it can be joined to a
right-shore generator. The two surviving ports remain on the right. -/
noncomputable def actualWidthOneRightPoweredStarter
    {palette : Palette K 2}
    (G : PaletteFormalBoundary palette (fun _ : Fin 2 => false))
    (op : ActualPaletteFixedWidthOperator palette 1) :
    PaletteFormalBoundary palette (fun _ : Fin 2 => false) :=
  (G.attachTwoPortAtFirst
    (actualWidthOneFormalBoundary op).rotateBack
    (by decide)).relabelColour (by
      funext i
      fin_cases i <;> decide)

/-- The matrix of the right boundary `G`. -/
def actualRightStarterGMatrix {palette : Palette K 2}
    (G : PaletteFormalBoundary palette (fun _ : Fin 2 => false)) :
    Matrix (Fin 2) (Fin 2) K :=
  fun row column => G.sourceValue ![row,column]

/-- The width-one right powered starter is the matrix product of the transposed operator matrix
    with the right starter matrix of `G`. -/
theorem actualWidthOneRightPoweredStarter_value
    {palette : Palette K 2}
    (G : PaletteFormalBoundary palette (fun _ : Fin 2 => false))
    (op : ActualPaletteFixedWidthOperator palette 1)
    (u v : Fin 2) :
    (actualWidthOneRightPoweredStarter G op).sourceValue ![u,v] =
      ((show Matrix (Fin 2) (Fin 2) K from
          fun row column => op.val.operatorMatrix ![column] ![row]) *
        actualRightStarterGMatrix G) u v := by
  rw [actualWidthOneRightPoweredStarter,
    PaletteFormalBoundary.sourceValue_relabelColour,
    PaletteFormalBoundary.sourceValue_attachTwoPortAtFirst,
    Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro z _
  have hg : Fin.cons z (Fin.tail ![u,v]) = ![z,v] := by
    funext i
    fin_cases i <;> rfl
  have hrot : (Fin.cons z (fun _ : Fin 1 => (![u,v] : Fin 2 → Fin 2) 0)) =
      ![z,u] := by
    funext i
    fin_cases i <;> rfl
  rw [hg, hrot, PaletteFormalBoundary.sourceValue_rotateBack]
  have hswap : ![z,u] ∘ (finRotate 2).symm = ![u,z] := by
    funext i
    fin_cases i <;> rfl
  rw [hswap]
  change G.sourceValue ![z,v] * op.val.evaluate ![u,z] = _
  rw [actualRightStarterGMatrix]
  have hmat := actualWidthOneFormalBoundary_matrix op z u
  change op.val.evaluate ![u,z] = op.val.operatorMatrix ![z] ![u] at hmat
  rw [hmat]
  ring

/-- The `m`-th power of a width-one transfer matrix, read as a two-by-two matrix, is the `m`-th
    power of the two-by-two matrix. -/
theorem guoWilliams_widthOne_matrix_pow
    (M : Matrix (Fin 1 → Fin 2) (Fin 1 → Fin 2) K) (m : ℕ) :
    (show Matrix (Fin 2) (Fin 2) K from
      fun row column => (M ^ m) ![row] ![column]) =
    (show Matrix (Fin 2) (Fin 2) K from
      fun row column => M ![row] ![column]) ^ m := by
  let e := Equiv.funUnique (Fin 1) (Fin 2)
  have he (N : Matrix (Fin 1 → Fin 2) (Fin 1 → Fin 2) K) :
      Matrix.reindex e e N =
        (show Matrix (Fin 2) (Fin 2) K from
          fun row column => N ![row] ![column]) := by
    ext row column
    have hs (x : Fin 2) : e.symm x = ![x] := by
      funext i
      fin_cases i
      rfl
    simp [Matrix.reindex_apply, hs]
  rw [← he, ← he M]
  exact map_pow (Matrix.reindexAlgEquiv K K e) M m

private theorem generator_matrix_symm (a b : K) :
    (guoWilliamsGenerator a b)ᵀ = guoWilliamsGenerator a b := by
  ext x y
  fin_cases x <;> fin_cases y <;> simp [guoWilliamsGenerator]

private theorem four_B_matrix_symm (a b : K) :
    (guoWilliamsFourRecursiveBMatrix a b)ᵀ =
      guoWilliamsFourRecursiveBMatrix a b := by
  ext x y
  change guoWilliamsGenerator a b y x ^ 3 =
    guoWilliamsGenerator a b x y ^ 3
  have hsym := congrFun (congrFun (generator_matrix_symm a b) x) y
  simpa only [Matrix.transpose_apply] using congrArg (fun value : K => value ^ 3) hsym

/-- The transposed operator matrix of the `m`-th power of the degree-four recursive transfer is `(G
    * B) ^ m`, with `G` the generator and `B` the degree-four recursive `B` matrix. -/
theorem guoWilliamsFourRightPower_matrix (a b : K) (m : ℕ) :
    (show Matrix (Fin 2) (Fin 2) K from
      fun row column =>
        ((guoWilliamsFourRecursiveTransfer a b).val.operatorMatrix ^ m)
          ![column] ![row]) =
      (guoWilliamsGenerator a b *
        guoWilliamsFourRecursiveBMatrix a b) ^ m := by
  let M := (guoWilliamsFourRecursiveTransfer a b).val.operatorMatrix
  have hbase :
      (show Matrix (Fin 2) (Fin 2) K from
        fun row column => M ![row] ![column]) =
        guoWilliamsFourRecursiveBMatrix a b *
          guoWilliamsGenerator a b := by
    ext row column
    exact guoWilliamsFourRecursiveTransfer_matrix a b ![row] ![column]
  calc
    (show Matrix (Fin 2) (Fin 2) K from
      fun row column => (M ^ m) ![column] ![row]) =
        (show Matrix (Fin 2) (Fin 2) K from
          fun row column => (M ^ m) ![row] ![column])ᵀ := rfl
    _ = ((show Matrix (Fin 2) (Fin 2) K from
          fun row column => M ![row] ![column]) ^ m)ᵀ := by
      rw [guoWilliams_widthOne_matrix_pow]
    _ = (guoWilliamsGenerator a b *
          guoWilliamsFourRecursiveBMatrix a b) ^ m := by
      rw [Matrix.transpose_pow, hbase, Matrix.transpose_mul,
        generator_matrix_symm, four_B_matrix_symm]

/-- The right starter matrix of the generator boundary is the generator matrix
    `guoWilliamsGenerator a b`. -/
theorem guoWilliamsGeneratorBoundary_rightMatrix (a b : K) :
    actualRightStarterGMatrix (guoWilliamsF2GeneratorBoundary a b) =
      guoWilliamsGenerator a b := by
  ext row column
  exact congrFun (guoWilliamsF2GeneratorBoundary_sourceValue a b) ![row,column]

end SymPlGH.Bridge
