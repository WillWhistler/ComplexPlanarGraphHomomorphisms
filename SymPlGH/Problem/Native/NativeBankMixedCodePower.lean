module

public import SymPlGH.Core.Code.CodeDiagramWordCrossingMatrix
public import SymPlGH.Core.GroupedReferenceCopyNaturality
public import SymPlGH.Problem.Native.NativeThreeCodeBank

/-!
# The original mixed code exchange on a selected bank current

Both code generators use the occupied carrier at the same original
bank label. The marked two-source exchange therefore cables to both
regular words in that original pair of coordinates.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.TwoSorted.FramedProductData

open SymPlGH.CopyPartition SymPlGH.TwoSorted.MarkedRectangularOperator Matrix
open scoped Classical Matrix

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  (D : FramedProductData P R)
  {I A B Source : Type} [Fintype I] [DecidableEq I] [Nonempty I]
  [Fintype A] [DecidableEq A] [Nonempty A] [Fintype B] [DecidableEq B] [Nonempty B]
  {side : Bool} {colour : I ↪ (Fin l ⊕ Fin r)}
  {Q : NativeUniformCodeModel D.residuePalette side colour D.presentation.field.complexEmbedding}
  (bank : NativeBankShoreData Q) (x : bank.Label)
  (L : NativeRegularBankFactor D side colour Source A) (M : NativeRegularBankFactor D side colour Source B)
  (start stop : Source)

local notation "pal" => D.residuePalette
local notation "emb" => D.presentation.field.complexEmbedding
local notation "LWord" => (fun _ : Fin (L.width*1) => L.shore)
local notation "RWord" => (fun _ : Fin (M.width*1) => M.shore)
local notation "J" => (L.placement.inclusion 1).submatrix id (oneCodeIndex A).symm
local notation "K" => (M.placement.inclusion 1).submatrix id (oneCodeIndex B).symm
local notation "site" => (fun _ : Fin 1 => side)
local notation "H" => physicalPinChart (singleHostNumbering colour)
local notation "p" => D.bankLetterCodePassage bank x L.placement (start := start) (stop := stop) L.probes
local notation "q" => D.bankLetterCodePassage bank x M.placement (start := start) (stop := stop) M.probes

end SymPlGH.TwoSorted.FramedProductData
