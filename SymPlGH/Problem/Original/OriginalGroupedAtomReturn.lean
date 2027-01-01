module

public import SymPlGH.Problem.Native.NativeMixedReferencePowerPlacement
public import SymPlGH.Problem.Native.NativePaidReferencePair

/-!
# Return one original atom through the fixed grouped reference
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.CopyPartition

open Matrix
open scoped Classical Kronecker

variable {A B H K : Type} [Fintype H] [Fintype K]

/-- Relabeling a carrier preserves the two-pass rectangle. -/
theorem reindexCarrierPassage_successiveCable (labels : K ≃ H)
    (p : Matrix (H × A) (A × H) ℂ) (q : Matrix (H × B) (B × H) ℂ) :
    reindexCarrierPassage labels (successiveCablePassage p q) =
      successiveCablePassage (reindexCarrierPassage labels p) (reindexCarrierPassage labels q) := by
  ext ⟨h,a,b⟩ ⟨⟨i,j⟩,k⟩
  change ((passageBlock p a i * passageBlock q b j).submatrix labels labels) h k =
    ((passageBlock p a i).submatrix labels labels * (passageBlock q b j).submatrix labels labels) h k
  exact congrFun (congrFun (Matrix.submatrix_mul_equiv _ _ labels labels labels).symm h) k

end SymPlGH.CopyPartition

namespace SymPlGH.TwoSorted.FramedProductData

open SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted.NativePacketCut Matrix
open scoped Classical Kronecker

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} (D : FramedProductData P R)
  {I A B C H Source : Type} [Fintype I] [DecidableEq I]
  [Fintype A] [DecidableEq A] [Nonempty A] [Fintype B] [DecidableEq B] [Nonempty B]
  [Fintype C] [DecidableEq C] [Nonempty C] [Fintype H] [DecidableEq H] [Nonempty H]
  {side : Bool} {colour : I ↪ (Fin l ⊕ Fin r)}
  (control : CheckerboardEncoderControl D.residuePalette side colour D.presentation.field.complexEmbedding)
  (L : NativeRegularBankFactor D side colour Source A)
  (M : NativeRegularBankFactor D side colour Source B)
  (N : NativeRegularBankFactor D side colour Source C)
  (Z : NativeRegularBankFactor D side colour Source H) (name : Source)

local notation "Pal" => D.residuePalette
local notation "Emb" => D.presentation.field.complexEmbedding
local notation "WL" => (fun _ : Fin (L.width*1) => L.shore)
local notation "WM" => (fun _ : Fin (M.width*1) => M.shore)
local notation "WN" => (fun _ : Fin (N.width*1) => N.shore)
local notation "WZ" => (fun _ : Fin (Z.width*1) => Z.shore)
local notation "J" => (L.placement.inclusion 1).submatrix id (oneCodeIndex A).symm
local notation "K" => (M.placement.inclusion 1).submatrix id (oneCodeIndex B).symm
local notation "T" => (N.placement.inclusion 1).submatrix id (oneCodeIndex C).symm
local notation "U" => (Z.placement.inclusion 1).submatrix id (oneCodeIndex H).symm
local notation "a" => (Fintype.card A).pred
local notation "b" => (Fintype.card B).pred
local notation "c" => (Fintype.card C).pred
local notation "Frame" => (L.reference.pair (M.reference.pair N.reference))
local notation "Atom" => (Z.placement.occupiedReference 1)

end SymPlGH.TwoSorted.FramedProductData
