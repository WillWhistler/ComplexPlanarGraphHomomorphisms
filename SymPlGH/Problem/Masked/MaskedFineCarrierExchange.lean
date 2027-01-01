module

public import SymPlGH.Problem.Masked.MaskedHadamardSourceTransport
public import SymPlGH.Problem.Placed.PlacedFineProjectionTable

/-!
# Fine exchange in the original row numbering

The numerical exchange in the double Hadamard coordinates is
pulled back through the original row numbering. Both inclusions
are the same ones used in the marked fine projection.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.TwoSorted.MaskedDoubleHadamardForm

open SymPlGH SymPlGH.CopyPartition Matrix
open scoped Classical Matrix Kronecker

variable {q : ℕ} {P : Presentation q q} {S : Finset (Fin q)}

local notation "H" => (Matrix.of fun a b : Fin q => P.field.complexEmbedding (P.block a b))
local notation "Code" => Fin (Fintype.card (Fin q) / S.card)

/-- The compression of the transported neutral passage uses the
literal normalized fine vectors in the original row numbering. -/
theorem fineCarrier_exchange_original {C : MaskedHadamardClassNumbering H S}
    (F : MaskedDoubleHadamardForm C) (hadamard : Matrix.IsHadamard H) :
    (C.fineInclusionᴴ ⊗ₖ (1 : Matrix Code Code ℂ)) *
      neutralCodePassage (transportCodePassage (normalizedSource H) C.chargedPassage) *
      ((1 : Matrix Code Code ℂ) ⊗ₖ C.fineInclusion) = coordinateCodeExchange := by
  let J := C.fineInclusion
  let J₀ : Matrix (Code × S) S ℂ := hadamardClassIncidence
  let I : Matrix Code Code ℂ := 1
  let N := neutralCodePassage (transportCodePassage (normalizedSource H) C.chargedPassage)
  let src : Code × (Code × S) ≃ Code × Fin q := Equiv.prodCongr (Equiv.refl Code) C.row.symm
  let dst : (Code × S) × Code ≃ Fin q × Code := Equiv.prodCongr C.row.symm (Equiv.refl Code)
  have first : (Jᴴ ⊗ₖ I).submatrix (Equiv.refl (S × Code)) dst = J₀ᴴ ⊗ₖ I := by
    ext ⟨i,j⟩ ⟨x,k⟩
    change star (J₀ (C.row (C.row.symm x)) i) * I j k = star (J₀ x i) * I j k
    rw [C.row.apply_symm_apply]
  have last : (I ⊗ₖ J).submatrix src (Equiv.refl (Code × S)) = I ⊗ₖ J₀ := by
    ext ⟨k,x⟩ ⟨j,i⟩
    change I k j * J₀ (C.row (C.row.symm x)) i = I k j * J₀ x i
    rw [C.row.apply_symm_apply]
  change (Jᴴ ⊗ₖ I) * N * (I ⊗ₖ J) = _
  calc
    _ = ((Jᴴ ⊗ₖ I) * N * (I ⊗ₖ J)).submatrix
        (Equiv.refl (S × Code)) (Equiv.refl (Code × S)) := rfl
    _ = (J₀ᴴ ⊗ₖ I) * N.submatrix dst src * (I ⊗ₖ J₀) := by
      rw [← Matrix.submatrix_mul_equiv _ _ _ src,← Matrix.submatrix_mul_equiv _ _ _ dst,first,last]
    _ = _ := F.fineCarrier_exchange hadamard

end SymPlGH.TwoSorted.MaskedDoubleHadamardForm
