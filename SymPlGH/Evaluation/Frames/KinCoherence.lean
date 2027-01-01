module

public import SymPlGH.Evaluation.Frames.KinFunctor
public import SymPlGH.Evaluation.Frames.WordGenerators

/-!
# The realization of the coherence maps of words

See Lemma 13.19: the realization of the literal associators and unitors of words is the
associator and unitors of the pair words, restricted to the code on every letter
(`RealizationData.phys_assoc`, `phys_unitL`, `phys_unitR`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Frames

open Matrix SymPlGH.CopyPartition SymPlGH.Decision.Spaces OrderedCoordinateMatrix
open WordOpening SymPlGH.Evaluation.Structural
open scoped Matrix Kronecker

namespace CodeOpeningCoordinates

namespace CopyCoordinates

variable {F₁ : Alphabet Unit} {T : Passage F₁} {Kin : CodeOpeningInput T}

section Words

variable {B : CopyCoordinates Kin} {m : ℕ} {hk : B.k = m}

local notation "J[" w "]" => Word.Index F₁.dim (physWord w)
local notation "L[" w "]" => Word.Index (fun _ : Bool => m) w

/-- The code inclusion of words commutes with the associators. -/
theorem kinIota_assoc (X Y Z : Word Bool) :
    B.kinIota hk (.tensor X (.tensor Y Z)) * ofEquiv (Equiv.prodAssoc L[X] L[Y] L[Z]) =
      ofEquiv (Equiv.prodAssoc J[X] J[Y] J[Z]) * B.kinIota hk (.tensor (.tensor X Y) Z) := by
  change (B.kinIota hk X ⊗ₖ (B.kinIota hk Y ⊗ₖ B.kinIota hk Z)) * _ =
    _ * ((B.kinIota hk X ⊗ₖ B.kinIota hk Y) ⊗ₖ B.kinIota hk Z)
  rw [mul_ofEquiv, ofEquiv_mul]
  ext ⟨a, b, c⟩ ⟨⟨a', b'⟩, c'⟩
  simp [mul_assoc]

/-- The code inclusion of words commutes with the left unitors. -/
theorem kinIota_unitL (X : Word Bool) :
    B.kinIota hk X * ofEquiv (Equiv.uniqueProd L[X] Unit) =
      ofEquiv (Equiv.uniqueProd J[X] Unit) * B.kinIota hk (.tensor .empty X) := by
  change B.kinIota hk X * _ = _ * ((1 : Matrix Unit Unit ℂ) ⊗ₖ B.kinIota hk X)
  rw [mul_ofEquiv, ofEquiv_mul]
  ext a ⟨⟨⟩, a'⟩
  simp

/-- The code inclusion of words commutes with the right unitors. -/
theorem kinIota_unitR (X : Word Bool) :
    B.kinIota hk X * ofEquiv (Equiv.prodUnique L[X] Unit) =
      ofEquiv (Equiv.prodUnique J[X] Unit) * B.kinIota hk (.tensor X .empty) := by
  change B.kinIota hk X * _ = _ * (B.kinIota hk X ⊗ₖ (1 : Matrix Unit Unit ℂ))
  rw [mul_ofEquiv, ofEquiv_mul]
  ext a ⟨a', ⟨⟩⟩
  simp

end Words

variable {B : CopyCoordinates Kin} {n : ℕ} {hk : B.k = n + 2} {G : Word Bool → Word Bool → Type}
  {t : ∀ {X Y : Word Bool}, G X Y → Word.Mat (fun _ => n + 2) X Y} {a₀ x₀ : Fin (n + 2)}

local notation "J[" w "]" => Word.Index F₁.dim (physWord w)
local notation "L[" w "]" => Word.Index (fun _ : Bool => n + 2) w

/-- The physical realization sends the associator to the associator. -/
theorem RealizationData.phys_assoc (D : B.RealizationData hk t a₀ x₀) (X Y Z : Word Bool)
    (hM : (ofEquiv (Equiv.prodAssoc L[X] L[Y] L[Z]) : Word.Mat (fun _ => n + 2)
      (.tensor (.tensor X Y) Z) (.tensor X (.tensor Y Z))) ∈
      (ordinary (n + 2) G t).homSpan (.tensor (.tensor X Y) Z) (.tensor X (.tensor Y Z))) :
    D.phys _ hM = ofEquiv (Equiv.prodAssoc J[X] J[Y] J[Z]) *
      codeWord (Kin := Kin) (.tensor (.tensor X Y) Z) := by
  have h := D.physCoord_eq hM (intertwines_assoc D.qcomm X Y Z)
  unfold RealizationData.phys
  rw [h, B.kinIota_assoc, Matrix.mul_assoc, B.kinIota_range]

/-- The physical realization sends the left unitor to the left unitor. -/
theorem RealizationData.phys_unitL (D : B.RealizationData hk t a₀ x₀) (X : Word Bool)
    (hM : (ofEquiv (Equiv.uniqueProd L[X] Unit) : Word.Mat (fun _ => n + 2) (.tensor .empty X) X) ∈
      (ordinary (n + 2) G t).homSpan (.tensor .empty X) X) :
    D.phys _ hM = ofEquiv (Equiv.uniqueProd J[X] Unit) * codeWord (Kin := Kin) (.tensor .empty X) := by
  have h := D.physCoord_eq hM (intertwines_unitL (B.kinR hk) _ _ _ _ _ D.qcomm X)
  unfold RealizationData.phys
  rw [h, B.kinIota_unitL, Matrix.mul_assoc, B.kinIota_range]

/-- The physical realization sends the right unitor to the right unitor. -/
theorem RealizationData.phys_unitR (D : B.RealizationData hk t a₀ x₀) (X : Word Bool)
    (hM : (ofEquiv (Equiv.prodUnique L[X] Unit) : Word.Mat (fun _ => n + 2) (.tensor X .empty) X) ∈
      (ordinary (n + 2) G t).homSpan (.tensor X .empty) X) :
    D.phys _ hM = ofEquiv (Equiv.prodUnique J[X] Unit) * codeWord (Kin := Kin) (.tensor X .empty) := by
  have h := D.physCoord_eq hM (intertwines_unitR (B.kinR hk) _ _ _ _ _ D.qcomm X)
  unfold RealizationData.phys
  rw [h, B.kinIota_unitR, Matrix.mul_assoc, B.kinIota_range]

end CopyCoordinates

end CodeOpeningCoordinates

end SymPlGH.Evaluation.Frames
