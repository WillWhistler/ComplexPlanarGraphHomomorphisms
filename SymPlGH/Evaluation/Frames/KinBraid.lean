module

public import SymPlGH.Evaluation.Frames.KinCoherence

@[expose] public section

attribute [local simp] Function.swap

/-!
# The crossing of words of the code

See Lemma 13.19 and Section 17: the crossing of two pair words realizing
literal words, compressed to copy coordinates (`CopyCoordinates.wordCross`). The crossing commutes
with the projection onto the code on every letter (naturality of the passage for the generated map
`P_K`), so it slides along the copy-basis inclusion (`CopyCoordinates.cross_kinIota`).
-/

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

local notation "J[" w "]" => Word.Index F₁.dim (physWord w)

section Words

variable (B : CopyCoordinates Kin) {m : ℕ} (hk : B.k = m)

local notation "L[" w "]" => Word.Index (fun _ : Bool => m) w

/-- The crossing of physical words commutes with the tensor product of the code projections. -/
theorem cross_codeWord (X Y : Word Bool) :
    T.c (physWord X) (physWord Y) * (codeWord (Kin := Kin) X ⊗ₖ codeWord (Kin := Kin) Y) =
      (codeWord (Kin := Kin) Y ⊗ₖ codeWord (Kin := Kin) X) * T.c (physWord X) (physWord Y) := by
  have l := T.natural_left (codeWord_mem (Kin := Kin) X) (physWord Y)
  have r := T.natural_right (physWord X) (codeWord_mem (Kin := Kin) Y)
  have split : (codeWord (Kin := Kin) X ⊗ₖ codeWord (Kin := Kin) Y : Matrix (J[X] × J[Y]) (J[X] × J[Y]) ℂ) =
      (codeWord (Kin := Kin) X ⊗ₖ (1 : Matrix J[Y] J[Y] ℂ)) * ((1 : Matrix J[X] J[X] ℂ) ⊗ₖ codeWord (Kin := Kin) Y) := by
    rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
  have split' : (codeWord (Kin := Kin) Y ⊗ₖ codeWord (Kin := Kin) X : Matrix (J[Y] × J[X]) (J[Y] × J[X]) ℂ) =
      ((1 : Matrix J[Y] J[Y] ℂ) ⊗ₖ codeWord (Kin := Kin) X) * (codeWord (Kin := Kin) Y ⊗ₖ (1 : Matrix J[X] J[X] ℂ)) := by
    rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
  rw [split, split', ← Matrix.mul_assoc, l, Matrix.mul_assoc, r, ← Matrix.mul_assoc]

/-- The code projection of a tensor word is the Kronecker product of the code projections. -/
theorem codeWord_tensor (X Y : Word Bool) :
    codeWord (Kin := Kin) (.tensor X Y) = codeWord (Kin := Kin) X ⊗ₖ codeWord (Kin := Kin) Y := rfl

/-- The crossing of two words in copy coordinates. -/
def wordCross (X Y : Word Bool) : Matrix L[.tensor Y X] L[.tensor X Y] ℂ :=
  (B.kinIota hk (.tensor Y X))ᴴ * T.c (physWord X) (physWord Y) * B.kinIota hk (.tensor X Y)

/-- The crossing of the physical words of `X` and `Y` restricted to the code is the word crossing
    of the code. -/
theorem cross_kinIota (X Y : Word Bool) :
    T.c (physWord X) (physWord Y) * B.kinIota hk (.tensor X Y) =
      B.kinIota hk (.tensor Y X) * B.wordCross hk X Y := by
  have fixX : (codeWord (Kin := Kin) X ⊗ₖ codeWord (Kin := Kin) Y) * B.kinIota hk (.tensor X Y) =
      B.kinIota hk (.tensor X Y) := by
    rw [← codeWord_tensor, ← B.kinIota_range (hk := hk) (.tensor X Y), Matrix.mul_assoc,
      B.kinIota_isometry, Matrix.mul_one]
  rw [wordCross, ← Matrix.mul_assoc, ← Matrix.mul_assoc, B.kinIota_range (hk := hk) (.tensor Y X),
    codeWord_tensor, ← cross_codeWord, Matrix.mul_assoc, fixX]

/-- The code inclusion of a word is left-cancellable. -/
theorem kinIota_cancel {X Y : Word Bool} {g g' : Matrix L[Y] L[X] ℂ}
    (h : B.kinIota hk Y * g = B.kinIota hk Y * g') : g = g' := by
  have e := congrArg (fun M => (B.kinIota hk Y)ᴴ * M) h
  simp only [← Matrix.mul_assoc, B.kinIota_isometry, Matrix.one_mul] at e
  exact e

/-- The literal hexagon of the coordinate flips. -/
theorem literal_hexagon (X Y Z : Word Bool) :
    ofEquiv (Equiv.prodAssoc L[Y] L[Z] L[X]) * ofEquiv (Equiv.prodComm L[X] (L[Y] × L[Z])) *
        ofEquiv (Equiv.prodAssoc L[X] L[Y] L[Z]) =
      ((1 : Matrix L[Y] L[Y] ℂ) ⊗ₖ ofEquiv (Equiv.prodComm L[X] L[Z])) *
        ofEquiv (Equiv.prodAssoc L[Y] L[X] L[Z]) *
        (ofEquiv (Equiv.prodComm L[X] L[Y]) ⊗ₖ (1 : Matrix L[Z] L[Z] ℂ)) := by
  rw [ofEquiv_kronecker_one, one_kronecker_ofEquiv, ofEquiv_trans, ofEquiv_trans, ofEquiv_trans,
    ofEquiv_trans]
  congr 1

/-- The hexagon of the word crossings in copy coordinates. -/
theorem wordCross_hexagon (X Y Z : Word Bool) :
    ofEquiv (Equiv.prodAssoc L[Y] L[Z] L[X]) * B.wordCross hk X (.tensor Y Z) *
        ofEquiv (Equiv.prodAssoc L[X] L[Y] L[Z]) =
      ((1 : Matrix L[Y] L[Y] ℂ) ⊗ₖ B.wordCross hk X Z) * ofEquiv (Equiv.prodAssoc L[Y] L[X] L[Z]) *
        (B.wordCross hk X Y ⊗ₖ (1 : Matrix L[Z] L[Z] ℂ)) := by
  refine B.kinIota_cancel hk (X := .tensor (.tensor X Y) Z) (Y := .tensor Y (.tensor Z X)) ?_
  have hex := T.hexagon_forward (physWord X) (physWord Y) (physWord Z)
  have a1 := B.kinIota_assoc (hk := hk) Y Z X
  have a2 := B.kinIota_assoc (hk := hk) X Y Z
  have a3 := B.kinIota_assoc (hk := hk) Y X Z
  have sXYZ := B.cross_kinIota hk X (.tensor Y Z)
  have sXZ := B.cross_kinIota hk X Z
  have sXY := B.cross_kinIota hk X Y
  calc B.kinIota hk (.tensor Y (.tensor Z X)) *
        (ofEquiv (Equiv.prodAssoc L[Y] L[Z] L[X]) * B.wordCross hk X (.tensor Y Z) *
          ofEquiv (Equiv.prodAssoc L[X] L[Y] L[Z]))
      = ofEquiv (Equiv.prodAssoc J[Y] J[Z] J[X]) * T.c (physWord X) (.tensor (physWord Y) (physWord Z)) *
          ofEquiv (Equiv.prodAssoc J[X] J[Y] J[Z]) * B.kinIota hk (.tensor (.tensor X Y) Z) := by
        have a1' (M : Matrix L[.tensor (.tensor Y Z) X] L[.tensor (.tensor X Y) Z] ℂ) :
            B.kinIota hk (.tensor Y (.tensor Z X)) * (ofEquiv (Equiv.prodAssoc L[Y] L[Z] L[X]) * M) =
              ofEquiv (Equiv.prodAssoc J[Y] J[Z] J[X]) * (B.kinIota hk (.tensor (.tensor Y Z) X) * M) := by
          rw [← Matrix.mul_assoc, a1, Matrix.mul_assoc]
        have s' (M : Matrix L[.tensor X (.tensor Y Z)] L[.tensor (.tensor X Y) Z] ℂ) :
            B.kinIota hk (.tensor (.tensor Y Z) X) * (B.wordCross hk X (.tensor Y Z) * M) =
              T.c (physWord X) (.tensor (physWord Y) (physWord Z)) *
                (B.kinIota hk (.tensor X (.tensor Y Z)) * M) := by
          rw [← Matrix.mul_assoc, ← sXYZ, Matrix.mul_assoc]
        simp only [Matrix.mul_assoc]
        rw [a1', s', a2]
    _ = ((1 : Matrix J[Y] J[Y] ℂ) ⊗ₖ T.c (physWord X) (physWord Z)) *
          ofEquiv (Equiv.prodAssoc J[Y] J[X] J[Z]) *
          (T.c (physWord X) (physWord Y) ⊗ₖ (1 : Matrix J[Z] J[Z] ℂ)) *
          B.kinIota hk (.tensor (.tensor X Y) Z) := by rw [hex]
    _ = _ := by
        have t1 : B.kinIota hk (.tensor Y (.tensor Z X)) *
            ((1 : Matrix L[Y] L[Y] ℂ) ⊗ₖ B.wordCross hk X Z) =
            ((1 : Matrix J[Y] J[Y] ℂ) ⊗ₖ T.c (physWord X) (physWord Z)) *
              B.kinIota hk (.tensor Y (.tensor X Z)) := by
          rw [kinIota_tensor (B := B) (hk := hk) Y (.tensor Z X), ← Matrix.mul_kronecker_mul,
            Matrix.mul_one, ← sXZ, kinIota_tensor (B := B) (hk := hk) Y (.tensor X Z),
            ← Matrix.mul_kronecker_mul, Matrix.one_mul]
        have t3 : B.kinIota hk (.tensor (.tensor Y X) Z) *
            (B.wordCross hk X Y ⊗ₖ (1 : Matrix L[Z] L[Z] ℂ)) =
            (T.c (physWord X) (physWord Y) ⊗ₖ (1 : Matrix J[Z] J[Z] ℂ)) *
              B.kinIota hk (.tensor (.tensor X Y) Z) := by
          rw [kinIota_tensor (B := B) (hk := hk) (.tensor Y X) Z, ← Matrix.mul_kronecker_mul,
            Matrix.mul_one, ← sXY, kinIota_tensor (B := B) (hk := hk) (.tensor X Y) Z,
            ← Matrix.mul_kronecker_mul, Matrix.one_mul]
        symm
        calc B.kinIota hk (.tensor Y (.tensor Z X)) *
              (((1 : Matrix L[Y] L[Y] ℂ) ⊗ₖ B.wordCross hk X Z) *
                ofEquiv (Equiv.prodAssoc L[Y] L[X] L[Z]) *
                (B.wordCross hk X Y ⊗ₖ (1 : Matrix L[Z] L[Z] ℂ)))
            = ((1 : Matrix J[Y] J[Y] ℂ) ⊗ₖ T.c (physWord X) (physWord Z)) *
                (B.kinIota hk (.tensor Y (.tensor X Z)) * ofEquiv (Equiv.prodAssoc L[Y] L[X] L[Z])) *
                (B.wordCross hk X Y ⊗ₖ (1 : Matrix L[Z] L[Z] ℂ)) := by
              rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, t1]
              simp only [Matrix.mul_assoc]
          _ = ((1 : Matrix J[Y] J[Y] ℂ) ⊗ₖ T.c (physWord X) (physWord Z)) *
                ofEquiv (Equiv.prodAssoc J[Y] J[X] J[Z]) *
                (B.kinIota hk (.tensor (.tensor Y X) Z) *
                  (B.wordCross hk X Y ⊗ₖ (1 : Matrix L[Z] L[Z] ℂ))) := by
              rw [a3]
              simp only [Matrix.mul_assoc]
          _ = _ := by
              rw [t3]
              simp only [Matrix.mul_assoc]

/-- The code inclusion of words commutes with the inverse associators. -/
theorem kinIota_assoc_symm (X Y Z : Word Bool) :
    B.kinIota hk (.tensor (.tensor X Y) Z) * ofEquiv (Equiv.prodAssoc L[X] L[Y] L[Z]).symm =
      ofEquiv (Equiv.prodAssoc J[X] J[Y] J[Z]).symm * B.kinIota hk (.tensor X (.tensor Y Z)) := by
  change ((B.kinIota hk X ⊗ₖ B.kinIota hk Y) ⊗ₖ B.kinIota hk Z) * _ =
    _ * (B.kinIota hk X ⊗ₖ (B.kinIota hk Y ⊗ₖ B.kinIota hk Z))
  rw [mul_ofEquiv, ofEquiv_mul]
  ext ⟨⟨a, b⟩, c⟩ ⟨a', b', c'⟩
  simp [mul_assoc]

/-- The literal reverse hexagon of the coordinate flips. -/
theorem literal_hexagon_rev (X Y Z : Word Bool) :
    ofEquiv (Equiv.prodAssoc L[Z] L[X] L[Y]).symm * ofEquiv (Equiv.prodComm (L[X] × L[Y]) L[Z]) *
        ofEquiv (Equiv.prodAssoc L[X] L[Y] L[Z]).symm =
      (ofEquiv (Equiv.prodComm L[X] L[Z]) ⊗ₖ (1 : Matrix L[Y] L[Y] ℂ)) *
        ofEquiv (Equiv.prodAssoc L[X] L[Z] L[Y]).symm *
        ((1 : Matrix L[X] L[X] ℂ) ⊗ₖ ofEquiv (Equiv.prodComm L[Y] L[Z])) := by
  rw [ofEquiv_kronecker_one, one_kronecker_ofEquiv, ofEquiv_trans, ofEquiv_trans, ofEquiv_trans,
    ofEquiv_trans]
  congr 1

/-- The reverse hexagon of the word crossings in copy coordinates. -/
theorem wordCross_hexagon_rev (X Y Z : Word Bool) :
    ofEquiv (Equiv.prodAssoc L[Z] L[X] L[Y]).symm * B.wordCross hk (.tensor X Y) Z *
        ofEquiv (Equiv.prodAssoc L[X] L[Y] L[Z]).symm =
      (B.wordCross hk X Z ⊗ₖ (1 : Matrix L[Y] L[Y] ℂ)) * ofEquiv (Equiv.prodAssoc L[X] L[Z] L[Y]).symm *
        ((1 : Matrix L[X] L[X] ℂ) ⊗ₖ B.wordCross hk Y Z) := by
  refine B.kinIota_cancel hk (X := .tensor X (.tensor Y Z)) (Y := .tensor (.tensor Z X) Y) ?_
  have hex := T.hexagon_reverse (physWord X) (physWord Y) (physWord Z)
  have a1 := B.kinIota_assoc_symm (hk := hk) Z X Y
  have a2 := B.kinIota_assoc_symm (hk := hk) X Y Z
  have a3 := B.kinIota_assoc_symm (hk := hk) X Z Y
  have sXYZ := B.cross_kinIota hk (.tensor X Y) Z
  have sXZ := B.cross_kinIota hk X Z
  have sYZ := B.cross_kinIota hk Y Z
  calc B.kinIota hk (.tensor (.tensor Z X) Y) *
        (ofEquiv (Equiv.prodAssoc L[Z] L[X] L[Y]).symm * B.wordCross hk (.tensor X Y) Z *
          ofEquiv (Equiv.prodAssoc L[X] L[Y] L[Z]).symm)
      = ofEquiv (Equiv.prodAssoc J[Z] J[X] J[Y]).symm * T.c (.tensor (physWord X) (physWord Y)) (physWord Z) *
          ofEquiv (Equiv.prodAssoc J[X] J[Y] J[Z]).symm * B.kinIota hk (.tensor X (.tensor Y Z)) := by
        have a1' (M : Matrix L[.tensor Z (.tensor X Y)] L[.tensor X (.tensor Y Z)] ℂ) :
            B.kinIota hk (.tensor (.tensor Z X) Y) * (ofEquiv (Equiv.prodAssoc L[Z] L[X] L[Y]).symm * M) =
              ofEquiv (Equiv.prodAssoc J[Z] J[X] J[Y]).symm * (B.kinIota hk (.tensor Z (.tensor X Y)) * M) := by
          rw [← Matrix.mul_assoc, a1, Matrix.mul_assoc]
        have s' (M : Matrix L[.tensor (.tensor X Y) Z] L[.tensor X (.tensor Y Z)] ℂ) :
            B.kinIota hk (.tensor Z (.tensor X Y)) * (B.wordCross hk (.tensor X Y) Z * M) =
              T.c (.tensor (physWord X) (physWord Y)) (physWord Z) *
                (B.kinIota hk (.tensor (.tensor X Y) Z) * M) := by
          rw [← Matrix.mul_assoc, ← sXYZ, Matrix.mul_assoc]
        simp only [Matrix.mul_assoc]
        rw [a1', s', a2]
    _ = (T.c (physWord X) (physWord Z) ⊗ₖ (1 : Matrix J[Y] J[Y] ℂ)) *
          ofEquiv (Equiv.prodAssoc J[X] J[Z] J[Y]).symm *
          ((1 : Matrix J[X] J[X] ℂ) ⊗ₖ T.c (physWord Y) (physWord Z)) *
          B.kinIota hk (.tensor X (.tensor Y Z)) := by rw [hex]
    _ = _ := by
        have t1 : B.kinIota hk (.tensor (.tensor Z X) Y) *
            (B.wordCross hk X Z ⊗ₖ (1 : Matrix L[Y] L[Y] ℂ)) =
            (T.c (physWord X) (physWord Z) ⊗ₖ (1 : Matrix J[Y] J[Y] ℂ)) *
              B.kinIota hk (.tensor (.tensor X Z) Y) := by
          rw [kinIota_tensor (B := B) (hk := hk) (.tensor Z X) Y, ← Matrix.mul_kronecker_mul,
            Matrix.mul_one, ← sXZ, kinIota_tensor (B := B) (hk := hk) (.tensor X Z) Y,
            ← Matrix.mul_kronecker_mul, Matrix.one_mul]
        have t3 : B.kinIota hk (.tensor X (.tensor Z Y)) *
            ((1 : Matrix L[X] L[X] ℂ) ⊗ₖ B.wordCross hk Y Z) =
            ((1 : Matrix J[X] J[X] ℂ) ⊗ₖ T.c (physWord Y) (physWord Z)) *
              B.kinIota hk (.tensor X (.tensor Y Z)) := by
          rw [kinIota_tensor (B := B) (hk := hk) X (.tensor Z Y), ← Matrix.mul_kronecker_mul,
            Matrix.mul_one, ← sYZ, kinIota_tensor (B := B) (hk := hk) X (.tensor Y Z),
            ← Matrix.mul_kronecker_mul, Matrix.one_mul]
        symm
        calc B.kinIota hk (.tensor (.tensor Z X) Y) *
              ((B.wordCross hk X Z ⊗ₖ (1 : Matrix L[Y] L[Y] ℂ)) *
                ofEquiv (Equiv.prodAssoc L[X] L[Z] L[Y]).symm *
                ((1 : Matrix L[X] L[X] ℂ) ⊗ₖ B.wordCross hk Y Z))
            = (T.c (physWord X) (physWord Z) ⊗ₖ (1 : Matrix J[Y] J[Y] ℂ)) *
                (B.kinIota hk (.tensor (.tensor X Z) Y) * ofEquiv (Equiv.prodAssoc L[X] L[Z] L[Y]).symm) *
                ((1 : Matrix L[X] L[X] ℂ) ⊗ₖ B.wordCross hk Y Z) := by
              rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, t1]
              simp only [Matrix.mul_assoc]
          _ = (T.c (physWord X) (physWord Z) ⊗ₖ (1 : Matrix J[Y] J[Y] ℂ)) *
                ofEquiv (Equiv.prodAssoc J[X] J[Z] J[Y]).symm *
                (B.kinIota hk (.tensor X (.tensor Z Y)) *
                  ((1 : Matrix L[X] L[X] ℂ) ⊗ₖ B.wordCross hk Y Z)) := by
              rw [a3]
              simp only [Matrix.mul_assoc]
          _ = _ := by
              rw [t3]
              simp only [Matrix.mul_assoc]

/-- Conjugating a reindexed matrix by the matrix of an equivalence cancels the reindexing. -/
theorem ofEquiv_conj_cancel {α β γ δ : Type} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    [DecidableEq α] [DecidableEq β] [DecidableEq γ] [DecidableEq δ]
    (e : γ ≃ δ) (f : α ≃ β) (M : Matrix γ β ℂ) :
    (ofEquiv e)ᴴ * (ofEquiv e * M * ofEquiv f) * (ofEquiv f)ᴴ = M := by
  rw [ofEquiv_adj, ofEquiv_adj, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ofEquiv_trans,
    Equiv.self_trans_symm, ofEquiv_refl, Matrix.one_mul, Matrix.mul_assoc, ofEquiv_trans,
    Equiv.symm_trans_self, ofEquiv_refl, Matrix.mul_one]

/-- Conjugating a reindexed matrix by the matrix of an equivalence cancels the reindexing. -/
theorem ofEquiv_conj_cancel' {α β γ δ : Type} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    [DecidableEq α] [DecidableEq β] [DecidableEq γ] [DecidableEq δ]
    (e : δ ≃ γ) (f : β ≃ α) (M : Matrix γ β ℂ) :
    ofEquiv e * (ofEquiv e.symm * M * ofEquiv f.symm * ofEquiv f) = M := by
  rw [Matrix.mul_assoc _ (ofEquiv f.symm), ofEquiv_trans, Equiv.self_trans_symm, ofEquiv_refl,
    Matrix.mul_one, ← Matrix.mul_assoc, ofEquiv_trans, Equiv.symm_trans_self,
    ofEquiv_refl, Matrix.one_mul]

/-- The crossing with the empty physical word on the left is the swap of the unit factor. -/
theorem cross_empty_left (Y : Word Bool) :
    T.c .empty (physWord Y) = ofEquiv (Equiv.prodComm Unit J[Y]) := by
  ext ⟨x, u⟩ ⟨v, x'⟩
  rw [Passage.c_empty_left, ofEquiv_apply]
  simp [Prod.ext_iff]

/-- The crossing with the empty physical word on the right is the swap of the unit factor. -/
theorem cross_empty_right (X : Word Bool) :
    T.c (physWord X) .empty = ofEquiv (Equiv.prodComm J[X] Unit) := by
  ext ⟨u, x⟩ ⟨x', v⟩
  rw [Passage.c_empty_right, ofEquiv_apply]
  simp [Prod.ext_iff]

/-- The word crossing with the empty word on the left is the swap of the unit factor. -/
theorem wordCross_empty_left (Y : Word Bool) :
    B.wordCross hk .empty Y = ofEquiv (Equiv.prodComm Unit L[Y]) := by
  rw [wordCross, cross_empty_left]
  change (B.kinIota hk Y ⊗ₖ (1 : Matrix Unit Unit ℂ))ᴴ * _ * ((1 : Matrix Unit Unit ℂ) ⊗ₖ B.kinIota hk Y) = _
  have nat : ofEquiv (Equiv.prodComm Unit J[Y]) * ((1 : Matrix Unit Unit ℂ) ⊗ₖ B.kinIota hk Y) =
      (B.kinIota hk Y ⊗ₖ (1 : Matrix Unit Unit ℂ)) * ofEquiv (Equiv.prodComm Unit L[Y]) := by
    rw [mul_ofEquiv, ofEquiv_mul]
    ext ⟨y, u⟩ ⟨u', y'⟩
    simp
  rw [Matrix.mul_assoc, nat, ← Matrix.mul_assoc, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
    B.kinIota_isometry, Matrix.conjTranspose_one, Matrix.one_mul, Matrix.one_kronecker_one, Matrix.one_mul]

/-- The word crossing with the empty word on the right is the swap of the unit factor. -/
theorem wordCross_empty_right (X : Word Bool) :
    B.wordCross hk X .empty = ofEquiv (Equiv.prodComm L[X] Unit) := by
  rw [wordCross, cross_empty_right]
  change ((1 : Matrix Unit Unit ℂ) ⊗ₖ B.kinIota hk X)ᴴ * _ * (B.kinIota hk X ⊗ₖ (1 : Matrix Unit Unit ℂ)) = _
  have nat : ofEquiv (Equiv.prodComm J[X] Unit) * (B.kinIota hk X ⊗ₖ (1 : Matrix Unit Unit ℂ)) =
      ((1 : Matrix Unit Unit ℂ) ⊗ₖ B.kinIota hk X) * ofEquiv (Equiv.prodComm L[X] Unit) := by
    rw [mul_ofEquiv, ofEquiv_mul]
    ext ⟨u, x⟩ ⟨x', u'⟩
    simp
  rw [Matrix.mul_assoc, nat, ← Matrix.mul_assoc, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
    B.kinIota_isometry, Matrix.conjTranspose_one, Matrix.one_mul, Matrix.one_kronecker_one, Matrix.one_mul]

end Words

section Intertwined

variable {B : CopyCoordinates Kin} {n : ℕ} {hk : B.k = n + 2} {G : Word Bool → Word Bool → Type}
  {t : ∀ {X Y : Word Bool}, G X Y → Word.Mat (fun _ => n + 2) X Y} {a₀ x₀ : Fin (n + 2)}

local notation "L[" w "]" => Word.Index (fun _ : Bool => n + 2) w

/-- The code inclusions intertwine the crossing with the empty word on the left. -/
theorem cross_intertwines_empty_left (D : B.RealizationData hk t a₀ x₀) (Y : Word Bool) :
    B.KinIntertwines hk a₀ x₀ (X := .tensor .empty Y) (Y := .tensor Y .empty)
      (ofEquiv (Equiv.prodComm Unit L[Y])) (B.wordCross hk .empty Y) := by
  obtain ⟨adj, idem, left, right⟩ := D.multiplicity_laws
  have h := (intertwines_unitL (B.kinR hk) _ _ _ _ _ D.qcomm Y).comp idem
    ((intertwines_unitR (B.kinR hk) _ _ _ _ _ D.qcomm Y).adjoint adj left right)
  have e : (ofEquiv (Equiv.prodUnique L[Y] Unit))ᴴ * ofEquiv (Equiv.uniqueProd L[Y] Unit) =
      ofEquiv (Equiv.prodComm Unit L[Y]) := by
    rw [ofEquiv_adj, ofEquiv_trans]
    congr 1
  rw [B.wordCross_empty_left]
  rw [e] at h
  exact h

/-- The code inclusions intertwine the crossing with the empty word on the right. -/
theorem cross_intertwines_empty_right (D : B.RealizationData hk t a₀ x₀) (X : Word Bool) :
    B.KinIntertwines hk a₀ x₀ (X := .tensor X .empty) (Y := .tensor .empty X)
      (ofEquiv (Equiv.prodComm L[X] Unit)) (B.wordCross hk X .empty) := by
  obtain ⟨adj, idem, left, right⟩ := D.multiplicity_laws
  have h := (intertwines_unitR (B.kinR hk) _ _ _ _ _ D.qcomm X).comp idem
    ((intertwines_unitL (B.kinR hk) _ _ _ _ _ D.qcomm X).adjoint adj left right)
  have e : (ofEquiv (Equiv.uniqueProd L[X] Unit))ᴴ * ofEquiv (Equiv.prodUnique L[X] Unit) =
      ofEquiv (Equiv.prodComm L[X] Unit) := by
    rw [ofEquiv_adj, ofEquiv_trans]
    congr 1
  rw [B.wordCross_empty_right]
  rw [e] at h
  exact h

/-- The code inclusions intertwine the crossing of two letters. -/
theorem cross_intertwines_letters (D : B.RealizationData hk t a₀ x₀) (a b : Bool) :
    B.KinIntertwines hk a₀ x₀ (X := .tensor (.letter a) (.letter b)) (Y := .tensor (.letter b) (.letter a))
      (ofEquiv (Equiv.prodComm (Fin (n + 2)) (Fin (n + 2)))) (B.wordCross hk (.letter a) (.letter b)) := by
  obtain ⟨_, _, _, right⟩ := D.multiplicity_laws
  have h := (intertwines_flip (B.kinR hk) _ _ _ _ _ a b).restrict D.qcomm right
  rw [show (B.kinR hk).submatrix (twoCodeIndex (Fin (n + 2))).symm (twoCodeIndex (Fin (n + 2))).symm =
    (B.reindex (n + 2) hk).selfPassage from B.selfPorts_reindex_submatrix hk] at h
  exact h

/-- If the code inclusions intertwine the crossings of `X` with `Y` and `Z`, they intertwine that
    with `Y ⊗ Z`. -/
theorem cross_intertwines_step_right (D : B.RealizationData hk t a₀ x₀) (X Y Z : Word Bool)
    (hY : B.KinIntertwines hk a₀ x₀ (X := .tensor X Y) (Y := .tensor Y X)
      (ofEquiv (Equiv.prodComm L[X] L[Y])) (B.wordCross hk X Y))
    (hZ : B.KinIntertwines hk a₀ x₀ (X := .tensor X Z) (Y := .tensor Z X)
      (ofEquiv (Equiv.prodComm L[X] L[Z])) (B.wordCross hk X Z)) :
    B.KinIntertwines hk a₀ x₀ (X := .tensor X (.tensor Y Z)) (Y := .tensor (.tensor Y Z) X)
      (ofEquiv (Equiv.prodComm L[X] (L[Y] × L[Z]))) (B.wordCross hk X (.tensor Y Z)) := by
  obtain ⟨adj, idem, left, right⟩ := D.multiplicity_laws
  have hQ := D.qcomm
  have h1 := hY.tensor (intertwines_one hQ Z)
  have h2 := intertwines_assoc hQ Y X Z
  have h3 := (intertwines_one hQ Y).tensor hZ
  have hA1 := (intertwines_assoc hQ Y Z X).adjoint adj left right
  have hA2 := (intertwines_assoc hQ X Y Z).adjoint adj left right
  have h := (hA2.comp idem ((h1.comp idem h2).comp idem h3)).comp idem hA1
  refine Intertwines.congr ?_ ?_ h
  · rw [← Matrix.mul_assoc (_ ⊗ₖ _) (ofEquiv _), ← literal_hexagon, ← Matrix.mul_assoc]
    exact ofEquiv_conj_cancel _ _ _
  · rw [← Matrix.mul_assoc (_ ⊗ₖ B.wordCross hk X Z) (ofEquiv _), ← B.wordCross_hexagon hk X Y Z,
      ← Matrix.mul_assoc]
    exact ofEquiv_conj_cancel _ _ _

/-- If the code inclusions intertwine the crossings of `X` and `Y` with `Z`, they intertwine that
    of `X ⊗ Y`. -/
theorem cross_intertwines_step_left (D : B.RealizationData hk t a₀ x₀) (X Y Z : Word Bool)
    (hX : B.KinIntertwines hk a₀ x₀ (X := .tensor X Z) (Y := .tensor Z X)
      (ofEquiv (Equiv.prodComm L[X] L[Z])) (B.wordCross hk X Z))
    (hY : B.KinIntertwines hk a₀ x₀ (X := .tensor Y Z) (Y := .tensor Z Y)
      (ofEquiv (Equiv.prodComm L[Y] L[Z])) (B.wordCross hk Y Z)) :
    B.KinIntertwines hk a₀ x₀ (X := .tensor (.tensor X Y) Z) (Y := .tensor Z (.tensor X Y))
      (ofEquiv (Equiv.prodComm (L[X] × L[Y]) L[Z])) (B.wordCross hk (.tensor X Y) Z) := by
  obtain ⟨adj, idem, left, right⟩ := D.multiplicity_laws
  have hQ := D.qcomm
  have h1 := (intertwines_one hQ X).tensor hY
  have h2 := (intertwines_assoc hQ X Z Y).adjoint adj left right
  have h3 := hX.tensor (intertwines_one hQ Y)
  have hA1 := intertwines_assoc hQ Z X Y
  have hA2 := intertwines_assoc hQ X Y Z
  have h := (hA2.comp idem ((h1.comp idem h2).comp idem h3)).comp idem hA1
  refine Intertwines.congr ?_ ?_ h
  · rw [ofEquiv_adj, ← Matrix.mul_assoc (_ ⊗ₖ _) (ofEquiv _), ← literal_hexagon_rev]
    exact ofEquiv_conj_cancel' _ _ _
  · rw [ofEquiv_adj, ← Matrix.mul_assoc (B.wordCross hk X Z ⊗ₖ _) (ofEquiv _),
      ← B.wordCross_hexagon_rev hk X Y Z]
    exact ofEquiv_conj_cancel' _ _ _

/-- The code inclusions intertwine the crossing of a letter with every word. -/
theorem cross_intertwines_letter (D : B.RealizationData hk t a₀ x₀) (a : Bool) :
    ∀ Y : Word Bool, B.KinIntertwines hk a₀ x₀ (X := .tensor (.letter a) Y) (Y := .tensor Y (.letter a))
      (ofEquiv (Equiv.prodComm L[.letter a] L[Y])) (B.wordCross hk (.letter a) Y)
  | .empty => cross_intertwines_empty_right D (.letter a)
  | .letter b => cross_intertwines_letters D a b
  | .tensor Y Z => cross_intertwines_step_right D (.letter a) Y Z
      (cross_intertwines_letter D a Y) (cross_intertwines_letter D a Z)

/-- **The literal flip of two words is intertwined with the crossing of the pair words**. -/
theorem cross_intertwines (D : B.RealizationData hk t a₀ x₀) :
    ∀ X Y : Word Bool, B.KinIntertwines hk a₀ x₀ (X := .tensor X Y) (Y := .tensor Y X)
      (ofEquiv (Equiv.prodComm L[X] L[Y])) (B.wordCross hk X Y)
  | .empty, Y => cross_intertwines_empty_left D Y
  | .letter a, Y => cross_intertwines_letter D a Y
  | .tensor X₁ X₂, Y => cross_intertwines_step_left D X₁ X₂ Y
      (cross_intertwines D X₁ Y) (cross_intertwines D X₂ Y)

/-- **The realization of the literal flip of two words** is the crossing of the pair words restricted
to the code on every letter. -/
theorem RealizationData.phys_cross (D : B.RealizationData hk t a₀ x₀) (X Y : Word Bool)
    (hM : (ofEquiv (Equiv.prodComm L[X] L[Y]) : Word.Mat (fun _ => n + 2) (.tensor X Y) (.tensor Y X)) ∈
      (ordinary (n + 2) G t).homSpan (.tensor X Y) (.tensor Y X)) :
    D.phys _ hM = T.c (physWord X) (physWord Y) *
      (codeWord (Kin := Kin) X ⊗ₖ codeWord (Kin := Kin) Y) := by
  have h := D.physCoord_eq hM (cross_intertwines D X Y)
  unfold RealizationData.phys
  rw [h, ← B.cross_kinIota hk X Y, Matrix.mul_assoc, B.kinIota_range]
  rfl

end Intertwined

end CopyCoordinates

end CodeOpeningCoordinates

end SymPlGH.Evaluation.Frames
