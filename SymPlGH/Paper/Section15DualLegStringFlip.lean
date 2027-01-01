module

public import SymPlGH.Paper.Section15DualLegTransport

/-!
# Lemma 15.17(a): concatenations of the strings of the exchanged charts

The string `T` of the charts with the two legs exchanged is the string `T.map not` of the charts themselves, read
through `strMapEquiv not T` (`KindCharts.swapLegs_legString`, `KindCharts.swapLegs_strCarrier_pass`). This file
reads the concatenations of two strings in the same way, and gives the rules for reading passages and maps at two
equal strings.

* `strAppendEquiv_mapNot`: the coordinates of a concatenation, the letters exchanged;
* `KindCharts.swapLegs_strConcat`: the concatenation of two strings of the exchanged charts is the concatenation of
  the strings with the letters exchanged;
* `strListCastEquiv`, `passFamily_strCast`, `returning_strCast`, `strConcatTo_strCast`: a family of passages, the
  projections of the strings returning to a place and the concatenations, at two equal strings;
* `successiveCarrierPassage_passRelabel`, `kronecker_submatrix_equiv`: the successive passage and the Kronecker
  product read in other coordinates.

Paper: Lemma 15.17(a); Lemma 15.38.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.TwoSorted
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

/-! ### Passages and matrices read in other coordinates -/

section Reindex

variable {U X Y X' Y' : Type} [Fintype U] [DecidableEq U] [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  [Fintype X'] [DecidableEq X'] [Fintype Y'] [DecidableEq Y']

/-- **The successive passage of two passages read in other coordinates** is the successive passage read in the
product of the coordinates. -/
theorem successiveCarrierPassage_passRelabel (e : X' ≃ X) (e' : Y' ≃ Y) (A : Matrix (X × U) (U × X) ℂ)
    (B : Matrix (Y × U) (U × Y) ℂ) :
    successiveCarrierPassage (passRelabel e A) (passRelabel e' B) =
      passRelabel (e.prodCongr e') (successiveCarrierPassage A B) := by
  rw [successiveCarrierPassage_passRelabel_left, successiveCarrierPassage_passRelabel_right]
  rfl

/-- A passage read in the same coordinates. -/
theorem passRelabel_refl (c : Matrix (X × U) (U × X) ℂ) : passRelabel (Equiv.refl X) c = c := rfl

/-- A passage read in other coordinates twice. -/
theorem passRelabel_passRelabel {X'' : Type} (e : X'' ≃ X') (e' : X' ≃ X) (c : Matrix (X × U) (U × X) ℂ) :
    passRelabel e (passRelabel e' c) = passRelabel (e.trans e') c := rfl

/-- **The Kronecker product of two matrices read in other coordinates.** -/
theorem kronecker_submatrix_equiv {A B A' B' Z W Z' W' : Type} (M : Matrix A B ℂ) (N : Matrix Z W ℂ)
    (e₁ : A' ≃ A) (e₂ : B' ≃ B) (e₃ : Z' ≃ Z) (e₄ : W' ≃ W) :
    M.submatrix e₁ e₂ ⊗ₖ N.submatrix e₃ e₄ = (M ⊗ₖ N).submatrix (e₁.prodCongr e₃) (e₂.prodCongr e₄) := by
  ext ⟨a, z⟩ ⟨b, w⟩
  rfl

/-- The identity beside a matrix read in other coordinates. -/
theorem one_kronecker_submatrix_equiv {Z A B A' B' : Type} [Fintype Z] [DecidableEq Z] (M : Matrix A B ℂ)
    (e₁ : A' ≃ A) (e₂ : B' ≃ B) :
    (1 : Matrix Z Z ℂ) ⊗ₖ M.submatrix e₁ e₂ =
      ((1 : Matrix Z Z ℂ) ⊗ₖ M).submatrix ((Equiv.refl Z).prodCongr e₁) ((Equiv.refl Z).prodCongr e₂) := by
  ext ⟨a, z⟩ ⟨b, w⟩
  rfl

/-- A matrix read in other coordinates beside the identity. -/
theorem submatrix_equiv_kronecker_one {Z A B A' B' : Type} [Fintype Z] [DecidableEq Z] (M : Matrix A B ℂ)
    (e₁ : A' ≃ A) (e₂ : B' ≃ B) :
    M.submatrix e₁ e₂ ⊗ₖ (1 : Matrix Z Z ℂ) =
      (M ⊗ₖ (1 : Matrix Z Z ℂ)).submatrix (e₁.prodCongr (Equiv.refl Z)) (e₂.prodCongr (Equiv.refl Z)) := by
  ext ⟨a, z⟩ ⟨b, w⟩
  rfl

end Reindex

/-! ### Strings with lists adjoined, at two equal strings -/

section Cast

variable {F : CodeFamily Bool} {q : ℕ} {N : ℕ} (sort : Fin N → Bool)

local notation "G" => F.Tup sort

/-- The coordinates of a string with a list adjoined, read at an equal string. -/
abbrev strListCastEquiv {T T' : List Bool} (h : T = T') : G × strType q T ≃ G × strType q T' :=
  Equiv.prodCongr (Equiv.refl G) (Equiv.cast (congrArg (strType q) h))

/-- **A family of passages through the strings, at two equal strings.** -/
theorem passFamily_strCast {Dw : Type}
    (c : ∀ T : List Bool, Matrix ((G × strType q T) × Dw) (Dw × (G × strType q T)) ℂ) {T T' : List Bool}
    (h : T = T') : c T = passRelabel (strListCastEquiv sort h) (c T') := by
  subst h
  rfl

/-- The coordinates of a string read at an equal string, at a first letter. -/
theorem strType_cast_cons {L L' : List Bool} (h : L = L') (b : Bool) (h' : b :: L = b :: L') (x : Fin q)
    (y : strType q L) :
    Equiv.cast (congrArg (strType q) h') ((x, y) : strType q (b :: L)) =
      (x, Equiv.cast (congrArg (strType q) h) y) := by
  subst h
  rfl

/-- **The coordinates of a concatenation, the letters exchanged.** -/
theorem strAppendEquiv_mapNot :
    ∀ (T T' : List Bool) (y : strType q (T ++ T')),
      strAppendEquiv (T.map not) (T'.map not)
          (Equiv.cast (congrArg (strType q) (List.map_append (f := not) (l₁ := T) (l₂ := T')))
            (strMapEquiv not (T ++ T') y)) =
        (strMapEquiv not T (strAppendEquiv T T' y).1, strMapEquiv not T' (strAppendEquiv T T' y).2)
  | [], T', y => rfl
  | b :: T, T', y => by
    obtain ⟨x, y⟩ := y
    change strAppendEquiv ((!b) :: T.map not) (T'.map not)
        (Equiv.cast (congrArg (strType q) (List.map_append (f := not) (l₁ := b :: T) (l₂ := T')))
          ((x, strMapEquiv not (T ++ T') y) : strType q ((!b) :: (T ++ T').map not))) = _
    rw [strType_cast_cons (List.map_append (f := not) (l₁ := T) (l₂ := T')) (!b)
      (congrArg ((!b) :: ·) (List.map_append (f := not) (l₁ := T) (l₂ := T')))]
    change ((x, (strAppendEquiv (T.map not) (T'.map not) (Equiv.cast _ (strMapEquiv not (T ++ T') y))).1),
      (strAppendEquiv (T.map not) (T'.map not) (Equiv.cast _ (strMapEquiv not (T ++ T') y))).2) = _
    rw [strAppendEquiv_mapNot T T' y]
    rfl

end Cast

section Charts

variable {l r : ℕ} {Pr : Presentation l r} {R : ResiduePalette Pr} {F : CodeFamily Bool} {q : ℕ}
  (K : KindCharts R F q) {N : ℕ} (sort : Fin N → Bool)

local notation "G" => F.Tup sort

/-- The projection of a string returning to a place, at two equal strings. -/
theorem returning_strCast (pc : G → ℂ) {T T' : List Bool} (h : T = T') :
    returning K sort pc T = (returning K sort pc T').submatrix (strListCastEquiv sort h) (strListCastEquiv sort h) := by
  subst h
  rfl

/-- The concatenation onto two equal strings. -/
theorem strConcatTo_strCast (S S' : List Bool) {U U' : List Bool} (h : S ++ S' = U) (hU : U = U') :
    strConcatTo K sort S S' U h =
      (strConcatTo K sort S S' U' (h.trans hU)).submatrix (strListCastEquiv sort hU) (Equiv.refl _) := by
  subst hU
  rfl

/-- **The concatenation of two strings of the exchanged charts** is the concatenation of the strings with the
letters exchanged, read in the coordinates of the strings. -/
theorem KindCharts.swapLegs_strConcat (S S' : List Bool) :
    strConcat K.swapLegs sort S S' =
      (strConcatTo K sort (S.map not) (S'.map not) ((S ++ S').map not) List.map_append.symm).submatrix
        (strListEquiv sort (S ++ S')) ((strListEquiv sort S).prodCongr (strListEquiv sort S')) := by
  have hP := framePassage_relabel sort (strMapEquiv not S) _ _ (K.swapLegs_strCarrier_pass S)
  ext p w
  simp only [strConcatTo, Matrix.of_apply, Matrix.submatrix_apply, Equiv.prodCongr_apply, Prod.map,
    Equiv.coe_refl, id]
  rw [strAppendEquiv_mapNot S S' p.2, hP, passRelabel_conjTranspose]
  simp only [Matrix.submatrix_apply, Prod.map, id, EmbeddingLike.apply_eq_iff_eq]
  rfl

/-- **The concatenation of two strings of the exchanged charts**, read at the concatenation of the strings with the
letters exchanged. -/
theorem KindCharts.swapLegs_strConcat' (S S' : List Bool) :
    strConcat K.swapLegs sort S S' =
      (strConcat K sort (S.map not) (S'.map not)).submatrix
        ((strListEquiv sort (S ++ S')).trans (strListCastEquiv sort (List.map_append (f := not) (l₁ := S) (l₂ := S'))))
        ((strListEquiv sort S).prodCongr (strListEquiv sort S')) := by
  rw [K.swapLegs_strConcat sort S S',
    strConcatTo_strCast K sort _ _ _ (List.map_append (f := not) (l₁ := S) (l₂ := S'))]
  rfl

end Charts

end SymPlGH.Paper.Section15Steps
