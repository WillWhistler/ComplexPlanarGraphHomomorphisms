module

public import SymPlGH.Paper.Section14WrapTensorReads

/-!
# Readers moving through the layers beside identities (Lemma 14.51)

Readers of the identity parts of a layer `I ⊗ X ⊗ I`, `X ⊗ I` or `I ⊗ X` pass through it unchanged: those of the
identity before `X` when `X` is left linear, those of the identity after `X` when `X` is right linear; and readers
multiplying `X` pass to readers of the whole layer.

* `LeftLinR`, `leftLinR_passOnR`, `leftLinR_firstOnR`, `leftLinR_submatrix_cat`: left-linear maps between words;
* `passOnR_reads_left`, `extLR_reads_left`, `extLR_reads_right`, `firstOnR_reads_right`: readers moving through;
* `passOnR_sel_mul`, `firstOnR_mul_sel`: readers multiplying the map of a layer.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L}

/-- **A map between two words commuting with the left multiplications.** -/
def LeftLinR (laws : R.Laws) {B C : Type} [Fintype B] [DecidableEq B] [Fintype C] [DecidableEq C]
    (X : Matrix (R.Reg × B) (R.Reg × C) L.K) : Prop :=
  ∀ x, (leftMulR (R.regAlgebra laws) x ⊗ₖ (1 : Matrix B B L.K)) * X =
    X * (leftMulR (R.regAlgebra laws) x ⊗ₖ (1 : Matrix C C L.K))

/-- The value of a node at the top label `1` is left linear. -/
theorem leftLinR_unitOf (laws : R.Laws) {u v : List (Fin R.letters)} (e : Expr R.signature u v)
    (ℓ : Expr.Labels R.Perms R.readerCount e) (htop : R.topLabel e ℓ = 1) : R.LeftLinR laws (R.unitOf laws e ℓ) := by
  intro x
  have ht := R.term_twistedLeft laws e ℓ x
  rw [htop, laws.slotAction_one, Matrix.one_mulVec] at ht
  exact ht.symm

/-- A passed left-linear map is left linear. -/
theorem leftLinR_passOnR (laws : R.Laws) (w : List (Fin R.letters)) {B C : Type} [Fintype B] [DecidableEq B]
    [Fintype C] [DecidableEq C] (X : Matrix (R.Reg × B) (R.Reg × C) L.K) (hX : R.LeftLinR laws X) :
    R.LeftLinR laws (passOnR (wordPassage (R.refPassage laws) w) X) := by
  intro x
  rw [R.kron_one_eq_firstOn (Y := WordIdx R.letterDim w) (W := B),
    R.kron_one_eq_firstOn (Y := WordIdx R.letterDim w) (W := C)]
  exact R.firstOn_passOnR_comm (wordPassage (R.refPassage laws) w)
    (fun z => leftMul_comm_rightAct _ (R.regAlgebra_assoc laws) _ (R.passLeft_wordPassage laws w) x z) hX

/-- The first-factor extension of a left-linear map is left linear. -/
theorem leftLinR_firstOnR (laws : R.Laws) {Y Y' W : Type} [Fintype Y] [DecidableEq Y] [Fintype Y'] [DecidableEq Y']
    [Fintype W] [DecidableEq W] (X : Matrix (R.Reg × Y) (R.Reg × Y') L.K) (hX : R.LeftLinR laws X) :
    R.LeftLinR laws (firstOnR X W) := by
  intro x
  rw [R.kron_one_eq_firstOn (Y := Y) (W := W), R.kron_one_eq_firstOn (Y := Y') (W := W), ← firstOnR_eq_firstOn,
    ← firstOnR_eq_firstOn, firstOnR_mul, firstOnR_mul, hX x]

/-- A left-linear map in the coordinates of the pairs is left linear in those of the concatenations. -/
theorem leftLinR_submatrix_cat (laws : R.Laws) (u u' v v' : List (Fin R.letters))
    (X : Matrix (R.Reg × (WordIdx R.letterDim v × WordIdx R.letterDim v'))
      (R.Reg × (WordIdx R.letterDim u × WordIdx R.letterDim u')) L.K) (hX : R.LeftLinR laws X) :
    R.LeftLinR laws (X.submatrix (catEquiv v v') (catEquiv u u')) := by
  intro x
  rw [← kron_one_submatrix_equiv (leftMulR (R.regAlgebra laws) x) (appendEquiv R.letterDim v v'),
    ← kron_one_submatrix_equiv (leftMulR (R.regAlgebra laws) x) (appendEquiv R.letterDim u u'),
    Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, hX x]

/-- **Readers of the identity before a passed left-linear map pass through it.** -/
theorem passOnR_reads_left (laws : R.Laws) (w : List (Fin R.letters)) {u v : List (Fin R.letters)}
    (X : Matrix (R.Reg × WordIdx R.letterDim v) (R.Reg × WordIdx R.letterDim u) L.K) (hX : R.LeftLinR laws X)
    (r : ℕ → Option ℕ) :
    R.selAtO laws (w ++ v) (R.appendPosO w r (fun _ => none)) *
        (passOnR (wordPassage (R.refPassage laws) w) X).submatrix (catEquiv w v) (catEquiv w u) =
      (passOnR (wordPassage (R.refPassage laws) w) X).submatrix (catEquiv w v) (catEquiv w u) *
        R.selAtO laws (w ++ u) (R.appendPosO w r (fun _ => none)) := by
  rw [R.selAtO_append_none_right laws, R.selAtO_append_none_right laws, Matrix.submatrix_mul_equiv,
    Matrix.submatrix_mul_equiv]
  rw [R.firstOn_passOnR_comm (wordPassage (R.refPassage laws) w) (R.selAtO_rightLin laws w r) hX]

/-- **Readers of the identity before `X` pass through `I ⊗ X ⊗ I`** when `X` is left linear. -/
theorem extLR_reads_left (laws : R.Laws) (w₁ w₂ : List (Fin R.letters)) {u v : List (Fin R.letters)}
    (X : Matrix (R.Reg × WordIdx R.letterDim v) (R.Reg × WordIdx R.letterDim u) L.K) (hX : R.LeftLinR laws X)
    (r : ℕ → Option ℕ) :
    R.selAtO laws (w₁ ++ (v ++ w₂)) (R.appendPosO w₁ r (fun _ => none)) * R.extLR laws w₁ w₂ X =
      R.extLR laws w₁ w₂ X * R.selAtO laws (w₁ ++ (u ++ w₂)) (R.appendPosO w₁ r (fun _ => none)) :=
  passOnR_reads_left laws w₁ _ (leftLinR_submatrix_cat laws u w₂ v w₂ _ (leftLinR_firstOnR laws X hX)) r

/-- **Readers of the identity after `X` pass through `I ⊗ X ⊗ I`** when `X` is right linear. -/
theorem extLR_reads_right (laws : R.Laws) (w₁ w₂ : List (Fin R.letters)) {u v : List (Fin R.letters)}
    (X : Matrix (R.Reg × WordIdx R.letterDim v) (R.Reg × WordIdx R.letterDim u) L.K)
    (hX : RightLin (R.regAlgebra laws) (wordPassage (R.refPassage laws) u) (wordPassage (R.refPassage laws) v) X)
    (r : ℕ → Option ℕ) :
    R.selAtO laws (w₁ ++ (v ++ w₂)) (R.appendPosO w₁ (fun _ => none) (R.appendPosO v (fun _ => none) r)) *
        R.extLR laws w₁ w₂ X =
      R.extLR laws w₁ w₂ X *
        R.selAtO laws (w₁ ++ (u ++ w₂)) (R.appendPosO w₁ (fun _ => none) (R.appendPosO u (fun _ => none) r)) := by
  have hc : firstOnR X (WordIdx R.letterDim w₂) * passOn (wordPassage (R.refPassage laws) u) (R.selAtO laws w₂ r) =
      passOn (wordPassage (R.refPassage laws) v) (R.selAtO laws w₂ r) * firstOnR X (WordIdx R.letterDim w₂) :=
    R.firstOnR_passOn_comm _ _ hX (fun x => R.selAtO_leftLinear laws w₂ r x)
  have hc' : firstOnR X (WordIdx R.letterDim w₂) * passOnR (wordPassage (R.refPassage laws) u) (R.selAtO laws w₂ r) =
      passOnR (wordPassage (R.refPassage laws) v) (R.selAtO laws w₂ r) * firstOnR X (WordIdx R.letterDim w₂) := hc
  unfold extLR
  rw [R.selAtO_append_none_left laws, R.selAtO_append_none_left laws, R.selAtO_append_none_left laws,
    R.selAtO_append_none_left laws, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv]
  simp only [← passOnR_eq_passOn]
  rw [passOnR_mul, passOnR_mul, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, hc']

/-- **Readers of the identity after `X` pass through `X ⊗ I`** when `X` is right linear. -/
theorem firstOnR_reads_right (laws : R.Laws) (w : List (Fin R.letters)) {u v : List (Fin R.letters)}
    (X : Matrix (R.Reg × WordIdx R.letterDim v) (R.Reg × WordIdx R.letterDim u) L.K)
    (hX : RightLin (R.regAlgebra laws) (wordPassage (R.refPassage laws) u) (wordPassage (R.refPassage laws) v) X)
    (r : ℕ → Option ℕ) :
    R.selAtO laws (v ++ w) (R.appendPosO v (fun _ => none) r) *
        (firstOnR X (WordIdx R.letterDim w)).submatrix (catEquiv v w) (catEquiv u w) =
      (firstOnR X (WordIdx R.letterDim w)).submatrix (catEquiv v w) (catEquiv u w) *
        R.selAtO laws (u ++ w) (R.appendPosO u (fun _ => none) r) := by
  have hc : firstOnR X (WordIdx R.letterDim w) * passOn (wordPassage (R.refPassage laws) u) (R.selAtO laws w r) =
      passOn (wordPassage (R.refPassage laws) v) (R.selAtO laws w r) * firstOnR X (WordIdx R.letterDim w) :=
    R.firstOnR_passOn_comm _ _ hX (fun x => R.selAtO_leftLinear laws w r x)
  rw [R.selAtO_append_none_left laws, R.selAtO_append_none_left laws, Matrix.submatrix_mul_equiv,
    Matrix.submatrix_mul_equiv, hc]

/-- **Readers multiplying a passed map** are readers of the layer. -/
theorem passOnR_sel_mul (laws : R.Laws) (w : List (Fin R.letters)) {u v : List (Fin R.letters)}
    (s : ℕ → Option ℕ) (X : Matrix (R.Reg × WordIdx R.letterDim v) (R.Reg × WordIdx R.letterDim u) L.K) :
    (passOnR (wordPassage (R.refPassage laws) w) (R.selAtO laws v s * X)).submatrix (catEquiv w v) (catEquiv w u) =
      R.selAtO laws (w ++ v) (R.appendPosO w (fun _ => none) s) *
        (passOnR (wordPassage (R.refPassage laws) w) X).submatrix (catEquiv w v) (catEquiv w u) := by
  rw [R.selAtO_append_none_left laws, Matrix.submatrix_mul_equiv, ← passOnR_eq_passOn, passOnR_mul]

/-- **Readers multiplying a map on the right** are readers of the layer `X ⊗ I`. -/
theorem firstOnR_mul_sel (laws : R.Laws) (w : List (Fin R.letters)) {u v : List (Fin R.letters)}
    (s : ℕ → Option ℕ) (X : Matrix (R.Reg × WordIdx R.letterDim v) (R.Reg × WordIdx R.letterDim u) L.K) :
    (firstOnR (X * R.selAtO laws u s) (WordIdx R.letterDim w)).submatrix (catEquiv v w) (catEquiv u w) =
      (firstOnR X (WordIdx R.letterDim w)).submatrix (catEquiv v w) (catEquiv u w) *
        R.selAtO laws (u ++ w) (R.appendPosO u s (fun _ => none)) := by
  rw [R.selAtO_append_none_right laws, Matrix.submatrix_mul_equiv, ← firstOnR_eq_firstOn, firstOnR_mul]

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
