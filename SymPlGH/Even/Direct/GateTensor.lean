module

public import SymPlGH.Even.Direct.GateSel
public import SymPlGH.Evaluation.Odd.Record.TransportTensor
public import SymPlGH.Evaluation.Odd.Record.Opened.OpenedCalculus
public import SymPlGH.Even.Direct.RecordIdentify

/-!
# Squares of readers through the tensor rule

Lemma 14.34 (a letter keeps its position through a gate; across a
branch the positions of the first map are moved by the list of the second), Lemma 14.37 (Lemma 14.37), with
Lemma 13.25 (the tensor rule: the second branch carried past `F(Y)` by the passage).

A square of a node `e : u → v` for readers at optional positions is `U_e Sel_u(p) = Sel_v(q) U_e`. Squares pass the
tensor rule (`RecordDatum.unitOf_tensor_square`): for a tensor product `f ⊗ g` whose second map has the top label `1`,
squares of `f` and `g` give a square of `f ⊗ g` at the concatenated positions. The tensor product with an identity is
the identity extension of the value of the other map (`RecordDatum.unitOf_tensor_id_right`: `U_f ⊗ 1`;
`RecordDatum.unitOf_tensor_id_left`: `1 ⊗ U_g` through the passage of the identity word), and these extensions are
multiplicative for maps of any shape (`firstOnR_mul`, `passOnR_mul`). So identities of the form `X U Z = X` and
`X U = 0` pass a tensor product with an identity on either side (`RecordDatum.factor_tensor_id_right`,
`RecordDatum.factor_tensor_id_left`, `RecordDatum.kill_tensor_id_right`, `RecordDatum.kill_tensor_id_left`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped BigOperators Kronecker

section Rect

variable {𝕜 : Type} [CommRing 𝕜] {Λ : Type} [Fintype Λ] [DecidableEq Λ]

/-- **`T ⊗ I_W` for a map `T : R ⊗ Y' → R ⊗ Y`** on `R ⊗ Y ⊗ W`. -/
def firstOnR {Y Y' : Type} (T : Matrix (Λ × Y) (Λ × Y') 𝕜) (W : Type) [DecidableEq W] :
    Matrix (Λ × (Y × W)) (Λ × (Y' × W)) 𝕜 :=
  Matrix.of fun p q => T (p.1, p.2.1) (q.1, q.2.1) * if p.2.2 = q.2.2 then 1 else 0

/-- **`I_Y ⊗ S` passed through the passage of `Y`**, `(c_Y^{-1} ⊗ I)(I_Y ⊗ S)(c_Y ⊗ I)`, for a map `S`. -/
def passOnR {Y : Type} [Fintype Y] [DecidableEq Y] (P : RefPassage Λ Y 𝕜) {B C : Type} [Fintype B] [DecidableEq B]
    [Fintype C] [DecidableEq C] (S : Matrix (Λ × B) (Λ × C) 𝕜) : Matrix (Λ × (Y × B)) (Λ × (Y × C)) 𝕜 :=
  passFirstInv P B * onSecond Y S * passFirst P C

/-- The first-on matrix of the tensor rule is the first-on matrix. -/
theorem firstOnR_eq_firstOn {Y W : Type} [DecidableEq W] (T : Matrix (Λ × Y) (Λ × Y) 𝕜) :
    firstOnR T W = firstOn T W := rfl

/-- The pass-on matrix of the tensor rule is the pass-on matrix. -/
theorem passOnR_eq_passOn {Y W : Type} [Fintype Y] [DecidableEq Y] [Fintype W] [DecidableEq W] (P : RefPassage Λ Y 𝕜)
    (S : Matrix (Λ × W) (Λ × W) 𝕜) : passOnR P S = passOn P S := rfl

/-- The first-on matrix is multiplicative. -/
theorem firstOnR_mul {Y Y' Y'' W : Type} [Fintype Y'] [Fintype W] [DecidableEq W]
    (T : Matrix (Λ × Y) (Λ × Y') 𝕜) (T' : Matrix (Λ × Y') (Λ × Y'') 𝕜) :
    firstOnR T W * firstOnR T' W = firstOnR (T * T') W := by
  ext ⟨i, y, w⟩ ⟨b, z, x⟩
  simp only [firstOnR, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.of_apply, mul_ite, mul_one, mul_zero,
    ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_ite_irrel, Finset.sum_const_zero]

/-- The first-on matrix of the identity is the identity. -/
theorem firstOnR_one {Y W : Type} [DecidableEq Y] [DecidableEq W] :
    firstOnR (1 : Matrix (Λ × Y) (Λ × Y) 𝕜) W = 1 := by
  ext ⟨i, y, w⟩ ⟨b, z, x⟩
  simp only [firstOnR, Matrix.of_apply, Matrix.one_apply, Prod.mk.injEq]
  by_cases h1 : i = b <;> by_cases h2 : y = z <;> by_cases h3 : w = x <;> simp [h1, h2, h3]

/-- The pass-on matrix is multiplicative in the second argument. -/
theorem passOnR_mul {Y : Type} [Fintype Y] [DecidableEq Y] (P : RefPassage Λ Y 𝕜) {B C D : Type}
    [Fintype B] [DecidableEq B] [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D] (S : Matrix (Λ × B) (Λ × C) 𝕜)
    (S' : Matrix (Λ × C) (Λ × D) 𝕜) : passOnR P S * passOnR P S' = passOnR P (S * S') := by
  unfold passOnR
  rw [show passFirstInv P B * onSecond Y S * passFirst P C * (passFirstInv P C * onSecond Y S' * passFirst P D) =
      passFirstInv P B * onSecond Y S * (passFirst P C * passFirstInv P C) * onSecond Y S' * passFirst P D by
        simp only [Matrix.mul_assoc],
    passFirst_mul_inv, Matrix.mul_one, Matrix.mul_assoc (passFirstInv P B), onSecond_mul]

/-- The pass-on matrix of the identity is the identity. -/
theorem passOnR_one {Y : Type} [Fintype Y] [DecidableEq Y] (P : RefPassage Λ Y 𝕜) {B : Type} [Fintype B]
    [DecidableEq B] : passOnR P (1 : Matrix (Λ × B) (Λ × B) 𝕜) = 1 :=
  passOn_one (W := B) P

/-- **The tensor rule with an identity second map** is `U ⊗ I`. -/
theorem onFirst_passFirst_eq_firstOnR {Y V W : Type} [Fintype Y] [DecidableEq Y] [DecidableEq V] [Fintype W]
    [DecidableEq W] (P : RefPassage Λ Y 𝕜) (U : Matrix (Λ × V) (Λ × Y) 𝕜) :
    onFirst (U * P.cinv) W * passFirst P W = firstOnR U W := by
  have hc : U * P.cinv * P.c = U := by rw [Matrix.mul_assoc, P.cinv_c, Matrix.mul_one]
  ext ⟨i, v, w⟩ ⟨b, y, x⟩
  simp only [onFirst, passFirst, firstOnR, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.of_apply, mul_ite,
    mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_ite_irrel,
    Finset.sum_const_zero]
  by_cases h : w = x
  · subst h
    simp only [ite_true]
    conv_rhs => rw [← hc]
    simp only [Matrix.mul_apply, Fintype.sum_prod_type]
  · simp [h]

/-- Acting on the first factor by the inverse passage is the inverse pass on the first factor. -/
theorem onFirst_cinv_eq_passFirstInv {Y W : Type} [Fintype Y] [DecidableEq Y] [DecidableEq W]
    (P : RefPassage Λ Y 𝕜) : onFirst P.cinv W = passFirstInv P W := by
  ext p q
  simp only [onFirst, passFirstInv, Matrix.of_apply]

end Rect

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L}

/-- The equivalence of the coordinates of a concatenation with the pairs of coordinates. -/
abbrev catEquiv (u u' : List (Fin R.letters)) :
    R.Reg × WordIdx R.letterDim (u ++ u') ≃ R.Reg × (WordIdx R.letterDim u × WordIdx R.letterDim u') :=
  Equiv.prodCongr (Equiv.refl _) (appendEquiv R.letterDim u u')

/-- **A tensor product with an identity second map** has the value `U_f ⊗ I`. -/
theorem unitOf_tensor_id_right (laws : R.Laws) {u v : List (Fin R.letters)} (f : Expr R.signature u v)
    (w : List (Fin R.letters)) (ℓ : Expr.Labels R.Perms R.readerCount (Expr.tensor f (Expr.id w)))
    (hc : R.ConsistentNode laws (Expr.tensor f (Expr.id w)) ℓ) :
    R.unitOf laws (Expr.tensor f (Expr.id w)) ℓ =
      (firstOnR (R.unitOf laws f ℓ.2.1) (WordIdx R.letterDim w)).submatrix (catEquiv v w) (catEquiv u w) := by
  rw [R.unitOf_tensor laws f _ ℓ hc, tensorConj_eq]
  have hid : atUnit (R.regAlgebra laws) (R.termOf laws (Expr.id w) ℓ.2.2) = 1 := R.unitOf_id laws w _ hc.2.1
  have hone : ∀ (Y : Type) [DecidableEq Y],
      onSecond Y (1 : Matrix (R.Reg × WordIdx R.letterDim w) (R.Reg × WordIdx R.letterDim w) L.K) = 1 := by
    intro Y _
    ext ⟨y, p⟩ ⟨y', q⟩
    simp only [onSecond, Matrix.of_apply, Matrix.one_apply, Prod.mk.injEq]
    by_cases h : y = y'
    · subst h; simp
    · simp [h]
  rw [hid, hone, Matrix.mul_one, onFirst_passFirst_eq_firstOnR]

/-- **A tensor product with an identity first map** has the value `1 ⊗ U_g` through the passage of the identity
word. -/
theorem unitOf_tensor_id_left (laws : R.Laws) (w : List (Fin R.letters)) {u' v' : List (Fin R.letters)}
    (g : Expr R.signature u' v') (ℓ : Expr.Labels R.Perms R.readerCount (Expr.tensor (Expr.id w) g))
    (hc : R.ConsistentNode laws (Expr.tensor (Expr.id w) g) ℓ) :
    R.unitOf laws (Expr.tensor (Expr.id w) g) ℓ =
      (passOnR (wordPassage (R.refPassage laws) w) (R.unitOf laws g ℓ.2.2)).submatrix (catEquiv w v')
        (catEquiv w u') := by
  rw [R.unitOf_tensor laws _ g ℓ hc, tensorConj_eq]
  have hid : atUnit (R.regAlgebra laws) (R.termOf laws (Expr.id w) ℓ.2.1) = 1 := R.unitOf_id laws w _ hc.1
  rw [hid, Matrix.one_mul, onFirst_cinv_eq_passFirstInv]
  rfl

/-- **Squares of readers pass the tensor rule** (Lemma 14.34): when the second map has the top label `1`,
squares of the two maps give a square of their tensor product at the concatenated optional positions. -/
theorem unitOf_tensor_square (laws : R.Laws) {u v u' v' : List (Fin R.letters)} (f : Expr R.signature u v)
    (g : Expr R.signature u' v') (ℓ : Expr.Labels R.Perms R.readerCount (Expr.tensor f g))
    (hc : R.ConsistentNode laws (Expr.tensor f g) ℓ) (htop : R.topLabel g ℓ.2.2 = 1)
    {p q p' q' : ℕ → Option ℕ}
    (hf : R.unitOf laws f ℓ.2.1 * R.selAtO laws u p = R.selAtO laws v q * R.unitOf laws f ℓ.2.1)
    (hg : R.unitOf laws g ℓ.2.2 * R.selAtO laws u' p' = R.selAtO laws v' q' * R.unitOf laws g ℓ.2.2) :
    R.unitOf laws (Expr.tensor f g) ℓ * R.selAtO laws (u ++ u') (R.appendPosO u p p') =
      R.selAtO laws (v ++ v') (R.appendPosO v q q') * R.unitOf laws (Expr.tensor f g) ℓ := by
  have hconj : (R.slotAction (R.topLabel g ℓ.2.2) ⊗ₖ
      (1 : Matrix (WordIdx R.letterDim u) (WordIdx R.letterDim u) L.K)) * R.selAtO laws u p =
      R.selAtO laws u p * (R.slotAction (R.topLabel g ℓ.2.2) ⊗ₖ
        (1 : Matrix (WordIdx R.letterDim u) (WordIdx R.letterDim u) L.K)) := by
    rw [htop, laws.slotAction_one, Matrix.one_kronecker_one, Matrix.one_mul, Matrix.mul_one]
  have key := R.tensorConj_transport laws (wordPassage (R.refPassage laws) u) (wordPassage (R.refPassage laws) v)
    (R.slotNatural_wordPassage laws u) (h := R.topLabel g ℓ.2.2)
    (Z := R.termOf laws f ℓ.2.1) (X := R.termOf laws g ℓ.2.2)
    (Ts := R.selAtO laws u p) (Ths := R.selAtO laws u p) (Tq := R.selAtO laws v q)
    (St := R.selAtO laws u' p') (Sq := R.selAtO laws v' q')
    (R.selAtO_rightLin laws u p) hconj
    (R.term_rightLin laws f ℓ.2.1) (fun x => R.term_twistedLeft laws g ℓ.2.2 x)
    (fun x => R.selAtO_leftLinear laws v' q' x) hf hg
  rw [R.unitOf_tensor laws f g ℓ hc, R.selAtO_append laws, R.selAtO_append laws,
    Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, key]

/-- **A factorization `X U Z = X` passes a tensor product with an identity second map.** -/
theorem factor_tensor_id_right (laws : R.Laws) {u v : List (Fin R.letters)} (f : Expr R.signature u v)
    (w : List (Fin R.letters)) (ℓ : Expr.Labels R.Perms R.readerCount (Expr.tensor f (Expr.id w)))
    (hc : R.ConsistentNode laws (Expr.tensor f (Expr.id w)) ℓ)
    (X : Matrix (R.Reg × WordIdx R.letterDim v) (R.Reg × WordIdx R.letterDim v) L.K)
    (Z : Matrix (R.Reg × WordIdx R.letterDim u) (R.Reg × WordIdx R.letterDim v) L.K)
    (hZ : X * (R.unitOf laws f ℓ.2.1 * Z) = X) :
    (firstOn X (WordIdx R.letterDim w)).submatrix (catEquiv v w) (catEquiv v w) *
        (R.unitOf laws (Expr.tensor f (Expr.id w)) ℓ *
          (firstOnR Z (WordIdx R.letterDim w)).submatrix (catEquiv u w) (catEquiv v w)) =
      (firstOn X (WordIdx R.letterDim w)).submatrix (catEquiv v w) (catEquiv v w) := by
  rw [R.unitOf_tensor_id_right laws f w ℓ hc, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv,
    ← firstOnR_eq_firstOn, firstOnR_mul, firstOnR_mul, hZ]

/-- **A factorization `X U Z = X` passes a tensor product with an identity first map.** -/
theorem factor_tensor_id_left (laws : R.Laws) (w : List (Fin R.letters)) {u' v' : List (Fin R.letters)}
    (g : Expr R.signature u' v') (ℓ : Expr.Labels R.Perms R.readerCount (Expr.tensor (Expr.id w) g))
    (hc : R.ConsistentNode laws (Expr.tensor (Expr.id w) g) ℓ)
    (X : Matrix (R.Reg × WordIdx R.letterDim v') (R.Reg × WordIdx R.letterDim v') L.K)
    (Z : Matrix (R.Reg × WordIdx R.letterDim u') (R.Reg × WordIdx R.letterDim v') L.K)
    (hZ : X * (R.unitOf laws g ℓ.2.2 * Z) = X) :
    (passOn (wordPassage (R.refPassage laws) w) X).submatrix (catEquiv w v') (catEquiv w v') *
        (R.unitOf laws (Expr.tensor (Expr.id w) g) ℓ *
          (passOnR (wordPassage (R.refPassage laws) w) Z).submatrix (catEquiv w u') (catEquiv w v')) =
      (passOn (wordPassage (R.refPassage laws) w) X).submatrix (catEquiv w v') (catEquiv w v') := by
  rw [R.unitOf_tensor_id_left laws w g ℓ hc, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv,
    ← passOnR_eq_passOn, passOnR_mul, passOnR_mul, hZ]

/-- **A vanishing `X U = 0` passes a tensor product with an identity second map.** -/
theorem kill_tensor_id_right (laws : R.Laws) {u v : List (Fin R.letters)} (f : Expr R.signature u v)
    (w : List (Fin R.letters)) (ℓ : Expr.Labels R.Perms R.readerCount (Expr.tensor f (Expr.id w)))
    (hc : R.ConsistentNode laws (Expr.tensor f (Expr.id w)) ℓ)
    (X : Matrix (R.Reg × WordIdx R.letterDim v) (R.Reg × WordIdx R.letterDim v) L.K)
    (hK : X * R.unitOf laws f ℓ.2.1 = 0) :
    (firstOn X (WordIdx R.letterDim w)).submatrix (catEquiv v w) (catEquiv v w) *
        R.unitOf laws (Expr.tensor f (Expr.id w)) ℓ = 0 := by
  rw [R.unitOf_tensor_id_right laws f w ℓ hc, Matrix.submatrix_mul_equiv, ← firstOnR_eq_firstOn, firstOnR_mul, hK]
  ext p q
  simp [firstOnR]

/-- **A vanishing `X U = 0` passes a tensor product with an identity first map.** -/
theorem kill_tensor_id_left (laws : R.Laws) (w : List (Fin R.letters)) {u' v' : List (Fin R.letters)}
    (g : Expr R.signature u' v') (ℓ : Expr.Labels R.Perms R.readerCount (Expr.tensor (Expr.id w) g))
    (hc : R.ConsistentNode laws (Expr.tensor (Expr.id w) g) ℓ)
    (X : Matrix (R.Reg × WordIdx R.letterDim v') (R.Reg × WordIdx R.letterDim v') L.K)
    (hK : X * R.unitOf laws g ℓ.2.2 = 0) :
    (passOn (wordPassage (R.refPassage laws) w) X).submatrix (catEquiv w v') (catEquiv w v') *
        R.unitOf laws (Expr.tensor (Expr.id w) g) ℓ = 0 := by
  rw [R.unitOf_tensor_id_left laws w g ℓ hc, Matrix.submatrix_mul_equiv, ← passOnR_eq_passOn, passOnR_mul, hK]
  unfold passOnR
  ext p q
  have h0 : onSecond (WordIdx R.letterDim w) (0 : Matrix (R.Reg × WordIdx R.letterDim v')
      (R.Reg × WordIdx R.letterDim u') L.K) = 0 := by
    ext p q
    simp [onSecond]
  simp [h0]

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
