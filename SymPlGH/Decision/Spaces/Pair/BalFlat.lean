module

public import SymPlGH.Decision.Spaces.Pair.BalObj

/-!
# The flat reading of the balanced word category

Section 43 (equalities of actual matrices are checked in these conventions). A map
of `BalObj A` is read in the Kronecker coordinates of the letters of its words (`bflat`), through
the isometric flat coordinates `BimTree.Q` of the iterated balanced products. The reading is
injective and preserves composition and adjoints; it sends identities to the products of the
balancing projections at the joins (`bflat_id`), tensor products to Kronecker products cut down
by these projections (`bflat_tensor`, `bflat_tensor'`), the associator to the permutation of the
coordinates (`bflat_associator`) and the unitors to the two actions (`bflat_leftUnitor`,
`bflat_rightUnitor`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Spaces.Pair

open CategoryTheory MonoidalCategory Matrix
open SymPlGH.Evaluation.Odd.Chains SymPlGH.Evaluation.Odd.Chains.BimCat OrderedCoordinateMatrix
open scoped Kronecker

variable {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K} {L : Type}

section Steps

variable {a b c d e g : Type*} [Fintype a] [Fintype b] [Fintype c] [Fintype d] [Fintype e]
  [Fintype g] [DecidableEq a] [DecidableEq b] [DecidableEq c] [DecidableEq d]

/-- Conjugated matrices compose through an isometry in the middle. -/
theorem bal_comp_step (QZ : Matrix e c ℂ) (G : Matrix c b ℂ) (QY : Matrix g b ℂ)
    (Fm : Matrix b a ℂ) (QX : Matrix d a ℂ) (h : QYᴴ * QY = 1) :
    QZ * (G * Fm) * QXᴴ = QZ * G * QYᴴ * (QY * Fm * QXᴴ) := by
  calc QZ * (G * Fm) * QXᴴ = QZ * G * (QYᴴ * QY) * Fm * QXᴴ := by
        rw [h, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = _ := by simp only [Matrix.mul_assoc]

/-- Conjugating by isometries and back recovers the matrix. -/
theorem bal_inj_step (Q' : Matrix e b ℂ) (Fm : Matrix b a ℂ) (Q : Matrix d a ℂ) (h : Q'ᴴ * Q' = 1)
    (h' : Qᴴ * Q = 1) : Q'ᴴ * (Q' * Fm * Qᴴ) * Q = Fm := by
  calc Q'ᴴ * (Q' * Fm * Qᴴ) * Q = (Q'ᴴ * Q') * Fm * (Qᴴ * Q) := by simp only [Matrix.mul_assoc]
    _ = Fm := by rw [h, h', Matrix.one_mul, Matrix.mul_one]

/-- The Kronecker product of conjugated matrices is the conjugated Kronecker product. -/
theorem bal_kron_step {a' d' : Type*} [Fintype a'] (QY : Matrix e b ℂ)
    (Fm : Matrix b a ℂ) (QX : Matrix d a ℂ) (QY' : Matrix g c ℂ) (Gm : Matrix c a' ℂ)
    (QX' : Matrix d' a' ℂ) :
    (QY * Fm * QXᴴ) ⊗ₖ (QY' * Gm * QX'ᴴ) = (QY ⊗ₖ QY') * (Fm ⊗ₖ Gm) * (QX ⊗ₖ QX')ᴴ := by
  rw [conjTranspose_kronecker, ← mul_kronecker_mul, ← mul_kronecker_mul]

/-- A projected map conjugated by isometries is fixed by the projections on either side. -/
theorem bal_tensor_step {u v m n r s : Type*} [Fintype m] [Fintype n] [Fintype r] [Fintype s]
    [Fintype u] [Fintype v] [DecidableEq m] [DecidableEq n]
    (U : Matrix u m ℂ) (V : Matrix v n ℂ) (EY : Matrix m r ℂ) (EX : Matrix n s ℂ) (T : Matrix m n ℂ)
    (PiY : Matrix m m ℂ) (PiX : Matrix n n ℂ) (hU : Uᴴ * U = 1) (hV : Vᴴ * V = 1)
    (hY : EY * EYᴴ = PiY) (hX : EX * EXᴴ = PiX) (hT : PiY * T = T * PiX) (hP : PiX * PiX = PiX) :
    U * EY * (EYᴴ * T * EX) * (V * EX)ᴴ = (U * EY) * (U * EY)ᴴ * (U * T * Vᴴ) ∧
      U * EY * (EYᴴ * T * EX) * (V * EX)ᴴ = (U * T * Vᴴ) * ((V * EX) * (V * EX)ᴴ) := by
  have hL : U * EY * (EYᴴ * T * EX) * (V * EX)ᴴ = U * (T * PiX) * Vᴴ := by
    calc U * EY * (EYᴴ * T * EX) * (V * EX)ᴴ = U * ((EY * EYᴴ) * T * (EX * EXᴴ)) * Vᴴ := by
          simp only [conjTranspose_mul, Matrix.mul_assoc]
      _ = U * (T * PiX) * Vᴴ := by rw [hY, hX, hT, Matrix.mul_assoc T, hP]
  refine ⟨?_, ?_⟩
  · rw [hL]
    calc U * (T * PiX) * Vᴴ = U * (PiY * T) * Vᴴ := by rw [hT]
      _ = U * ((EY * EYᴴ) * (Uᴴ * U) * T) * Vᴴ := by rw [hU, Matrix.mul_one, hY]
      _ = _ := by simp only [conjTranspose_mul, Matrix.mul_assoc]
  · rw [hL]
    calc U * (T * PiX) * Vᴴ = U * (T * ((Vᴴ * V) * (EX * EXᴴ))) * Vᴴ := by rw [hV, Matrix.one_mul, hX]
      _ = _ := by simp only [conjTranspose_mul, Matrix.mul_assoc]

/-- The conjugate of an intertwiner by isometries is the intertwiner composed with the range
    projection. -/
theorem bal_assoc_step {m n p q : Type*} [Fintype m] [Fintype n] [Fintype p] [Fintype q]
    [DecidableEq m]
    (Q' : Matrix p n ℂ) (S : Matrix p q ℂ) (Q : Matrix q m ℂ) (hQ : Qᴴ * Q = 1)
    (hS : S * (Q * Qᴴ) = (Q' * Q'ᴴ) * S) :
    Q' * (Q'ᴴ * S * Q) * Qᴴ = S * (Q * Qᴴ) := by
  calc Q' * (Q'ᴴ * S * Q) * Qᴴ = (Q' * Q'ᴴ) * S * (Q * Qᴴ) := by simp only [Matrix.mul_assoc]
    _ = S * (Q * Qᴴ) * (Q * Qᴴ) := by rw [hS]
    _ = S * (Q * (Qᴴ * Q) * Qᴴ) := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [hQ, Matrix.mul_one]

/-- The unitor conjugate splits into the conjugated map times the range projection. -/
theorem bal_unitor_step {m n p q r : Type*} [Fintype m] [Fintype n] [Fintype q] [Fintype r]
    [DecidableEq n] (W : Matrix p m ℂ) (Am : Matrix m n ℂ) (E : Matrix n r ℂ) (V : Matrix q n ℂ)
    (hV : Vᴴ * V = 1) :
    W * (Am * E) * (V * E)ᴴ = (W * Am * Vᴴ) * ((V * E) * (V * E)ᴴ) := by
  calc W * (Am * E) * (V * E)ᴴ = W * Am * (Vᴴ * V) * E * (Eᴴ * Vᴴ) := by
        rw [hV, Matrix.mul_one, conjTranspose_mul]; simp only [Matrix.mul_assoc]
    _ = _ := by simp only [conjTranspose_mul, Matrix.mul_assoc]

end Steps

namespace BalObj

variable {A : L → BimCat F}

variable (A) in
/-- The Kronecker coordinates of the letters of a word; the empty word has the coordinates of the
reference. -/
abbrev balIx (W : Word L) : Type := BimTree.Ix (balTree A W)

variable (A) in
/-- **The product of the balancing projections at the joins** of a word. -/
def bP (W : Word L) : Matrix (balIx A W) (balIx A W) ℂ := BimTree.P (balTree A W)

/-- The flat coordinates of an object. -/
def bQ (X : BalObj A) : Matrix (balIx A X.word) X.bo.bim.ι ℂ := BimTree.Q (balTree A X.word)

/-- The balanced embedding `bQ` is an isometry. -/
theorem bQ_iso (X : BalObj A) : (bQ X)ᴴ * bQ X = 1 := BimTree.Q_iso _

/-- The range projection of the balanced embedding is the balancing projection of the word. -/
theorem bQ_range (X : BalObj A) : bQ X * (bQ X)ᴴ = bP A X.word := BimTree.Q_range _

/-- **The flat reading** of a map in the Kronecker coordinates of the letters. -/
def bflat {X Y : BalObj A} (f : X ⟶ Y) : Matrix (balIx A Y.word) (balIx A X.word) ℂ :=
  bQ Y * mat (hom f) * (bQ X)ᴴ

/-- The matrix of a map is its flat reading cut down by the balanced embeddings. -/
theorem mat_eq_bflat {X Y : BalObj A} (f : X ⟶ Y) : mat (hom f) = (bQ Y)ᴴ * bflat f * bQ X :=
  (bal_inj_step _ _ _ (bQ_iso Y) (bQ_iso X)).symm

/-- The flat reading of maps between balanced objects is injective. -/
theorem bflat_injective {X Y : BalObj A} : Function.Injective (bflat (X := X) (Y := Y)) := by
  intro f g h
  apply mat_injective
  rw [mat_eq_bflat f, mat_eq_bflat g, h]

/-- The flat reading of an identity is the balancing projection. -/
theorem bflat_id (X : BalObj A) : bflat (𝟙 X) = bP A X.word := by
  change bQ X * 1 * (bQ X)ᴴ = _
  rw [Matrix.mul_one, bQ_range]

/-- The flat reading of a composite is the product of the readings in reverse order. -/
theorem bflat_comp {X Y Z : BalObj A} (f : X ⟶ Y) (g : Y ⟶ Z) :
    bflat (f ≫ g) = bflat g * bflat f :=
  bal_comp_step _ _ _ _ _ (bQ_iso Y)

/-- The flat reading of an adjoint is the conjugate transpose. -/
theorem bflat_adjoint {X Y : BalObj A} (f : X ⟶ Y) :
    bflat ((monoidalDagger A).adjoint f) = (bflat f)ᴴ := by
  change bQ X * (mat (hom f))ᴴ * (bQ Y)ᴴ = (bQ Y * mat (hom f) * (bQ X)ᴴ)ᴴ
  simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]

/-- The flat matrix of a tensor of maps is the Kronecker product composed with the balancing
    projection on either side. -/
theorem bflat_tensor_both {X Y X' Y' : BalObj A} (f : X ⟶ Y) (g : X' ⟶ Y') :
    bflat (f ⊗ₘ g) = bP A (Y.word.tensor Y'.word) * (bflat f ⊗ₖ bflat g) ∧
      bflat (f ⊗ₘ g) = (bflat f ⊗ₖ bflat g) * bP A (X.word.tensor X'.word) := by
  have h := bal_tensor_step (bQ Y ⊗ₖ bQ Y') (bQ X ⊗ₖ bQ X') (bc Y.bo Y'.bo).E (bc X.bo X'.bo).E
    (mat (hom f) ⊗ₖ mat (hom g)) _ _
    (by rw [conjTranspose_kronecker, ← mul_kronecker_mul, bQ_iso, bQ_iso, one_kronecker_one])
    (by rw [conjTranspose_kronecker, ← mul_kronecker_mul, bQ_iso, bQ_iso, one_kronecker_one])
    (bc Y.bo Y'.bo).range (bc X.bo X'.bo).range
    (RefBimodule.balancing_tensor_comm F.toSeparability (hom f) (hom g))
    (RefBimodule.balancing_idem _ _ _)
  unfold bflat
  rw [bal_kron_step, show bP A (Y.word.tensor Y'.word) = bQ (Y ⊗ Y') * (bQ (Y ⊗ Y'))ᴴ from
    (bQ_range (Y ⊗ Y')).symm, show bP A (X.word.tensor X'.word) = bQ (X ⊗ X') * (bQ (X ⊗ X'))ᴴ from
    (bQ_range (X ⊗ X')).symm]
  exact h

/-- **Tensor products are Kronecker products cut down by the balancing projections.** -/
theorem bflat_tensor {X Y X' Y' : BalObj A} (f : X ⟶ Y) (g : X' ⟶ Y') :
    bflat (f ⊗ₘ g) = bP A (Y.word.tensor Y'.word) * (bflat f ⊗ₖ bflat g) :=
  (bflat_tensor_both f g).1

/-- The flat reading of a tensor of maps is the Kronecker product times the balancing projection. -/
theorem bflat_tensor' {X Y X' Y' : BalObj A} (f : X ⟶ Y) (g : X' ⟶ Y') :
    bflat (f ⊗ₘ g) = (bflat f ⊗ₖ bflat g) * bP A (X.word.tensor X'.word) :=
  (bflat_tensor_both f g).2

/-- **The associator is the permutation of the coordinates.** -/
theorem bflat_associator (X Y Z : BalObj A) :
    bflat (α_ X Y Z).hom =
      ofEquiv (Equiv.prodAssoc (balIx A X.word) (balIx A Y.word) (balIx A Z.word)) *
        bP A ((X.word.tensor Y.word).tensor Z.word) := by
  have hc := BimTree.Shift.cmp_assoc (balTree A X.word) (balTree A Y.word) (balTree A Z.word)
  have hS := (BimTree.Shift.assoc (balTree A X.word) (balTree A Y.word) (balTree A Z.word)).P_comm
  rw [← BimTree.Q_range, ← BimTree.Q_range] at hS
  unfold bflat bP
  change bQ (X ⊗ Y ⊗ Z) * (BimTree.Shift.assoc (.leaf X.bo) (.leaf Y.bo) (.leaf Z.bo)).cmp *
    (bQ ((X ⊗ Y) ⊗ Z))ᴴ = _
  rw [← BimTree.Q_range, ← hc]
  exact bal_assoc_step _ _ _ (BimTree.Q_iso _) hS

/-- The left action of the reference in flat coordinates. -/
def bActL (X : BalObj A) : Matrix (balIx A X.word) (Fin F.k × balIx A X.word) ℂ :=
  bQ X * actL X.bo * ((1 : Matrix (Fin F.k) (Fin F.k) ℂ) ⊗ₖ bQ X)ᴴ

/-- The right action of the reference in flat coordinates. -/
def bActR (X : BalObj A) : Matrix (balIx A X.word) (balIx A X.word × Fin F.k) ℂ :=
  bQ X * actR X.bo * (bQ X ⊗ₖ (1 : Matrix (Fin F.k) (Fin F.k) ℂ))ᴴ

/-- **The left unitor is the left action.** -/
theorem bflat_leftUnitor (X : BalObj A) :
    bflat (λ_ X).hom = bActL X * bP A (Word.empty.tensor X.word) := by
  unfold bflat bActL
  rw [show bP A (Word.empty.tensor X.word) = bQ (𝟙_ (BalObj A) ⊗ X) * (bQ (𝟙_ (BalObj A) ⊗ X))ᴴ from
    (bQ_range _).symm]
  exact bal_unitor_step _ _ _ ((1 : Matrix (Fin F.k) (Fin F.k) ℂ) ⊗ₖ bQ X)
    (by rw [conjTranspose_kronecker, ← mul_kronecker_mul, conjTranspose_one, Matrix.one_mul,
      bQ_iso, one_kronecker_one])

/-- **The right unitor is the right action.** -/
theorem bflat_rightUnitor (X : BalObj A) :
    bflat (ρ_ X).hom = bActR X * bP A (X.word.tensor .empty) := by
  unfold bflat bActR
  rw [show bP A (X.word.tensor .empty) = bQ (X ⊗ 𝟙_ (BalObj A)) * (bQ (X ⊗ 𝟙_ (BalObj A)))ᴴ from
    (bQ_range _).symm]
  exact bal_unitor_step _ _ _ (bQ X ⊗ₖ (1 : Matrix (Fin F.k) (Fin F.k) ℂ))
    (by rw [conjTranspose_kronecker, ← mul_kronecker_mul, conjTranspose_one, Matrix.one_mul,
      bQ_iso, one_kronecker_one])

variable (A) in
/-- The left action on the first letter of a word, in flat coordinates. -/
abbrev bL (W : Word L) (a : K) : Matrix (balIx A W) (balIx A W) ℂ := BimTree.L (balTree A W) a

variable (A) in
/-- The right action on the last letter of a word, in flat coordinates. -/
abbrev bR (W : Word L) (b : Kᵐᵒᵖ) : Matrix (balIx A W) (balIx A W) ℂ := BimTree.R (balTree A W) b

/-- The balancing isometry intertwines the left actions. -/
theorem bQ_left (X : BalObj A) (a : K) : bQ X * X.bo.bim.left a = bL A X.word a * bQ X :=
  BimTree.Q_left _ a

/-- The adjoint balancing isometry intertwines the left actions. -/
theorem bQ_adj_left (X : BalObj A) (a : K) : (bQ X)ᴴ * bL A X.word a = X.bo.bim.left a * (bQ X)ᴴ :=
  BimTree.Q_adj_left _ a

/-- The balancing isometry intertwines the right actions. -/
theorem bQ_right (X : BalObj A) (b : Kᵐᵒᵖ) : bQ X * X.bo.bim.right b = bR A X.word b * bQ X :=
  BimTree.Q_right _ b

/-- The adjoint balancing isometry intertwines the right actions. -/
theorem bQ_adj_right (X : BalObj A) (b : Kᵐᵒᵖ) :
    (bQ X)ᴴ * bR A X.word b = X.bo.bim.right b * (bQ X)ᴴ :=
  BimTree.Q_adj_right _ b

/-- **The flat readings are the matrices cut down by the balancing projections and intertwining
the actions at the ends.** -/
theorem exists_bflat_iff {X Y : BalObj A} (M : Matrix (balIx A Y.word) (balIx A X.word) ℂ) :
    (∃ f : X ⟶ Y, bflat f = M) ↔
      bP A Y.word * M * bP A X.word = M ∧ (∀ a : K, M * bL A X.word a = bL A Y.word a * M) ∧
        ∀ b : Kᵐᵒᵖ, M * bR A X.word b = bR A Y.word b * M := by
  constructor
  · rintro ⟨f, rfl⟩
    refine ⟨?_, fun a => ?_, fun b => ?_⟩
    · unfold bflat
      rw [← bQ_range, ← bQ_range]
      calc bQ Y * (bQ Y)ᴴ * (bQ Y * mat (hom f) * (bQ X)ᴴ) * (bQ X * (bQ X)ᴴ)
          = bQ Y * ((bQ Y)ᴴ * bQ Y) * mat (hom f) * ((bQ X)ᴴ * bQ X) * (bQ X)ᴴ := by
            simp only [Matrix.mul_assoc]
        _ = _ := by rw [bQ_iso, bQ_iso, Matrix.mul_one, Matrix.mul_one]
    · unfold bflat
      rw [Matrix.mul_assoc, bQ_adj_left, ← Matrix.mul_assoc, Matrix.mul_assoc _ (mat (hom f)),
        (hom f).left_comm, ← Matrix.mul_assoc, ← Matrix.mul_assoc, bQ_left]
      simp only [Matrix.mul_assoc]
    · unfold bflat
      rw [Matrix.mul_assoc, bQ_adj_right, ← Matrix.mul_assoc, Matrix.mul_assoc _ (mat (hom f)),
        (hom f).right_comm, ← Matrix.mul_assoc, ← Matrix.mul_assoc, bQ_right]
      simp only [Matrix.mul_assoc]
  · rintro ⟨hP, hl, hr⟩
    refine ⟨ofMat ((bQ Y)ᴴ * M * bQ X) (fun a => ?_) (fun b => ?_), ?_⟩
    · rw [Matrix.mul_assoc, bQ_left, ← Matrix.mul_assoc, Matrix.mul_assoc _ M, hl,
        ← Matrix.mul_assoc, bQ_adj_left]
      simp only [Matrix.mul_assoc]
    · rw [Matrix.mul_assoc, bQ_right, ← Matrix.mul_assoc, Matrix.mul_assoc _ M, hr,
        ← Matrix.mul_assoc, bQ_adj_right]
      simp only [Matrix.mul_assoc]
    · change bQ Y * ((bQ Y)ᴴ * M * bQ X) * (bQ X)ᴴ = M
      rw [← bQ_range, ← bQ_range] at hP
      calc bQ Y * ((bQ Y)ᴴ * M * bQ X) * (bQ X)ᴴ = bQ Y * (bQ Y)ᴴ * M * (bQ X * (bQ X)ᴴ) := by
            simp only [Matrix.mul_assoc]
        _ = M := hP

/-- The left action of a basis element conjugated by the balancing isometry is the flat left action
    times the projection. -/
theorem bActL_eq (X : BalObj A) (i : Fin F.k) :
    bQ X * X.bo.bim.left (F.b i) * (bQ X)ᴴ = bL A X.word (F.b i) * bP A X.word := by
  rw [bQ_left, Matrix.mul_assoc, bQ_range]

/-- **The entries of the flat left action**: the action of `b_i` on the first letter, cut down by
the balancing projections. -/
theorem bActL_apply (X : BalObj A) (m : balIx A X.word) (i : Fin F.k) (p : balIx A X.word) :
    bActL X m (i, p) = (bL A X.word (F.b i) * bP A X.word) m p := by
  rw [← bActL_eq]
  simp only [bActL, actL, Matrix.mul_apply, conjTranspose_apply, kroneckerMap_apply,
    Matrix.one_apply, Matrix.of_apply, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [Ne.symm hj]
  · simp

/-- The right action of a basis element conjugated by the balancing isometry is the flat right
    action times the projection. -/
theorem bActR_eq (X : BalObj A) (i : Fin F.k) :
    bQ X * X.bo.bim.right (MulOpposite.op (F.b i)) * (bQ X)ᴴ =
      bR A X.word (MulOpposite.op (F.b i)) * bP A X.word := by
  rw [bQ_right, Matrix.mul_assoc, bQ_range]

/-- **The entries of the flat right action.** -/
theorem bActR_apply (X : BalObj A) (m : balIx A X.word) (p : balIx A X.word) (i : Fin F.k) :
    bActR X m (p, i) = (bR A X.word (MulOpposite.op (F.b i)) * bP A X.word) m p := by
  rw [← bActR_eq]
  simp only [bActR, actR, Matrix.mul_apply, conjTranspose_apply, kroneckerMap_apply,
    Matrix.one_apply, Matrix.of_apply, Fintype.sum_prod_type_right]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [Ne.symm hj]
  · simp

end BalObj

end SymPlGH.Decision.Spaces.Pair
