module

public import SymPlGH.Paper.Section15StepsLiftsCalculusCat
public import SymPlGH.Decision.Spaces.Sharp.WordCat

@[expose] public section

/-!
# Section 15.11, Lemma 15.49: the lifts pass every string, naturally and symmetrically

In the calculus of the strings of lifts (`LiftCalc.Obj`) the passage of a lift `a` through a string is that through
its letters, one after the other (`LiftCalc.hb`). These passages are unitary, compatible with the concatenation of
strings and with the empty string, symmetric on two letters (`c_{b,a} c_{a,b} = 1`), and natural for every map of the
calculus (`LiftCalc.hb_natural`): for the lifted maps by the naturality of the passages, for the passages of two lifts
by the Yang–Baxter relation of three lifts, and for composites, products over `𝒩`, adjoints and linear combinations
by the laws of the category. So the lifts are central symmetric letters of the calculus (`LiftCalc.centralLetters`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Paper.Section15Steps.LiftCalculus

open CategoryTheory MonoidalCategory Matrix SymPlGH.Evaluation.Odd.Codes SymPlGH.Evaluation.Frames
  SymPlGH.Paper.Section15Steps
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

variable {F : CodeFamily Bool} {N : ℕ} {sort : Fin N → Bool}

namespace LiftCalc

variable (C : LiftCalc F sort)

/-! ### Three lifts in coordinates -/

/-- **The product over `𝒩` of three lifts**, `(B_{x,y} ⊗ 1)(1 ⊗ B_{y,z})`. -/
def bal3 (x y z : C.A.ι) : Matrix (C.A.L x × (C.A.L y × C.A.L z)) (C.A.L x × (C.A.L y × C.A.L z)) ℂ :=
  (balanceWith sort (C.A.bim x).r (C.A.bim y).l ⊗ₖ (1 : Matrix (C.A.L z) (C.A.L z) ℂ)).submatrix
      (Equiv.prodAssoc (C.A.L x) (C.A.L y) (C.A.L z)).symm (Equiv.prodAssoc (C.A.L x) (C.A.L y) (C.A.L z)).symm *
    ((1 : Matrix (C.A.L x) (C.A.L x) ℂ) ⊗ₖ balanceWith sort (C.A.bim y).r (C.A.bim z).l)

/-- The passage of `x` through `y` beside `z`, in coordinates nested to the right. -/
def crossL (x y z : C.A.ι) : Matrix (C.A.L y × (C.A.L x × C.A.L z)) (C.A.L x × (C.A.L y × C.A.L z)) ℂ :=
  (C.cross x y ⊗ₖ (1 : Matrix (C.A.L z) (C.A.L z) ℂ)).submatrix (Equiv.prodAssoc (C.A.L y) (C.A.L x) (C.A.L z)).symm
    (Equiv.prodAssoc (C.A.L x) (C.A.L y) (C.A.L z)).symm

theorem bal3_left (x y z : C.A.ι) :
    (balanceWith sort (C.A.bim x).r (C.A.bim y).l ⊗ₖ (1 : Matrix (C.A.L z) (C.A.L z) ℂ)).submatrix
      (Equiv.prodAssoc (C.A.L x) (C.A.L y) (C.A.L z)).symm (Equiv.prodAssoc (C.A.L x) (C.A.L y) (C.A.L z)).symm =
    balanceWith sort (C.A.bim x).r (fun η => (C.A.bim y).l η ⊗ₖ (1 : Matrix (C.A.L z) (C.A.L z) ℂ)) :=
  (lwBal_one_right _ _).symm

theorem bal3_right_eq (x y z : C.A.ι) :
    (1 : Matrix (C.A.L x) (C.A.L x) ℂ) ⊗ₖ balanceWith sort (C.A.bim y).r (C.A.bim z).l =
      (balanceWith sort (fun η => (1 : Matrix (C.A.L x) (C.A.L x) ℂ) ⊗ₖ (C.A.bim y).r η) (C.A.bim z).l).submatrix
        (Equiv.prodAssoc (C.A.L x) (C.A.L y) (C.A.L z)).symm (Equiv.prodAssoc (C.A.L x) (C.A.L y) (C.A.L z)).symm := by
  rw [lwBal_one_left, Matrix.submatrix_submatrix]
  simp

/-- The two projections of three lifts commute. -/
theorem bal3_comm (x y z : C.A.ι) :
    (balanceWith sort (C.A.bim x).r (C.A.bim y).l ⊗ₖ (1 : Matrix (C.A.L z) (C.A.L z) ℂ)).submatrix
        (Equiv.prodAssoc (C.A.L x) (C.A.L y) (C.A.L z)).symm (Equiv.prodAssoc (C.A.L x) (C.A.L y) (C.A.L z)).symm *
      ((1 : Matrix (C.A.L x) (C.A.L x) ℂ) ⊗ₖ balanceWith sort (C.A.bim y).r (C.A.bim z).l) =
    ((1 : Matrix (C.A.L x) (C.A.L x) ℂ) ⊗ₖ balanceWith sort (C.A.bim y).r (C.A.bim z).l) *
      (balanceWith sort (C.A.bim x).r (C.A.bim y).l ⊗ₖ (1 : Matrix (C.A.L z) (C.A.L z) ℂ)).submatrix
        (Equiv.prodAssoc (C.A.L x) (C.A.L y) (C.A.L z)).symm (Equiv.prodAssoc (C.A.L x) (C.A.L y) (C.A.L z)).symm := by
  rw [bal3_left]
  exact (balanceWith_commute_right fun η =>
    (balanceWith_commute_left (fun η' => (C.A.bim y).comm η η')).symm).symm

theorem bal3_idem (x y z : C.A.ι) : C.bal3 x y z * C.bal3 x y z = C.bal3 x y z := by
  have h1 : ((balanceWith sort (C.A.bim x).r (C.A.bim y).l ⊗ₖ (1 : Matrix (C.A.L z) (C.A.L z) ℂ)).submatrix
      (Equiv.prodAssoc (C.A.L x) (C.A.L y) (C.A.L z)).symm (Equiv.prodAssoc (C.A.L x) (C.A.L y) (C.A.L z)).symm) *
      ((balanceWith sort (C.A.bim x).r (C.A.bim y).l ⊗ₖ (1 : Matrix (C.A.L z) (C.A.L z) ℂ)).submatrix
      (Equiv.prodAssoc (C.A.L x) (C.A.L y) (C.A.L z)).symm (Equiv.prodAssoc (C.A.L x) (C.A.L y) (C.A.L z)).symm) =
      (balanceWith sort (C.A.bim x).r (C.A.bim y).l ⊗ₖ (1 : Matrix (C.A.L z) (C.A.L z) ℂ)).submatrix
      (Equiv.prodAssoc (C.A.L x) (C.A.L y) (C.A.L z)).symm (Equiv.prodAssoc (C.A.L x) (C.A.L y) (C.A.L z)).symm := by
    rw [Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul, C.bal_idem, Matrix.mul_one]
  have h2 : ((1 : Matrix (C.A.L x) (C.A.L x) ℂ) ⊗ₖ balanceWith sort (C.A.bim y).r (C.A.bim z).l) *
      ((1 : Matrix (C.A.L x) (C.A.L x) ℂ) ⊗ₖ balanceWith sort (C.A.bim y).r (C.A.bim z).l) =
      (1 : Matrix (C.A.L x) (C.A.L x) ℂ) ⊗ₖ balanceWith sort (C.A.bim y).r (C.A.bim z).l := by
    rw [← Matrix.mul_kronecker_mul, C.bal_idem, Matrix.mul_one]
  rw [bal3, Matrix.mul_assoc, ← Matrix.mul_assoc _ _ ((1 : Matrix (C.A.L x) (C.A.L x) ℂ) ⊗ₖ _), ← bal3_comm,
    Matrix.mul_assoc, h2, ← Matrix.mul_assoc, h1]

/-- **The passage of the last two lifts commutes with the products over `𝒩`.** -/
theorem bal3_cross_right (x y z : C.A.ι) :
    C.bal3 x z y * ((1 : Matrix (C.A.L x) (C.A.L x) ℂ) ⊗ₖ C.cross y z) =
      ((1 : Matrix (C.A.L x) (C.A.L x) ℂ) ⊗ₖ C.cross y z) * C.bal3 x y z := by
  have hR : ((1 : Matrix (C.A.L x) (C.A.L x) ℂ) ⊗ₖ balanceWith sort (C.A.bim z).r (C.A.bim y).l) *
      ((1 : Matrix (C.A.L x) (C.A.L x) ℂ) ⊗ₖ C.cross y z) =
      ((1 : Matrix (C.A.L x) (C.A.L x) ℂ) ⊗ₖ C.cross y z) *
        ((1 : Matrix (C.A.L x) (C.A.L x) ℂ) ⊗ₖ balanceWith sort (C.A.bim y).r (C.A.bim z).l) := by
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, C.cross_cut_left, C.cross_cut_right]
  have hL : balanceWith sort (C.A.bim x).r (fun η => (C.A.bim z).l η ⊗ₖ (1 : Matrix (C.A.L y) (C.A.L y) ℂ)) *
      ((1 : Matrix (C.A.L x) (C.A.L x) ℂ) ⊗ₖ C.cross y z) =
      ((1 : Matrix (C.A.L x) (C.A.L x) ℂ) ⊗ₖ C.cross y z) *
        balanceWith sort (C.A.bim x).r (fun η => (C.A.bim y).l η ⊗ₖ (1 : Matrix (C.A.L z) (C.A.L z) ℂ)) :=
    (lwBal_intertwine (fun η => by rw [Matrix.one_mul, Matrix.mul_one]) (fun η => C.cross_left y z η)).symm
  rw [bal3, bal3, Matrix.mul_assoc, hR, ← Matrix.mul_assoc, bal3_left, bal3_left, hL, Matrix.mul_assoc]

/-- **The passage of the first two lifts commutes with the products over `𝒩`.** -/
theorem bal3_cross_left (x y z : C.A.ι) :
    C.bal3 y x z * C.crossL x y z = C.crossL x y z * C.bal3 x y z := by
  have hL : (balanceWith sort (C.A.bim y).r (C.A.bim x).l ⊗ₖ (1 : Matrix (C.A.L z) (C.A.L z) ℂ)).submatrix
        (Equiv.prodAssoc (C.A.L y) (C.A.L x) (C.A.L z)).symm (Equiv.prodAssoc (C.A.L y) (C.A.L x) (C.A.L z)).symm *
      C.crossL x y z =
      C.crossL x y z * (balanceWith sort (C.A.bim x).r (C.A.bim y).l ⊗ₖ (1 : Matrix (C.A.L z) (C.A.L z) ℂ)).submatrix
        (Equiv.prodAssoc (C.A.L x) (C.A.L y) (C.A.L z)).symm (Equiv.prodAssoc (C.A.L x) (C.A.L y) (C.A.L z)).symm := by
    rw [crossL, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul,
      ← Matrix.mul_kronecker_mul, C.cross_cut_left, C.cross_cut_right]
  have hR : ((1 : Matrix (C.A.L y) (C.A.L y) ℂ) ⊗ₖ balanceWith sort (C.A.bim x).r (C.A.bim z).l) * C.crossL x y z =
      C.crossL x y z * ((1 : Matrix (C.A.L x) (C.A.L x) ℂ) ⊗ₖ balanceWith sort (C.A.bim y).r (C.A.bim z).l) := by
    rw [bal3_right_eq, bal3_right_eq, crossL, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv,
      lwBal_intertwine (fun η => C.cross_right x y η) (fun η => by rw [Matrix.one_mul, Matrix.mul_one])]
  rw [bal3, bal3, Matrix.mul_assoc, hR, ← Matrix.mul_assoc, hL, Matrix.mul_assoc, bal3_comm]

/-- The Yang–Baxter relation of three lifts, in coordinates nested to the right. -/
theorem cross_yb_right (a b c : C.A.ι) :
    C.crossL b c a * ((1 : Matrix (C.A.L b) (C.A.L b) ℂ) ⊗ₖ C.cross a c) * C.crossL a b c * C.bal3 a b c =
    ((1 : Matrix (C.A.L c) (C.A.L c) ℂ) ⊗ₖ C.cross a b) * C.crossL a c b *
      ((1 : Matrix (C.A.L a) (C.A.L a) ℂ) ⊗ₖ C.cross b c) * C.bal3 a b c := by
  have h := C.cross_yb a b c
  have e1 : (C.cross b c ⊗ₖ (1 : Matrix (C.A.L a) (C.A.L a) ℂ)).submatrix
      (Equiv.prodAssoc (C.A.L c) (C.A.L b) (C.A.L a)).symm id =
      ((C.cross b c ⊗ₖ (1 : Matrix (C.A.L a) (C.A.L a) ℂ)).submatrix
        (Equiv.prodAssoc (C.A.L c) (C.A.L b) (C.A.L a)).symm (Equiv.prodAssoc (C.A.L b) (C.A.L c) (C.A.L a)).symm).submatrix
        id (Equiv.prodAssoc (C.A.L b) (C.A.L c) (C.A.L a)) := by
    rw [Matrix.submatrix_submatrix]; simp
  have e3 : (C.cross a b ⊗ₖ (1 : Matrix (C.A.L c) (C.A.L c) ℂ)).submatrix id
      (Equiv.prodAssoc (C.A.L a) (C.A.L b) (C.A.L c)).symm =
      (C.crossL a b c).submatrix (Equiv.prodAssoc (C.A.L b) (C.A.L a) (C.A.L c)) id := by
    rw [crossL, Matrix.submatrix_submatrix]; simp
  rw [e1, e3, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, Matrix.submatrix_id_id] at h
  exact h

/-! ### Maps of strings of two and three letters, in coordinates -/

theorem genW_eq {a b : C.A.ι} (f : Matrix (C.A.L b) (C.A.L a) ℂ) :
    C.genW f = f.submatrix (wordOne C.A.L b) (wordOne C.A.L a) := by
  ext ⟨y, ⟨⟩⟩ ⟨x, ⟨⟩⟩
  simp [genW]
  rfl

theorem lwId_single_eq (a : C.A.ι) :
    lwId C.A [a] = (1 : Matrix (C.A.L a) (C.A.L a) ℂ).submatrix (wordOne C.A.L a) (wordOne C.A.L a) := by
  rw [lwId_single, Matrix.submatrix_one_equiv]

theorem wordKron_single_single {a a' b b' : C.A.ι} (P : Matrix (C.A.L a) (C.A.L a') ℂ)
    (Q : Matrix (C.A.L b) (C.A.L b') ℂ) :
    wordKron (P.submatrix (wordOne C.A.L a) (wordOne C.A.L a')) (Q.submatrix (wordOne C.A.L b) (wordOne C.A.L b')) =
      (P ⊗ₖ Q).submatrix (wordTwo C.A.L a b) (wordTwo C.A.L a' b') := rfl

theorem lwId_three (x y z : C.A.ι) :
    lwId C.A [x, y, z] = (C.bal3 x y z).submatrix (wordThree C.A.L x y z) (wordThree C.A.L x y z) := by
  have e : lwId C.A [x, y, z] = lwJunc C.A [x] [y, z] * wordKron (v := [x]) (w := [x]) 1 (lwId C.A [y, z]) := rfl
  rw [e, lwJunc_single_cons', lwId_pair, ← Matrix.submatrix_one_equiv (wordOne C.A.L z),
    ← Matrix.submatrix_one_equiv (wordOne C.A.L x), wordKron_two_one, wordKron_one_two,
    Matrix.submatrix_mul_equiv]
  rfl

theorem whiskerLeft_cross_coords (x y z : C.A.ι) :
    lwTens (lwId C.A [x]) (C.crossW y z) =
      (C.bal3 x z y * ((1 : Matrix (C.A.L x) (C.A.L x) ℂ) ⊗ₖ C.cross y z)).submatrix (wordThree C.A.L x z y)
        (wordThree C.A.L x y z) := by
  rw [lwTens, lwId_single_eq, crossW, wordKron_one_two]
  rw [show lwId C.A ([x] ++ [z, y]) = lwId C.A [x, z, y] from rfl, lwId_three, Matrix.submatrix_mul_equiv]

theorem whiskerRight_cross_coords (x y z : C.A.ι) :
    lwTens (C.crossW x y) (lwId C.A [z]) =
      (C.bal3 y x z * C.crossL x y z).submatrix (wordThree C.A.L y x z) (wordThree C.A.L x y z) := by
  rw [lwTens, lwId_single_eq, crossW, wordKron_two_one]
  rw [show lwId C.A ([y, x] ++ [z]) = lwId C.A [y, x, z] from rfl, lwId_three, Matrix.submatrix_mul_equiv]
  rfl

theorem whiskerLeft_gen_coords (a : C.A.ι) {b b' : C.A.ι} (f : Matrix (C.A.L b') (C.A.L b) ℂ) :
    lwTens (lwId C.A [a]) (C.genW f) =
      (balanceWith sort (C.A.bim a).r (C.A.bim b').l * ((1 : Matrix (C.A.L a) (C.A.L a) ℂ) ⊗ₖ f)).submatrix
        (wordTwo C.A.L a b') (wordTwo C.A.L a b) := by
  rw [lwTens, lwId_single_eq, genW_eq, wordKron_single_single]
  rw [show lwId C.A ([a] ++ [b']) = lwId C.A [a, b'] from rfl, lwId_pair, Matrix.submatrix_mul_equiv]

theorem whiskerRight_gen_coords (a : C.A.ι) {b b' : C.A.ι} (f : Matrix (C.A.L b') (C.A.L b) ℂ) :
    lwTens (C.genW f) (lwId C.A [a]) =
      (balanceWith sort (C.A.bim b').r (C.A.bim a).l * (f ⊗ₖ (1 : Matrix (C.A.L a) (C.A.L a) ℂ))).submatrix
        (wordTwo C.A.L b' a) (wordTwo C.A.L b a) := by
  rw [lwTens, lwId_single_eq, genW_eq, wordKron_single_single]
  rw [show lwId C.A ([b'] ++ [a]) = lwId C.A [b', a] from rfl, lwId_pair, Matrix.submatrix_mul_equiv]

/-- Projections moved through a chain of three maps that intertwine them. -/
theorem chain_three {T₁ T₂ T₃ T₄ : Type} [Fintype T₁] [DecidableEq T₁] [Fintype T₂] [DecidableEq T₂] [Fintype T₃]
    [DecidableEq T₃] [Fintype T₄] [DecidableEq T₄] {P₁ : Matrix T₁ T₁ ℂ} {P₂ : Matrix T₂ T₂ ℂ} {P₃ : Matrix T₃ T₃ ℂ}
    {P₄ : Matrix T₄ T₄ ℂ} {K₁ : Matrix T₁ T₂ ℂ} {K₂ : Matrix T₂ T₃ ℂ} {K₃ : Matrix T₃ T₄ ℂ}
    (h₁ : P₁ * K₁ = K₁ * P₂) (h₂ : P₂ * K₂ = K₂ * P₃) (h₃ : P₃ * K₃ = K₃ * P₄) (i₂ : P₂ * P₂ = P₂)
    (i₃ : P₃ * P₃ = P₃) : P₁ * (K₁ * (P₂ * (K₂ * (P₃ * K₃)))) = K₁ * (K₂ * (K₃ * P₄)) := by
  rw [← Matrix.mul_assoc P₁, h₁, Matrix.mul_assoc K₁, ← Matrix.mul_assoc P₂ P₂, i₂, ← Matrix.mul_assoc P₂ K₂, h₂,
    Matrix.mul_assoc K₂, ← Matrix.mul_assoc P₃ P₃, i₃, h₃]

/-! ### The passage of a lift through a string -/

/-- The string of one lcLetter. -/
abbrev lcLetter (a : C.A.ι) : LcObj C := ⟨[a]⟩

/-- **The passage of two lifts**, as a map of the calculus. -/
def lcSym (a b : C.A.ι) : C.lcLetter a ⊗ C.lcLetter b ⟶ C.lcLetter b ⊗ C.lcLetter a :=
  LcObj.ofMor (C.crossW a b) (LcIsMor.cross a b)

/-- The passage of a lift through a string: through its letters, one after the other. -/
def lcCrossWord (a : C.A.ι) : ∀ w : List C.A.ι, Matrix (LW C.A (w ++ [a])) (LW C.A (a :: w)) ℂ
  | [] => lwId C.A [a]
  | c :: w =>
    (id (lwTens (lwId C.A [c]) (lcCrossWord a w)) : Matrix (LW C.A (c :: (w ++ [a]))) (LW C.A (c :: a :: w)) ℂ) *
      (id (lwTens (C.crossW a c) (lwId C.A w)) : Matrix (LW C.A (c :: a :: w)) (LW C.A (a :: c :: w)) ℂ)

theorem isMor_crossWord (a : C.A.ι) : ∀ w : List C.A.ι, C.LcIsMor (C.lcCrossWord a w)
  | [] => LcIsMor.id [a]
  | c :: w => LcIsMor.comp (LcIsMor.tens (LcIsMor.cross a c) (LcIsMor.id w))
      (LcIsMor.tens (LcIsMor.id [c]) (isMor_crossWord a w))

/-- **The passage of a lift through a string**, as a map of the calculus. -/
def lcHb (a : C.A.ι) (Y : LcObj C) : C.lcLetter a ⊗ Y ⟶ Y ⊗ C.lcLetter a :=
  LcObj.ofMor (C.lcCrossWord a Y.word) (C.isMor_crossWord a Y.word)

theorem lcHb_nil (a : C.A.ι) : C.lcHb a (𝟙_ (LcObj C)) = 𝟙 _ := rfl

theorem lcHb_cons (a c : C.A.ι) (Z : LcObj C) :
    C.lcHb a (C.lcLetter c ⊗ Z) = (α_ (C.lcLetter a) (C.lcLetter c) Z).inv ≫ (C.lcSym a c ▷ Z) ≫
      (α_ (C.lcLetter c) (C.lcLetter a) Z).hom ≫ (C.lcLetter c ◁ C.lcHb a Z) := by
  rw [show (α_ (C.lcLetter a) (C.lcLetter c) Z).inv = 𝟙 _ from rfl,
    show (α_ (C.lcLetter c) (C.lcLetter a) Z).hom = 𝟙 _ from rfl, Category.id_comp, Category.id_comp]
  rfl

theorem lcHb_unit_left (a : C.A.ι) (Y : LcObj C) :
    C.lcHb a (𝟙_ _ ⊗ Y) = (C.lcLetter a ◁ (λ_ Y).hom) ≫ C.lcHb a Y ≫ ((λ_ Y).inv ▷ C.lcLetter a) := by
  rw [show (λ_ Y).hom = 𝟙 _ from rfl, show (λ_ Y).inv = 𝟙 _ from rfl, MonoidalCategory.whiskerLeft_id,
    MonoidalCategory.id_whiskerRight, Category.id_comp, Category.comp_id]
  rfl

theorem lcHb_tensor_nil (a : C.A.ι) (Y' : LcObj C) :
    C.lcHb a (𝟙_ _ ⊗ Y') =
      (α_ _ _ _).inv ≫ C.lcHb a (𝟙_ _) ▷ Y' ≫ (α_ _ _ _).hom ≫ (𝟙_ _) ◁ C.lcHb a Y' ≫ (α_ _ _ _).inv := by
  rw [lcHb_unit_left, lcHb_nil]
  simp only [LcObj.lcAssociator_hom, LcObj.lcLeftUnitor_hom, LcObj.lcAssociator_inv, LcObj.lcLeftUnitor_inv,
    MonoidalCategory.id_whiskerLeft, MonoidalCategory.id_whiskerRight, whiskerLeft_eqToHom, eqToHom_whiskerRight,
    Category.id_comp, Category.assoc, eqToHom_trans_assoc, eqToHom_trans]

theorem lcHb_tensor_cons (a c : C.A.ι) (W Y' : LcObj C)
    (ih : C.lcHb a (W ⊗ Y') = (α_ _ _ _).inv ≫ C.lcHb a W ▷ Y' ≫ (α_ _ _ _).hom ≫ W ◁ C.lcHb a Y' ≫ (α_ _ _ _).inv) :
    C.lcHb a ((C.lcLetter c ⊗ W) ⊗ Y') = (α_ _ _ _).inv ≫ C.lcHb a (C.lcLetter c ⊗ W) ▷ Y' ≫ (α_ _ _ _).hom ≫
      (C.lcLetter c ⊗ W) ◁ C.lcHb a Y' ≫ (α_ _ _ _).inv := by
  rw [show C.lcHb a ((C.lcLetter c ⊗ W) ⊗ Y') = C.lcHb a (C.lcLetter c ⊗ (W ⊗ Y')) from rfl, lcHb_cons, lcHb_cons, ih]
  simp only [LcObj.lcAssociator_hom, LcObj.lcAssociator_inv, MonoidalCategory.whiskerLeft_comp,
    MonoidalCategory.comp_whiskerRight, MonoidalCategory.whisker_assoc, MonoidalCategory.tensor_whiskerLeft,
    MonoidalCategory.whiskerRight_tensor, whiskerLeft_eqToHom, eqToHom_whiskerRight, Category.assoc,
    eqToHom_trans, eqToHom_trans_assoc]

/-- **The passages are compatible with the concatenation of strings.** -/
theorem lcHb_tensor (a : C.A.ι) (Y Y' : LcObj C) :
    C.lcHb a (Y ⊗ Y') = (α_ _ _ _).inv ≫ C.lcHb a Y ▷ Y' ≫ (α_ _ _ _).hom ≫ Y ◁ C.lcHb a Y' ≫ (α_ _ _ _).inv := by
  obtain ⟨w⟩ := Y
  induction w generalizing Y' with
  | nil => exact C.lcHb_tensor_nil a Y'
  | cons c w ih => exact C.lcHb_tensor_cons a c ⟨w⟩ Y' (ih Y')

/-- **The passage through one lcLetter is the passage of the two lifts.** -/
theorem lcHb_letter (a b : C.A.ι) : C.lcHb a (C.lcLetter b) = C.lcSym a b := by
  have h := C.lcHb_cons a b (𝟙_ _)
  rw [lcHb_nil, MonoidalCategory.whiskerLeft_id, MonoidalCategory.whiskerRight_id, LcObj.lcAssociator_hom,
    LcObj.lcAssociator_inv, LcObj.lcRightUnitor_hom, LcObj.lcRightUnitor_inv] at h
  simp only [Category.assoc, Category.comp_id, eqToHom_trans_assoc, eqToHom_trans] at h
  refine h.trans ?_
  erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]

theorem lcHb_unit (a : C.A.ι) : C.lcHb a (𝟙_ (LcObj C)) = (ρ_ _).hom ≫ (λ_ _).inv := by
  rw [lcHb_nil, LcObj.lcRightUnitor_hom, LcObj.lcLeftUnitor_inv, eqToHom_trans]
  rfl

/-! ### Unitarity and symmetry -/

theorem lcSym_inv (a c : C.A.ι) : C.lcSym a c ≫ C.lcSym c a = 𝟙 _ := by
  apply Subtype.ext
  change C.crossW c a * C.crossW a c = lwId C.A [a, c]
  rw [crossW, crossW, Matrix.submatrix_mul_equiv, C.cross_inv, lwId_pair]

theorem lcSym_unitary (a c : C.A.ι) : (LcObj.lcMonoidalDagger C).adjoint (C.lcSym a c) ≫ C.lcSym a c = 𝟙 _ := by
  apply Subtype.ext
  change C.crossW a c * (C.crossW a c)ᴴ = lwId C.A [c, a]
  rw [crossW, Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv, C.cross_coiso, lwId_pair]

theorem lcSym_unitary' (a c : C.A.ι) : C.lcSym a c ≫ (LcObj.lcMonoidalDagger C).adjoint (C.lcSym a c) = 𝟙 _ := by
  apply Subtype.ext
  change (C.crossW a c)ᴴ * C.crossW a c = lwId C.A [a, c]
  rw [crossW, Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv, C.cross_iso, lwId_pair]

theorem lcHb_unitary (b : C.A.ι) (Y : LcObj C) :
    (LcObj.lcMonoidalDagger C).adjoint (C.lcHb b Y) ≫ C.lcHb b Y = 𝟙 _ ∧
      C.lcHb b Y ≫ (LcObj.lcMonoidalDagger C).adjoint (C.lcHb b Y) = 𝟙 _ := by
  obtain ⟨w⟩ := Y
  induction w with
  | nil =>
    rw [show (⟨[]⟩ : LcObj C) = 𝟙_ _ from rfl, lcHb_nil, (LcObj.lcMonoidalDagger C).adjoint_id]
    exact ⟨Category.id_comp _, Category.id_comp _⟩
  | cons c w ih =>
    obtain ⟨ih1, ih2⟩ := ih
    change (LcObj.lcMonoidalDagger C).adjoint (C.lcHb b (C.lcLetter c ⊗ ⟨w⟩)) ≫ C.lcHb b (C.lcLetter c ⊗ ⟨w⟩) = 𝟙 _ ∧
      C.lcHb b (C.lcLetter c ⊗ ⟨w⟩) ≫ (LcObj.lcMonoidalDagger C).adjoint (C.lcHb b (C.lcLetter c ⊗ ⟨w⟩)) = 𝟙 _
    have ea : ∀ X Y Z : LcObj C, (LcObj.lcMonoidalDagger C).adjoint (α_ X Y Z).inv = (α_ X Y Z).hom := fun X Y Z => by
      rw [← (LcObj.lcMonoidalDagger C).adjoint_associator, (LcObj.lcMonoidalDagger C).adjoint_adjoint]
    rw [lcHb_cons]
    simp only [(LcObj.lcMonoidalDagger C).adjoint_comp, (LcObj.lcMonoidalDagger C).adjoint_whiskerLeft, (LcObj.lcMonoidalDagger C).adjoint_whiskerRight, (LcObj.lcMonoidalDagger C).adjoint_associator, ea,
      Category.assoc, Iso.hom_inv_id_assoc]
    constructor
    · rw [← MonoidalCategory.comp_whiskerRight_assoc, C.lcSym_unitary b c, MonoidalCategory.id_whiskerRight,
        Category.id_comp, Iso.inv_hom_id_assoc, ← MonoidalCategory.whiskerLeft_comp, ih1]
      exact MonoidalCategory.whiskerLeft_id _ _
    · rw [← MonoidalCategory.whiskerLeft_comp_assoc, ih2, MonoidalCategory.whiskerLeft_id, Category.id_comp,
        Iso.hom_inv_id_assoc, ← MonoidalCategory.comp_whiskerRight_assoc, C.lcSym_unitary' b c,
        MonoidalCategory.id_whiskerRight, Category.id_comp, Iso.inv_hom_id]

theorem hb_pair (a s t : C.A.ι) :
    C.lcHb a (C.lcLetter s ⊗ C.lcLetter t) = (C.lcSym a s ▷ C.lcLetter t) ≫ (C.lcLetter s ◁ C.lcSym a t) := by
  rw [lcHb_cons, lcHb_letter, show (α_ (C.lcLetter a) (C.lcLetter s) (C.lcLetter t)).inv = 𝟙 _ from rfl,
    show (α_ (C.lcLetter s) (C.lcLetter a) (C.lcLetter t)).hom = 𝟙 _ from rfl, Category.id_comp, Category.id_comp]

/-! ### Naturality -/

/-- The passage is natural for the lifted maps. -/
theorem hb_natural_gen (a : C.A.ι) {b b' : C.A.ι} {f : Matrix (C.A.L b') (C.A.L b) ℂ} (hf : f ∈ C.gen b b') :
    C.lcLetter a ◁ (LcObj.ofMor (C.genW f) (LcIsMor.gen hf) : C.lcLetter b ⟶ C.lcLetter b') ≫ C.lcHb a (C.lcLetter b') =
      C.lcHb a (C.lcLetter b) ≫ (LcObj.ofMor (C.genW f) (LcIsMor.gen hf) : C.lcLetter b ⟶ C.lcLetter b') ▷ C.lcLetter a := by
  rw [lcHb_letter, lcHb_letter]
  apply Subtype.ext
  simp only [LcObj.lcComp_val, LcObj.lcWhiskerLeft_val, LcObj.lcWhiskerRight_val, LcObj.ofMor_val, lcSym, crossW]
  erw [whiskerLeft_gen_coords, whiskerRight_gen_coords]
  simp only [Matrix.submatrix_mul_equiv]
  congr 1
  have hi : (f ⊗ₖ (1 : Matrix (C.A.L a) (C.A.L a) ℂ)) * balanceWith sort (C.A.bim b).r (C.A.bim a).l =
      balanceWith sort (C.A.bim b').r (C.A.bim a).l * (f ⊗ₖ (1 : Matrix (C.A.L a) (C.A.L a) ℂ)) :=
    lwBal_intertwine (fun η => ((C.gen_bimod hf η).1.2)) (fun η => by rw [Matrix.one_mul, Matrix.mul_one])
  rw [← Matrix.mul_assoc, C.cross_cut_right, C.cross_natural a hf, ← hi, Matrix.mul_assoc, C.cross_cut_left]

/-- The passage is natural for the passages of two lifts: the Yang–Baxter relation. -/
theorem hb_natural_sym (a b c : C.A.ι) :
    C.lcLetter a ◁ C.lcSym b c ≫ C.lcHb a (C.lcLetter c ⊗ C.lcLetter b) =
      C.lcHb a (C.lcLetter b ⊗ C.lcLetter c) ≫ C.lcSym b c ▷ C.lcLetter a := by
  rw [hb_pair, hb_pair]
  apply Subtype.ext
  simp only [LcObj.lcComp_val, LcObj.lcWhiskerLeft_val, LcObj.lcWhiskerRight_val, LcObj.ofMor_val, lcSym]
  erw [whiskerLeft_cross_coords, whiskerRight_cross_coords, whiskerLeft_cross_coords, whiskerRight_cross_coords,
    whiskerLeft_cross_coords, whiskerRight_cross_coords]
  rw [Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv,
    ← Matrix.mul_assoc]
  congr 1
  simp only [Matrix.mul_assoc]
  rw [chain_three (C.bal3_cross_right c a b) (C.bal3_cross_left a c b) (C.bal3_cross_right a b c)
      (C.bal3_idem c a b) (C.bal3_idem a c b),
    chain_three (C.bal3_cross_left b c a) (C.bal3_cross_right b a c) (C.bal3_cross_left a b c)
      (C.bal3_idem b c a) (C.bal3_idem b a c)]
  simpa only [Matrix.mul_assoc] using (C.cross_yb_right a b c).symm

/-- **The passages are natural for every map of the calculus.** -/
theorem hb_natural_mor (a : C.A.ι) {w w' : List C.A.ι} {g : Matrix (LW C.A w') (LW C.A w) ℂ} (hg : C.LcIsMor g) :
    C.lcLetter a ◁ (LcObj.ofMor g hg : (⟨w⟩ : LcObj C) ⟶ ⟨w'⟩) ≫ C.lcHb a ⟨w'⟩ =
      C.lcHb a ⟨w⟩ ≫ (LcObj.ofMor g hg : (⟨w⟩ : LcObj C) ⟶ ⟨w'⟩) ▷ C.lcLetter a := by
  induction hg with
  | gen hf => exact C.hb_natural_gen a hf
  | cross s t => exact C.hb_natural_sym a s t
  | id U =>
    rw [show (LcObj.ofMor (lwId C.A U) (LcIsMor.id U) : (⟨U⟩ : LcObj C) ⟶ ⟨U⟩) = 𝟙 _ from rfl,
      MonoidalCategory.whiskerLeft_id, MonoidalCategory.id_whiskerRight, Category.id_comp, Category.comp_id]
  | @comp u v w f g hf hg ihf ihg =>
    change C.lcLetter a ◁ (LcObj.ofMor f hf ≫ LcObj.ofMor g hg) ≫ C.lcHb a ⟨w⟩ =
      C.lcHb a ⟨u⟩ ≫ (LcObj.ofMor f hf ≫ LcObj.ofMor g hg) ▷ C.lcLetter a
    rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, ihg, ← Category.assoc, ihf, Category.assoc,
      MonoidalCategory.comp_whiskerRight]
  | @tens U U' V V' f g hf hg ihf ihg =>
    change C.lcLetter a ◁ (LcObj.ofMor f hf ⊗ₘ LcObj.ofMor g hg) ≫ C.lcHb a ((⟨V⟩ : LcObj C) ⊗ ⟨V'⟩) =
      C.lcHb a ((⟨U⟩ : LcObj C) ⊗ ⟨U'⟩) ≫ (LcObj.ofMor f hf ⊗ₘ LcObj.ofMor g hg) ▷ C.lcLetter a
    rw [lcHb_tensor, lcHb_tensor]
    exact Decision.Spaces.Fibres.slide_tensor _ _ _ _ _ _ ihf ihg
  | @adj w w' f hf ih =>
    let d := LcObj.lcMonoidalDagger C
    have e := congrArg d.adjoint ih
    rw [d.adjoint_comp, d.adjoint_comp, d.adjoint_whiskerLeft, d.adjoint_whiskerRight] at e
    change C.lcLetter a ◁ d.adjoint (LcObj.ofMor f hf) ≫ C.lcHb a ⟨w⟩ =
      C.lcHb a ⟨w'⟩ ≫ d.adjoint (LcObj.ofMor f hf) ▷ C.lcLetter a
    calc C.lcLetter a ◁ d.adjoint (LcObj.ofMor f hf) ≫ C.lcHb a ⟨w⟩
        = C.lcHb a ⟨w'⟩ ≫ (d.adjoint (C.lcHb a ⟨w'⟩) ≫ C.lcLetter a ◁ d.adjoint (LcObj.ofMor f hf)) ≫
            C.lcHb a ⟨w⟩ := by
          rw [← Category.assoc, ← Category.assoc, (C.lcHb_unitary a ⟨w'⟩).2, Category.id_comp]
      _ = C.lcHb a ⟨w'⟩ ≫ d.adjoint (LcObj.ofMor f hf) ▷ C.lcLetter a := by
          rw [e, Category.assoc, (C.lcHb_unitary a ⟨w⟩).1, Category.comp_id]
  | @add w w' f g hf hg ihf ihg =>
    change C.lcLetter a ◁ (LcObj.ofMor f hf + LcObj.ofMor g hg) ≫ C.lcHb a ⟨w'⟩ =
      C.lcHb a ⟨w⟩ ≫ (LcObj.ofMor f hf + LcObj.ofMor g hg) ▷ C.lcLetter a
    rw [MonoidalPreadditive.whiskerLeft_add, Preadditive.add_comp, ihf, ihg, MonoidalPreadditive.add_whiskerRight,
      Preadditive.comp_add]
  | @smul w w' c f hf ih =>
    change C.lcLetter a ◁ (c • LcObj.ofMor f hf) ≫ C.lcHb a ⟨w'⟩ =
      C.lcHb a ⟨w⟩ ≫ (c • LcObj.ofMor f hf) ▷ C.lcLetter a
    rw [MonoidalLinear.whiskerLeft_smul, Linear.smul_comp, ih, MonoidalLinear.smul_whiskerRight, Linear.comp_smul]
  | @zero w w' =>
    rw [show (LcObj.ofMor (0 : Matrix (LW C.A w') (LW C.A w) ℂ) LcIsMor.zero : (⟨w⟩ : LcObj C) ⟶ ⟨w'⟩) = 0 from rfl,
      MonoidalPreadditive.whiskerLeft_zero, Limits.zero_comp, MonoidalPreadditive.zero_whiskerRight,
      Limits.comp_zero]

theorem lcHb_natural (a : C.A.ι) {Y Y' : LcObj C} (f : Y ⟶ Y') :
    C.lcLetter a ◁ f ≫ C.lcHb a Y' = C.lcHb a Y ≫ f ▷ C.lcLetter a :=
  C.hb_natural_mor a f.2

/-- **Lemma 15.49: the lifts are central symmetric letters of the calculus of their strings**: their passages through
every string are unitary, natural for every map of the calculus, compatible with concatenation and with the empty
string, and symmetric on two lifts. -/
def lcCentralLetters : Decision.Spaces.Sharp.CentralLetters (fun a : C.A.ι => C.lcLetter a) (LcObj.lcMonoidalDagger C) where
  hb := C.lcHb
  natural := C.lcHb_natural
  tensor := C.lcHb_tensor
  unit := C.lcHb_unit
  unitary a Y := (C.lcHb_unitary a Y).1
  unitary' a Y := (C.lcHb_unitary a Y).2
  symm a b := by rw [lcHb_letter, lcHb_letter]; exact C.lcSym_inv a b

end LiftCalc

end SymPlGH.Paper.Section15Steps.LiftCalculus
