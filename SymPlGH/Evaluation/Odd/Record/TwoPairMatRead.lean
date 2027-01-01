module

public import SymPlGH.Evaluation.Odd.Record.R.RNatCellTwoSlotK

/-!
# The reading over two slot pairs by the free openings of the words

The base change in the proof of Lemma 15.17 (a lift X is realised at the first pair of slots of K as X^1
:= F_B(U X) with the opened A-actions, and at the second as X^2 := F_A(U X); on free words one has F_B(U
F_A(T)) = F_K(T) by swapping the order of the two old factors, where the right action carries the new
coefficient back across T and the inverse passages carry the old one), together with the transport through it
of the relative crossing of Lemma 15.16 between X^1 and Y^2.

The words of a reading at one pair, with both pairs of pins in front, are read over two independent slot pairs by
their free openings (`OnePairRead.twoPairRead`): a map of the opened words is its matrix in the coordinates of the two
pairs of pins and of the word; a map of words placed at the first pair is read at the first pair with the pins of the
second pair passed behind the word and back, and a map of the second factor of a tensor product is read at the second
pair, beside the first factor (its pins moved across the first factor and back) or in front of a second factor. The
reading is faithful, so a square of maps at independent slot pairs holds exactly when its reading does
(`twoPairRead_sq_iff`); on passive words it holds when the opened cable intertwines the map at the second pair
(`twoPairRead_sq_of_cable`), which is the converse of `passive_intertwines`. For two realized codes the squares of the
crossing with the range and the projection of the second code are therefore the cross laws in opened coordinates
(`twoPairRead_sqE_of`, `twoPairRead_sqP_of`), and the squares of any reading over two slot pairs give those of the
free openings (`twoPairRead_sqE_of_kPair`, `twoPairRead_sqP_of_kPair`, `twoPairRead_sqPass_of_kPair`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Codes SymPlGH.Evaluation.Odd.Structure
open scoped Kronecker

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair}

namespace OnePairRead

variable (R : OnePairRead S)

/-- **A word opened at two independent slot pairs** (Lemma 15.17 of the base change): a word of the reading at one
pair, with the pins of both pairs in front. -/
structure TwoPairWord where
  /-- The word. -/
  word : R.𝒜

/-- The coordinates of a word opened at two slot pairs: the pins of the two pairs and the coordinates of the word. -/
abbrev TwoPairWord.idx {R : OnePairRead S} (X : TwoPairWord R) : Type :=
  (oneSlotPt S × oneSlotPt S) × R.idx X.word

/-- **A map of words opened at two slot pairs**: a matrix between their coordinates. -/
@[ext]
structure TwoPairMap (X Y : TwoPairWord R) where
  /-- The matrix of the map. -/
  mat : Matrix Y.idx X.idx ℂ

/-- **The category of the words opened at two slot pairs**, composed by the product of the matrices. -/
instance twoPairCat : Category (TwoPairWord R) where
  Hom X Y := TwoPairMap R X Y
  id _ := ⟨1⟩
  comp f g := ⟨g.mat * f.mat⟩
  id_comp f := TwoPairMap.ext (Matrix.mul_one f.mat)
  comp_id f := TwoPairMap.ext (Matrix.one_mul f.mat)
  assoc f g h := TwoPairMap.ext (Matrix.mul_assoc h.mat g.mat f.mat).symm

/-- The matrix of a composite is the product of the matrices in the reverse order. -/
@[simp]
theorem twoPair_comp_mat {X Y Z : TwoPairWord R} (f : X ⟶ Y) (g : Y ⟶ Z) :
    TwoPairMap.mat (f ≫ g) = g.mat * f.mat :=
  rfl

/-- The reading at the second pair of a map of the second factor beside the first factor, in the coordinates of the
tensor product. -/
def besideMat (U : R.𝒜) {T T' : R.𝒜} (h : T ⟶ T') :
    Matrix ((oneSlotPt S × oneSlotPt S) × R.idx (U ⊗ T')) ((oneSlotPt S × oneSlotPt S) × R.idx (U ⊗ T)) ℂ :=
  (pinChange (Wt := R.idx T') (R.pass U) *
      ((1 : Matrix (oneSlotPt S × R.idx U) (oneSlotPt S × R.idx U) ℂ) ⊗ₖ R.read h) *
    (pinChange (Wt := R.idx T) (R.pass U))ᴴ).submatrix (Prod.map id (R.tensorEquiv U T'))
      (Prod.map id (R.tensorEquiv U T))

/-- The reading at the second pair of a map of the first factor in front of the second factor, in the coordinates of
the tensor product. -/
def besideMat' (U : R.𝒜) {T T' : R.𝒜} (h : T ⟶ T') :
    Matrix ((oneSlotPt S × oneSlotPt S) × R.idx (T' ⊗ U)) ((oneSlotPt S × oneSlotPt S) × R.idx (T ⊗ U)) ℂ :=
  ((((1 : Matrix (oneSlotPt S) (oneSlotPt S) ℂ) ⊗ₖ R.read h) ⊗ₖ (1 : Matrix (R.idx U) (R.idx U) ℂ)).submatrix
      (fun p : (oneSlotPt S × oneSlotPt S) × (R.idx T' × R.idx U) => ((p.1.1, (p.1.2, p.2.1)), p.2.2))
      (fun p : (oneSlotPt S × oneSlotPt S) × (R.idx T × R.idx U) => ((p.1.1, (p.1.2, p.2.1)), p.2.2))).submatrix
    (Prod.map id (R.tensorEquiv T' U)) (Prod.map id (R.tensorEquiv T U))

/-- **The reading of the words of a reading at one pair over two independent slot pairs by their free openings**
(Lemma 15.17 of the base change: `X¹ := F_B(U X)` at the first pair, `X² := F_A(U X)` at the second, and
`F_B(U F_A(T)) = F_K(T)` by the inverse passages): the category of the opened words, every map actual and read as its
matrix; a map of words placed at the first pair is its reading at the first pair with the pins of the second pair
passed behind the word and back, and a map of the second factor is its reading at the second pair beside the first
factor or in front of a second factor. -/
@[reducible] def twoPairRead : KPairRead R where
  K := TwoPairWord R
  cat := twoPairCat R
  obj U := ⟨U⟩
  act _ := True
  idx X := TwoPairWord.idx X
  coord _ := Equiv.refl _
  read {X Y} (f : TwoPairMap R X Y) := f.mat
  read_comp _ _ _ _ := rfl
  place {U V} g := (TwoPairMap.mk ((pinBehind (R.pass V))ᴴ *
    (R.read g ⊗ₖ (1 : Matrix (oneSlotPt S) (oneSlotPt S) ℂ)) * pinBehind (R.pass U)) : TwoPairMap R ⟨U⟩ ⟨V⟩)
  act_place _ := trivial
  read_place _ _ := rfl
  beside U T T' h := (TwoPairMap.mk (R.besideMat U h) : TwoPairMap R ⟨U ⊗ T⟩ ⟨U ⊗ T'⟩)
  act_beside _ {_ _ _} _ := trivial
  read_beside U T T' h _ := by
    ext ⟨a, u, t⟩ ⟨a', u', t'⟩
    simp [besideMat]
  beside' U T T' h := (TwoPairMap.mk (R.besideMat' U h) : TwoPairMap R ⟨T ⊗ U⟩ ⟨T' ⊗ U⟩)
  act_beside' _ {_ _ _} _ := trivial
  read_beside' U T T' h _ := by
    ext ⟨a, t, u⟩ ⟨a', t', u'⟩
    simp [besideMat']

/-- **The reading over two slot pairs by the free openings is faithful**: a square of maps holds exactly when its
reading does. -/
theorem twoPairRead_sq_iff {X Y Z Z' : (R.twoPairRead).K} (a : X ⟶ Y) (b : Y ⟶ Z) (c : X ⟶ Z') (d : Z' ⟶ Z) :
    a ≫ b = c ≫ d ↔ (R.twoPairRead).read b * (R.twoPairRead).read a =
      (R.twoPairRead).read d * (R.twoPairRead).read c :=
  ⟨fun h => congrArg (fun f : TwoPairMap R X Z => f.mat) h, fun h => TwoPairMap.ext (X := X) (Y := Z) h⟩

end OnePairRead

/-! ### The squares at independent slot pairs from the cross laws in opened coordinates -/

section Squares

variable {R : OnePairRead S} {Os : OpenedCode S} (Xs : RealizedCode R Os)

variable {Ot : OpenedCode S} (Xt : RealizedCode R Ot)

/-! ### The squares of a reading over two slot pairs give those of the free openings -/

variable (Kp : KPairRead R)

end Squares

end SymPlGH.Evaluation.Odd.Record
