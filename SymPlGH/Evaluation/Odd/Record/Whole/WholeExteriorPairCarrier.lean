module

public import SymPlGH.Evaluation.Odd.Record.Whole.WholeExteriorPairCuts
public import SymPlGH.Evaluation.Odd.Record.Whole.WholeExteriorCut
public import SymPlGH.Evaluation.Odd.Record.LetterAtoms
public import SymPlGH.Evaluation.Odd.Record.Whole.Notation

@[expose] public section

attribute [local simp] Function.swap

/-!
# The pair actions at a position through a carrier of the position

Lemma 15.17 (the actions of
`C` on `S^v` and `S` by composition), Lemma 15.17 (the copies of the unit indexed by the positions).

A family `κ` of endomorphisms of the objects of a monoidal category is a central cut when it is natural, idempotent and
on a tensor product the cut of either factor (`CentralCutFamily`). At a central cut, a carrier of a pair word is an
algebra acting on the left of the word and an algebra acting on its right (`PairCarrier`), with the module laws and
the commutation of the two actions after the cut (`PairCarrier.LawsAt`). A host acting on the left and on the right of
the pair word reads into the carrier when, after the cut, its two actions are the actions of the carrier through two
maps of the host into the two algebras, multiplicative for the two products of the host, carrying the two units of the
host to those of the algebras and absorbing the two cuts of the host (`PairCarrier.Reads`); a projection of the pair
word is a carrier map when it commutes with the two actions of the carrier after the cut
(`PairCarrier.ReaderMap`). The actions of the host then satisfy their module laws, absorb the cuts, act by the units as
the identity, commute, and commute with the projection, all after the cut (`PairCarrier.Reads.mul_left` and its
companions).

On the opened words the action of the central unit of a central idempotent passing every letter is a central cut
(`RecordDatum.centralCutFamily_wordCentral`). For central idempotents `z_c` passing the letters and summing to the
unit, carriers at every position read by the actions on the pair words give their laws
(`RecordDatum.RecordVacua.ExteriorActions.PairLaws.of_carriers`, through `PairLaws.of_cuts`).
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory

section Generic

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- **A central cut of a monoidal category**: a natural idempotent family of endomorphisms of the objects, on a tensor
product the cut of the left factor and the cut of the right factor. -/
structure CentralCutFamily (κ : ∀ Y : C, Y ⟶ Y) : Prop where
  natural : ∀ {Y Z : C} (f : Y ⟶ Z), κ Y ≫ f = f ≫ κ Z
  idem : ∀ Y, κ Y ≫ κ Y = κ Y
  tensor_left : ∀ Y Z, κ (Y ⊗ Z) = κ Y ▷ Z
  tensor_right : ∀ Y Z, κ (Y ⊗ Z) = Y ◁ κ Z

namespace CentralCutFamily

variable {κ : ∀ Y : C, Y ⟶ Y} (hκ : CentralCutFamily κ)
include hκ

/-- An equation after the cut holds after the cut of any map into its source, followed by any map. -/
theorem pre {Y Z W V : C} {f g : Z ⟶ W} (h : κ Z ≫ f = κ Z ≫ g) (A : Y ⟶ Z) (B : W ⟶ V) :
    κ Y ≫ A ≫ f ≫ B = κ Y ≫ A ≫ g ≫ B :=
  calc κ Y ≫ A ≫ f ≫ B = A ≫ (κ Z ≫ f) ≫ B := by
        rw [← Category.assoc (κ Y) A, hκ.natural A]; simp only [Category.assoc]
    _ = A ≫ (κ Z ≫ g) ≫ B := by rw [h]
    _ = κ Y ≫ A ≫ g ≫ B := by rw [← Category.assoc (κ Y) A, hκ.natural A]; simp only [Category.assoc]

/-- An equation after the cut holds after the cut of any map into its source. -/
theorem pre' {Y Z W : C} {f g : Z ⟶ W} (h : κ Z ≫ f = κ Z ≫ g) (A : Y ⟶ Z) :
    κ Y ≫ A ≫ f = κ Y ≫ A ≫ g := by
  simpa only [Category.comp_id] using hκ.pre h A (𝟙 W)

/-- An equation after the cut holds after the cut on the right of a left whiskering, followed by any map. -/
theorem whiskerLeft {T Z W V : C} {f g : Z ⟶ W} (h : κ Z ≫ f = κ Z ≫ g) (B : T ⊗ W ⟶ V) :
    κ (T ⊗ Z) ≫ (T ◁ f) ≫ B = κ (T ⊗ Z) ≫ (T ◁ g) ≫ B := by
  rw [hκ.tensor_right T Z, ← Category.assoc, ← Category.assoc, ← MonoidalCategory.whiskerLeft_comp, h,
    MonoidalCategory.whiskerLeft_comp]

/-- An equation after the cut holds after the cut on the left of a right whiskering, followed by any map. -/
theorem whiskerRight {T Z W V : C} {f g : Z ⟶ W} (h : κ Z ≫ f = κ Z ≫ g) (B : W ⊗ T ⟶ V) :
    κ (Z ⊗ T) ≫ (f ▷ T) ≫ B = κ (Z ⊗ T) ≫ (g ▷ T) ≫ B := by
  rw [hκ.tensor_left Z T, ← Category.assoc, ← Category.assoc, ← MonoidalCategory.comp_whiskerRight, h,
    MonoidalCategory.comp_whiskerRight]

/-- An equation after the cut holds, left whiskered, after the cut of any map into its source. -/
theorem pre_w {Y T Z W V : C} {f g : Z ⟶ W} (h : κ Z ≫ f = κ Z ≫ g) (A : Y ⟶ T ⊗ Z) (B : T ⊗ W ⟶ V) :
    κ Y ≫ A ≫ (T ◁ f) ≫ B = κ Y ≫ A ≫ (T ◁ g) ≫ B :=
  calc κ Y ≫ A ≫ (T ◁ f) ≫ B = A ≫ κ (T ⊗ Z) ≫ (T ◁ f) ≫ B := by
        rw [← Category.assoc (κ Y) A, hκ.natural A, Category.assoc]
    _ = A ≫ κ (T ⊗ Z) ≫ (T ◁ g) ≫ B := by rw [hκ.whiskerLeft h B]
    _ = κ Y ≫ A ≫ (T ◁ g) ≫ B := by rw [← Category.assoc (κ Y) A, hκ.natural A, Category.assoc]

/-- An equation after the cut holds, right whiskered, after the cut of any map into its source. -/
theorem pre_wr {Y T Z W V : C} {f g : Z ⟶ W} (h : κ Z ≫ f = κ Z ≫ g) (A : Y ⟶ Z ⊗ T) (B : W ⊗ T ⟶ V) :
    κ Y ≫ A ≫ (f ▷ T) ≫ B = κ Y ≫ A ≫ (g ▷ T) ≫ B :=
  calc κ Y ≫ A ≫ (f ▷ T) ≫ B = A ≫ κ (Z ⊗ T) ≫ (f ▷ T) ≫ B := by
        rw [← Category.assoc (κ Y) A, hκ.natural A, Category.assoc]
    _ = A ≫ κ (Z ⊗ T) ≫ (g ▷ T) ≫ B := by rw [hκ.whiskerRight h B]
    _ = κ Y ≫ A ≫ (g ▷ T) ≫ B := by rw [← Category.assoc (κ Y) A, hκ.natural A, Category.assoc]

/-- **A projection acting as the identity on the range of a reader conjugated into a word** reads as the reader
after the cut: when `Φ ≫ Φd = 1`, the projection commutes with `Φd ≫ Θ ≫ Φ` and fixes it after the cut. -/
theorem read_of_piece {B Pw : C} (Φ : B ⟶ Pw) (Φd : Pw ⟶ B) (Θ : B ⟶ B) (Pj : Pw ⟶ Pw) (hphi : Φ ≫ Φd = 𝟙 B)
    (hcomm : κ Pw ≫ Pj ≫ (Φd ≫ Θ ≫ Φ) = κ Pw ≫ (Φd ≫ Θ ≫ Φ) ≫ Pj)
    (hu : κ Pw ≫ (Φd ≫ Θ ≫ Φ) ≫ Pj = κ Pw ≫ (Φd ≫ Θ ≫ Φ)) :
    κ B ≫ Φ ≫ Pj ≫ Φd ≫ Θ = κ B ≫ Θ :=
  calc κ B ≫ Φ ≫ Pj ≫ Φd ≫ Θ = κ B ≫ Φ ≫ Pj ≫ Φd ≫ Θ ≫ Φ ≫ Φd := by rw [hphi, Category.comp_id]
    _ = Φ ≫ (κ Pw ≫ Pj ≫ (Φd ≫ Θ ≫ Φ)) ≫ Φd := by
        rw [← Category.assoc (κ B), hκ.natural Φ]; simp only [Category.assoc]
    _ = Φ ≫ (κ Pw ≫ (Φd ≫ Θ ≫ Φ) ≫ Pj) ≫ Φd := by rw [hcomm]
    _ = Φ ≫ (κ Pw ≫ (Φd ≫ Θ ≫ Φ)) ≫ Φd := by
        rw [show κ Pw ≫ (Φd ≫ Θ ≫ Φ) ≫ Pj = κ Pw ≫ (Φd ≫ Θ ≫ Φ) from hu]
    _ = κ B ≫ Θ := by
        simp only [Category.assoc]
        rw [← Category.assoc Φ (κ Pw), ← hκ.natural Φ, Category.assoc, reassoc_of% hphi, hphi, Category.comp_id]

end CentralCutFamily

/-- **A carrier of a pair word**: an algebra (product and unit) acting on the left of the word and an algebra acting on
its right. -/
structure PairCarrier (P : C) where
  /-- The algebra acting on the left. -/
  BL : C
  /-- Its product. -/
  mL : BL ⊗ BL ⟶ BL
  /-- Its unit. -/
  uL : 𝟙_ C ⟶ BL
  /-- Its action on the left of the word. -/
  aL : BL ⊗ P ⟶ P
  /-- The algebra acting on the right. -/
  BR : C
  /-- Its product. -/
  mR : BR ⊗ BR ⟶ BR
  /-- Its unit. -/
  uR : 𝟙_ C ⟶ BR
  /-- Its action on the right of the word. -/
  aR : P ⊗ BR ⟶ P

namespace PairCarrier

variable {P : C} (K : PairCarrier P) (κ : ∀ Y : C, Y ⟶ Y)

/-- **The laws of a carrier after a cut**: the two module laws and the two actions commuting, each after the cut. -/
structure LawsAt : Prop where
  mul_aL : κ _ ≫ (K.mL ▷ P) ≫ K.aL = κ _ ≫ (α_ _ _ _).hom ≫ (K.BL ◁ K.aL) ≫ K.aL
  mul_aR : κ _ ≫ (P ◁ K.mR) ≫ K.aR = κ _ ≫ (α_ _ _ _).inv ≫ (K.aR ▷ K.BR) ≫ K.aR
  comm : κ _ ≫ (K.aL ▷ K.BR) ≫ K.aR = κ _ ≫ (α_ _ _ _).hom ≫ (K.BL ◁ K.aR) ≫ K.aL

variable {H : C} (ML : H ⊗ P ⟶ P) (MR : P ⊗ H ⟶ P) (mopL mopR : H ⊗ H ⟶ H) (uHL uHR : 𝟙_ C ⟶ H)
  (QL QR : H ⟶ H) (ρL : H ⟶ K.BL) (ρR : H ⟶ K.BR)

/-- **A host reads into a carrier after a cut** (Lemma 15.17): after the cut, the two actions of the host on the pair
word are the actions of the carrier through `ρL` and `ρR`; these are multiplicative for the two products of the host,
carry the two units of the host to the units of the algebras and absorb the two cuts of the host. -/
structure Reads : Prop where
  fac_left : κ _ ≫ ML = κ _ ≫ (ρL ▷ P) ≫ K.aL
  fac_right : κ _ ≫ MR = κ _ ≫ (P ◁ ρR) ≫ K.aR
  mul_left : κ _ ≫ mopL ≫ ρL = κ _ ≫ (ρL ⊗ₘ ρL) ≫ K.mL
  mul_right : κ _ ≫ mopR ≫ ρR = κ _ ≫ (ρR ⊗ₘ ρR) ≫ K.mR
  unit_left : κ _ ≫ uHL ≫ ρL = κ _ ≫ K.uL
  unit_right : κ _ ≫ uHR ≫ ρR = κ _ ≫ K.uR
  cut_left : κ H ≫ QL ≫ ρL = κ H ≫ ρL
  cut_right : κ H ≫ QR ≫ ρR = κ H ≫ ρR

/-- **A projection of the pair word is a carrier map after a cut** (Lemma 15.17): it commutes with both actions of the
carrier, and on its range, the selected piece, the two units act as the identity. -/
structure ReaderMap (Pc : P ⟶ P) : Prop where
  left : κ _ ≫ (K.BL ◁ Pc) ≫ K.aL = κ _ ≫ K.aL ≫ Pc
  right : κ _ ≫ (Pc ▷ K.BR) ≫ K.aR = κ _ ≫ K.aR ≫ Pc
  unit_left : κ P ≫ Pc ≫ (λ_ P).inv ≫ (K.uL ▷ P) ≫ K.aL = κ P ≫ Pc
  unit_right : κ P ≫ Pc ≫ (ρ_ P).inv ≫ (P ◁ K.uR) ≫ K.aR = κ P ≫ Pc

variable {K κ ML MR mopL mopR uHL uHR QL QR ρL ρR} (hκ : CentralCutFamily κ) (hK : K.LawsAt κ)
  (hr : K.Reads κ ML MR mopL mopR uHL uHR QL QR ρL ρR)
include hκ hK hr

/-- **The left action of the host is a module after the cut.** -/
theorem Reads.mul_left' : κ _ ≫ (mopL ▷ P) ≫ ML = κ _ ≫ (α_ _ _ _).hom ≫ (H ◁ ML) ≫ ML :=
  calc κ _ ≫ (mopL ▷ P) ≫ ML = κ _ ≫ (mopL ▷ P) ≫ (ρL ▷ P) ≫ K.aL := hκ.pre' hr.fac_left _
    _ = ((κ (H ⊗ H) ≫ mopL ≫ ρL) ▷ P) ≫ K.aL := by
        rw [hκ.tensor_left (H ⊗ H) P]; simp only [MonoidalCategory.comp_whiskerRight, Category.assoc]
    _ = ((κ (H ⊗ H) ≫ (ρL ⊗ₘ ρL) ≫ K.mL) ▷ P) ≫ K.aL := by rw [hr.mul_left]
    _ = κ _ ≫ ((ρL ⊗ₘ ρL) ▷ P) ≫ (K.mL ▷ P) ≫ K.aL := by
        rw [hκ.tensor_left (H ⊗ H) P]; simp only [MonoidalCategory.comp_whiskerRight, Category.assoc]
    _ = κ _ ≫ ((ρL ⊗ₘ ρL) ▷ P) ≫ (α_ _ _ _).hom ≫ (K.BL ◁ K.aL) ≫ K.aL := hκ.pre' hK.mul_aL _
    _ = κ _ ≫ (α_ _ _ _).hom ≫ (H ◁ ((ρL ▷ P) ≫ K.aL)) ≫ (ρL ▷ P) ≫ K.aL := by
        congr 1
        have e1 : (H ◁ ((ρL ▷ P) ≫ K.aL)) ≫ (ρL ▷ P) = (ρL ▷ (H ⊗ P)) ≫ (K.BL ◁ ((ρL ▷ P) ≫ K.aL)) :=
          MonoidalCategory.whisker_exchange _ _
        rw [reassoc_of% e1, MonoidalCategory.tensorHom_def]
        monoidal
    _ = κ _ ≫ (α_ _ _ _).hom ≫ (H ◁ ML) ≫ (ρL ▷ P) ≫ K.aL := (hκ.pre_w hr.fac_left _ _).symm
    _ = κ _ ≫ (α_ _ _ _).hom ≫ (H ◁ ML) ≫ ML := by
        simpa only [Category.assoc] using (hκ.pre' hr.fac_left ((α_ _ _ _).hom ≫ (H ◁ ML))).symm

/-- **The right action of the host is a module after the cut.** -/
theorem Reads.mul_right' : κ _ ≫ (P ◁ mopR) ≫ MR = κ _ ≫ (α_ _ _ _).inv ≫ (MR ▷ H) ≫ MR :=
  calc κ _ ≫ (P ◁ mopR) ≫ MR = κ _ ≫ (P ◁ mopR) ≫ (P ◁ ρR) ≫ K.aR := hκ.pre' hr.fac_right _
    _ = (P ◁ (κ (H ⊗ H) ≫ mopR ≫ ρR)) ≫ K.aR := by
        rw [hκ.tensor_right P (H ⊗ H)]; simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
    _ = (P ◁ (κ (H ⊗ H) ≫ (ρR ⊗ₘ ρR) ≫ K.mR)) ≫ K.aR := by rw [hr.mul_right]
    _ = κ _ ≫ (P ◁ (ρR ⊗ₘ ρR)) ≫ (P ◁ K.mR) ≫ K.aR := by
        rw [hκ.tensor_right P (H ⊗ H)]; simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
    _ = κ _ ≫ (P ◁ (ρR ⊗ₘ ρR)) ≫ (α_ _ _ _).inv ≫ (K.aR ▷ K.BR) ≫ K.aR := hκ.pre' hK.mul_aR _
    _ = κ _ ≫ (α_ _ _ _).inv ≫ (((P ◁ ρR) ≫ K.aR) ▷ H) ≫ (P ◁ ρR) ≫ K.aR := by
        congr 1
        have e1 : (((P ◁ ρR) ≫ K.aR) ▷ H) ≫ (P ◁ ρR) = ((P ⊗ H) ◁ ρR) ≫ (((P ◁ ρR) ≫ K.aR) ▷ K.BR) :=
          (MonoidalCategory.whisker_exchange _ _).symm
        rw [reassoc_of% e1, MonoidalCategory.tensorHom_def']
        monoidal
    _ = κ _ ≫ (α_ _ _ _).inv ≫ (MR ▷ H) ≫ (P ◁ ρR) ≫ K.aR := (hκ.pre_wr hr.fac_right _ _).symm
    _ = κ _ ≫ (α_ _ _ _).inv ≫ (MR ▷ H) ≫ MR := by
        simpa only [Category.assoc] using (hκ.pre' hr.fac_right ((α_ _ _ _).inv ≫ (MR ▷ H))).symm

omit hK in
/-- **The left action of the host absorbs its cut after the cut.** -/
theorem Reads.cut_left' : κ _ ≫ (QL ▷ P) ≫ ML = κ _ ≫ ML :=
  calc κ _ ≫ (QL ▷ P) ≫ ML = κ _ ≫ (QL ▷ P) ≫ (ρL ▷ P) ≫ K.aL := hκ.pre' hr.fac_left _
    _ = ((κ H ≫ QL ≫ ρL) ▷ P) ≫ K.aL := by
        rw [hκ.tensor_left H P]; simp only [MonoidalCategory.comp_whiskerRight, Category.assoc]
    _ = ((κ H ≫ ρL) ▷ P) ≫ K.aL := by rw [hr.cut_left]
    _ = κ _ ≫ (ρL ▷ P) ≫ K.aL := by
        rw [hκ.tensor_left H P]; simp only [MonoidalCategory.comp_whiskerRight, Category.assoc]
    _ = κ _ ≫ ML := hr.fac_left.symm

omit hK in
/-- **The right action of the host absorbs its cut after the cut.** -/
theorem Reads.cut_right' : κ _ ≫ (P ◁ QR) ≫ MR = κ _ ≫ MR :=
  calc κ _ ≫ (P ◁ QR) ≫ MR = κ _ ≫ (P ◁ QR) ≫ (P ◁ ρR) ≫ K.aR := hκ.pre' hr.fac_right _
    _ = (P ◁ (κ H ≫ QR ≫ ρR)) ≫ K.aR := by
        rw [hκ.tensor_right P H]; simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
    _ = (P ◁ (κ H ≫ ρR)) ≫ K.aR := by rw [hr.cut_right]
    _ = κ _ ≫ (P ◁ ρR) ≫ K.aR := by
        rw [hκ.tensor_right P H]; simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
    _ = κ _ ≫ MR := hr.fac_right.symm

omit hK in
/-- The unit of the host acts on the left as the unit of the carrier after the cut. -/
theorem Reads.unit_left_eq : κ P ≫ (λ_ P).inv ≫ (uHL ▷ P) ≫ ML = κ P ≫ (λ_ P).inv ≫ (K.uL ▷ P) ≫ K.aL :=
  calc κ P ≫ (λ_ P).inv ≫ (uHL ▷ P) ≫ ML = (λ_ P).inv ≫ κ _ ≫ (uHL ▷ P) ≫ ML := by
        rw [← Category.assoc (κ P), hκ.natural (λ_ P).inv, Category.assoc]
    _ = (λ_ P).inv ≫ κ _ ≫ (uHL ▷ P) ≫ (ρL ▷ P) ≫ K.aL := by rw [hκ.pre' hr.fac_left]
    _ = (λ_ P).inv ≫ ((κ (𝟙_ C) ≫ uHL ≫ ρL) ▷ P) ≫ K.aL := by
        rw [hκ.tensor_left (𝟙_ C) P]; simp only [MonoidalCategory.comp_whiskerRight, Category.assoc]
    _ = (λ_ P).inv ≫ ((κ (𝟙_ C) ≫ K.uL) ▷ P) ≫ K.aL := by rw [hr.unit_left]
    _ = (λ_ P).inv ≫ κ _ ≫ (K.uL ▷ P) ≫ K.aL := by
        rw [hκ.tensor_left (𝟙_ C) P]; simp only [MonoidalCategory.comp_whiskerRight, Category.assoc]
    _ = κ P ≫ (λ_ P).inv ≫ (K.uL ▷ P) ≫ K.aL := by rw [← Category.assoc, ← hκ.natural (λ_ P).inv, Category.assoc]

omit hK in
/-- The unit of the host acts on the right as the unit of the carrier after the cut. -/
theorem Reads.unit_right_eq : κ P ≫ (ρ_ P).inv ≫ (P ◁ uHR) ≫ MR = κ P ≫ (ρ_ P).inv ≫ (P ◁ K.uR) ≫ K.aR :=
  calc κ P ≫ (ρ_ P).inv ≫ (P ◁ uHR) ≫ MR = (ρ_ P).inv ≫ κ _ ≫ (P ◁ uHR) ≫ MR := by
        rw [← Category.assoc (κ P), hκ.natural (ρ_ P).inv, Category.assoc]
    _ = (ρ_ P).inv ≫ κ _ ≫ (P ◁ uHR) ≫ (P ◁ ρR) ≫ K.aR := by rw [hκ.pre' hr.fac_right]
    _ = (ρ_ P).inv ≫ (P ◁ (κ (𝟙_ C) ≫ uHR ≫ ρR)) ≫ K.aR := by
        rw [hκ.tensor_right P (𝟙_ C)]; simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
    _ = (ρ_ P).inv ≫ (P ◁ (κ (𝟙_ C) ≫ K.uR)) ≫ K.aR := by rw [hr.unit_right]
    _ = (ρ_ P).inv ≫ κ _ ≫ (P ◁ K.uR) ≫ K.aR := by
        rw [hκ.tensor_right P (𝟙_ C)]; simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
    _ = κ P ≫ (ρ_ P).inv ≫ (P ◁ K.uR) ≫ K.aR := by rw [← Category.assoc, ← hκ.natural (ρ_ P).inv, Category.assoc]

omit hK in
/-- **On the range of a carrier map, the unit of the host acts on the left as the identity after the cut**
(Lemma 15.17: the unit of the block acts as the identity on its selected piece). -/
theorem Reads.unit_left' {Pc : P ⟶ P} (hpc : K.ReaderMap κ Pc) :
    κ P ≫ Pc ≫ (λ_ P).inv ≫ (uHL ▷ P) ≫ ML = κ P ≫ Pc := by
  rw [← Category.assoc, hκ.natural Pc, Category.assoc, hr.unit_left_eq hκ, ← Category.assoc, ← hκ.natural Pc,
    Category.assoc, hpc.unit_left]

omit hK in
/-- **On the range of a carrier map, the unit of the host acts on the right as the identity after the cut.** -/
theorem Reads.unit_right' {Pc : P ⟶ P} (hpc : K.ReaderMap κ Pc) :
    κ P ≫ Pc ≫ (ρ_ P).inv ≫ (P ◁ uHR) ≫ MR = κ P ≫ Pc := by
  rw [← Category.assoc, hκ.natural Pc, Category.assoc, hr.unit_right_eq hκ, ← Category.assoc, ← hκ.natural Pc,
    Category.assoc, hpc.unit_right]

/-- **The two actions of the host commute after the cut.** -/
theorem Reads.comm' : κ _ ≫ (ML ▷ H) ≫ MR = κ _ ≫ (α_ _ _ _).hom ≫ (H ◁ MR) ≫ ML :=
  calc κ _ ≫ (ML ▷ H) ≫ MR = κ _ ≫ (ML ▷ H) ≫ (P ◁ ρR) ≫ K.aR := hκ.pre' hr.fac_right _
    _ = κ _ ≫ (((ρL ▷ P) ≫ K.aL) ▷ H) ≫ (P ◁ ρR) ≫ K.aR := hκ.whiskerRight hr.fac_left _
    _ = κ _ ≫ (((ρL ▷ P) ▷ H) ≫ ((K.BL ⊗ P) ◁ ρR)) ≫ (K.aL ▷ K.BR) ≫ K.aR := by
        have e1 : (K.aL ▷ H) ≫ (P ◁ ρR) = ((K.BL ⊗ P) ◁ ρR) ≫ (K.aL ▷ K.BR) :=
          (MonoidalCategory.whisker_exchange _ _).symm
        rw [MonoidalCategory.comp_whiskerRight, Category.assoc, reassoc_of% e1]
        simp only [Category.assoc]
    _ = κ _ ≫ (((ρL ▷ P) ▷ H) ≫ ((K.BL ⊗ P) ◁ ρR)) ≫ (α_ _ _ _).hom ≫ (K.BL ◁ K.aR) ≫ K.aL :=
        hκ.pre' hK.comm _
    _ = κ _ ≫ (α_ _ _ _).hom ≫ (H ◁ ((P ◁ ρR) ≫ K.aR)) ≫ (ρL ▷ P) ≫ K.aL := by
        congr 1
        have e1 : (H ◁ ((P ◁ ρR) ≫ K.aR)) ≫ (ρL ▷ P) = (ρL ▷ (P ⊗ H)) ≫ (K.BL ◁ ((P ◁ ρR) ≫ K.aR)) :=
          MonoidalCategory.whisker_exchange _ _
        rw [reassoc_of% e1]
        monoidal
    _ = κ _ ≫ (α_ _ _ _).hom ≫ (H ◁ MR) ≫ (ρL ▷ P) ≫ K.aL := (hκ.pre_w hr.fac_right _ _).symm
    _ = κ _ ≫ (α_ _ _ _).hom ≫ (H ◁ MR) ≫ ML := by
        simpa only [Category.assoc] using (hκ.pre' hr.fac_left ((α_ _ _ _).hom ≫ (H ◁ MR))).symm

omit hK in
/-- **A carrier map commutes with the left action of the host after the cut.** -/
theorem Reads.reader_left {Pc : P ⟶ P} (hp : K.ReaderMap κ Pc) :
    κ _ ≫ (H ◁ Pc) ≫ ML = κ _ ≫ ML ≫ Pc :=
  calc κ _ ≫ (H ◁ Pc) ≫ ML = κ _ ≫ (H ◁ Pc) ≫ (ρL ▷ P) ≫ K.aL := hκ.pre' hr.fac_left _
    _ = κ _ ≫ (ρL ▷ P) ≫ (K.BL ◁ Pc) ≫ K.aL := by rw [MonoidalCategory.whisker_exchange_assoc]
    _ = κ _ ≫ (ρL ▷ P) ≫ K.aL ≫ Pc := hκ.pre' hp.left _
    _ = κ _ ≫ ML ≫ Pc := by simpa only [Category.assoc] using congrArg (· ≫ Pc) hr.fac_left.symm

omit hK in
/-- **A carrier map commutes with the right action of the host after the cut.** -/
theorem Reads.reader_right {Pc : P ⟶ P} (hp : K.ReaderMap κ Pc) :
    κ _ ≫ (Pc ▷ H) ≫ MR = κ _ ≫ MR ≫ Pc :=
  calc κ _ ≫ (Pc ▷ H) ≫ MR = κ _ ≫ (Pc ▷ H) ≫ (P ◁ ρR) ≫ K.aR := hκ.pre' hr.fac_right _
    _ = κ _ ≫ (P ◁ ρR) ≫ (Pc ▷ K.BR) ≫ K.aR := by rw [← MonoidalCategory.whisker_exchange_assoc]
    _ = κ _ ≫ (P ◁ ρR) ≫ K.aR ≫ Pc := hκ.pre' hp.right _
    _ = κ _ ≫ MR ≫ Pc := by simpa only [Category.assoc] using congrArg (· ≫ Pc) hr.fac_right.symm

end PairCarrier

end Generic

namespace RecordDatum

open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {z : R.Reg → L.K}

/-- **A central element passing every letter acts equally on both sides of every opened word.** -/
theorem unitLeft_eq_unitRight_of_letterCentral (hz : R.LetterCentral laws z) (Y : WordCat laws) :
    Chains.unitLeft (wordCentral laws hz.1) Y = Chains.unitRight (wordCentral laws hz.1) Y := by
  have h := congrArg (wordRd laws) (ocut_eq_rcut_of_letterCentral hz (oid laws Y.word) (obimod_oid laws Y.word))
  rw [wordRd_ocut laws hz.1 (obimod_oid laws _), wordRd_rcut hz.1 (obimod_oid laws _), wordRd_oid,
    Category.comp_id, Category.id_comp] at h
  exact h

/-- **The action of the central unit of a central idempotent passing every letter is a central cut of the opened
words.** -/
theorem centralCutFamily_wordCentral (hz : R.LetterCentral laws z) (hzz : R.prod z z = z) :
    CentralCutFamily (fun Y : WordCat laws => Chains.unitLeft (wordCentral laws hz.1) Y) where
  natural f := Chains.unitLeft_natural _ f
  idem := RecordVacua.unitLeft_wordCentral_idem hz.1 hzz
  tensor_left := RecordVacua.unitLeft_tensor_word _
  tensor_right Y Z := by
    rw [RecordVacua.whiskerLeft_unitLeft_word, ← unitLeft_eq_unitRight_of_letterCentral hz,
      RecordVacua.unitLeft_tensor_word]

namespace RecordVacua

namespace ExteriorActions

variable {X : RecordVacua laws} {p : ℕ} {base : Fin p → Fin R.letters} {rd : R.PieceReaders base}
  {ty : Fin p → X.WT} {x y : Fin p → Fin R.letters} {φ : ∀ a, R.OMap [base a] [x a, y a]}
  {μL : ∀ a, R.OMap (X.host (ty a).1 ++ [x a, y a]) [x a, y a]}
  {μR : ∀ a, R.OMap ([x a, y a] ++ X.host (ty a).1) [x a, y a]}
  {ι : Type} [Fintype ι] {z : ι → R.Reg → L.K}

open scoped Notation.Ho Notation.Po Notation.bo_Φ_etc Notation.Θ_ML_etc Notation.Pc Notation.Wc Notation.κf_whole

end ExteriorActions

end RecordVacua

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
