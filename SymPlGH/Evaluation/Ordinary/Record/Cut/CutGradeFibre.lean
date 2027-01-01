module

public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutCoreFibre

/-!
# Operators at the positions of a word in the regular fibre of a reading

See Lemma 17.27 and Lemma 17.16 (the regular weak fibre: morphisms act by postcomposition, the
tensor structure is the join).

In the regular fibre of a reading over pointed labels the fibre of a tensor product of two morphisms, read through the
tensor comparisons, is the relative tensor product of their fibres joined by `J` (`fibreMor_tensorHom`). The reading of
the empty word is the unit (`wordZero`), that of a word of one letter the reading of the letter (`wordOne`), that of a
word of two letters the tensor product of the readings of its letters (`wordTwo`); through them the operator at a
position of the word (`shapeAt`) of a family of fibres of morphisms is the fibre of the morphism at that position
(`shapeAt_wordOne`, `shapeAt_wordTwo_fst`,
`shapeAt_wordTwo_snd`), and a sum of tags of a grade is the fibre of the sum of the morphisms (`tagGradeSum_fibreMor`).

At the cut the words of the coupons of the copy, the counit and the root are words of `A` (`cutSigIn_copy`, …). The
endomorphisms, the product and the unit of the strand read in the range of the letter of `A` are `strandConj`, `mulCut`
and `unitCut`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open CategoryTheory MonoidalCategory
open SymPlGH.Decision.Spaces Word SymPlGH.Evaluation.Ordinary SymPlGH.Evaluation.Symmetric
open Matrix
open scoped Matrix Kronecker

universe u v

section Fibre

variable {Q : Type u} [Category.{v} Q] [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q]
  [MonoidalPreadditive Q] [MonoidalLinear ℂ Q] [∀ X Y : Q, FiniteDimensional ℂ (X ⟶ Y)] {d : MonoidalDagger Q}
  {L : Type} {F : Alphabet L} (Rd : GeneratedReading d F) {Lab : Type} [Fintype Lab] [DecidableEq Lab]
  (Pl : PointedLabels d Lab) {line neutral evenSort : L → Prop} {reader : ∀ W : Word L, Set (Mat F.dim W W)}
  (Pp : PlainPalette (Rd.regularFibre Pl) line neutral evenSort reader)

/-- The fibre of a tensor product of two morphisms read through the comparisons, against the join. -/
theorem fibreMor_tensorHom_mul_J {X X' Y Y' : Word L} (f : Rd.w X ⟶ Rd.w X') (g : Rd.w Y ⟶ Rd.w Y') (a c : Lab) :
    @id (Matrix (Pp.fibre.Idx (.tensor X' Y') a c) (Pp.fibre.Idx (.tensor X Y) a c) ℂ)
        (Rd.fibreMor Pl ((Rd.e X Y).hom ≫ (f ⊗ₘ g) ≫ (Rd.e X' Y').inv) a c) * Pp.fibre.J X Y a c =
      Pp.fibre.J X' Y' a c *
        relKron Pp.fibre (fun a b => Rd.fibreMor Pl f a b) (fun a b => Rd.fibreMor Pl g a b) a c := by
  refine ext_of_mulVec_single fun ⟨b, (i, j)⟩ => ?_
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  have h1 := relKron_mulVec_single Pp.fibre (fun a b => Rd.fibreMor Pl f a b) (fun a b => Rd.fibreMor Pl g a b) b i j
  have h2 := relTensorVec_single Pp.fibre b i j
  exact (congrArg (fun v => Rd.fibreMor Pl ((Rd.e X Y).hom ≫ (f ⊗ₘ g) ≫ (Rd.e X' Y').inv) a c *ᵥ
    (Pp.fibre.J X Y a c *ᵥ v)) h2.symm).trans
    ((Rd.fibreJ_natural_mor Pl f g a c b _ _).trans (congrArg (fun v => Pp.fibre.J X' Y' a c *ᵥ v) h1.symm))

/-- **The fibre of a tensor product of two morphisms read through the comparisons is the relative tensor product of
their fibres, joined by `J`** (Lemma 17.16). -/
theorem fibreMor_tensorHom {X X' Y Y' : Word L} (f : Rd.w X ⟶ Rd.w X') (g : Rd.w Y ⟶ Rd.w Y') (a c : Lab) :
    @id (Matrix (Pp.fibre.Idx (.tensor X' Y') a c) (Pp.fibre.Idx (.tensor X Y) a c) ℂ)
        (Rd.fibreMor Pl ((Rd.e X Y).hom ≫ (f ⊗ₘ g) ≫ (Rd.e X' Y').inv) a c) =
      Pp.fibre.J X' Y' a c *
        relKron Pp.fibre (fun a b => Rd.fibreMor Pl f a b) (fun a b => Rd.fibreMor Pl g a b) a c *
          (Pp.fibre.J X Y a c)ᴴ := by
  have h := fibreMor_tensorHom_mul_J Rd Pl Pp f g a c
  rw [← h, Matrix.mul_assoc, (Pp.fibre.j_unitary X Y a c).2, Matrix.mul_one]

variable {n : ℕ} (σ : Fin n → L)

/-- **The reading of a word of one letter is the reading of the letter**, through the tensor and unit comparisons and
the right unitor. -/
def wordOne : ∀ (w : List (Fin n)) (x : Fin n), w = [x] → (Rd.w (ofList σ w) ≅ Rd.w (.letter (σ x)))
  | _, _, rfl => Rd.e _ _ ≪≫ whiskerLeftIso _ Rd.e₀ ≪≫ ρ_ _

/-- **The reading of a word of two letters is the tensor product of the readings of the letters.** -/
def wordTwo : ∀ (w : List (Fin n)) (x y : Fin n), w = [x, y] →
    (Rd.w (ofList σ w) ≅ Rd.w (.letter (σ x)) ⊗ Rd.w (.letter (σ y)))
  | _, _, y, rfl => Rd.e _ _ ≪≫ whiskerLeftIso _ (wordOne Rd σ [y] y rfl)

/-- **The reading of the empty word is the unit**, through the unit comparison. -/
def wordZero : ∀ w : List (Fin n), w = [] → (Rd.w (ofList σ w) ≅ 𝟙_ Q)
  | _, rfl => Rd.e₀

/-- A morphism of a letter conjugated through the reading of its word of one letter is the morphism beside the
identity of the empty word. -/
theorem wordOne_conj (x : Fin n) (h : Rd.w (.letter (σ x)) ⟶ Rd.w (.letter (σ x))) :
    (wordOne Rd σ [x] x rfl).hom ≫ h ≫ (wordOne Rd σ [x] x rfl).inv =
      (Rd.e _ _).hom ≫ (h ⊗ₘ 𝟙 (Rd.w .empty)) ≫ (Rd.e _ _).inv := by
  simp only [wordOne, Iso.trans_hom, Iso.trans_inv, whiskerLeftIso_hom, whiskerLeftIso_inv, Category.assoc]
  congr 1
  rw [tensorHom_id, rightUnitor_inv_naturality_assoc, Iso.hom_inv_id_assoc, whisker_exchange_assoc,
    ← MonoidalCategory.whiskerLeft_comp_assoc, Iso.hom_inv_id, MonoidalCategory.whiskerLeft_id, Category.id_comp]

/-- **The operator at the position of a word of one letter of a family of fibres of morphisms is the fibre of the
morphism**, through the reading of the word. -/
theorem shapeAt_wordOne
    (H : ∀ x : Fin n, ∀ a b : Lab, Matrix (Pp.fibre.Idx (.letter (σ x)) a b) (Pp.fibre.Idx (.letter (σ x)) a b) ℂ)
    (w : List (Fin n)) (x : Fin n) (hw : w = [x]) (h : Rd.w (.letter (σ x)) ⟶ Rd.w (.letter (σ x)))
    (hH : ∀ a b, H x a b = Rd.fibreMor Pl h a b) (a c : Lab) :
    shapeAt Pp.fibre σ H w 0 a c = Rd.fibreMor Pl ((wordOne Rd σ w x hw).hom ≫ h ≫ (wordOne Rd σ w x hw).inv) a c := by
  subst hw
  have e1 : H x = fun a b => Rd.fibreMor Pl h a b := funext fun a => funext fun b => hH a b
  have e2 : (fun a b => (1 : Matrix (Pp.fibre.Idx (ofList σ []) a b) (Pp.fibre.Idx (ofList σ []) a b) ℂ)) =
      fun a b => Rd.fibreMor Pl (𝟙 (Rd.w (ofList σ []))) a b :=
    funext fun a => funext fun b => (Rd.fibreMor_id Pl _ a b).symm
  rw [wordOne_conj]
  refine Eq.trans ?_ (fibreMor_tensorHom Rd Pl Pp _ _ a c).symm
  simp only [shapeAt]
  rw [e1, e2]

/-- A morphism of the first letter conjugated through the reading of a word of two letters. -/
theorem wordTwo_conj_fst (x y : Fin n) (h : Rd.w (.letter (σ x)) ⟶ Rd.w (.letter (σ x))) :
    (wordTwo Rd σ [x, y] x y rfl).hom ≫ (h ⊗ₘ 𝟙 _) ≫ (wordTwo Rd σ [x, y] x y rfl).inv =
      (Rd.e _ _).hom ≫ (h ⊗ₘ 𝟙 (Rd.w (ofList σ [y]))) ≫ (Rd.e _ _).inv := by
  simp only [wordTwo, Iso.trans_hom, Iso.trans_inv, whiskerLeftIso_hom, whiskerLeftIso_inv, Category.assoc]
  congr 1
  rw [tensorHom_id, tensorHom_id, whisker_exchange_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc,
    Iso.hom_inv_id, MonoidalCategory.whiskerLeft_id, Category.id_comp]

/-- A morphism of the second letter conjugated through the reading of a word of two letters. -/
theorem wordTwo_conj_snd (x y : Fin n) (h : Rd.w (.letter (σ y)) ⟶ Rd.w (.letter (σ y))) :
    (wordTwo Rd σ [x, y] x y rfl).hom ≫ (𝟙 _ ⊗ₘ h) ≫ (wordTwo Rd σ [x, y] x y rfl).inv =
      (Rd.e _ _).hom ≫ (𝟙 _ ⊗ₘ ((wordOne Rd σ [y] y rfl).hom ≫ h ≫ (wordOne Rd σ [y] y rfl).inv)) ≫
        (Rd.e _ _).inv := by
  simp only [wordTwo, Iso.trans_hom, Iso.trans_inv, whiskerLeftIso_hom, whiskerLeftIso_inv, Category.assoc]
  congr 1
  rw [id_tensorHom, id_tensorHom, MonoidalCategory.whiskerLeft_comp_assoc, MonoidalCategory.whiskerLeft_comp_assoc]

/-- **The operator at the first position of a word of two letters of a family of fibres of morphisms is the fibre of
the morphism beside the identity**, through the reading of the word. -/
theorem shapeAt_wordTwo_fst
    (H : ∀ x : Fin n, ∀ a b : Lab, Matrix (Pp.fibre.Idx (.letter (σ x)) a b) (Pp.fibre.Idx (.letter (σ x)) a b) ℂ)
    (w : List (Fin n)) (x y : Fin n) (hw : w = [x, y]) (h : Rd.w (.letter (σ x)) ⟶ Rd.w (.letter (σ x)))
    (hH : ∀ a b, H x a b = Rd.fibreMor Pl h a b) (a c : Lab) :
    shapeAt Pp.fibre σ H w 0 a c =
      Rd.fibreMor Pl ((wordTwo Rd σ w x y hw).hom ≫ (h ⊗ₘ 𝟙 _) ≫ (wordTwo Rd σ w x y hw).inv) a c := by
  subst hw
  have e1 : H x = fun a b => Rd.fibreMor Pl h a b := funext fun a => funext fun b => hH a b
  have e2 : (fun a b => (1 : Matrix (Pp.fibre.Idx (ofList σ [y]) a b) (Pp.fibre.Idx (ofList σ [y]) a b) ℂ)) =
      fun a b => Rd.fibreMor Pl (𝟙 (Rd.w (ofList σ [y]))) a b :=
    funext fun a => funext fun b => (Rd.fibreMor_id Pl _ a b).symm
  rw [wordTwo_conj_fst]
  refine Eq.trans ?_ (fibreMor_tensorHom Rd Pl Pp _ _ a c).symm
  simp only [shapeAt]
  rw [e1, e2]

/-- **The operator at the second position of a word of two letters of a family of fibres of morphisms is the fibre of
the identity beside the morphism**, through the reading of the word. -/
theorem shapeAt_wordTwo_snd
    (H : ∀ x : Fin n, ∀ a b : Lab, Matrix (Pp.fibre.Idx (.letter (σ x)) a b) (Pp.fibre.Idx (.letter (σ x)) a b) ℂ)
    (w : List (Fin n)) (x y : Fin n) (hw : w = [x, y]) (h : Rd.w (.letter (σ y)) ⟶ Rd.w (.letter (σ y)))
    (hH : ∀ a b, H y a b = Rd.fibreMor Pl h a b) (a c : Lab) :
    shapeAt Pp.fibre σ H w 1 a c =
      Rd.fibreMor Pl ((wordTwo Rd σ w x y hw).hom ≫ (𝟙 _ ⊗ₘ h) ≫ (wordTwo Rd σ w x y hw).inv) a c := by
  subst hw
  have e1 : shapeAt Pp.fibre σ H [y] 0 = fun a b =>
      Rd.fibreMor Pl ((wordOne Rd σ [y] y rfl).hom ≫ h ≫ (wordOne Rd σ [y] y rfl).inv) a b :=
    funext fun a => funext fun b => shapeAt_wordOne Rd Pl Pp σ H [y] y rfl h hH a b
  have e2 : (fun a b => (1 : Matrix (Pp.fibre.Idx (.letter (σ x)) a b) (Pp.fibre.Idx (.letter (σ x)) a b) ℂ)) =
      fun a b => Rd.fibreMor Pl (𝟙 (Rd.w (.letter (σ x)))) a b :=
    funext fun a => funext fun b => (Rd.fibreMor_id Pl _ a b).symm
  rw [wordTwo_conj_snd]
  refine Eq.trans ?_ (fibreMor_tensorHom Rd Pl Pp _ _ a c).symm
  have e3 : shapeAt Pp.fibre σ H [x, y] 1 a c = Pp.fibre.J (.letter (σ x)) (ofList σ [y]) a c *
      relKron Pp.fibre (fun a b => (1 : Matrix (Pp.fibre.Idx (.letter (σ x)) a b) (Pp.fibre.Idx (.letter (σ x)) a b) ℂ))
        (shapeAt Pp.fibre σ H [y] 0) a c * (Pp.fibre.J (.letter (σ x)) (ofList σ [y]) a c)ᴴ := rfl
  rw [e3, e1, e2]

/-- **A sum of the tags of a grade is the fibre of the sum of the morphisms of the tags**, when every tag of the letter
is the fibre of a morphism. -/
theorem tagGradeSum_fibreMor {Gy : L → Type} [∀ y, Fintype (Gy y)] {G : Type} [DecidableEq G]
    (Tf : ∀ y, Gy y → ∀ a b, Matrix ((Rd.regularFibre Pl).Idx (.letter y) a b)
      ((Rd.regularFibre Pl).Idx (.letter y) a b) ℂ)
    (grOf : ∀ y, Gy y → G) (y : L) (t : Gy y → (Rd.w (.letter y) ⟶ Rd.w (.letter y)))
    (ht : ∀ g a b, Tf y g a b = Rd.fibreMor Pl (t g) a b) (h : G) (a b : Lab) :
    Ribbon.tagGradeSum Tf grOf y h a b =
      Rd.fibreMor Pl (∑ g ∈ Finset.univ.filter (fun g => grOf y g = h), t g) a b := by
  rw [Ribbon.tagGradeSum, Rd.fibreMor_sum]
  exact Finset.sum_congr rfl fun g _ => ht g a b

end Fibre

namespace Ribbon

open SymPlGH.Evaluation.Parity SymPlGH.Evaluation.Odd.Record LabelProp CodeLegs
open PlanarCounting.Statement SymPlGH.GHStatement
open SymPlGH.Evaluation.Ordinary.Palette (PLetter statePalette mulReadA unitReadA)
open SymPlGH.ComplexDagger SymPlGH.CompactOpening SymPlGH.IdempotentCompletion CategoryTheory.Idempotents

attribute [local instance] karoubiLinear IdempotentCompletion.monoidal
  CompactOpening.karoubi_monoidal_preadditive CompactOpening.karoubi_monoidal_linear

variable {q : ℕ} {P : Presentation q}
  {Lf : SymPlGH.Assembly.OrdinaryLift fun x y => P.field.complexEmbedding (Matrix.of P.interaction.table x y)}
  {hdiag : ∀ a, Lf.core a a = 1} {scale : Lf.scale = 1}
  {frt : SymPlGH.FiniteType.OrdinaryFRT (Matrix.of P.interaction.table)}
  {r₀ : ℕ} {hr₀ : Odd r₀} {hrh₀ : r₀ < Lf.period} {hW₀ : ∃ a, liftMoment Lf a r₀ ≠ 0} [NeZero Lf.period]

section Words

variable (T : PhysTagsC Lf hdiag scale frt hr₀ hrh₀ hW₀) {extra : Finset ℂ} (R : PhysRecordField P (physCover T extra))

/-- The input word of the copy is `A`. -/
theorem cutSigIn_copy : cutSigIn T R .copy = [(physRoles T R).letter .even] := by
  rw [cutSigIn, (physRoles T R).input_eq]
  rfl

/-- The output word of the copy is `A A`. -/
theorem cutSigOut_copy : cutSigOut T R .copy = [(physRoles T R).letter .even, (physRoles T R).letter .even] := by
  rw [cutSigOut, (physRoles T R).output_eq]
  rfl

/-- The input word of the counit is `A`. -/
theorem cutSigIn_counit : cutSigIn T R .counit = [(physRoles T R).letter .even] := by
  rw [cutSigIn, (physRoles T R).input_eq]
  rfl

/-- The output word of the counit is empty. -/
theorem cutSigOut_counit : cutSigOut T R .counit = [] := by
  rw [cutSigOut, (physRoles T R).output_eq]
  rfl

/-- The input word of the root is empty. -/
theorem cutSigIn_root : cutSigIn T R .root = [] := by
  rw [cutSigIn, (physRoles T R).input_eq]
  rfl

/-- The output word of the root is `A`. -/
theorem cutSigOut_root : cutSigOut T R .root = [(physRoles T R).letter .even] := by
  rw [cutSigOut, (physRoles T R).output_eq]
  rfl

end Words

section Strand

variable (pd : CutPalData Lf hdiag scale frt hr₀ hrh₀ hW₀)
  {Q : Type u} [Category.{v} Q] [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q]
  [MonoidalPreadditive Q] [MonoidalLinear ℂ Q] {d : MonoidalDagger Q}
  (R : GeneratedReading (DaggerKaroubi.monoidalDagger d)
    (statePalette (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀) (physWords Lf hdiag scale frt hr₀ hrh₀ hW₀)))

/-- The compiled letter of `A` read back through the numbering of the letters is `A`. -/
theorem cutL_even_eq : (compiledLetterIdx Lf.period).symm (compiledLetterIdx Lf.period .even) = .even :=
  Equiv.symm_apply_apply _ _

/-- **An endomorphism of the strand read in the range of a compiled letter equal to `A`**, through the inclusion of
the range and the projection onto it. -/
def strandConjAt (c : CompiledLetter Lf.period) (hc : c = .even)
    (f : R.w (.letter (some CompiledLetter.even)) ⟶ R.w (.letter (some CompiledLetter.even))) :
    (cutReadingB pd R).w (.letter (some c)) ⟶ (cutReadingB pd R).w (.letter (some c)) := by
  subst hc
  exact cutIncl pd R .even ≫ f ≫ cutOut pd R .even

/-- **The product of the strand read in the range of a compiled letter equal to `A`.** -/
def mulCutAt (c : CompiledLetter Lf.period) (hc : c = .even) :
    (cutReadingB pd R).w (.letter (some c)) ⊗ (cutReadingB pd R).w (.letter (some c)) ⟶
      (cutReadingB pd R).w (.letter (some c)) := by
  subst hc
  exact (cutIncl pd R .even ⊗ₘ cutIncl pd R .even) ≫ mulReadA _ _ R ≫ cutOut pd R .even

/-- **The unit of the strand read in the range of a compiled letter equal to `A`.** -/
def unitCutAt (c : CompiledLetter Lf.period) (hc : c = .even) :
    𝟙_ _ ⟶ (cutReadingB pd R).w (.letter (some c)) := by
  subst hc
  exact unitReadA _ _ R ≫ cutOut pd R .even

/-- **An endomorphism of the strand read in the range of the letter `cutL .even` of `A`.** -/
abbrev strandConj (f : R.w (.letter (some CompiledLetter.even)) ⟶ R.w (.letter (some CompiledLetter.even))) :
    (cutReadingB pd R).w (.letter (cutL .even)) ⟶ (cutReadingB pd R).w (.letter (cutL .even)) :=
  strandConjAt pd R _ cutL_even_eq f

/-- **The product of the strand read in the range of the letter `cutL .even` of `A` at the cut.** -/
abbrev mulCut : (cutReadingB pd R).w (.letter (cutL .even)) ⊗ (cutReadingB pd R).w (.letter (cutL .even)) ⟶
    (cutReadingB pd R).w (.letter (cutL .even)) :=
  mulCutAt pd R _ cutL_even_eq

/-- **The unit of the strand read in the range of the letter `cutL .even` of `A` at the cut.** -/
abbrev unitCut : 𝟙_ _ ⟶ (cutReadingB pd R).w (.letter (cutL .even)) :=
  unitCutAt pd R _ cutL_even_eq

end Strand

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
