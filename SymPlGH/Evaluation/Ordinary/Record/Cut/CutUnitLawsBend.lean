module

public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutUnitLawsCup
public import SymPlGH.Evaluation.Ordinary.Record.Strands.CupStandardKron
public import SymPlGH.Evaluation.Ordinary.Palette.StateRecordZCups
public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutGradeLaws

@[expose] public section

attribute [local simp] Function.swap

/-!
# The unit law of the pure bends at the cut

Lemma 17.27 (a pure cup has
entry `[J(a) = rev c]`), Lemma 17.7.

A cup state sliding a morphism of its first leg to one of its second reads, in the regular fibre of a reading, as the
slide of the components of the cup (`cupComp_slide`, through the vector of the cup and the block-diagonal Kronecker
products, `regRelKron_mulVec_cupVec`), and so as the slide of the blocks of the cup of a letter between the coordinates
of the dual letter and of the letter (`cupKB_slide`, through the identification of the one-letter word with its letter,
`oneWordIso`, `G_unitR_symm`). At the cut the cup state of `A` is the cup state of the strand and that of the typed `X`
or its dual the whole-pair cup (`Palette.pairCupR`), each followed by the projections of its legs onto their ranges
(`cutCupState_even`, `cutCupState_odd`); a slide of a cup state moves through such projections (`slide_conj`). The cup
of the strand slides the left (right) multiplications by matrix units on its first leg to the right (left)
multiplications on its second, and the whole-pair cup slides the left action on the dual to the right action through
the split, and the right action through the split on the dual to the left action (`cut_bend_even`, `cut_bend_odd`).
This gives the unit law of the pure bends at the cut, the field `hmBend` (`cutUnits_bend`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open CategoryTheory MonoidalCategory
open SymPlGH.Decision.Spaces Word SymPlGH.Evaluation.Ordinary SymPlGH.Evaluation.Symmetric
open Matrix OrderedCoordinateMatrix
open scoped Matrix Kronecker

universe u v

section CupSlide

variable {Q : Type u} [Category.{v} Q] [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q]
  [MonoidalPreadditive Q] [MonoidalLinear ℂ Q] [∀ X Y : Q, FiniteDimensional ℂ (X ⟶ Y)] {d : MonoidalDagger Q}
  {L : Type} {F : Alphabet L} (Rd : GeneratedReading d F) {Lab : Type} [Fintype Lab] [DecidableEq Lab]
  (Pl : PointedLabels d Lab)

/-- **A block-diagonal Kronecker product applied to the vector of a cup** is, at a middle label, the component of the
cup between the blocks of the two factors. -/
theorem regRelKron_mulVec_cupVec {X Y : Word L} (R : RegularFibre F Lab) (ω : F.homSpan .empty (.tensor X Y))
    (A : ∀ a b, Matrix (R.Idx X a b) (R.Idx X a b) ℂ) (B : ∀ a b, Matrix (R.Idx Y a b) (R.Idx Y a b) ℂ) (l m : Lab)
    (i : R.Idx X l m) (j : R.Idx Y m l) :
    (regRelKron R A B l l *ᵥ cupVec R ω l) ⟨m, (i, j)⟩ = (A l m * cupComp R ω l m * (B m l)ᵀ) i j := by
  rw [regRelKron, blockDiagonal'_mulVec_apply]
  simp only [mulVec, dotProduct, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.mul_apply, transpose_apply,
    cupComp_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j' _ => ?_
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun i' _ => by ring

/-- **A cup sliding a morphism of its first leg to one of its second reads as the slide of the fibres** (Lemma 17.27:
the cup carries the units of its first leg to the transposed units of its second): at the outer label `l` and the
middle label `m`, `F(u)_(l,m) C = C F(v)_(m,l)ᵀ` for the component `C` of the cup. -/
theorem cupComp_slide {X Y : Word L} (ω : F.homSpan .empty (.tensor X Y)) (u : Rd.w X ⟶ Rd.w X)
    (v : Rd.w Y ⟶ Rd.w Y)
    (h : (Rd.e₀.inv ≫ Rd.G ω ≫ (Rd.e X Y).hom) ≫ (u ▷ Rd.w Y) =
      (Rd.e₀.inv ≫ Rd.G ω ≫ (Rd.e X Y).hom) ≫ (Rd.w X ◁ v)) (l m : Lab) :
    @id (Matrix ((Rd.regularFibre Pl).Idx X l m) ((Rd.regularFibre Pl).Idx X l m) ℂ) (Rd.fibreMor Pl u l m) *
        cupComp (Rd.regularFibre Pl) ω l m =
      cupComp (Rd.regularFibre Pl) ω l m *
        (@id (Matrix ((Rd.regularFibre Pl).Idx Y m l) ((Rd.regularFibre Pl).Idx Y m l) ℂ) (Rd.fibreMor Pl v m l))ᵀ := by
  set R := Rd.regularFibre Pl with hR
  have h2 : Rd.G ω ≫ ((Rd.e X Y).hom ≫ (u ⊗ₘ 𝟙 (Rd.w Y)) ≫ (Rd.e X Y).inv) =
      Rd.G ω ≫ ((Rd.e X Y).hom ≫ (𝟙 (Rd.w X) ⊗ₘ v) ≫ (Rd.e X Y).inv) := by
    have := congrArg (fun k => Rd.e₀.hom ≫ k ≫ (Rd.e X Y).inv) h
    simpa only [tensorHom_id, id_tensorHom, Category.assoc, Iso.hom_inv_id_assoc] using this
  have hid : ∀ (Z : Word L), (fun a b => Rd.fibreMor Pl (𝟙 (Rd.w Z)) a b) = fun a b => 1 :=
    fun Z => funext fun a => funext fun b => Rd.fibreMor_id Pl Z a b
  have hT : ∀ (f : Rd.w X ⟶ Rd.w X) (g : Rd.w Y ⟶ Rd.w Y),
      @id (Matrix (R.Idx (.tensor X Y) l l) (R.Idx .empty l l) ℂ)
        (Rd.fibreMor Pl (Rd.G ω ≫ ((Rd.e X Y).hom ≫ (f ⊗ₘ g) ≫ (Rd.e X Y).inv)) l l) =
        R.J X Y l l * regRelKron R (fun a b => Rd.fibreMor Pl f a b) (fun a b => Rd.fibreMor Pl g a b) l l *
          (R.J X Y l l)ᴴ * R.map ω l l := by
    intro f g
    exact (GeneratedReading.fibreMor_comp Pl Rd _ _ l l).trans
      (congrArg (· * Rd.fibreMor Pl (Rd.G ω) l l) (fibreMor_tensorHom Rd Pl (barePlain R) f g l l))
  have hF := (hT u (𝟙 _)).symm.trans ((congrArg (fun k => @id (Matrix (R.Idx (.tensor X Y) l l) (R.Idx .empty l l) ℂ)
    (Rd.fibreMor Pl k l l)) h2).trans (hT (𝟙 _) v))
  rw [hid, hid] at hF
  have key : ∀ (K : Matrix (Σ b, R.Idx X l b × R.Idx Y b l) (Σ b, R.Idx X l b × R.Idx Y b l) ℂ),
      (R.J X Y l l)ᴴ *ᵥ ((R.J X Y l l * K * (R.J X Y l l)ᴴ * R.map ω l l) *ᵥ Pi.single (R.unitPt l) 1) =
        K *ᵥ cupVec R ω l := by
    intro K
    rw [← Matrix.mulVec_mulVec, map_mulVec_unitPt, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc,
      Matrix.mul_assoc, (R.j_unitary X Y l l).1, Matrix.mul_one, ← Matrix.mul_assoc, (R.j_unitary X Y l l).1,
      Matrix.one_mul]
  have hK := congrArg (fun M => (R.J X Y l l)ᴴ *ᵥ (M *ᵥ Pi.single (R.unitPt l) 1)) hF
  simp only [key] at hK
  ext i j
  have e := congrFun hK ⟨m, (i, j)⟩
  have e1 := regRelKron_mulVec_cupVec R ω (fun a b => Rd.fibreMor Pl u a b) (fun a b => 1) l m i j
  have e2 := regRelKron_mulVec_cupVec R ω (fun a b => 1) (fun a b => Rd.fibreMor Pl v a b) l m i j
  have e3 := e1.symm.trans (e.trans e2)
  simp only [Matrix.transpose_one, Matrix.mul_one, Matrix.one_mul] at e3
  exact e3

/-- **The reading of a word of one letter is the reading of the letter**, through the comparisons and the unitor. -/
abbrev oneWordIso (X : Word L) : Rd.w (.tensor X .empty) ≅ Rd.w X :=
  Rd.e X .empty ≪≫ whiskerLeftIso (Rd.w X) Rd.e₀ ≪≫ ρ_ (Rd.w X)

/-- The adjoint of the one-letter word isomorphism is its inverse. -/
theorem adjoint_oneWordIso_hom (X : Word L) : d.adjoint (oneWordIso Rd X).hom = (oneWordIso Rd X).inv := by
  simp only [oneWordIso, Iso.trans_hom, Iso.trans_inv, whiskerLeftIso_hom, whiskerLeftIso_inv, d.adjoint_comp,
    Rd.e_unitary, d.adjoint_whiskerLeft, Rd.e₀_unitary, d.adjoint_rightUnitor, Category.assoc]

/-- **The inverse right unitor of a word reads as the inverse identification of its one-letter word.** -/
theorem G_unitR_symm (X : Word L) :
    Rd.G ⟨(ofEquiv (Equiv.prodUnique (Word.Index F.dim X) Unit) : Mat F.dim (.tensor X .empty) X)ᴴ,
      F.adjoint_mem (F.read_mem (.unitR X) :
        (ofEquiv (Equiv.prodUnique (Word.Index F.dim X) Unit) : Mat F.dim (.tensor X .empty) X) ∈
          F.homSpan _ _)⟩ = (oneWordIso Rd X).inv := by
  have h := Rd.G_adjoint (⟨ofEquiv (Equiv.prodUnique (Word.Index F.dim X) Unit), F.read_mem (.unitR X)⟩ :
    F.homSpan (.tensor X .empty) X)
  rw [Rd.G_unitR] at h
  exact h.trans (adjoint_oneWordIso_hom Rd X)

/-- The adjoint of the identification of a one-letter word with its letter is its inverse. -/
theorem adjoint_wordOne_hom {n : ℕ} (σ : Fin n → L) (x : Fin n) :
    d.adjoint (wordOne Rd σ [x] x rfl).hom = (wordOne Rd σ [x] x rfl).inv := by
  simp only [wordOne, Iso.trans_hom, Iso.trans_inv, whiskerLeftIso_hom, whiskerLeftIso_inv, d.adjoint_comp,
    Rd.e_unitary, d.adjoint_whiskerLeft, Rd.e₀_unitary, d.adjoint_rightUnitor, Category.assoc]

end CupSlide

section Conj

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- **A slide of a cup state moves to the projections of its legs**: when `c` carries `L` on its first leg to `R'`
on its second, the state `c` followed by projections `o₁`, `o₂ ≫ w⁻¹` with left inverses `i₁`, `i₂` carries the
conjugate `i₁ L o₁` on the first leg to the conjugate `w (i₂ R' o₂) w⁻¹` on the second. -/
theorem slide_conj {A₁ A₂ a₁ a₂ W : C} (c : 𝟙_ C ⟶ A₁ ⊗ A₂) (o₁ : A₁ ⟶ a₁) (i₁ : a₁ ⟶ A₁) (o₂ : A₂ ⟶ a₂)
    (i₂ : a₂ ⟶ A₂) (hoi₁ : o₁ ≫ i₁ = 𝟙 _) (hoi₂ : o₂ ≫ i₂ = 𝟙 _) (w : W ≅ a₂) (L : A₁ ⟶ A₁) (R' : A₂ ⟶ A₂)
    (h : c ≫ (L ▷ A₂) = c ≫ (A₁ ◁ R')) :
    (c ≫ (o₁ ⊗ₘ (o₂ ≫ w.inv))) ≫ ((i₁ ≫ L ≫ o₁) ▷ W) =
      (c ≫ (o₁ ⊗ₘ (o₂ ≫ w.inv))) ≫ (a₁ ◁ (w.hom ≫ (i₂ ≫ R' ≫ o₂) ≫ w.inv)) := by
  have e1 : (o₁ ⊗ₘ (o₂ ≫ w.inv)) ≫ ((i₁ ≫ L ≫ o₁) ▷ W) = (L ▷ A₂) ≫ (o₁ ⊗ₘ (o₂ ≫ w.inv)) := by
    rw [← tensorHom_id, tensorHom_comp_tensorHom, ← tensorHom_id, tensorHom_comp_tensorHom, Category.comp_id,
      Category.id_comp, reassoc_of% hoi₁]
  have e2 : (o₁ ⊗ₘ (o₂ ≫ w.inv)) ≫ (a₁ ◁ (w.hom ≫ (i₂ ≫ R' ≫ o₂) ≫ w.inv)) =
      (A₁ ◁ R') ≫ (o₁ ⊗ₘ (o₂ ≫ w.inv)) := by
    rw [← id_tensorHom, tensorHom_comp_tensorHom, ← id_tensorHom, tensorHom_comp_tensorHom, Category.comp_id,
      Category.id_comp]
    congr 1
    simp only [Category.assoc, Iso.inv_hom_id_assoc, reassoc_of% hoi₂]
  rw [Category.assoc, e1, ← Category.assoc, h, Category.assoc, Category.assoc, e2]

/-- A state followed by a tensor product and then by a map on its second factor. -/
theorem tensor_tail {A B A' B' W : C} (c : 𝟙_ C ⟶ A ⊗ B) (f : A ⟶ A') (g : B ⟶ B') (w : B' ⟶ W) :
    (c ≫ (f ⊗ₘ g)) ≫ (𝟙 A' ⊗ₘ w) = c ≫ (f ⊗ₘ (g ≫ w)) := by
  rw [Category.assoc, tensorHom_comp_tensorHom, Category.comp_id]

/-- A state is recovered from its image under a tensor product of split monomorphisms. -/
theorem state_retract {A B A' B' : C} (c : 𝟙_ C ⟶ A ⊗ B) (i₁ : A ⟶ A') (o₁ : A' ⟶ A) (i₂ : B ⟶ B') (o₂ : B' ⟶ B)
    (h₁ : i₁ ≫ o₁ = 𝟙 _) (h₂ : i₂ ≫ o₂ = 𝟙 _) : c = (c ≫ (i₁ ⊗ₘ i₂)) ≫ (o₁ ⊗ₘ o₂) := by
  rw [Category.assoc, tensorHom_comp_tensorHom, h₁, h₂, id_tensorHom_id, Category.comp_id]

/-- A state followed by a map on its second factor and then by a tensor product. -/
theorem whiskerLeft_tail {A B B' A'' W : C} (c : 𝟙_ C ⟶ A ⊗ B) (g : B ⟶ B') (f : A ⟶ A'') (h : B' ⟶ W) :
    (c ≫ (A ◁ g)) ≫ (f ⊗ₘ h) = c ≫ (f ⊗ₘ (g ≫ h)) := by
  rw [Category.assoc, ← id_tensorHom, tensorHom_comp_tensorHom, Category.id_comp]

/-- **The projection of a one-letter word onto a range is the projection of its letter**, between the two
identifications of the one-letter words with their letters. -/
theorem oneWord_out {a A z Z ta tA : C} (eA : tA ≅ A ⊗ Z) (eZ : Z ≅ 𝟙_ C) (ea : ta ≅ a ⊗ z) (ez : z ≅ 𝟙_ C)
    (o : A ⟶ a) :
    (eA ≪≫ whiskerLeftIso A eZ ≪≫ ρ_ A).inv ≫ eA.hom ≫ (o ⊗ₘ (eZ.hom ≫ ez.inv)) ≫ ea.inv =
      o ≫ (ea ≪≫ whiskerLeftIso a ez ≪≫ ρ_ a).inv := by
  simp only [Iso.trans_inv, whiskerLeftIso_inv, Category.assoc, Iso.inv_hom_id_assoc]
  rw [← Category.assoc (A ◁ eZ.inv), ← id_tensorHom, tensorHom_comp_tensorHom, Category.id_comp,
    Iso.inv_hom_id_assoc, MonoidalCategory.tensorHom_def, Category.assoc, ← rightUnitor_inv_naturality_assoc]

/-- A state is recovered from its image under an isomorphism on its second factor. -/
theorem whiskerLeft_iso_cancel {X A B B' : C} (c : X ⟶ A ⊗ B) (w : B ≅ B') :
    c = (c ≫ (A ◁ w.hom)) ≫ (A ◁ w.inv) := by
  rw [Category.assoc, ← MonoidalCategory.whiskerLeft_comp, Iso.hom_inv_id, MonoidalCategory.whiskerLeft_id,
    Category.comp_id]

end Conj

namespace Ribbon

section CupBlock

open LabelProp CodeLegs

attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq

variable {Q : Type u} [Category.{v} Q] [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q]
  [MonoidalPreadditive Q] [MonoidalLinear ℂ Q] [∀ X Y : Q, FiniteDimensional ℂ (X ⟶ Y)] {d : MonoidalDagger Q}
  {N : ℕ} [NeZero N] {W : Type} {Lp : PlanarCounting.Statement.ExactFieldPresentation}
  {T : TypedRecordTables Lp} (ρ : CompiledRoles T N W)
  {ι : Type} {F : Alphabet (Option ι)} (Rd : GeneratedReading d F) {Lab : Type} [Fintype Lab] [DecidableEq Lab]
  (Pl : PointedLabels d Lab) {line neutral evenSort : Option ι → Prop}
  {reader : ∀ W : Word (Option ι), Set (Mat F.dim W W)}
  (Pp : PlainPalette (Rd.regularFibre Pl) line neutral evenSort reader)
  (σ' : Fin T.letters → ι) (B : LetterBends ρ F σ')

/-- **A cup of a letter sliding a morphism of its first leg to one of its second reads as the slide of the blocks of
the cup** (Lemma 17.27, the cup carries the units of one leg to the transposed units of the other): when the cup state
carries `U` on the dual letter to `V` on the letter (moved onto the one-letter word), the fibres of `U` at `(l, m)`
and the transposed fibres of `V` at `(m, l)` agree through the block of the cup. -/
theorem cupKB_slide (x : CompiledLetter N)
    (U : Rd.w (.letter (someL σ' (ρ.letter (CompiledLetter.dualL x)))) ⟶
      Rd.w (.letter (someL σ' (ρ.letter (CompiledLetter.dualL x)))))
    (V : Rd.w (.letter (someL σ' (ρ.letter x))) ⟶ Rd.w (.letter (someL σ' (ρ.letter x))))
    (h : (Rd.e₀.inv ≫ Rd.G ⟨B.cupF x, (B.cupF_real x).mem⟩ ≫ (Rd.e _ _).hom) ≫ (U ▷ _) =
      (Rd.e₀.inv ≫ Rd.G ⟨B.cupF x, (B.cupF_real x).mem⟩ ≫ (Rd.e _ _).hom) ≫
        (_ ◁ ((wordOne Rd (someL σ') [ρ.letter x] (ρ.letter x) rfl).hom ≫ V ≫
          (wordOne Rd (someL σ') [ρ.letter x] (ρ.letter x) rfl).inv))) (l m : Lab) :
    @id (Matrix (Pp.fibre.Idx (.letter (someL σ' (ρ.letter (CompiledLetter.dualL x)))) l m)
        (Pp.fibre.Idx (.letter (someL σ' (ρ.letter (CompiledLetter.dualL x)))) l m) ℂ) (Rd.fibreMor Pl U l m) *
        cupKB ρ Pp.fibre σ' B x l m =
      cupKB ρ Pp.fibre σ' B x l m *
        (@id (Matrix (Pp.fibre.Idx (.letter (someL σ' (ρ.letter x))) m l)
          (Pp.fibre.Idx (.letter (someL σ' (ρ.letter x))) m l) ℂ) (Rd.fibreMor Pl V m l))ᵀ := by
  set O := oneIso Pp.fibre (someL σ') (ρ.letter x) m l with hO
  have hs := cupComp_slide Rd Pl ⟨B.cupF x, (B.cupF_real x).mem⟩ U _ h l m
  have hwh : @id (Matrix (Pp.fibre.Idx (.letter (someL σ' (ρ.letter x))) m l)
      (Pp.fibre.Idx (ofList (someL σ') [ρ.letter x]) m l) ℂ)
      (Rd.fibreMor Pl (wordOne Rd (someL σ') [ρ.letter x] (ρ.letter x) rfl).hom m l) = Oᴴ := by
    refine Eq.trans ?_ (map_unitR_eq_oneIso Pp.fibre (someL σ') (ρ.letter x) m l)
    exact congrArg (fun k => Rd.fibreMor Pl k m l) (Rd.G_unitR _).symm
  have hwi : @id (Matrix (Pp.fibre.Idx (ofList (someL σ') [ρ.letter x]) m l)
      (Pp.fibre.Idx (.letter (someL σ' (ρ.letter x))) m l) ℂ)
      (Rd.fibreMor Pl (wordOne Rd (someL σ') [ρ.letter x] (ρ.letter x) rfl).inv m l) = O := by
    rw [← adjoint_wordOne_hom, GeneratedReading.fibreMor_adjoint]
    exact (congrArg Matrix.conjTranspose hwh).trans (Matrix.conjTranspose_conjTranspose O)
  have hv : @id (Matrix (Pp.fibre.Idx (ofList (someL σ') [ρ.letter x]) m l)
      (Pp.fibre.Idx (ofList (someL σ') [ρ.letter x]) m l) ℂ)
      (Rd.fibreMor Pl ((wordOne Rd (someL σ') [ρ.letter x] (ρ.letter x) rfl).hom ≫ V ≫
        (wordOne Rd (someL σ') [ρ.letter x] (ρ.letter x) rfl).inv) m l) =
      O * @id (Matrix (Pp.fibre.Idx (.letter (someL σ' (ρ.letter x))) m l)
          (Pp.fibre.Idx (.letter (someL σ' (ρ.letter x))) m l) ℂ) (Rd.fibreMor Pl V m l) * Oᴴ := by
    rw [GeneratedReading.fibreMor_comp, GeneratedReading.fibreMor_comp]
    rw [show Rd.fibreMor Pl (wordOne Rd (someL σ') [ρ.letter x] (ρ.letter x) rfl).inv m l = O from hwi,
      show Rd.fibreMor Pl (wordOne Rd (someL σ') [ρ.letter x] (ρ.letter x) rfl).hom m l = Oᴴ from hwh]
    rfl
  have hOO : Oᵀ * O.map star = 1 := by
    have h1 := oneIso_conjTranspose_mul Pp.fibre (someL σ') (ρ.letter x) m l
    have h2 := congrArg Matrix.transpose h1
    rw [Matrix.transpose_mul, Matrix.transpose_one] at h2
    exact h2
  rw [cupKB_eq_cupComp ρ Pp B x l m, ← Matrix.mul_assoc]
  refine (congrArg (· * O.map star) hs).trans ?_
  rw [show Rd.fibreMor Pl ((wordOne Rd (someL σ') [ρ.letter x] (ρ.letter x) rfl).hom ≫ V ≫
      (wordOne Rd (someL σ') [ρ.letter x] (ρ.letter x) rfl).inv) m l = _ from hv]
  generalize (@id (Matrix (Pp.fibre.Idx (.letter (someL σ' (ρ.letter x))) m l)
    (Pp.fibre.Idx (.letter (someL σ' (ρ.letter x))) m l) ℂ) (Rd.fibreMor Pl V m l)) = Vf
  rw [id, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.conjTranspose_transpose]
  simp only [Matrix.mul_assoc, hOO, Matrix.mul_one]
  rfl

end CupBlock

end Ribbon


namespace Ribbon

open CategoryTheory MonoidalCategory
open SymPlGH.Evaluation.Parity SymPlGH.Evaluation.Structural SymPlGH.Decision.Spaces Word
open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Ordinary LabelProp Strand CodeLegs
open SymPlGH.Evaluation.Symmetric SymPlGH.ComplexDagger SymPlGH.CompactOpening SymPlGH.IdempotentCompletion
open SymPlGH.Evaluation.Ordinary.Palette (PLetter statePalette StateMatrixUnits leftActX splitActX lmulA rmulA
  unitReadA mulReadA recordZReading recordZPalette)
open PlanarCounting.Statement SymPlGH.GHStatement
open OrderedCoordinateMatrix Matrix
open scoped Matrix Kronecker

attribute [local instance] karoubiLinear IdempotentCompletion.monoidal
  CompactOpening.karoubi_monoidal_preadditive CompactOpening.karoubi_monoidal_linear

variable {q : ℕ} {P : Presentation q}
  {Lf : SymPlGH.Assembly.OrdinaryLift fun x y => P.field.complexEmbedding (Matrix.of P.interaction.table x y)}
  {hdiag : ∀ a, Lf.core a a = 1} {scale : Lf.scale = 1}
  {frt : SymPlGH.FiniteType.OrdinaryFRT (Matrix.of P.interaction.table)}
  {r₀ : ℕ} {hr₀ : Odd r₀} {hrh₀ : r₀ < Lf.period} {hW₀ : ∃ a, liftMoment Lf a r₀ ≠ 0} [NeZero Lf.period]
  (pd : CutPalData Lf hdiag scale frt hr₀ hrh₀ hW₀)
  {Q : Type u} [Category.{v} Q] [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q]
  [MonoidalPreadditive Q] [MonoidalLinear ℂ Q] {d : MonoidalDagger Q}
  (Rd : GeneratedReading (DaggerKaroubi.monoidalDagger d)
    (statePalette (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀) (physWords Lf hdiag scale frt hr₀ hrh₀ hW₀)))
  [∀ X Y : DaggerKaroubi d.toComplexDagger, FiniteDimensional ℂ (X ⟶ Y)]

section Bend

/-- The projection of a letter onto the range of a compiled letter equal to it. -/
def cutOutAt (c e : CompiledLetter Lf.period) (h : c = e) :
    Rd.w (.letter (some e)) ⟶ (cutReadingB pd Rd).w (.letter (some c)) := by
  subst h
  exact cutOut pd Rd c

/-- The inclusion of the range of a compiled letter into a letter equal to it. -/
def cutInclAt (c e : CompiledLetter Lf.period) (h : c = e) :
    (cutReadingB pd Rd).w (.letter (some c)) ⟶ Rd.w (.letter (some e)) := by
  subst h
  exact cutIncl pd Rd c

/-- The cut outclusion followed by the cut inclusion is the identity. -/
theorem cutOutAt_inclAt (c e : CompiledLetter Lf.period) (h : c = e) :
    cutOutAt pd Rd c e h ≫ cutInclAt pd Rd c e h = 𝟙 _ := by
  subst h
  exact cutOut_incl' c

/-- **The cup state of `A` at the cut** is the cup state of the strand projected onto the ranges of its legs. -/
theorem cutCupState_even (c₁ c₂ : CompiledLetter Lf.period) (h₁ : c₁ = .even) (h₂ : c₂ = .even)
    (M : Mat (cutPalB pd).dim .empty (.tensor (.letter (some c₁)) (.tensor (.letter (some c₂)) .empty)))
    (hM : HEq M (((1 : Mat (statePalette _ _).dim (.letter (some CompiledLetter.even))
        (.letter (some CompiledLetter.even))) ⊗ₖ
      (ofEquiv (Equiv.prodUnique (Index (statePalette (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀)
        (physWords Lf hdiag scale frt hr₀ hrh₀ hW₀)).dim (.letter (some CompiledLetter.even))) Unit))ᴴ) *
          @id (Mat (statePalette _ _).dim .empty (.tensor (.letter (some CompiledLetter.even))
            (.letter (some CompiledLetter.even)))) (Palette.recordZCupA pd.Z).1))
    (hm : M ∈ (cutPalB pd).homSpan _ _) :
    (cutReadingB pd Rd).e₀.inv ≫ (cutReadingB pd Rd).G ⟨M, hm⟩ ≫ ((cutReadingB pd Rd).e _ _).hom =
      (unitReadA _ _ Rd ≫ (DaggerKaroubi.monoidalDagger d).adjoint (mulReadA _ _ Rd)) ≫
        (cutOutAt pd Rd c₁ _ h₁ ⊗ₘ (cutOutAt pd Rd c₂ _ h₂ ≫ (oneWordIso (cutReadingB pd Rd) _).inv)) := by
  subst h₁ h₂
  have hM' := eq_of_heq hM
  subst hM'
  set RZ := recordZReading pd.Z Rd
  have hU : (show Mat (recordZPalette _ _ pd.Z).dim
      (.tensor (.letter (some CompiledLetter.even)) (.letter (some CompiledLetter.even)))
      (.tensor (.letter (some CompiledLetter.even)) (.tensor (.letter (some CompiledLetter.even)) .empty)) from
      (1 : Mat (recordZPalette _ _ pd.Z).dim (.letter (some CompiledLetter.even))
        (.letter (some CompiledLetter.even))) ⊗ₖ
        (ofEquiv (Equiv.prodUnique (Index (recordZPalette _ _ pd.Z).dim (.letter (some CompiledLetter.even))) Unit) :
          Mat (recordZPalette _ _ pd.Z).dim (.tensor (.letter (some CompiledLetter.even)) .empty)
            (.letter (some CompiledLetter.even)))ᴴ) ∈ (recordZPalette _ _ pd.Z).homSpan _ _ :=
    (recordZPalette _ _ pd.Z).tensor_mem ((recordZPalette _ _ pd.Z).one_mem _)
      ((recordZPalette _ _ pd.Z).adjoint_mem ((recordZPalette _ _ pd.Z).read_mem (.unitR _)))
  have hG : (cutReadingB pd Rd).G ⟨_, hm⟩ = RZ.G (Palette.recordZCupA pd.Z) ≫ RZ.G ⟨_, hU⟩ :=
    (RZ.G_congr rfl).trans (RZ.G_comp (Palette.recordZCupA pd.Z) ⟨_, hU⟩)
  have hT : RZ.G ⟨_, hU⟩ = (RZ.e _ _).hom ≫ (𝟙 _ ⊗ₘ (oneWordIso RZ _).inv) ≫ (RZ.e _ _).inv := by
    have h := RZ.G_tensor (⟨1, (recordZPalette _ _ pd.Z).one_mem _⟩ :
        (recordZPalette _ _ pd.Z).homSpan (.letter (some CompiledLetter.even)) (.letter (some CompiledLetter.even)))
      ⟨(ofEquiv (Equiv.prodUnique (Word.Index (recordZPalette _ _ pd.Z).dim (.letter (some CompiledLetter.even)))
        Unit) : Mat (recordZPalette _ _ pd.Z).dim (.tensor (.letter (some CompiledLetter.even)) .empty)
          (.letter (some CompiledLetter.even)))ᴴ,
        (recordZPalette _ _ pd.Z).adjoint_mem ((recordZPalette _ _ pd.Z).read_mem (.unitR _) :
          (ofEquiv (Equiv.prodUnique (Word.Index (recordZPalette _ _ pd.Z).dim (.letter (some CompiledLetter.even)))
            Unit) : Mat (recordZPalette _ _ pd.Z).dim (.tensor (.letter (some CompiledLetter.even)) .empty)
              (.letter (some CompiledLetter.even))) ∈ (recordZPalette _ _ pd.Z).homSpan _ _)⟩
    rw [RZ.G_one, G_unitR_symm] at h
    exact (RZ.G_congr rfl).trans h
  have hZ := Palette.recordZ_cupState pd.Z Rd
  rw [Palette.stateCupA_read] at hZ
  have hI : Palette.recordZStrandIncl pd.Z Rd ≫ cutOut pd Rd .even = 𝟙 _ := cutIncl_out_even pd Rd
  have hcs : RZ.e₀.inv ≫ RZ.G (Palette.recordZCupA pd.Z) ≫ (RZ.e _ _).hom =
      (unitReadA _ _ Rd ≫ (DaggerKaroubi.monoidalDagger d).adjoint (mulReadA _ _ Rd)) ≫
        (cutOut pd Rd .even ⊗ₘ cutOut pd Rd .even) := by
    rw [← hZ, Category.assoc, tensorHom_comp_tensorHom, hI]
    erw [id_tensorHom_id, Category.comp_id]
  change RZ.e₀.inv ≫ (cutReadingB pd Rd).G ⟨_, hm⟩ ≫ (RZ.e _ _).hom = _
  rw [hG, hT]
  calc RZ.e₀.inv ≫ (RZ.G (Palette.recordZCupA pd.Z) ≫ (RZ.e _ _).hom ≫ (𝟙 _ ⊗ₘ (oneWordIso RZ _).inv) ≫
          (RZ.e _ _).inv) ≫ (RZ.e _ _).hom =
        (RZ.e₀.inv ≫ RZ.G (Palette.recordZCupA pd.Z) ≫ (RZ.e _ _).hom) ≫ (𝟙 _ ⊗ₘ (oneWordIso RZ _).inv) := by
          simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    _ = _ := by
          rw [hcs]
          exact tensor_tail _ _ _ _

/-- **The cup state of the typed `X` or its dual at the cut** is the whole-pair cup projected onto the ranges of its
legs. -/
theorem cutCupState_odd (o : Bool) (c₁ c₂ : CompiledLetter Lf.period) (h₁ : c₁ = .odd (!o)) (h₂ : c₂ = .odd o)
    (M : Mat (cutPalB pd).dim .empty (.tensor (.letter (some c₁)) (.tensor (.letter (some c₂)) .empty)))
    (hM : HEq M (Palette.recordZCupX pd.Z o).1) (hm : M ∈ (cutPalB pd).homSpan _ _) :
    (cutReadingB pd Rd).e₀.inv ≫ (cutReadingB pd Rd).G ⟨M, hm⟩ ≫ ((cutReadingB pd Rd).e _ _).hom =
      Palette.pairCupR _ _ Rd o ≫
        (cutOutAt pd Rd c₁ _ h₁ ⊗ₘ (cutOutAt pd Rd c₂ _ h₂ ≫ (oneWordIso (cutReadingB pd Rd) _).inv)) := by
  subst h₁ h₂
  have hM' := eq_of_heq hM
  subst hM'
  set RZ := recordZReading pd.Z Rd
  have hZ := Palette.recordZ_cupStateX pd.Z Rd o
  have hcs : RZ.e₀.inv ≫ (cutReadingB pd Rd).G ⟨_, hm⟩ ≫ (RZ.e _ _).hom =
      RZ.e₀.inv ≫ RZ.G (Palette.recordZCupX pd.Z o) ≫ (RZ.e _ _).hom :=
    congrArg (fun k => RZ.e₀.inv ≫ k ≫ (RZ.e _ _).hom) (RZ.G_congr rfl)
  change RZ.e₀.inv ≫ (cutReadingB pd Rd).G ⟨_, hm⟩ ≫ (RZ.e _ _).hom = _
  have hr := state_retract (RZ.e₀.inv ≫ RZ.G (Palette.recordZCupX pd.Z o) ≫ (RZ.e _ _).hom)
    (Palette.recordZDualIncl pd.Z Rd o) (cutOut pd Rd (.odd (!o))) (Palette.recordZOddIncl pd.Z Rd o)
    (Rd.rangeOut (Palette.stateZRealization _ _ pd.Z) (Palette.stateZRealization_expands pd.Z)
      (.tensor (.letter (some (CompiledLetter.odd o))) .empty))
    (Rd.rangeIncl_out (Palette.stateZRealization _ _ pd.Z) (Palette.stateZRealization_expands pd.Z)
      (.letter (some (CompiledLetter.odd (!o)))))
    (Rd.rangeIncl_out (Palette.stateZRealization _ _ pd.Z) (Palette.stateZRealization_expands pd.Z)
      (.tensor (.letter (some (CompiledLetter.odd o))) .empty))
  rw [hcs]
  refine hr.trans ((congrArg (· ≫ _) hZ).trans ?_)
  have hP : Rd.e₀.inv ≫ Rd.G (Palette.statePairCup _ _ o) ≫ (Rd.e _ _).hom =
      Palette.pairCupR _ _ Rd o ≫ (_ ◁ (oneWordIso Rd (.letter (some (CompiledLetter.odd o)))).inv) :=
    (whiskerLeft_iso_cancel _ (oneWordIso Rd (.letter (some (CompiledLetter.odd o))))).trans
      (congrArg (· ≫ _) ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Category.assoc _ _ _))))
  refine (congrArg (· ≫ _) hP).trans ?_
  refine (whiskerLeft_tail _ _ _ _).trans ?_
  congr 2
  have hout := wordOutC_tensor pd Rd (.letter (some (.odd o))) .empty (Option.some_ne_none _) trivial
  rw [wordOutC_letter, wordOutC_empty] at hout
  refine (congrArg ((oneWordIso Rd _).inv ≫ ·) ((Category.id_comp _).symm.trans hout)).trans ?_
  exact oneWord_out _ _ _ _ _

variable {Blk : Type} [Fintype Blk] [DecidableEq Blk] {B : ℕ}
  {f : Blk → Fin B → Fin B → (𝟙_ (DaggerKaroubi d.toComplexDagger) ⟶
    Rd.w (Word.letter (some CompiledLetter.even : PLetter Lf.period)))}

omit [∀ X Y : DaggerKaroubi d.toComplexDagger, FiniteDimensional ℂ (X ⟶ Y)] in
/-- The left units at the strand letter at the cut. -/
theorem cutUnitL_even_at (c : CompiledLetter Lf.period) (h : c = .even) (i : Blk) (p q : Fin B) :
    cutLetterUnitL pd Rd f (some c) i p q = cutInclAt pd Rd c _ h ≫ lmulA _ _ Rd (f i p q) ≫ cutOutAt pd Rd c _ h := by
  subst h
  rfl

omit [∀ X Y : DaggerKaroubi d.toComplexDagger, FiniteDimensional ℂ (X ⟶ Y)] in
/-- The right units at the strand letter at the cut. -/
theorem cutUnitR_even_at (c : CompiledLetter Lf.period) (h : c = .even) (i : Blk) (p q : Fin B) :
    cutLetterUnitR pd Rd f (some c) i p q = cutInclAt pd Rd c _ h ≫ rmulA _ _ Rd (f i p q) ≫ cutOutAt pd Rd c _ h := by
  subst h
  rfl

omit [∀ X Y : DaggerKaroubi d.toComplexDagger, FiniteDimensional ℂ (X ⟶ Y)] in
/-- The left units at an odd letter at the cut. -/
theorem cutUnitL_odd_at (o : Bool) (c : CompiledLetter Lf.period) (h : c = .odd o) (i : Blk) (p q : Fin B) :
    cutLetterUnitL pd Rd f (some c) i p q =
      cutInclAt pd Rd c _ h ≫ leftActX _ _ Rd o (f i p q) ≫ cutOutAt pd Rd c _ h := by
  subst h
  rfl

omit [∀ X Y : DaggerKaroubi d.toComplexDagger, FiniteDimensional ℂ (X ⟶ Y)] in
/-- The right units at an odd letter at the cut. -/
theorem cutUnitR_odd_at (o : Bool) (c : CompiledLetter Lf.period) (h : c = .odd o) (i : Blk) (p q : Fin B) :
    cutLetterUnitR pd Rd f (some c) i p q =
      cutInclAt pd Rd c _ h ≫ splitActX _ _ Rd o (f i p q) ≫ cutOutAt pd Rd c _ h := by
  subst h
  rfl

variable {pd Rd}

/-- **The cup of `A` at the cut carries the units of its first leg to the transposed units of its second.** -/
theorem cut_bend_even (hf : StateMatrixUnits _ _ Rd f) (c₁ c₂ : CompiledLetter Lf.period) (h₁ : c₁ = .even)
    (h₂ : c₂ = .even)
    (M : Mat (cutPalB pd).dim .empty (.tensor (.letter (some c₁)) (.tensor (.letter (some c₂)) .empty)))
    (hM : HEq M (((1 : Mat (statePalette _ _).dim (.letter (some CompiledLetter.even))
        (.letter (some CompiledLetter.even))) ⊗ₖ
      (ofEquiv (Equiv.prodUnique (Index (statePalette (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀)
        (physWords Lf hdiag scale frt hr₀ hrh₀ hW₀)).dim (.letter (some CompiledLetter.even))) Unit))ᴴ) *
          @id (Mat (statePalette _ _).dim .empty (.tensor (.letter (some CompiledLetter.even))
            (.letter (some CompiledLetter.even)))) (Palette.recordZCupA pd.Z).1))
    (hm : M ∈ (cutPalB pd).homSpan _ _) (i : Blk) (p q : Fin B) :
    ((cutReadingB pd Rd).e₀.inv ≫ (cutReadingB pd Rd).G ⟨M, hm⟩ ≫ ((cutReadingB pd Rd).e _ _).hom) ≫
        (cutLetterUnitL pd Rd f (some c₁) i p q ▷ _) =
      ((cutReadingB pd Rd).e₀.inv ≫ (cutReadingB pd Rd).G ⟨M, hm⟩ ≫ ((cutReadingB pd Rd).e _ _).hom) ≫
        (_ ◁ ((oneWordIso (cutReadingB pd Rd) _).hom ≫ cutLetterUnitR pd Rd f (some c₂) i p q ≫
          (oneWordIso (cutReadingB pd Rd) _).inv)) ∧
    ((cutReadingB pd Rd).e₀.inv ≫ (cutReadingB pd Rd).G ⟨M, hm⟩ ≫ ((cutReadingB pd Rd).e _ _).hom) ≫
        (cutLetterUnitR pd Rd f (some c₁) i p q ▷ _) =
      ((cutReadingB pd Rd).e₀.inv ≫ (cutReadingB pd Rd).G ⟨M, hm⟩ ≫ ((cutReadingB pd Rd).e _ _).hom) ≫
        (_ ◁ ((oneWordIso (cutReadingB pd Rd) _).hom ≫ cutLetterUnitL pd Rd f (some c₂) i p q ≫
          (oneWordIso (cutReadingB pd Rd) _).inv)) := by
  have hcs := cutCupState_even pd Rd c₁ c₂ h₁ h₂ M hM hm
  rw [cutUnitL_even_at pd Rd c₁ h₁, cutUnitR_even_at pd Rd c₂ h₂, cutUnitR_even_at pd Rd c₁ h₁,
    cutUnitL_even_at pd Rd c₂ h₂]
  refine ⟨(congrArg (· ≫ _) hcs).trans ((slide_conj _ _ _ _ _ (cutOutAt_inclAt pd Rd c₁ _ h₁)
    (cutOutAt_inclAt pd Rd c₂ _ h₂) _ _ _ (Palette.cupA_lmulA_rmulA_units hf i p q)).trans
      (congrArg (· ≫ _) hcs.symm)), (congrArg (· ≫ _) hcs).trans ((slide_conj _ _ _ _ _
    (cutOutAt_inclAt pd Rd c₁ _ h₁) (cutOutAt_inclAt pd Rd c₂ _ h₂) _ _ _
      (Palette.cupA_rmulA_lmulA_units hf i p q)).trans (congrArg (· ≫ _) hcs.symm))⟩

/-- **The cup of the typed `X` or its dual at the cut carries the units of its first leg to the transposed units of
its second.** -/
theorem cut_bend_odd (hf : StateMatrixUnits _ _ Rd f) (o : Bool) (c₁ c₂ : CompiledLetter Lf.period)
    (h₁ : c₁ = .odd (!o)) (h₂ : c₂ = .odd o)
    (M : Mat (cutPalB pd).dim .empty (.tensor (.letter (some c₁)) (.tensor (.letter (some c₂)) .empty)))
    (hM : HEq M (Palette.recordZCupX pd.Z o).1) (hm : M ∈ (cutPalB pd).homSpan _ _) (i : Blk) (p q : Fin B) :
    ((cutReadingB pd Rd).e₀.inv ≫ (cutReadingB pd Rd).G ⟨M, hm⟩ ≫ ((cutReadingB pd Rd).e _ _).hom) ≫
        (cutLetterUnitL pd Rd f (some c₁) i p q ▷ _) =
      ((cutReadingB pd Rd).e₀.inv ≫ (cutReadingB pd Rd).G ⟨M, hm⟩ ≫ ((cutReadingB pd Rd).e _ _).hom) ≫
        (_ ◁ ((oneWordIso (cutReadingB pd Rd) _).hom ≫ cutLetterUnitR pd Rd f (some c₂) i p q ≫
          (oneWordIso (cutReadingB pd Rd) _).inv)) ∧
    ((cutReadingB pd Rd).e₀.inv ≫ (cutReadingB pd Rd).G ⟨M, hm⟩ ≫ ((cutReadingB pd Rd).e _ _).hom) ≫
        (cutLetterUnitR pd Rd f (some c₁) i p q ▷ _) =
      ((cutReadingB pd Rd).e₀.inv ≫ (cutReadingB pd Rd).G ⟨M, hm⟩ ≫ ((cutReadingB pd Rd).e _ _).hom) ≫
        (_ ◁ ((oneWordIso (cutReadingB pd Rd) _).hom ≫ cutLetterUnitL pd Rd f (some c₂) i p q ≫
          (oneWordIso (cutReadingB pd Rd) _).inv)) := by
  have hcs := cutCupState_odd pd Rd o c₁ c₂ h₁ h₂ M hM hm
  rw [cutUnitL_odd_at pd Rd (!o) c₁ h₁, cutUnitR_odd_at pd Rd o c₂ h₂, cutUnitR_odd_at pd Rd (!o) c₁ h₁,
    cutUnitL_odd_at pd Rd o c₂ h₂]
  have hL : (DaggerKaroubi.monoidalDagger d).adjoint (leftActX _ _ Rd o (f i p q)) = leftActX _ _ Rd o (f i q p) := by
    rw [Palette.leftActX_adjoint, hf.star]
  have hS : (DaggerKaroubi.monoidalDagger d).adjoint (splitActX _ _ Rd (!o) (f i p q)) =
      splitActX _ _ Rd (!o) (f i q p) := by
    rw [Palette.splitActX_adjoint, hf.starR]
  refine ⟨(congrArg (· ≫ _) hcs).trans ((slide_conj _ _ _ _ _ (cutOutAt_inclAt pd Rd c₁ _ h₁)
    (cutOutAt_inclAt pd Rd c₂ _ h₂) _ _ _ (Palette.pairCupR_splitActX _ _ Rd o (f i p q)).symm).trans
      (congrArg (· ≫ _) hcs.symm)), (congrArg (· ≫ _) hcs).trans ((slide_conj _ _ _ _ _
    (cutOutAt_inclAt pd Rd c₁ _ h₁) (cutOutAt_inclAt pd Rd c₂ _ h₂) _ _ _
      (Palette.pairCupR_leftActX _ _ Rd o (f i p q) (f i q p) hL hS).symm).trans (congrArg (· ≫ _) hcs.symm))⟩

end Bend

/-- A map from the empty word carried along an equality of its target words is heterogeneously equal to itself. -/
theorem cast_word_heq {L : Type} {dim : L → ℕ} {Y Y' : Word L} (e : Y = Y') (M : Mat dim .empty Y) :
    HEq (e ▸ M : Mat dim .empty Y') M := by
  subst e
  rfl

section BendField

variable {Lab : Type} [Fintype Lab] [DecidableEq Lab] (Pl : PointedLabels (DaggerKaroubi.monoidalDagger d) Lab)
  (T : PhysTagsC Lf hdiag scale frt hr₀ hrh₀ hW₀) {Blk : Type} [Fintype Blk] [DecidableEq Blk] {B : ℕ}
  {f : Blk → Fin B → Fin B → (𝟙_ (DaggerKaroubi d.toComplexDagger) ⟶
    Rd.w (Word.letter (some CompiledLetter.even : PLetter Lf.period)))}

attribute [local instance] physChargeComm physChargeFintype physChargeDecEq physBlockFintype

/-- **The unit law of the pure bends at the cut** (Lemma 17.27, a pure cup has entry `[J(a) = rev c]`; Lemma 17.7):
the field `hmBend` of the inputs of the records assembly at the cut, for matrix units of the neutral algebra. The cup
of `A` is the cup of the strand and the cup of the typed `X` or its dual the whole-pair cup, each projected onto the
ranges of its legs (`cutCupState_even`, `cutCupState_odd`); they slide the left (right) units of the first leg to the
right (left) units of the second (`cut_bend_even`, `cut_bend_odd`), which read as the slides of the blocks of the cups
(`cupKB_slide`). -/
theorem cutUnits_bend (hf : StateMatrixUnits _ _ Rd f) :
    UnitLawBend T (cutPlain pd Rd Pl) (cutUnitL pd Rd Pl f) (cutUnitR pd Rd Pl f) := by
  intro extra R x hx i p q l m
  rcases hx with rfl | ⟨o, rfl⟩
  · have e1 : (cutLB T R).cupF .even = (Palette.recordZLetterBends (cutRoles₀ Lf hdiag scale frt hr₀ hrh₀ hW₀)
        (compiledLetterIdx Lf.period).symm (fun x => (compiledLetterIdx Lf.period).symm_apply_apply x) pd.Z).cupF
          .even := rfl
    have e2 := e1.trans (Palette.recordZLetterBends_cupF_even (cutRoles₀ Lf hdiag scale frt hr₀ hrh₀ hW₀)
      (compiledLetterIdx Lf.period).symm (fun x => (compiledLetterIdx Lf.period).symm_apply_apply x) pd.Z)
    obtain ⟨h1, h2⟩ := cut_bend_even hf _ _ (cutL_eq .even) (cutL_eq .even) _ ((heq_of_eq e2).trans (cast_word_heq _ _))
      ((cutLB T R).cupF_real .even).mem i p q
    exact ⟨cupKB_slide (physRoles T R) (cutReadingB pd Rd) Pl (cutPlain pd Rd Pl) (physLetterT T R) (cutLB T R)
      .even _ _ h1 l m, cupKB_slide (physRoles T R) (cutReadingB pd Rd) Pl (cutPlain pd Rd Pl) (physLetterT T R)
        (cutLB T R) .even _ _ h2 l m⟩
  · have e1 : (cutLB T R).cupF (.odd o) = (Palette.recordZLetterBends (cutRoles₀ Lf hdiag scale frt hr₀ hrh₀ hW₀)
        (compiledLetterIdx Lf.period).symm (fun x => (compiledLetterIdx Lf.period).symm_apply_apply x) pd.Z).cupF
          (.odd o) := rfl
    have e2 := e1.trans (Palette.recordZLetterBends_cupF_odd_eq (cutRoles₀ Lf hdiag scale frt hr₀ hrh₀ hW₀)
      (compiledLetterIdx Lf.period).symm (fun x => (compiledLetterIdx Lf.period).symm_apply_apply x) pd.Z o)
    obtain ⟨h1, h2⟩ := cut_bend_odd hf o _ _ (cutL_eq (.odd (!o))) (cutL_eq (.odd o)) _
      ((heq_of_eq e2).trans (cast_word_heq (dim := (statePalette (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀)
        (physWords Lf hdiag scale frt hr₀ hrh₀ hW₀)).dim) _ _)) ((cutLB T R).cupF_real (.odd o)).mem i p q
    exact ⟨cupKB_slide (physRoles T R) (cutReadingB pd Rd) Pl (cutPlain pd Rd Pl) (physLetterT T R) (cutLB T R)
      (.odd o) _ _ h1 l m, cupKB_slide (physRoles T R) (cutReadingB pd Rd) Pl (cutPlain pd Rd Pl) (physLetterT T R)
        (cutLB T R) (.odd o) _ _ h2 l m⟩

end BendField


end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
