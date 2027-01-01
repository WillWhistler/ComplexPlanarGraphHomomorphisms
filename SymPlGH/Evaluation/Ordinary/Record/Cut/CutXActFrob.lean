module

public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutPlainBridges
public import SymPlGH.Evaluation.Ordinary.Record.Q.QSplitLaws
public import SymPlGH.Core.Matrix.MatrixUnitaries
public import SymPlGH.Evaluation.Ordinary.Record.Cut.Notation
public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutQActFaith

/-!
# The actions of the strand on the odd letters at the cut are Frobenius and absorb the read projection

See Lemmas 17.27 and 17.16. A left action of a Frobenius product whose adjoint is the action on the second leg
of the cup is Frobenius, `l l† = (μ† ⊗ 1) α (1 ⊗ l)` (`act_frob_left`), and an associative action on which the unit acts
by a projection absorbs it (`act_proj_left`, `act_proj_right`). At the cut the actions of the strand on the odd letters
read so (`cut_leftX_frob_at`, `cut_rightX_frob_at`, `cut_leftX_proj_at`, `cut_rightX_proj_at`), so the generated actions
of a record field satisfy the laws of left and right actions with the read projection of the odd letter
(`cutXActLaws_of`): the field `hactX` of the inputs of the records assembly at the cut.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.Evaluation.Parity SymPlGH.Evaluation.Structural SymPlGH.Decision.Spaces Word
open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Ordinary LabelProp Strand CodeLegs
open SymPlGH.Evaluation.Symmetric SymPlGH.ComplexDagger SymPlGH.CompactOpening SymPlGH.IdempotentCompletion
open SymPlGH.Evaluation.Ordinary.Palette (PLetter RoleParity statePalette)
open PlanarCounting.Statement SymPlGH.GHStatement
open OrderedCoordinateMatrix Matrix
open scoped Matrix Kronecker

universe u v

section Actions

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- **A left action whose adjoint is the action on the second leg of a cup is Frobenius** against the coproduct of
the cup: `l s = (δ ⊗ 1) α (1 ⊗ l)`. -/
theorem act_frob_left {A X : C} (l : A ⊗ X ⟶ X) (μ : A ⊗ A ⟶ A) (c : 𝟙_ C ⟶ A ⊗ A) (δ : A ⟶ A ⊗ A)
    (s : X ⟶ A ⊗ X) (hs : s = (λ_ X).inv ≫ (c ▷ X) ≫ (α_ _ _ _).hom ≫ (A ◁ l))
    (hl : (A ◁ l) ≫ l = (α_ _ _ _).inv ≫ (μ ▷ X) ≫ l)
    (hδ : (λ_ A).inv ≫ (c ▷ A) ≫ (α_ _ _ _).hom ≫ (A ◁ μ) = δ) :
    l ≫ s = (δ ▷ X) ≫ (α_ _ _ _).hom ≫ (A ◁ l) := by
  rw [hs, ← hδ]
  calc l ≫ (λ_ X).inv ≫ (c ▷ X) ≫ (α_ _ _ _).hom ≫ (A ◁ l)
      = (λ_ _).inv ≫ (c ▷ (A ⊗ X)) ≫ (α_ _ _ _).hom ≫ (A ◁ ((A ◁ l) ≫ l)) := by
        rw [leftUnitor_inv_naturality_assoc, whisker_exchange_assoc, associator_naturality_right_assoc,
          MonoidalCategory.whiskerLeft_comp]
    _ = (λ_ _).inv ≫ (c ▷ (A ⊗ X)) ≫ (α_ _ _ _).hom ≫ (A ◁ ((α_ _ _ _).inv ≫ (μ ▷ X) ≫ l)) := by rw [hl]
    _ = _ := by monoidal

/-- **An associative left action on which the unit acts by a projection absorbs it.** -/
theorem act_proj_left {A X : C} (l : A ⊗ X ⟶ X) (μ : A ⊗ A ⟶ A) (e : 𝟙_ C ⟶ A) (p : X ⟶ X)
    (hu : (e ▷ X) ≫ l = (λ_ X).hom ≫ p) (hl : (A ◁ l) ≫ l = (α_ _ _ _).inv ≫ (μ ▷ X) ≫ l)
    (hU : (e ▷ A) ≫ μ = (λ_ A).hom) : l ≫ p = l := by
  have hp : p = (λ_ X).inv ≫ (e ▷ X) ≫ l := by rw [hu, Iso.inv_hom_id_assoc]
  calc l ≫ p = (λ_ _).inv ≫ (e ▷ (A ⊗ X)) ≫ ((A ◁ l) ≫ l) := by
        rw [hp, leftUnitor_inv_naturality_assoc, whisker_exchange_assoc]
    _ = (λ_ _).inv ≫ (e ▷ (A ⊗ X)) ≫ (α_ _ _ _).inv ≫ (μ ▷ X) ≫ l := by rw [hl]
    _ = (((λ_ A).inv ≫ (e ▷ A) ≫ μ) ▷ X) ≫ l := by monoidal
    _ = l := by rw [hU, Iso.inv_hom_id, id_whiskerRight, Category.id_comp]

/-- **An associative right action on which the unit acts by a projection absorbs it.** -/
theorem act_proj_right {A X : C} (r : X ⊗ A ⟶ X) (μ : A ⊗ A ⟶ A) (e : 𝟙_ C ⟶ A) (p : X ⟶ X)
    (hu : (X ◁ e) ≫ r = (ρ_ X).hom ≫ p) (hr : (r ▷ A) ≫ r = (α_ _ _ _).hom ≫ (X ◁ μ) ≫ r)
    (hU : (A ◁ e) ≫ μ = (ρ_ A).hom) : r ≫ p = r := by
  have hp : p = (ρ_ X).inv ≫ (X ◁ e) ≫ r := by rw [hu, Iso.inv_hom_id_assoc]
  calc r ≫ p = (ρ_ _).inv ≫ ((X ⊗ A) ◁ e) ≫ ((r ▷ A) ≫ r) := by
        rw [hp, rightUnitor_inv_naturality_assoc, ← whisker_exchange_assoc]
    _ = (ρ_ _).inv ≫ ((X ⊗ A) ◁ e) ≫ (α_ _ _ _).hom ≫ (X ◁ μ) ≫ r := by rw [hr]
    _ = (X ◁ ((ρ_ A).inv ≫ (A ◁ e) ≫ μ)) ≫ r := by monoidal
    _ = r := by rw [hU, Iso.inv_hom_id, MonoidalCategory.whiskerLeft_id, Category.id_comp]

end Actions

section Read

variable {Q : Type u} [Category.{v} Q] [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q]
  [MonoidalPreadditive Q] [MonoidalLinear ℂ Q] {d : MonoidalDagger Q}
  {L : Type} {F : Alphabet L} (Rd : GeneratedReading d F) {N X : Word L}
  {μ : F.homSpan (.tensor N N) N} {act : F.homSpan (.tensor N X) X} {ν : F.homSpan (.tensor X N) X}
  {P : F.homSpan X X} {m : Rd.w N ⊗ Rd.w N ⟶ Rd.w N} {l : Rd.w N ⊗ Rd.w X ⟶ Rd.w X}
  {r : Rd.w X ⊗ Rd.w N ⟶ Rd.w X} {p : Rd.w X ⟶ Rd.w X}
  (hm : Rd.G μ = (Rd.e N N).hom ≫ m) (hl : Rd.G act = (Rd.e N X).hom ≫ l)
  (hr : Rd.G ν = (Rd.e X N).hom ≫ r) (hp : Rd.G P = p)

include hm hl in
/-- **The left action is Frobenius**, `act† act = (1 ⊗ act) α (μ† ⊗ 1)`, when its reading is. -/
theorem act_frobL_of_read (h : l ≫ d.adjoint l = (d.adjoint m ▷ Rd.w X) ≫ (α_ _ _ _).hom ≫ (Rd.w N ◁ l)) :
    act.1ᴴ * act.1 = ((1 : Mat F.dim N N) ⊗ₖ act.1) * (ofEquiv (Equiv.prodAssoc (Index F.dim N) (Index F.dim N)
      (Index F.dim X)) * (μ.1ᴴ ⊗ₖ (1 : Mat F.dim X X))) := by
  have key : qcomp act ⟨act.1ᴴ, F.adjoint_mem act.2⟩ =
      qcomp (qcomp ⟨μ.1ᴴ ⊗ₖ (1 : Mat F.dim X X), F.tensor_mem (F.adjoint_mem μ.2) (F.one_mem X)⟩
        (⟨ofEquiv (Equiv.prodAssoc (Index F.dim N) (Index F.dim N) (Index F.dim X)), F.read_mem (.assoc N N X)⟩ :
          F.homSpan (.tensor (.tensor N N) X) (.tensor N (.tensor N X))))
        ⟨(1 : Mat F.dim N N) ⊗ₖ act.1, F.tensor_mem (F.one_mem N) act.2⟩ :=
      Palette.reading_G_injective Rd (by
      rw [G_qcomp, G_qcomp, G_qcomp, G_assocW, G_oneKron, G_kronOne Rd ⟨μ.1ᴴ, F.adjoint_mem μ.2⟩,
        Rd.G_adjoint μ, Rd.G_adjoint act, hm, hl, d.adjoint_comp, d.adjoint_comp, Rd.e_unitary, Rd.e_unitary]
      simp only [Category.assoc, Iso.inv_hom_id_assoc, MonoidalCategory.whiskerLeft_comp, comp_whiskerRight,
        MonoidalCategory.whiskerLeft_inv_hom_assoc, MonoidalCategory.inv_hom_whiskerRight_assoc]
      rw [reassoc_of% h])
  exact congrArg Subtype.val key

include hm hr in
/-- **The right action is Frobenius**, `ν† ν = (ν ⊗ 1) α⁻¹ (1 ⊗ μ†)`, when its reading is. -/
theorem act_frobR_of_read (h : r ≫ d.adjoint r = (Rd.w X ◁ d.adjoint m) ≫ (α_ _ _ _).inv ≫ (r ▷ Rd.w N)) :
    ν.1ᴴ * ν.1 = (ν.1 ⊗ₖ (1 : Mat F.dim N N)) * ((ofEquiv (Equiv.prodAssoc (Index F.dim X) (Index F.dim N)
      (Index F.dim N)))ᴴ * ((1 : Mat F.dim X X) ⊗ₖ μ.1ᴴ)) := by
  have key : qcomp ν ⟨ν.1ᴴ, F.adjoint_mem ν.2⟩ =
      qcomp (qcomp ⟨(1 : Mat F.dim X X) ⊗ₖ μ.1ᴴ, F.tensor_mem (F.one_mem X) (F.adjoint_mem μ.2)⟩
        (⟨(ofEquiv (Equiv.prodAssoc (Index F.dim X) (Index F.dim N) (Index F.dim N)))ᴴ,
          F.adjoint_mem (show ofEquiv (Equiv.prodAssoc (Index F.dim X) (Index F.dim N) (Index F.dim N)) ∈
            F.homSpan (.tensor (.tensor X N) N) (.tensor X (.tensor N N)) from F.read_mem (.assoc X N N))⟩ :
          F.homSpan (.tensor X (.tensor N N)) (.tensor (.tensor X N) N)))
        ⟨ν.1 ⊗ₖ (1 : Mat F.dim N N), F.tensor_mem ν.2 (F.one_mem N)⟩ :=
      Palette.reading_G_injective Rd (by
      rw [G_qcomp, G_qcomp, G_qcomp,
        Rd.G_adjoint (⟨ofEquiv (Equiv.prodAssoc (Index F.dim X) (Index F.dim N) (Index F.dim N)),
          F.read_mem (.assoc X N N)⟩ : F.homSpan (.tensor (.tensor X N) N) (.tensor X (.tensor N N))), G_assocW,
        G_oneKron Rd X ⟨μ.1ᴴ, F.adjoint_mem μ.2⟩, G_kronOne, Rd.G_adjoint μ, Rd.G_adjoint ν, hm, hr,
        d.adjoint_comp, d.adjoint_comp, Rd.e_unitary, Rd.e_unitary]
      simp only [d.adjoint_comp, Rd.e_unitary, GeneratedReading.adjoint_e_inv, d.adjoint_whiskerRight,
        d.adjoint_whiskerLeft, d.adjoint_associator, Category.assoc, Iso.inv_hom_id_assoc,
        MonoidalCategory.whiskerLeft_comp, comp_whiskerRight, MonoidalCategory.whiskerLeft_inv_hom_assoc,
        MonoidalCategory.inv_hom_whiskerRight_assoc]
      rw [reassoc_of% h])
  exact congrArg Subtype.val key

include hl hp in
/-- **The left action absorbs the adjoint of a map** when its reading does. -/
theorem act_absorbL_of_read (h : l ≫ d.adjoint p = l) : P.1ᴴ * act.1 = act.1 := by
  have key : qcomp act ⟨P.1ᴴ, F.adjoint_mem P.2⟩ = act := Palette.reading_G_injective Rd (by
    rw [G_qcomp, Rd.G_adjoint P, hl, hp, Category.assoc, h])
  exact congrArg Subtype.val key

include hr hp in
/-- **The right action absorbs the adjoint of a map** when its reading does. -/
theorem act_absorbR_of_read (h : r ≫ d.adjoint p = r) : P.1ᴴ * ν.1 = ν.1 := by
  have key : qcomp ν ⟨P.1ᴴ, F.adjoint_mem P.2⟩ = ν := Palette.reading_G_injective Rd (by
    rw [G_qcomp, Rd.G_adjoint P, hr, hp, Category.assoc, h])
  exact congrArg Subtype.val key

end Read

namespace Ribbon

variable {q : ℕ} {P : Presentation q}
  {Lf : SymPlGH.Assembly.OrdinaryLift fun x y => P.field.complexEmbedding (Matrix.of P.interaction.table x y)}
  {hdiag : ∀ a, Lf.core a a = 1} {scale : Lf.scale = 1}
  {frt : SymPlGH.FiniteType.OrdinaryFRT (Matrix.of P.interaction.table)}
  {r₀ : ℕ} {hr₀ : Odd r₀} {hrh₀ : r₀ < Lf.period} {hW₀ : ∃ a, liftMoment Lf a r₀ ≠ 0} [NeZero Lf.period]
  (pd : CutPalData Lf hdiag scale frt hr₀ hrh₀ hW₀)

attribute [local instance] karoubiLinear IdempotentCompletion.monoidal
  CompactOpening.karoubi_monoidal_preadditive CompactOpening.karoubi_monoidal_linear

variable {Q : Type u} [Category.{v} Q] [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q]
  [MonoidalPreadditive Q] [MonoidalLinear ℂ Q] {d : MonoidalDagger Q}
  (Rd : GeneratedReading (DaggerKaroubi.monoidalDagger d)
    (statePalette (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀) (physWords Lf hdiag scale frt hr₀ hrh₀ hW₀)))
  [∀ X Y : DaggerKaroubi d.toComplexDagger, FiniteDimensional ℂ (X ⟶ Y)]

open scoped Notation.dK

/-- The adjoint of the projection onto the range of a letter is the inclusion. -/
alias adjoint_cutOutAt := SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.cutOutAt_adjoint_eq

/-- **The read projection of an odd letter at the cut is self-adjoint.** -/
theorem cutRPX_adjoint (o : Bool) (c : CompiledLetter Lf.period) (hc : c = .odd o) :
    (dK).adjoint (cutInclAt pd Rd c _ hc ≫ (Palette.pairOpenR _ _ Rd o ≫ Palette.pairCloseR _ _ Rd o) ≫
      cutOutAt pd Rd c _ hc) =
      cutInclAt pd Rd c _ hc ≫ (Palette.pairOpenR _ _ Rd o ≫ Palette.pairCloseR _ _ Rd o) ≫ cutOutAt pd Rd c _ hc := by
  rw [(dK).adjoint_comp, (dK).adjoint_comp, adjoint_cutOutAt, pairProj_adjoint, Category.assoc]
  subst hc
  rw [show (dK).adjoint (cutInclAt pd Rd (.odd o) (.odd o) rfl) = cutOutAt pd Rd (.odd o) (.odd o) rfl from
    adjoint_cutIncl (pd := pd) (Rd := Rd) (.odd o)]

/-- **The cup of the strand at the cut before the product is the coproduct.** -/
theorem mulCut_cup_coprodL :
    (λ_ _).inv ≫ ((unitCutAt pd Rd _ cutL_even_eq ≫ (dK).adjoint (mulCutAt pd Rd _ cutL_even_eq)) ▷ _) ≫
        (α_ _ _ _).hom ≫ (_ ◁ mulCutAt pd Rd _ cutL_even_eq) = (dK).adjoint (mulCutAt pd Rd _ cutL_even_eq) := by
  calc _ = (λ_ _).inv ≫ (unitCutAt pd Rd _ cutL_even_eq ▷ _) ≫
        (((dK).adjoint (mulCutAt pd Rd _ cutL_even_eq) ▷ _) ≫ (α_ _ _ _).hom ≫
          (_ ◁ mulCutAt pd Rd _ cutL_even_eq)) := by simp only [comp_whiskerRight, Category.assoc]
    _ = (λ_ _).inv ≫ ((unitCutAt pd Rd _ cutL_even_eq ▷ _) ≫ mulCutAt pd Rd _ cutL_even_eq) ≫
        (dK).adjoint (mulCutAt pd Rd _ cutL_even_eq) := by rw [mulCut_frobenius']; simp only [Category.assoc]
    _ = _ := by rw [unitCutAt_mul, Iso.inv_hom_id_assoc]

/-- **The cup of the strand at the cut after the product is the coproduct.** -/
theorem mulCut_cup_coprodR :
    (ρ_ _).inv ≫ (_ ◁ (unitCutAt pd Rd _ cutL_even_eq ≫ (dK).adjoint (mulCutAt pd Rd _ cutL_even_eq))) ≫
        (α_ _ _ _).inv ≫ (mulCutAt pd Rd _ cutL_even_eq ▷ _) = (dK).adjoint (mulCutAt pd Rd _ cutL_even_eq) := by
  calc _ = (ρ_ _).inv ≫ (_ ◁ unitCutAt pd Rd _ cutL_even_eq) ≫
        ((_ ◁ (dK).adjoint (mulCutAt pd Rd _ cutL_even_eq)) ≫ (α_ _ _ _).inv ≫
          (mulCutAt pd Rd _ cutL_even_eq ▷ _)) := by simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
    _ = (ρ_ _).inv ≫ ((_ ◁ unitCutAt pd Rd _ cutL_even_eq) ≫ mulCutAt pd Rd _ cutL_even_eq) ≫
        (dK).adjoint (mulCutAt pd Rd _ cutL_even_eq) := by
          rw [mulCutAt_frobenius pd Rd _ cutL_even_eq]; simp only [Category.assoc]
    _ = _ := by rw [mulCutAt_unit, Iso.inv_hom_id_assoc]

include Rd in
/-- **The left action of the strand on an odd letter at the cut has the laws of a left action** with the read
projection of the letter Lemmas 17.9 and 17.27: associative, unital up to the read projection, Frobenius and
absorbing the read projection. -/
theorem cutLeftActLaws (hRP : ∀ x, pd.RP x = Palette.cutReadProj pd.Z ((compiledLetterIdx Lf.period).symm x))
    (o : Bool) : LeftActLaws pd (actLX pd o) (pd.RP (compiledLetterIdx Lf.period (.odd o))) (mulF pd) (unitF pd) := by
  obtain ⟨R⟩ := nonempty_cutRecordField (P := P) (Lf := Lf) (hdiag := hdiag) (scale := scale) (frt := frt)
    (hr₀ := hr₀) (hrh₀ := hrh₀) (hW₀ := hW₀)
  refine ⟨(cutX_assocL pd Rd o).symm, cutX_unitL pd Rd hRP o, ?_, ?_⟩
  · refine act_frobL_of_read (cutReadingB pd Rd) (G_mulF pd Rd _ R) (G_actLX pd Rd _ R o) ?_
    exact act_frob_left _ _ _ _ _ (cut_leftX_dag_at pd Rd o _ (cutL_eq .even) _ (cutL_eq (.odd o)))
      (cut_leftX_assoc_at pd Rd o _ (cutL_eq .even) _ (cutL_eq (.odd o))) (mulCut_cup_coprodL pd Rd)
  · refine act_absorbL_of_read (cutReadingB pd Rd) (P := cutRPX pd o) (G_actLX pd Rd _ R o)
      (G_cutRPX pd Rd hRP o) ?_
    rw [cutRPX_adjoint pd Rd o _ (cutL_eq (.odd o))]
    exact act_proj_left _ _ _ _ (cut_leftX_unit_at pd Rd o _ (cutL_eq .even) _ (cutL_eq (.odd o)))
      (cut_leftX_assoc_at pd Rd o _ (cutL_eq .even) _ (cutL_eq (.odd o))) (unitCutAt_mul pd Rd _ cutL_even_eq)

include Rd in
/-- **The right action of the strand on an odd letter at the cut has the laws of a right action** with the read
projection of the letter. -/
theorem cut_right_act_laws (hRP : ∀ x, pd.RP x = Palette.cutReadProj pd.Z ((compiledLetterIdx Lf.period).symm x))
    (o : Bool) : RightActLaws pd (actRX pd o) (pd.RP (compiledLetterIdx Lf.period (.odd o))) (mulF pd) (unitF pd) := by
  obtain ⟨R⟩ := nonempty_cutRecordField (P := P) (Lf := Lf) (hdiag := hdiag) (scale := scale) (frt := frt)
    (hr₀ := hr₀) (hrh₀ := hrh₀) (hW₀ := hW₀)
  refine ⟨?_, cutX_unitR pd Rd hRP o, ?_, ?_⟩
  · rw [cutX_assocR pd Rd o, Matrix.mul_assoc, mul_ofEquiv_adj, Matrix.mul_one]
  · refine act_frobR_of_read (cutReadingB pd Rd) (G_mulF pd Rd _ R) (G_actRX pd Rd _ R o) ?_
    exact split_frob_right _ _ _ _ _ (cut_rightX_dag_at pd Rd o _ (cutL_eq .even) _ (cutL_eq (.odd o)))
      (cut_rightX_assoc_at pd Rd o _ (cutL_eq .even) _ (cutL_eq (.odd o))) (mulCut_cup_coprodR pd Rd)
  · refine act_absorbR_of_read (cutReadingB pd Rd) (P := cutRPX pd o) (G_actRX pd Rd _ R o)
      (G_cutRPX pd Rd hRP o) ?_
    rw [cutRPX_adjoint pd Rd o _ (cutL_eq (.odd o))]
    exact act_proj_right _ _ _ _ (cut_rightX_unit_at pd Rd o _ (cutL_eq .even) _ (cutL_eq (.odd o)))
      (cut_rightX_assoc_at pd Rd o _ (cutL_eq .even) _ (cutL_eq (.odd o))) (mulCutAt_unit pd Rd _ cutL_even_eq)

section Generated

variable (T : PhysTagsC Lf hdiag scale frt hr₀ hrh₀ hW₀) {extra : Finset ℂ} (R : PhysRecordField P (physCover T extra))

/-- **The generated left action of a record field on an odd letter is the left action at the cut.** -/
theorem cutActLXG_eq_actLX (o : Bool) (hcu : RoleParity (physRoleOf T R ((physRoles T R).coupon (.cup o))))
    (hca : RoleParity (physRoleOf T R ((physRoles T R).coupon (.cap (!o)))))
    (h₁ : cutSigIn T R (.cup o) = [(physRoles T R).letter .even])
    (h₂ : cutSigOut T R (.cup o) = [(physRoles T R).letter (.odd o), (physRoles T R).letter (.odd (!o))])
    (h₃ : cutSigIn T R (.cap (!o)) = [(physRoles T R).letter (.odd (!o)), (physRoles T R).letter (.odd o)])
    (h₄ : cutSigOut T R (.cap (!o)) = []) :
    cutActLXG pd T R o hcu hca h₁ h₂ h₃ h₄ = actLX pd o := by
  cases o
  · exact congrArg₂ (contract12 cutLt _ _ _ _ (compiledLetterIdx Lf.period .even)
      (compiledLetterIdx Lf.period (.odd false)) (compiledLetterIdx Lf.period (.odd true)) (qIdx_input (.cup false))
      (qIdx_output (.cup false)) (qIdx_input (.cap true)) (qIdx_output (.cap true)))
      (Subtype.ext (gRZ_eq_gRZf T R pd.Z _ hcu)) (Subtype.ext (gRZ_eq_gRZf T R pd.Z _ hca))
  · exact congrArg₂ (contract12 cutLt _ _ _ _ (compiledLetterIdx Lf.period .even)
      (compiledLetterIdx Lf.period (.odd true)) (compiledLetterIdx Lf.period (.odd false)) (qIdx_input (.cup true))
      (qIdx_output (.cup true)) (qIdx_input (.cap false)) (qIdx_output (.cap false)))
      (Subtype.ext (gRZ_eq_gRZf T R pd.Z _ hcu)) (Subtype.ext (gRZ_eq_gRZf T R pd.Z _ hca))

/-- **The generated right action of a record field on an odd letter is the right action at the cut.** -/
theorem cutActRXG_eq_actRX (o : Bool) (h : RoleParity (physRoleOf T R ((physRoles T R).coupon (.split o))))
    (hw₁ : cutSigIn T R (.split o) = [(physRoles T R).letter (.odd o)])
    (hw₂ : cutSigOut T R (.split o) = [(physRoles T R).letter (.odd o), (physRoles T R).letter .even]) :
    cutActRXG pd T R o h hw₁ hw₂ = actRX pd o :=
  congrArg (adj12 cutLt _ _ (compiledLetterIdx Lf.period (.odd o)) (compiledLetterIdx Lf.period (.odd o))
    (compiledLetterIdx Lf.period .even) (qIdx_input (.split o)) (qIdx_output (.split o)))
    (Subtype.ext (gRZ_eq_gRZf T R pd.Z _ h))

include Rd in
/-- **The generated actions of a record field on an odd letter have the laws of left and right actions** with the
read projection of the letter Lemma 17.27: the field `hactX` of the inputs of the records assembly
at the cut. -/
theorem cutXActLaws_of (hRP : ∀ x, pd.RP x = Palette.cutReadProj pd.Z ((compiledLetterIdx Lf.period).symm x))
    (o : Bool) (hs : RoleParity (physRoleOf T R ((physRoles T R).coupon (.split o))))
    (hs₁ : cutSigIn T R (.split o) = [(physRoles T R).letter (.odd o)])
    (hs₂ : cutSigOut T R (.split o) = [(physRoles T R).letter (.odd o), (physRoles T R).letter .even])
    (hcu : RoleParity (physRoleOf T R ((physRoles T R).coupon (.cup o))))
    (hca : RoleParity (physRoleOf T R ((physRoles T R).coupon (.cap (!o)))))
    (h₁ : cutSigIn T R (.cup o) = [(physRoles T R).letter .even])
    (h₂ : cutSigOut T R (.cup o) = [(physRoles T R).letter (.odd o), (physRoles T R).letter (.odd (!o))])
    (h₃ : cutSigIn T R (.cap (!o)) = [(physRoles T R).letter (.odd (!o)), (physRoles T R).letter (.odd o)])
    (h₄ : cutSigOut T R (.cap (!o)) = [])
    (hc : RoleParity (physRoleOf T R ((physRoles T R).coupon .copy)))
    (hr : RoleParity (physRoleOf T R ((physRoles T R).coupon .root)))
    (hw₁ : cutSigIn T R .copy = [(physRoles T R).letter .even])
    (hw₂ : cutSigOut T R .copy = [(physRoles T R).letter .even, (physRoles T R).letter .even])
    (hv₀ : cutSigIn T R .root = []) (hv₁ : cutSigOut T R .root = [(physRoles T R).letter .even]) :
    LeftActLaws pd (cutActLXG pd T R o hcu hca h₁ h₂ h₃ h₄)
        (pd.RP (compiledLetterIdx Lf.period (.odd o))) (cutMulG pd T R hc hw₁ hw₂) (cutUnitG pd T R hr hv₀ hv₁) ∧
      RightActLaws pd (cutActRXG pd T R o hs hs₁ hs₂)
        (pd.RP (compiledLetterIdx Lf.period (.odd o))) (cutMulG pd T R hc hw₁ hw₂) (cutUnitG pd T R hr hv₀ hv₁) := by
  rw [cutActLXG_eq_actLX pd T R o hcu hca h₁ h₂ h₃ h₄, cutActRXG_eq_actRX pd T R o hs hs₁ hs₂,
    cutMulG_eq_mulF pd T R hc hw₁ hw₂, cutUnitG_eq_unitF pd T R hr hv₀ hv₁]
  exact ⟨cutLeftActLaws pd Rd hRP o, cut_right_act_laws pd Rd hRP o⟩

end Generated

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
