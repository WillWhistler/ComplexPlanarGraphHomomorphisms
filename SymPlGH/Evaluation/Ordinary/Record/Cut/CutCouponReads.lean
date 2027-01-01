module

public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutGradeFibre
public import SymPlGH.Evaluation.Ordinary.Palette.StateRecordZCoupons
public import SymPlGH.Evaluation.Ordinary.Palette.StateXComponents
public import SymPlGH.Evaluation.Ordinary.Record.Cut.Notation

/-!
# The readings of the coupon maps at the cut

Theorem 17.23 (for a role `h : S → T` the matrix `i_T h i_S^*` between the whole words, supported
on `p_S, p_T`, is used, and the cup of `A` is the coproduct of the unit), Lemma 17.7.

A presented role of correct parity is a multiple of the expansion of its palette generator (`presRole_expand`), so its
map of the palette with field lines on states is that multiple of the generator, read along the equality of the palette
word of its list of compiled letters with its right-nested word (`physStateGen_eq`), and at every reading it reads as
the multiple of the reading of the generator, between the transports of the objects (`physStateGen_read`). The coupon
map at refined tags of a coupon is that map reindexed to the coordinates of the record, so in the palette of the
assembly at the cut it reads as the reading of the map between the inclusion and the projection of the ranges of its
words (`cutReadingB_G_gRZ`).

On words of compiled letters the inclusions and projections of the ranges are the tensor products of those of the
letters (`wordInclC_tensor`, `wordOutC_tensor`, `wordInclC_empty`, `wordOutC_empty`). So at the cut the copy reads as a
multiple of the adjoint of the product of the strand read in the range of the letter of `A` (`cutReadingB_G_copy`), the
counit as a multiple of the adjoint of its unit (`cutReadingB_G_counit`) and the root as a multiple of its unit
(`cutReadingB_G_root`), between the readings of their words of no, one and two letters.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open CategoryTheory MonoidalCategory
open SymPlGH.Evaluation.Parity SymPlGH.Evaluation.Structural SymPlGH.Decision.Spaces Word
open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Ordinary LabelProp Strand CodeLegs
open SymPlGH.Evaluation.Symmetric SymPlGH.ComplexDagger SymPlGH.CompactOpening SymPlGH.IdempotentCompletion
open SymPlGH.Evaluation.Ordinary.Palette (PLetter RoleParity statePalette stateChartL chartS expandGen
  statePaletteGen stateGenH PalGen lineExtAlph rL roleWord ZChart zIdxS codeFree_ofList recordZReading
  stateZRealization stateZRealization_expands stateZRealization_realize_codeFree)
open PlanarCounting.Statement SymPlGH.GHStatement
open Matrix
open scoped Matrix Kronecker

universe u v

attribute [local instance] karoubiLinear IdempotentCompletion.monoidal
  CompactOpening.karoubi_monoidal_preadditive CompactOpening.karoubi_monoidal_linear

section StateGen

variable {q' : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {M : Matrix (Fin q') (Fin q') K}
  {L : SymPlGH.Assembly.OrdinaryLift fun x y => ι (M x y)} (P' : Palette.PaletteData L)
  {W : Type} (words : W → List (LineLetter L.period))

/-- **A compression by the state charts read along equalities of the words** is the compression read along the same
equalities. -/
theorem compress_cast_eq {X Y X' Y' : Word (PLetter L.period)} (hX : X = X') (hY : Y = Y')
    (E : Matrix (Index (lineExtAlph P' words).dim (rL P' words Y')) (Index (lineExtAlph P' words).dim (rL P' words X'))
      ℂ) :
    (stateChartL P' words Y)ᴴ * E.submatrix
        (Equiv.cast (congrArg (Index (lineExtAlph P' words).dim) (congrArg (rL P' words) hY)))
        (Equiv.cast (congrArg (Index (lineExtAlph P' words).dim) (congrArg (rL P' words) hX))) *
      stateChartL P' words X =
    ((stateChartL P' words Y')ᴴ * E * stateChartL P' words X').submatrix
      (Equiv.cast (congrArg (Index (statePalette P' words).dim) hY))
      (Equiv.cast (congrArg (Index (statePalette P' words).dim) hX)) := by
  subst hX hY
  rfl

end StateGen

variable {q : ℕ} {P : Presentation q}
  {Lf : SymPlGH.Assembly.OrdinaryLift fun x y => P.field.complexEmbedding (Matrix.of P.interaction.table x y)}
  (hdiag : ∀ a, Lf.core a a = 1) (scale : Lf.scale = 1)
  (frt : SymPlGH.FiniteType.OrdinaryFRT (Matrix.of P.interaction.table))
  {r₀ : ℕ} (hr₀ : Odd r₀) (hrh₀ : r₀ < Lf.period) (hW₀ : ∃ a, liftMoment Lf a r₀ ≠ 0)

attribute [local instance] physChargeComm physChargeFintype physChargeDecEq physBlockFintype

open scoped Ribbon.Notation.PD_PW

/-- **The map of the state palette of a presented role of correct parity is a multiple of its palette generator**,
read along the equalities of the palette words of its lists of compiled letters with its right-nested words
(Lemma 17.7 and Theorem 17.23). -/
theorem physStateGen_eq_of (k : CompiledRole Lf.period (PhysBlock Lf hdiag scale frt hr₀ hrh₀ hW₀))
    (hk : RoleParity k) (s : ℂ)
    (h : (Palette.presRoleMat (PD) (PW) P.field k).submatrix ⇑(Palette.wordTransport (PD) (PW) (k.output (PW))).symm
        ⇑(Palette.wordTransport (PD) (PW) k.input).symm = s • expandGen (PD) (PW) (PalGen.role k hk)) :
    (stateGenMat (PD) (PW) (physσ Lf) (presDim Lf.period (physDimC Lf hdiag scale frt hr₀ hrh₀ hW₀))
        (physLetterIdx Lf hdiag scale frt hr₀ hrh₀ hW₀) (k.input.map (compiledLetterIdx Lf.period))
        ((k.output (PW)).map (compiledLetterIdx Lf.period)) (physPres Lf hdiag scale frt hr₀ hrh₀ hW₀ k)).1 =
      ((stateChartL (PD) (PW) (roleWord (k.output (PW))))ᴴ *
          (s • (statePaletteGen (PD) (PW) (PalGen.role k hk)).1) * stateChartL (PD) (PW) (roleWord k.input)).submatrix
        (Equiv.cast (congrArg (Index (statePalette (PD) (PW)).dim) (ofList_physσ_map Lf (k.output (PW)))))
        (Equiv.cast (congrArg (Index (statePalette (PD) (PW)).dim) (ofList_physσ_map Lf k.input))) := by
  rw [← compress_cast_eq (PD) (PW) (ofList_physσ_map Lf k.input) (ofList_physσ_map Lf (k.output (PW)))]
  unfold stateGenMat
  rw [dite_eq_left (physPres_real_mem Lf hdiag scale frt hr₀ hrh₀ hW₀ k hk)]
  change _ * _ * _ = _
  congr 2
  change _ = (s • expandGen (PD) (PW) (PalGen.role k hk)).submatrix _ _
  rw [← h]
  ext y x
  simp only [Matrix.submatrix_apply]
  rw [stateRealIdx_physLetterIdx, stateRealIdx_physLetterIdx]
  exact congrArg₂ (fun a b => physPres Lf hdiag scale frt hr₀ hrh₀ hW₀ k a b)
    (wordTransport_symm Lf hdiag scale frt hr₀ hrh₀ hW₀ (PW) _ y).symm
    (wordTransport_symm Lf hdiag scale frt hr₀ hrh₀ hW₀ (PW) _ x).symm

/-- **The map of the state palette of a presented role of correct parity is a multiple of its palette generator**,
for some scale. -/
theorem physStateGen_eq (k : CompiledRole Lf.period (PhysBlock Lf hdiag scale frt hr₀ hrh₀ hW₀)) (hk : RoleParity k) :
    ∃ s : ℂ, (stateGenMat (PD) (PW) (physσ Lf) (presDim Lf.period (physDimC Lf hdiag scale frt hr₀ hrh₀ hW₀))
        (physLetterIdx Lf hdiag scale frt hr₀ hrh₀ hW₀) (k.input.map (compiledLetterIdx Lf.period))
        ((k.output (PW)).map (compiledLetterIdx Lf.period)) (physPres Lf hdiag scale frt hr₀ hrh₀ hW₀ k)).1 =
      ((stateChartL (PD) (PW) (roleWord (k.output (PW))))ᴴ *
          (s • (statePaletteGen (PD) (PW) (PalGen.role k hk)).1) * stateChartL (PD) (PW) (roleWord k.input)).submatrix
        (Equiv.cast (congrArg (Index (statePalette (PD) (PW)).dim) (ofList_physσ_map Lf (k.output (PW)))))
        (Equiv.cast (congrArg (Index (statePalette (PD) (PW)).dim) (ofList_physσ_map Lf k.input))) :=
  let ⟨s, h⟩ := Palette.presRole_expand (PD) (PW) P.field k hk
  ⟨s, physStateGen_eq_of hdiag scale frt hr₀ hrh₀ hW₀ k hk s h⟩

section Reading

variable {Q : Type u} [Category.{v} Q] [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q]
  [MonoidalPreadditive Q] [MonoidalLinear ℂ Q] {d : MonoidalDagger Q}
  (Rs : GeneratedReading d (statePalette (PD) (PW)))

/-- **At every reading the map of the state palette of a presented role of correct parity is a multiple of the
reading of its palette generator**, between the transports of the objects along the equalities of its words. -/
theorem physStateGen_read_of (k : CompiledRole Lf.period (PhysBlock Lf hdiag scale frt hr₀ hrh₀ hW₀))
    (hk : RoleParity k) (s : ℂ)
    (h₀ : (Palette.presRoleMat (PD) (PW) P.field k).submatrix ⇑(Palette.wordTransport (PD) (PW) (k.output (PW))).symm
        ⇑(Palette.wordTransport (PD) (PW) k.input).symm = s • expandGen (PD) (PW) (PalGen.role k hk)) :
    Rs.G (stateGenMat (PD) (PW) (physσ Lf) (presDim Lf.period (physDimC Lf hdiag scale frt hr₀ hrh₀ hW₀))
        (physLetterIdx Lf hdiag scale frt hr₀ hrh₀ hW₀) (k.input.map (compiledLetterIdx Lf.period))
        ((k.output (PW)).map (compiledLetterIdx Lf.period)) (physPres Lf hdiag scale frt hr₀ hrh₀ hW₀ k)) =
      s • (eqToHom (congrArg Rs.w (ofList_physσ_map Lf k.input)) ≫
        Rs.G (stateGenH (PD) (PW) (statePaletteGen (PD) (PW) (PalGen.role k hk))) ≫
          eqToHom (congrArg Rs.w (ofList_physσ_map Lf (k.output (PW)))).symm) := by
  have h := physStateGen_eq_of hdiag scale frt hr₀ hrh₀ hW₀ k hk s h₀
  have hm : (s • stateGenH (PD) (PW) (statePaletteGen (PD) (PW) (PalGen.role k hk))).1 =
      (stateChartL (PD) (PW) (roleWord (k.output (PW))))ᴴ *
        (s • (statePaletteGen (PD) (PW) (PalGen.role k hk)).1) * stateChartL (PD) (PW) (roleWord k.input) := by
    rw [Submodule.coe_smul]
    change s • ((stateChartL (PD) (PW) (roleWord (k.output (PW))))ᴴ *
      (statePaletteGen (PD) (PW) (PalGen.role k hk)).1 * stateChartL (PD) (PW) (roleWord k.input)) = _
    rw [Matrix.mul_smul, Matrix.smul_mul]
  calc _ = eqToHom (congrArg Rs.w (ofList_physσ_map Lf k.input)) ≫
        Rs.G (s • stateGenH (PD) (PW) (statePaletteGen (PD) (PW) (PalGen.role k hk))) ≫
          eqToHom (congrArg Rs.w (ofList_physσ_map Lf (k.output (PW)))).symm :=
      Rs.G_cast (ofList_physσ_map Lf k.input) (ofList_physσ_map Lf (k.output (PW))) _ _
        (h.trans (congrArg (fun N => Matrix.submatrix N _ _) hm.symm)) _
    _ = _ := by rw [Rs.G_smul, Linear.smul_comp, Linear.comp_smul]

end Reading

namespace Ribbon

variable {hdiag scale frt hr₀ hrh₀ hW₀} [NeZero Lf.period] (pd : CutPalData Lf hdiag scale frt hr₀ hrh₀ hW₀)
  {Q : Type u} [Category.{v} Q] [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q]
  [MonoidalPreadditive Q] [MonoidalLinear ℂ Q] {d : MonoidalDagger Q}
  (Rd : GeneratedReading (DaggerKaroubi.monoidalDagger d) (statePalette (PD) (PW)))
  (T : PhysTagsC Lf hdiag scale frt hr₀ hrh₀ hW₀) {extra : Finset ℂ} (R : PhysRecordField P (physCover T extra))

/-- The reading of the realization of the input word of a coupon is the reading of the right-nested input word of its
role. -/
theorem cutIn_eq (c : Fin (physTables T R).signature.coupons) :
    Rd.w ((stateZRealization (PD) (PW) pd.Z).realize
        (ofList (someL (physLetterT T R)) ((physTables T R).signature.input c))) =
      Rd.w (roleWord (physRoleOf T R c).input) :=
  (congrArg Rd.w (stateZRealization_realize_codeFree pd.Z _ (codeFree_ofList (physLetterT T R) _))).trans
    (congrArg Rd.w (ofList_physσ_map Lf (physRoleOf T R c).input))

/-- The reading of the realization of the output word of a coupon is the reading of the right-nested output word of
its role. -/
theorem cutOut_eq (c : Fin (physTables T R).signature.coupons) :
    Rd.w ((stateZRealization (PD) (PW) pd.Z).realize
        (ofList (someL (physLetterT T R)) ((physTables T R).signature.output c))) =
      Rd.w (roleWord ((physRoleOf T R c).output (PW))) :=
  (congrArg Rd.w (stateZRealization_realize_codeFree pd.Z _ (codeFree_ofList (physLetterT T R) _))).trans
    (congrArg Rd.w (ofList_physσ_map Lf ((physRoleOf T R c).output (PW))))

/-- **The coupon map at refined tags of a coupon of correct parity reads in the palette of the assembly at the cut as a
multiple of the reading of the palette generator of its role** (Lemma 17.27), between the inclusion of the range of its
input word and the projection onto the range of its output word, along the equalities of the words. -/
theorem cutReadingB_G_gRZ_of (c : Fin (physTables T R).signature.coupons) (h : RoleParity (physRoleOf T R c)) (s : ℂ)
    (h₀ : (Palette.presRoleMat (PD) (PW) P.field (physRoleOf T R c)).submatrix
        ⇑(Palette.wordTransport (PD) (PW) ((physRoleOf T R c).output (PW))).symm
        ⇑(Palette.wordTransport (PD) (PW) (physRoleOf T R c).input).symm =
      s • expandGen (PD) (PW) (PalGen.role (physRoleOf T R c) h)) :
    (cutReadingB pd Rd).G ⟨gRZ T R pd.Z c h, (gRZ_rRealB pd T R c h).mem⟩ =
      s • (Rd.rangeIncl (stateZRealization (PD) (PW) pd.Z) (stateZRealization_expands pd.Z) _ ≫
        eqToHom (cutIn_eq pd Rd T R c) ≫
          Rd.G (stateGenH (PD) (PW) (statePaletteGen (PD) (PW) (PalGen.role (physRoleOf T R c) h))) ≫
            eqToHom (cutOut_eq pd Rd T R c).symm ≫
              Rd.rangeOut (stateZRealization (PD) (PW) pd.Z) (stateZRealization_expands pd.Z) _) := by
  have hs := physStateGen_read_of hdiag scale frt hr₀ hrh₀ hW₀ Rd (physRoleOf T R c) h s h₀
  have hA := Palette.recordZReading_G_reindex pd.Z Rd (codeFree_ofList (physLetterT T R) _)
    (codeFree_ofList (physLetterT T R) _)
    (stateGenMat (PD) (PW) (someL (physLetterT T R)) (physTables T R).dim (physLetterIdxT T R)
      ((physTables T R).signature.input c) ((physTables T R).signature.output c) (physMatC T R c))
    (subPalette_homSpan_le _ _ _ _ _ (gRZ_rRealB pd T R c h).mem)
  have hX : ofList (someL (physLetterT T R)) ((physTables T R).signature.input c) =
      roleWord (physRoleOf T R c).input := ofList_physσ_map Lf (physRoleOf T R c).input
  have hY : ofList (someL (physLetterT T R)) ((physTables T R).signature.output c) =
      roleWord ((physRoleOf T R c).output (PW)) := ofList_physσ_map Lf ((physRoleOf T R c).output (PW))
  have hs' : Rd.G (stateGenMat (PD) (PW) (someL (physLetterT T R)) (physTables T R).dim (physLetterIdxT T R)
      ((physTables T R).signature.input c) ((physTables T R).signature.output c) (physMatC T R c)) =
      s • (eqToHom (congrArg Rd.w hX) ≫
        Rd.G (stateGenH (PD) (PW) (statePaletteGen (PD) (PW) (PalGen.role (physRoleOf T R c) h))) ≫
          eqToHom (congrArg Rd.w hY).symm) := by
    have e : physMatC T R c = physPres Lf hdiag scale frt hr₀ hrh₀ hW₀ (physRoleOf T R c) := physTables_mat_map T R c
    rw [e]
    exact hs
  refine hA.trans ?_
  rw [hs']
  simp only [Linear.comp_smul, Linear.smul_comp, Category.assoc, eqToHom_trans_assoc]
  rfl

/-- The coupon map at refined tags reads as a multiple of the reading of its palette generator, for some scale. -/
theorem cutReadingB_G_gRZ (c : Fin (physTables T R).signature.coupons) (h : RoleParity (physRoleOf T R c)) :
    ∃ s : ℂ, (cutReadingB pd Rd).G ⟨gRZ T R pd.Z c h, (gRZ_rRealB pd T R c h).mem⟩ =
      s • (Rd.rangeIncl (stateZRealization (PD) (PW) pd.Z) (stateZRealization_expands pd.Z) _ ≫
        eqToHom (cutIn_eq pd Rd T R c) ≫
          Rd.G (stateGenH (PD) (PW) (statePaletteGen (PD) (PW) (PalGen.role (physRoleOf T R c) h))) ≫
            eqToHom (cutOut_eq pd Rd T R c).symm ≫
              Rd.rangeOut (stateZRealization (PD) (PW) pd.Z) (stateZRealization_expands pd.Z) _) :=
  let ⟨s, h₀⟩ := Palette.presRole_expand (PD) (PW) P.field (physRoleOf T R c) h
  ⟨s, cutReadingB_G_gRZ_of pd Rd T R c h s h₀⟩

section Forms

variable [∀ X Y : DaggerKaroubi d.toComplexDagger, FiniteDimensional ℂ (X ⟶ Y)]

local notation "Rz" => cutReadingB pd Rd

/-- **The inclusion of the range of a word of compiled letters at the cut** into the reading of the word. -/
abbrev wordInclC (X : Word (PLetter Lf.period)) (hX : Palette.codeFree X) : (Rz).w X ⟶ Rd.w X :=
  Palette.inclW pd.Z Rd X hX

/-- **The projection of the reading of a word of compiled letters onto its range at the cut.** -/
abbrev wordOutC (X : Word (PLetter Lf.period)) (hX : Palette.codeFree X) : Rd.w X ⟶ (Rz).w X :=
  Palette.outW pd.Z Rd X hX

/-- The coupon inclusion of a tensor word is the tensor product of the inclusions, conjugated by
    the tensorators. -/
theorem wordInclC_tensor (X Y : Word (PLetter Lf.period)) (hX : Palette.codeFree X) (hY : Palette.codeFree Y) :
    wordInclC pd Rd (.tensor X Y) ⟨hX, hY⟩ = ((Rz).e X Y).hom ≫ (wordInclC pd Rd X hX ⊗ₘ wordInclC pd Rd Y hY) ≫
        (Rd.e X Y).inv :=
  Palette.inclW_tensor pd.Z Rd X Y hX hY

/-- The coupon outclusion of a tensor word is the tensor product of the outclusions, conjugated by
    the tensorators. -/
theorem wordOutC_tensor (X Y : Word (PLetter Lf.period)) (hX : Palette.codeFree X) (hY : Palette.codeFree Y) :
    wordOutC pd Rd (.tensor X Y) ⟨hX, hY⟩ = (Rd.e X Y).hom ≫ (wordOutC pd Rd X hX ⊗ₘ wordOutC pd Rd Y hY) ≫
        ((Rz).e X Y).inv :=
  Palette.outW_tensor pd.Z Rd X Y hX hY

/-- The coupon inclusion of the empty word is the composite of the unit isomorphisms. -/
theorem wordInclC_empty : wordInclC pd Rd .empty trivial = (Rz).e₀.hom ≫ Rd.e₀.inv :=
  Palette.inclW_empty pd.Z Rd

/-- The coupon outclusion of the empty word is the composite of the unit isomorphisms. -/
theorem wordOutC_empty : wordOutC pd Rd .empty trivial = Rd.e₀.hom ≫ (Rz).e₀.inv :=
  Palette.outW_empty pd.Z Rd

/-- The coupon inclusion of a letter is its cut inclusion. -/
theorem wordInclC_letter (c : CompiledLetter Lf.period) :
    wordInclC pd Rd (.letter (some c)) (Option.some_ne_none _) = cutIncl pd Rd c :=
  Category.comp_id _

/-- The coupon outclusion of a letter is its cut outclusion. -/
theorem wordOutC_letter (c : CompiledLetter Lf.period) :
    wordOutC pd Rd (.letter (some c)) (Option.some_ne_none _) = cutOut pd Rd c :=
  Category.id_comp _

/-- **The copy read between the ranges of the words of a letter equal to `A`** is the adjoint of the product of the
strand read in the range, between the readings of the words of one and two letters. -/
theorem cutCopy_form_at (c : CompiledLetter Lf.period) (hc : c = .even)
    (e1 : Rd.w ((stateZRealization (PD) (PW) pd.Z).realize (.tensor (.letter (some c)) .empty)) =
      Rd.w (.tensor (.letter (some CompiledLetter.even)) .empty))
    (e2 : Rd.w (.tensor (.letter (some CompiledLetter.even)) (.tensor (.letter (some CompiledLetter.even)) .empty)) =
      Rd.w ((stateZRealization (PD) (PW) pd.Z).realize (.tensor (.letter (some c)) (.tensor (.letter (some c))
          .empty)))) :
    Rd.rangeIncl (stateZRealization (PD) (PW) pd.Z) (stateZRealization_expands pd.Z) (.tensor (.letter (some c))
        .empty) ≫
        eqToHom e1 ≫ Rd.G (stateGenH (PD) (PW) (Palette.copyGenS (PD) (PW))) ≫ eqToHom e2 ≫
          Rd.rangeOut (stateZRealization (PD) (PW) pd.Z) (stateZRealization_expands pd.Z)
            (.tensor (.letter (some c)) (.tensor (.letter (some c)) .empty)) =
      ((Rz).e _ _ ≪≫ whiskerLeftIso _ (Rz).e₀ ≪≫ ρ_ _).hom ≫
        (DaggerKaroubi.monoidalDagger d).adjoint (mulCutAt pd Rd c hc) ≫
        ((Rz).e _ _ ≪≫ whiskerLeftIso _ ((Rz).e _ _ ≪≫ whiskerLeftIso _ (Rz).e₀ ≪≫ ρ_ _)).inv := by
  subst hc
  have hi : Rd.rangeIncl (stateZRealization (PD) (PW) pd.Z) (stateZRealization_expands pd.Z) (.tensor (.letter (some
      CompiledLetter.even)) .empty) ≫ eqToHom e1 =
      wordInclC pd Rd (.tensor (.letter (some CompiledLetter.even)) .empty) ⟨Option.some_ne_none _, trivial⟩ := rfl
  have ho : eqToHom e2 ≫
      Rd.rangeOut (stateZRealization (PD) (PW) pd.Z) (stateZRealization_expands pd.Z) (.tensor (.letter (some
      CompiledLetter.even)) (.tensor (.letter (some CompiledLetter.even)) .empty)) =
      wordOutC pd Rd (.tensor (.letter (some CompiledLetter.even)) (.tensor (.letter (some CompiledLetter.even))
          .empty)) ⟨Option.some_ne_none _, Option.some_ne_none _, trivial⟩ := rfl
  have hm : mulCutAt pd Rd .even rfl =
      (cutIncl pd Rd .even ⊗ₘ cutIncl pd Rd .even) ≫ Palette.mulReadA _ _ Rd ≫ cutOut pd Rd .even := rfl
  rw [← Category.assoc, hi, ho, Palette.copyRead_eq, hm,
    wordInclC_tensor pd Rd (.letter (some CompiledLetter.even)) .empty (Option.some_ne_none _) trivial,
        wordInclC_empty, wordInclC_letter,
    wordOutC_tensor pd Rd (.letter (some CompiledLetter.even)) (.tensor (.letter (some CompiledLetter.even)) .empty)
        (Option.some_ne_none _) ⟨Option.some_ne_none _, trivial⟩,
    wordOutC_tensor pd Rd (.letter (some CompiledLetter.even)) .empty (Option.some_ne_none _) trivial, wordOutC_empty,
        wordOutC_letter]
  simp only [Palette.strandOneIso, Iso.trans_hom, Iso.trans_inv, whiskerLeftIso_hom, whiskerLeftIso_inv,
    Category.assoc]
  refine (Palette.copy_coherence ((Rz).e _ _) (Rd.e _ _) (Rz).e₀ Rd.e₀ ((Rz).e _ _) (Rd.e _ _)
    (cutIncl pd Rd .even) (cutOut pd Rd .even)
    ((DaggerKaroubi.monoidalDagger d).adjoint (Palette.mulReadA _ _ Rd))).trans ?_
  have hI : (DaggerKaroubi.monoidalDagger d).adjoint (cutIncl pd Rd .even) = cutOut pd Rd .even :=
    GeneratedReading.adjoint_rangeIncl (stateZRealization (PD) (PW) pd.Z) (stateZRealization_expands pd.Z) Rd _
  have hO : (DaggerKaroubi.monoidalDagger d).adjoint (cutOut pd Rd .even) = cutIncl pd Rd .even :=
    GeneratedReading.adjoint_rangeOut (stateZRealization (PD) (PW) pd.Z) (stateZRealization_expands pd.Z) Rd _
  simp only [(DaggerKaroubi.monoidalDagger d).adjoint_comp, Palette.adjoint_tensorHom_monoidal, hI, hO,
    Category.assoc]

/-- **The counit read between the ranges of the words of a letter equal to `A`** is the adjoint of the unit of the
strand read in the range, from the reading of the word of one letter. -/
theorem cutCounit_form_at (c : CompiledLetter Lf.period) (hc : c = .even)
    (e1 : Rd.w ((stateZRealization (PD) (PW) pd.Z).realize (.tensor (.letter (some c)) .empty)) =
        Rd.w (.tensor (.letter (some CompiledLetter.even)) .empty))
    (e2 : Rd.w .empty = Rd.w ((stateZRealization (PD) (PW) pd.Z).realize .empty)) :
    Rd.rangeIncl (stateZRealization (PD) (PW) pd.Z) (stateZRealization_expands pd.Z) (.tensor (.letter (some c))
        .empty) ≫ eqToHom e1 ≫
        Rd.G (stateGenH (PD) (PW) (Palette.counitGenS (PD) (PW))) ≫ eqToHom e2 ≫
            Rd.rangeOut (stateZRealization (PD) (PW) pd.Z) (stateZRealization_expands pd.Z) .empty =
      ((Rz).e _ _ ≪≫ whiskerLeftIso _ (Rz).e₀ ≪≫ ρ_ _).hom ≫
        (DaggerKaroubi.monoidalDagger d).adjoint (unitCutAt pd Rd c hc) ≫ (Rz).e₀.inv := by
  subst hc
  have hi : Rd.rangeIncl (stateZRealization (PD) (PW) pd.Z) (stateZRealization_expands pd.Z) (.tensor (.letter (some
      CompiledLetter.even)) .empty) ≫ eqToHom e1 =
      wordInclC pd Rd (.tensor (.letter (some CompiledLetter.even)) .empty) ⟨Option.some_ne_none _, trivial⟩ := rfl
  have ho : eqToHom e2 ≫
      Rd.rangeOut (stateZRealization (PD) (PW) pd.Z) (stateZRealization_expands pd.Z) .empty =
      wordOutC pd Rd .empty trivial := rfl
  have hu : unitCutAt pd Rd .even rfl = Palette.unitReadA _ _ Rd ≫ cutOut pd Rd .even := rfl
  rw [← Category.assoc, hi, ho, Palette.counitRead_eq, hu,
    wordInclC_tensor pd Rd (.letter (some CompiledLetter.even)) .empty (Option.some_ne_none _) trivial,
        wordInclC_empty, wordInclC_letter,
    wordOutC_empty]
  simp only [Palette.strandOneIso, Iso.trans_hom, whiskerLeftIso_hom, Category.assoc]
  refine (Palette.counit_coherence ((Rz).e _ _) (Rd.e _ _) (Rz).e₀ Rd.e₀ (cutIncl pd Rd .even)
    ((DaggerKaroubi.monoidalDagger d).adjoint (Palette.unitReadA _ _ Rd))).trans ?_
  have hO : (DaggerKaroubi.monoidalDagger d).adjoint (cutOut pd Rd .even) = cutIncl pd Rd .even :=
    GeneratedReading.adjoint_rangeOut (stateZRealization (PD) (PW) pd.Z) (stateZRealization_expands pd.Z) Rd _
  simp only [(DaggerKaroubi.monoidalDagger d).adjoint_comp, hO, Category.assoc]

/-- **The root read between the ranges of the words of a letter equal to `A`** is the unit of the strand read in the
range, to the reading of the word of one letter. -/
theorem cutRoot_form_at (c : CompiledLetter Lf.period) (hc : c = .even)
    (e1 : Rd.w ((stateZRealization (PD) (PW) pd.Z).realize .empty) = Rd.w .empty)
    (e2 : Rd.w (.tensor (.letter (some CompiledLetter.even)) .empty) =
        Rd.w ((stateZRealization (PD) (PW) pd.Z).realize (.tensor (.letter (some c)) .empty))) :
    Rd.rangeIncl (stateZRealization (PD) (PW) pd.Z) (stateZRealization_expands pd.Z) .empty ≫ eqToHom e1 ≫
        Rd.G (stateGenH (PD) (PW) (Palette.rootGenS (PD) (PW))) ≫
        eqToHom e2 ≫ Rd.rangeOut (stateZRealization (PD) (PW) pd.Z) (stateZRealization_expands pd.Z) (.tensor (.letter
            (some c)) .empty) =
      (Rz).e₀.hom ≫ unitCutAt pd Rd c hc ≫ ((Rz).e _ _ ≪≫ whiskerLeftIso _ (Rz).e₀ ≪≫ ρ_ _).inv := by
  subst hc
  have hi : Rd.rangeIncl (stateZRealization (PD) (PW) pd.Z) (stateZRealization_expands pd.Z) .empty ≫
      eqToHom e1 = wordInclC pd Rd .empty trivial := rfl
  have ho : eqToHom e2 ≫
      Rd.rangeOut (stateZRealization (PD) (PW) pd.Z) (stateZRealization_expands pd.Z) (.tensor (.letter (some
      CompiledLetter.even)) .empty) =
      wordOutC pd Rd (.tensor (.letter (some CompiledLetter.even)) .empty) ⟨Option.some_ne_none _, trivial⟩ := rfl
  have hu : unitCutAt pd Rd .even rfl = Palette.unitReadA _ _ Rd ≫ cutOut pd Rd .even := rfl
  rw [← Category.assoc, hi, ho, Palette.rootRead_eq, hu,
    wordOutC_tensor pd Rd (.letter (some CompiledLetter.even)) .empty (Option.some_ne_none _) trivial,
        wordInclC_empty, wordOutC_letter,
    wordOutC_empty]
  simp only [Palette.strandOneIso, Iso.trans_inv, whiskerLeftIso_inv, Category.assoc]
  refine (Palette.root_coherence ((Rz).e _ _) (Rd.e _ _) (Rz).e₀ Rd.e₀ (cutOut pd Rd .even)
    (Palette.unitReadA _ _ Rd)).trans ?_
  simp only [Category.assoc]

end Forms

section Coupons

variable [∀ X Y : DaggerKaroubi d.toComplexDagger, FiniteDimensional ℂ (X ⟶ Y)] {extra' : Finset ℂ}
  (R' : PhysRecordField P (physCover T extra'))

local notation "Rz" => cutReadingB pd Rd

/-- At the cut, the copy coupon reads as a multiple of the copy of the strand. -/
theorem cutCopy_form_list (w₁ w₂ : List (Fin (physTables T R').letters))
    (hw₁ : w₁ = [(physRoles T R').letter .even])
    (hw₂ : w₂ = [(physRoles T R').letter .even, (physRoles T R').letter .even])
    (k : CompiledRole Lf.period (PhysBlock Lf hdiag scale frt hr₀ hrh₀ hW₀)) (hk : k = .copy) (hpar : RoleParity k)
    (e1 : Rd.w ((stateZRealization (PD) (PW) pd.Z).realize (ofList (someL (physLetterT T R')) w₁)) =
        Rd.w (roleWord k.input))
    (e2 : Rd.w (roleWord (k.output (PW))) =
        Rd.w ((stateZRealization (PD) (PW) pd.Z).realize (ofList (someL (physLetterT T R')) w₂))) :
    Rd.rangeIncl (stateZRealization (PD) (PW) pd.Z) (stateZRealization_expands pd.Z) (ofList (someL (physLetterT T
        R')) w₁) ≫ eqToHom e1 ≫
        Rd.G (stateGenH (PD) (PW) (statePaletteGen (PD) (PW) (PalGen.role k hpar))) ≫ eqToHom e2 ≫
          Rd.rangeOut (stateZRealization (PD) (PW) pd.Z) (stateZRealization_expands pd.Z) (ofList (someL (physLetterT
              T R')) w₂) =
      (wordOne (Rz) (someL (physLetterT T R')) w₁ _ hw₁).hom ≫ (DaggerKaroubi.monoidalDagger d).adjoint (mulCut pd Rd) ≫
        (wordTwo (Rz) (someL (physLetterT T R')) w₂ _ _ hw₂).inv := by
  subst hw₁ hw₂ hk
  exact cutCopy_form_at pd Rd _ cutL_even_eq e1 e2

/-- At the cut, the counit coupon reads as a multiple of the counit of the strand. -/
theorem cutCounit_form_list (w₁ w₂ : List (Fin (physTables T R').letters))
    (hw₁ : w₁ = [(physRoles T R').letter .even]) (hw₂ : w₂ = [])
    (k : CompiledRole Lf.period (PhysBlock Lf hdiag scale frt hr₀ hrh₀ hW₀)) (hk : k = .counit) (hpar : RoleParity k)
    (e1 : Rd.w ((stateZRealization (PD) (PW) pd.Z).realize (ofList (someL (physLetterT T R')) w₁)) =
        Rd.w (roleWord k.input))
    (e2 : Rd.w (roleWord (k.output (PW))) =
        Rd.w ((stateZRealization (PD) (PW) pd.Z).realize (ofList (someL (physLetterT T R')) w₂))) :
    Rd.rangeIncl (stateZRealization (PD) (PW) pd.Z) (stateZRealization_expands pd.Z) (ofList (someL (physLetterT T
        R')) w₁) ≫ eqToHom e1 ≫
        Rd.G (stateGenH (PD) (PW) (statePaletteGen (PD) (PW) (PalGen.role k hpar))) ≫ eqToHom e2 ≫
          Rd.rangeOut (stateZRealization (PD) (PW) pd.Z) (stateZRealization_expands pd.Z) (ofList (someL (physLetterT
              T R')) w₂) =
      (wordOne (Rz) (someL (physLetterT T R')) w₁ _ hw₁).hom ≫
          (DaggerKaroubi.monoidalDagger d).adjoint (unitCut pd Rd) ≫
        (wordZero (Rz) (someL (physLetterT T R')) w₂ hw₂).inv := by
  subst hw₁ hw₂ hk
  exact cutCounit_form_at pd Rd _ cutL_even_eq e1 e2

/-- At the cut, the root coupon reads as a multiple of the unit of the strand. -/
theorem cutRoot_form_list (w₁ w₂ : List (Fin (physTables T R').letters))
    (hw₁ : w₁ = []) (hw₂ : w₂ = [(physRoles T R').letter .even])
    (k : CompiledRole Lf.period (PhysBlock Lf hdiag scale frt hr₀ hrh₀ hW₀)) (hk : k = .root) (hpar : RoleParity k)
    (e1 : Rd.w ((stateZRealization (PD) (PW) pd.Z).realize (ofList (someL (physLetterT T R')) w₁)) =
        Rd.w (roleWord k.input))
    (e2 : Rd.w (roleWord (k.output (PW))) =
        Rd.w ((stateZRealization (PD) (PW) pd.Z).realize (ofList (someL (physLetterT T R')) w₂))) :
    Rd.rangeIncl (stateZRealization (PD) (PW) pd.Z) (stateZRealization_expands pd.Z) (ofList (someL (physLetterT T
        R')) w₁) ≫ eqToHom e1 ≫
        Rd.G (stateGenH (PD) (PW) (statePaletteGen (PD) (PW) (PalGen.role k hpar))) ≫ eqToHom e2 ≫
          Rd.rangeOut (stateZRealization (PD) (PW) pd.Z) (stateZRealization_expands pd.Z) (ofList (someL (physLetterT
              T R')) w₂) =
      (wordZero (Rz) (someL (physLetterT T R')) w₁ hw₁).hom ≫ unitCut pd Rd ≫
          (wordOne (Rz) (someL (physLetterT T R')) w₂ _ hw₂).inv := by
  subst hw₁ hw₂ hk
  exact cutRoot_form_at pd Rd _ cutL_even_eq e1 e2

/-- **The presented roles of the copy, the counit and the root are their expanded generators** (scale `1`). -/
theorem presRole_one_of (k : CompiledRole Lf.period (PhysBlock Lf hdiag scale frt hr₀ hrh₀ hW₀)) (hk : RoleParity k)
    (e : k = .copy ∨ k = .counit ∨ k = .root) :
    (Palette.presRoleMat (PD) (PW) P.field k).submatrix ⇑(Palette.wordTransport (PD) (PW) (k.output (PW))).symm
        ⇑(Palette.wordTransport (PD) (PW) k.input).symm = (1 : ℂ) • expandGen (PD) (PW) (PalGen.role k hk) := by
  rcases e with e | e | e <;> subst e
  · exact Palette.presRole_copy (PD) (PW) P.field hk
  · exact Palette.presRole_counit (PD) (PW) P.field hk
  · exact Palette.presRole_root (PD) (PW) P.field hk

/-- **The copy at the cut reads as the adjoint of the product of the strand**, read in the range of the letter of `A`,
between the readings of its words of one and two letters. -/
theorem cutReadingB_G_copy_one (h : RoleParity (physRoleOf T R' ((physRoles T R').coupon .copy))) :
    (Rz).G ⟨gRZ T R' pd.Z ((physRoles T R').coupon .copy) h, (gRZ_rRealB pd T R' _ h).mem⟩ =
      (wordOne (Rz) (someL (physLetterT T R')) _ _ (cutSigIn_copy T R')).hom ≫
        (DaggerKaroubi.monoidalDagger d).adjoint (mulCut pd Rd) ≫
          (wordTwo (Rz) (someL (physLetterT T R')) _ _ _ (cutSigOut_copy T R')).inv :=
  (cutReadingB_G_gRZ_of pd Rd T R' _ h 1
    (presRole_one_of _ h (Or.inl (physRoles_roleOf_coupon T R' .copy)))).trans
    ((congrArg ((1 : ℂ) • ·) (cutCopy_form_list pd Rd T R' _ _ (cutSigIn_copy T R') (cutSigOut_copy T R')
      _ (physRoles_roleOf_coupon T R' .copy) h _ _)).trans (one_smul _ _))

/-- **The counit at the cut reads as the adjoint of the unit of the strand**, from the reading of its word of one
letter `A`. -/
theorem cutReadingB_G_counit_one (h : RoleParity (physRoleOf T R' ((physRoles T R').coupon .counit))) :
    (Rz).G ⟨gRZ T R' pd.Z ((physRoles T R').coupon .counit) h, (gRZ_rRealB pd T R' _ h).mem⟩ =
      (wordOne (Rz) (someL (physLetterT T R')) _ _ (cutSigIn_counit T R')).hom ≫
        (DaggerKaroubi.monoidalDagger d).adjoint (unitCut pd Rd) ≫
          (wordZero (Rz) (someL (physLetterT T R')) _ (cutSigOut_counit T R')).inv :=
  (cutReadingB_G_gRZ_of pd Rd T R' _ h 1
    (presRole_one_of _ h (Or.inr (Or.inl (physRoles_roleOf_coupon T R' .counit))))).trans
    ((congrArg ((1 : ℂ) • ·) (cutCounit_form_list pd Rd T R' _ _ (cutSigIn_counit T R') (cutSigOut_counit T R')
      _ (physRoles_roleOf_coupon T R' .counit) h _ _)).trans (one_smul _ _))

/-- **The root at the cut reads as the unit of the strand**, to the reading of its word of one letter `A`. -/
theorem cutReadingB_G_root_one (h : RoleParity (physRoleOf T R' ((physRoles T R').coupon .root))) :
    (Rz).G ⟨gRZ T R' pd.Z ((physRoles T R').coupon .root) h, (gRZ_rRealB pd T R' _ h).mem⟩ =
      (wordZero (Rz) (someL (physLetterT T R')) _ (cutSigIn_root T R')).hom ≫ unitCut pd Rd ≫
        (wordOne (Rz) (someL (physLetterT T R')) _ _ (cutSigOut_root T R')).inv :=
  (cutReadingB_G_gRZ_of pd Rd T R' _ h 1
    (presRole_one_of _ h (Or.inr (Or.inr (physRoles_roleOf_coupon T R' .root))))).trans
    ((congrArg ((1 : ℂ) • ·) (cutRoot_form_list pd Rd T R' _ _ (cutSigIn_root T R') (cutSigOut_root T R')
      _ (physRoles_roleOf_coupon T R' .root) h _ _)).trans (one_smul _ _))

/-- **The copy at the cut reads as a multiple of the adjoint of the product of the strand.** -/
theorem cutReadingB_G_copy (h : RoleParity (physRoleOf T R' ((physRoles T R').coupon .copy))) :
    ∃ s : ℂ, (Rz).G ⟨gRZ T R' pd.Z ((physRoles T R').coupon .copy) h, (gRZ_rRealB pd T R' _ h).mem⟩ =
      s • ((wordOne (Rz) (someL (physLetterT T R')) _ _ (cutSigIn_copy T R')).hom ≫
        (DaggerKaroubi.monoidalDagger d).adjoint (mulCut pd Rd) ≫
            (wordTwo (Rz) (someL (physLetterT T R')) _ _ _ (cutSigOut_copy T R')).inv) :=
  ⟨1, by rw [one_smul]; exact cutReadingB_G_copy_one pd Rd T R' h⟩

/-- **The counit at the cut reads as a multiple of the adjoint of the unit of the strand.** -/
theorem cutReadingB_G_counit (h : RoleParity (physRoleOf T R' ((physRoles T R').coupon .counit))) :
    ∃ s : ℂ, (Rz).G ⟨gRZ T R' pd.Z ((physRoles T R').coupon .counit) h, (gRZ_rRealB pd T R' _ h).mem⟩ =
      s • ((wordOne (Rz) (someL (physLetterT T R')) _ _ (cutSigIn_counit T R')).hom ≫
        (DaggerKaroubi.monoidalDagger d).adjoint (unitCut pd Rd) ≫
            (wordZero (Rz) (someL (physLetterT T R')) _ (cutSigOut_counit T R')).inv) :=
  ⟨1, by rw [one_smul]; exact cutReadingB_G_counit_one pd Rd T R' h⟩

/-- **The root at the cut reads as a multiple of the unit of the strand.** -/
theorem cutReadingB_G_root (h : RoleParity (physRoleOf T R' ((physRoles T R').coupon .root))) :
    ∃ s : ℂ, (Rz).G ⟨gRZ T R' pd.Z ((physRoles T R').coupon .root) h, (gRZ_rRealB pd T R' _ h).mem⟩ =
      s • ((wordZero (Rz) (someL (physLetterT T R')) _ (cutSigIn_root T R')).hom ≫ unitCut pd Rd ≫
        (wordOne (Rz) (someL (physLetterT T R')) _ _ (cutSigOut_root T R')).inv) :=
  ⟨1, by rw [one_smul]; exact cutReadingB_G_root_one pd Rd T R' h⟩

end Coupons

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
