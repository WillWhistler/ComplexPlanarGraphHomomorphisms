module

public import SymPlGH.Paper.EdgeSuperPoints
public import SymPlGH.Paper.EdgeCalculus
public import SymPlGH.Paper.Section17CoordsMatrices
public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutZPointPasses
public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutFermionSuperGlue

/-!
# Lemma 17.20 at the fermionic cut: `1 ⊗ φ` and `1 ⊗ φ'` in the calculus

With the numbering adjoined, `1 ⊗ φ` and `1 ⊗ φ'` are the maps `Ψ = psiH` and `Φ = phiUH` of the
strand, maps of the calculus of the problem that carry the range of the vacuum `Q₀` (the wire
`A₀`) into itself (`psiH_vacuum`, `phiUH_vacuum`). Read in the palette of the record at the cut
(`strandZ`), with the product `∇` and the unit of the strand and the passage `P_{A₀A₀}` of the strand
through itself (`crossAZ`, the crossing of the palette cut down to the ranges of the letters):

* `edge_calculus_superPoints`: `Ψ` carries the unit to the unit and `Ψ ∇ = ∇ (Ψ ⊗ Ψ) P_{A₀A₀}` on
  `A₀ ⊗ A₀`;
* `edge_mirror_calculus_superPoints`: the same for `Φ`.

They follow from the coordinate statements (`edge_superPoints_coords`,
`edge_mirror_superPoints_coords`) by (CR2), (CR4), (CR5′) and the zero coordinate space of `A₀` between
different face labels (`unit_of_coords`, `mul_of_coords`). For every letter `c`, a point of
the strand passing its crossing with `c` in the palette passes the passage `crossLZ` through `c` in
the record (`crossLZ_pointPasses`, `crossLZ_oddPointPasses`); `crossAZ` is the passage through the
strand.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.EdgeCut

open SymPlGH.Paper.EdgeMirrorCut SymPlGH.Paper.EdgeCalculus SymPlGH.Paper.CoordsMatrices

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.Evaluation.Parity SymPlGH.Decision.Spaces Word
open SymPlGH.Evaluation.Ordinary
open SymPlGH.Evaluation.Ordinary.TypedRecord SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon
open SymPlGH.Evaluation.Symmetric SymPlGH.ComplexDagger SymPlGH.CompactOpening SymPlGH.IdempotentCompletion
open SymPlGH.Evaluation.Ordinary.Palette (statePalette PLetter RoleParity)
open SymPlGH.Algebra.Super (gradingOp)
open SymPlGH.Algebra.SuperStar
open PlanarCounting.Statement SymPlGH.GHStatement
open Matrix
open scoped Matrix Kronecker

attribute [local instance] karoubiLinear IdempotentCompletion.monoidal
  CompactOpening.karoubi_monoidal_preadditive CompactOpening.karoubi_monoidal_linear
attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq

variable {q : ℕ} {P : Presentation q}
  {Lf : SymPlGH.Assembly.OrdinaryLift fun x y => P.field.complexEmbedding (Matrix.of P.interaction.table x y)}
  {hdiag : ∀ a, Lf.core a a = 1} {scale : Lf.scale = 1}
  {frt : SymPlGH.FiniteType.OrdinaryFRT (Matrix.of P.interaction.table)}
  {r₀ : ℕ} {hr₀ : Odd r₀} {hrh₀ : r₀ < Lf.period} {hW₀ : ∃ a, liftMoment Lf a r₀ ≠ 0} [NeZero Lf.period]
  (pd : CutPalData Lf hdiag scale frt hr₀ hrh₀ hW₀)
  (hRP : ∀ x, pd.RP x = SymPlGH.Evaluation.Ordinary.Palette.cutReadProj pd.Z ((compiledLetterIdx Lf.period).symm x))
  {Q : Type} [Category.{0} Q] [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q]
  [MonoidalPreadditive Q] [MonoidalLinear ℂ Q] {d : MonoidalDagger Q}
  (R : GeneratedReading (DaggerKaroubi.monoidalDagger d)
    (statePalette (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀) (physWords Lf hdiag scale frt hr₀ hrh₀ hW₀)))
  [∀ X Y : DaggerKaroubi d.toComplexDagger, FiniteDimensional ℂ (X ⟶ Y)]
  {J₀ : Type} [Fintype J₀] [DecidableEq J₀] {Pl : PointedLabels (DaggerKaroubi.monoidalDagger d) (J₀ × Bool)}
  {fo : DaggerKaroubi d.toComplexDagger} {ε : fo ⊗ fo ≅ 𝟙_ (DaggerKaroubi d.toComplexDagger)}
  (Mv : FermionMove Pl fo ε)

set_option hygiene false in
local notation "PD" => physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀

set_option hygiene false in
local notation "PW" => physWords Lf hdiag scale frt hr₀ hrh₀ hW₀

set_option hygiene false in
local notation "Tu" => PhysTagsC.unit Lf hdiag scale frt hr₀ hrh₀ hW₀


section Cross

/-- **The passage of the strand through a letter** in the palette of the record: the crossing of the
strand with the letter `c` (read on the letter `cx = c`), cut down to the ranges of the letters. -/
abbrev crossLZ (ca : CompiledLetter Lf.period) (ha : ca = .even) (cx c : CompiledLetter Lf.period) (hx : cx = c) :
    (SymPlGH.Evaluation.Ordinary.Palette.stateZPalette (PD) (PW) pd.Z).homSpan
      (.tensor (.letter (some ca)) (.letter (some cx))) (.tensor (.letter (some cx)) (.letter (some ca))) :=
  cutZMap pd (cutTensor_eq ha hx) (cutTensor_eq hx ha) (codeFree_tensor ca cx) (codeFree_tensor cx ca)
    (SymPlGH.Evaluation.Ordinary.Palette.stateLetterCross (PD) (PW) (some CompiledLetter.even) (some c))

/-- **The passage `P_{A₀A₀}` of the strand through itself** in the palette of the record. -/
abbrev crossAZ (ca : CompiledLetter Lf.period) (ha : ca = .even) :
    (SymPlGH.Evaluation.Ordinary.Palette.stateZPalette (PD) (PW) pd.Z).homSpan
      (.tensor (.letter (some ca)) (.letter (some ca))) (.tensor (.letter (some ca)) (.letter (some ca))) :=
  crossLZ pd ca ha ca .even ha

/-- The passage of the strand through a letter in the record is the crossing of the palette between
the ranges of the letters. -/
theorem stateZReading_G_crossLZ (c : CompiledLetter Lf.period) :
    ((SymPlGH.Evaluation.Ordinary.Palette.stateZReading pd.Z R).e _ _).inv ≫
        (SymPlGH.Evaluation.Ordinary.Palette.stateZReading pd.Z R).G (crossLZ pd .even rfl c c rfl) ≫
        ((SymPlGH.Evaluation.Ordinary.Palette.stateZReading pd.Z R).e _ _).hom =
      (cutIncl pd R .even ⊗ₘ cutIncl pd R c) ≫ (R.e _ _).inv ≫
        R.G (SymPlGH.Evaluation.Ordinary.Palette.stateLetterCross (PD) (PW) (some CompiledLetter.even) (some c)) ≫
          (R.e _ _).hom ≫ (cutOut pd R c ⊗ₘ cutOut pd R .even) := by
  rw [stateZReading_G_cutZMap, SymPlGH.Evaluation.Ordinary.Palette.castMap_rfl,
    SymPlGH.Evaluation.Ordinary.Palette.inclW_tensor pd.Z R _ _ (codeFree_letter _) (codeFree_letter _),
    SymPlGH.Evaluation.Ordinary.Palette.outW_tensor pd.Z R _ _ (codeFree_letter _) (codeFree_letter _)]
  simp only [cutInclW_letter, cutOutW_letter]
  exact inv_conj_hom_cancel _ _ _ _ _ _ _

/-- **A point of the strand passing its crossing with a letter in the palette literally passes the
passage through that letter in the record literally**, for every letter. -/
theorem crossLZ_pointPasses (ca : CompiledLetter Lf.period) (ha : ca = .even) (cx c : CompiledLetter Lf.period)
    (hx : cx = c) {u : 𝟙_ _ ⟶ R.w (Word.letter (some CompiledLetter.even : PLetter Lf.period))}
    (hu : R.PointPasses u (R.G (SymPlGH.Evaluation.Ordinary.Palette.stateLetterCross (PD) (PW)
      (some CompiledLetter.even) (some c)))) :
    (SymPlGH.Evaluation.Ordinary.Palette.stateZReading pd.Z R).PointPasses (u ≫ cutOutEven pd R ca ha)
      ((SymPlGH.Evaluation.Ordinary.Palette.stateZReading pd.Z R).G (crossLZ pd ca ha cx c hx)) := by
  have hr : u ≫ cutOutEven pd R ca ha ≫ cutInclEven pd R ca ha = u := by
    rw [cutOutEven_incl, Category.comp_id]
  subst ha hx
  have hr' : (u ≫ cutOut pd R .even) ≫ cutIncl pd R .even = u := by
    rw [Category.assoc]; exact hr
  have hc := stateZReading_G_crossLZ pd R cx
  unfold GeneratedReading.PointPasses at hu ⊢
  change ((u ≫ cutOut pd R .even) ▷ _) ≫ (((SymPlGH.Evaluation.Ordinary.Palette.stateZReading pd.Z R).e _ _).inv ≫
    (SymPlGH.Evaluation.Ordinary.Palette.stateZReading pd.Z R).G (crossLZ pd .even rfl cx cx rfl) ≫
    ((SymPlGH.Evaluation.Ordinary.Palette.stateZReading pd.Z R).e _ _).hom) = _
  refine (congrArg (fun t => ((u ≫ cutOut pd R .even) ▷
    (SymPlGH.Evaluation.Ordinary.Palette.stateZReading pd.Z R).w (.letter (some cx))) ≫ t) hc).trans ?_
  exact cut_whisker_passes hu hr' (cutIncl_out pd R _)

/-- **An odd point of the strand passing its crossing with a letter in the palette with a
half-braiding passes the passage through that letter in the record with the same half-braiding**,
for every letter. -/
theorem crossLZ_oddPointPasses (ca : CompiledLetter Lf.period) (ha : ca = .even) (cx c : CompiledLetter Lf.period)
    (hx : cx = c) {f : DaggerKaroubi d.toComplexDagger} (β : HalfBraiding f)
    {v : f ⟶ R.w (Word.letter (some CompiledLetter.even : PLetter Lf.period))}
    (hv : R.OddPointPasses β v (R.G (SymPlGH.Evaluation.Ordinary.Palette.stateLetterCross (PD) (PW)
      (some CompiledLetter.even) (some c)))) :
    (SymPlGH.Evaluation.Ordinary.Palette.stateZReading pd.Z R).OddPointPasses β (v ≫ cutOutEven pd R ca ha)
      ((SymPlGH.Evaluation.Ordinary.Palette.stateZReading pd.Z R).G (crossLZ pd ca ha cx c hx)) := by
  have hr : v ≫ cutOutEven pd R ca ha ≫ cutInclEven pd R ca ha = v := by
    rw [cutOutEven_incl, Category.comp_id]
  subst ha hx
  have hr' : (v ≫ cutOut pd R .even) ≫ cutIncl pd R .even = v := by
    rw [Category.assoc]; exact hr
  have hc := stateZReading_G_crossLZ pd R cx
  unfold GeneratedReading.OddPointPasses at hv ⊢
  change ((v ≫ cutOut pd R .even) ▷ _) ≫ (((SymPlGH.Evaluation.Ordinary.Palette.stateZReading pd.Z R).e _ _).inv ≫
    (SymPlGH.Evaluation.Ordinary.Palette.stateZReading pd.Z R).G (crossLZ pd .even rfl cx cx rfl) ≫
    ((SymPlGH.Evaluation.Ordinary.Palette.stateZReading pd.Z R).e _ _).hom) = _
  refine (congrArg (fun t => ((v ≫ cutOut pd R .even) ▷
    (SymPlGH.Evaluation.Ordinary.Palette.stateZReading pd.Z R).w (.letter (some cx))) ≫ t) hc).trans ?_
  exact cut_whisker_oddPasses β hv hr' (cutIncl_out pd R _)

/-- The passage through the strand: `crossLZ_pointPasses` at the strand. -/
theorem crossAZ_pointPasses (ca : CompiledLetter Lf.period) (ha : ca = .even)
    {u : 𝟙_ _ ⟶ R.w (Word.letter (some CompiledLetter.even : PLetter Lf.period))}
    (hu : R.PointPasses u (R.G (SymPlGH.Evaluation.Ordinary.Palette.stateLetterCross (PD) (PW)
      (some CompiledLetter.even) (some CompiledLetter.even)))) :
    (SymPlGH.Evaluation.Ordinary.Palette.stateZReading pd.Z R).PointPasses (u ≫ cutOutEven pd R ca ha)
      ((SymPlGH.Evaluation.Ordinary.Palette.stateZReading pd.Z R).G (crossAZ pd ca ha)) :=
  crossLZ_pointPasses pd R ca ha ca .even ha hu

/-- The odd passage through the strand: `crossLZ_oddPointPasses` at the strand. -/
theorem crossAZ_oddPointPasses (ca : CompiledLetter Lf.period) (ha : ca = .even)
    {f : DaggerKaroubi d.toComplexDagger} (β : HalfBraiding f)
    {v : f ⟶ R.w (Word.letter (some CompiledLetter.even : PLetter Lf.period))}
    (hv : R.OddPointPasses β v (R.G (SymPlGH.Evaluation.Ordinary.Palette.stateLetterCross (PD) (PW)
      (some CompiledLetter.even) (some CompiledLetter.even)))) :
    (SymPlGH.Evaluation.Ordinary.Palette.stateZReading pd.Z R).OddPointPasses β (v ≫ cutOutEven pd R ca ha)
      ((SymPlGH.Evaluation.Ordinary.Palette.stateZReading pd.Z R).G (crossAZ pd ca ha)) :=
  crossLZ_oddPointPasses pd R ca ha ca .even ha β hv

end Cross

/-- The left multiplication of the fibre at the cut is that of the fibre of the palette of the record. -/
theorem fibreZ_leftMul_eq {N X : Word (PLetter Lf.period)} (μ : (cutPalB pd).homSpan (.tensor N X) X) {a m : J₀}
    (x : (cutFibreF pd R Mv).Idx N a m → ℂ) (b : J₀) (v : (cutFibreF pd R Mv).Idx X m b → ℂ) :
    (fibreZ pd R Mv).leftMul (cutToZ pd μ) x b v = (cutFibreF pd R Mv).leftMul μ x b v := by
  unfold RegularFibre.leftMul
  rw [cutF_J_eq]
  rfl

/-- The range of the vacuum of the strand is idempotent on the fibre over the pairs. -/
theorem cutVacAt_idem
    (Q₀ : (statePalette (PD) (PW)).homSpan (.letter (some CompiledLetter.even)) (.letter (some CompiledLetter.even)))
    (Sp : CutSuperPoints pd R ε Q₀) (h₁f : ∀ g : 𝟙_ (DaggerKaroubi d.toComplexDagger) ⟶ fo, g = 0) (a b : J₀) :
    cutVacAt pd R Mv Q₀ a b * cutVacAt pd R Mv Q₀ a b = cutVacAt pd R Mv Q₀ a b := by
  have hpp : strandConj pd R (R.G Q₀) ≫ strandConj pd R (R.G Q₀) = strandConj pd R (R.G Q₀) := by
    nth_rw 1 [Sp.points.total]
    simp only [Preadditive.add_comp, Preadditive.sum_comp, Category.assoc, Sp.points.U_comp_proj h₁f,
      CutSuperPoints.V_comp_strand Q₀ Sp h₁f]
    exact Sp.points.total.symm
  rw [cutVacAt_eq_liftPair]
  refine ((cutFermionFibre pd R Mv).liftPair_mul _ _ a b).symm.trans ?_
  congr 1
  funext x y
  have e := GeneratedReading.fibreMor_comp Pl (cutReadingB pd R) (strandConj pd R (R.G Q₀))
    (strandConj pd R (R.G Q₀)) x y
  rw [hpp] at e
  exact e.symm

theorem cutVacAt_mulVec_idem
    (Q₀ : (statePalette (PD) (PW)).homSpan (.letter (some CompiledLetter.even)) (.letter (some CompiledLetter.even)))
    (Sp : CutSuperPoints pd R ε Q₀) (h₁f : ∀ g : 𝟙_ (DaggerKaroubi d.toComplexDagger) ⟶ fo, g = 0) (a b : J₀)
    (v : (cutFibreF pd R Mv).Idx (.letter qStrandL) a b → ℂ) :
    cutVacAt pd R Mv Q₀ a b *ᵥ (cutVacAt pd R Mv Q₀ a b *ᵥ v) = cutVacAt pd R Mv Q₀ a b *ᵥ v := by
  rw [Matrix.mulVec_mulVec, cutVacAt_idem pd R Mv Q₀ Sp h₁f]

/-- The components of coordinate vectors at the cut are those of the reading of the palette of the
record. -/
theorem superComp_cut_eq (Lc : LeftFermion Mv) {m m' : ℕ}
    (U : Fin m → (𝟙_ (DaggerKaroubi d.toComplexDagger) ⟶ (cutReadingB pd R).w (.letter qStrandL)))
    (V : Fin m' → (fo ⟶ (cutReadingB pd R).w (.letter qStrandL))) {A : FinSuperStarAlgebra}
    (eqv : Fin m ⊕ Fin m' ≃ Fin A.N) (s : ℂ) (x : Fin A.N → ℂ) (a : J₀) :
    (cutReadingB pd R).superComp Mv Lc U V eqv s x a =
      (SymPlGH.Evaluation.Ordinary.Palette.stateZReading pd.Z R).superComp Mv Lc U V eqv s x a := by
  unfold GeneratedReading.superComp
  refine Finset.sum_congr rfl fun k _ => ?_
  congr 1
  funext i
  rcases k with k | k <;> rcases i with ⟨_ | _, i⟩ <;> rfl

/-- **The calculus clauses of Lemma 17.20 for `1 ⊗ φ`**: the map `Ψ` of the strand carries the
range of the vacuum `Q₀` (the wire `A₀`) into itself, carries the unit to the unit, and
`Ψ ∇ = ∇ (Ψ ⊗ Ψ) P_{A₀A₀}` on `A₀ ⊗ A₀`, in the palette of the record at the cut. -/
abbrev EdgeCalculus {extra : Finset ℂ} (Rf : PhysRecordField P (physCover Tu extra)) (o : Bool)
    (Q₀ : (statePalette (PD) (PW)).homSpan (.letter (some CompiledLetter.even)) (.letter (some CompiledLetter.even))) :
    Prop :=
    SymPlGH.Evaluation.Ordinary.Palette.hcomp (PD) (PW) Q₀
        (SymPlGH.Evaluation.Ordinary.Palette.hcomp (PD) (PW) (SymPlGH.Evaluation.Ordinary.Palette.psiH (PD) (PW) o)
          Q₀) =
      SymPlGH.Evaluation.Ordinary.Palette.hcomp (PD) (PW) Q₀ (SymPlGH.Evaluation.Ordinary.Palette.psiH (PD) (PW) o) ∧
    (strandZ pd _ (cutL_eq .even) (SymPlGH.Evaluation.Ordinary.Palette.psiH (PD) (PW) o)).1 *
        (cutToZ pd (unitS pd Rf)).1 = (cutToZ pd (unitS pd Rf)).1 ∧
    (strandZ pd _ (cutL_eq .even) (SymPlGH.Evaluation.Ordinary.Palette.psiH (PD) (PW) o)).1 *
        (cutToZ pd (mulS pd Rf)).1 *
        ((strandZ pd _ (cutL_eq .even) Q₀).1 ⊗ₖ (strandZ pd _ (cutL_eq .even) Q₀).1) =
      (cutToZ pd (mulS pd Rf)).1 *
        ((strandZ pd _ (cutL_eq .even) (SymPlGH.Evaluation.Ordinary.Palette.psiH (PD) (PW) o)).1 ⊗ₖ
          (strandZ pd _ (cutL_eq .even) (SymPlGH.Evaluation.Ordinary.Palette.psiH (PD) (PW) o)).1) *
        (crossAZ pd _ (cutL_eq .even)).1 *
        ((strandZ pd _ (cutL_eq .even) Q₀).1 ⊗ₖ (strandZ pd _ (cutL_eq .even) Q₀).1)

/-- **The calculus clauses of Lemma 17.20 for `1 ⊗ φ'`**, the same for the map `Φ` of the strand. -/
abbrev EdgeMirrorCalculus {extra : Finset ℂ} (Rf : PhysRecordField P (physCover Tu extra)) (o : Bool)
    (Q₀ : (statePalette (PD) (PW)).homSpan (.letter (some CompiledLetter.even)) (.letter (some CompiledLetter.even))) :
    Prop :=
    SymPlGH.Evaluation.Ordinary.Palette.hcomp (PD) (PW) Q₀
        (SymPlGH.Evaluation.Ordinary.Palette.hcomp (PD) (PW) (SymPlGH.Evaluation.Ordinary.Palette.phiUH (PD) (PW) o)
          Q₀) =
      SymPlGH.Evaluation.Ordinary.Palette.hcomp (PD) (PW) Q₀ (SymPlGH.Evaluation.Ordinary.Palette.phiUH (PD) (PW) o) ∧
    (strandZ pd _ (cutL_eq .even) (SymPlGH.Evaluation.Ordinary.Palette.phiUH (PD) (PW) o)).1 *
        (cutToZ pd (unitS pd Rf)).1 = (cutToZ pd (unitS pd Rf)).1 ∧
    (strandZ pd _ (cutL_eq .even) (SymPlGH.Evaluation.Ordinary.Palette.phiUH (PD) (PW) o)).1 *
        (cutToZ pd (mulS pd Rf)).1 *
        ((strandZ pd _ (cutL_eq .even) Q₀).1 ⊗ₖ (strandZ pd _ (cutL_eq .even) Q₀).1) =
      (cutToZ pd (mulS pd Rf)).1 *
        ((strandZ pd _ (cutL_eq .even) (SymPlGH.Evaluation.Ordinary.Palette.phiUH (PD) (PW) o)).1 ⊗ₖ
          (strandZ pd _ (cutL_eq .even) (SymPlGH.Evaluation.Ordinary.Palette.phiUH (PD) (PW) o)).1) *
        (crossAZ pd _ (cutL_eq .even)).1 *
        ((strandZ pd _ (cutL_eq .even) Q₀).1 ⊗ₖ (strandZ pd _ (cutL_eq .even) Q₀).1)

include hRP Mv in
/-- **Lemma 17.20 at the cut: `1 ⊗ φ` in the calculus.** For super points of the strand at the cut
whose even points pass the crossings with the odd letter and with the strand literally and whose odd
points pass them with the half-braiding of the fermion, the map `Ψ` of the strand (`1 ⊗ φ`)

* carries the range of the vacuum (the wire `A₀`) into itself;
* carries the unit to the unit;
* satisfies `Ψ ∇ = ∇ (Ψ ⊗ Ψ) P_{A₀A₀}` on `A₀ ⊗ A₀`. -/
theorem edge_calculus_superPoints {extra : Finset ℂ} (Rf : PhysRecordField P (physCover Tu extra)) (o : Bool)
    (h : RoleParity (physRoleOf Tu Rf ((physRoles Tu Rf).coupon (.edge o))))
    (Q₀ : (statePalette (PD) (PW)).homSpan (.letter (some CompiledLetter.even)) (.letter (some CompiledLetter.even)))
    (hQ : SymPlGH.Evaluation.Ordinary.Palette.hostA (PD) (PW) Q₀ = (PD).atoms.P (PD).atoms.vac)
    (Sp : CutSuperPoints pd R ε Q₀) (h₁f : ∀ g : 𝟙_ (DaggerKaroubi d.toComplexDagger) ⟶ fo, g = 0)
    (B : FermionBraiding (DaggerKaroubi.monoidalDagger d) fo ε)
    (hg : ∀ i, (SymPlGH.Evaluation.Ordinary.Palette.stateZReading pd.Z R).PointPasses (Sp.U i)
      ((SymPlGH.Evaluation.Ordinary.Palette.stateZReading pd.Z R).G
        (crossZ pd o _ (cutL_eq .even) _ (cutL_eq (.odd o)))))
    (hq : ∀ j, (SymPlGH.Evaluation.Ordinary.Palette.stateZReading pd.Z R).OddPointPasses B.toHalfBraiding (Sp.V j)
      ((SymPlGH.Evaluation.Ordinary.Palette.stateZReading pd.Z R).G
        (crossZ pd o _ (cutL_eq .even) _ (cutL_eq (.odd o)))))
    (hgA : ∀ i, (SymPlGH.Evaluation.Ordinary.Palette.stateZReading pd.Z R).PointPasses (Sp.U i)
      ((SymPlGH.Evaluation.Ordinary.Palette.stateZReading pd.Z R).G (crossAZ pd _ (cutL_eq .even))))
    (hqA : ∀ j, (SymPlGH.Evaluation.Ordinary.Palette.stateZReading pd.Z R).OddPointPasses B.toHalfBraiding (Sp.V j)
      ((SymPlGH.Evaluation.Ordinary.Palette.stateZReading pd.Z R).G (crossAZ pd _ (cutL_eq .even)))) :
    EdgeCalculus pd Rf o Q₀ := by
  have hc : RoleParity (physRoleOf Tu Rf ((physRoles Tu Rf).coupon .copy)) := by
    rw [physRoles_roleOf_coupon]; exact trivial
  have hr : RoleParity (physRoleOf Tu Rf ((physRoles Tu Rf).coupon .root)) := by
    rw [physRoles_roleOf_coupon]; exact trivial
  have ePM := cutPointMul_eq (pd := pd) (R := R) Rf hc (cutSigIn_copy Tu Rf) (cutSigOut_copy Tu Rf)
  have hγ := Sp.points.coordAlgebra_γ Sp.eqv Sp.s Sp.laws Sp.hn
  have hη' : (cutReadingB pd R).e₀.inv ≫ (cutReadingB pd R).G
      (cutUnitG pd Tu Rf hr (cutSigIn_root Tu Rf) (cutSigOut_root Tu Rf)) = ∑ k, Sp.e (.inl k) • Sp.U k := by
    rw [cutUnitG_read (pd := pd) (R := R) Rf hr (cutSigIn_root Tu Rf) (cutSigOut_root Tu Rf), Iso.inv_hom_id_assoc]
    exact Sp.points.unit
  set sc := (cutReadingB pd R).superCompLin Mv (B.leftFermion Mv) Sp.U Sp.V (CutSuperPoints.coordEquiv Q₀ Sp) Sp.s
  have hmul : ∀ a x y, sc a ((CutSuperPoints.coordAlgebra Q₀ Sp).mul x y) =
      (cutFibreF pd R Mv).leftMul (mulS pd Rf) (sc a x) a (sc a y) := fun a x y =>
    ((cutReadingB pd R).leftMul_superComp Mv (B.leftFermion Mv)
      (cutMulG pd Tu Rf hc (cutSigIn_copy Tu Rf) (cutSigOut_copy Tu Rf)) Sp.U Sp.V
      (fun i j => by rw [ePM]; exact Sp.points.ee i j) (fun i j => by rw [ePM]; exact Sp.points.eo i j)
      (fun i j => by rw [ePM]; exact Sp.points.oe i j) (fun i j => by rw [ePM]; exact Sp.points.oo i j)
      Sp.points.coeff_shape (CutSuperPoints.coordEquiv Q₀ Sp) Sp.s
      (Sp.points.coordAlgebra_mul Sp.eqv Sp.s Sp.laws Sp.hn) x y a).symm
  have hunit : ∀ a, sc a (CutSuperPoints.coordAlgebra Q₀ Sp).u = (cutFibreF pd R Mv).unitVec (unitS pd Rf) a :=
    fun a => (cutReadingB pd R).superComp_unit Mv (B.leftFermion Mv) Sp.U Sp.V (CutSuperPoints.coordEquiv Q₀ Sp)
      Sp.s Sp.hs _ hη' Sp.points.unit_odd (Sp.points.coordAlgebra_u Sp.eqv Sp.s Sp.laws Sp.hn) a
  have hgr : ∀ a x, gradingOp ((cutFermionFibre pd R Mv).pairPar (.letter qStrandL) a a) *ᵥ sc a x =
      sc a ((CutSuperPoints.coordAlgebra Q₀ Sp).γ *ᵥ x) := fun a x =>
    (cutReadingB pd R).superComp_gradingOp Mv (B.leftFermion Mv) Sp.U Sp.V
      (CutSuperPoints.coordEquiv Q₀ Sp) Sp.s hγ x a
  have coords := fun a => edge_superPoints_coords pd hRP R Mv Rf o h Q₀ hQ Sp h₁f B hg hq a
  refine ⟨SymPlGH.Evaluation.Ordinary.Palette.psiH_vacuum (PD) o Q₀ hQ, ?_, ?_⟩
  · refine unit_of_coords (fibreZ pd R Mv) _ _ fun a => ?_
    obtain ⟨φ, -, -, -, hu, hsc⟩ := coords a
    have e := hsc (CutSuperPoints.coordAlgebra Q₀ Sp).u
    rw [hu, hunit a] at e
    exact e.symm
  · refine mul_of_coords (fibreZ pd R Mv) (cutToZ pd (mulS pd Rf)) _ _ _ sc
      (fun a b hab => ?_) (fun a v => ?_) (fun a x y bx by' hx hy => ?_) (fun a x y bx by' hx hy => ?_)
    · ext i j
      have hv := cut_vac_off_zero pd R Mv Q₀ Sp B hab (cutVacAt pd R Mv Q₀ a b *ᵥ Pi.single j 1)
        (cutVacAt_mulVec_idem pd R Mv Q₀ Sp h₁f a b _)
      exact (entry_eq_mulVec _ i j).trans (congrFun hv i)
    · obtain ⟨x, hx⟩ := superComp_onto_vacRange (B.leftFermion Mv) Sp.U Sp.V (CutSuperPoints.coordEquiv Q₀ Sp)
        Sp.s Sp.hs Q₀ Sp.points.total.symm a (cutVacF pd R Mv Q₀ a *ᵥ v)
        (cutVacAt_mulVec_idem pd R Mv Q₀ Sp h₁f a a v)
      exact ⟨x, hx⟩
    · have e := passage_superComp Mv (SymPlGH.Evaluation.Ordinary.Palette.stateZReading pd.Z R) B
        (crossAZ pd _ (cutL_eq .even)) Sp.U Sp.V (CutSuperPoints.coordEquiv Q₀ Sp) Sp.s hgA hqA hγ x bx hx a a
        (sc a y)
      rw [← superComp_cut_eq pd R Mv] at e
      refine e.trans ?_
      have hy' := hgr a y
      rw [hy] at hy'
      cases bx <;> cases by' <;>
        simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_false, Bool.false_and, Bool.and_self, one_smul,
          map_neg] at hy' ⊢
      · erw [Matrix.one_mulVec]
        rfl
      · erw [Matrix.one_mulVec]
        rfl
      · erw [hy']
        rfl
      · erw [hy', relTensorVec_neg_l, Matrix.mulVec_neg, neg_one_smul]
        rfl
    · obtain ⟨φ, -, -, hrev, -, hsc⟩ := coords a
      have key : cutPsiF pd R Mv o a *ᵥ (cutFibreF pd R Mv).leftMul (mulS pd Rf) (sc a x) a (sc a y) =
          (if bx && by' then -1 else 1 : ℂ) • (cutFibreF pd R Mv).leftMul (mulS pd Rf)
            (cutPsiF pd R Mv o a *ᵥ sc a y) a (cutPsiF pd R Mv o a *ᵥ sc a x) := by
        rw [← hmul, ← hsc, ← hsc, ← hsc, ← hmul, hrev x y bx by' hx hy, map_smul]
      refine (congrArg (cutPsiF pd R Mv o a *ᵥ ·) (fibreZ_leftMul_eq pd R Mv _ _ a _)).trans (key.trans ?_)
      exact congrArg ((if bx && by' then -1 else 1 : ℂ) • ·) (fibreZ_leftMul_eq pd R Mv _ _ a _).symm

include hRP Mv in
/-- **Lemma 17.20 at the cut: `1 ⊗ φ'` in the calculus.** For super points of the strand at the cut
whose even points pass the crossings with the odd letter and with the strand literally and whose odd
points pass them with the half-braiding of the fermion, the map `Φ` of the strand (`1 ⊗ φ'`)

* carries the range of the vacuum (the wire `A₀`) into itself;
* carries the unit to the unit;
* satisfies `Φ ∇ = ∇ (Φ ⊗ Φ) P_{A₀A₀}` on `A₀ ⊗ A₀`. -/
theorem edge_mirror_calculus_superPoints {extra : Finset ℂ} (Rf : PhysRecordField P (physCover Tu extra)) (o : Bool)
    (h : RoleParity (physRoleOf Tu Rf ((physRoles Tu Rf).coupon (.edge o))))
    (Q₀ : (statePalette (PD) (PW)).homSpan (.letter (some CompiledLetter.even)) (.letter (some CompiledLetter.even)))
    (hQ : SymPlGH.Evaluation.Ordinary.Palette.hostA (PD) (PW) Q₀ = (PD).atoms.P (PD).atoms.vac)
    (Sp : CutSuperPoints pd R ε Q₀) (h₁f : ∀ g : 𝟙_ (DaggerKaroubi d.toComplexDagger) ⟶ fo, g = 0)
    (B : FermionBraiding (DaggerKaroubi.monoidalDagger d) fo ε)
    (hg : ∀ i, (SymPlGH.Evaluation.Ordinary.Palette.stateZReading pd.Z R).PointPasses (Sp.U i)
      ((SymPlGH.Evaluation.Ordinary.Palette.stateZReading pd.Z R).G
        (crossZ pd o _ (cutL_eq .even) _ (cutL_eq (.odd o)))))
    (hq : ∀ j, (SymPlGH.Evaluation.Ordinary.Palette.stateZReading pd.Z R).OddPointPasses B.toHalfBraiding (Sp.V j)
      ((SymPlGH.Evaluation.Ordinary.Palette.stateZReading pd.Z R).G
        (crossZ pd o _ (cutL_eq .even) _ (cutL_eq (.odd o)))))
    (hgA : ∀ i, (SymPlGH.Evaluation.Ordinary.Palette.stateZReading pd.Z R).PointPasses (Sp.U i)
      ((SymPlGH.Evaluation.Ordinary.Palette.stateZReading pd.Z R).G (crossAZ pd _ (cutL_eq .even))))
    (hqA : ∀ j, (SymPlGH.Evaluation.Ordinary.Palette.stateZReading pd.Z R).OddPointPasses B.toHalfBraiding (Sp.V j)
      ((SymPlGH.Evaluation.Ordinary.Palette.stateZReading pd.Z R).G (crossAZ pd _ (cutL_eq .even)))) :
    EdgeMirrorCalculus pd Rf o Q₀ := by
  have hc : RoleParity (physRoleOf Tu Rf ((physRoles Tu Rf).coupon .copy)) := by
    rw [physRoles_roleOf_coupon]; exact trivial
  have hr : RoleParity (physRoleOf Tu Rf ((physRoles Tu Rf).coupon .root)) := by
    rw [physRoles_roleOf_coupon]; exact trivial
  have ePM := cutPointMul_eq (pd := pd) (R := R) Rf hc (cutSigIn_copy Tu Rf) (cutSigOut_copy Tu Rf)
  have hγ := Sp.points.coordAlgebra_γ Sp.eqv Sp.s Sp.laws Sp.hn
  have hη' : (cutReadingB pd R).e₀.inv ≫ (cutReadingB pd R).G
      (cutUnitG pd Tu Rf hr (cutSigIn_root Tu Rf) (cutSigOut_root Tu Rf)) = ∑ k, Sp.e (.inl k) • Sp.U k := by
    rw [cutUnitG_read (pd := pd) (R := R) Rf hr (cutSigIn_root Tu Rf) (cutSigOut_root Tu Rf), Iso.inv_hom_id_assoc]
    exact Sp.points.unit
  set sc := (cutReadingB pd R).superCompLin Mv (B.leftFermion Mv) Sp.U Sp.V (CutSuperPoints.coordEquiv Q₀ Sp) Sp.s
  have hmul : ∀ a x y, sc a ((CutSuperPoints.coordAlgebra Q₀ Sp).mul x y) =
      (cutFibreF pd R Mv).leftMul (mulS pd Rf) (sc a x) a (sc a y) := fun a x y =>
    ((cutReadingB pd R).leftMul_superComp Mv (B.leftFermion Mv)
      (cutMulG pd Tu Rf hc (cutSigIn_copy Tu Rf) (cutSigOut_copy Tu Rf)) Sp.U Sp.V
      (fun i j => by rw [ePM]; exact Sp.points.ee i j) (fun i j => by rw [ePM]; exact Sp.points.eo i j)
      (fun i j => by rw [ePM]; exact Sp.points.oe i j) (fun i j => by rw [ePM]; exact Sp.points.oo i j)
      Sp.points.coeff_shape (CutSuperPoints.coordEquiv Q₀ Sp) Sp.s
      (Sp.points.coordAlgebra_mul Sp.eqv Sp.s Sp.laws Sp.hn) x y a).symm
  have hunit : ∀ a, sc a (CutSuperPoints.coordAlgebra Q₀ Sp).u = (cutFibreF pd R Mv).unitVec (unitS pd Rf) a :=
    fun a => (cutReadingB pd R).superComp_unit Mv (B.leftFermion Mv) Sp.U Sp.V (CutSuperPoints.coordEquiv Q₀ Sp)
      Sp.s Sp.hs _ hη' Sp.points.unit_odd (Sp.points.coordAlgebra_u Sp.eqv Sp.s Sp.laws Sp.hn) a
  have hgr : ∀ a x, gradingOp ((cutFermionFibre pd R Mv).pairPar (.letter qStrandL) a a) *ᵥ sc a x =
      sc a ((CutSuperPoints.coordAlgebra Q₀ Sp).γ *ᵥ x) := fun a x =>
    (cutReadingB pd R).superComp_gradingOp Mv (B.leftFermion Mv) Sp.U Sp.V
      (CutSuperPoints.coordEquiv Q₀ Sp) Sp.s hγ x a
  have coords := fun a => edge_mirror_superPoints_coords pd hRP R Mv Rf o h Q₀ hQ Sp h₁f B hg hq a
  refine ⟨SymPlGH.Evaluation.Ordinary.Palette.phiUH_vacuum (PD) o Q₀ hQ, ?_, ?_⟩
  · refine unit_of_coords (fibreZ pd R Mv) _ _ fun a => ?_
    obtain ⟨φ, -, -, -, hu, hsc⟩ := coords a
    have e := hsc (CutSuperPoints.coordAlgebra Q₀ Sp).u
    rw [hu, hunit a] at e
    exact e.symm
  · refine mul_of_coords (fibreZ pd R Mv) (cutToZ pd (mulS pd Rf)) _ _ _ sc
      (fun a b hab => ?_) (fun a v => ?_) (fun a x y bx by' hx hy => ?_) (fun a x y bx by' hx hy => ?_)
    · ext i j
      have hv := cut_vac_off_zero pd R Mv Q₀ Sp B hab (cutVacAt pd R Mv Q₀ a b *ᵥ Pi.single j 1)
        (cutVacAt_mulVec_idem pd R Mv Q₀ Sp h₁f a b _)
      exact (entry_eq_mulVec _ i j).trans (congrFun hv i)
    · obtain ⟨x, hx⟩ := superComp_onto_vacRange (B.leftFermion Mv) Sp.U Sp.V (CutSuperPoints.coordEquiv Q₀ Sp)
        Sp.s Sp.hs Q₀ Sp.points.total.symm a (cutVacF pd R Mv Q₀ a *ᵥ v)
        (cutVacAt_mulVec_idem pd R Mv Q₀ Sp h₁f a a v)
      exact ⟨x, hx⟩
    · have e := passage_superComp Mv (SymPlGH.Evaluation.Ordinary.Palette.stateZReading pd.Z R) B
        (crossAZ pd _ (cutL_eq .even)) Sp.U Sp.V (CutSuperPoints.coordEquiv Q₀ Sp) Sp.s hgA hqA hγ x bx hx a a
        (sc a y)
      rw [← superComp_cut_eq pd R Mv] at e
      refine e.trans ?_
      have hy' := hgr a y
      rw [hy] at hy'
      cases bx <;> cases by' <;>
        simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_false, Bool.false_and, Bool.and_self, one_smul,
          map_neg] at hy' ⊢
      · erw [Matrix.one_mulVec]
        rfl
      · erw [Matrix.one_mulVec]
        rfl
      · erw [hy']
        rfl
      · erw [hy', relTensorVec_neg_l, Matrix.mulVec_neg, neg_one_smul]
        rfl
    · obtain ⟨φ, -, -, hrev, -, hsc⟩ := coords a
      have key : cutPhiF pd R Mv o a *ᵥ (cutFibreF pd R Mv).leftMul (mulS pd Rf) (sc a x) a (sc a y) =
          (if bx && by' then -1 else 1 : ℂ) • (cutFibreF pd R Mv).leftMul (mulS pd Rf)
            (cutPhiF pd R Mv o a *ᵥ sc a y) a (cutPhiF pd R Mv o a *ᵥ sc a x) := by
        rw [← hmul, ← hsc, ← hsc, ← hsc, ← hmul, hrev x y bx by' hx hy, map_smul]
      refine (congrArg (cutPhiF pd R Mv o a *ᵥ ·) (fibreZ_leftMul_eq pd R Mv _ _ a _)).trans (key.trans ?_)
      exact congrArg ((if bx && by' then -1 else 1 : ℂ) • ·) (fibreZ_leftMul_eq pd R Mv _ _ a _).symm

end SymPlGH.Paper.EdgeCut
