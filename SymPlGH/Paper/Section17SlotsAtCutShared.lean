module

public import SymPlGH.Paper.Section17SlotsBijectionCut
public import SymPlGH.Paper.Section17StepsActsAssembly
public import SymPlGH.Paper.Section17StepsClosuresShared
public import SymPlGH.Paper.Section17GradingCut
public import SymPlGH.Paper.Section17SlotsCutCoisometry

/-!
# Lemma 17.21 (slots, and closed values as traces) on the shared data of the records at the fermionic cut

At the quantifiers of `CutFermionSharedG`, one shared datum of the records carries all four clauses of Lemma 17.21 in
the fibre over the pairs at the cut (`SlotsAll`, `slotsAll_of`, `slotsAll_typed`):

* (i) for every grade `γ` and every face label `a`, the part of grade `γ` of the colour wire between `a` and `γ a`:
  the two actions of the algebra of grade zero commute and respect adjoints, the bijection `ρ` of the blocks with
  `dim Q_{jj'} = [ρ j = j']`, the halves of the Clifford summands, and the inner product `c_j tr(x* y)`, `c_j > 0`
  (`SlotsPropM`, `SlotsPropQ`, from `cutF_colourWire_bij` and `cutF_colourWire_bij_halves`);
* (ii), (iii) the closures as partial traces and the moment lines (`ClosuresProp`);
* (iv) the slots of the odd wire and its reverse (`ProjSlots`).

The grade pins (`stateCut_fermionCutPins_full`) and the scaled coisometry of the grade factors
(`statePaletteCut_coisometry`, Lemma 17.15(a)) supply the inputs of the bijection; the type of the graded blocks
(dimension `B²` or `2 B²`) selects the matrix-unit vectors (`units_matrix_at`, `units_queer_at`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

namespace Ribbon

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.Evaluation.Parity SymPlGH.Evaluation.Structural SymPlGH.Decision.Spaces Word
open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Ordinary LabelProp Strand CodeLegs
open SymPlGH.Evaluation.Symmetric SymPlGH.ComplexDagger SymPlGH.CompactOpening SymPlGH.IdempotentCompletion
open SymPlGH.Evaluation.Ordinary.Palette (PLetter ZChart statePalette PointsOrth GradeFactorsA GradedMulR statePinA
  unitReadA PointsPass superBlockState evenBlockCoord stateCodeVacuum StateMatrixUnits RoleParity)
open OrderedCoordinateMatrix Matrix SymPlGH.Algebra.SuperStar FinSuperStarAlgebra
open SymPlGH.Evaluation.Odd.Overlap.ShiftClock (algNum)
open SymPlGH.CopyPartition (SpecialDaggerFrobeniusMatrix)
open SymPlGH.Algebra.Super (sgn gradingOp)
open PlanarCounting.Statement SymPlGH.GHStatement

attribute [local instance] karoubiLinear IdempotentCompletion.monoidal
  CompactOpening.karoubi_monoidal_preadditive CompactOpening.karoubi_monoidal_linear
attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq

variable {q : ℕ} {P : Presentation q}
  {Lf : SymPlGH.Assembly.OrdinaryLift fun x y => P.field.complexEmbedding (Matrix.of P.interaction.table x y)}
  {hdiag : ∀ a, Lf.core a a = 1} {scale : Lf.scale = 1}
  {frt : SymPlGH.FiniteType.OrdinaryFRT (Matrix.of P.interaction.table)}
  {r₀ : ℕ} {hr₀ : Odd r₀} {hrh₀ : r₀ < Lf.period} {hW₀ : ∃ a, liftMoment Lf a r₀ ≠ 0} [NeZero Lf.period]
  {Q : Type} [Category.{0} Q] [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q]
  [MonoidalPreadditive Q] [MonoidalLinear ℂ Q] {d : MonoidalDagger Q}
  (R : GeneratedReading (DaggerKaroubi.monoidalDagger d)
    (statePalette (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀) (physWords Lf hdiag scale frt hr₀ hrh₀ hW₀)))
  [∀ X Y : DaggerKaroubi d.toComplexDagger, FiniteDimensional ℂ (X ⟶ Y)]

set_option hygiene false in
local notation "PD" => physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀
set_option hygiene false in
local notation "PW" => physWords Lf hdiag scale frt hr₀ hrh₀ hW₀
set_option hygiene false in
local notation "dK" => DaggerKaroubi.monoidalDagger d
set_option hygiene false in
local notation "αA" => (Word.letter (some CompiledLetter.even : PLetter Lf.period))
set_option hygiene false in
local notation "Tu" => PhysTagsC.unit Lf hdiag scale frt hr₀ hrh₀ hW₀

attribute [local instance] CutFieldsFP.gG CutFieldsFP.fG CutFieldsFP.dG CutFieldsFP.aG CutFieldsFP.nμ

section Fields

variable {J₀ : Type} [Fintype J₀] [DecidableEq J₀] {Pl : PointedLabels (DaggerKaroubi.monoidalDagger d) (J₀ × Bool)}
  {fo : DaggerKaroubi d.toComplexDagger} {ε : fo ⊗ fo ≅ 𝟙_ (DaggerKaroubi d.toComplexDagger)}
  (Mv : FermionMove Pl fo ε)

set_option hygiene false in
local notation "Ec" => SuperPoints.coordEquiv hP eqv s laws hn
set_option hygiene false in
local notation "zpS" => fun l : Fin Zb.r => centrePt Ue (evenBlockCoord Zb Ec l) Dk
set_option hygiene false in
local notation "cbS" => (s * ((Real.sqrt Dk : ℝ) : ℂ))
set_option hygiene false in
local notation "cCS" => ((((Real.sqrt Dk : ℝ) : ℂ)⁻¹) * (star s)⁻¹)
set_option hygiene false in
local notation "cZS" => star (star s * ((((Real.sqrt Dk : ℝ) : ℂ)⁻¹) * (Dk : ℂ)))
set_option hygiene false in
local notation "pdS" => cutPd Lf hdiag scale frt hr₀ hrh₀ hW₀ Z hZalg hZproj (cCS * cCS)⁻¹ cCounit
  (Palette.readBNorm cg cbS) (Palette.readXNorm c cg⁻¹ cbS) (cZS * cZS * ((Zb.r : ℂ) * Zb.r))⁻¹
set_option hygiene false in
local notation "RQX[" o "]" =>
  (⟨(pdS (cutScaleOf sT sF)).RQ (compiledLetterIdx Lf.period (.odd o)), (pdS (cutScaleOf sT sF)).RQ_memB _⟩ :
    (cutPalB (pdS (cutScaleOf sT sF))).homSpan _ _)

set_option hygiene false in
local notation "pdQ" => cutPd Lf hdiag scale frt hr₀ hrh₀ hW₀ Z hZalg hZproj (cCS * cCS)⁻¹ sh.cCounit
  (Palette.readBNorm cg cbS) (Palette.readXNorm c cg⁻¹ cbS) (cZS * cZS * ((Zb.r : ℂ) * Zb.r))⁻¹


/-- The exchange of the two halves of the Clifford summands: `(l, j) ↦ (l, j + 1)` on `Fin (r * 2) ≃ Fin r × Fin 2`. -/
def halfSwap (r : ℕ) (i : Fin (r * 2)) : Fin (r * 2) :=
  finProdFinEquiv ((finProdFinEquiv.symm i).1, (finProdFinEquiv.symm i).2 + 1)

theorem halfSwap_halfSwap (r : ℕ) (i : Fin (r * 2)) : halfSwap r (halfSwap r i) = i := by
  obtain ⟨⟨l, j⟩, rfl⟩ := finProdFinEquiv.surjective i
  have hj : j + 1 + 1 = j := by fin_cases j <;> rfl
  simp only [halfSwap, Equiv.symm_apply_apply, hj]

theorem halfSwap_apply (r : ℕ) (l : Fin r) (j : Fin 2) :
    halfSwap r (finProdFinEquiv (l, j)) = finProdFinEquiv (l, j + 1) := by
  simp only [halfSwap, Equiv.symm_apply_apply]

/-- **The clauses of Lemma 17.21 (i) and (iv) at the shared data, for graded blocks of dimension `B²`**: a chart and
scales at which matrix-unit vectors `x` of the algebra of grade zero (the part of grade `t₀`) act on the fibre over the
pairs; for every grade `γ` and every face label `a`, on the part of grade `γ` of the colour wire between `a` and `γ a`
the two actions commute and respect adjoints, a bijection `ρ` of the blocks has `dim Q_{jj'} = [ρ j = j']`, and the
inner product on the summand `j` is `c_j tr(x* y)` with `c_j > 0`; and the odd wire and its reverse between any two
face labels have a row slot, a multiplicity slot and a column slot. -/
def SlotsPropM {D : ℕ} [NeZero D]
    {O₀ : OpenedPoints (DaggerKaroubi.monoidalDagger d) (R.w (Word.letter (none : PLetter Lf.period))) D}
    {Pr : R.w αA ⟶ R.w αA} {m m' : ℕ}
    {Ue : Fin m → (𝟙_ (DaggerKaroubi d.toComplexDagger) ⟶ R.w αA)} {Vo : Fin m' → (fo ⟶ R.w αA)}
    {M : Fin m ⊕ Fin m' → Fin m ⊕ Fin m' → Fin m ⊕ Fin m' → ℂ} {eu : Fin m ⊕ Fin m' → ℂ}
    {hP : SuperPoints (DaggerKaroubi.monoidalDagger d) ε Pr Ue Vo
      (Palette.mulReadA _ _ R) (Palette.unitReadA _ _ R) M eu}
    {n : ℕ} {eqv : Fin m ⊕ Fin m' ≃ Fin n} {s : ℂ}
    {laws : SpecialDaggerFrobeniusMatrix (coordMul eqv s M) (colOf (coordUnit eqv s eu)) 1}
    {hn : star (coordUnit eqv s eu) ⬝ᵥ coordUnit eqv s eu = n}
    {Zb : (hP.coordAlgebra eqv s laws hn).EvenBlocks} {Dk : ℕ} {cg : ℂ} {mulIdx : Fin D → Fin D → Fin D}
    {t₀ : Fin D} {c : ℂ} {Bf : FermionBraiding (DaggerKaroubi.monoidalDagger d) fo ε}
    (sh : FermionCutShared R Mv O₀ hP eqv laws hn Zb cg Bf (Dk := Dk) (mulIdx := mulIdx) (t₀ := t₀) (c := c)) : Prop :=
  ∀ (B : ℕ) [NeZero B], Dk = B ^ 2 →
    ∃ (Z : ZChart (PD) (PW)) (hZalg : ∀ r a, IsAlgebraic ℚ (Z.iso r a))
      (hZproj : Z.proj = Palette.statePZ (PD) (PW)) (sT sF : ℂ)
      (x : Fin Zb.r → Fin B → Fin B → ∀ a : J₀, (cutFibreF (pdQ (cutScaleOf sT sF)) R Mv).Idx (.letter qStrandL) a a → ℂ)
      (hx : RegularFibre.VecUnits ((cutFibreF (pdQ (cutScaleOf sT sF)) R Mv).mulFam (mulF (pdQ (cutScaleOf sT sF))))
        ((cutFibreF (pdQ (cutScaleOf sT sF)) R Mv).cupVec (mulF (pdQ (cutScaleOf sT sF))) (unitF (pdQ (cutScaleOf sT sF)))) ((cutFibreF (pdQ (cutScaleOf sT sF)) R Mv).unitVec (unitF (pdQ (cutScaleOf sT sF)))) x)
      (hch : ∀ b, Function.Injective ((cutFibreF (pdQ (cutScaleOf sT sF)) R Mv).unitChart x b) ∧
        ∀ v, SymPlGH.Paper.Section17.cutStrandLR (pdQ (cutScaleOf sT sF)) R Pl Mv (cg • statePinA _ _ R O₀ t₀) b b *ᵥ v = v ↔
          ∃ X, (cutFibreF (pdQ (cutScaleOf sT sF)) R Mv).unitChart x b X = v)
      (HG : GradeFactorsA _ _ R (fun t => cg • statePinA _ _ R O₀ t))
      (hgm : GradedMulR _ _ R (fun t => cg • statePinA _ _ R O₀ t) mulIdx)
      (hl : ∀ h, mulIdx t₀ h = h) (hr : ∀ h, mulIdx h t₀ = h),
    (letI := sh.instGl1; letI := sh.instGl4; ∀ (γ : Fin D) (a : J₀),
      SymPlGH.Paper.Section17.ColourWireBij (pdQ (cutScaleOf sT sF)) R Pl Mv (gr := fun t => cg • statePinA _ _ R O₀ t) hx hch
        HG hgm hl hr γ a (sh.gtr γ • a)) ∧
    ∀ (o : Bool) (a b : J₀),
      SymPlGH.Paper.Section17.ProjSlots _ (cutF_matrixUnitActsX (pdQ (cutScaleOf sT sF)) R Mv hx (fun _ => rfl) o) a b

/-- **The clauses of Lemma 17.21 (i) and (iv) at the shared data, for graded blocks of dimension `2 B²`**: as
`SlotsPropM`, the blocks being the two halves `(l, 0)`, `(l, 1)` of the Clifford summands `l`, exchanged by the parity
of the strand (`halfSwap`); and `ρ` carries the two halves of a summand to the two halves of one summand. -/
def SlotsPropQ {D : ℕ} [NeZero D]
    {O₀ : OpenedPoints (DaggerKaroubi.monoidalDagger d) (R.w (Word.letter (none : PLetter Lf.period))) D}
    {Pr : R.w αA ⟶ R.w αA} {m m' : ℕ}
    {Ue : Fin m → (𝟙_ (DaggerKaroubi d.toComplexDagger) ⟶ R.w αA)} {Vo : Fin m' → (fo ⟶ R.w αA)}
    {M : Fin m ⊕ Fin m' → Fin m ⊕ Fin m' → Fin m ⊕ Fin m' → ℂ} {eu : Fin m ⊕ Fin m' → ℂ}
    {hP : SuperPoints (DaggerKaroubi.monoidalDagger d) ε Pr Ue Vo
      (Palette.mulReadA _ _ R) (Palette.unitReadA _ _ R) M eu}
    {n : ℕ} {eqv : Fin m ⊕ Fin m' ≃ Fin n} {s : ℂ}
    {laws : SpecialDaggerFrobeniusMatrix (coordMul eqv s M) (colOf (coordUnit eqv s eu)) 1}
    {hn : star (coordUnit eqv s eu) ⬝ᵥ coordUnit eqv s eu = n}
    {Zb : (hP.coordAlgebra eqv s laws hn).EvenBlocks} {Dk : ℕ} {cg : ℂ} {mulIdx : Fin D → Fin D → Fin D}
    {t₀ : Fin D} {c : ℂ} {Bf : FermionBraiding (DaggerKaroubi.monoidalDagger d) fo ε}
    (sh : FermionCutShared R Mv O₀ hP eqv laws hn Zb cg Bf (Dk := Dk) (mulIdx := mulIdx) (t₀ := t₀) (c := c)) : Prop :=
  ∀ (B : ℕ) [NeZero B], Dk = 2 * B ^ 2 →
    ∃ (Z : ZChart (PD) (PW)) (hZalg : ∀ r a, IsAlgebraic ℚ (Z.iso r a))
      (hZproj : Z.proj = Palette.statePZ (PD) (PW)) (sT sF : ℂ)
      (x : Fin (Zb.r * 2) → Fin B → Fin B → ∀ a : J₀, (cutFibreF (pdQ (cutScaleOf sT sF)) R Mv).Idx (.letter qStrandL) a a → ℂ)
      (hx : RegularFibre.VecUnits ((cutFibreF (pdQ (cutScaleOf sT sF)) R Mv).mulFam (mulF (pdQ (cutScaleOf sT sF))))
        ((cutFibreF (pdQ (cutScaleOf sT sF)) R Mv).cupVec (mulF (pdQ (cutScaleOf sT sF))) (unitF (pdQ (cutScaleOf sT sF)))) ((cutFibreF (pdQ (cutScaleOf sT sF)) R Mv).unitVec (unitF (pdQ (cutScaleOf sT sF)))) x)
      (hch : ∀ b, Function.Injective ((cutFibreF (pdQ (cutScaleOf sT sF)) R Mv).unitChart x b) ∧
        ∀ v, SymPlGH.Paper.Section17.cutStrandLR (pdQ (cutScaleOf sT sF)) R Pl Mv (cg • statePinA _ _ R O₀ t₀) b b *ᵥ v = v ↔
          ∃ X, (cutFibreF (pdQ (cutScaleOf sT sF)) R Mv).unitChart x b X = v)
      (HG : GradeFactorsA _ _ R (fun t => cg • statePinA _ _ R O₀ t))
      (hgm : GradedMulR _ _ R (fun t => cg • statePinA _ _ R O₀ t) mulIdx)
      (hl : ∀ h, mulIdx t₀ h = h) (hr : ∀ h, mulIdx h t₀ = h),
    (∀ i p q a, gradingOp ((cutFermionFibre (pdQ (cutScaleOf sT sF)) R Mv).pairPar (.letter qStrandL) a a) *ᵥ x i p q a =
      x (halfSwap Zb.r i) p q a) ∧
    (letI := sh.instGl1; letI := sh.instGl4; ∀ (γ : Fin D) (a : J₀),
      SymPlGH.Paper.Section17.ColourWireBijHalves (pdQ (cutScaleOf sT sF)) R Pl Mv (gr := fun t => cg • statePinA _ _ R O₀ t) hx hch
        HG hgm hl hr (halfSwap Zb.r) γ a (sh.gtr γ • a)) ∧
    ∀ (o : Bool) (a b : J₀),
      SymPlGH.Paper.Section17.ProjSlots _ (cutF_matrixUnitActsX (pdQ (cutScaleOf sT sF)) R Mv hx (fun _ => rfl) o) a b

/-- **The shared data of the records at the cut with Lemma 17.21 (i)–(iv)**: the closures of the rows as partial
traces and the moment lines (ii), (iii), at every palette data of the cut; and (i), (iv) for both types of the graded
blocks. -/
def SlotsAll {D : ℕ} [NeZero D]
    (O₀ : OpenedPoints (DaggerKaroubi.monoidalDagger d) (R.w (Word.letter (none : PLetter Lf.period))) D)
    {Pr : R.w αA ⟶ R.w αA} {m m' : ℕ}
    {Ue : Fin m → (𝟙_ (DaggerKaroubi d.toComplexDagger) ⟶ R.w αA)} {Vo : Fin m' → (fo ⟶ R.w αA)}
    {M : Fin m ⊕ Fin m' → Fin m ⊕ Fin m' → Fin m ⊕ Fin m' → ℂ} {eu : Fin m ⊕ Fin m' → ℂ}
    (hP : SuperPoints (DaggerKaroubi.monoidalDagger d) ε Pr Ue Vo
      (Palette.mulReadA _ _ R) (Palette.unitReadA _ _ R) M eu)
    {n : ℕ} (eqv : Fin m ⊕ Fin m' ≃ Fin n) {s : ℂ}
    (laws : SpecialDaggerFrobeniusMatrix (coordMul eqv s M) (colOf (coordUnit eqv s eu)) 1)
    (hn : star (coordUnit eqv s eu) ⬝ᵥ coordUnit eqv s eu = n)
    (Zb : (hP.coordAlgebra eqv s laws hn).EvenBlocks) {Dk : ℕ} (cg : ℂ) {mulIdx : Fin D → Fin D → Fin D}
    {t₀ : Fin D} {c : ℂ} (Bf : FermionBraiding (DaggerKaroubi.monoidalDagger d) fo ε) : Type 1 :=
  (sh : FermionCutShared R Mv O₀ hP eqv laws hn Zb cg Bf (Dk := Dk) (mulIdx := mulIdx) (t₀ := t₀) (c := c)) ×
    PLift (ClosuresProp R Mv ∧ SlotsPropM R Mv sh ∧ SlotsPropQ R Mv sh)

set_option maxHeartbeats 4000000 in
/-- (i) and (iv) for blocks of dimension `B²`, from the matrix-unit vectors of `UnitsSharedM`, the grade pins and the
scaled coisometry of the grade factors. -/
theorem slotsPropM_of {D : ℕ} [NeZero D]
    {O₀ : OpenedPoints (DaggerKaroubi.monoidalDagger d) (R.w (Word.letter (none : PLetter Lf.period))) D}
    {Pr : R.w αA ⟶ R.w αA} {m m' : ℕ}
    {Ue : Fin m → (𝟙_ (DaggerKaroubi d.toComplexDagger) ⟶ R.w αA)} {Vo : Fin m' → (fo ⟶ R.w αA)}
    {M : Fin m ⊕ Fin m' → Fin m ⊕ Fin m' → Fin m ⊕ Fin m' → ℂ} {eu : Fin m ⊕ Fin m' → ℂ}
    {hP : SuperPoints (DaggerKaroubi.monoidalDagger d) ε Pr Ue Vo
      (Palette.mulReadA _ _ R) (Palette.unitReadA _ _ R) M eu}
    {n : ℕ} {eqv : Fin m ⊕ Fin m' ≃ Fin n} {s : ℂ}
    {laws : SpecialDaggerFrobeniusMatrix (coordMul eqv s M) (colOf (coordUnit eqv s eu)) 1}
    {hn : star (coordUnit eqv s eu) ⬝ᵥ coordUnit eqv s eu = n}
    {Zb : (hP.coordAlgebra eqv s laws hn).EvenBlocks} {Dk : ℕ} {cg : ℂ} {mulIdx : Fin D → Fin D → Fin D}
    {t₀ : Fin D} {c : ℂ} {Bf : FermionBraiding (DaggerKaroubi.monoidalDagger d) fo ε}
    (us : UnitsSharedM R Mv O₀ hP eqv laws hn Zb cg Bf (Dk := Dk) (mulIdx := mulIdx) (t₀ := t₀) (c := c))
    (pins : FermionCutPins R O₀ cg c mulIdx t₀) {k : ℂ}
    (hco : SymPlGH.Paper.Section17.CoisometryFamily _ _ R (fun t => cg • statePinA _ _ R O₀ t) k mulIdx) :
    SlotsPropM R Mv us.1 := by
  intro B _ hDk
  rcases us.2.down B hDk with ⟨Z, hZalg, hZproj, upar, cu, hcu, hcz, sT, sF, hx, -, hch⟩
  refine ⟨Z, hZalg, hZproj, sT, sF, _, hx, hch, pins.factors, pins.graded, pins.one_left, pins.one_right, ?_,
    fun o a b => SymPlGH.Paper.Section17.proj_slots _ a b⟩
  letI := us.1.instGl1
  letI := us.1.instGl4
  intro γ a
  exact SymPlGH.Paper.Section17.cutF_colourWire_bij (gr := fun t => cg • statePinA _ _ R O₀ t)
    (t₀ := t₀) (mulIdx := mulIdx) _ R Pl Mv hx hch pins.factors pins.graded pins.one_left
    pins.one_right hco (Tu) us.1.Rf us.1.hgrS us.1.hgtr us.1.htm us.1.ht₀ pins.comm γ a

set_option maxHeartbeats 4000000 in
/-- (i) and (iv) for blocks of dimension `2 B²`, from the matrix-unit vectors of `UnitsSharedQ`, the grade pins and
the scaled coisometry of the grade factors. -/
theorem slotsPropQ_of {D : ℕ} [NeZero D]
    {O₀ : OpenedPoints (DaggerKaroubi.monoidalDagger d) (R.w (Word.letter (none : PLetter Lf.period))) D}
    {Pr : R.w αA ⟶ R.w αA} {m m' : ℕ}
    {Ue : Fin m → (𝟙_ (DaggerKaroubi d.toComplexDagger) ⟶ R.w αA)} {Vo : Fin m' → (fo ⟶ R.w αA)}
    {M : Fin m ⊕ Fin m' → Fin m ⊕ Fin m' → Fin m ⊕ Fin m' → ℂ} {eu : Fin m ⊕ Fin m' → ℂ}
    {hP : SuperPoints (DaggerKaroubi.monoidalDagger d) ε Pr Ue Vo
      (Palette.mulReadA _ _ R) (Palette.unitReadA _ _ R) M eu}
    {n : ℕ} {eqv : Fin m ⊕ Fin m' ≃ Fin n} {s : ℂ}
    {laws : SpecialDaggerFrobeniusMatrix (coordMul eqv s M) (colOf (coordUnit eqv s eu)) 1}
    {hn : star (coordUnit eqv s eu) ⬝ᵥ coordUnit eqv s eu = n}
    {Zb : (hP.coordAlgebra eqv s laws hn).EvenBlocks} {Dk : ℕ} {cg : ℂ} {mulIdx : Fin D → Fin D → Fin D}
    {t₀ : Fin D} {c : ℂ} {Bf : FermionBraiding (DaggerKaroubi.monoidalDagger d) fo ε}
    (us : UnitsSharedQ R Mv O₀ hP eqv laws hn Zb cg Bf (Dk := Dk) (mulIdx := mulIdx) (t₀ := t₀) (c := c))
    (pins : FermionCutPins R O₀ cg c mulIdx t₀) {k : ℂ}
    (hco : SymPlGH.Paper.Section17.CoisometryFamily _ _ R (fun t => cg • statePinA _ _ R O₀ t) k mulIdx) :
    SlotsPropQ R Mv us.1 := by
  obtain ⟨sh, ⟨hus⟩⟩ := us
  show SlotsPropQ R Mv sh
  intro B _ hDk
  rcases hus B hDk with ⟨Z, hZalg, hZproj, u, hu, hγu, hsum, sT, sF, hx, hpar, hch⟩
  have hxθ : ∀ i p q a, gradingOp ((cutFermionFibre (pdQ (cutScaleOf sT sF)) R Mv).pairPar (.letter qStrandL) a a) *ᵥ
      (cutReadingB (pdQ (cutScaleOf sT sF)) R).superComp Mv (Bf.leftFermion Mv)
        (fun k => Ue k ≫ cutOutEven (pdQ (cutScaleOf sT sF)) R _ cutL_even_eq)
        (fun j => Vo j ≫ cutOutEven (pdQ (cutScaleOf sT sF)) R _ cutL_even_eq) (Ec) s (u i p q) a =
      (cutReadingB (pdQ (cutScaleOf sT sF)) R).superComp Mv (Bf.leftFermion Mv)
        (fun k => Ue k ≫ cutOutEven (pdQ (cutScaleOf sT sF)) R _ cutL_even_eq)
        (fun j => Vo j ≫ cutOutEven (pdQ (cutScaleOf sT sF)) R _ cutL_even_eq) (Ec) s (u (halfSwap Zb.r i) p q) a := by
    intro i p q a
    obtain ⟨⟨l, j⟩, rfl⟩ := finProdFinEquiv.surjective i
    rw [halfSwap_apply]
    exact hpar l j p q a
  refine ⟨Z, hZalg, hZproj, sT, sF, _, hx, hch, pins.factors, pins.graded, pins.one_left, pins.one_right, hxθ, ?_,
    fun o a b => SymPlGH.Paper.Section17.proj_slots _ a b⟩
  letI := sh.instGl1
  letI := sh.instGl4
  intro γ a
  exact SymPlGH.Paper.Section17.cutF_colourWire_bij_halves (gr := fun t => cg • statePinA _ _ R O₀ t)
    (t₀ := t₀) (mulIdx := mulIdx) _ R Pl Mv hx hch pins.factors pins.graded pins.one_left
    pins.one_right hco (Tu) sh.Rf sh.hgrS sh.hgtr sh.htm sh.ht₀ pins.comm hxθ (halfSwap_halfSwap Zb.r) γ a

/-- **Lemma 17.21 (i)–(iv) on the shared data, by the type of the graded blocks**: from the matrix-unit vectors of
both types, the grade pins, the scaled coisometry and the type of the blocks (dimension `B²` or `2 B²`). -/
theorem slotsAll_of {D : ℕ} [NeZero D]
    {O₀ : OpenedPoints (DaggerKaroubi.monoidalDagger d) (R.w (Word.letter (none : PLetter Lf.period))) D}
    {Pr : R.w αA ⟶ R.w αA} {m m' : ℕ}
    {Ue : Fin m → (𝟙_ (DaggerKaroubi d.toComplexDagger) ⟶ R.w αA)} {Vo : Fin m' → (fo ⟶ R.w αA)}
    {M : Fin m ⊕ Fin m' → Fin m ⊕ Fin m' → Fin m ⊕ Fin m' → ℂ} {eu : Fin m ⊕ Fin m' → ℂ}
    {hP : SuperPoints (DaggerKaroubi.monoidalDagger d) ε Pr Ue Vo
      (Palette.mulReadA _ _ R) (Palette.unitReadA _ _ R) M eu}
    {n : ℕ} {eqv : Fin m ⊕ Fin m' ≃ Fin n} {s : ℂ}
    {laws : SpecialDaggerFrobeniusMatrix (coordMul eqv s M) (colOf (coordUnit eqv s eu)) 1}
    {hn : star (coordUnit eqv s eu) ⬝ᵥ coordUnit eqv s eu = n}
    {Zb : (hP.coordAlgebra eqv s laws hn).EvenBlocks} {Dk : ℕ} {cg : ℂ} {mulIdx : Fin D → Fin D → Fin D}
    {t₀ : Fin D} {c : ℂ} {Bf : FermionBraiding (DaggerKaroubi.monoidalDagger d) fo ε}
    (hM : Nonempty (UnitsSharedM R Mv O₀ hP eqv laws hn Zb cg Bf (Dk := Dk) (mulIdx := mulIdx) (t₀ := t₀) (c := c)))
    (hQ : Nonempty (UnitsSharedQ R Mv O₀ hP eqv laws hn Zb cg Bf (Dk := Dk) (mulIdx := mulIdx) (t₀ := t₀) (c := c)))
    (pins : FermionCutPins R O₀ cg c mulIdx t₀) {k : ℂ}
    (hco : SymPlGH.Paper.Section17.CoisometryFamily _ _ R (fun t => cg • statePinA _ _ R O₀ t) k mulIdx)
    (hty : ∃ B : ℕ, 0 < B ∧ ((∀ l, Zb.k l = B ^ 2) ∨ ∀ l, Zb.k l = 2 * B ^ 2)) (hk : ∀ l, Zb.k l = Dk) :
    Nonempty (SlotsAll R Mv O₀ hP eqv laws hn Zb cg Bf (Dk := Dk) (mulIdx := mulIdx) (t₀ := t₀) (c := c)) := by
  obtain ⟨B, hB, hkB⟩ := hty
  obtain ⟨us⟩ := hM
  have hm0 := us.1.hm0
  have hn0 : n ≠ 0 := by
    have hc' := Fintype.card_congr eqv
    simp only [Fintype.card_sum, Fintype.card_fin] at hc'
    omega
  have hN : (hP.coordAlgebra eqv s laws hn).N ≠ 0 := by
    rw [SymPlGH.Evaluation.Symmetric.SuperPoints.coordAlgebra_N]
    exact hn0
  have l₀ : Fin Zb.r := ⟨0, Zb.r_pos hN⟩
  rcases hkB with h | h
  · have hDk : Dk = B ^ 2 := (hk l₀).symm.trans (h l₀)
    refine ⟨⟨us.1, ⟨(closuresShared_of R Mv us.1).2.down, slotsPropM_of R Mv us pins hco, ?_⟩⟩⟩
    intro B' hB' hDk'
    exact absurd (hDk.symm.trans hDk') (SymPlGH.Evaluation.Odd.Matching.sq_ne_two_mul_sq (Nat.pos_of_ne_zero (NeZero.ne B')))
  · have hDk : Dk = 2 * B ^ 2 := (hk l₀).symm.trans (h l₀)
    obtain ⟨uq⟩ := hQ
    refine ⟨⟨uq.1, ⟨(closuresShared_of R Mv uq.1).2.down, ?_, slotsPropQ_of R Mv uq pins hco⟩⟩⟩
    intro B' hB' hDk'
    exact absurd (hDk'.symm.trans hDk) (SymPlGH.Evaluation.Odd.Matching.sq_ne_two_mul_sq hB)

/-- **Lemma 17.21 (i)–(iv) on the shared data, with the type of the blocks read off the half for blocks of dimension
`B²`** (`ActsHalfMatrixT` records the type and the dimension of the blocks). -/
theorem slotsAll_typed {D : ℕ} [NeZero D]
    {O₀ : OpenedPoints (DaggerKaroubi.monoidalDagger d) (R.w (Word.letter (none : PLetter Lf.period))) D}
    {Pr : R.w αA ⟶ R.w αA} {m m' : ℕ}
    {Ue : Fin m → (𝟙_ (DaggerKaroubi d.toComplexDagger) ⟶ R.w αA)} {Vo : Fin m' → (fo ⟶ R.w αA)}
    {M : Fin m ⊕ Fin m' → Fin m ⊕ Fin m' → Fin m ⊕ Fin m' → ℂ} {eu : Fin m ⊕ Fin m' → ℂ}
    {hP : SuperPoints (DaggerKaroubi.monoidalDagger d) ε Pr Ue Vo
      (Palette.mulReadA _ _ R) (Palette.unitReadA _ _ R) M eu}
    {n : ℕ} {eqv : Fin m ⊕ Fin m' ≃ Fin n} {s : ℂ}
    {laws : SpecialDaggerFrobeniusMatrix (coordMul eqv s M) (colOf (coordUnit eqv s eu)) 1}
    {hn : star (coordUnit eqv s eu) ⬝ᵥ coordUnit eqv s eu = n}
    {Zb : (hP.coordAlgebra eqv s laws hn).EvenBlocks} {Dk : ℕ} {cg : ℂ} {mulIdx : Fin D → Fin D → Fin D}
    {t₀ : Fin D} {c : ℂ} {Bf : FermionBraiding (DaggerKaroubi.monoidalDagger d) fo ε}
    {k : ℂ}
    (hM : Nonempty (UnitsSharedM R Mv O₀ hP eqv laws hn Zb cg Bf (Dk := Dk) (mulIdx := mulIdx) (t₀ := t₀) (c := c)))
    (hQ : Nonempty (UnitsSharedQ R Mv O₀ hP eqv laws hn Zb cg Bf (Dk := Dk) (mulIdx := mulIdx) (t₀ := t₀) (c := c)))
    (pins : FermionCutPins R O₀ cg c mulIdx t₀)
    (hco : SymPlGH.Paper.Section17.KarCo _ _ R O₀ cg k mulIdx)
    (ht : Nonempty (ActsHalfMatrixT R Mv O₀ hP eqv laws hn Zb cg Bf (Dk := Dk) (mulIdx := mulIdx) (t₀ := t₀)
      (c := c))) :
    Nonempty (SlotsAll R Mv O₀ hP eqv laws hn Zb cg Bf (Dk := Dk) (mulIdx := mulIdx) (t₀ := t₀) (c := c)) :=
  ht.elim fun t => slotsAll_of R Mv hM hQ pins (k := k) hco t.2.down.1 t.2.down.2.1

end Fields

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
