module

public import SymPlGH.Paper.Section17AdjointAtCut
public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutFermionSharedAtGU
public import SymPlGH.Paper.Section17BlockSizeRange
public import SymPlGH.Paper.Section17CoordInner
public import SymPlGH.Algebra.SuperStar.SuperDiagonalUnitsTyped

/-!
# Lemma 17.19 (one summand size) at the fermionic cut

* `block_size_cut`: the last sentence of Lemma 17.19 at the fermionic cut, for super points of the strand resolving
  the vacuum `Q₀` (the wire `𝒜₀`): the projection `Π` onto the span of the units of the summands is the
  separability operator of the coordinate superalgebra, the coordinates of the map `Π̂` of the calculus, and the
  product restricted to the range of `Π` is the map `μ ∘ (Π̂ ⊗ Π̂)` of the calculus.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section17BlockSizeCut

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.Evaluation.Parity SymPlGH.Decision.Spaces Word
open SymPlGH.Evaluation.Ordinary
open SymPlGH.Evaluation.Ordinary.TypedRecord SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon
open SymPlGH.Evaluation.Symmetric SymPlGH.ComplexDagger SymPlGH.CompactOpening SymPlGH.IdempotentCompletion
open SymPlGH.Evaluation.Ordinary.Palette (statePalette PLetter RoleParity stateZReading ZChart)
open SymPlGH.CopyPartition (SpecialDaggerFrobeniusMatrix)
open SymPlGH.Paper.EdgeMirrorCut SymPlGH.Paper.EdgeCut SymPlGH.Paper.Section17AdjointCut
open SymPlGH.Paper.BlockSizeCalculus
open SymPlGH.Algebra.SuperStar
open PlanarCounting.Statement SymPlGH.GHStatement
open OrderedCoordinateMatrix Matrix
open scoped Matrix Kronecker

attribute [local instance] karoubiLinear IdempotentCompletion.monoidal
  CompactOpening.karoubi_monoidal_preadditive CompactOpening.karoubi_monoidal_linear
attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq


section Algebra

open SymPlGH.Algebra.SuperStar.FinSuperStarAlgebra

/-- **The summands of `𝒜₀` and their size** (Lemma 17.19, all but the last sentence), for a coordinate
superalgebra `A` whose graded blocks `Z` all have the dimension `K`: there are a multiplicity `μ ∈ {1, 2}` and
diagonal units of a size `B > 0` with `K = μ B²`; at `μ = 1` every summand is a matrix algebra with its parity a
diagonal matrix of signs, at `μ = 2` it is `Mat_B(ℂ) ⊗ ℂ[ε]/(ε² - 1)` with `ε` odd and central; without its parity
`A` is the sum of algebras of all matrices of one order `n`, one per block of matrix type and two per block of
Clifford type, on each of which `x ↦ x†` is the adjoint of matrices, `⟨x, y⟩ = n Tr(x* y)` and `⟨u, x⟩ = n Tr(x)`. -/
abbrev SummandSize (A : FinSuperStarAlgebra) (Z : A.EvenBlocks) (K : ℕ) : Prop :=
  (∃ (μ B : ℕ) (U : SuperDiagonalUnits A Z B), (μ = 1 ∨ μ = 2) ∧ 0 < B ∧ (∀ l, Z.k l = μ * B ^ 2) ∧
      (μ = 1 → ∀ l p x, A.γ *ᵥ x = -x → A.mul (A.mul (U.y l p) x) (U.y l p) = 0) ∧
      (μ = 2 → ∃ c : Fin A.N → ℂ, A.γ *ᵥ c = -c ∧ A.Central c ∧ A.mul c c = A.u ∧ A.sstar c = c ∧
        ∀ l p x, A.γ *ᵥ x = -x → ∃ ν : ℂ, A.mul (A.mul (U.y l p) x) (U.y l p) = ν • A.mul (U.y l p) c)) ∧
  (∃ (n : ℕ) (t sz : Fin Z.r → ℕ) (S : ∀ l, Fin (t l) → SymPlGH.Paper.Section17.MatrixSummand A (sz l)), (∀ l, sz l = n) ∧
      (∀ l, SymPlGH.Paper.Section17.BlockType (Z.z l) (S l) K) ∧ (∀ l, ∑ i, (S l i).unit = Z.z l) ∧
      ∑ l, ∑ i, (S l i).unit = A.u ∧
      (∀ l i i', A.mul (S l i).unit (S l i').unit = if i = i' then (S l i).unit else 0) ∧
      (∀ l i (X : Matrix (Fin (sz l)) (Fin (sz l)) ℂ),
        SymPlGH.Paper.EdgeCalculus.cupDagger A ((S l i).c *ᵥ matCoords X) = (S l i).c *ᵥ matCoords Xᴴ) ∧
      (∀ l i (X Y : Matrix (Fin (sz l)) (Fin (sz l)) ℂ),
        inner ((S l i).c *ᵥ matCoords X) ((S l i).c *ᵥ matCoords Y) = (n : ℂ) * (Xᴴ * Y).trace) ∧
      ∀ l i (X : Matrix (Fin (sz l)) (Fin (sz l)) ℂ), inner A.u ((S l i).c *ᵥ matCoords X) = (n : ℂ) * X.trace)

theorem summandSize_of {A : FinSuperStarAlgebra} (hsp : A.m * A.mᴴ = 1) (Z : A.EvenBlocks) {K : ℕ}
    (hK : ∀ l, Z.k l = K) : SummandSize A Z K :=
  ⟨exists_typedDiagonalUnits Z hK, SymPlGH.Paper.Section17.matrixSummands_coordInner hsp Z hK⟩

end Algebra

section Cut

variable {q : ℕ} {P : Presentation q}
  {Lf : SymPlGH.Assembly.OrdinaryLift fun x y => P.field.complexEmbedding (Matrix.of P.interaction.table x y)}
  {hdiag : ∀ a, Lf.core a a = 1} {scale : Lf.scale = 1}
  {frt : SymPlGH.FiniteType.OrdinaryFRT (Matrix.of P.interaction.table)}
  {r₀ : ℕ} {hr₀ : Odd r₀} {hrh₀ : r₀ < Lf.period} {hW₀ : ∃ a, liftMoment Lf a r₀ ≠ 0} [NeZero Lf.period]
  (pd : CutPalData Lf hdiag scale frt hr₀ hrh₀ hW₀)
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

set_option hygiene false in
local notation "RZ" => stateZReading pd.Z R

/-- **The last sentence of Lemma 17.19 at the cut**, for points `U`, `V` of the strand read through a coordinate
superalgebra `A` (numbering `eqv`, scale `s`) with blocks `Zb`: the separability operator of `A` is the orthogonal
projection onto the span of the units of the summands, the coordinates of the map `Π̂` of the calculus of the record
are this projection at every face label and zero between different face labels, the range is closed under the
product, and the map `∇ ∘ (Π̂ ⊗ Π̂)` of the calculus has the coordinates of the product restricted to the range. -/
abbrev BlockCalcAt {extra : Finset ℂ} (Rf : PhysRecordField P (physCover Tu extra))
    (Q₀ : (statePalette (PD) (PW)).homSpan (.letter (some CompiledLetter.even)) (.letter (some CompiledLetter.even)))
    {m m' : ℕ} (U : Fin m → (𝟙_ (DaggerKaroubi d.toComplexDagger) ⟶ (cutReadingB pd R).w (.letter qStrandL)))
    (V : Fin m' → (fo ⟶ (cutReadingB pd R).w (.letter qStrandL))) {A : FinSuperStarAlgebra}
    (eqv : Fin m ⊕ Fin m' ≃ Fin A.N) (s : ℂ) (B : FermionBraiding (DaggerKaroubi.monoidalDagger d) fo ε)
    (Zb : A.EvenBlocks) : Prop :=
    (LinearMap.IsProj (Submodule.span ℂ (Set.range Zb.z)) (Matrix.toLin' A.sep) ∧
      A.sepᴴ = A.sep) ∧
    (∀ b z, (fibreZ pd R Mv).map (projHat s (cutToZ pd (mulS pd Rf)) (cutToZ pd (unitS pd Rf))
        (strandZ pd _ (cutL_eq .even) Q₀) (crossAZ pd _ (cutL_eq .even))) b b *ᵥ
          (RZ).superComp Mv (B.leftFermion Mv) U V eqv s z b =
        (RZ).superComp Mv (B.leftFermion Mv) U V eqv s
          (A.sep *ᵥ z) b) ∧
    (∀ a b, a ≠ b → (fibreZ pd R Mv).map (projHat s (cutToZ pd (mulS pd Rf)) (cutToZ pd (unitS pd Rf))
        (strandZ pd _ (cutL_eq .even) Q₀) (crossAZ pd _ (cutL_eq .even))) a b = 0) ∧
    (∀ x y, A.sep *ᵥ A.mul
        (A.sep *ᵥ x) (A.sep *ᵥ y) =
      A.mul (A.sep *ᵥ x)
        (A.sep *ᵥ y)) ∧
    (∀ b x y, (fibreZ pd R Mv).map (prodHat s (cutToZ pd (mulS pd Rf)) (cutToZ pd (unitS pd Rf))
        (strandZ pd _ (cutL_eq .even) Q₀) (crossAZ pd _ (cutL_eq .even))) b b *ᵥ
        ((fibreZ pd R Mv).J (.letter qStrandL) (.letter qStrandL) b b *ᵥ
          relTensorVec (I₁ := fun k => (fibreZ pd R Mv).Idx (.letter qStrandL) b k)
            (I₂ := fun k => (fibreZ pd R Mv).Idx (.letter qStrandL) k b) b
            ((RZ).superComp Mv (B.leftFermion Mv) U V eqv s x b)
            ((RZ).superComp Mv (B.leftFermion Mv) U V eqv s y b)) =
      (RZ).superComp Mv (B.leftFermion Mv) U V eqv s
        (A.mul (A.sep *ᵥ x)
          (A.sep *ᵥ y)) b)

/-- **The last sentence of Lemma 17.19 at the fermionic cut.** For super points `Sp` of the strand resolving the
vacuum `Q₀` (the wire `𝒜₀`), whose points pass the passage `P_{𝒜₀𝒜₀}` of the strand through itself, and the blocks
`Zb` of their coordinate superalgebra `A`: the separability operator of `A` is the orthogonal projection `Π` onto
the span of the units of the summands; the map `Π̂` of the calculus of the record (built from the product `∇`, the
unit `u`, the vacuum and the passage of the strand) has at every face label the coordinates `Π` and between
different face labels the coordinates zero; the range of `Π` is closed under the product; and the map
`∇ ∘ (Π̂ ⊗ Π̂)` of the calculus has the coordinates of the product restricted to the range of `Π`. -/
theorem block_size_cut {extra : Finset ℂ} (Rf : PhysRecordField P (physCover Tu extra))
    (Q₀ : (statePalette (PD) (PW)).homSpan (.letter (some CompiledLetter.even)) (.letter (some CompiledLetter.even)))
    (Sp : CutSuperPoints pd R ε Q₀) (h₁f : ∀ g : 𝟙_ (DaggerKaroubi d.toComplexDagger) ⟶ fo, g = 0)
    (B : FermionBraiding (DaggerKaroubi.monoidalDagger d) fo ε)
    (hU : ∀ i, (RZ).PointPasses (Sp.U i) ((RZ).G (crossAZ pd _ (cutL_eq .even))))
    (hV : ∀ j, (RZ).OddPointPasses B.toHalfBraiding (Sp.V j) ((RZ).G (crossAZ pd _ (cutL_eq .even))))
    (Zb : (CutSuperPoints.coordAlgebra Q₀ Sp).EvenBlocks) :
    BlockCalcAt pd R Mv Rf Q₀ Sp.U Sp.V (CutSuperPoints.coordEquiv Q₀ Sp) Sp.s B Zb := by
  have hc : RoleParity (physRoleOf Tu Rf ((physRoles Tu Rf).coupon .copy)) := by
    rw [physRoles_roleOf_coupon]; exact trivial
  have hr : RoleParity (physRoleOf Tu Rf ((physRoles Tu Rf).coupon .root)) := by
    rw [physRoles_roleOf_coupon]; exact trivial
  have ePM : (RZ).pointMul (cutToZ pd (mulS pd Rf)) = mulCut pd R :=
    cutPointMul_eq (pd := pd) (R := R) Rf hc (cutSigIn_copy Tu Rf) (cutSigOut_copy Tu Rf)
  have hη : (RZ).e₀.inv ≫ (RZ).G (cutToZ pd (unitS pd Rf)) = ∑ k, Sp.e (.inl k) • Sp.U k := by
    change (cutReadingB pd R).e₀.inv ≫ (cutReadingB pd R).G
      (cutUnitG pd Tu Rf hr (cutSigIn_root Tu Rf) (cutSigOut_root Tu Rf)) = _
    rw [cutUnitG_read (pd := pd) (R := R) Rf hr (cutSigIn_root Tu Rf) (cutSigOut_root Tu Rf), Iso.inv_hom_id_assoc]
    exact Sp.points.unit
  have hsum : ∑ i, (DaggerKaroubi.monoidalDagger d).adjoint (Sp.U i) ≫ Sp.U i +
      ∑ j, (DaggerKaroubi.monoidalDagger d).adjoint (Sp.V j) ≫ Sp.V j =
        (RZ).G (strandZ pd _ (cutL_eq .even) Q₀) := by
    rw [stateZReading_G_strandZ]
    exact Sp.points.total.symm
  have hfix : ∀ b x, (fibreZ pd R Mv).map (strandZ pd _ (cutL_eq .even) Q₀) b b *ᵥ
      (RZ).superComp Mv (B.leftFermion Mv) Sp.U Sp.V (CutSuperPoints.coordEquiv Q₀ Sp) Sp.s x b =
      (RZ).superComp Mv (B.leftFermion Mv) Sp.U Sp.V (CutSuperPoints.coordEquiv Q₀ Sp) Sp.s x b := by
    intro b x
    have h := cutSuperComp_vac (B.leftFermion Mv) Sp.U Sp.V (CutSuperPoints.coordEquiv Q₀ Sp) Sp.s Q₀
      (Sp.points.U_comp_proj h₁f) (CutSuperPoints.V_comp_strand Q₀ Sp h₁f) x b
    rw [superComp_cut_eq] at h
    exact h
  have honto : ∀ b v, (fibreZ pd R Mv).map (strandZ pd _ (cutL_eq .even) Q₀) b b *ᵥ v = v →
      ∃ x, v = (RZ).superComp Mv (B.leftFermion Mv) Sp.U Sp.V (CutSuperPoints.coordEquiv Q₀ Sp) Sp.s x b := by
    intro b v hv
    obtain ⟨x, hx⟩ := superComp_onto_vacRange (B.leftFermion Mv) Sp.U Sp.V (CutSuperPoints.coordEquiv Q₀ Sp)
      Sp.s Sp.hs Q₀ Sp.points.total.symm b v hv
    exact ⟨x, hx.trans (superComp_cut_eq pd R Mv _ _ _ _ _ x b)⟩
  exact blockSize_projection_calculus_range Mv (RZ) B Sp.U Sp.V (CutSuperPoints.coordEquiv Q₀ Sp) Sp.s
    (cutToZ pd (mulS pd Rf)) (cutToZ pd (unitS pd Rf)) (strandZ pd _ (cutL_eq .even) Q₀) (crossAZ pd _ (cutL_eq .even))
    Sp.points.orthU Sp.points.orthV
    (fun i j => by rw [ePM]; exact Sp.points.ee i j) (fun i j => by rw [ePM]; exact Sp.points.eo i j)
    (fun i j => by rw [ePM]; exact Sp.points.oe i j) (fun i j => by rw [ePM]; exact Sp.points.oo i j)
    Sp.points.coeff_shape (Sp.points.coordAlgebra_mul Sp.eqv Sp.s Sp.laws Sp.hn)
    (fun b => cutVacF_conjTranspose pd R Mv Q₀ Sp b) (fun b => cutVacAt_idem pd R Mv Q₀ Sp h₁f b b)
    hfix honto (Sp.points.coordAlgebra_γ Sp.eqv Sp.s Sp.laws Sp.hn) Sp.hs hη Sp.points.unit_odd
    (Sp.points.coordAlgebra_u Sp.eqv Sp.s Sp.laws Sp.hn) hsum hU hV
    (Sp.points.coordAlgebra_special Sp.eqv Sp.s Sp.laws Sp.hn) Zb

end Cut

section Statement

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
  {J₀ : Type} [Fintype J₀] [DecidableEq J₀] {Pl : PointedLabels (DaggerKaroubi.monoidalDagger d) (J₀ × Bool)}
  {fo : DaggerKaroubi d.toComplexDagger} {ε : fo ⊗ fo ≅ 𝟙_ (DaggerKaroubi d.toComplexDagger)}
  (Mv : FermionMove Pl fo ε)

set_option hygiene false in
local notation "PD" => physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀
set_option hygiene false in
local notation "PW" => physWords Lf hdiag scale frt hr₀ hrh₀ hW₀
set_option hygiene false in
local notation "αA" => (Word.letter (some CompiledLetter.even : PLetter Lf.period))
set_option hygiene false in
local notation "Tu" => PhysTagsC.unit Lf hdiag scale frt hr₀ hrh₀ hW₀
set_option hygiene false in
local notation "cbS" => (s * ((Real.sqrt Dk : ℝ) : ℂ))
set_option hygiene false in
local notation "cCS" => ((((Real.sqrt Dk : ℝ) : ℂ)⁻¹) * (star s)⁻¹)
set_option hygiene false in
local notation "cZS" => star (star s * ((((Real.sqrt Dk : ℝ) : ℂ)⁻¹) * (Dk : ℂ)))
set_option hygiene false in
local notation "pdA" => cutPd Lf hdiag scale frt hr₀ hrh₀ hW₀ Z hZalg hZproj (cCS * cCS)⁻¹ sh.cCounit
  (SymPlGH.Evaluation.Ordinary.Palette.readBNorm cg cbS)
  (SymPlGH.Evaluation.Ordinary.Palette.readXNorm c cg⁻¹ cbS) (cZS * cZS * ((Zb.r : ℂ) * Zb.r))⁻¹
  (cutScaleOf sT sF)
set_option hygiene false in
local notation "AA" => hP.coordAlgebra eqv s laws hn
set_option hygiene false in
local notation "scA" => (cutReadingB (pdA) R).superCompLin Mv (Bf.leftFermion Mv)
  (fun k => Ue k ≫ cutOutEven (pdA) R _ cutL_even_eq) (fun k => Vo k ≫ cutOutEven (pdA) R _ cutL_even_eq)
  (hP.coordEquiv eqv s laws hn) s


without_info_trees
/-- **The shared data of the records at the cut, with Lemma 17.19 at its fibres**: the shared data `sh` and, at every
chart of the record code letter and every scale, the summands of `𝒜₀` and their size at the dimension `Dk` of the
graded blocks (`SummandSize`) and the projection `Π` and the product on its range as maps of the calculus of the
record at every face label (`BlockCalcAt`). -/
def BlockSizeShared {D : ℕ} [NeZero D]
    (O₀ : OpenedPoints (DaggerKaroubi.monoidalDagger d) (R.w (Word.letter (none : PLetter Lf.period))) D)
    {Pr : R.w αA ⟶ R.w αA} {m m' : ℕ}
    {Ue : Fin m → (𝟙_ (DaggerKaroubi d.toComplexDagger) ⟶ R.w αA)} {Vo : Fin m' → (fo ⟶ R.w αA)}
    {M : Fin m ⊕ Fin m' → Fin m ⊕ Fin m' → Fin m ⊕ Fin m' → ℂ} {eu : Fin m ⊕ Fin m' → ℂ}
    (hP : SuperPoints (DaggerKaroubi.monoidalDagger d) ε Pr Ue Vo
      (SymPlGH.Evaluation.Ordinary.Palette.mulReadA _ _ R) (SymPlGH.Evaluation.Ordinary.Palette.unitReadA _ _ R) M eu)
    {n : ℕ} (eqv : Fin m ⊕ Fin m' ≃ Fin n) {s : ℂ}
    (laws : SpecialDaggerFrobeniusMatrix (coordMul eqv s M) (colOf (coordUnit eqv s eu)) 1)
    (hn : star (coordUnit eqv s eu) ⬝ᵥ coordUnit eqv s eu = n)
    (Zb : (hP.coordAlgebra eqv s laws hn).EvenBlocks) {Dk : ℕ} (cg : ℂ) {mulIdx : Fin D → Fin D → Fin D}
    {t₀ : Fin D} {c : ℂ} (Bf : FermionBraiding (DaggerKaroubi.monoidalDagger d) fo ε) : Type 1 :=
  (sh : FermionCutShared R Mv O₀ hP eqv laws hn Zb cg Bf (Dk := Dk) (mulIdx := mulIdx) (t₀ := t₀) (c := c)) ×
    PLift (∀ (Z : ZChart (PD) (PW)) (hZalg : ∀ r a, IsAlgebraic ℚ (Z.iso r a))
      (hZproj : Z.proj = SymPlGH.Evaluation.Ordinary.Palette.statePZ (PD) (PW)) (sT sF : ℂ),
      SummandSize (AA) Zb Dk ∧
      BlockCalcAt (pdA) R Mv sh.Rf sh.Q₀ (fun k => Ue k ≫ cutOutEven (pdA) R _ cutL_even_eq)
        (fun k => Vo k ≫ cutOutEven (pdA) R _ cutL_even_eq) (hP.coordEquiv eqv s laws hn) s Bf Zb)

without_info_trees
/-- Lemma 17.19 at the fibres of the shared data of the records at the cut. -/
def blockSizeShared_of {D : ℕ} [NeZero D]
    {O₀ : OpenedPoints (DaggerKaroubi.monoidalDagger d) (R.w (Word.letter (none : PLetter Lf.period))) D}
    {Pr : R.w αA ⟶ R.w αA} {m m' : ℕ}
    {Ue : Fin m → (𝟙_ (DaggerKaroubi d.toComplexDagger) ⟶ R.w αA)} {Vo : Fin m' → (fo ⟶ R.w αA)}
    {M : Fin m ⊕ Fin m' → Fin m ⊕ Fin m' → Fin m ⊕ Fin m' → ℂ} {eu : Fin m ⊕ Fin m' → ℂ}
    {hP : SuperPoints (DaggerKaroubi.monoidalDagger d) ε Pr Ue Vo
      (SymPlGH.Evaluation.Ordinary.Palette.mulReadA _ _ R) (SymPlGH.Evaluation.Ordinary.Palette.unitReadA _ _ R) M eu}
    {n : ℕ} {eqv : Fin m ⊕ Fin m' ≃ Fin n} {s : ℂ}
    {laws : SpecialDaggerFrobeniusMatrix (coordMul eqv s M) (colOf (coordUnit eqv s eu)) 1}
    {hn : star (coordUnit eqv s eu) ⬝ᵥ coordUnit eqv s eu = n}
    {Zb : (hP.coordAlgebra eqv s laws hn).EvenBlocks} {Dk : ℕ} {cg : ℂ} {mulIdx : Fin D → Fin D → Fin D}
    {t₀ : Fin D} {c : ℂ} {Bf : FermionBraiding (DaggerKaroubi.monoidalDagger d) fo ε}
    (sh : FermionCutShared R Mv O₀ hP eqv laws hn Zb cg Bf (Dk := Dk) (mulIdx := mulIdx) (t₀ := t₀) (c := c))
    (hs : s ≠ 0) (h₁f : ∀ g : 𝟙_ (DaggerKaroubi d.toComplexDagger) ⟶ fo, g = 0)
    (hpU : SymPlGH.Evaluation.Ordinary.Palette.PointsPass R Ue)
    (hpV : ∀ (b : PLetter Lf.period) (j : Fin m'), R.OddPointPasses Bf.toHalfBraiding (Vo j)
      (R.G (SymPlGH.Evaluation.Ordinary.Palette.stateLetterCross (PD) (PW) (some CompiledLetter.even) b)))
    (hk : ∀ l, Zb.k l = Dk) :
    BlockSizeShared R Mv O₀ hP eqv laws hn Zb cg Bf (Dk := Dk) (mulIdx := mulIdx) (t₀ := t₀) (c := c) :=
  ⟨sh, ⟨fun Z hZalg hZproj sT sF =>
    ⟨summandSize_of (hP.coordAlgebra_special eqv s laws hn) Zb hk,
      block_size_cut (pdA) R Mv sh.Rf sh.Q₀ (CutSuperPoints.ofStrand (pdA) R sh.Q₀ sh.hPr hP eqv hs laws hn) h₁f Bf
        (fun i => crossAZ_pointPasses (pdA) R _ cutL_even_eq (hpU _ i))
        (fun j => crossAZ_oddPointPasses (pdA) R _ cutL_even_eq _ (hpV _ j)) Zb⟩⟩⟩

end Statement

open Lean Meta Elab Tactic in
/-- Closes `Nonempty (BlockSizeShared …)` from `Nonempty (FermionCutShared …)`, `s ≠ 0` and the absence of arrows
from the unit to the fermion: applies `blockSizeShared_of` inside the given `Nonempty`. -/
local elab "finish_blockSize " hsh:ident hs:ident hf:ident hu:ident hv:ident hk:ident : tactic => withMainContext do
  let goal ← getMainGoal
  let gty := (← instantiateMVars (← goal.getType)).consumeMData
  unless gty.isAppOfArity ``Nonempty 1 do throwError "finish_blockSize: goal is not Nonempty: {gty}"
  let hshE := mkFVar (← getFVarId hsh)
  let nty := (← instantiateMVars (← inferType hshE)).consumeMData
  unless nty.isAppOfArity ``Nonempty 1 do throwError "finish_blockSize: not a Nonempty: {nty}"
  let α := nty.appArg!
  let mut sty := α.consumeMData
  for _ in [:12] do
    if sty.isAppOfArity ``FermionCutShared 51 then break
    sty := (mkAppN sty.getAppFn.consumeMData sty.getAppArgs).headBeta.consumeMData
  unless sty.isAppOfArity ``FermionCutShared 51 do
    throwError "finish_blockSize: unexpected head {sty.getAppFn} {sty.getAppNumArgs}"
  let a := sty.getAppArgs
  let β := gty.appArg!
  let hsE := mkFVar (← getFVarId hs)
  let hfE := mkFVar (← getFVarId hf)
  let huE := mkFVar (← getFVarId hu)
  let hvE := mkFVar (← getFVarId hv)
  let hkE := mkFVar (← getFVarId hk)
  let u ← getLevel α
  let v ← getLevel β
  let f ← withLocalDeclD `sh α fun sh =>
    mkLambdaFVars #[sh] (mkApp2 (mkConst ``Nonempty.intro [v]) β
      (mkAppN (mkConst ``blockSizeShared_of) (a ++ #[sh, hsE, hfE, huE, hvE, hkE])))
  goal.assign (ShareCommon.shareCommon' (mkAppN (mkConst ``Nonempty.elim [u]) #[α, gty, hshE, f]))
  replaceMainGoal []


section Top

attribute [local instance] SymPlGH.Evaluation.Symmetric.CodeOpeningData.OpenedGrades.group
  SymPlGH.Evaluation.Symmetric.CodeOpeningData.OpenedGrades.fintype

variable {q : ℕ} {P : Presentation q}
  (Lf : SymPlGH.Assembly.OrdinaryLift fun x y => P.field.complexEmbedding (Matrix.of P.interaction.table x y))
  (hdiag : ∀ a, Lf.core a a = 1) (scale : Lf.scale = 1)
  (frt : SymPlGH.FiniteType.OrdinaryFRT (Matrix.of P.interaction.table))
  {r₀ : ℕ} (hr₀ : Odd r₀) (hrh₀ : r₀ < Lf.period) (hW₀ : ∃ a, liftMoment Lf a r₀ ≠ 0) [NeZero Lf.period]

set_option hygiene false in
local notation "Pd" => physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀
set_option hygiene false in
local notation "Wd" => physWords Lf hdiag scale frt hr₀ hrh₀ hW₀

without_info_trees
/-- **Lemma 17.19 at every fermionic cut, at a given dimension of the graded blocks.** At the quantifiers of
`CutFermionSharedG`, the shared data of the records exist and, at every chart of the record code letter and every
scale, the summands of `𝒜₀` have the type and the inner product of Lemma 17.19 (`SummandSize`), and the projection
`Π` onto the span of the units of the summands and the product on its range are maps of the calculus of the record
at every face label (`BlockCalcAt`). -/
theorem block_size_at :
    CutFermionSharedG (Φ := liftTypedFamily Lf (Pd).hdiag (Pd).scale (Pd).frt)
      (Kin := SymPlGH.Evaluation.Ordinary.Palette.liftFamilyInput Pd) Pd Wd
      (@BlockSizeShared q P Lf hdiag scale frt r₀ hr₀ hrh₀ hW₀ _) := by
  have hpin := cutFermionSuperPinsAt_of Lf hdiag scale frt hr₀ hrh₀ hW₀
    (cutSectorVacPinAt Lf hdiag scale frt hr₀ hrh₀ hW₀)
  have hsh := cutFermionSharedAt_of Lf hdiag scale frt hr₀ hrh₀ hW₀ hpin
  intro Kc hG char D₁ hK hr hcr hLC G hlabel hZ iR iI fin T' monodromy Ssym hS sq hfib hInc fibreAdjoint
    fibreTensor fibreUnit Kf passageUnitary hpassage hτu hA hU hT hKf N iN S squares hL fl hf cf hco Bf m m' U V M e hP
    hpU hpV n eqv laws hn Zb Dk hk
  note_app hp := (hpin) Kc hG char D₁ hK hr hcr hLC G hlabel hZ iR iI fin T' monodromy Ssym hS sq hfib hInc
      fibreAdjoint fibreTensor fibreUnit Kf passageUnitary hpassage hτu hA hU hT hKf N iN S squares hL fl hf cf hco Bf
      m m' U V M e hP hpU hpV n eqv laws hn
  note_app hsh' := (hsh) Kc hG char D₁ hK hr hcr hLC G hlabel hZ iR iI fin T' monodromy Ssym hS sq hfib hInc
      fibreAdjoint fibreTensor fibreUnit Kf passageUnitary hpassage hτu hA hU hT hKf N iN S squares hL fl hf cf hco Bf
      m m' U V M e hP hpU hpV n eqv laws hn Zb Dk hk
  have hs : ((Real.sqrt ((Fintype.card G.Γ : ℕ) : ℝ) : ℝ) : ℂ) ≠ 0 := by
    have hpos : 0 < Fintype.card G.Γ := Fintype.card_pos
    exact_mod_cast (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hpos)).ne'
  have h₁f := hp.1
  finish_blockSize hsh' hs h₁f hpU hpV hk

open Lean Meta Elab Tactic in
/-- `note_blockDim h := hP eqv hs laws hn h₁f hε hvpin hc₀ hX hscale h1 Zb` adds `h`, the one dimension of the graded
blocks from `exists_blockDim_of_read`, with the reading read off the type of the super points `hP`. -/
local elab "note_blockDim " h:ident " := " xs:(ppSpace colGt ident)* : tactic => withMainContext do
  let vs ← xs.mapM fun x => return mkFVar (← getFVarId x)
  let hPty := (← inferType vs[0]!).consumeMData
  let u := hPty.getAppArgs
  let b := u.size
  unless b ≥ 13 && vs.size == 15 do throwError "unexpected SuperPoints spine"
  unless hPty.getAppFn.isConstOf ``SymPlGH.Evaluation.Symmetric.SuperPoints do throwError "expected SuperPoints"
  let μ := u[b - 4]!.consumeMData
  unless μ.getAppFn.isConstOf ``SymPlGH.Evaluation.Ordinary.Palette.mulReadA do throwError "expected mulReadA"
  -- `mulReadA` and `SuperPoints` omit the two unused monoidal instances; they are synthesized
  let pre0 := μ.getAppArgs
  unless pre0.size == 16 do throwError "unexpected mulReadA spine {pre0.size}"
  let Q := pre0[9]!
  let mpTy ← mkAppOptM ``CategoryTheory.MonoidalPreadditive #[some Q, some pre0[10]!, some pre0[11]!, some pre0[13]!]
  let mp ← synthInstance mpTy
  let mlTy ← mkAppOptM ``CategoryTheory.MonoidalLinear
    #[some (mkConst ``Complex), none, some Q, some pre0[10]!, some pre0[11]!, some pre0[12]!, some pre0[13]!, some mp]
  let ml ← synthInstance mlTy
  let pre := pre0.extract 0 14 ++ #[mp, ml] ++ pre0.extract 14 16
  let hsTy := (← inferType vs[2]!).consumeMData
  unless hsTy.isAppOfArity ``Ne 3 do throwError "expected nonzero scale"
  let s := hsTy.getAppArgs[1]!
  let args := pre ++
    #[u[b-10]!, u[b-13]!, u[b-12]!, u[b-6]!, u[b-5]!,
      u[b-8]!, u[b-2]!, u[b-1]!, u[b-7]!, vs[0]!,
      vs[13]!, vs[1]!, s] ++
    vs.extract 2 7 ++ #[vs[14]!] ++ vs.extract 7 13
  let c := ``SymPlGH.Evaluation.Ordinary.Palette.SuperPoints.exists_blockDim_of_read
  let ci ← getConstInfo c
  unless pre.size == 18 && args.size == ci.type.getForallBinderNames.length do
    throwError "unexpected block dimension arity {pre.size} {args.size} {ci.type.getForallBinderNames.length} {b}"
  let lvls := ci.levelParams.map fun _ => Level.zero
  let pf := mkAppN (mkConst c lvls) args
  let ty := (ci.instantiateTypeLevelParams lvls).getForallBody.instantiateRev args
  let g ← getMainGoal
  let g' ← g.assert h.getId ty pf
  let (_, g'') ← g'.intro1P
  replaceMainGoal [g'']

open Lean Meta Elab Tactic in
/-- `finish_uniform he xs… hk` closes the goal by `he` applied to the locals `xs` through the graded blocks, the
dimension read off the right side of the type of `hk`, and `hk`. -/
local elab "finish_uniform " he:ident xs:(ppSpace colGt ident)* : tactic => withMainContext do
  let heE := mkFVar (← getFVarId he)
  let vs ← xs.mapM fun x => return mkFVar (← getFVarId x)
  let hk := vs.back!
  let hkTy ← instantiateMVars (← inferType hk)
  let dim ← (do
    let .forallE _ _ body _ := hkTy.consumeMData | throwError "finish_uniform: unexpected type of hk"
    let some (_, _, r) := body.consumeMData.eq? | throwError "finish_uniform: unexpected type of hk"
    if r.hasLooseBVars then throwError "finish_uniform: dimension depends on the index"
    pure r : TacticM Expr)
  let heApp := mkAppN heE (vs.pop ++ #[dim, hk])
  let g ← getMainGoal
  let tgt ← instantiateMVars (← g.getType)
  let tgt := tgt.consumeMData
  unless tgt.isAppOfArity ``_root_.Exists 2 do throwError "finish_uniform: goal is not an existential"
  let .const _ lvls := tgt.getAppFn | throwError "finish_uniform: unexpected head"
  let α := tgt.getAppArgs[0]!
  let p := tgt.getAppArgs[1]!
  let body := (p.beta #[dim]).consumeMData
  unless body.isAppOfArity ``_root_.And 2 do throwError "finish_uniform: expected a conjunction"
  let pf := mkApp4 (mkConst ``_root_.Exists.intro lvls) α p dim
    (mkApp4 (mkConst ``_root_.And.intro) body.getAppArgs[0]! body.getAppArgs[1]! hk heApp)
  g.assign pf
  replaceMainGoal []


without_info_trees
/-- **Lemma 17.19 at every fermionic cut** (one summand size). At every presentation with a nonzero moment at an odd
degree, at every opening datum, every braided cut fermion over a neutral fermion label, every set of super points of
the neutral sector at the cut and all graded blocks of their coordinate superalgebra (the quantifiers of
`CutFermionSharedGU`), the graded blocks have one dimension `Dk`, the same at every face label (the blocks are those
of one coordinate superalgebra), and at it the shared data of the records exist with `BlockSizeShared`: the summands
are all matrix algebras with a parity of signs or all `Mat_n(ℂ) ⊗ ℂ[ε]/(ε² - 1)` with `ε` odd and central, with
`⟨x, y⟩ = n Tr(x* y)` and `⟨u, x⟩ = n Tr(x)` on each algebra of all matrices into which `𝒜₀` splits, and the
projection `Π` and the product on its range are maps of the calculus of the record. -/
theorem block_size_uniform_at_core :
    CutFermionSharedGU (Φ := liftTypedFamily Lf (Pd).hdiag (Pd).scale (Pd).frt)
      (Kin := SymPlGH.Evaluation.Ordinary.Palette.liftFamilyInput Pd) Pd Wd
      (@BlockSizeShared q P Lf hdiag scale frt r₀ hr₀ hrh₀ hW₀ _) := by
  have hpin := cutFermionSuperPinsAt_of Lf hdiag scale frt hr₀ hrh₀ hW₀
    (cutSectorVacPinAt Lf hdiag scale frt hr₀ hrh₀ hW₀)
  have he := block_size_at Lf hdiag scale frt hr₀ hrh₀ hW₀
  intro Kc hG char D₁ hK hr hcr hLC G hlabel hZ iR iI fin T' monodromy Ssym hS sq hfib hInc fibreAdjoint
    fibreTensor fibreUnit Kf passageUnitary hpassage hτu hA hU hT hKf N iN S squares hL fl hf cf hco Bf m m' U V M e hP
    hpU hpV n eqv laws hn Zb
  note_app hp := (hpin) Kc hG char D₁ hK hr hcr hLC G hlabel hZ iR iI fin T' monodromy Ssym hS sq hfib hInc
      fibreAdjoint fibreTensor fibreUnit Kf passageUnitary hpassage hτu hA hU hT hKf N iN S squares hL fl hf cf hco Bf
      m m' U V M e hP hpU hpV n eqv laws hn
  have hs : ((Real.sqrt ((Fintype.card G.Γ : ℕ) : ℝ) : ℝ) : ℂ) ≠ 0 := by
    have hpos : 0 < Fintype.card G.Γ := Fintype.card_pos
    exact_mod_cast (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hpos)).ne'
  refine hp.2.2.2.elim fun c₀ hq => ?_
  have h₁f := hp.1
  have hε := hp.2.1
  have h1 := hp.2.2.1
  have hvpin := hq.1
  have hc₀ := hq.2.1
  have hX := hq.2.2.1
  have hscale := hq.2.2.2
  note_blockDim hbd := hP eqv hs laws hn h₁f hε hvpin hc₀ hX hscale h1 Zb n c₀
  have hk := (Classical.choose_spec (Classical.choose_spec hbd)).2.2.1
  finish_uniform he Kc hG char D₁ hK hr hcr hLC G hlabel hZ iR iI fin T' monodromy Ssym hS sq hfib hInc
    fibreAdjoint fibreTensor fibreUnit Kf passageUnitary hpassage hτu hA hU hT hKf N iN S squares hL fl hf cf hco Bf
    m m' U V M e hP hpU hpV n eqv laws hn Zb hk

end Top

end SymPlGH.Paper.Section17BlockSizeCut
