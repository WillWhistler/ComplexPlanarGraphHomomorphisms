module

public import SymPlGH.Paper.Section15PiecesChartRegularPairMulReads
public import SymPlGH.Paper.Section15PiecesChartRegularPairMulRaw
public import SymPlGH.Paper.Section15PiecesChartProductLift

/-!
# The chart multiplication on two split bundles

Cross the first pair past the first leg of the second pair, then multiply
the two legs separately. Passing through the adjoint of the product
identification gives the chart product on every input.
-/

@[expose] public section
noncomputable section
namespace SymPlGH.Paper.Section15Steps

open Matrix
open SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024

open ChartRegularPair

private theorem pair_rel_cross {H A Z X : Type} [Fintype H] [Fintype A] [DecidableEq A]
    [Fintype Z] [Fintype X] [DecidableEq X]
    {R : X → A → Matrix H H ℂ} {S : X × X → Z → Matrix H H ℂ}
    {W : Matrix (A × A) Z ℂ}
    {C : Matrix (X × (X × X)) ((X × X) × X) ℂ}
    {D : Matrix (A × Z) (Z × A) ℂ} {E : Matrix (A × (A × A)) ((A × A) × A) ℂ}
    (hu : Rel (prod R R) S 1 Wᴴ)
    (hc : Rel (prod S R) (prod R S) C D)
    (he : D * (Wᴴ ⊗ₖ (1 : Matrix A A ℂ)) = ((1 : Matrix A A ℂ) ⊗ₖ Wᴴ) * E) :
    Rel (prod (prod R R) R) (prod R (prod R R)) C E := by
  have a := hc.comp (hu.tensor (Rel.ident R))
  have b := (Rel.ident R).tensor hu
  rw [Matrix.one_kronecker_one, Matrix.mul_one, he] at a
  rw [Matrix.one_kronecker_one] at b
  exact b.cancel a

private theorem pair_rel_left {H A Z X Y : Type} [Fintype H] [Fintype A]
    [Fintype Z] [Fintype X] [DecidableEq X] [Fintype Y]
    {R : X → A → Matrix H H ℂ} {S : X × X → Z → Matrix H H ℂ}
    {T : (X × X) × (X × X) → Y → Matrix H H ℂ}
    {W : Matrix (A × A) Z ℂ} {U : Matrix (Z × Z) Y ℂ} {m : Matrix Z Y ℂ}
    {V : Matrix (X × X) ((X × X) × (X × X)) ℂ}
    (hw : Rel (prod R R) S 1 Wᴴ) (hu : Rel (prod S S) T 1 Uᴴ)
    (hm : Rel T S V m) :
    Rel (prod (prod R R) (prod R R)) S V ((m * Uᴴ) * (Wᴴ ⊗ₖ Wᴴ)) := by
  have h := (hm.comp hu).comp (hw.tensor hw)
  rw [Matrix.one_kronecker_one, Matrix.mul_one, Matrix.mul_one] at h
  exact h

private theorem pair_rel_right {H A Z X : Type} [Fintype H] [Fintype A] [DecidableEq A]
    [Fintype Z] [Fintype X] [DecidableEq X]
    {R : X → A → Matrix H H ℂ} {S : X × X → Z → Matrix H H ℂ}
    {W : Matrix (A × A) Z ℂ}
    {V : Matrix (X × X) ((X × X) × (X × X)) ℂ}
    {C : Matrix (X × (X × X)) ((X × X) × X) ℂ}
    {E : Matrix (A × (A × A)) ((A × A) × A) ℂ}
    {p : Matrix X (X × X) ℂ} {q : Matrix A (A × A) ℂ}
    (hw : Rel (prod R R) S 1 Wᴴ)
    (hc : Rel (prod (prod R R) R) (prod R (prod R R)) C E)
    (hp : Rel (prod R R) R p q) (he : V = loopPairCompose C p) :
    Rel (prod (prod R R) (prod R R)) S V (Wᴴ * loopPairCompose E q) := by
  have h := hw.comp (hc.loop hp)
  rw [Matrix.one_mul, ← he] at h
  exact h

/-- Passing to the split basis on every input of a pair product. -/
abbrev ChartRegularPair.SplitLaw {A Z Y : Type} [Fintype A] [DecidableEq A]
    [Fintype Z] [Fintype Y] (W : Matrix (A × A) Z ℂ) (U : Matrix (Z × Z) Y ℂ)
    (m : Matrix Z Y ℂ) (X : Matrix (A × A) (A × A) ℂ) (p : Matrix A (A × A) ℂ) : Prop :=
  (m * Uᴴ) * (Wᴴ ⊗ₖ Wᴴ) = Wᴴ * loopPairCompose (successivePass X X) p

/-- The matrix equality in the split basis. -/
theorem ChartRegularPair.SplitLaw.eq {A Z Y : Type} [Fintype A] [DecidableEq A]
    [Fintype Z] [Fintype Y] {W : Matrix (A × A) Z ℂ} {U : Matrix (Z × Z) Y ℂ}
    {m : Matrix Z Y ℂ} {X : Matrix (A × A) (A × A) ℂ} {p : Matrix A (A × A) ℂ}
    (h : ChartRegularPair.SplitLaw W U m X p) :
    (m * Uᴴ) * (Wᴴ ⊗ₖ Wᴴ) = Wᴴ * loopPairCompose (successivePass X X) p := h

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (M : pair.ShoreMatrices C finite S.charts)
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ M.X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ M.X.palette.rightOrder}
  (xfer : FineToLocal D period M.X hl hr)
  (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
    D.presentation.field.complexEmbedding root = balancedCopyScale n)
  (conj : D.presentation.field.K →+* D.presentation.field.K)
  (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
  (positive : 0 < q) (d : FineCodeData M.X S.charts.right S.charts.left)
  (lxfer : LocalToFine D period M.X hl hr)
  {pc : (shoreFamily M).Tup bundleSort → ℂ} (hpc : IsPlace M bundleSort pc)


set_option quotPrecheck false in
set_option hygiene false in
local notation "Z₀" => zeroAlgPairBundle M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "BA" => gradeZeroAlgBundle M xfer roots conj keep positive d hpc
set_option quotPrecheck false in
set_option hygiene false in
local notation "W₀" => zeroAlgU M xfer roots conj keep positive d hpc
set_option quotPrecheck false in
set_option hygiene false in
local notation "X₀" => bundleCross M xfer roots conj keep positive d (BA) (BA)
set_option quotPrecheck false in
set_option hygiene false in
local notation "m₀" => ((zeroAlgScale M d)⁻¹ • (zeroAlgCode M xfer roots conj keep positive d hpc).m)
set_option quotPrecheck false in
set_option hygiene false in
local notation "Rₐ" => psiBlk (BA).base.Λ.ψ

private theorem chart_regular_pair_single :
    Rel (prod Rₐ Rₐ) Rₐ (centreMul₀ d true (BA).X.incl) m₀ := by
  have hml := (zeroAlgMl_spec M xfer roots conj keep positive d hpc).smul' M (zeroAlgScale M d)⁻¹
  rw [zeroAlgMul, inv_smul_smul₀ (zeroAlgScale_ne M d)] at hml
  have h := (rel_lift M xfer roots conj keep positive d hpc (Z₀) (BA) hml).comp
    (rel_juxt M xfer roots conj keep positive d hpc (BA) (BA)
      (zeroAlgU_spec M xfer roots conj keep positive d hpc))
  rw [Matrix.mul_one, Matrix.smul_mul] at h
  exact h

include lxfer in
private theorem chart_regular_pair_cross :
    Rel (prod (prod Rₐ Rₐ) Rₐ) (prod Rₐ (prod Rₐ Rₐ))
      ((Z₀).X.cross (BA).X) (successivePass X₀ X₀) := by
  have hw := zeroAlgU_spec M xfer roots conj keep positive d hpc
  have hX := (Corner.bundleCross_unitary M xfer roots conj keep positive d (BA) (BA) lxfer).1
  exact pair_rel_cross (rel_juxt M xfer roots conj keep positive d hpc (BA) (BA) hw)
    (rel_cross M xfer roots conj keep positive d lxfer hpc (Z₀) (BA))
    (successivePass_adj hw.1 (bundleCross_juxt M xfer roots conj keep positive d (BA) (BA) (BA) lxfer hw)
      (Corner.bundleCross_unitary M xfer roots conj keep positive d (Z₀) (BA) lxfer).2
      (successivePass_adj_mul hX hX))

set_option maxHeartbeats 245000 in
include lxfer in
/-- On the split legs the new first leg passes both old legs before multiplication.
Each copy of the normalised multiplication contributes one inverse scale. -/
theorem chart_regular_pair_mul
    {U : Matrix ((Z₀).L × (Z₀).L) ((Z₀).juxt (Z₀)).L ℂ}
    {ml : Matrix (Z₀).L ((Z₀).juxt (Z₀)).L ℂ}
    (hU : IsProductLift (Z₀).base (Z₀).base ((Z₀).juxt (Z₀)).base
      (1 : Matrix ((Z₀).X.Xo × (Z₀).X.Xo) ((Z₀).X.Xo × (Z₀).X.Xo) ℂ) U)
    (hml : IsLiftOf ((Z₀).juxt (Z₀)).base (Z₀).base (pairsMul₀ d true (Z₀).X.incl) ml) :
    ChartRegularPair.SplitLaw W₀ U ml X₀ m₀ := by
  have hw := rel_juxt M xfer roots conj keep positive d hpc (BA) (BA)
    (zeroAlgU_spec M xfer roots conj keep positive d hpc)
  have hl := pair_rel_left hw (rel_juxt M xfer roots conj keep positive d hpc (Z₀) (Z₀) hU)
    (rel_lift M xfer roots conj keep positive d hpc ((Z₀).juxt (Z₀)) (Z₀) hml)
  have hex : pairsMul₀ d true (Z₀).X.incl =
      loopPairCompose ((Z₀).X.cross (BA).X) (centreMul₀ d true (BA).X.incl) :=
    ChartRegularPair.raw d (BA).X.incl (BA).X.iso (zeroAlgBundle_range M xfer roots conj keep positive d hpc)
  have hr := pair_rel_right hw (chart_regular_pair_cross M xfer roots conj keep positive d lxfer hpc)
    (chart_regular_pair_single M xfer roots conj keep positive d hpc) hex
  exact rel_unique M xfer roots conj keep positive d hpc (Z₀) hl hr

end SymPlGH.Paper.Section15Steps

