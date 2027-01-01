module

public import SymPlGH.Paper.Section15PiecesT2_1572TransportWordsWord
public import SymPlGH.Paper.Section15PiecesT2_1572TpLiftReal

/-!
# Lemma 15.75 (T2a): the transport through one piece of a realisable map is realisable

For a lift with its passages, passed by the lifts, at a wire whose passage through the doubled wire is realisable
(`RealDatum`; one bundle, or the product over `𝒩` of the lifts of a word):

* `datumPiecePass_liftNumberingRealisable`, `datumPsi_liftNumberingRealisable`: the passage through a piece and
  `Ψ = R_{X′,Y} (g ⊗ 1) R_{X,Y}^*` are realisable maps of lifts;
* `datumTransport_liftNumberingRealisable`: **the transport through one piece (15.tpt) of a realisable map of lifts is
  realisable**, the diagram being plane;
* `DatumRealisable`, `datumRealisable_transport`, `datumRealisable_smul`;
* `wordDWPass_realisable`, `RealDatum.ofWord`: the lift of a word.

Paper: Lemma 15.75, the proof, *the transport through one piece* ((15.tpt): it is realisable, the diagram being
plane, the letter `Y` closed by a loop on the left that encloses `g`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure SymPlGH.Even.Record
open SymPlGH.Evaluation.Odd.Codes (placeSlice)
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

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
local notation "Fp" => jointFamily lxfer (partCFamily M xfer roots conj keep positive d hpc)

set_option quotPrecheck false in
set_option hygiene false in
local notation "ZA" => zeroAlgPairBundle M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "V₀" => doubledCarrier M xfer roots conj keep positive d lxfer hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "bc" => bundleJointCarrier lxfer (partCFamily M xfer roots conj keep positive d hpc)

local notation "DW" => strType q [false, true]

variable {Cs : (Fp).Coords} {k : ℕ} (R : Cs.FrameResolution k)

variable (hper : 2 < period)

set_option quotPrecheck false in
set_option hygiene false in
local notation "LsD" => KindCharts.legString (shoreKindCharts M) [false, true]

set_option quotPrecheck false in
set_option hygiene false in
local notation "Ls" => KindCharts.legString (shoreKindCharts M)

/-- **A lift with its passages at a wire** (Lemma 15.75, the proof): a lift with its passages, passed by the lifts
(`LiftDatum`), at a wire `W` of its coordinates, its passage through the doubled wire realisable from `W Vᵛ V` to
`Vᵛ V W`. -/
structure RealDatum extends LiftDatum M xfer roots conj keep positive d lxfer hpc R where
  W : WordChart (FramedCyclicPresentation.localPalette D period) Y
  wire : W.Realisable W 1
  strandReal : (W.tensor LsD).Realisable ((LsD).tensor W) ρ

/-- **The lift of one bundle at its normalized chart.** -/
def RealDatum.ofBundle (B : LiftObj M xfer roots conj keep positive d hpc) :
    RealDatum M xfer roots conj keep positive d lxfer hpc R where
  toLiftDatum := LiftDatum.ofBundle M xfer roots conj keep positive d lxfer hpc R B
  W := bundleWC M B
  wire := bundleWC_wire M B
  strandReal := bundleString_realisable M xfer roots conj keep positive d B lxfer [false, true]

variable {M xfer roots conj keep positive d lxfer hpc R}

section Real

variable (X X' : RealDatum M xfer roots conj keep positive d lxfer hpc R) (x : Cs.X pieceSort)

include conj keep in
/-- **The passage of a lift through a piece is a realisable map of lifts**, from `X̲ ⊗ Vᵛ V` to `Vᵛ V ⊗ X̲`:
`R_{X,Y} = (G ⊗ 1)(1 ⊗ ρ)`. -/
theorem datumPiecePass_liftNumberingRealisable :
    LiftNumberingRealisable M xfer roots conj keep positive d lxfer hpc hper R (X.V.tensor (V₀)) ((V₀).tensor X.V)
      (X.W.tensor LsD) ((LsD).tensor X.W)
      ((datumPiecePass X.toPassDatum x).submatrix (Equiv.prodAssoc (Fin k) DW X.Y).symm
        (Equiv.prodAssoc (Fin k) X.Y DW).symm) := by
  have hL := legString_wire (M := M) C positive [false, true]
  have hG := liftNumberingRealisable_kron_one M xfer roots conj keep positive d lxfer hpc hper R X.V hL hL X.wire
    (pieceProj_realisable M xfer roots conj keep positive d lxfer hpc hper R x)
  have hP := liftNumberingRealisable_one_kron_hom M xfer roots conj keep positive d lxfer hpc hper R X.hom X.strandReal
  have e : (datumPiecePass X.toPassDatum x).submatrix (Equiv.prodAssoc (Fin k) DW X.Y).symm
      (Equiv.prodAssoc (Fin k) X.Y DW).symm =
      ((pieceProj M xfer roots conj keep positive d lxfer hpc R x ⊗ₖ (1 : Matrix X.Y X.Y ℂ)).submatrix
        (Equiv.prodAssoc (Fin k) DW X.Y).symm (Equiv.prodAssoc (Fin k) DW X.Y).symm) *
      ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ X.ρ) := by
    have h1 : datumPiecePass X.toPassDatum x =
        (pieceProj M xfer roots conj keep positive d lxfer hpc R x ⊗ₖ (1 : Matrix X.Y X.Y ℂ)) *
          liftStrandPass (k := k) X.ρ := X.rel x
    rw [h1, ← Matrix.submatrix_mul_equiv _ _ _ (Equiv.prodAssoc (Fin k) DW X.Y).symm]
    rfl
  rw [e]
  exact liftNumberingRealisable_mul M xfer roots conj keep positive d lxfer hpc hper R hG hP

include conj keep in
/-- **`Ψ = R_{X′,Y} (g ⊗ 1) R_{X,Y}^*` is a realisable map of lifts** for a realisable map `g` of lifts. -/
theorem datumPsi_liftNumberingRealisable {g : Matrix (Fin k × X'.Y) (Fin k × X.Y) ℂ}
    (hg : LiftNumberingRealisable M xfer roots conj keep positive d lxfer hpc hper R X.V X'.V X.W X'.W g) :
    LiftNumberingRealisable M xfer roots conj keep positive d lxfer hpc hper R ((V₀).tensor X.V) ((V₀).tensor X'.V)
      ((LsD).tensor X.W) ((LsD).tensor X'.W)
      ((datumPsi X.toTransportDatum X'.toTransportDatum x g).submatrix
        (Equiv.prodAssoc (Fin k) DW X'.Y).symm (Equiv.prodAssoc (Fin k) DW X.Y).symm) := by
  have hL := legString_wire (M := M) C positive [false, true]
  have h1 := datumPiecePass_liftNumberingRealisable hper X' x
  have h2 := liftNumberingRealisable_kron_one M xfer roots conj keep positive d lxfer hpc hper R (V₀)
    X.wire X'.wire hL hg
  have h3 := liftNumberingRealisable_adjoint M xfer roots conj keep positive d lxfer hpc hper R
    (datumPiecePass_liftNumberingRealisable hper X x)
  have e : (datumPsi X.toTransportDatum X'.toTransportDatum x g).submatrix
      (Equiv.prodAssoc (Fin k) DW X'.Y).symm (Equiv.prodAssoc (Fin k) DW X.Y).symm =
      (datumPiecePass X'.toPassDatum x).submatrix
        (Equiv.prodAssoc (Fin k) DW X'.Y).symm (Equiv.prodAssoc (Fin k) X'.Y DW).symm *
      ((g ⊗ₖ (1 : Matrix DW DW ℂ)).submatrix (Equiv.prodAssoc _ _ _).symm (Equiv.prodAssoc _ _ _).symm) *
      ((datumPiecePass X.toPassDatum x).submatrix
        (Equiv.prodAssoc (Fin k) DW X.Y).symm (Equiv.prodAssoc (Fin k) X.Y DW).symm)ᴴ := by
    rw [Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv]
    rfl
  rw [e]
  exact liftNumberingRealisable_mul M xfer roots conj keep positive d lxfer hpc hper R
    (liftNumberingRealisable_mul M xfer roots conj keep positive d lxfer hpc hper R h1 h2) h3

include conj keep positive in
/-- **The transport through one piece of a realisable map of lifts is realisable** ((15.tpt): the diagram is plane,
the letter `Y` closed by a loop on the left that encloses `g`). -/
theorem datumTransport_liftNumberingRealisable {g : Matrix (Fin k × X'.Y) (Fin k × X.Y) ℂ}
    (hg : LiftNumberingRealisable M xfer roots conj keep positive d lxfer hpc hper R X.V X'.V X.W X'.W g) :
    LiftNumberingRealisable M xfer roots conj keep positive d lxfer hpc hper R X.V X'.V X.W X'.W
      (datumTransport X.toTransportDatum X'.toTransportDatum x g) :=
  liftNumberingRealisable_closeLeftBeside M xfer roots conj keep positive d lxfer hpc hper R X.wire X'.wire _
    (datumPsi_liftNumberingRealisable hper X X' x hg)

/-- **A realisable map of the lifts** with their passages: zero, or a realisable map of lifts at the wires. -/
def DatumRealisable (g : Matrix (Fin k × X'.Y) (Fin k × X.Y) ℂ) : Prop :=
  g = 0 ∨ LiftNumberingRealisable M xfer roots conj keep positive d lxfer hpc hper R X.V X'.V X.W X'.W g

theorem datumTransport_zero :
    datumTransport X.toTransportDatum X'.toTransportDatum x (0 : Matrix (Fin k × X'.Y) (Fin k × X.Y) ℂ) = 0 := by
  unfold datumTransport datumPsi
  rw [Matrix.zero_kronecker, Matrix.mul_zero, Matrix.zero_mul]
  ext p r
  simp [closeLeftBeside]

include conj keep positive in
theorem datumRealisable_transport {g : Matrix (Fin k × X'.Y) (Fin k × X.Y) ℂ}
    (hg : DatumRealisable hper X X' g) :
    DatumRealisable hper X X' (datumTransport X.toTransportDatum X'.toTransportDatum x g) := by
  rcases hg with h | h
  · left; rw [h]; exact datumTransport_zero X X' x
  · right; exact datumTransport_liftNumberingRealisable hper X X' x h

theorem datumRealisable_smul {g : Matrix (Fin k × X'.Y) (Fin k × X.Y) ℂ} (hg : DatumRealisable hper X X' g)
    (a : ℂ) : DatumRealisable hper X X' (a • g) := by
  by_cases ha : a = 0
  · left; rw [ha, zero_smul]
  rcases hg with h | h
  · left; rw [h, smul_zero]
  · right; exact liftNumberingRealisable_smul M xfer roots conj keep positive d lxfer hpc hper R h ha

end Real

end SymPlGH.Paper.Section15Steps
