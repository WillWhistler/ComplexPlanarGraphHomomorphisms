module

public import SymPlGH.Paper.Section15PiecesT2_1572DualWordPass
public import SymPlGH.Paper.Section15PiecesT2_1572ActPass

/-!
# Lemma 15.75 (T2): the transport through one piece of a lift given by its passages

The transport through one piece uses, of the lift `X^♮` (one bundle, or a product over `𝒩` of the lifts of a word of
bundles), only its carrier, its passage `ρ` through the doubled wire with the rule `(15.relrule)`, the passage of `𝒩`
through it being a map of carriers for `ρ`, and its passages through the bundles, with the action of the lift of `𝖠₀`
natural for them.

* `TransportDatum`: **a lift with its passages**; `TransportDatum.ofBundle`: the lift of one bundle.
* `IsDatumLiftMap`: a map of the lifts in these terms (commuting with the two actions, passed by every lift);
  `IsDatumLiftMap.ofBundle`: the maps of the lifts of single bundles are such maps.
* `datumCutPass`: the passage through the cut piece `eY`; `datumPassConj`: `Φ = R_{X′,Vᵛ V} (g ⊗ 1) R_{X,Vᵛ V}^*`.
* `datumPassConj_comm_liftChart`: **(15.actpass)**, `Φ` commutes with the action of every element of `𝒩 ⊗ 𝖠₀^♮`;
  `datumCutPass_conj_comm`: `Ψ` commutes with the operators of the cut piece (with (15.chartonto)).
* `datum_T2a_onePiece`, `datum_T2a_onePiece_closure`: **(T2a) through one piece**, with the closure formula (15.tpt);
  `datum_onePieceRule`: the rule through one piece read without the cuts.

Paper: Lemma 15.75 (T2a), the proof, *the transport through one piece*; (15.actpass), (15.chartonto), (15.tpt),
(15.tpt-rule); Lemma 15.73 (T0a), (T0c).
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

/-- **A lift with its passages** (Lemma 15.75, the proof, *the transport through one piece*): a lift with its passage
`ρ` through the doubled wire (`PassDatum`), the passage of `𝒩` through it being a map of carriers for `ρ`
(`X̲ ⊗ Vᵛ V → Vᵛ V ⊗ X̲`), and its passages through the bundles of the objects of grade zero, unitary, the action of the
lift of `𝖠₀` on the doubled wire being natural for `ρ` and the passage through the bundle of `𝖠₀`. -/
structure TransportDatum extends PassDatum M xfer roots conj keep positive d lxfer hpc R where
  hom : SymPlGH.Evaluation.Odd.Codes.FrobCodeFamily.Carrier.Hom (V.tensor V₀) ((V₀).tensor V) ρ
  cross : ∀ Z : LiftObj M xfer roots conj keep positive d hpc, Matrix (Z.L × Y) (Y × Z.L) ℂ
  cross_iso : ∀ Z, (cross Z)ᴴ * cross Z = 1
  cross_coiso : ∀ Z, cross Z * (cross Z)ᴴ = 1
  nat : PassReaderNatural ρ (cross (ZA)) (chartSlices M xfer roots conj keep positive d hpc)

/-- **The lift of one bundle with its passages.** -/
def TransportDatum.ofBundle (B : LiftObj M xfer roots conj keep positive d hpc) :
    TransportDatum M xfer roots conj keep positive d lxfer hpc R where
  toPassDatum := PassDatum.ofBundle M xfer roots conj keep positive d lxfer hpc R B
  hom := bundlePassB_jointHom M xfer roots conj keep positive d lxfer hpc B
  cross Z := bundleCross M xfer roots conj keep positive d B Z
  cross_iso Z := (Corner.bundleCross_unitary M xfer roots conj keep positive d B Z lxfer).1
  cross_coiso Z := (Corner.bundleCross_unitary M xfer roots conj keep positive d B Z lxfer).2
  nat := chartAction_natural M xfer roots conj keep positive d hpc lxfer B

variable {M xfer roots conj keep positive d lxfer hpc R}

/-- The right action of `𝒩` on a lift `𝒩 ⊗ X̲`, through the passage of `𝒩` through `X̲`. -/
abbrev datumRight (X : TransportDatum M xfer roots conj keep positive d lxfer hpc R) (z : Fin k → ℂ) :
    Matrix (Fin k × X.Y) (Fin k × X.Y) ℂ :=
  SymPlGH.Paper.numberedRightAct (frobRegAlg R) (frobRefPass R X.V) z

/-- The passage `c_{X,Z}` of the lift `𝒩 ⊗ X̲` through the lift of `Z`: the passage of `X̲` through `Z̲` beside the
identity of `𝒩`. -/
abbrev datumCross (X : TransportDatum M xfer roots conj keep positive d lxfer hpc R)
    (Z : LiftObj M xfer roots conj keep positive d hpc) :
    Matrix ((Fin k × Z.L) × X.Y) ((Fin k × X.Y) × Z.L) ℂ :=
  ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ X.cross Z).submatrix (Equiv.prodAssoc _ _ _) (Equiv.prodAssoc _ _ _)

/-- **A map of the lifts**, for lifts with their passages: it commutes with the two actions of `𝒩` and is passed by
the lift of every object `Z` of grade zero, `c_{X′,Z} (g ⊗ 1) = (1_Z ⊗ g) c_{X,Z}`. -/
structure IsDatumLiftMap (X X' : TransportDatum M xfer roots conj keep positive d lxfer hpc R)
    (g : Matrix (Fin k × X'.Y) (Fin k × X.Y) ℂ) : Prop where
  left : ∀ z, g * (leftMulR (frobRegAlg R) z ⊗ₖ (1 : Matrix X.Y X.Y ℂ)) =
    (leftMulR (frobRegAlg R) z ⊗ₖ (1 : Matrix X'.Y X'.Y ℂ)) * g
  right : ∀ z, g * datumRight X z = datumRight X' z * g
  passed : ∀ Z : LiftObj M xfer roots conj keep positive d hpc,
    datumCross X' Z * (g ⊗ₖ (1 : Matrix Z.L Z.L ℂ)) =
      carriedPast M xfer roots conj keep positive d lxfer hpc R (bc Z) g * datumCross X Z

/-- **The maps of the lifts of single bundles are maps of the lifts with their passages.** -/
theorem IsDatumLiftMap.ofBundle (hper : 2 < period) {B B' : LiftObj M xfer roots conj keep positive d hpc}
    {g : Matrix (Fin k × B'.L) (Fin k × B.L) ℂ} (hg : IsLiftMap M xfer roots conj keep positive d lxfer hpc hper R g) :
    IsDatumLiftMap (TransportDatum.ofBundle M xfer roots conj keep positive d lxfer hpc R B)
      (TransportDatum.ofBundle M xfer roots conj keep positive d lxfer hpc R B') g :=
  ⟨hg.2.1, hg.2.2.1, hg.2.2.2⟩

variable (X X' : TransportDatum M xfer roots conj keep positive d lxfer hpc R)

/-! ### The passage through the doubled wire and through the cut piece -/

/-- **The passage through the doubled wire carries the left action of `𝒩` across.** -/
theorem datumStrand_leftAct (z : Fin k → ℂ) :
    liftStrandPass (k := k) X.ρ * ((leftMulR (frobRegAlg R) z ⊗ₖ (1 : Matrix X.Y X.Y ℂ)) ⊗ₖ (1 : Matrix DW DW ℂ)) =
      (numLeft M xfer roots conj keep positive d lxfer hpc R z ⊗ₖ (1 : Matrix X.Y X.Y ℂ)) *
        liftStrandPass (k := k) X.ρ := by
  unfold numLeft
  rw [liftStrandPass_mul_kron, kron_mul_liftStrandPass, Matrix.one_kronecker_one, Matrix.one_kronecker_one,
    Matrix.mul_one, Matrix.one_mul]

theorem datumStrand_unitary :
    (liftStrandPass (k := k) X.ρ)ᴴ * liftStrandPass (k := k) X.ρ = 1 ∧
      liftStrandPass (k := k) X.ρ * (liftStrandPass (k := k) X.ρ)ᴴ = 1 :=
  liftStrandPass_unitary (k := k) X.ρ X.iso X.coiso

/-- **The passage of a lift through a cut piece**: `R^e_{X,Y} = (eG ⊗ 1) R_{X,Y}`. -/
def datumCutPass (x : Cs.X pieceSort) (e : Fin k → ℂ) :
    Matrix ((Fin k × DW) × X.Y) ((Fin k × X.Y) × DW) ℂ :=
  (leftCut M xfer roots conj keep positive d lxfer hpc R e (pieceProj M xfer roots conj keep positive d lxfer hpc R x) ⊗ₖ
    (1 : Matrix X.Y X.Y ℂ)) * datumPiecePass X.toPassDatum x

/-- The passage through the cut piece is the cut of the passage through the doubled wire. -/
theorem datumCutPass_eq_leftCut_mul (x : Cs.X pieceSort) (e : Fin k → ℂ) :
    datumCutPass X x e =
      (leftCut M xfer roots conj keep positive d lxfer hpc R e (pieceProj M xfer roots conj keep positive d lxfer hpc R x) ⊗ₖ
        (1 : Matrix X.Y X.Y ℂ)) * liftStrandPass (k := k) X.ρ := by
  unfold datumCutPass datumPiecePass
  rw [X.rel x, ← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.mul_one]
  congr 2
  unfold leftCut
  rw [Matrix.mul_assoc, pieceProj_idem]

/-- **The passage through a cut piece is a partial isometry onto the cut**: `R^e (R^e)^* = eG ⊗ 1`. -/
theorem datumCutPass_mul_conjTranspose {e : Fin k → ℂ} (he : IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R e)
    (x : Cs.X pieceSort) :
    datumCutPass X x e * (datumCutPass X x e)ᴴ =
      leftCut M xfer roots conj keep positive d lxfer hpc R e (pieceProj M xfer roots conj keep positive d lxfer hpc R x) ⊗ₖ
        (1 : Matrix X.Y X.Y ℂ) := by
  have hGh := pieceProj_herm M xfer roots conj keep positive d lxfer hpc R x
  have hGi := pieceProj_idem M xfer roots conj keep positive d lxfer hpc R x
  have hGl : ∀ z, numLeft M xfer roots conj keep positive d lxfer hpc R z * pieceProj M xfer roots conj keep positive d lxfer hpc R x =
      pieceProj M xfer roots conj keep positive d lxfer hpc R x * numLeft M xfer roots conj keep positive d lxfer hpc R z := fun z =>
    numLeft_pieceProj_comm M xfer roots conj keep positive d lxfer hpc R x z
  have hQG : leftCut M xfer roots conj keep positive d lxfer hpc R e (pieceProj M xfer roots conj keep positive d lxfer hpc R x) *
      pieceProj M xfer roots conj keep positive d lxfer hpc R x =
      leftCut M xfer roots conj keep positive d lxfer hpc R e (pieceProj M xfer roots conj keep positive d lxfer hpc R x) := by
    unfold leftCut; rw [Matrix.mul_assoc, hGi]
  exact kron_cut_partialIso (leftCut_herm M xfer roots conj keep positive d lxfer hpc R hGh hGl he)
    (leftCut_idem M xfer roots conj keep positive d lxfer hpc R hGi hGl he) hQG (datumPiecePass_unitary X.toPassDatum x).2

/-- **The passage of a map `g` of the lifts through the doubled wire**: `Φ = R_{X′,Vᵛ V} (g ⊗ 1) R_{X,Vᵛ V}^*`. -/
def datumPassConj (g : Matrix (Fin k × X'.Y) (Fin k × X.Y) ℂ) : Matrix ((Fin k × DW) × X'.Y) ((Fin k × DW) × X.Y) ℂ :=
  liftStrandPass (k := k) X'.ρ * (g ⊗ₖ (1 : Matrix DW DW ℂ)) * (liftStrandPass (k := k) X.ρ)ᴴ

variable {X X'}

/-- **`Φ` commutes with the left action of `𝒩`.** -/
theorem datumPassConj_comm_numLeft {g : Matrix (Fin k × X'.Y) (Fin k × X.Y) ℂ}
    (hg : ∀ z, g * (leftMulR (frobRegAlg R) z ⊗ₖ (1 : Matrix X.Y X.Y ℂ)) =
      (leftMulR (frobRegAlg R) z ⊗ₖ (1 : Matrix X'.Y X'.Y ℂ)) * g) (z : Fin k → ℂ) :
    datumPassConj X X' g * (numLeft M xfer roots conj keep positive d lxfer hpc R z ⊗ₖ (1 : Matrix X.Y X.Y ℂ)) =
      (numLeft M xfer roots conj keep positive d lxfer hpc R z ⊗ₖ (1 : Matrix X'.Y X'.Y ℂ)) * datumPassConj X X' g := by
  have hQ' := datumStrand_leftAct X' z
  have hQi := conjTranspose_intertwine_of_unitary _ (datumStrand_unitary X) _ _ (datumStrand_leftAct X z)
  have hgl : (g ⊗ₖ (1 : Matrix DW DW ℂ)) * ((leftMulR (frobRegAlg R) z ⊗ₖ (1 : Matrix X.Y X.Y ℂ)) ⊗ₖ
      (1 : Matrix DW DW ℂ)) = ((leftMulR (frobRegAlg R) z ⊗ₖ (1 : Matrix X'.Y X'.Y ℂ)) ⊗ₖ (1 : Matrix DW DW ℂ)) *
        (g ⊗ₖ (1 : Matrix DW DW ℂ)) := by
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one]
    exact congrArg (· ⊗ₖ (1 : Matrix DW DW ℂ)) (hg z)
  unfold datumPassConj
  rw [Matrix.mul_assoc, hQi, ← Matrix.mul_assoc, Matrix.mul_assoc (liftStrandPass (k := k) X'.ρ), hgl,
    ← Matrix.mul_assoc, hQ']
  simp only [Matrix.mul_assoc]

/-- **`Φ` commutes with the piece**: `Φ (G ⊗ 1) = (G ⊗ 1) Φ`, from (15.relrule) and `g` commuting with the right
action of `𝒩`. -/
theorem datumPassConj_comm_pieceProj {g : Matrix (Fin k × X'.Y) (Fin k × X.Y) ℂ}
    (hg : ∀ z, g * datumRight X z = datumRight X' z * g) (x : Cs.X pieceSort) :
    datumPassConj X X' g * (pieceProj M xfer roots conj keep positive d lxfer hpc R x ⊗ₖ (1 : Matrix X.Y X.Y ℂ)) =
      (pieceProj M xfer roots conj keep positive d lxfer hpc R x ⊗ₖ (1 : Matrix X'.Y X'.Y ℂ)) * datumPassConj X X' g := by
  have hQ' := X'.rel x
  have hQi := conjTranspose_intertwine_of_unitary _ (datumStrand_unitary X) _ _ (X.rel x)
  have hcore : (g ⊗ₖ (1 : Matrix DW DW ℂ)) *
      afterCarrier (R.carrierPass X.V) (pieceProj M xfer roots conj keep positive d lxfer hpc R x) =
      afterCarrier (R.carrierPass X'.V) (pieceProj M xfer roots conj keep positive d lxfer hpc R x) *
        (g ⊗ₖ (1 : Matrix DW DW ℂ)) := by
    refine kron_one_comm_afterLift _ _ (R.carrierPass_unitary _) (R.carrierPass_unitary _) (rightMulR (frobRegAlg R)) g
      (fun z => ?_) _ fun Mt hMt => ?_
    · rw [← numberedRightAct_eq_carrierConj R X.V z, ← numberedRightAct_eq_carrierConj R X'.V z]
      exact hg z
    · rw [eq_leftMulR_of_comm_rightMulR hMt]
      exact numLeft_pieceProj_comm M xfer roots conj keep positive d lxfer hpc R x _
  unfold datumPassConj
  rw [Matrix.mul_assoc, hQi, ← Matrix.mul_assoc, Matrix.mul_assoc (liftStrandPass (k := k) X'.ρ), hcore,
    ← Matrix.mul_assoc, hQ']
  simp only [Matrix.mul_assoc]

/-- **`Φ` commutes with the action of `η ⊗ l` of `𝖠₀^♮`** (Lemma 15.75, the proof, the display): for `g` passed by
the lift of `𝖠₀`, `Φ (T_l ⊗ 1) = (T_l ⊗ 1) Φ`. -/
theorem datumPassConj_comm_passedSlice {g : Matrix (Fin k × X'.Y) (Fin k × X.Y) ℂ}
    (hg : datumCross X' (ZA) * (g ⊗ₖ (1 : Matrix (ZA).L (ZA).L ℂ)) =
      carriedPast M xfer roots conj keep positive d lxfer hpc R (bc (ZA)) g * datumCross X (ZA))
    (l : (ZA).L) :
    datumPassConj X X' g *
        (passedSlice (doubledPass M xfer roots conj keep positive d lxfer hpc R)
          (chartSlices M xfer roots conj keep positive d hpc l) ⊗ₖ (1 : Matrix X.Y X.Y ℂ)) =
      (passedSlice (doubledPass M xfer roots conj keep positive d lxfer hpc R)
          (chartSlices M xfer roots conj keep positive d hpc l) ⊗ₖ (1 : Matrix X'.Y X'.Y ℂ)) *
        datumPassConj X X' g := by
  have hnat := carrierPass_chart_natural R (V₀) (bc (ZA)) (chartSlices M xfer roots conj keep positive d hpc)
    (chartAction_natural_jointLeg M xfer roots conj keep positive d hpc lxfer)
  have hT := conj_kron_one_eq_zSlice _ _ _ hnat (R.carrierPass_unitary _).1 (R.carrierPass_unitary _).2 l
  rw [passedSlice_apply]
  change datumPassConj X X' g *
      (((R.carrierPass (V₀))ᴴ * (chartSlices M xfer roots conj keep positive d hpc l ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ)) *
        R.carrierPass (V₀)) ⊗ₖ (1 : Matrix X.Y X.Y ℂ)) =
    (((R.carrierPass (V₀))ᴴ * (chartSlices M xfer roots conj keep positive d hpc l ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ)) *
        R.carrierPass (V₀)) ⊗ₖ (1 : Matrix X'.Y X'.Y ℂ)) * datumPassConj X X' g
  rw [hT]
  exact passConj_comm_zSlice _ _ _ _ _ _ g X.nat X'.nat X.iso X.coiso (X.cross_coiso (ZA))
    (R.carrierPass_unitary _).2 hg l

/-- **`Φ` commutes with the action of every element of `𝒩 ⊗ 𝖠₀^♮`** on `𝒩 ⊗ Vᵛ V` ((15.actpass); the balanced action
`liftChart` of the chart of a piece, Lemma 15.71), for a map `g` of the lifts. -/
theorem datumPassConj_comm_liftChart {g : Matrix (Fin k × X'.Y) (Fin k × X.Y) ℂ} (hg : IsDatumLiftMap X X' g)
    (a : Fin k × (ZA).L → ℂ) :
    datumPassConj X X' g *
        (liftChart (frobRegAlg R) (doubledPass M xfer roots conj keep positive d lxfer hpc R)
          (chartSlices M xfer roots conj keep positive d hpc) a ⊗ₖ (1 : Matrix X.Y X.Y ℂ)) =
      (liftChart (frobRegAlg R) (doubledPass M xfer roots conj keep positive d lxfer hpc R)
          (chartSlices M xfer roots conj keep positive d hpc) a ⊗ₖ (1 : Matrix X'.Y X'.Y ℂ)) *
        datumPassConj X X' g := by
  have hP := frobRefPass_productLaw R (V₀)
  have hL := passLeft_of_passMul (frobRegAlg R) _ hP
  have hU := frobRefPass_unit R (V₀)
  have hsingle : ∀ p : Fin k × (ZA).L, datumPassConj X X' g *
      (liftChart (frobRegAlg R) (doubledPass M xfer roots conj keep positive d lxfer hpc R)
        (chartSlices M xfer roots conj keep positive d hpc) (Pi.single p 1) ⊗ₖ (1 : Matrix X.Y X.Y ℂ)) =
      (liftChart (frobRegAlg R) (doubledPass M xfer roots conj keep positive d lxfer hpc R)
        (chartSlices M xfer roots conj keep positive d hpc) (Pi.single p 1) ⊗ₖ (1 : Matrix X'.Y X'.Y ℂ)) *
        datumPassConj X X' g := by
    rintro ⟨i, j⟩
    rw [liftChart_single (frobRegAlg R) (frobRegAlg_assoc R) (frobRegAlg_mul_unit R) _ hL hU _ i j]
    change datumPassConj X X' g *
        ((numLeft M xfer roots conj keep positive d lxfer hpc R (Pi.single i 1) *
          passedSlice (doubledPass M xfer roots conj keep positive d lxfer hpc R)
            (chartSlices M xfer roots conj keep positive d hpc j)) ⊗ₖ (1 : Matrix X.Y X.Y ℂ)) =
      ((numLeft M xfer roots conj keep positive d lxfer hpc R (Pi.single i 1) *
          passedSlice (doubledPass M xfer roots conj keep positive d lxfer hpc R)
            (chartSlices M xfer roots conj keep positive d hpc j)) ⊗ₖ (1 : Matrix X'.Y X'.Y ℂ)) *
        datumPassConj X X' g
    rw [kron_one_mul_kron, kron_one_mul_kron, ← Matrix.mul_assoc, datumPassConj_comm_numLeft hg.left,
      Matrix.mul_assoc, datumPassConj_comm_passedSlice (hg.passed _), ← Matrix.mul_assoc]
  have ha : a = ∑ p, a p • (Pi.single p 1 : Fin k × (ZA).L → ℂ) := by
    ext p
    simp [Finset.sum_apply, Pi.single_apply]
  rw [ha, map_sum]
  simp only [map_smul, finsum_kron, Matrix.smul_kronecker, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul,
    Matrix.smul_mul, hsingle]

/-! ### Lemma 15.75 (T2a) through one piece -/

set_option quotPrecheck false in
set_option hygiene false in
local notation "EE" => leftCut M xfer roots conj keep positive d lxfer hpc R e
  (pieceProj M xfer roots conj keep positive d lxfer hpc R x)

set_option quotPrecheck false in
set_option hygiene false in
local notation "ΦΦ" => datumPassConj X X' g

/-- **`Ψ` commutes with the operators of the cut piece** (Lemma 15.75, the proof): for a map `g` of the lifts and a
central projection `e`, if the chart is onto the algebra of the cut piece (15.chartonto), then
`Ψ = R^e_{X′,Y} (g ⊗ 1) (R^e_{X,Y})^*` commutes with `a ⊗ 1` for every operator `a` of the cut piece `eY`. -/
theorem datumCutPass_conj_comm (x : Cs.X pieceSort) {g : Matrix (Fin k × X'.Y) (Fin k × X.Y) ℂ}
    (hg : IsDatumLiftMap X X' g)
    {e : Fin k → ℂ} (he : IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R e)
    (hon : ∀ T ∈ cutPieceAlgebra M xfer roots conj keep positive d lxfer hpc R e
        (pieceProj M xfer roots conj keep positive d lxfer hpc R x),
      ∃ a, pieceChartN M xfer roots conj keep positive d lxfer hpc R e
        (pieceProj M xfer roots conj keep positive d lxfer hpc R x) a = T) :
    ∀ a, a ∈ cutPieceAlgebra M xfer roots conj keep positive d lxfer hpc R e
        (pieceProj M xfer roots conj keep positive d lxfer hpc R x) →
      datumCutPass X' x e * (g ⊗ₖ (1 : Matrix DW DW ℂ)) * (datumCutPass X x e)ᴴ * (a ⊗ₖ (1 : Matrix X.Y X.Y ℂ)) =
        (a ⊗ₖ (1 : Matrix X'.Y X'.Y ℂ)) * (datumCutPass X' x e * (g ⊗ₖ (1 : Matrix DW DW ℂ)) * (datumCutPass X x e)ᴴ) := by
  intro T hT
  have hGh := pieceProj_herm M xfer roots conj keep positive d lxfer hpc R x
  have hGl : ∀ z, numLeft M xfer roots conj keep positive d lxfer hpc R z *
      pieceProj M xfer roots conj keep positive d lxfer hpc R x =
      pieceProj M xfer roots conj keep positive d lxfer hpc R x * numLeft M xfer roots conj keep positive d lxfer hpc R z :=
    fun z => numLeft_pieceProj_comm M xfer roots conj keep positive d lxfer hpc R x z
  have hEh := leftCut_herm M xfer roots conj keep positive d lxfer hpc R hGh hGl he
  have hΨ : datumCutPass X' x e * (g ⊗ₖ (1 : Matrix DW DW ℂ)) * (datumCutPass X x e)ᴴ =
      (EE ⊗ₖ (1 : Matrix X'.Y X'.Y ℂ)) * ΦΦ * (EE ⊗ₖ (1 : Matrix X.Y X.Y ℂ)) := by
    rw [datumCutPass_eq_leftCut_mul, datumCutPass_eq_leftCut_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_kronecker, hEh, Matrix.conjTranspose_one, datumPassConj]
    simp only [Matrix.mul_assoc]
  have hΦE : ΦΦ * (EE ⊗ₖ (1 : Matrix X.Y X.Y ℂ)) = (EE ⊗ₖ (1 : Matrix X'.Y X'.Y ℂ)) * ΦΦ := by
    have h1 := datumPassConj_comm_numLeft hg.left e
    have h2 := datumPassConj_comm_pieceProj hg.right x
    calc ΦΦ * (EE ⊗ₖ (1 : Matrix X.Y X.Y ℂ))
        = ΦΦ * (numLeft M xfer roots conj keep positive d lxfer hpc R e ⊗ₖ (1 : Matrix X.Y X.Y ℂ)) *
            (pieceProj M xfer roots conj keep positive d lxfer hpc R x ⊗ₖ (1 : Matrix X.Y X.Y ℂ)) := by
          rw [leftCut, kron_one_mul_kron, Matrix.mul_assoc]
      _ = (numLeft M xfer roots conj keep positive d lxfer hpc R e ⊗ₖ (1 : Matrix X'.Y X'.Y ℂ)) *
            (pieceProj M xfer roots conj keep positive d lxfer hpc R x ⊗ₖ (1 : Matrix X'.Y X'.Y ℂ)) * ΦΦ := by
          rw [h1, Matrix.mul_assoc, h2, ← Matrix.mul_assoc]
      _ = (EE ⊗ₖ (1 : Matrix X'.Y X'.Y ℂ)) * ΦΦ := by
          rw [leftCut, kron_one_mul_kron]
  obtain ⟨a', rfl⟩ := hon T hT
  obtain ⟨hET, hTE, -⟩ := hT
  have hX := datumPassConj_comm_liftChart hg a'
  set Xc := liftChart (frobRegAlg R) (doubledPass M xfer roots conj keep positive d lxfer hpc R)
    (chartSlices M xfer roots conj keep positive d hpc) a' with hXdef
  have hΦT : ΦΦ * (pieceChartN M xfer roots conj keep positive d lxfer hpc R e
      (pieceProj M xfer roots conj keep positive d lxfer hpc R x) a' ⊗ₖ (1 : Matrix X.Y X.Y ℂ)) =
      (pieceChartN M xfer roots conj keep positive d lxfer hpc R e
        (pieceProj M xfer roots conj keep positive d lxfer hpc R x) a' ⊗ₖ (1 : Matrix X'.Y X'.Y ℂ)) * ΦΦ := by
    rw [pieceChartN_eq_liftChart, ← hXdef]
    simp only [kron_one_mul_kron]
    calc ΦΦ * ((EE ⊗ₖ (1 : Matrix X.Y X.Y ℂ)) * (Xc ⊗ₖ (1 : Matrix X.Y X.Y ℂ)) * (EE ⊗ₖ (1 : Matrix X.Y X.Y ℂ)))
        = ΦΦ * (EE ⊗ₖ (1 : Matrix X.Y X.Y ℂ)) * (Xc ⊗ₖ (1 : Matrix X.Y X.Y ℂ)) *
            (EE ⊗ₖ (1 : Matrix X.Y X.Y ℂ)) := by simp only [Matrix.mul_assoc]
      _ = (EE ⊗ₖ (1 : Matrix X'.Y X'.Y ℂ)) * (ΦΦ * (Xc ⊗ₖ (1 : Matrix X.Y X.Y ℂ))) *
            (EE ⊗ₖ (1 : Matrix X.Y X.Y ℂ)) := by rw [hΦE]; simp only [Matrix.mul_assoc]
      _ = (EE ⊗ₖ (1 : Matrix X'.Y X'.Y ℂ)) * (Xc ⊗ₖ (1 : Matrix X'.Y X'.Y ℂ)) *
            (ΦΦ * (EE ⊗ₖ (1 : Matrix X.Y X.Y ℂ))) := by rw [hX]; simp only [Matrix.mul_assoc]
      _ = (EE ⊗ₖ (1 : Matrix X'.Y X'.Y ℂ)) * (Xc ⊗ₖ (1 : Matrix X'.Y X'.Y ℂ)) *
            (EE ⊗ₖ (1 : Matrix X'.Y X'.Y ℂ)) * ΦΦ := by rw [hΦE]; simp only [Matrix.mul_assoc]
  rw [hΨ]
  set Tc := pieceChartN M xfer roots conj keep positive d lxfer hpc R e
    (pieceProj M xfer roots conj keep positive d lxfer hpc R x) a' with hTc
  have h1 : (EE ⊗ₖ (1 : Matrix X.Y X.Y ℂ)) * (Tc ⊗ₖ (1 : Matrix X.Y X.Y ℂ)) = Tc ⊗ₖ (1 : Matrix X.Y X.Y ℂ) := by
    rw [← kron_one_mul_kron, hET]
  have h2 : (EE ⊗ₖ (1 : Matrix X'.Y X'.Y ℂ)) * (Tc ⊗ₖ (1 : Matrix X'.Y X'.Y ℂ)) = Tc ⊗ₖ (1 : Matrix X'.Y X'.Y ℂ) := by
    rw [← kron_one_mul_kron, hET]
  have h3 : (Tc ⊗ₖ (1 : Matrix X'.Y X'.Y ℂ)) * (EE ⊗ₖ (1 : Matrix X'.Y X'.Y ℂ)) = Tc ⊗ₖ (1 : Matrix X'.Y X'.Y ℂ) := by
    rw [← kron_one_mul_kron, hTE]
  calc (EE ⊗ₖ (1 : Matrix X'.Y X'.Y ℂ)) * ΦΦ * (EE ⊗ₖ (1 : Matrix X.Y X.Y ℂ)) * (Tc ⊗ₖ (1 : Matrix X.Y X.Y ℂ))
      = (EE ⊗ₖ (1 : Matrix X'.Y X'.Y ℂ)) * (ΦΦ * (Tc ⊗ₖ (1 : Matrix X.Y X.Y ℂ))) := by
        rw [Matrix.mul_assoc _ (EE ⊗ₖ (1 : Matrix X.Y X.Y ℂ)), h1, Matrix.mul_assoc]
    _ = Tc ⊗ₖ (1 : Matrix X'.Y X'.Y ℂ) * ΦΦ := by
        rw [hΦT, ← Matrix.mul_assoc, h2]
    _ = (Tc ⊗ₖ (1 : Matrix X'.Y X'.Y ℂ)) * ((EE ⊗ₖ (1 : Matrix X'.Y X'.Y ℂ)) * ΦΦ *
          (EE ⊗ₖ (1 : Matrix X.Y X.Y ℂ))) := by
        rw [Matrix.mul_assoc (EE ⊗ₖ (1 : Matrix X'.Y X'.Y ℂ)), hΦE, ← Matrix.mul_assoc, ← Matrix.mul_assoc, h3, h3]

/-- **(T2a) through one piece** ((15.tpt-rule)), for lifts with their passages: let `e` be a central projection with
`eG = Gẽ`, `ẽ` below the right end projection `sp` of the piece, and let the chart be onto the algebra of the cut
piece (15.chartonto). For every map `g` of the lifts there is a map `n` of left modules with
`R^e_{X′,Y} (g ⊗ 1) = (1 ⊗ n) R^e_{X,Y}` on the cut, and every other such map agrees with it below `ẽ`. -/
theorem datum_T2a_onePiece (x : Cs.X pieceSort) (g : Matrix (Fin k × X'.Y) (Fin k × X.Y) ℂ)
    (hg : IsDatumLiftMap X X' g)
    {e : Fin k → ℂ} (he : IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R e)
    {sp : Fin k → ℂ} (hsp : IsRightEndProj M xfer roots conj keep positive d lxfer hpc R
      (pieceProj M xfer roots conj keep positive d lxfer hpc R x) sp)
    {e' : Fin k → ℂ} (he' : IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R e')
    (he'sp : regAlgProd (frobRegAlg R) e' sp = e')
    (hee : leftCut M xfer roots conj keep positive d lxfer hpc R e (pieceProj M xfer roots conj keep positive d lxfer hpc R x) =
      rightCut M xfer roots conj keep positive d lxfer hpc R e' (pieceProj M xfer roots conj keep positive d lxfer hpc R x))
    (hon : ∀ T ∈ cutPieceAlgebra M xfer roots conj keep positive d lxfer hpc R e
        (pieceProj M xfer roots conj keep positive d lxfer hpc R x),
      ∃ a, pieceChartN M xfer roots conj keep positive d lxfer hpc R e
        (pieceProj M xfer roots conj keep positive d lxfer hpc R x) a = T) :
    ∃ n : X'.Y → X.Y → (Fin k → ℂ),
      TransportRel (rightActLin M xfer roots conj keep positive d lxfer hpc R)
        (leftCut M xfer roots conj keep positive d lxfer hpc R e (pieceProj M xfer roots conj keep positive d lxfer hpc R x))
        (datumCutPass X x e) (datumCutPass X' x e) (g ⊗ₖ (1 : Matrix DW DW ℂ)) n ∧
      ∀ n' : X'.Y → X.Y → (Fin k → ℂ),
        TransportRel (rightActLin M xfer roots conj keep positive d lxfer hpc R)
          (leftCut M xfer roots conj keep positive d lxfer hpc R e (pieceProj M xfer roots conj keep positive d lxfer hpc R x))
          (datumCutPass X x e) (datumCutPass X' x e) (g ⊗ₖ (1 : Matrix DW DW ℂ)) n' →
        ∀ x' x₀, regAlgProd (frobRegAlg R) (n' x' x₀) e' = regAlgProd (frobRegAlg R) (n x' x₀) e' := by
  set G := pieceProj M xfer roots conj keep positive d lxfer hpc R x
  have hGh := pieceProj_herm M xfer roots conj keep positive d lxfer hpc R x
  have hGi := pieceProj_idem M xfer roots conj keep positive d lxfer hpc R x
  have hGl : ∀ z, numLeft M xfer roots conj keep positive d lxfer hpc R z * G =
      G * numLeft M xfer roots conj keep positive d lxfer hpc R z := fun z =>
    numLeft_pieceProj_comm M xfer roots conj keep positive d lxfer hpc R x z
  have hGr : ∀ z, G * numRight M xfer roots conj keep positive d lxfer hpc R z =
      numRight M xfer roots conj keep positive d lxfer hpc R z * G := fun z =>
    pieceProj_numRight_comm M xfer roots conj keep positive d lxfer hpc R x z
  have h := rightActLaws_leftCut M xfer roots conj keep positive d lxfer hpc R hGh hGi hGl hGr he
  have hRX := datumCutPass_mul_conjTranspose X he x
  have hRX' := datumCutPass_mul_conjTranspose X' he x
  have hfix' := (conjTranspose_mul_cut_fix h.Qstar h.Qidem hRX').1
  have hfix := (conjTranspose_mul_cut_fix h.Qstar h.Qidem hRX).2
  have hΨ := datumCutPass_conj_comm x hg he hon
  obtain ⟨n, hn⟩ := eq_besideR_of_comm h
    (Ψ := datumCutPass X' x e * (g ⊗ₖ (1 : Matrix DW DW ℂ)) * (datumCutPass X x e)ᴴ)
    (by rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hfix'])
    (by rw [Matrix.mul_assoc, hfix])
    (fun a ha hca => hΨ a ⟨by rw [← ha, ← Matrix.mul_assoc, ← Matrix.mul_assoc, h.Qidem],
      by rw [← ha, Matrix.mul_assoc, h.Qidem], fun z => hca z⟩)
  have hT : TransportRel (rightActLin M xfer roots conj keep positive d lxfer hpc R)
      (leftCut M xfer roots conj keep positive d lxfer hpc R e G)
      (datumCutPass X x e) (datumCutPass X' x e) (g ⊗ₖ (1 : Matrix DW DW ℂ)) n := by
    unfold TransportRel
    rw [← hn, ← Matrix.mul_assoc]
  refine ⟨n, hT, fun n' hT' x' x₀ => ?_⟩
  exact transport_onePiece_unique M xfer roots conj keep positive d lxfer hpc R hGh hGi hGl hGr he hRX hsp he' he'sp hee
    hT' hT x' x₀

/-- **The transport through one piece is the closure of `Ψ` over the piece from the left** ((15.tpt)), for lifts with
their passages: with the closure of the piece from the left `d L_{sp}` (Step 6), the map `n` of (T2a) satisfies
`d⁻¹ cl_Y(Ψ) = Σ_{x', x} R_{n_{x' x}} L_{sp} R_{ẽ} ⊗ E_{x' x}`. -/
theorem datum_T2a_onePiece_closure (x : Cs.X pieceSort) (g : Matrix (Fin k × X'.Y) (Fin k × X.Y) ℂ)
    (hg : IsDatumLiftMap X X' g)
    {e : Fin k → ℂ} (he : IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R e)
    {sp : Fin k → ℂ} (hsp : IsRightEndProj M xfer roots conj keep positive d lxfer hpc R
      (pieceProj M xfer roots conj keep positive d lxfer hpc R x) sp)
    {e' : Fin k → ℂ} (he' : IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R e')
    (he'sp : regAlgProd (frobRegAlg R) e' sp = e')
    (hee : leftCut M xfer roots conj keep positive d lxfer hpc R e (pieceProj M xfer roots conj keep positive d lxfer hpc R x) =
      rightCut M xfer roots conj keep positive d lxfer hpc R e' (pieceProj M xfer roots conj keep positive d lxfer hpc R x))
    (hon : ∀ T ∈ cutPieceAlgebra M xfer roots conj keep positive d lxfer hpc R e
        (pieceProj M xfer roots conj keep positive d lxfer hpc R x),
      ∃ a, pieceChartN M xfer roots conj keep positive d lxfer hpc R e
        (pieceProj M xfer roots conj keep positive d lxfer hpc R x) a = T)
    {dd : ℂ} (hdd : dd ≠ 0)
    (hL : SymPlGH.Evaluation.Odd.Codes.ptrL (R.carrierPass (V₀) *
        pieceProj M xfer roots conj keep positive d lxfer hpc R x * (R.carrierPass (V₀))ᴴ) =
      dd • leftMulR (frobRegAlg R) sp) :
    ∃ n : X'.Y → X.Y → (Fin k → ℂ),
      TransportRel (rightActLin M xfer roots conj keep positive d lxfer hpc R)
        (leftCut M xfer roots conj keep positive d lxfer hpc R e (pieceProj M xfer roots conj keep positive d lxfer hpc R x))
        (datumCutPass X x e) (datumCutPass X' x e) (g ⊗ₖ (1 : Matrix DW DW ℂ)) n ∧
      dd⁻¹ • closeLeftBeside (R.carrierPass (V₀))
          (datumCutPass X' x e * (g ⊗ₖ (1 : Matrix DW DW ℂ)) * (datumCutPass X x e)ᴴ) =
        ∑ y, ∑ x₀, (rightMulR (frobRegAlg R) (n y x₀) * leftMulR (frobRegAlg R) sp * rightMulR (frobRegAlg R) e') ⊗ₖ
          Matrix.single y x₀ (1 : ℂ) := by
  obtain ⟨n, hn, -⟩ := datum_T2a_onePiece x g hg he hsp he' he'sp hee hon
  refine ⟨n, hn, ?_⟩
  set G := pieceProj M xfer roots conj keep positive d lxfer hpc R x
  set c := R.carrierPass (V₀)
  have hGh := pieceProj_herm M xfer roots conj keep positive d lxfer hpc R x
  have hGi := pieceProj_idem M xfer roots conj keep positive d lxfer hpc R x
  have hGl : ∀ z, numLeft M xfer roots conj keep positive d lxfer hpc R z * G =
      G * numLeft M xfer roots conj keep positive d lxfer hpc R z := fun z =>
    numLeft_pieceProj_comm M xfer roots conj keep positive d lxfer hpc R x z
  have hQh := leftCut_herm M xfer roots conj keep positive d lxfer hpc R hGh hGl he
  have hQi := leftCut_idem M xfer roots conj keep positive d lxfer hpc R hGi hGl he
  have hRX := datumCutPass_mul_conjTranspose X he x
  have hfix := (conjTranspose_mul_cut_fix hQh hQi hRX).2
  have hΨ : datumCutPass X' x e * (g ⊗ₖ (1 : Matrix DW DW ℂ)) * (datumCutPass X x e)ᴴ =
      besideR (rightActLin M xfer roots conj keep positive d lxfer hpc R)
        (leftCut M xfer roots conj keep positive d lxfer hpc R e G) n := by
    calc _ = datumCutPass X' x e * (g ⊗ₖ (1 : Matrix DW DW ℂ)) *
          ((datumCutPass X x e)ᴴ * datumCutPass X x e) * (datumCutPass X x e)ᴴ := by
          have hfix2 : (datumCutPass X x e)ᴴ * datumCutPass X x e * (datumCutPass X x e)ᴴ =
              (datumCutPass X x e)ᴴ := by
            rw [Matrix.mul_assoc, hRX, hfix]
          conv_rhs => rw [Matrix.mul_assoc, hfix2]
      _ = besideR (rightActLin M xfer roots conj keep positive d lxfer hpc R)
            (leftCut M xfer roots conj keep positive d lxfer hpc R e G) n *
          (leftCut M xfer roots conj keep positive d lxfer hpc R e G ⊗ₖ (1 : Matrix X.Y X.Y ℂ)) := by
          unfold TransportRel at hn
          rw [hn, Matrix.mul_assoc, hRX]
      _ = _ := by
          unfold besideR
          simp only [Matrix.sum_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.mul_assoc]
          refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
          rw [hQi]
  rw [hΨ]
  unfold besideR
  rw [closeLeftBeside_blocks, Finset.smul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun x₀ _ => ?_
  rw [← Matrix.smul_kronecker]
  congr 1
  have hc := R.carrierPass_unitary (V₀)
  have hcon : ∀ z, c * numRight M xfer roots conj keep positive d lxfer hpc R z =
      ((1 : Matrix DW DW ℂ) ⊗ₖ rightMulR (frobRegAlg R) z) * c := by
    intro z
    rw [numRight_eq_passConj, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hc.2, Matrix.one_mul]
  have hconH : ∀ z, numRight M xfer roots conj keep positive d lxfer hpc R z * cᴴ =
      cᴴ * ((1 : Matrix DW DW ℂ) ⊗ₖ rightMulR (frobRegAlg R) z) := by
    intro z
    rw [numRight_eq_passConj, Matrix.mul_assoc, Matrix.mul_assoc, hc.2, Matrix.mul_one]
  change dd⁻¹ • SymPlGH.Evaluation.Odd.Codes.ptrL
      (c * (numRight M xfer roots conj keep positive d lxfer hpc R (n y x₀) *
        leftCut M xfer roots conj keep positive d lxfer hpc R e G) * cᴴ) = _
  rw [hee, rightCut]
  have e1 : c * (numRight M xfer roots conj keep positive d lxfer hpc R (n y x₀) *
      (G * numRight M xfer roots conj keep positive d lxfer hpc R e')) * cᴴ =
      ((1 : Matrix DW DW ℂ) ⊗ₖ rightMulR (frobRegAlg R) (n y x₀)) * (c * G * cᴴ) *
        ((1 : Matrix DW DW ℂ) ⊗ₖ rightMulR (frobRegAlg R) e') := by
    rw [← Matrix.mul_assoc, hcon, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc, hconH]
    simp only [Matrix.mul_assoc]
  rw [e1, codes_ptrL_mul_one_kron, codes_ptrL_one_kron_mul, hL, Matrix.mul_smul, Matrix.smul_mul, smul_smul,
    inv_mul_cancel₀ hdd, one_smul]

end SymPlGH.Paper.Section15Steps
