module

public import SymPlGH.Paper.Section15PiecesT2_1572TransportWordsAct
public import SymPlGH.Paper.Section15PiecesT2_1572TpLiftOnePiece

/-!
# Lemma 15.75 (T2a): the transport through one piece of a lift with its passages, (15.tpt)

For lifts with their passages (`TransportDatum`; one bundle, or the product over `𝒩` of the lifts of a word):

* `datumPiecePass_adjoint_intertwine_left`, `datumPiecePass_intertwine_right`,
  `datumPiecePass_adjoint_intertwine_right`: the passage through a piece and its inverse carry the two actions of `𝒩`;
* `datumPsi`: `Ψ = R_{X′,Y} (g ⊗ 1) R_{X,Y}^*`; `datumTransport`: **the transport through one piece** (15.tpt),
  `Ψ` closed over the doubled wire from the left (before the division by `d`);
* `datumTransport_leftLinear`, `datumTransport_rightLinear`: it commutes with the two actions of `𝒩`;
* `datum_onePiece_transportRel`: **the rule through one piece has the solution `d⁻¹ tp_Y(g)`**.

Paper: Lemma 15.75 (T2a), the proof, *the transport through one piece*, (15.tpt), (15.tpt-rule); Lemma 15.73 (T0a).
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

variable {M xfer roots conj keep positive d lxfer hpc R}

variable (X X' : TransportDatum M xfer roots conj keep positive d lxfer hpc R) (x : Cs.X pieceSort)

set_option quotPrecheck false in
set_option hygiene false in
local notation "GG" => pieceProj M xfer roots conj keep positive d lxfer hpc R x

/-! ### The passage through a piece carries the two actions of `𝒩` -/

/-- The projection of `X^♮ ⊗_𝒩 Y` commutes with the left action of `𝒩`. -/
theorem datum_afterCarrier_leftAct_comm (z : Fin k → ℂ) :
    afterCarrier (R.carrierPass X.V) GG * ((leftMulR (frobRegAlg R) z ⊗ₖ (1 : Matrix X.Y X.Y ℂ)) ⊗ₖ
      (1 : Matrix DW DW ℂ)) = ((leftMulR (frobRegAlg R) z ⊗ₖ (1 : Matrix X.Y X.Y ℂ)) ⊗ₖ (1 : Matrix DW DW ℂ)) *
        afterCarrier (R.carrierPass X.V) GG := by
  have hQ := datumStrand_unitary X
  have hQ' : (liftStrandPass (k := k) X.ρ)ᴴᴴ * (liftStrandPass (k := k) X.ρ)ᴴ = 1 ∧
      (liftStrandPass (k := k) X.ρ)ᴴ * (liftStrandPass (k := k) X.ρ)ᴴᴴ = 1 := by
    rw [Matrix.conjTranspose_conjTranspose]; exact ⟨hQ.2, hQ.1⟩
  have hc : (GG ⊗ₖ (1 : Matrix X.Y X.Y ℂ)) * (numLeft M xfer roots conj keep positive d lxfer hpc R z ⊗ₖ
      (1 : Matrix X.Y X.Y ℂ)) = (numLeft M xfer roots conj keep positive d lxfer hpc R z ⊗ₖ (1 : Matrix X.Y X.Y ℂ)) *
        (GG ⊗ₖ (1 : Matrix X.Y X.Y ℂ)) := by
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one, numLeft_pieceProj_comm]
  exact comm_of_unitary_conj _ hQ' _ _ _ _
    (conjTranspose_intertwine_of_unitary _ hQ _ _ (X.rel x))
    (conjTranspose_intertwine_of_unitary _ hQ _ _ (datumStrand_leftAct X z)) hc

/-- **The inverse passage `R_{X,Y}^*` commutes with the left action of `𝒩`.** -/
theorem datumPiecePass_adjoint_intertwine_left (z : Fin k → ℂ) :
    (datumPiecePass X.toPassDatum x)ᴴ * (numLeft M xfer roots conj keep positive d lxfer hpc R z ⊗ₖ
      (1 : Matrix X.Y X.Y ℂ)) = ((leftMulR (frobRegAlg R) z ⊗ₖ (1 : Matrix X.Y X.Y ℂ)) ⊗ₖ (1 : Matrix DW DW ℂ)) *
        (datumPiecePass X.toPassDatum x)ᴴ :=
  adjoint_intertwine_of_partialIso _ _ _ _ _ (datumPiecePass_unitary X.toPassDatum x).1
    (datumPiecePass_unitary X.toPassDatum x).2 (datumPiecePass_ranges X.toPassDatum x).2
    (datumPiecePass_intertwine_left X.toPassDatum x z) (datum_afterCarrier_leftAct_comm X x z)
    (by rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one, numLeft_pieceProj_comm])

/-- **The passage through the doubled wire carries the right action of `𝒩` across.** -/
theorem datumStrand_rightAct (z : Fin k → ℂ) :
    liftStrandPass (k := k) X.ρ * afterCarrier (R.carrierPass X.V) (numRight M xfer roots conj keep positive d lxfer hpc R z) =
      afterDoubled M xfer roots conj keep positive d lxfer hpc R (datumRight X z) * liftStrandPass (k := k) X.ρ := by
  have e1 : numRight M xfer roots conj keep positive d lxfer hpc R z =
      (R.carrierPass (V₀))ᴴ * ((1 : Matrix DW DW ℂ) ⊗ₖ rightMulR (frobRegAlg R) z) * R.carrierPass (V₀) :=
    numberedRightAct_eq_carrierConj R _ z
  have e2 := numberedRightAct_eq_carrierConj R X.V z
  rw [e1, datumRight, e2]
  exact liftStrandPass_afterCarrier_conj R X.V (V₀) X.ρ X.hom _

/-- The projection of `X^♮ ⊗_𝒩 Y` commutes with the right action of `𝒩`. -/
theorem datum_afterCarrier_rightAct_comm (z : Fin k → ℂ) :
    afterCarrier (R.carrierPass X.V) GG * afterCarrier (R.carrierPass X.V) (numRight M xfer roots conj keep positive d lxfer hpc R z) =
      afterCarrier (R.carrierPass X.V) (numRight M xfer roots conj keep positive d lxfer hpc R z) *
        afterCarrier (R.carrierPass X.V) GG := by
  have hc := (R.carrierPass_unitary X.V).2
  rw [afterCarrier_mul _ hc, afterCarrier_mul _ hc, pieceProj_numRight_comm M xfer roots conj keep positive d lxfer
    hpc R]

/-- **The passage of a lift through a piece commutes with the right action of `𝒩`** (Lemma 15.73 (T0a)). -/
theorem datumPiecePass_intertwine_right (z : Fin k → ℂ) :
    datumPiecePass X.toPassDatum x * afterCarrier (R.carrierPass X.V) (numRight M xfer roots conj keep positive d lxfer hpc R z) =
      afterDoubled M xfer roots conj keep positive d lxfer hpc R (datumRight X z) * datumPiecePass X.toPassDatum x := by
  unfold datumPiecePass
  rw [Matrix.mul_assoc, datum_afterCarrier_rightAct_comm, ← Matrix.mul_assoc, datumStrand_rightAct, Matrix.mul_assoc]

/-- The projection of `Y ⊗_𝒩 X^♮` commutes with the right action of `𝒩`. -/
theorem datum_pieceLift_rightAct_comm (z : Fin k → ℂ) :
    (GG ⊗ₖ (1 : Matrix X.Y X.Y ℂ)) * afterDoubled M xfer roots conj keep positive d lxfer hpc R (datumRight X z) =
      afterDoubled M xfer roots conj keep positive d lxfer hpc R (datumRight X z) * (GG ⊗ₖ (1 : Matrix X.Y X.Y ℂ)) :=
  comm_of_unitary_conj _ (datumStrand_unitary X) _ _ _ _ (X.rel x) (datumStrand_rightAct X z)
    (datum_afterCarrier_rightAct_comm X x z)

/-- **The inverse passage `R_{X,Y}^*` commutes with the right action of `𝒩`.** -/
theorem datumPiecePass_adjoint_intertwine_right (z : Fin k → ℂ) :
    (datumPiecePass X.toPassDatum x)ᴴ * afterDoubled M xfer roots conj keep positive d lxfer hpc R (datumRight X z) =
      afterCarrier (R.carrierPass X.V) (numRight M xfer roots conj keep positive d lxfer hpc R z) *
        (datumPiecePass X.toPassDatum x)ᴴ :=
  adjoint_intertwine_of_partialIso _ _ _ _ _ (datumPiecePass_unitary X.toPassDatum x).1
    (datumPiecePass_unitary X.toPassDatum x).2 (datumPiecePass_ranges X.toPassDatum x).2
    (datumPiecePass_intertwine_right X x z) (datum_afterCarrier_rightAct_comm X x z)
    (datum_pieceLift_rightAct_comm X x z)

/-! ### The transport through one piece (15.tpt) -/

/-- `Ψ = R_{X′,Y} (g ⊗ 1) R_{X,Y}^*` for a piece `Y` with the label `x`, on `(𝒩 ⊗ Vᵛ V) ⊗ X̲`. -/
def datumPsi (g : Matrix (Fin k × X'.Y) (Fin k × X.Y) ℂ) : Matrix ((Fin k × DW) × X'.Y) ((Fin k × DW) × X.Y) ℂ :=
  datumPiecePass X'.toPassDatum x * (g ⊗ₖ (1 : Matrix DW DW ℂ)) * (datumPiecePass X.toPassDatum x)ᴴ

/-- **The transport through one piece** ((15.tpt), before the division by `d`): `Ψ` closed over the doubled wire from
the left, an operator from `𝒩 ⊗ X̲` to `𝒩 ⊗ X̲′`. -/
def datumTransport (g : Matrix (Fin k × X'.Y) (Fin k × X.Y) ℂ) : Matrix (Fin k × X'.Y) (Fin k × X.Y) ℂ :=
  closeLeftBeside (R.carrierPass (V₀)) (datumPsi X X' x g)

variable {X X'}

/-- **`Ψ` commutes with the left action of `𝒩`.** -/
theorem datumPsi_comm_numLeft (g : Matrix (Fin k × X'.Y) (Fin k × X.Y) ℂ)
    (hgl : ∀ z, g * (leftMulR (frobRegAlg R) z ⊗ₖ (1 : Matrix X.Y X.Y ℂ)) =
      (leftMulR (frobRegAlg R) z ⊗ₖ (1 : Matrix X'.Y X'.Y ℂ)) * g) (z : Fin k → ℂ) :
    (numLeft M xfer roots conj keep positive d lxfer hpc R z ⊗ₖ (1 : Matrix X'.Y X'.Y ℂ)) * datumPsi X X' x g =
      datumPsi X X' x g * (numLeft M xfer roots conj keep positive d lxfer hpc R z ⊗ₖ (1 : Matrix X.Y X.Y ℂ)) := by
  have h1 := datumPiecePass_intertwine_left X'.toPassDatum x z
  have h2 := datumPiecePass_adjoint_intertwine_left X x z
  have h3 : (g ⊗ₖ (1 : Matrix DW DW ℂ)) * ((leftMulR (frobRegAlg R) z ⊗ₖ (1 : Matrix X.Y X.Y ℂ)) ⊗ₖ
      (1 : Matrix DW DW ℂ)) = ((leftMulR (frobRegAlg R) z ⊗ₖ (1 : Matrix X'.Y X'.Y ℂ)) ⊗ₖ (1 : Matrix DW DW ℂ)) *
        (g ⊗ₖ (1 : Matrix DW DW ℂ)) := by
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one]
    exact congrArg (fun T => T ⊗ₖ (1 : Matrix DW DW ℂ)) (hgl z)
  unfold datumPsi
  set P' := datumPiecePass X'.toPassDatum x
  set P := datumPiecePass X.toPassDatum x
  set G1 := g ⊗ₖ (1 : Matrix DW DW ℂ)
  set A' := (leftMulR (frobRegAlg R) z ⊗ₖ (1 : Matrix X'.Y X'.Y ℂ)) ⊗ₖ (1 : Matrix DW DW ℂ)
  set A := (leftMulR (frobRegAlg R) z ⊗ₖ (1 : Matrix X.Y X.Y ℂ)) ⊗ₖ (1 : Matrix DW DW ℂ)
  calc (numLeft M xfer roots conj keep positive d lxfer hpc R z ⊗ₖ (1 : Matrix X'.Y X'.Y ℂ)) * (P' * G1 * Pᴴ)
        = P' * A' * G1 * Pᴴ := by rw [h1]; simp only [Matrix.mul_assoc]
    _ = P' * G1 * (A * Pᴴ) := by rw [Matrix.mul_assoc P' A', ← h3]; simp only [Matrix.mul_assoc]
    _ = _ := by rw [← h2]; simp only [Matrix.mul_assoc]

/-- **`Ψ` commutes with the right action of `𝒩` on `X^♮`, placed after the doubled wire.** -/
theorem datumPsi_comm_afterDoubled (g : Matrix (Fin k × X'.Y) (Fin k × X.Y) ℂ)
    (hgr : ∀ z, g * datumRight X z = datumRight X' z * g) (z : Fin k → ℂ) :
    datumPsi X X' x g * afterDoubled M xfer roots conj keep positive d lxfer hpc R (datumRight X z) =
      afterDoubled M xfer roots conj keep positive d lxfer hpc R (datumRight X' z) * datumPsi X X' x g := by
  have h1 := datumPiecePass_intertwine_right X' x z
  have h2 := datumPiecePass_adjoint_intertwine_right X x z
  have h3 := kron_mul_carriedPast M xfer roots conj keep positive d lxfer hpc R X.V X'.V g hgr
    (numRight M xfer roots conj keep positive d lxfer hpc R z)
    (fun w => (numLeft_numRight_comm M xfer roots conj keep positive d lxfer hpc R w z).symm)
  change (g ⊗ₖ (1 : Matrix DW DW ℂ)) * afterCarrier (R.carrierPass X.V)
      (numRight M xfer roots conj keep positive d lxfer hpc R z) =
    afterCarrier (R.carrierPass X'.V) (numRight M xfer roots conj keep positive d lxfer hpc R z) *
      (g ⊗ₖ (1 : Matrix DW DW ℂ)) at h3
  unfold datumPsi
  rw [Matrix.mul_assoc, h2, ← Matrix.mul_assoc, Matrix.mul_assoc (datumPiecePass X'.toPassDatum x), h3,
    ← Matrix.mul_assoc, h1]
  simp only [Matrix.mul_assoc]

/-- **The transport through one piece commutes with the left action of `𝒩`.** -/
theorem datumTransport_leftLinear (g : Matrix (Fin k × X'.Y) (Fin k × X.Y) ℂ)
    (hgl : ∀ z, g * (leftMulR (frobRegAlg R) z ⊗ₖ (1 : Matrix X.Y X.Y ℂ)) =
      (leftMulR (frobRegAlg R) z ⊗ₖ (1 : Matrix X'.Y X'.Y ℂ)) * g) (z : Fin k → ℂ) :
    datumTransport X X' x g * (leftMulR (frobRegAlg R) z ⊗ₖ (1 : Matrix X.Y X.Y ℂ)) =
      (leftMulR (frobRegAlg R) z ⊗ₖ (1 : Matrix X'.Y X'.Y ℂ)) * datumTransport X X' x g := by
  unfold datumTransport
  rw [← tpCup_eq_closeLeftBeside _ (R.carrierPass_unitary (V₀)).1 dwSwap dwSwap_involutive
    (doubledPass_cupPass M xfer roots conj keep positive d lxfer hpc R) _]
  exact tpCup_leftLinear (frobRegAlg R) _ (R.carrierPass_unitary (V₀)).1 _
    (fun z w => carrierPass_leftMul_conj_comm R (V₀) z w) _
    (fun z => datumPsi_comm_numLeft x g hgl z) z

/-- **The transport through one piece commutes with the right action of `𝒩`.** -/
theorem datumTransport_rightLinear (g : Matrix (Fin k × X'.Y) (Fin k × X.Y) ℂ)
    (hgr : ∀ z, g * datumRight X z = datumRight X' z * g) (z : Fin k → ℂ) :
    datumTransport X X' x g * datumRight X z = datumRight X' z * datumTransport X X' x g := by
  have hc := (R.carrierPass_unitary (V₀)).2
  have h1 := closeLeftBeside_mul_after _ hc (datumPsi X X' x g) (datumRight X z)
  have h2 := closeLeftBeside_after_mul _ hc (datumPsi X X' x g) (datumRight X' z)
  have h3 := datumPsi_comm_afterDoubled x g hgr z
  unfold afterDoubled at h3
  unfold datumTransport
  rw [← h1, ← h2, h3]

/-! ### The rule through one piece read from the transport -/

/-- `Ψ` cut by `e` is `(R_ẽ ⊗ 1) Ψ` on the doubled wire, for `eG = Gẽ`. -/
theorem datumCutPsi_eq_numRight_mul (g : Matrix (Fin k × X'.Y) (Fin k × X.Y) ℂ)
    (hgl : ∀ z, g * (leftMulR (frobRegAlg R) z ⊗ₖ (1 : Matrix X.Y X.Y ℂ)) =
      (leftMulR (frobRegAlg R) z ⊗ₖ (1 : Matrix X'.Y X'.Y ℂ)) * g)
    {e e' : Fin k → ℂ} (he : IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R e)
    (hee : leftCut M xfer roots conj keep positive d lxfer hpc R e GG =
      rightCut M xfer roots conj keep positive d lxfer hpc R e' GG) :
    datumCutPass X' x e * (g ⊗ₖ (1 : Matrix DW DW ℂ)) * (datumCutPass X x e)ᴴ =
      (numRight M xfer roots conj keep positive d lxfer hpc R e' ⊗ₖ (1 : Matrix X'.Y X'.Y ℂ)) * datumPsi X X' x g := by
  set NL := numLeft M xfer roots conj keep positive d lxfer hpc R e
  set NR := numRight M xfer roots conj keep positive d lxfer hpc R e'
  have kk : ∀ (T : Type) [Fintype T] [DecidableEq T] (F₁ F₂ : Matrix (Fin k × DW) (Fin k × DW) ℂ),
      (F₁ ⊗ₖ (1 : Matrix T T ℂ)) * (F₂ ⊗ₖ (1 : Matrix T T ℂ)) = (F₁ * F₂) ⊗ₖ (1 : Matrix T T ℂ) := by
    intro T _ _ F₁ F₂
    rw [← Matrix.mul_kronecker_mul, Matrix.mul_one]
  have hcp : ∀ Xd : TransportDatum M xfer roots conj keep positive d lxfer hpc R,
      datumCutPass Xd x e = (NL ⊗ₖ (1 : Matrix Xd.Y Xd.Y ℂ)) * datumPiecePass Xd.toPassDatum x := by
    intro Xd
    unfold datumCutPass
    rw [show leftCut M xfer roots conj keep positive d lxfer hpc R e GG = NL * GG from rfl, ← kk, Matrix.mul_assoc,
      (datumPiecePass_ranges Xd.toPassDatum x).1]
  have hNLh : (NL ⊗ₖ (1 : Matrix X.Y X.Y ℂ))ᴴ = NL ⊗ₖ (1 : Matrix X.Y X.Y ℂ) := by
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
      numLeft_conjTranspose_of M xfer roots conj keep positive d lxfer hpc R he]
  have hNLi : NL * NL = NL := by
    simp only [NL, numLeft]
    rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, ← leftMulR_regAlgProd _ (frobRegAlg_assoc R), he.2.1]
  have hG : (GG ⊗ₖ (1 : Matrix X'.Y X'.Y ℂ)) * datumPsi X X' x g = datumPsi X X' x g := by
    unfold datumPsi
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, (datumPiecePass_ranges X'.toPassDatum x).1]
  have hc := datumPsi_comm_numLeft x g hgl e
  rw [hcp X', hcp X, Matrix.conjTranspose_mul, hNLh]
  calc NL ⊗ₖ (1 : Matrix X'.Y X'.Y ℂ) * datumPiecePass X'.toPassDatum x *
        (g ⊗ₖ (1 : Matrix DW DW ℂ)) * ((datumPiecePass X.toPassDatum x)ᴴ * (NL ⊗ₖ (1 : Matrix X.Y X.Y ℂ)))
      = (NL ⊗ₖ (1 : Matrix X'.Y X'.Y ℂ)) * (datumPsi X X' x g * (NL ⊗ₖ (1 : Matrix X.Y X.Y ℂ))) := by
        unfold datumPsi; simp only [Matrix.mul_assoc]
    _ = ((NL * NL) ⊗ₖ (1 : Matrix X'.Y X'.Y ℂ)) * datumPsi X X' x g := by
        rw [← hc, ← Matrix.mul_assoc, kk]
    _ = ((NL * GG) ⊗ₖ (1 : Matrix X'.Y X'.Y ℂ)) * datumPsi X X' x g := by
        rw [hNLi, ← kk, Matrix.mul_assoc, hG]
    _ = ((NR * GG) ⊗ₖ (1 : Matrix X'.Y X'.Y ℂ)) * datumPsi X X' x g := by
        rw [show NL * GG = leftCut M xfer roots conj keep positive d lxfer hpc R e GG from rfl, hee]
        unfold rightCut
        rw [pieceProj_numRight_comm]
    _ = _ := by rw [← kk, Matrix.mul_assoc, hG]

/-- **The rule through one piece has the solution `d⁻¹ tp_Y(g)`** (Lemma 15.75 (T2a), the proof, (15.tpt),
(15.tpt-rule)): for a map `g` of the lifts, a cut `e` with `eG = Gẽ`, `ẽ` below the right end projection, the chart
of the cut piece onto its algebra and the closure `d L_{sp}` of the piece from the left (`d ≠ 0`), the rule through
the piece has a solution `n` whose right multiplication is `d⁻¹` times the transport through the piece. -/
theorem datum_onePiece_transportRel (g : Matrix (Fin k × X'.Y) (Fin k × X.Y) ℂ) (hg : IsDatumLiftMap X X' g)
    {e e' : Fin k → ℂ} (he : IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R e)
    (he' : IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R e')
    (he'sp : regAlgProd (frobRegAlg R) e' (rightEndProj M xfer roots conj keep positive d lxfer hpc R GG) = e')
    (hee : leftCut M xfer roots conj keep positive d lxfer hpc R e GG =
      rightCut M xfer roots conj keep positive d lxfer hpc R e' GG)
    (hon : ∀ T ∈ cutPieceAlgebra M xfer roots conj keep positive d lxfer hpc R e GG,
      ∃ a, pieceChartN M xfer roots conj keep positive d lxfer hpc R e GG a = T)
    {dd : ℂ} (hdd : dd ≠ 0)
    (hL : SymPlGH.Evaluation.Odd.Codes.ptrL (R.carrierPass (V₀) * GG * (R.carrierPass (V₀))ᴴ) =
      dd • leftMulR (frobRegAlg R) (rightEndProj M xfer roots conj keep positive d lxfer hpc R GG)) :
    ∃ n : X'.Y → X.Y → (Fin k → ℂ),
      TransportRel (rightActLin M xfer roots conj keep positive d lxfer hpc R)
        (leftCut M xfer roots conj keep positive d lxfer hpc R e GG)
        (datumCutPass X x e) (datumCutPass X' x e) (g ⊗ₖ (1 : Matrix DW DW ℂ)) n ∧
      rightMulMat (frobRegAlg R) n = dd⁻¹ • datumTransport X X' x g := by
  set sp := rightEndProj M xfer roots conj keep positive d lxfer hpc R GG
  have hsp := rightEndProj_spec M xfer roots conj keep positive d lxfer hpc R GG
  obtain ⟨n, hn, hcl⟩ := datum_T2a_onePiece_closure x g hg he hsp he' he'sp hee hon hdd hL
  set T := datumTransport X X' x g
  have hTl := datumTransport_leftLinear x g hg.left
  have hgeq := eq_rightMulMat_of_leftLinear (frobRegAlg R) (frobRegAlg_mul_unit R) T hTl
  set m : X'.Y → X.Y → (Fin k → ℂ) := fun y x₀ => sliceBlock T y x₀ *ᵥ (frobRegAlg R).unit
  rw [datumCutPsi_eq_numRight_mul x g hg.left he hee, closeLeftBeside_numRight_mul] at hcl
  change dd⁻¹ • ((rightMulR (frobRegAlg R) e' ⊗ₖ (1 : Matrix X'.Y X'.Y ℂ)) * T) = _ at hcl
  have hblk : ∀ y x₀, dd⁻¹ • (rightMulR (frobRegAlg R) e' * rightMulR (frobRegAlg R) (m y x₀)) =
      rightMulR (frobRegAlg R) (n y x₀) * leftMulR (frobRegAlg R) sp * rightMulR (frobRegAlg R) e' := by
    intro y x₀
    have h := congrArg (fun Ψ => sliceBlock Ψ y x₀) hcl
    simp only at h
    rw [sliceBlock_sum_single] at h
    rw [← h]
    ext v w
    rw [hgeq]
    simp only [sliceBlock, Matrix.of_apply, Matrix.smul_apply]
    congr 1
    have h2 := sliceBlock_kron_mul (rightMulR (frobRegAlg R) e') (rightMulMat (frobRegAlg R) m) y x₀
    unfold rightMulMat at h2
    rw [sliceBlock_sum_single] at h2
    exact (congrFun (congrFun h2 v) w).symm
  have hA := frobRegAlg_assoc R
  have hR : ∀ y x₀, rightMulR (frobRegAlg R) (dd⁻¹ • m y x₀) * rightMulR (frobRegAlg R) e' =
      rightMulR (frobRegAlg R) (n y x₀) * rightMulR (frobRegAlg R) e' := by
    intro y x₀
    have hc : rightMulR (frobRegAlg R) (m y x₀) * rightMulR (frobRegAlg R) e' =
        rightMulR (frobRegAlg R) e' * rightMulR (frobRegAlg R) (m y x₀) := by
      rw [← he'.1, StepsBimoduleMaps.leftMulR_mul_rightMulR _ hA]
    rw [tpRightMulR_smul, Matrix.smul_mul, hc, hblk, hsp.1.1, Matrix.mul_assoc,
      ← rightMulR_regAlgProd _ hA, he'sp]
  have key : ∀ a, numRight M xfer roots conj keep positive d lxfer hpc R a *
      leftCut M xfer roots conj keep positive d lxfer hpc R e GG =
      GG * (R.carrierPass (V₀))ᴴ * ((1 : Matrix DW DW ℂ) ⊗ₖ (rightMulR (frobRegAlg R) a *
        rightMulR (frobRegAlg R) e')) * R.carrierPass (V₀) := by
    intro a
    rw [hee]
    unfold rightCut
    rw [← Matrix.mul_assoc, ← pieceProj_numRight_comm, Matrix.mul_assoc, ← numRight_prod, numRight_eq_passConj,
      rightMulR_regAlgProd _ hA]
    simp only [Matrix.mul_assoc]
  refine ⟨fun y x₀ => dd⁻¹ • m y x₀, ?_, ?_⟩
  · unfold TransportRel at hn ⊢
    rw [hn]
    congr 1
    unfold besideR
    refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x₀ _ => ?_
    congr 1
    change numRight M xfer roots conj keep positive d lxfer hpc R (n y x₀) *
        leftCut M xfer roots conj keep positive d lxfer hpc R e GG =
      numRight M xfer roots conj keep positive d lxfer hpc R (dd⁻¹ • m y x₀) *
        leftCut M xfer roots conj keep positive d lxfer hpc R e GG
    rw [key, key, hR]
  · rw [tpRightMulMat_smul, ← hgeq]

end SymPlGH.Paper.Section15Steps
