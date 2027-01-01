module

public import SymPlGH.Paper.Section15PiecePassageFull
public import SymPlGH.Paper.Section15PiecesT2_1572DualWordProd
public import SymPlGH.Paper.Section15PiecesT2_1572TransportWordsWord
public import SymPlGH.Paper.Section15PiecesT2_1572TransportWordsTp
public import SymPlGH.Paper.Section15Lemma1575LiftPasses

/-!
# Lemma 15.73 ((T0) passing a piece) with the Yang–Baxter relation and the products of lifts

At the family of Lemma 15.67(a) with one numbering `𝒩` adjoined, for lifts with their passages through the doubled
wire (`PassDatum`) and a piece `Y` (the range of the projection `G` of a label `x`):

* `pieceProdPass`: **the composite `(R_{X₁,Y} ⊗ 1)(1_{X₁} ⊗_𝒩 R_{X₂,Y})`** of the passages of two lifts through `Y`,
  the second carried past the first by the passage of `𝒩`;
* `pieceProdPass_yb`: **the Yang–Baxter relation (15.liftyb) through a piece**: for a passage `c` of the two lifts
  through one another that is passed by their passages through the doubled wire and is a map of carriers,
  `(R_{X₂,Y} ⊗ 1)(1 ⊗_𝒩 R_{X₁,Y})(c ⊗ 1) = (1_Y ⊗ c)(R_{X₁,Y} ⊗ 1)(1 ⊗_𝒩 R_{X₂,Y})`;
* `lemma_15_73_printed`: **Lemma 15.73** as printed: (T0a) for the lift of every object of grade zero, with the
  Yang–Baxter relation for the passages of two lifts through one another; the same for the product over `𝒩` of the
  lifts of every word of bundles, its passage through `Y` being the composite of the passages of its factors, with the
  Yang–Baxter relation for the passages of two words through one another; and (T0b).

Paper: Lemma 15.73; clause (T0a); (15.liftyb).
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
  SymPlGH.Evaluation.Odd SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Typed SymPlGH.Evaluation.Odd.Record
  SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Codes
  SymPlGH.Even.Record
open SymPlGH.Paper.Section15Steps.StrandPass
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
local notation "LO" => LiftObj M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "WL" => wordL M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "wC" => wordCross M xfer roots conj keep positive d hpc

local notation "DW" => strType q [false, true]

section Composite

variable {Cs : (Fp).Coords} {k : ℕ} {R : Cs.FrameResolution k}
variable {M xfer roots conj keep positive d lxfer hpc}

/-- **The composite of the passages of two lifts through a piece**, `(R_{X₁,Y} ⊗ 1)(1_{X₁} ⊗_𝒩 R_{X₂,Y})`, from
`X₁^♮ ⊗_𝒩 X₂^♮ ⊗_𝒩 Y` to `Y ⊗_𝒩 X₁^♮ ⊗_𝒩 X₂^♮`: the passage of the second lift, carried past the first by the
passage of `𝒩`, followed by the passage of the first. -/
def pieceProdPass (X₁ X₂ : PassDatum M xfer roots conj keep positive d lxfer hpc R) (x : Cs.X pieceSort) :
    Matrix (((Fin k × DW) × X₁.Y) × X₂.Y) ((Fin k × X₁.Y) × (X₂.Y × DW)) ℂ :=
  (datumPiecePass X₁ x ⊗ₖ (1 : Matrix X₂.Y X₂.Y ℂ)).submatrix id (Equiv.prodAssoc (Fin k × X₁.Y) DW X₂.Y).symm *
    carriedPast M xfer roots conj keep positive d lxfer hpc R X₁.V
      ((datumPiecePass X₂ x).submatrix (Equiv.prodAssoc _ _ _).symm (Equiv.prodAssoc _ _ _).symm)

/-- **The passage of a product of two lifts through a piece is the composite of the passages of its factors**:
`R_{X₁X₂,Y} = (R_{X₁,Y} ⊗ 1)(1_{X₁} ⊗_𝒩 R_{X₂,Y})`, read on the split coordinates. -/
theorem datumPiecePass_tensor_eq_pieceProdPass (X₁ X₂ : PassDatum M xfer roots conj keep positive d lxfer hpc R)
    (x : Cs.X pieceSort) :
    (datumPiecePass (X₁.tensor X₂) x).submatrix (Equiv.prodAssoc (Fin k × DW) X₁.Y X₂.Y) (tensorSrcSplit X₁ X₂) =
      pieceProdPass X₁ X₂ x :=
  datumPiecePass_tensor_split X₁ X₂ x

/-- **The Yang–Baxter relation (15.liftyb) through a piece**, for two lifts `X₁`, `X₂` with their passages through
the doubled wire and a passage `c : X̲₁ ⊗ X̲₂ → X̲₂ ⊗ X̲₁` of their bundles, the passage of the lifts being `1_𝒩 ⊗ c`:
`(R_{X₂,Y} ⊗ 1)(1 ⊗_𝒩 R_{X₁,Y})(c ⊗ 1) = (1_Y ⊗ c)(R_{X₁,Y} ⊗ 1)(1 ⊗_𝒩 R_{X₂,Y})` on `X₁^♮ ⊗_𝒩 X₂^♮ ⊗_𝒩 Y`. -/
def PieceYB (X₁ X₂ : PassDatum M xfer roots conj keep positive d lxfer hpc R)
    (c : Matrix (X₂.Y × X₁.Y) (X₁.Y × X₂.Y) ℂ) (x : Cs.X pieceSort) : Prop :=
  pieceProdPass X₂ X₁ x *
      ((((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ c) ⊗ₖ (1 : Matrix DW DW ℂ)).submatrix (tensorSrcSplit X₂ X₁)
        (tensorSrcSplit X₁ X₂)) =
    ((1 : Matrix (Fin k × DW) (Fin k × DW) ℂ) ⊗ₖ c).submatrix (Equiv.prodAssoc (Fin k × DW) X₂.Y X₁.Y)
        (Equiv.prodAssoc (Fin k × DW) X₁.Y X₂.Y) *
      pieceProdPass X₁ X₂ x

/-- **The Yang–Baxter relation (15.liftyb) through a piece** holds for every passage `c` of two lifts that is passed
by their passages through the doubled wire, `ρ_{X₂X₁} (c ⊗ 1) = (1 ⊗ c) ρ_{X₁X₂}`, and is a map of carriers. -/
theorem pieceProdPass_yb (X₁ X₂ : PassDatum M xfer roots conj keep positive d lxfer hpc R)
    (c : Matrix (X₂.Y × X₁.Y) (X₁.Y × X₂.Y) ℂ)
    (hρ : dwTensorPass X₂.ρ X₁.ρ * (c ⊗ₖ (1 : Matrix DW DW ℂ)) = ((1 : Matrix DW DW ℂ) ⊗ₖ c) * dwTensorPass X₁.ρ X₂.ρ)
    (hV : R.carrierPass (X₂.V.tensor X₁.V) * ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ c) =
      (c ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ)) * R.carrierPass (X₁.V.tensor X₂.V)) (x : Cs.X pieceSort) :
    PieceYB X₁ X₂ c x := by
  unfold PieceYB
  have hP := datumPiecePass_physical (X := X₁.tensor X₂) (X' := X₂.tensor X₁) c hρ hV x
  rw [← datumPiecePass_tensor_eq_pieceProdPass X₂ X₁ x, ← datumPiecePass_tensor_eq_pieceProdPass X₁ X₂ x,
    Matrix.submatrix_mul_equiv]
  erw [Matrix.submatrix_mul_equiv, hP, Matrix.one_kronecker_one]

end Composite

set_option quotPrecheck false in
set_option hygiene false in
local notation "PW" U:max => PassDatum.ofWord M xfer roots conj keep positive d lxfer hpc R U

set_option quotPrecheck false in
set_option hygiene false in
local notation "PB" B:max => PassDatum.ofBundle M xfer roots conj keep positive d lxfer hpc R B

set_option quotPrecheck false in
set_option hygiene false in
local notation "TW" U:max => (LiftDatum.ofWord M xfer roots conj keep positive d lxfer hpc R U).toTransportDatum

/-- **Lemma 15.73** ((T0) passing a piece), as printed, at the family of Lemma 15.67(a) with one numbering `𝒩`
adjoined and every resolution.
* For the lift of one object of grade zero (its bundle `B`) and every piece `Y`: (T0a) and (T0b) as in
  `lemma_15_73_full`; and the Yang–Baxter relation (15.liftyb) with the passages `c_{B,Z}` of the lifts through one
  another, `(R_{Z,Y} ⊗ 1)(1 ⊗_𝒩 R_{B,Y})(c_{B,Z} ⊗ 1) = (1_Y ⊗ c_{B,Z})(R_{B,Y} ⊗ 1)(1 ⊗_𝒩 R_{Z,Y})`.
* The same for the product over `𝒩` of the lifts of every word `U` of bundles, its passage `R_{U,Y}` through the
  piece being the composite of the passages of its factors (`R_{BU,Y} = (R_{B,Y} ⊗ 1)(1_B ⊗_𝒩 R_{U,Y})`): `R_{U,Y}` is a
  unitary from `U^♮ ⊗_𝒩 Y` onto `Y ⊗_𝒩 U^♮`, it commutes with the left and the right action of `𝒩`, with every map
  `1_𝒩 ⊗ T` of the lifts of words with `T` passed by the passages through the doubled wire and a map of carriers (the
  lifted maps among them), and it satisfies the Yang–Baxter relation with the passages `c_{U,V}` of the lifts of two
  words through one another. -/
theorem lemma_15_73_printed {Cs : (Fp).Coords} {k : ℕ} (R : Cs.FrameResolution k) :
    -- (T0a), (T0b) for the lift of one object
    (∀ (B : BundleData (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep) (positive := positive)
        (d := d) hpc) (x : Cs.X pieceSort),
      ((piecePass M xfer roots conj keep positive d lxfer hpc R B x)ᴴ * piecePass M xfer roots conj keep positive d lxfer hpc R B x = liftPieceProj M xfer roots conj keep positive d lxfer hpc R B x ∧
        piecePass M xfer roots conj keep positive d lxfer hpc R B x * (piecePass M xfer roots conj keep positive d lxfer hpc R B x)ᴴ = pieceLiftProj M xfer roots conj keep positive d lxfer hpc R B x) ∧
      (pieceLiftProj M xfer roots conj keep positive d lxfer hpc R B x * piecePass M xfer roots conj keep positive d lxfer hpc R B x = piecePass M xfer roots conj keep positive d lxfer hpc R B x ∧
        piecePass M xfer roots conj keep positive d lxfer hpc R B x * liftPieceProj M xfer roots conj keep positive d lxfer hpc R B x = piecePass M xfer roots conj keep positive d lxfer hpc R B x) ∧
      (∀ z : Fin k → ℂ, piecePass M xfer roots conj keep positive d lxfer hpc R B x * liftLeftAct M xfer roots conj keep positive d lxfer hpc R B z =
        (numLeft M xfer roots conj keep positive d lxfer hpc R z ⊗ₖ (1 : Matrix B.L B.L ℂ)) * piecePass M xfer roots conj keep positive d lxfer hpc R B x) ∧
      (∀ z : Fin k → ℂ, piecePass M xfer roots conj keep positive d lxfer hpc R B x * afterCarrier (bundleNumPass M xfer roots conj keep positive d lxfer hpc R B) (numRight M xfer roots conj keep positive d lxfer hpc R z) =
        afterDoubled M xfer roots conj keep positive d lxfer hpc R (bundleRightAct M xfer roots conj keep positive d lxfer hpc R B z) * piecePass M xfer roots conj keep positive d lxfer hpc R B x) ∧
      ∀ (B' : BundleData (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep)
          (positive := positive) (d := d) hpc) {f : Matrix B'.X.Xo B.X.Xo ℂ}, F0Map B.X B'.X f →
        ∀ (fl : Matrix B'.L B.L ℂ), IsLiftOf B.base B'.base f fl →
          piecePass M xfer roots conj keep positive d lxfer hpc R B' x *
              (((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ fl) ⊗ₖ (1 : Matrix DW DW ℂ)) =
            (((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ (1 : Matrix DW DW ℂ)) ⊗ₖ fl) * piecePass M xfer roots conj keep positive d lxfer hpc R B x) ∧
    (∀ (x : Cs.X pieceSort) {U : Type} [Fintype U] [DecidableEq U] (V : (Fp).Carrier U) (z : Fin k → ℂ),
      IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R z →
      regAlgProd (frobRegAlg R) (rightEndProj M xfer roots conj keep positive d lxfer hpc R (pieceProj M xfer roots conj keep positive d lxfer hpc R x)) z = z →
      ∀ f : Matrix (Fin k × U) (Fin k × U) ℂ,
        (∀ a, f * (leftMulR (frobRegAlg R) a ⊗ₖ (1 : Matrix U U ℂ)) =
          (leftMulR (frobRegAlg R) a ⊗ₖ (1 : Matrix U U ℂ)) * f) →
        (∀ a, f * SymPlGH.Paper.numberedRightAct (frobRegAlg R) (frobRefPass R V) a =
          SymPlGH.Paper.numberedRightAct (frobRegAlg R) (frobRefPass R V) a * f) →
        (leftMulR (frobRegAlg R) z ⊗ₖ (1 : Matrix U U ℂ)) * f = f →
        (pieceProj M xfer roots conj keep positive d lxfer hpc R x ⊗ₖ (1 : Matrix U U ℂ)) * afterDoubled M xfer roots conj keep positive d lxfer hpc R f = 0 → f = 0) ∧
    (∀ (x : Cs.X pieceSort) {U : Type} [Fintype U] [DecidableEq U] (V : (Fp).Carrier U) (z : Fin k → ℂ),
      IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R z →
      regAlgProd (frobRegAlg R) (leftEndProj M xfer roots conj keep positive d lxfer hpc R (pieceProj M xfer roots conj keep positive d lxfer hpc R x)) z = z →
      ∀ f : Matrix (Fin k × U) (Fin k × U) ℂ,
        (∀ a, f * (leftMulR (frobRegAlg R) a ⊗ₖ (1 : Matrix U U ℂ)) =
          (leftMulR (frobRegAlg R) a ⊗ₖ (1 : Matrix U U ℂ)) * f) →
        (∀ a, f * SymPlGH.Paper.numberedRightAct (frobRegAlg R) (frobRefPass R V) a =
          SymPlGH.Paper.numberedRightAct (frobRegAlg R) (frobRefPass R V) a * f) →
        f * SymPlGH.Paper.numberedRightAct (frobRegAlg R) (frobRefPass R V) z = f →
        (((R.carrierPass V)ᴴ ⊗ₖ (1 : Matrix DW DW ℂ)) *
            ((1 : Matrix U U ℂ) ⊗ₖ pieceProj M xfer roots conj keep positive d lxfer hpc R x).submatrix (Equiv.prodAssoc _ _ _) (Equiv.prodAssoc _ _ _) *
            (R.carrierPass V ⊗ₖ (1 : Matrix DW DW ℂ))) * (f ⊗ₖ (1 : Matrix DW DW ℂ)) = 0 → f = 0) ∧
    -- (15.liftyb) for the lifts of two objects and their passage through one another
    (∀ (B Z : LO) (x : Cs.X pieceSort),
      PieceYB (PB B) (PB Z) (bundleCross M xfer roots conj keep positive d B Z) x) ∧
    -- the products over `𝒩` of lifts: the passage is the composite of the passages of the factors
    (∀ (B : LO) (U : List LO) (x : Cs.X pieceSort),
      (datumPiecePass (PW (B :: U)) x).submatrix (Equiv.prodAssoc (Fin k × DW) B.L (WL U))
          (tensorSrcSplit (PB B) (PW U)) =
        pieceProdPass (PB B) (PW U) x) ∧
    -- (T0a) for the products over `𝒩` of lifts
    (∀ (U : List LO) (x : Cs.X pieceSort),
      ((datumPiecePass (PW U) x)ᴴ * datumPiecePass (PW U) x =
          afterCarrier (R.carrierPass (PW U).V) (pieceProj M xfer roots conj keep positive d lxfer hpc R x) ∧
        datumPiecePass (PW U) x * (datumPiecePass (PW U) x)ᴴ =
          pieceProj M xfer roots conj keep positive d lxfer hpc R x ⊗ₖ (1 : Matrix (WL U) (WL U) ℂ)) ∧
      ((pieceProj M xfer roots conj keep positive d lxfer hpc R x ⊗ₖ (1 : Matrix (WL U) (WL U) ℂ)) *
          datumPiecePass (PW U) x = datumPiecePass (PW U) x ∧
        datumPiecePass (PW U) x *
          afterCarrier (R.carrierPass (PW U).V) (pieceProj M xfer roots conj keep positive d lxfer hpc R x) =
          datumPiecePass (PW U) x) ∧
      (∀ z : Fin k → ℂ, datumPiecePass (PW U) x *
          ((leftMulR (frobRegAlg R) z ⊗ₖ (1 : Matrix (WL U) (WL U) ℂ)) ⊗ₖ (1 : Matrix DW DW ℂ)) =
        (numLeft M xfer roots conj keep positive d lxfer hpc R z ⊗ₖ (1 : Matrix (WL U) (WL U) ℂ)) *
          datumPiecePass (PW U) x) ∧
      (∀ z : Fin k → ℂ, datumPiecePass (TW U).toPassDatum x *
          afterCarrier (R.carrierPass (TW U).V) (numRight M xfer roots conj keep positive d lxfer hpc R z) =
        afterDoubled M xfer roots conj keep positive d lxfer hpc R (datumRight (TW U) z) *
          datumPiecePass (TW U).toPassDatum x) ∧
      ∀ (U' : List LO) (T : Matrix (WL U') (WL U) ℂ),
        Passed (wordDWPass (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep)
            (positive := positive) (d := d) (hpc := hpc) U)
          (wordDWPass (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep)
            (positive := positive) (d := d) (hpc := hpc) U') T →
        FrobCodeFamily.Carrier.Hom (liftWordCarrier M xfer roots conj keep positive d lxfer hpc U)
          (liftWordCarrier M xfer roots conj keep positive d lxfer hpc U') T →
        datumPiecePass (PW U') x * (((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ T) ⊗ₖ (1 : Matrix DW DW ℂ)) =
          (((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ (1 : Matrix DW DW ℂ)) ⊗ₖ T) * datumPiecePass (PW U) x) ∧
    -- (15.liftyb) for the products over `𝒩` of the lifts of two words and their passage through one another
    (∀ (U V : List LO) (x : Cs.X pieceSort), PieceYB (PW U) (PW V) (wC U V) x) := by
  obtain ⟨h1, h2, h3⟩ := lemma_15_73_full M xfer roots conj keep positive d lxfer hpc R
  refine ⟨h1, h2, h3, fun B Z x => ?_, fun B U x => datumPiecePass_tensor_split (PB B) (PW U) x,
    fun U x => ⟨datumPiecePass_unitary (PW U) x, datumPiecePass_ranges (PW U) x,
      fun z => datumPiecePass_intertwine_left (PW U) x z, fun z => datumPiecePass_intertwine_right (TW U) x z,
      fun U' T hT hV => datumPiecePass_physical (X := PW U) (X' := PW U') T ((passed_iff _ _ _).1 hT)
        (carrierPass_mul_of_hom R hV) x⟩, fun U V x => ?_⟩
  · refine pieceProdPass_yb (PB B) (PB Z) _ ?_
      (carrierPass_mul_of_hom R (bundleCross_jointHom M xfer roots conj keep positive d lxfer hpc B Z)) x
    rw [dwTensorPass_eq_prodPass, dwTensorPass_eq_prodPass]
    exact (passed_iff _ _ _).1 (bundleCross_dwPassed M xfer roots conj keep positive d lxfer hpc B Z)
  · refine pieceProdPass_yb (PW U) (PW V) _ ?_
      (carrierPass_mul_of_hom R (wordCross_jointHom M xfer roots conj keep positive d lxfer hpc U V)) x
    rw [dwTensorPass_eq_prodPass, dwTensorPass_eq_prodPass]
    exact (passed_iff _ _ _).1 (wordCross_dwPassed M xfer roots conj keep positive d lxfer hpc U V)

end SymPlGH.Paper.Section15Steps
