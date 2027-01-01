module

public import SymPlGH.Paper.Section15PiecesT2_1572TransportWordsTp
public import SymPlGH.Paper.Section15PiecesT2_1572TpLiftPass

/-!
# Lemma 15.75 (T2a): the transport through one piece is passed by every lift

For a lift with its passages whose passages through the bundles are maps of carriers and satisfy the Yang–Baxter
relation with its passage through the doubled wire (`LiftDatum`; one bundle, or the product over `𝒩` of the lifts of
a word):

* `LiftDatum`, `LiftDatum.ofBundle`;
* `datum_liftPasses_of_isDatumLiftMap`, `datum_passed_of_liftPasses`: the passage field of a map of the lifts in the
  form of (15.arcpass);
* `datumPsi_liftPasses`: every lift passes `Ψ = R_{X′,Y} (g ⊗ 1) R_{X,Y}^*`;
* `datumTransport_passed`: **the transport through one piece is passed by every lift**;
* `datumTransport_isDatumLiftMap`: **the transport through one piece of a map of the lifts is a map of the lifts**;
* `datum_onePiece_transportRel_isDatumLiftMap`: the rule through one piece has a solution whose right multiplication
  is a map of the lifts.

Paper: Lemma 15.75, the proof, *the transport through one piece* (the passages by the Yang–Baxter relation (15.liftyb),
`g` by hypothesis, the cup and the cap of the piece by (15.cuppass)).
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

set_option quotPrecheck false in
set_option hygiene false in
local notation "Wc" => partCFamily M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "ρD" Z:max => bundlePassB M xfer roots conj keep positive d Z [false, true]

/-- **A lift with its passages, passed by the lifts** (Lemma 15.75, the proof, *the transport through one piece*):
a lift with its passages (`TransportDatum`) whose passages `K_Z = c_{X,Z}^*` of the lifts `Z` through it are maps of
carriers `Z̲ ⊗ X̲ → X̲ ⊗ Z̲` and satisfy the Yang–Baxter relation with its passage through the doubled wire
((15.liftyb)). -/
structure LiftDatum extends TransportDatum M xfer roots conj keep positive d lxfer hpc R where
  crossHom : ∀ Z : LiftObj M xfer roots conj keep positive d hpc,
    SymPlGH.Evaluation.Odd.Codes.FrobCodeFamily.Carrier.Hom ((bc Z).tensor V) (V.tensor (bc Z)) (cross Z)ᴴ
  yb : ∀ Z : LiftObj M xfer roots conj keep positive d hpc,
    successiveCarrierPassage (ρD Z) (cross Z)ᴴ * ((1 : Matrix Z.L Z.L ℂ) ⊗ₖ ρ) =
      (ρ ⊗ₖ (1 : Matrix Z.L Z.L ℂ)) * successiveCarrierPassage (cross Z)ᴴ (ρD Z)

/-- **The lift of one bundle with its passages, passed by the lifts.** -/
def LiftDatum.ofBundle (B : LiftObj M xfer roots conj keep positive d hpc) :
    LiftDatum M xfer roots conj keep positive d lxfer hpc R where
  toTransportDatum := TransportDatum.ofBundle M xfer roots conj keep positive d lxfer hpc R B
  crossHom Z := by
    change SymPlGH.Evaluation.Odd.Codes.FrobCodeFamily.Carrier.Hom ((bc Z).tensor (bc B)) ((bc B).tensor (bc Z))
      (bundleCross M xfer roots conj keep positive d B Z)ᴴ
    rw [← Corner.bundleCross_eq_conjTranspose M xfer roots conj keep positive d Z B lxfer]
    exact bundleCross_jointHom M xfer roots conj keep positive d lxfer hpc Z B
  yb Z := by
    change successiveCarrierPassage (ρD Z) (bundleCross M xfer roots conj keep positive d B Z)ᴴ *
        ((1 : Matrix Z.L Z.L ℂ) ⊗ₖ ρD B) =
      (ρD B ⊗ₖ (1 : Matrix Z.L Z.L ℂ)) * successiveCarrierPassage (bundleCross M xfer roots conj keep positive d B Z)ᴴ (ρD Z)
    rw [← Corner.bundleCross_eq_conjTranspose M xfer roots conj keep positive d Z B lxfer]
    exact strand_yb M xfer roots conj keep positive d lxfer hpc B Z

variable {M xfer roots conj keep positive d lxfer hpc R}

set_option quotPrecheck false in
set_option hygiene false in
local notation "cZ" Z:max => R.carrierPass (bundleJointCarrier lxfer Wc Z)

variable {X X' : LiftDatum M xfer roots conj keep positive d lxfer hpc R}

theorem liftDatum_crossH_unitary (X : LiftDatum M xfer roots conj keep positive d lxfer hpc R)
    (Z : LiftObj M xfer roots conj keep positive d hpc) :
    ((X.cross Z)ᴴ)ᴴ * (X.cross Z)ᴴ = 1 ∧ (X.cross Z)ᴴ * ((X.cross Z)ᴴ)ᴴ = 1 := by
  rw [Matrix.conjTranspose_conjTranspose]
  exact ⟨X.cross_coiso Z, X.cross_iso Z⟩

/-- **A map of the lifts is passed by every lift**, in the form of (15.arcpass): `R_{Z,X′}(1_Z ⊗_𝒩 g) = (g ⊗ 1) R_{Z,X}`. -/
theorem datum_liftPasses_of_isDatumLiftMap {g : Matrix (Fin k × X'.Y) (Fin k × X.Y) ℂ}
    (hg : IsDatumLiftMap X.toTransportDatum X'.toTransportDatum g) (Z : LiftObj M xfer roots conj keep positive d hpc) :
    LiftPasses (cZ Z) (X'.cross Z)ᴴ (X.cross Z)ᴴ g := by
  have h4 := hg.passed Z
  have uB := liftStrandPass_unitary (k := k) _ (X.cross_iso Z) (X.cross_coiso Z)
  have uB' := liftStrandPass_unitary (k := k) _ (X'.cross_iso Z) (X'.cross_coiso Z)
  unfold LiftPasses
  rw [liftStrandPass_conjTranspose', liftStrandPass_conjTranspose']
  set L := liftStrandPass (k := k) (X.cross Z)
  set L' := liftStrandPass (k := k) (X'.cross Z)
  change L' * (g ⊗ₖ (1 : Matrix Z.L Z.L ℂ)) = passOver (cZ Z) g * L at h4
  calc L'ᴴ * passOver (cZ Z) g = L'ᴴ * (passOver (cZ Z) g * L) * Lᴴ := by
        rw [Matrix.mul_assoc, Matrix.mul_assoc, uB.2, Matrix.mul_one]
    _ = (g ⊗ₖ (1 : Matrix Z.L Z.L ℂ)) * Lᴴ := by
        rw [← h4, ← Matrix.mul_assoc, uB'.1, Matrix.one_mul]

/-- **The passage field of a map of the lifts from the form of (15.arcpass).** -/
theorem datum_passed_of_liftPasses {g : Matrix (Fin k × X'.Y) (Fin k × X.Y) ℂ}
    (Z : LiftObj M xfer roots conj keep positive d hpc) (h : LiftPasses (cZ Z) (X'.cross Z)ᴴ (X.cross Z)ᴴ g) :
    datumCross X'.toTransportDatum Z * (g ⊗ₖ (1 : Matrix Z.L Z.L ℂ)) =
      carriedPast M xfer roots conj keep positive d lxfer hpc R (bc Z) g * datumCross X.toTransportDatum Z := by
  have uB := liftStrandPass_unitary (k := k) _ (X.cross_iso Z) (X.cross_coiso Z)
  have uB' := liftStrandPass_unitary (k := k) _ (X'.cross_iso Z) (X'.cross_coiso Z)
  unfold LiftPasses at h
  rw [liftStrandPass_conjTranspose', liftStrandPass_conjTranspose'] at h
  set L := liftStrandPass (k := k) (X.cross Z)
  set L' := liftStrandPass (k := k) (X'.cross Z)
  change L' * (g ⊗ₖ (1 : Matrix Z.L Z.L ℂ)) = passOver (cZ Z) g * L
  calc L' * (g ⊗ₖ (1 : Matrix Z.L Z.L ℂ)) = L' * ((g ⊗ₖ (1 : Matrix Z.L Z.L ℂ)) * Lᴴ) * L := by
        rw [Matrix.mul_assoc, Matrix.mul_assoc, uB.1, Matrix.mul_one]
    _ = passOver (cZ Z) g * L := by
        rw [← h, ← Matrix.mul_assoc, uB'.2, Matrix.one_mul]

variable (X)

/-- **Every lift passes the piece placed after the lift.** -/
theorem datum_afterCarrier_liftPasses (Z : LiftObj M xfer roots conj keep positive d hpc) (x : Cs.X pieceSort) :
    LiftPasses (cZ Z) (successiveCarrierPassage (X.cross Z)ᴴ (ρD Z)) (successiveCarrierPassage (X.cross Z)ᴴ (ρD Z))
      ((afterCarrier (R.carrierPass X.V) (pieceProj M xfer roots conj keep positive d lxfer hpc R x)).submatrix
        (Equiv.prodAssoc (Fin k) X.Y DW).symm (Equiv.prodAssoc (Fin k) X.Y DW).symm) := by
  have hHom := carrierPass_mul_of_hom R (X.crossHom Z)
  rw [carrierPass_tensor, carrierPass_tensor, ← passComp_eq_successive, ← passComp_eq_successive] at hHom
  exact LiftPasses.cons (R.carrierPass_unitary _) (R.carrierPass_unitary _) hHom
    (pieceProj_arcPassLift M xfer roots conj keep positive d lxfer hpc R (κ := Unit) () x Z)

/-- **Every lift passes the passage of the lift through the doubled wire** (the Yang–Baxter relation). -/
theorem datumStrand_liftPasses (Z : LiftObj M xfer roots conj keep positive d hpc) :
    LiftPasses (cZ Z) (successiveCarrierPassage (ρD Z) (X.cross Z)ᴴ) (successiveCarrierPassage (X.cross Z)ᴴ (ρD Z))
      ((liftStrandPass (k := k) X.ρ).submatrix
        (Equiv.prodAssoc (Fin k) DW X.Y).symm (Equiv.prodAssoc (Fin k) X.Y DW).symm) := by
  have e : (liftStrandPass (k := k) X.ρ).submatrix
      (Equiv.prodAssoc (Fin k) DW X.Y).symm (Equiv.prodAssoc (Fin k) X.Y DW).symm =
      (1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ X.ρ := by
    ext ⟨i, t, b⟩ ⟨i', b', t'⟩
    rfl
  rw [e]
  exact LiftPasses.oneKron (R.carrierPass_unitary _).1 (X.yb Z)

/-- **Every lift passes the passage of the lift through a piece.** -/
theorem datumPiecePass_liftPasses (Z : LiftObj M xfer roots conj keep positive d hpc) (x : Cs.X pieceSort) :
    LiftPasses (cZ Z) (successiveCarrierPassage (ρD Z) (X.cross Z)ᴴ) (successiveCarrierPassage (X.cross Z)ᴴ (ρD Z))
      ((datumPiecePass X.toPassDatum x).submatrix
        (Equiv.prodAssoc (Fin k) DW X.Y).symm (Equiv.prodAssoc (Fin k) X.Y DW).symm) := by
  have e : (datumPiecePass X.toPassDatum x).submatrix
      (Equiv.prodAssoc (Fin k) DW X.Y).symm (Equiv.prodAssoc (Fin k) X.Y DW).symm =
      (liftStrandPass (k := k) X.ρ).submatrix
        (Equiv.prodAssoc (Fin k) DW X.Y).symm (Equiv.prodAssoc (Fin k) X.Y DW).symm *
      (afterCarrier (R.carrierPass X.V) (pieceProj M xfer roots conj keep positive d lxfer hpc R x)).submatrix
        (Equiv.prodAssoc (Fin k) X.Y DW).symm (Equiv.prodAssoc (Fin k) X.Y DW).symm := by
    rw [Matrix.submatrix_mul_equiv]
    rfl
  rw [e]
  exact (datumStrand_liftPasses X Z).mul (R.carrierPass_unitary _).2 (datum_afterCarrier_liftPasses X Z x)

theorem datum_strands_unitary (Z : LiftObj M xfer roots conj keep positive d hpc) :
    ((successiveCarrierPassage (ρD Z) (X.cross Z)ᴴ)ᴴ * successiveCarrierPassage (ρD Z) (X.cross Z)ᴴ = 1 ∧
      successiveCarrierPassage (ρD Z) (X.cross Z)ᴴ * (successiveCarrierPassage (ρD Z) (X.cross Z)ᴴ)ᴴ = 1) ∧
    ((successiveCarrierPassage (X.cross Z)ᴴ (ρD Z))ᴴ * successiveCarrierPassage (X.cross Z)ᴴ (ρD Z) = 1 ∧
      successiveCarrierPassage (X.cross Z)ᴴ (ρD Z) * (successiveCarrierPassage (X.cross Z)ᴴ (ρD Z))ᴴ = 1) :=
  ⟨succ_unitary (bundlePassB_unitary M xfer roots conj keep positive d Z [false, true]) (liftDatum_crossH_unitary X Z),
    succ_unitary (liftDatum_crossH_unitary X Z) (bundlePassB_unitary M xfer roots conj keep positive d Z [false, true])⟩

/-- **The strand of a lift passes the cup of the doubled wire beside a lift.** -/
theorem datum_strand_cupPass (Z : LiftObj M xfer roots conj keep positive d hpc) :
    successiveCarrierPassage (ρD Z) (successiveCarrierPassage (ρD Z) (X.cross Z)ᴴ) *
        ((1 : Matrix Z.L Z.L ℂ) ⊗ₖ cupStrand (q := q) X.Y) =
      (cupStrand (q := q) X.Y ⊗ₖ (1 : Matrix Z.L Z.L ℂ)) * (X.cross Z)ᴴ := by
  ext ⟨⟨s₁, s₂, b⟩, z⟩ ⟨z₀, b₀⟩
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, successiveCarrierPassage_apply, Matrix.kroneckerMap_apply,
    Matrix.one_apply, cupStrand, Matrix.of_apply]
  simp only [ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero, ite_and, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, Finset.sum_ite_irrel, Finset.sum_const_zero]
  rw [Finset.sum_eq_single z₀ (fun x _ hx => by simp [hx]) (by simp)]
  simp only [if_true, sum2_ite_comp, Finset.mul_sum]
  rw [actPass_sum3_rot]
  simp only [← mul_assoc]
  simp only [← Finset.sum_mul]
  simp only [strand_cupId M xfer roots conj keep positive d lxfer hpc Z, ite_and, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.sum_ite_irrel, Finset.sum_const_zero]

variable {X}
variable (x : Cs.X pieceSort)

/-- **Every lift passes `Ψ = R_{X′,Y} (g ⊗ 1) R_{X,Y}^*`.** -/
theorem datumPsi_liftPasses {g : Matrix (Fin k × X'.Y) (Fin k × X.Y) ℂ}
    (hg : IsDatumLiftMap X.toTransportDatum X'.toTransportDatum g) (Z : LiftObj M xfer roots conj keep positive d hpc) :
    LiftPasses (cZ Z) (successiveCarrierPassage (ρD Z) (X'.cross Z)ᴴ) (successiveCarrierPassage (ρD Z) (X.cross Z)ᴴ)
      ((datumPsi X.toTransportDatum X'.toTransportDatum x g).submatrix
        (Equiv.prodAssoc (Fin k) DW X'.Y).symm (Equiv.prodAssoc (Fin k) DW X.Y).symm) := by
  have hc := (R.carrierPass_unitary (bc Z)).2
  have h1 := datumPiecePass_liftPasses X' Z x
  have h2 := (datum_liftPasses_of_isDatumLiftMap hg Z).head (ρD Z)
  have h3 := (datumPiecePass_liftPasses X Z x).adjoint (datum_strands_unitary X Z).1 (datum_strands_unitary X Z).2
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
  exact (h1.mul hc h2).mul hc h3

/-- **Every lift passes the closure of `Ψ` by the cup and the cap.** -/
theorem datum_tpCup_liftPasses {g : Matrix (Fin k × X'.Y) (Fin k × X.Y) ℂ}
    (hg : IsDatumLiftMap X.toTransportDatum X'.toTransportDatum g) (Z : LiftObj M xfer roots conj keep positive d hpc) :
    LiftPasses (cZ Z) (X'.cross Z)ᴴ (X.cross Z)ᴴ
      (tpCup (R.carrierPass (V₀)) dwSwap (datumPsi X.toTransportDatum X'.toTransportDatum x g)) := by
  have hc := (R.carrierPass_unitary (bc Z)).2
  have hP := (datumPsi_liftPasses x hg Z).cons
    (R.carrierPass_unitary (V₀)) (R.carrierPass_unitary (bc Z))
    (passComp_bundle_hom M xfer roots conj keep positive d lxfer hpc Wc R Z)
  have hcup : ∀ Xd : LiftDatum M xfer roots conj keep positive d lxfer hpc R,
      LiftPasses (cZ Z) (successiveCarrierPassage (ρD Z) (successiveCarrierPassage (ρD Z) (Xd.cross Z)ᴴ))
        (Xd.cross Z)ᴴ
        ((cupBesideNum (k := k) dwSwap Xd.Y).submatrix (Equiv.prodAssoc (Fin k) DW (DW × Xd.Y)).symm id) := by
    intro Xd
    have e : (cupBesideNum (k := k) dwSwap Xd.Y).submatrix (Equiv.prodAssoc (Fin k) DW (DW × Xd.Y)).symm id =
        (1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ cupStrand (q := q) Xd.Y := by
      ext ⟨i, s₁, s₂, b⟩ ⟨i', b'⟩
      simp only [Matrix.submatrix_apply, Equiv.prodAssoc_symm_apply, id, cupBesideNum, cupStrand, Matrix.of_apply,
        Matrix.kroneckerMap_apply, Matrix.one_apply]
      by_cases h1 : i = i' <;> by_cases h2 : b = b' <;> by_cases h3 : s₁ = dwSwap s₂ <;> simp [h1, h2, h3]
    rw [e]
    exact LiftPasses.oneKron (R.carrierPass_unitary _).1 (datum_strand_cupPass Xd Z)
  have hcap := (hcup X').adjoint
    (succ_unitary (bundlePassB_unitary M xfer roots conj keep positive d Z [false, true])
      (succ_unitary (bundlePassB_unitary M xfer roots conj keep positive d Z [false, true])
        (liftDatum_crossH_unitary X' Z)))
    (liftDatum_crossH_unitary X' Z)
  have e : tpCup (R.carrierPass (V₀)) dwSwap (datumPsi X.toTransportDatum X'.toTransportDatum x g) =
      ((cupBesideNum (k := k) dwSwap X'.Y).submatrix (Equiv.prodAssoc (Fin k) DW (DW × X'.Y)).symm id)ᴴ *
        (passOver (R.carrierPass (V₀)) ((datumPsi X.toTransportDatum X'.toTransportDatum x g).submatrix
          (Equiv.prodAssoc _ _ _).symm (Equiv.prodAssoc _ _ _).symm)).submatrix
          (Equiv.prodAssoc (Fin k) DW (DW × X'.Y)).symm (Equiv.prodAssoc (Fin k) DW (DW × X.Y)).symm *
        ((cupBesideNum (k := k) dwSwap X.Y).submatrix (Equiv.prodAssoc (Fin k) DW (DW × X.Y)).symm id) := by
    rw [Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv]
    rfl
  rw [e]
  exact (hcap.mul hc hP).mul hc (hcup X)

/-- **The transport through one piece is passed by every lift** (Lemma 15.75, the proof: the passages `R_{X,Y}`,
`R_{X′,Y}` by the Yang–Baxter relation, `g` by hypothesis, and the cup and the cap of the piece). -/
theorem datumTransport_passed {g : Matrix (Fin k × X'.Y) (Fin k × X.Y) ℂ}
    (hg : IsDatumLiftMap X.toTransportDatum X'.toTransportDatum g) (Z : LiftObj M xfer roots conj keep positive d hpc) :
    datumCross X'.toTransportDatum Z *
        (datumTransport X.toTransportDatum X'.toTransportDatum x g ⊗ₖ (1 : Matrix Z.L Z.L ℂ)) =
      carriedPast M xfer roots conj keep positive d lxfer hpc R (bc Z)
          (datumTransport X.toTransportDatum X'.toTransportDatum x g) * datumCross X.toTransportDatum Z := by
  have e : datumTransport X.toTransportDatum X'.toTransportDatum x g =
      tpCup (R.carrierPass (V₀)) dwSwap (datumPsi X.toTransportDatum X'.toTransportDatum x g) :=
    (tpCup_eq_closeLeftBeside _ (R.carrierPass_unitary (V₀)).1 dwSwap dwSwap_involutive
      (doubledPass_cupPass M xfer roots conj keep positive d lxfer hpc R) _).symm
  rw [e]
  exact datum_passed_of_liftPasses Z (datum_tpCup_liftPasses x hg Z)

/-- **The transport through one piece of a map of the lifts is a map of the lifts** (Lemma 15.75, the proof, *the
transport through one piece*: it commutes with the two actions and with the passages of every lift). -/
theorem datumTransport_isDatumLiftMap {g : Matrix (Fin k × X'.Y) (Fin k × X.Y) ℂ}
    (hg : IsDatumLiftMap X.toTransportDatum X'.toTransportDatum g) :
    IsDatumLiftMap X.toTransportDatum X'.toTransportDatum (datumTransport X.toTransportDatum X'.toTransportDatum x g) :=
  ⟨datumTransport_leftLinear x g hg.left, datumTransport_rightLinear x g hg.right, datumTransport_passed x hg⟩

/-- Multiples of maps of the lifts are maps of the lifts. -/
theorem IsDatumLiftMap.smul {Y₁ Y₂ : TransportDatum M xfer roots conj keep positive d lxfer hpc R}
    {g : Matrix (Fin k × Y₂.Y) (Fin k × Y₁.Y) ℂ} (hg : IsDatumLiftMap Y₁ Y₂ g) (a : ℂ) :
    IsDatumLiftMap Y₁ Y₂ (a • g) := by
  refine ⟨fun z => ?_, fun z => ?_, fun Z => ?_⟩
  · rw [Matrix.smul_mul, Matrix.mul_smul, hg.left]
  · rw [Matrix.smul_mul, Matrix.mul_smul, hg.right]
  · have e1 : (a • g) ⊗ₖ (1 : Matrix Z.L Z.L ℂ) = a • (g ⊗ₖ (1 : Matrix Z.L Z.L ℂ)) := Matrix.smul_kronecker _ _ _
    have e2 : carriedPast M xfer roots conj keep positive d lxfer hpc R (bc Z) (a • g) =
        a • carriedPast M xfer roots conj keep positive d lxfer hpc R (bc Z) g := by
      unfold carriedPast
      rw [Matrix.kronecker_smul]
      ext p r
      simp only [Matrix.mul_apply, Matrix.submatrix_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum,
        Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    rw [e1, e2, Matrix.mul_smul, hg.passed, Matrix.smul_mul]

/-- **The rule through one piece has a solution whose right multiplication is a map of the lifts** (Lemma 15.75
(T2a), the proof, *the transport through one piece*), for lifts with their passages, passed by the lifts. -/
theorem datum_onePiece_transportRel_isDatumLiftMap {g : Matrix (Fin k × X'.Y) (Fin k × X.Y) ℂ}
    (hg : IsDatumLiftMap X.toTransportDatum X'.toTransportDatum g)
    {e e' : Fin k → ℂ} (he : IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R e)
    (he' : IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R e')
    (he'sp : regAlgProd (frobRegAlg R) e' (rightEndProj M xfer roots conj keep positive d lxfer hpc R
      (pieceProj M xfer roots conj keep positive d lxfer hpc R x)) = e')
    (hee : leftCut M xfer roots conj keep positive d lxfer hpc R e (pieceProj M xfer roots conj keep positive d lxfer hpc R x) =
      rightCut M xfer roots conj keep positive d lxfer hpc R e' (pieceProj M xfer roots conj keep positive d lxfer hpc R x))
    (hon : ∀ T ∈ cutPieceAlgebra M xfer roots conj keep positive d lxfer hpc R e
        (pieceProj M xfer roots conj keep positive d lxfer hpc R x),
      ∃ a, pieceChartN M xfer roots conj keep positive d lxfer hpc R e
        (pieceProj M xfer roots conj keep positive d lxfer hpc R x) a = T)
    {dd : ℂ} (hdd : dd ≠ 0)
    (hL : SymPlGH.Evaluation.Odd.Codes.ptrL (R.carrierPass (V₀) *
        pieceProj M xfer roots conj keep positive d lxfer hpc R x * (R.carrierPass (V₀))ᴴ) =
      dd • leftMulR (frobRegAlg R) (rightEndProj M xfer roots conj keep positive d lxfer hpc R
        (pieceProj M xfer roots conj keep positive d lxfer hpc R x))) :
    ∃ n : X'.Y → X.Y → (Fin k → ℂ),
      TransportRel (rightActLin M xfer roots conj keep positive d lxfer hpc R)
        (leftCut M xfer roots conj keep positive d lxfer hpc R e (pieceProj M xfer roots conj keep positive d lxfer hpc R x))
        (datumCutPass X.toTransportDatum x e) (datumCutPass X'.toTransportDatum x e)
        (g ⊗ₖ (1 : Matrix DW DW ℂ)) n ∧
      rightMulMat (frobRegAlg R) n = dd⁻¹ • datumTransport X.toTransportDatum X'.toTransportDatum x g ∧
      IsDatumLiftMap X.toTransportDatum X'.toTransportDatum (rightMulMat (frobRegAlg R) n) := by
  obtain ⟨n, hn, hT⟩ := datum_onePiece_transportRel x g hg he he' he'sp hee hon hdd hL
  exact ⟨n, hn, hT, hT ▸ (datumTransport_isDatumLiftMap x hg).smul _⟩

end SymPlGH.Paper.Section15Steps
