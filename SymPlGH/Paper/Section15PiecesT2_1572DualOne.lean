module

public import SymPlGH.Paper.Section15PiecesT2_1572Along
public import SymPlGH.Paper.Section15Lemma1572ClauseFive

/-!
# Lemma 15.75 (T2b) through one piece: the transport as an injective linear map of the calculus

At the family of Lemma 15.67(a), for a piece `Y = G_x` and cuts `e`, `ẽ` with `eG = Gẽ`:

* `calcAt B B' e`: **the maps of the calculus at `e`** from `X^♮` to `X′^♮`, the combinations of the cuts
  `(L_e ⊗ 1) g` of the maps `g` of the lifts;
* `OneRel`: the rule through one piece, `R_{X′,Y}(h ⊗ 1) = (1_Y ⊗_𝒩 h′) R_{X,Y}` on `e X^♮ ⊗_𝒩 Y`, linear in the pair;
* `oneRel_fst_zero`, `oneRel_snd_zero`: **the rule is faithful on both sides** (Lemma 15.73 (T0b)): `h = 0` forces
  `h′ = 0` at the cut `ẽ`, and `h′ = 0` forces `h = 0` at the cut `e`;
* `tpGraph`, `tpOne`: **the transport through one piece** as a linear map from `calcAt e` to `calcAt ẽ`, from the
  transport of every map of the lifts (Lemma 15.75 (T2a), its transport a map of the lifts); `tpOne_rel`,
  `tpOne_injective`.

Paper: Lemma 15.75 (T2a), (T2b); the proof, *properties* (v); Lemma 15.73 (T0b).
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
  SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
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
  {pc : (shoreFamily M).Tup bundleSort → ℂ} (hpc : IsPlace M bundleSort pc) (hper : 2 < period)

set_option quotPrecheck false in
set_option hygiene false in
local notation "Fp" => jointFamily lxfer (partCFamily M xfer roots conj keep positive d hpc)

set_option quotPrecheck false in
set_option hygiene false in
local notation "DW" => strType q [false, true]

variable {Cs : (Fp).Coords} {k : ℕ} (R : Cs.FrameResolution k)

/-! ### The maps of the calculus at a cut -/

/-- **The maps of the calculus at the cut `e`** from `X^♮` to `X′^♮` (Lemma 15.75 (T2b)): the combinations of the
cuts `(L_e ⊗ 1) g` of the maps `g` of the lifts. -/
def calcAt (B B' : LiftObj M xfer roots conj keep positive d hpc) (e : Fin k → ℂ) :
    Submodule ℂ (Matrix (Fin k × B'.L) (Fin k × B.L) ℂ) :=
  Submodule.span ℂ {h | ∃ g : Matrix (Fin k × B'.L) (Fin k × B.L) ℂ,
    IsLiftMap M xfer roots conj keep positive d lxfer hpc hper R g ∧
      h = liftLeft M xfer roots conj keep positive d lxfer hpc R B' e * g}

theorem liftLeft_mul_liftLeft (B : LiftObj M xfer roots conj keep positive d hpc) (z w : Fin k → ℂ) :
    liftLeft M xfer roots conj keep positive d lxfer hpc R B z * liftLeft M xfer roots conj keep positive d lxfer hpc R B w =
      liftLeft M xfer roots conj keep positive d lxfer hpc R B (regAlgProd (frobRegAlg R) z w) := by
  unfold liftLeft
  rw [kronOne_mul_kronOne, leftMulR_regAlgProd _ (frobRegAlg_assoc R)]

theorem liftLeft_comm_of_central (B : LiftObj M xfer roots conj keep positive d hpc) {e : Fin k → ℂ}
    (he : RegAlgCentral (frobRegAlg R) e) (z : Fin k → ℂ) :
    liftLeft M xfer roots conj keep positive d lxfer hpc R B e * liftLeft M xfer roots conj keep positive d lxfer hpc R B z =
      liftLeft M xfer roots conj keep positive d lxfer hpc R B z * liftLeft M xfer roots conj keep positive d lxfer hpc R B e := by
  unfold liftLeft
  rw [kronOne_mul_kronOne, kronOne_mul_kronOne,
    leftMulR_comm_of_central (frobRegAlg_assoc R) (frobRegAlg_mul_unit R) (frobRegAlg_leftMulR_adj R) he]

theorem liftLeft_comm_liftRight (B : LiftObj M xfer roots conj keep positive d hpc) (z w : Fin k → ℂ) :
    liftLeft M xfer roots conj keep positive d lxfer hpc R B z * liftRight M xfer roots conj keep positive d lxfer hpc R B w =
      liftRight M xfer roots conj keep positive d lxfer hpc R B w * liftLeft M xfer roots conj keep positive d lxfer hpc R B z :=
  leftMul_comm_numberedRightAct M xfer roots conj keep positive d lxfer hpc R _ z w

/-- **The laws of a map of the calculus at a cut**: it commutes with the two actions of `𝒩` and is cut by `e`. -/
theorem calcAt_laws {B B' : LiftObj M xfer roots conj keep positive d hpc} {e : Fin k → ℂ}
    (he : IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R e)
    {h : Matrix (Fin k × B'.L) (Fin k × B.L) ℂ}
    (hh : h ∈ calcAt M xfer roots conj keep positive d lxfer hpc hper R B B' e) :
    (∀ z, h * liftLeft M xfer roots conj keep positive d lxfer hpc R B z =
      liftLeft M xfer roots conj keep positive d lxfer hpc R B' z * h) ∧
    (∀ z, h * liftRight M xfer roots conj keep positive d lxfer hpc R B z =
      liftRight M xfer roots conj keep positive d lxfer hpc R B' z * h) ∧
    liftLeft M xfer roots conj keep positive d lxfer hpc R B' e * h = h := by
  induction hh using Submodule.span_induction with
  | mem h hm =>
    obtain ⟨g, hg, rfl⟩ := hm
    refine ⟨fun z => ?_, fun z => ?_, ?_⟩
    · rw [Matrix.mul_assoc, hg.2.1 z, ← Matrix.mul_assoc, liftLeft_comm_of_central M xfer roots conj keep positive d lxfer hpc R
        B' he.1 z, Matrix.mul_assoc]
    · rw [Matrix.mul_assoc, hg.2.2.1 z, ← Matrix.mul_assoc, liftLeft_comm_liftRight, Matrix.mul_assoc]
    · rw [← Matrix.mul_assoc, liftLeft_mul_liftLeft, he.2.1]
  | zero => exact ⟨fun z => by simp, fun z => by simp, by simp⟩
  | add a b _ _ ha hb =>
    refine ⟨fun z => ?_, fun z => ?_, ?_⟩
    · rw [Matrix.add_mul, Matrix.mul_add, ha.1 z, hb.1 z]
    · rw [Matrix.add_mul, Matrix.mul_add, ha.2.1 z, hb.2.1 z]
    · rw [Matrix.mul_add, ha.2.2, hb.2.2]
  | smul c a _ ha =>
    refine ⟨fun z => ?_, fun z => ?_, ?_⟩
    · rw [Matrix.smul_mul, Matrix.mul_smul, ha.1 z]
    · rw [Matrix.smul_mul, Matrix.mul_smul, ha.2.1 z]
    · rw [Matrix.mul_smul, ha.2.2]

/-- A map of the calculus at `e` is cut by `e` on both sides. -/
theorem calcAt_mul_cut {B B' : LiftObj M xfer roots conj keep positive d hpc} {e : Fin k → ℂ}
    (he : IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R e)
    {h : Matrix (Fin k × B'.L) (Fin k × B.L) ℂ}
    (hh : h ∈ calcAt M xfer roots conj keep positive d lxfer hpc hper R B B' e) :
    h * liftLeft M xfer roots conj keep positive d lxfer hpc R B e = h := by
  have hl := calcAt_laws M xfer roots conj keep positive d lxfer hpc hper R he hh
  rw [hl.1 e, hl.2.2]

/-! ### The rule through one piece, read on the maps of the calculus -/

/-- **The rule through one piece** (Lemma 15.75 (T2a)): `R_{X′,Y}(h ⊗ 1) = (1_Y ⊗_𝒩 h′) R_{X,Y}` on
`e X^♮ ⊗_𝒩 Y`, for a map `h` at `e` and its transport `h′`. -/
def OneRel (x : Cs.X pieceSort) (B B' : LiftObj M xfer roots conj keep positive d hpc) (e : Fin k → ℂ)
    (h h' : Matrix (Fin k × B'.L) (Fin k × B.L) ℂ) : Prop :=
  piecePass M xfer roots conj keep positive d lxfer hpc R B' x * (h ⊗ₖ (1 : Matrix DW DW ℂ)) *
      ((leftMulR (frobRegAlg R) e ⊗ₖ (1 : Matrix B.L B.L ℂ)) ⊗ₖ (1 : Matrix DW DW ℂ)) =
    carriedPast M xfer roots conj keep positive d lxfer hpc R (doubledCarrier M xfer roots conj keep positive d lxfer hpc) h' *
      piecePass M xfer roots conj keep positive d lxfer hpc R B x *
      ((leftMulR (frobRegAlg R) e ⊗ₖ (1 : Matrix B.L B.L ℂ)) ⊗ₖ (1 : Matrix DW DW ℂ))

theorem carriedPast_smul {Y T T' : Type} [Fintype Y] [DecidableEq Y] [Fintype T] [DecidableEq T] [Fintype T']
    [DecidableEq T'] (V : (Fp).Carrier Y) (c : ℂ) (f : Matrix (Fin k × T') (Fin k × T) ℂ) :
    carriedPast M xfer roots conj keep positive d lxfer hpc R V (c • f) =
      c • carriedPast M xfer roots conj keep positive d lxfer hpc R V f := by
  have hs : ((1 : Matrix Y Y ℂ) ⊗ₖ (c • f)).submatrix (Equiv.prodAssoc _ _ _) (Equiv.prodAssoc _ _ _) =
      c • ((1 : Matrix Y Y ℂ) ⊗ₖ f).submatrix (Equiv.prodAssoc _ _ _) (Equiv.prodAssoc _ _ _) := by
    ext i j
    simp only [Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  unfold carriedPast
  rw [hs, Matrix.mul_smul, Matrix.smul_mul]

theorem oneRel_zero (x : Cs.X pieceSort) (B B' : LiftObj M xfer roots conj keep positive d hpc) (e : Fin k → ℂ) :
    OneRel M xfer roots conj keep positive d lxfer hpc R x B B' e 0 0 := by
  unfold OneRel
  rw [Matrix.zero_kronecker, Matrix.mul_zero, Matrix.zero_mul, carriedPast_zero, Matrix.zero_mul, Matrix.zero_mul]

theorem oneRel_add {x : Cs.X pieceSort} {B B' : LiftObj M xfer roots conj keep positive d hpc} {e : Fin k → ℂ}
    {h₁ h₁' h₂ h₂' : Matrix (Fin k × B'.L) (Fin k × B.L) ℂ}
    (h1 : OneRel M xfer roots conj keep positive d lxfer hpc R x B B' e h₁ h₁')
    (h2 : OneRel M xfer roots conj keep positive d lxfer hpc R x B B' e h₂ h₂') :
    OneRel M xfer roots conj keep positive d lxfer hpc R x B B' e (h₁ + h₂) (h₁' + h₂') := by
  unfold OneRel at *
  rw [Matrix.add_kronecker, Matrix.mul_add, Matrix.add_mul, h1, h2, carriedPast_add, Matrix.add_mul, Matrix.add_mul]

theorem oneRel_smul {x : Cs.X pieceSort} {B B' : LiftObj M xfer roots conj keep positive d hpc} {e : Fin k → ℂ}
    (c : ℂ) {h h' : Matrix (Fin k × B'.L) (Fin k × B.L) ℂ}
    (h1 : OneRel M xfer roots conj keep positive d lxfer hpc R x B B' e h h') :
    OneRel M xfer roots conj keep positive d lxfer hpc R x B B' e (c • h) (c • h') := by
  unfold OneRel at *
  rw [Matrix.smul_kronecker, Matrix.mul_smul, Matrix.smul_mul, h1, carriedPast_smul, Matrix.smul_mul,
    Matrix.smul_mul]

/-! ### The cut piece and the passage -/

section Cut

variable (x : Cs.X pieceSort) {e e' : Fin k → ℂ}

set_option quotPrecheck false in
set_option hygiene false in
local notation "GG" => pieceProj M xfer roots conj keep positive d lxfer hpc R x

set_option quotPrecheck false in
set_option hygiene false in
local notation "NR" => numRight M xfer roots conj keep positive d lxfer hpc R

/-- **The passage through a piece after the cut `e`** lands in the piece cut by `ẽ` on the right:
`R_{X,Y}(e ⊗ 1) = (G ⊗ 1)(ρ(ẽ) ⊗ 1) R_{X,Y}` when `eG = Gẽ`. -/
theorem piecePass_mul_cut (B : LiftObj M xfer roots conj keep positive d hpc)
    (hcut : leftCut M xfer roots conj keep positive d lxfer hpc R e GG = rightCut M xfer roots conj keep positive d lxfer hpc R e' GG) :
    piecePass M xfer roots conj keep positive d lxfer hpc R B x *
        ((leftMulR (frobRegAlg R) e ⊗ₖ (1 : Matrix B.L B.L ℂ)) ⊗ₖ (1 : Matrix DW DW ℂ)) =
      (GG ⊗ₖ (1 : Matrix B.L B.L ℂ)) * ((NR e' ⊗ₖ (1 : Matrix B.L B.L ℂ)) *
        piecePass M xfer roots conj keep positive d lxfer hpc R B x) := by
  have i1 := piecePass_intertwine_left M xfer roots conj keep positive d lxfer hpc R B x e
  have r1 := (piecePass_ranges M xfer roots conj keep positive d lxfer hpc R B x).1
  unfold pieceLiftProj at r1
  change piecePass M xfer roots conj keep positive d lxfer hpc R B x *
      liftLeftAct M xfer roots conj keep positive d lxfer hpc R B e = _
  rw [i1]
  conv_lhs => rw [← r1, ← Matrix.mul_assoc, kronOne_mul_kronOne]
  have hc : numLeft M xfer roots conj keep positive d lxfer hpc R e * GG = GG * NR e' := hcut
  rw [hc, ← kronOne_mul_kronOne, Matrix.mul_assoc]

/-- The right action of `ẽ` as `1_Y ⊗_𝒩 (L_ẽ ⊗ 1)`, `ẽ` central. -/
theorem numRight_kron_eq_carriedPast (B : LiftObj M xfer roots conj keep positive d hpc)
    (he' : RegAlgCentral (frobRegAlg R) e') :
    NR e' ⊗ₖ (1 : Matrix B.L B.L ℂ) =
      carriedPast M xfer roots conj keep positive d lxfer hpc R (doubledCarrier M xfer roots conj keep positive d lxfer hpc)
        (leftMulR (frobRegAlg R) e' ⊗ₖ (1 : Matrix B.L B.L ℂ)) := by
  rw [he', carriedPast_rightMulR_kron]
  rfl

end Cut

/-! ### The adjoint of the right action on a lift -/

theorem liftRight_conjTranspose (B : LiftObj M xfer roots conj keep positive d hpc) (z : Fin k → ℂ) :
    (liftRight M xfer roots conj keep positive d lxfer hpc R B z)ᴴ =
      liftRight M xfer roots conj keep positive d lxfer hpc R B (rightStar (frobRegAlg R) z) := by
  have hF : ∀ a b c d, ∑ t, star ((frobRegAlg R).mul t (a, b)) * (frobRegAlg R).mul t (c, d) =
      ∑ q, (frobRegAlg R).mul a (c, q) * star ((frobRegAlg R).mul d (q, b)) :=
    frobMatrix_entry (Cs.compMul R.ι) R.frobenius.frobenius
  have hR := rightMulR_conjTranspose_star (frobRegAlg R) hF (frobRegAlg_mul_unit R) z
  unfold liftRight
  rw [numberedRightAct_eq_carrierConj R, numberedRightAct_eq_carrierConj R, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_kronecker,
    Matrix.conjTranspose_one, hR, Matrix.mul_assoc]
  rfl

/-- **The adjoint of a map of right modules of the lifts is a map of right modules.** -/
theorem rightLinear_conjTranspose {B B' : LiftObj M xfer roots conj keep positive d hpc}
    (h : Matrix (Fin k × B'.L) (Fin k × B.L) ℂ)
    (hh : ∀ z, h * liftRight M xfer roots conj keep positive d lxfer hpc R B z =
      liftRight M xfer roots conj keep positive d lxfer hpc R B' z * h) (z : Fin k → ℂ) :
    hᴴ * liftRight M xfer roots conj keep positive d lxfer hpc R B' z =
      liftRight M xfer roots conj keep positive d lxfer hpc R B z * hᴴ := by
  have e1 : ∀ Bx : LiftObj M xfer roots conj keep positive d hpc,
      liftRight M xfer roots conj keep positive d lxfer hpc R Bx z =
        (liftRight M xfer roots conj keep positive d lxfer hpc R Bx (rightStar (frobRegAlg R) z))ᴴ := by
    intro Bx
    rw [← liftRight_conjTranspose, Matrix.conjTranspose_conjTranspose]
  rw [e1 B', e1 B, ← Matrix.conjTranspose_mul, ← hh, Matrix.conjTranspose_mul]

/-! ### The rule is faithful on both sides -/

section Faithful

variable (x : Cs.X pieceSort) {B B' : LiftObj M xfer roots conj keep positive d hpc}

set_option quotPrecheck false in
set_option hygiene false in
local notation "GG" => pieceProj M xfer roots conj keep positive d lxfer hpc R x

/-- **The transport of zero vanishes at the cut reached** (Lemma 15.73 (T0b), tensoring with `Yẽ` faithful): if
`(1_Y ⊗_𝒩 h′) R_{X,Y}` vanishes on `e X^♮ ⊗_𝒩 Y`, for a map `h′` of the calculus at `ẽ`, then `h′ = 0`. -/
theorem oneRel_fst_zero {e e' : Fin k → ℂ}
    (he' : IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R e')
    (he'sp : regAlgProd (frobRegAlg R) e' (rightEndProj M xfer roots conj keep positive d lxfer hpc R GG) = e')
    (hcut : leftCut M xfer roots conj keep positive d lxfer hpc R e GG = rightCut M xfer roots conj keep positive d lxfer hpc R e' GG)
    {h' : Matrix (Fin k × B'.L) (Fin k × B.L) ℂ}
    (hh' : h' ∈ calcAt M xfer roots conj keep positive d lxfer hpc hper R B B' e')
    (h0 : OneRel M xfer roots conj keep positive d lxfer hpc R x B B' e 0 h') : h' = 0 := by
  set P := piecePass M xfer roots conj keep positive d lxfer hpc R B x
  have hlaw := calcAt_laws M xfer roots conj keep positive d lxfer hpc hper R he' hh'
  have hl : ∀ z, h' * (leftMulR (frobRegAlg R) z ⊗ₖ (1 : Matrix B.L B.L ℂ)) =
      (leftMulR (frobRegAlg R) z ⊗ₖ (1 : Matrix B'.L B'.L ℂ)) * h' := hlaw.1
  have hGr : ∀ w, GG * SymPlGH.Paper.numberedRightAct (frobRegAlg R)
      (frobRefPass R (doubledCarrier M xfer roots conj keep positive d lxfer hpc)) w =
      SymPlGH.Paper.numberedRightAct (frobRegAlg R)
        (frobRefPass R (doubledCarrier M xfer roots conj keep positive d lxfer hpc)) w * GG := fun w =>
    pieceProj_numRight_comm M xfer roots conj keep positive d lxfer hpc R x w
  have hGi : GG * GG = GG := pieceProj_idem M xfer roots conj keep positive d lxfer hpc R x
  -- `(G ⊗ 1)(1 ⊗_𝒩 h′) R = 0`
  have hY : (GG ⊗ₖ (1 : Matrix B'.L B'.L ℂ)) * carriedPast M xfer roots conj keep positive d lxfer hpc R (doubledCarrier M xfer roots conj keep positive d lxfer hpc) h' * P = 0 := by
    have t : carriedPast M xfer roots conj keep positive d lxfer hpc R (doubledCarrier M xfer roots conj keep positive d lxfer hpc) h' * P * ((leftMulR (frobRegAlg R) e ⊗ₖ (1 : Matrix B.L B.L ℂ)) ⊗ₖ (1 : Matrix DW DW ℂ)) = 0 := by
      have := h0
      unfold OneRel at this
      rw [Matrix.zero_kronecker, Matrix.mul_zero, Matrix.zero_mul] at this
      exact this.symm
    rw [Matrix.mul_assoc, piecePass_mul_cut M xfer roots conj keep positive d lxfer hpc R x B hcut,
      numRight_kron_eq_carriedPast M xfer roots conj keep positive d lxfer hpc R B he'.1, ← Matrix.mul_assoc,
      ← kron_mul_carriedPast M xfer roots conj keep positive d lxfer hpc R _ _ GG hGr h' hl, Matrix.mul_assoc,
      ← Matrix.mul_assoc (carriedPast M xfer roots conj keep positive d lxfer hpc R (doubledCarrier M xfer roots conj keep positive d lxfer hpc) h'), ← carriedPast_mul] at t
    have hc : h' * (leftMulR (frobRegAlg R) e' ⊗ₖ (1 : Matrix B.L B.L ℂ)) = h' :=
      calcAt_mul_cut M xfer roots conj keep positive d lxfer hpc hper R he' hh'
    rw [hc] at t
    simpa only [Matrix.mul_assoc] using t
  have hU : P * Pᴴ = GG ⊗ₖ (1 : Matrix B.L B.L ℂ) :=
    (piecePass_unitary M xfer roots conj keep positive d lxfer hpc R B x).2
  have hZ : (GG ⊗ₖ (1 : Matrix B'.L B'.L ℂ)) * carriedPast M xfer roots conj keep positive d lxfer hpc R (doubledCarrier M xfer roots conj keep positive d lxfer hpc) h' = 0 := by
    have t := congrArg (· * Pᴴ) hY
    simp only [Matrix.zero_mul] at t
    rw [Matrix.mul_assoc, hU, Matrix.mul_assoc, ← kron_mul_carriedPast M xfer roots conj keep positive d lxfer hpc R _ _ GG hGr h' hl,
      ← Matrix.mul_assoc, kronOne_mul_kronOne, hGi] at t
    exact t
  have hhH : ∀ z, (h' * h'ᴴ) * (leftMulR (frobRegAlg R) z ⊗ₖ (1 : Matrix B'.L B'.L ℂ)) =
      (leftMulR (frobRegAlg R) z ⊗ₖ (1 : Matrix B'.L B'.L ℂ)) * (h' * h'ᴴ) := by
    intro z
    rw [Matrix.mul_assoc, leftLinear_conjTranspose M xfer roots conj keep positive d lxfer hpc R h' hl z,
      ← Matrix.mul_assoc, hl, Matrix.mul_assoc]
  have hZ2 : (GG ⊗ₖ (1 : Matrix B'.L B'.L ℂ)) * carriedPast M xfer roots conj keep positive d lxfer hpc R (doubledCarrier M xfer roots conj keep positive d lxfer hpc) (h' * h'ᴴ) = 0 := by
    rw [carriedPast_mul, ← Matrix.mul_assoc, hZ, Matrix.zero_mul]
  have hF := pieceTensor_faithful_of (R := R) GG
    (fun z => pieceProj_numRight_comm M xfer roots conj keep positive d lxfer hpc R x z)
    (rightEndProj_spec M xfer roots conj keep positive d lxfer hpc R GG) (h' * h'ᴴ) hhH hZ2
  set Sm := leftMulR (frobRegAlg R) (rightEndProj M xfer roots conj keep positive d lxfer hpc R GG) ⊗ₖ
    (1 : Matrix B'.L B'.L ℂ)
  have hX : Sm * h' = 0 := by
    have hz : (Sm * h')ᴴᴴ * (Sm * h')ᴴ = 0 := by
      rw [Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc h',
        ← Matrix.mul_assoc Sm, hF, Matrix.zero_mul]
    exact Matrix.conjTranspose_eq_zero.mp (Matrix.conjTranspose_mul_self_eq_zero.mp hz)
  have hs : leftMulR (frobRegAlg R) e' ⊗ₖ (1 : Matrix B'.L B'.L ℂ) =
      (leftMulR (frobRegAlg R) e' ⊗ₖ (1 : Matrix B'.L B'.L ℂ)) * Sm := by
    rw [kronOne_mul_kronOne, ← leftMulR_regAlgProd _ (frobRegAlg_assoc R), he'sp]
  have hh2 : (leftMulR (frobRegAlg R) e' ⊗ₖ (1 : Matrix B'.L B'.L ℂ)) * h' = h' := hlaw.2.2
  rw [← hh2, hs, Matrix.mul_assoc, hX, Matrix.mul_zero]

/-- **A map whose transport vanishes vanishes** (Lemma 15.73 (T0b), tensoring with `eY` faithful): if
`R_{X′,Y}(h ⊗ 1)` vanishes on `e X^♮ ⊗_𝒩 Y`, for a map `h` of the calculus at a cut `e ≤ sp′` of `𝒞`, then
`h = 0`. -/
theorem oneRel_snd_zero {O : OuterOpening (shoreFamily M)} {e : Fin k → ℂ}
    (he : IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R e)
    (hC : InNumberedC M xfer roots conj keep positive d lxfer (partCFamily M xfer roots conj keep positive d hpc) R O e)
    (hle : regAlgProd (frobRegAlg R) e (leftEndProj M xfer roots conj keep positive d lxfer hpc R GG) = e)
    {h : Matrix (Fin k × B'.L) (Fin k × B.L) ℂ}
    (hh : h ∈ calcAt M xfer roots conj keep positive d lxfer hpc hper R B B' e)
    (h0 : OneRel M xfer roots conj keep positive d lxfer hpc R x B B' e h 0) : h = 0 := by
  have hlaw := calcAt_laws M xfer roots conj keep positive d lxfer hpc hper R he hh
  have hcut : h * (leftMulR (frobRegAlg R) e ⊗ₖ (1 : Matrix B.L B.L ℂ)) = h :=
    calcAt_mul_cut M xfer roots conj keep positive d lxfer hpc hper R he hh
  have hGl : ∀ z, GG * numLeft M xfer roots conj keep positive d lxfer hpc R z =
      numLeft M xfer roots conj keep positive d lxfer hpc R z * GG := fun z =>
    (numLeft_pieceProj_comm M xfer roots conj keep positive d lxfer hpc R x z).symm
  -- `R_{X′,Y}(h ⊗ 1) = 0`
  have hP0 : piecePass M xfer roots conj keep positive d lxfer hpc R B' x * (h ⊗ₖ (1 : Matrix DW DW ℂ)) = 0 := by
    have t := h0
    unfold OneRel at t
    rw [carriedPast_zero, Matrix.zero_mul, Matrix.zero_mul, Matrix.mul_assoc, kronOne_mul_kronOne, hcut] at t
    exact t
  have hPi := (piecePass_unitary M xfer roots conj keep positive d lxfer hpc R B' x).1
  have hcomm : ∀ {Bx By : LiftObj M xfer roots conj keep positive d hpc} (f : Matrix (Fin k × By.L) (Fin k × Bx.L) ℂ),
      (∀ w, f * liftRight M xfer roots conj keep positive d lxfer hpc R Bx w =
        liftRight M xfer roots conj keep positive d lxfer hpc R By w * f) →
      (f ⊗ₖ (1 : Matrix DW DW ℂ)) * liftPieceProj M xfer roots conj keep positive d lxfer hpc R Bx x =
        liftPieceProj M xfer roots conj keep positive d lxfer hpc R By x * (f ⊗ₖ (1 : Matrix DW DW ℂ)) :=
    fun f hf => kron_mul_carriedPast M xfer roots conj keep positive d lxfer hpc R _ _ f hf GG hGl
  have hA : (h ⊗ₖ (1 : Matrix DW DW ℂ)) * liftPieceProj M xfer roots conj keep positive d lxfer hpc R B x = 0 := by
    rw [hcomm h hlaw.2.1, ← hPi, Matrix.mul_assoc, hP0, Matrix.mul_zero]
  have hfr : ∀ w, (hᴴ * h) * liftRight M xfer roots conj keep positive d lxfer hpc R B w =
      liftRight M xfer roots conj keep positive d lxfer hpc R B w * (hᴴ * h) := by
    intro w
    rw [Matrix.mul_assoc, hlaw.2.1, ← Matrix.mul_assoc,
      rightLinear_conjTranspose M xfer roots conj keep positive d lxfer hpc R h hlaw.2.1, Matrix.mul_assoc]
  have hB0 : liftPieceProj M xfer roots conj keep positive d lxfer hpc R B x * ((hᴴ * h) ⊗ₖ (1 : Matrix DW DW ℂ)) = 0 := by
    rw [← hcomm (hᴴ * h) hfr, ← kronOne_mul_kronOne, Matrix.mul_assoc, hA, Matrix.mul_zero]
  -- `hᴴ h` is cut by the left end projection, through the right action of `e ∈ 𝒞`
  have hRe : liftRight M xfer roots conj keep positive d lxfer hpc R B e =
      leftMulR (frobRegAlg R) e ⊗ₖ (1 : Matrix B.L B.L ℂ) :=
    inNumberedC_rightAct_eq_leftAct M xfer roots conj keep positive d lxfer hpc R O hC B
  have hfe : (hᴴ * h) * liftRight M xfer roots conj keep positive d lxfer hpc R B e = hᴴ * h := by
    rw [hRe, Matrix.mul_assoc, hcut]
  have hm := numberedRightAct_mul' M xfer roots conj keep positive d lxfer hpc R
    (bundleJointCarrier lxfer (partCFamily M xfer roots conj keep positive d hpc) B) e
    (leftEndProj M xfer roots conj keep positive d lxfer hpc R GG)
  have hfsp : (hᴴ * h) * liftRight M xfer roots conj keep positive d lxfer hpc R B
      (leftEndProj M xfer roots conj keep positive d lxfer hpc R GG) = hᴴ * h := by
    calc (hᴴ * h) * liftRight M xfer roots conj keep positive d lxfer hpc R B
          (leftEndProj M xfer roots conj keep positive d lxfer hpc R GG)
        = (hᴴ * h) * (liftRight M xfer roots conj keep positive d lxfer hpc R B e *
            liftRight M xfer roots conj keep positive d lxfer hpc R B
              (leftEndProj M xfer roots conj keep positive d lxfer hpc R GG)) := by
          rw [← Matrix.mul_assoc, hfe]
      _ = (hᴴ * h) * liftRight M xfer roots conj keep positive d lxfer hpc R B e := by
          unfold liftRight
          rw [hm, ← regAlgProd_comm_of_central he.1, hle]
      _ = hᴴ * h := hfe
  have hF := pieceTensor_faithful_left_of (R := R)
    (bundleJointCarrier lxfer (partCFamily M xfer roots conj keep positive d hpc) B) GG hGl
    (leftEndProj_spec M xfer roots conj keep positive d lxfer hpc R GG) (hᴴ * h) hfr hfsp hB0
  exact Matrix.conjTranspose_mul_self_eq_zero.mp hF

end Faithful


/-! ### The transport through one piece as a linear map -/

section Graph

variable (x : Cs.X pieceSort) (B B' : LiftObj M xfer roots conj keep positive d hpc) (e e' : Fin k → ℂ)

/-- **The graph of the transport through one piece**: the pairs of maps of the calculus at `e` and at `ẽ` related by
the rule through the piece. -/
def tpGraph : Submodule ℂ (calcAt M xfer roots conj keep positive d lxfer hpc hper R B B' e ×
    calcAt M xfer roots conj keep positive d lxfer hpc hper R B B' e') where
  carrier := {p | OneRel M xfer roots conj keep positive d lxfer hpc R x B B' e p.1.1 p.2.1}
  add_mem' := fun {a b} ha hb => oneRel_add M xfer roots conj keep positive d lxfer hpc R ha hb
  zero_mem' := oneRel_zero M xfer roots conj keep positive d lxfer hpc R x B B' e
  smul_mem' := fun c p hp => oneRel_smul M xfer roots conj keep positive d lxfer hpc R c hp

/-- The map of the calculus at `e` read off a pair of the graph. -/
def tpGraphFst : tpGraph M xfer roots conj keep positive d lxfer hpc hper R x B B' e e' →ₗ[ℂ]
    calcAt M xfer roots conj keep positive d lxfer hpc hper R B B' e :=
  (LinearMap.fst ℂ _ _).comp (tpGraph M xfer roots conj keep positive d lxfer hpc hper R x B B' e e').subtype

/-- The map of the calculus at `ẽ` read off a pair of the graph. -/
def tpGraphSnd : tpGraph M xfer roots conj keep positive d lxfer hpc hper R x B B' e e' →ₗ[ℂ]
    calcAt M xfer roots conj keep positive d lxfer hpc hper R B B' e' :=
  (LinearMap.snd ℂ _ _).comp (tpGraph M xfer roots conj keep positive d lxfer hpc hper R x B B' e e').subtype

set_option quotPrecheck false in
set_option hygiene false in
local notation "GG" => pieceProj M xfer roots conj keep positive d lxfer hpc R x

variable {x B B' e e'}

/-- **The transport through one piece of a map of the lifts**, in the form of `strRule_exists` (Lemma 15.75 (T2a);
its transport a map of the lifts): every map `g` of the lifts has a transport `n₁` through the piece at the cut `e`,
and `∑ R_{n₁} ⊗ E` is again a map of the lifts. -/
def OnePieceLiftTransport (x : Cs.X pieceSort) (B B' : LiftObj M xfer roots conj keep positive d hpc) (e : Fin k → ℂ) :
    Prop :=
  ∀ g : Matrix (Fin k × B'.L) (Fin k × B.L) ℂ, IsLiftMap M xfer roots conj keep positive d lxfer hpc hper R g →
    ∃ n1 : B'.L → B.L → (Fin k → ℂ),
      piecePass M xfer roots conj keep positive d lxfer hpc R B' x * (g ⊗ₖ (1 : Matrix DW DW ℂ)) *
          ((leftMulR (frobRegAlg R) e ⊗ₖ (1 : Matrix B.L B.L ℂ)) ⊗ₖ (1 : Matrix DW DW ℂ)) =
        carriedPast M xfer roots conj keep positive d lxfer hpc R (doubledCarrier M xfer roots conj keep positive d lxfer hpc)
            (rightMulMat (frobRegAlg R) n1) * piecePass M xfer roots conj keep positive d lxfer hpc R B x *
          ((leftMulR (frobRegAlg R) e ⊗ₖ (1 : Matrix B.L B.L ℂ)) ⊗ₖ (1 : Matrix DW DW ℂ)) ∧
      IsLiftMap M xfer roots conj keep positive d lxfer hpc hper R (rightMulMat (frobRegAlg R) n1)

/-- **Every map of the calculus at `e` has a transport in the calculus at `ẽ`.** -/
theorem tpGraphFst_surjective
    (he : IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R e)
    (he' : IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R e')
    (hcut : leftCut M xfer roots conj keep positive d lxfer hpc R e GG = rightCut M xfer roots conj keep positive d lxfer hpc R e' GG)
    (hone : OnePieceLiftTransport M xfer roots conj keep positive d lxfer hpc hper R x B B' e) :
    Function.Surjective (tpGraphFst M xfer roots conj keep positive d lxfer hpc hper R x B B' e e') := by
  unfold OnePieceLiftTransport at hone
  rw [← LinearMap.range_eq_top]
  have hgen : ∀ h ∈ {h | ∃ g : Matrix (Fin k × B'.L) (Fin k × B.L) ℂ,
      IsLiftMap M xfer roots conj keep positive d lxfer hpc hper R g ∧
        h = liftLeft M xfer roots conj keep positive d lxfer hpc R B' e * g},
      ∃ h' ∈ calcAt M xfer roots conj keep positive d lxfer hpc hper R B B' e',
        OneRel M xfer roots conj keep positive d lxfer hpc R x B B' e h h' := by
    rintro h ⟨g, hg, rfl⟩
    obtain ⟨n1, h1, hn⟩ := hone g hg
    refine ⟨liftLeft M xfer roots conj keep positive d lxfer hpc R B' e' * rightMulMat (frobRegAlg R) n1,
      Submodule.subset_span ⟨_, hn, rfl⟩, ?_⟩
    unfold OneRel
    have hgl := hg.2.1 e
    have hLe : liftLeft M xfer roots conj keep positive d lxfer hpc R B e * liftLeft M xfer roots conj keep positive d lxfer hpc R B e =
        liftLeft M xfer roots conj keep positive d lxfer hpc R B e := by
      rw [liftLeft_mul_liftLeft, he.2.1]
    have e1 : (liftLeft M xfer roots conj keep positive d lxfer hpc R B' e * g) ⊗ₖ (1 : Matrix DW DW ℂ) *
        ((leftMulR (frobRegAlg R) e ⊗ₖ (1 : Matrix B.L B.L ℂ)) ⊗ₖ (1 : Matrix DW DW ℂ)) =
        (g ⊗ₖ (1 : Matrix DW DW ℂ)) * ((leftMulR (frobRegAlg R) e ⊗ₖ (1 : Matrix B.L B.L ℂ)) ⊗ₖ (1 : Matrix DW DW ℂ)) := by
      rw [← hgl, kronOne_mul_kronOne, Matrix.mul_assoc]
      change ((g * (liftLeft M xfer roots conj keep positive d lxfer hpc R B e *
        liftLeft M xfer roots conj keep positive d lxfer hpc R B e)) ⊗ₖ _) = _
      rw [hLe, ← kronOne_mul_kronOne]
      rfl
    rw [Matrix.mul_assoc, e1, ← Matrix.mul_assoc, h1]
    -- `1 ⊗_𝒩 (L_ẽ R_n)` agrees with `1 ⊗_𝒩 R_n` after the cut
    have hlin := rightMulMat_leftLinear M xfer roots conj keep positive d lxfer hpc R n1 e'
    have e2 : liftLeft M xfer roots conj keep positive d lxfer hpc R B' e' * rightMulMat (frobRegAlg R) n1 =
        rightMulMat (frobRegAlg R) n1 * (leftMulR (frobRegAlg R) e' ⊗ₖ (1 : Matrix B.L B.L ℂ)) := hlin.symm
    rw [e2, carriedPast_mul, ← numRight_kron_eq_carriedPast M xfer roots conj keep positive d lxfer hpc R B he'.1]
    have hcp := piecePass_mul_cut M xfer roots conj keep positive d lxfer hpc R x B hcut
    have hNN : numRight M xfer roots conj keep positive d lxfer hpc R e' * numRight M xfer roots conj keep positive d lxfer hpc R e' =
        numRight M xfer roots conj keep positive d lxfer hpc R e' := by
      rw [← numRight_prod, he'.2.1]
    have hNG : numRight M xfer roots conj keep positive d lxfer hpc R e' * GG = GG * numRight M xfer roots conj keep positive d lxfer hpc R e' :=
      (pieceProj_numRight_comm M xfer roots conj keep positive d lxfer hpc R x e').symm
    have e3 : (numRight M xfer roots conj keep positive d lxfer hpc R e' ⊗ₖ (1 : Matrix B.L B.L ℂ)) *
        piecePass M xfer roots conj keep positive d lxfer hpc R B x *
          ((leftMulR (frobRegAlg R) e ⊗ₖ (1 : Matrix B.L B.L ℂ)) ⊗ₖ (1 : Matrix DW DW ℂ)) =
        piecePass M xfer roots conj keep positive d lxfer hpc R B x *
          ((leftMulR (frobRegAlg R) e ⊗ₖ (1 : Matrix B.L B.L ℂ)) ⊗ₖ (1 : Matrix DW DW ℂ)) := by
      rw [Matrix.mul_assoc, hcp, ← Matrix.mul_assoc, kronOne_mul_kronOne, hNG, ← kronOne_mul_kronOne,
        Matrix.mul_assoc, ← Matrix.mul_assoc (numRight M xfer roots conj keep positive d lxfer hpc R e' ⊗ₖ _),
        kronOne_mul_kronOne, hNN]
    simp only [Matrix.mul_assoc] at e3 ⊢
    rw [e3]
  refine eq_top_iff.mpr fun ⟨h, hh⟩ _ => ?_
  -- the maps of the calculus at `e` with a transport form a subspace containing the generators
  let Wsp : Submodule ℂ (Matrix (Fin k × B'.L) (Fin k × B.L) ℂ) :=
    { carrier := {h | ∃ h' ∈ calcAt M xfer roots conj keep positive d lxfer hpc hper R B B' e',
        OneRel M xfer roots conj keep positive d lxfer hpc R x B B' e h h'}
      add_mem' := fun {a b} ⟨a', ha', ra⟩ ⟨b', hb', rb⟩ =>
        ⟨a' + b', Submodule.add_mem _ ha' hb', oneRel_add M xfer roots conj keep positive d lxfer hpc R ra rb⟩
      zero_mem' := ⟨0, Submodule.zero_mem _, oneRel_zero M xfer roots conj keep positive d lxfer hpc R x B B' e⟩
      smul_mem' := fun c a ⟨a', ha', ra⟩ =>
        ⟨c • a', Submodule.smul_mem _ c ha', oneRel_smul M xfer roots conj keep positive d lxfer hpc R c ra⟩ }
  have hsub : calcAt M xfer roots conj keep positive d lxfer hpc hper R B B' e ≤ Wsp :=
    Submodule.span_le.mpr fun h hm => hgen h hm
  obtain ⟨h', hh', hr⟩ := hsub hh
  exact ⟨⟨(⟨h, hh⟩, ⟨h', hh'⟩), hr⟩, rfl⟩

/-- A pair of the graph is determined by its first map. -/
theorem tpGraphFst_injective
    (he' : IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R e')
    (he'sp : regAlgProd (frobRegAlg R) e' (rightEndProj M xfer roots conj keep positive d lxfer hpc R GG) = e')
    (hcut : leftCut M xfer roots conj keep positive d lxfer hpc R e GG = rightCut M xfer roots conj keep positive d lxfer hpc R e' GG) :
    Function.Injective (tpGraphFst M xfer roots conj keep positive d lxfer hpc hper R x B B' e e') := by
  refine (injective_iff_map_eq_zero _).mpr ?_
  rintro ⟨⟨⟨h, hh⟩, ⟨h', hh'⟩⟩, hr⟩ hk
  have h0 : h = 0 := congrArg Subtype.val hk
  subst h0
  have := oneRel_fst_zero M xfer roots conj keep positive d lxfer hpc hper R x he' he'sp hcut hh' hr
  subst this
  rfl

/-- A pair of the graph with a vanishing second map vanishes. -/
theorem tpGraphSnd_injective {O : OuterOpening (shoreFamily M)}
    (he : IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R e)
    (hC : InNumberedC M xfer roots conj keep positive d lxfer (partCFamily M xfer roots conj keep positive d hpc) R O e)
    (hle : regAlgProd (frobRegAlg R) e (leftEndProj M xfer roots conj keep positive d lxfer hpc R GG) = e)
    (he' : IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R e')
    (he'sp : regAlgProd (frobRegAlg R) e' (rightEndProj M xfer roots conj keep positive d lxfer hpc R GG) = e')
    (hcut : leftCut M xfer roots conj keep positive d lxfer hpc R e GG = rightCut M xfer roots conj keep positive d lxfer hpc R e' GG) :
    Function.Injective (tpGraphSnd M xfer roots conj keep positive d lxfer hpc hper R x B B' e e') := by
  refine (injective_iff_map_eq_zero _).mpr ?_
  rintro ⟨⟨⟨h, hh⟩, ⟨h', hh'⟩⟩, hr⟩ hk
  have h0 : h' = 0 := congrArg Subtype.val hk
  subst h0
  have := oneRel_snd_zero M xfer roots conj keep positive d lxfer hpc hper R x he hC hle hh hr
  subst this
  rfl

end Graph


end SymPlGH.Paper.Section15Steps
