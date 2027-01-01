module

public import SymPlGH.Paper.Section15PiecesT2_1572DualOne
public import SymPlGH.Paper.Section15PiecesT2_1572DualWordString
public import SymPlGH.Paper.Section15PiecesCalcAdjoint

/-!
# Lemma 15.75 (T2b) through one piece at the lifts of words: the transport as an injective linear map of the calculus

The constructions of `Section15PiecesT2_1572DualOne` for the products over `𝒩` of lifts (words of bundles), with the
maps of the calculus at a cut `(cutLiftCalc e).maps U U'`:

* `wordRight_of_inNumberedC`: an element of `𝒞` acts in the same way from the two sides on the lifts of every word;
* `calcW`, `OneRelW`, `oneRelW_fst_zero`, `oneRelW_snd_zero`, `tpGraphW`, `tpGraphWFst_surjective`,
  `tpGraphWFst_injective`, `tpGraphWSnd_injective`.

Paper: Lemma 15.75 (T2a), (T2b); the proof, *properties* (v); Lemma 15.73 (T0b); Step 15.p.8.calc.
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
def calcW (B B' : List (LiftObj M xfer roots conj keep positive d hpc)) (e : Fin k → ℂ) :
    Submodule ℂ (Matrix (Fin k × (wordL M xfer roots conj keep positive d hpc B')) (Fin k × (wordL M xfer roots conj keep positive d hpc B)) ℂ) :=
  Submodule.span ℂ {h | ∃ g : Matrix (Fin k × (wordL M xfer roots conj keep positive d hpc B')) (Fin k × (wordL M xfer roots conj keep positive d hpc B)) ℂ,
    IsWordLiftMap M xfer roots conj keep positive d lxfer hpc hper R g ∧
      h = wordLeft M xfer roots conj keep positive d lxfer hpc R B' e * g}

theorem wordLeft_mul_wordLeft (B : List (LiftObj M xfer roots conj keep positive d hpc)) (z w : Fin k → ℂ) :
    wordLeft M xfer roots conj keep positive d lxfer hpc R B z * wordLeft M xfer roots conj keep positive d lxfer hpc R B w =
      wordLeft M xfer roots conj keep positive d lxfer hpc R B (regAlgProd (frobRegAlg R) z w) := by
  unfold wordLeft
  rw [kronOne_mul_kronOne, leftMulR_regAlgProd _ (frobRegAlg_assoc R)]

theorem wordLeft_comm_of_central (B : List (LiftObj M xfer roots conj keep positive d hpc)) {e : Fin k → ℂ}
    (he : RegAlgCentral (frobRegAlg R) e) (z : Fin k → ℂ) :
    wordLeft M xfer roots conj keep positive d lxfer hpc R B e * wordLeft M xfer roots conj keep positive d lxfer hpc R B z =
      wordLeft M xfer roots conj keep positive d lxfer hpc R B z * wordLeft M xfer roots conj keep positive d lxfer hpc R B e := by
  unfold wordLeft
  rw [kronOne_mul_kronOne, kronOne_mul_kronOne,
    leftMulR_comm_of_central (frobRegAlg_assoc R) (frobRegAlg_mul_unit R) (frobRegAlg_leftMulR_adj R) he]

theorem wordLeft_comm_wordRight (B : List (LiftObj M xfer roots conj keep positive d hpc)) (z w : Fin k → ℂ) :
    wordLeft M xfer roots conj keep positive d lxfer hpc R B z * wordRight M xfer roots conj keep positive d lxfer hpc R B w =
      wordRight M xfer roots conj keep positive d lxfer hpc R B w * wordLeft M xfer roots conj keep positive d lxfer hpc R B z :=
  wordLeft_wordRight_comm M xfer roots conj keep positive d lxfer hpc R B z w

/-- **The laws of a map of the calculus at a cut**: it commutes with the two actions of `𝒩` and is cut by `e`. -/
theorem calcW_laws {B B' : List (LiftObj M xfer roots conj keep positive d hpc)} {e : Fin k → ℂ}
    (he : IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R e)
    {h : Matrix (Fin k × (wordL M xfer roots conj keep positive d hpc B')) (Fin k × (wordL M xfer roots conj keep positive d hpc B)) ℂ}
    (hh : h ∈ calcW M xfer roots conj keep positive d lxfer hpc hper R B B' e) :
    (∀ z, h * wordLeft M xfer roots conj keep positive d lxfer hpc R B z =
      wordLeft M xfer roots conj keep positive d lxfer hpc R B' z * h) ∧
    (∀ z, h * wordRight M xfer roots conj keep positive d lxfer hpc R B z =
      wordRight M xfer roots conj keep positive d lxfer hpc R B' z * h) ∧
    wordLeft M xfer roots conj keep positive d lxfer hpc R B' e * h = h := by
  induction hh using Submodule.span_induction with
  | mem h hm =>
    obtain ⟨g, hg, rfl⟩ := hm
    refine ⟨fun z => ?_, fun z => ?_, ?_⟩
    · rw [Matrix.mul_assoc, hg.2.1 z, ← Matrix.mul_assoc, wordLeft_comm_of_central M xfer roots conj keep positive d lxfer hpc R
        B' he.1 z, Matrix.mul_assoc]
    · rw [Matrix.mul_assoc, hg.2.2.1 z, ← Matrix.mul_assoc, wordLeft_comm_wordRight, Matrix.mul_assoc]
    · rw [← Matrix.mul_assoc, wordLeft_mul_wordLeft, he.2.1]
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
theorem calcW_mul_cut {B B' : List (LiftObj M xfer roots conj keep positive d hpc)} {e : Fin k → ℂ}
    (he : IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R e)
    {h : Matrix (Fin k × (wordL M xfer roots conj keep positive d hpc B')) (Fin k × (wordL M xfer roots conj keep positive d hpc B)) ℂ}
    (hh : h ∈ calcW M xfer roots conj keep positive d lxfer hpc hper R B B' e) :
    h * wordLeft M xfer roots conj keep positive d lxfer hpc R B e = h := by
  have hl := calcW_laws M xfer roots conj keep positive d lxfer hpc hper R he hh
  rw [hl.1 e, hl.2.2]

/-! ### The two actions of an element of `𝒞` agree on the lifts of words -/

/-- **An element of `𝒞` acts in the same way from the left and from the right on the lifts of every word** (Step
15.p.8.calc: the two actions of `z ∈ 𝒞` agree on every lift, hence on their products over `𝒩`). -/
theorem wordRight_of_inNumberedC {O : OuterOpening (shoreFamily M)} {z : Fin k → ℂ}
    (hz : InNumberedC M xfer roots conj keep positive d lxfer (partCFamily M xfer roots conj keep positive d hpc) R O z) :
    ∀ U : List (LiftObj M xfer roots conj keep positive d hpc),
      wordRight M xfer roots conj keep positive d lxfer hpc R U z =
        leftMulR (frobRegAlg R) z ⊗ₖ
          (1 : Matrix (wordL M xfer roots conj keep positive d hpc U) (wordL M xfer roots conj keep positive d hpc U) ℂ)
  | [] => by
    have hc : Fintype.card (wordL M xfer roots conj keep positive d hpc []) = 1 := rfl
    unfold wordRight
    rw [numberedRightAct_eq_conj, liftWordCarrier_nil_pass, hz.1]
    ext ⟨i, ⟨⟩⟩ ⟨j, ⟨⟩⟩
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, passNil, Matrix.of_apply, Matrix.kroneckerMap_apply,
      Matrix.one_apply, Fintype.sum_prod_type]
    simp [apply_ite star, Finset.sum_ite_eq, Finset.sum_ite_eq', hc]
  | B :: U => by
    have ih := wordRight_of_inNumberedC hz U
    unfold wordRight at ih ⊢
    rw [numberedRightAct_eq_conj] at ih ⊢
    change (wordPass M xfer roots conj keep positive d lxfer hpc R (B :: U))ᴴ * _ *
      wordPass M xfer roots conj keep positive d lxfer hpc R (B :: U) = _
    rw [wordPass_cons, passComp_conj_one_kron]
    change (passOver _ ((wordPass M xfer roots conj keep positive d lxfer hpc R U)ᴴ * _ *
      wordPass M xfer roots conj keep positive d lxfer hpc R U)).submatrix _ _ = _
    have hB := inNumberedC_rightAct_eq_leftAct M xfer roots conj keep positive d lxfer hpc R O hz B
    rw [ih, ← carriedPast_eq_passOver, carriedPast_kron, hz.1, ← numberedRightAct_eq_conj, hB, ← hz.1]
    ext ⟨i, b, u⟩ ⟨j, b', u'⟩
    simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.submatrix_apply, Equiv.prodAssoc_symm_apply,
      Prod.mk.injEq]
    by_cases hb : b = b' <;> by_cases hu : u = u' <;> simp [hb, hu] <;> intro h <;>
      first | exact absurd (congrArg Prod.snd h) hu | exact absurd (congrArg Prod.fst h) hb

/-! ### The rule through one piece, read on the maps of the calculus -/

/-- **The rule through one piece** (Lemma 15.75 (T2a)): `R_{X′,Y}(h ⊗ 1) = (1_Y ⊗_𝒩 h′) R_{X,Y}` on
`e X^♮ ⊗_𝒩 Y`, for a map `h` at `e` and its transport `h′`. -/
def OneRelW (x : Cs.X pieceSort) (B B' : List (LiftObj M xfer roots conj keep positive d hpc)) (e : Fin k → ℂ)
    (h h' : Matrix (Fin k × (wordL M xfer roots conj keep positive d hpc B')) (Fin k × (wordL M xfer roots conj keep positive d hpc B)) ℂ) : Prop :=
  datumPiecePass (PassDatum.ofWord M xfer roots conj keep positive d lxfer hpc R B') x * (h ⊗ₖ (1 : Matrix DW DW ℂ)) *
      ((leftMulR (frobRegAlg R) e ⊗ₖ (1 : Matrix (wordL M xfer roots conj keep positive d hpc B) (wordL M xfer roots conj keep positive d hpc B) ℂ)) ⊗ₖ (1 : Matrix DW DW ℂ)) =
    carriedPast M xfer roots conj keep positive d lxfer hpc R (doubledCarrier M xfer roots conj keep positive d lxfer hpc) h' *
      datumPiecePass (PassDatum.ofWord M xfer roots conj keep positive d lxfer hpc R B) x *
      ((leftMulR (frobRegAlg R) e ⊗ₖ (1 : Matrix (wordL M xfer roots conj keep positive d hpc B) (wordL M xfer roots conj keep positive d hpc B) ℂ)) ⊗ₖ (1 : Matrix DW DW ℂ))

theorem oneRelW_zero (x : Cs.X pieceSort) (B B' : List (LiftObj M xfer roots conj keep positive d hpc)) (e : Fin k → ℂ) :
    OneRelW M xfer roots conj keep positive d lxfer hpc R x B B' e 0 0 := by
  unfold OneRelW
  rw [Matrix.zero_kronecker, Matrix.mul_zero, Matrix.zero_mul, carriedPast_zero, Matrix.zero_mul, Matrix.zero_mul]

theorem oneRelW_add {x : Cs.X pieceSort} {B B' : List (LiftObj M xfer roots conj keep positive d hpc)} {e : Fin k → ℂ}
    {h₁ h₁' h₂ h₂' : Matrix (Fin k × (wordL M xfer roots conj keep positive d hpc B')) (Fin k × (wordL M xfer roots conj keep positive d hpc B)) ℂ}
    (h1 : OneRelW M xfer roots conj keep positive d lxfer hpc R x B B' e h₁ h₁')
    (h2 : OneRelW M xfer roots conj keep positive d lxfer hpc R x B B' e h₂ h₂') :
    OneRelW M xfer roots conj keep positive d lxfer hpc R x B B' e (h₁ + h₂) (h₁' + h₂') := by
  unfold OneRelW at *
  rw [Matrix.add_kronecker, Matrix.mul_add, Matrix.add_mul, h1, h2, carriedPast_add, Matrix.add_mul, Matrix.add_mul]

theorem oneRelW_smul {x : Cs.X pieceSort} {B B' : List (LiftObj M xfer roots conj keep positive d hpc)} {e : Fin k → ℂ}
    (c : ℂ) {h h' : Matrix (Fin k × (wordL M xfer roots conj keep positive d hpc B')) (Fin k × (wordL M xfer roots conj keep positive d hpc B)) ℂ}
    (h1 : OneRelW M xfer roots conj keep positive d lxfer hpc R x B B' e h h') :
    OneRelW M xfer roots conj keep positive d lxfer hpc R x B B' e (c • h) (c • h') := by
  unfold OneRelW at *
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
theorem wordPiecePass_mul_cut (B : List (LiftObj M xfer roots conj keep positive d hpc))
    (hcut : leftCut M xfer roots conj keep positive d lxfer hpc R e GG = rightCut M xfer roots conj keep positive d lxfer hpc R e' GG) :
    datumPiecePass (PassDatum.ofWord M xfer roots conj keep positive d lxfer hpc R B) x *
        ((leftMulR (frobRegAlg R) e ⊗ₖ (1 : Matrix (wordL M xfer roots conj keep positive d hpc B) (wordL M xfer roots conj keep positive d hpc B) ℂ)) ⊗ₖ (1 : Matrix DW DW ℂ)) =
      (GG ⊗ₖ (1 : Matrix (wordL M xfer roots conj keep positive d hpc B) (wordL M xfer roots conj keep positive d hpc B) ℂ)) * ((NR e' ⊗ₖ (1 : Matrix (wordL M xfer roots conj keep positive d hpc B) (wordL M xfer roots conj keep positive d hpc B) ℂ)) *
        datumPiecePass (PassDatum.ofWord M xfer roots conj keep positive d lxfer hpc R B) x) := by
  have i1 := datumPiecePass_intertwine_left (PassDatum.ofWord M xfer roots conj keep positive d lxfer hpc R B) x e
  have r1 := (datumPiecePass_ranges (PassDatum.ofWord M xfer roots conj keep positive d lxfer hpc R B) x).1
  rw [i1]
  conv_lhs => rw [← r1, ← Matrix.mul_assoc, kronOne_mul_kronOne]
  have hc : numLeft M xfer roots conj keep positive d lxfer hpc R e * GG = GG * NR e' := hcut
  rw [hc, ← kronOne_mul_kronOne, Matrix.mul_assoc]

/-- The right action of `ẽ` as `1_Y ⊗_𝒩 (L_ẽ ⊗ 1)`, `ẽ` central. -/
theorem numRight_kron_eq_carriedPastW (B : List (LiftObj M xfer roots conj keep positive d hpc))
    (he' : RegAlgCentral (frobRegAlg R) e') :
    NR e' ⊗ₖ (1 : Matrix (wordL M xfer roots conj keep positive d hpc B) (wordL M xfer roots conj keep positive d hpc B) ℂ) =
      carriedPast M xfer roots conj keep positive d lxfer hpc R (doubledCarrier M xfer roots conj keep positive d lxfer hpc)
        (leftMulR (frobRegAlg R) e' ⊗ₖ (1 : Matrix (wordL M xfer roots conj keep positive d hpc B) (wordL M xfer roots conj keep positive d hpc B) ℂ)) := by
  rw [he', carriedPast_rightMulR_kron]
  rfl

end Cut

/-! ### The adjoint of the right action on a lift -/

/-- **The adjoint of a map of right modules of the lifts is a map of right modules.** -/
theorem wordRightLinear_conjTranspose {B B' : List (LiftObj M xfer roots conj keep positive d hpc)}
    (h : Matrix (Fin k × (wordL M xfer roots conj keep positive d hpc B')) (Fin k × (wordL M xfer roots conj keep positive d hpc B)) ℂ)
    (hh : ∀ z, h * wordRight M xfer roots conj keep positive d lxfer hpc R B z =
      wordRight M xfer roots conj keep positive d lxfer hpc R B' z * h) (z : Fin k → ℂ) :
    hᴴ * wordRight M xfer roots conj keep positive d lxfer hpc R B' z =
      wordRight M xfer roots conj keep positive d lxfer hpc R B z * hᴴ := by
  have e1 : ∀ Bx : List (LiftObj M xfer roots conj keep positive d hpc),
      wordRight M xfer roots conj keep positive d lxfer hpc R Bx z =
        (wordRight M xfer roots conj keep positive d lxfer hpc R Bx (rightStar (frobRegAlg R) z))ᴴ := by
    intro Bx
    rw [← wordRight_conjTranspose M xfer roots conj keep positive d lxfer hpc R, Matrix.conjTranspose_conjTranspose]
  rw [e1 B', e1 B, ← Matrix.conjTranspose_mul, ← hh, Matrix.conjTranspose_mul]

/-! ### The rule is faithful on both sides -/

section Faithful

variable (x : Cs.X pieceSort) {B B' : List (LiftObj M xfer roots conj keep positive d hpc)}

set_option quotPrecheck false in
set_option hygiene false in
local notation "GG" => pieceProj M xfer roots conj keep positive d lxfer hpc R x

/-- **The transport of zero vanishes at the cut reached** (Lemma 15.73 (T0b), tensoring with `Yẽ` faithful): if
`(1_Y ⊗_𝒩 h′) R_{X,Y}` vanishes on `e X^♮ ⊗_𝒩 Y`, for a map `h′` of the calculus at `ẽ`, then `h′ = 0`. -/
theorem oneRelW_fst_zero {e e' : Fin k → ℂ}
    (he' : IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R e')
    (he'sp : regAlgProd (frobRegAlg R) e' (rightEndProj M xfer roots conj keep positive d lxfer hpc R GG) = e')
    (hcut : leftCut M xfer roots conj keep positive d lxfer hpc R e GG = rightCut M xfer roots conj keep positive d lxfer hpc R e' GG)
    {h' : Matrix (Fin k × (wordL M xfer roots conj keep positive d hpc B')) (Fin k × (wordL M xfer roots conj keep positive d hpc B)) ℂ}
    (hh' : h' ∈ calcW M xfer roots conj keep positive d lxfer hpc hper R B B' e')
    (h0 : OneRelW M xfer roots conj keep positive d lxfer hpc R x B B' e 0 h') : h' = 0 := by
  set P := datumPiecePass (PassDatum.ofWord M xfer roots conj keep positive d lxfer hpc R B) x
  have hlaw := calcW_laws M xfer roots conj keep positive d lxfer hpc hper R he' hh'
  have hl : ∀ z, h' * (leftMulR (frobRegAlg R) z ⊗ₖ (1 : Matrix (wordL M xfer roots conj keep positive d hpc B) (wordL M xfer roots conj keep positive d hpc B) ℂ)) =
      (leftMulR (frobRegAlg R) z ⊗ₖ (1 : Matrix (wordL M xfer roots conj keep positive d hpc B') (wordL M xfer roots conj keep positive d hpc B') ℂ)) * h' := hlaw.1
  have hGr : ∀ w, GG * SymPlGH.Paper.numberedRightAct (frobRegAlg R)
      (frobRefPass R (doubledCarrier M xfer roots conj keep positive d lxfer hpc)) w =
      SymPlGH.Paper.numberedRightAct (frobRegAlg R)
        (frobRefPass R (doubledCarrier M xfer roots conj keep positive d lxfer hpc)) w * GG := fun w =>
    pieceProj_numRight_comm M xfer roots conj keep positive d lxfer hpc R x w
  have hGi : GG * GG = GG := pieceProj_idem M xfer roots conj keep positive d lxfer hpc R x
  -- `(G ⊗ 1)(1 ⊗_𝒩 h′) R = 0`
  have hY : (GG ⊗ₖ (1 : Matrix (wordL M xfer roots conj keep positive d hpc B') (wordL M xfer roots conj keep positive d hpc B') ℂ)) * carriedPast M xfer roots conj keep positive d lxfer hpc R (doubledCarrier M xfer roots conj keep positive d lxfer hpc) h' * P = 0 := by
    have t : carriedPast M xfer roots conj keep positive d lxfer hpc R (doubledCarrier M xfer roots conj keep positive d lxfer hpc) h' * P * ((leftMulR (frobRegAlg R) e ⊗ₖ (1 : Matrix (wordL M xfer roots conj keep positive d hpc B) (wordL M xfer roots conj keep positive d hpc B) ℂ)) ⊗ₖ (1 : Matrix DW DW ℂ)) = 0 := by
      have := h0
      unfold OneRelW at this
      rw [Matrix.zero_kronecker, Matrix.mul_zero, Matrix.zero_mul] at this
      exact this.symm
    rw [Matrix.mul_assoc, wordPiecePass_mul_cut M xfer roots conj keep positive d lxfer hpc R x B hcut,
      numRight_kron_eq_carriedPastW M xfer roots conj keep positive d lxfer hpc R B he'.1, ← Matrix.mul_assoc,
      ← kron_mul_carriedPast M xfer roots conj keep positive d lxfer hpc R _ _ GG hGr h' hl, Matrix.mul_assoc,
      ← Matrix.mul_assoc (carriedPast M xfer roots conj keep positive d lxfer hpc R (doubledCarrier M xfer roots conj keep positive d lxfer hpc) h'), ← carriedPast_mul] at t
    have hc : h' * (leftMulR (frobRegAlg R) e' ⊗ₖ (1 : Matrix (wordL M xfer roots conj keep positive d hpc B) (wordL M xfer roots conj keep positive d hpc B) ℂ)) = h' :=
      calcW_mul_cut M xfer roots conj keep positive d lxfer hpc hper R he' hh'
    rw [hc] at t
    simpa only [Matrix.mul_assoc] using t
  have hU : P * Pᴴ = GG ⊗ₖ (1 : Matrix (wordL M xfer roots conj keep positive d hpc B) (wordL M xfer roots conj keep positive d hpc B) ℂ) :=
    (datumPiecePass_unitary (PassDatum.ofWord M xfer roots conj keep positive d lxfer hpc R B) x).2
  have hZ : (GG ⊗ₖ (1 : Matrix (wordL M xfer roots conj keep positive d hpc B') (wordL M xfer roots conj keep positive d hpc B') ℂ)) * carriedPast M xfer roots conj keep positive d lxfer hpc R (doubledCarrier M xfer roots conj keep positive d lxfer hpc) h' = 0 := by
    have t := congrArg (· * Pᴴ) hY
    simp only [Matrix.zero_mul] at t
    rw [Matrix.mul_assoc, hU, Matrix.mul_assoc, ← kron_mul_carriedPast M xfer roots conj keep positive d lxfer hpc R _ _ GG hGr h' hl,
      ← Matrix.mul_assoc, kronOne_mul_kronOne, hGi] at t
    exact t
  have hhH : ∀ z, (h' * h'ᴴ) * (leftMulR (frobRegAlg R) z ⊗ₖ (1 : Matrix (wordL M xfer roots conj keep positive d hpc B') (wordL M xfer roots conj keep positive d hpc B') ℂ)) =
      (leftMulR (frobRegAlg R) z ⊗ₖ (1 : Matrix (wordL M xfer roots conj keep positive d hpc B') (wordL M xfer roots conj keep positive d hpc B') ℂ)) * (h' * h'ᴴ) := by
    intro z
    rw [Matrix.mul_assoc, leftLinear_conjTranspose M xfer roots conj keep positive d lxfer hpc R h' hl z,
      ← Matrix.mul_assoc, hl, Matrix.mul_assoc]
  have hZ2 : (GG ⊗ₖ (1 : Matrix (wordL M xfer roots conj keep positive d hpc B') (wordL M xfer roots conj keep positive d hpc B') ℂ)) * carriedPast M xfer roots conj keep positive d lxfer hpc R (doubledCarrier M xfer roots conj keep positive d lxfer hpc) (h' * h'ᴴ) = 0 := by
    rw [carriedPast_mul, ← Matrix.mul_assoc, hZ, Matrix.zero_mul]
  have hF := pieceTensor_faithful_of (R := R) GG
    (fun z => pieceProj_numRight_comm M xfer roots conj keep positive d lxfer hpc R x z)
    (rightEndProj_spec M xfer roots conj keep positive d lxfer hpc R GG) (h' * h'ᴴ) hhH hZ2
  set Sm := leftMulR (frobRegAlg R) (rightEndProj M xfer roots conj keep positive d lxfer hpc R GG) ⊗ₖ
    (1 : Matrix (wordL M xfer roots conj keep positive d hpc B') (wordL M xfer roots conj keep positive d hpc B') ℂ)
  have hX : Sm * h' = 0 := by
    have hz : (Sm * h')ᴴᴴ * (Sm * h')ᴴ = 0 := by
      rw [Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc h',
        ← Matrix.mul_assoc Sm, hF, Matrix.zero_mul]
    exact Matrix.conjTranspose_eq_zero.mp (Matrix.conjTranspose_mul_self_eq_zero.mp hz)
  have hs : leftMulR (frobRegAlg R) e' ⊗ₖ (1 : Matrix (wordL M xfer roots conj keep positive d hpc B') (wordL M xfer roots conj keep positive d hpc B') ℂ) =
      (leftMulR (frobRegAlg R) e' ⊗ₖ (1 : Matrix (wordL M xfer roots conj keep positive d hpc B') (wordL M xfer roots conj keep positive d hpc B') ℂ)) * Sm := by
    rw [kronOne_mul_kronOne, ← leftMulR_regAlgProd _ (frobRegAlg_assoc R), he'sp]
  have hh2 : (leftMulR (frobRegAlg R) e' ⊗ₖ (1 : Matrix (wordL M xfer roots conj keep positive d hpc B') (wordL M xfer roots conj keep positive d hpc B') ℂ)) * h' = h' := hlaw.2.2
  rw [← hh2, hs, Matrix.mul_assoc, hX, Matrix.mul_zero]

/-- **A map whose transport vanishes vanishes** (Lemma 15.73 (T0b), tensoring with `eY` faithful): if
`R_{X′,Y}(h ⊗ 1)` vanishes on `e X^♮ ⊗_𝒩 Y`, for a map `h` of the calculus at a cut `e ≤ sp′` of `𝒞`, then
`h = 0`. -/
theorem oneRelW_snd_zero {O : OuterOpening (shoreFamily M)} {e : Fin k → ℂ}
    (he : IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R e)
    (hC : InNumberedC M xfer roots conj keep positive d lxfer (partCFamily M xfer roots conj keep positive d hpc) R O e)
    (hle : regAlgProd (frobRegAlg R) e (leftEndProj M xfer roots conj keep positive d lxfer hpc R GG) = e)
    {h : Matrix (Fin k × (wordL M xfer roots conj keep positive d hpc B')) (Fin k × (wordL M xfer roots conj keep positive d hpc B)) ℂ}
    (hh : h ∈ calcW M xfer roots conj keep positive d lxfer hpc hper R B B' e)
    (h0 : OneRelW M xfer roots conj keep positive d lxfer hpc R x B B' e h 0) : h = 0 := by
  have hlaw := calcW_laws M xfer roots conj keep positive d lxfer hpc hper R he hh
  have hcut : h * (leftMulR (frobRegAlg R) e ⊗ₖ (1 : Matrix (wordL M xfer roots conj keep positive d hpc B) (wordL M xfer roots conj keep positive d hpc B) ℂ)) = h :=
    calcW_mul_cut M xfer roots conj keep positive d lxfer hpc hper R he hh
  have hGl : ∀ z, GG * numLeft M xfer roots conj keep positive d lxfer hpc R z =
      numLeft M xfer roots conj keep positive d lxfer hpc R z * GG := fun z =>
    (numLeft_pieceProj_comm M xfer roots conj keep positive d lxfer hpc R x z).symm
  -- `R_{X′,Y}(h ⊗ 1) = 0`
  have hP0 : datumPiecePass (PassDatum.ofWord M xfer roots conj keep positive d lxfer hpc R B') x * (h ⊗ₖ (1 : Matrix DW DW ℂ)) = 0 := by
    have t := h0
    unfold OneRelW at t
    rw [carriedPast_zero, Matrix.zero_mul, Matrix.zero_mul, Matrix.mul_assoc, kronOne_mul_kronOne, hcut] at t
    exact t
  have hPi := (datumPiecePass_unitary (PassDatum.ofWord M xfer roots conj keep positive d lxfer hpc R B') x).1
  have hcomm : ∀ {Bx By : List (LiftObj M xfer roots conj keep positive d hpc)} (f : Matrix (Fin k × (wordL M xfer roots conj keep positive d hpc By)) (Fin k × (wordL M xfer roots conj keep positive d hpc Bx)) ℂ),
      (∀ w, f * wordRight M xfer roots conj keep positive d lxfer hpc R Bx w =
        wordRight M xfer roots conj keep positive d lxfer hpc R By w * f) →
      (f ⊗ₖ (1 : Matrix DW DW ℂ)) * afterCarrier (R.carrierPass (liftWordCarrier M xfer roots conj keep positive d lxfer hpc Bx)) (pieceProj M xfer roots conj keep positive d lxfer hpc R x) =
        afterCarrier (R.carrierPass (liftWordCarrier M xfer roots conj keep positive d lxfer hpc By)) (pieceProj M xfer roots conj keep positive d lxfer hpc R x) * (f ⊗ₖ (1 : Matrix DW DW ℂ)) :=
    fun f hf => kron_mul_carriedPast M xfer roots conj keep positive d lxfer hpc R _ _ f hf GG hGl
  have hA : (h ⊗ₖ (1 : Matrix DW DW ℂ)) * afterCarrier (R.carrierPass (liftWordCarrier M xfer roots conj keep positive d lxfer hpc B)) (pieceProj M xfer roots conj keep positive d lxfer hpc R x) = 0 := by
    rw [hcomm h hlaw.2.1, ← hPi, Matrix.mul_assoc, hP0, Matrix.mul_zero]
  have hfr : ∀ w, (hᴴ * h) * wordRight M xfer roots conj keep positive d lxfer hpc R B w =
      wordRight M xfer roots conj keep positive d lxfer hpc R B w * (hᴴ * h) := by
    intro w
    rw [Matrix.mul_assoc, hlaw.2.1, ← Matrix.mul_assoc,
      wordRightLinear_conjTranspose M xfer roots conj keep positive d lxfer hpc R h hlaw.2.1, Matrix.mul_assoc]
  have hB0 : afterCarrier (R.carrierPass (liftWordCarrier M xfer roots conj keep positive d lxfer hpc B)) (pieceProj M xfer roots conj keep positive d lxfer hpc R x) * ((hᴴ * h) ⊗ₖ (1 : Matrix DW DW ℂ)) = 0 := by
    rw [← hcomm (hᴴ * h) hfr, ← kronOne_mul_kronOne, Matrix.mul_assoc, hA, Matrix.mul_zero]
  -- `hᴴ h` is cut by the left end projection, through the right action of `e ∈ 𝒞`
  have hRe : wordRight M xfer roots conj keep positive d lxfer hpc R B e =
      leftMulR (frobRegAlg R) e ⊗ₖ (1 : Matrix (wordL M xfer roots conj keep positive d hpc B) (wordL M xfer roots conj keep positive d hpc B) ℂ) :=
    wordRight_of_inNumberedC M xfer roots conj keep positive d lxfer hpc R hC B
  have hfe : (hᴴ * h) * wordRight M xfer roots conj keep positive d lxfer hpc R B e = hᴴ * h := by
    rw [hRe, Matrix.mul_assoc, hcut]
  have hm := numberedRightAct_mul' M xfer roots conj keep positive d lxfer hpc R
    (liftWordCarrier M xfer roots conj keep positive d lxfer hpc B) e
    (leftEndProj M xfer roots conj keep positive d lxfer hpc R GG)
  have hfsp : (hᴴ * h) * wordRight M xfer roots conj keep positive d lxfer hpc R B
      (leftEndProj M xfer roots conj keep positive d lxfer hpc R GG) = hᴴ * h := by
    calc (hᴴ * h) * wordRight M xfer roots conj keep positive d lxfer hpc R B
          (leftEndProj M xfer roots conj keep positive d lxfer hpc R GG)
        = (hᴴ * h) * (wordRight M xfer roots conj keep positive d lxfer hpc R B e *
            wordRight M xfer roots conj keep positive d lxfer hpc R B
              (leftEndProj M xfer roots conj keep positive d lxfer hpc R GG)) := by
          rw [← Matrix.mul_assoc, hfe]
      _ = (hᴴ * h) * wordRight M xfer roots conj keep positive d lxfer hpc R B e := by
          unfold wordRight
          rw [hm, ← regAlgProd_comm_of_central he.1, hle]
      _ = hᴴ * h := hfe
  have hF := pieceTensor_faithful_left_of (R := R)
    (liftWordCarrier M xfer roots conj keep positive d lxfer hpc B) GG hGl
    (leftEndProj_spec M xfer roots conj keep positive d lxfer hpc R GG) (hᴴ * h) hfr hfsp hB0
  exact Matrix.conjTranspose_mul_self_eq_zero.mp hF

end Faithful


/-! ### The transport through one piece as a linear map -/

section Graph

variable (x : Cs.X pieceSort) (B B' : List (LiftObj M xfer roots conj keep positive d hpc)) (e e' : Fin k → ℂ)

/-- **The graph of the transport through one piece**: the pairs of maps of the calculus at `e` and at `ẽ` related by
the rule through the piece. -/
def tpGraphW : Submodule ℂ (calcW M xfer roots conj keep positive d lxfer hpc hper R B B' e ×
    calcW M xfer roots conj keep positive d lxfer hpc hper R B B' e') where
  carrier := {p | OneRelW M xfer roots conj keep positive d lxfer hpc R x B B' e p.1.1 p.2.1}
  add_mem' := fun {a b} ha hb => oneRelW_add M xfer roots conj keep positive d lxfer hpc R ha hb
  zero_mem' := oneRelW_zero M xfer roots conj keep positive d lxfer hpc R x B B' e
  smul_mem' := fun c p hp => oneRelW_smul M xfer roots conj keep positive d lxfer hpc R c hp

/-- The map of the calculus at `e` read off a pair of the graph. -/
def tpGraphWFst : tpGraphW M xfer roots conj keep positive d lxfer hpc hper R x B B' e e' →ₗ[ℂ]
    calcW M xfer roots conj keep positive d lxfer hpc hper R B B' e :=
  (LinearMap.fst ℂ _ _).comp (tpGraphW M xfer roots conj keep positive d lxfer hpc hper R x B B' e e').subtype

/-- The map of the calculus at `ẽ` read off a pair of the graph. -/
def tpGraphWSnd : tpGraphW M xfer roots conj keep positive d lxfer hpc hper R x B B' e e' →ₗ[ℂ]
    calcW M xfer roots conj keep positive d lxfer hpc hper R B B' e' :=
  (LinearMap.snd ℂ _ _).comp (tpGraphW M xfer roots conj keep positive d lxfer hpc hper R x B B' e e').subtype

set_option quotPrecheck false in
set_option hygiene false in
local notation "GG" => pieceProj M xfer roots conj keep positive d lxfer hpc R x

variable {x B B' e e'}

/-- **The transport through one piece of a map of the lifts**, in the form of `strRule_exists` (Lemma 15.75 (T2a);
its transport a map of the lifts): every map `g` of the lifts has a transport `n₁` through the piece at the cut `e`,
and `∑ R_{n₁} ⊗ E` is again a map of the lifts. -/
def OnePieceWordTransport (x : Cs.X pieceSort) (B B' : List (LiftObj M xfer roots conj keep positive d hpc)) (e : Fin k → ℂ) :
    Prop :=
  ∀ g : Matrix (Fin k × (wordL M xfer roots conj keep positive d hpc B')) (Fin k × (wordL M xfer roots conj keep positive d hpc B)) ℂ, IsWordLiftMap M xfer roots conj keep positive d lxfer hpc hper R g →
    ∃ n1 : (wordL M xfer roots conj keep positive d hpc B') → (wordL M xfer roots conj keep positive d hpc B) → (Fin k → ℂ),
      datumPiecePass (PassDatum.ofWord M xfer roots conj keep positive d lxfer hpc R B') x * (g ⊗ₖ (1 : Matrix DW DW ℂ)) *
          ((leftMulR (frobRegAlg R) e ⊗ₖ (1 : Matrix (wordL M xfer roots conj keep positive d hpc B) (wordL M xfer roots conj keep positive d hpc B) ℂ)) ⊗ₖ (1 : Matrix DW DW ℂ)) =
        carriedPast M xfer roots conj keep positive d lxfer hpc R (doubledCarrier M xfer roots conj keep positive d lxfer hpc)
            (rightMulMat (frobRegAlg R) n1) * datumPiecePass (PassDatum.ofWord M xfer roots conj keep positive d lxfer hpc R B) x *
          ((leftMulR (frobRegAlg R) e ⊗ₖ (1 : Matrix (wordL M xfer roots conj keep positive d hpc B) (wordL M xfer roots conj keep positive d hpc B) ℂ)) ⊗ₖ (1 : Matrix DW DW ℂ)) ∧
      IsWordLiftMap M xfer roots conj keep positive d lxfer hpc hper R (rightMulMat (frobRegAlg R) n1)

/-- **Every map of the calculus at `e` has a transport in the calculus at `ẽ`.** -/
theorem tpGraphWFst_surjective
    (he : IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R e)
    (he' : IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R e')
    (hcut : leftCut M xfer roots conj keep positive d lxfer hpc R e GG = rightCut M xfer roots conj keep positive d lxfer hpc R e' GG)
    (hone : OnePieceWordTransport M xfer roots conj keep positive d lxfer hpc hper R x B B' e) :
    Function.Surjective (tpGraphWFst M xfer roots conj keep positive d lxfer hpc hper R x B B' e e') := by
  unfold OnePieceWordTransport at hone
  rw [← LinearMap.range_eq_top]
  have hgen : ∀ h ∈ {h | ∃ g : Matrix (Fin k × (wordL M xfer roots conj keep positive d hpc B')) (Fin k × (wordL M xfer roots conj keep positive d hpc B)) ℂ,
      IsWordLiftMap M xfer roots conj keep positive d lxfer hpc hper R g ∧
        h = wordLeft M xfer roots conj keep positive d lxfer hpc R B' e * g},
      ∃ h' ∈ calcW M xfer roots conj keep positive d lxfer hpc hper R B B' e',
        OneRelW M xfer roots conj keep positive d lxfer hpc R x B B' e h h' := by
    rintro h ⟨g, hg, rfl⟩
    obtain ⟨n1, h1, hn⟩ := hone g hg
    refine ⟨wordLeft M xfer roots conj keep positive d lxfer hpc R B' e' * rightMulMat (frobRegAlg R) n1,
      Submodule.subset_span ⟨_, hn, rfl⟩, ?_⟩
    unfold OneRelW
    have hgl := hg.2.1 e
    have hLe : wordLeft M xfer roots conj keep positive d lxfer hpc R B e * wordLeft M xfer roots conj keep positive d lxfer hpc R B e =
        wordLeft M xfer roots conj keep positive d lxfer hpc R B e := by
      rw [wordLeft_mul_wordLeft, he.2.1]
    have e1 : (wordLeft M xfer roots conj keep positive d lxfer hpc R B' e * g) ⊗ₖ (1 : Matrix DW DW ℂ) *
        ((leftMulR (frobRegAlg R) e ⊗ₖ (1 : Matrix (wordL M xfer roots conj keep positive d hpc B) (wordL M xfer roots conj keep positive d hpc B) ℂ)) ⊗ₖ (1 : Matrix DW DW ℂ)) =
        (g ⊗ₖ (1 : Matrix DW DW ℂ)) * ((leftMulR (frobRegAlg R) e ⊗ₖ (1 : Matrix (wordL M xfer roots conj keep positive d hpc B) (wordL M xfer roots conj keep positive d hpc B) ℂ)) ⊗ₖ (1 : Matrix DW DW ℂ)) := by
      rw [← hgl, kronOne_mul_kronOne, Matrix.mul_assoc]
      change ((g * (wordLeft M xfer roots conj keep positive d lxfer hpc R B e *
        wordLeft M xfer roots conj keep positive d lxfer hpc R B e)) ⊗ₖ _) = _
      rw [hLe, ← kronOne_mul_kronOne]
      rfl
    rw [Matrix.mul_assoc, e1, ← Matrix.mul_assoc, h1]
    -- `1 ⊗_𝒩 (L_ẽ R_n)` agrees with `1 ⊗_𝒩 R_n` after the cut
    have hlin := rightMulMat_leftLinear M xfer roots conj keep positive d lxfer hpc R n1 e'
    have e2 : wordLeft M xfer roots conj keep positive d lxfer hpc R B' e' * rightMulMat (frobRegAlg R) n1 =
        rightMulMat (frobRegAlg R) n1 * (leftMulR (frobRegAlg R) e' ⊗ₖ (1 : Matrix (wordL M xfer roots conj keep positive d hpc B) (wordL M xfer roots conj keep positive d hpc B) ℂ)) := hlin.symm
    rw [e2, carriedPast_mul, ← numRight_kron_eq_carriedPastW M xfer roots conj keep positive d lxfer hpc R B he'.1]
    have hcp := wordPiecePass_mul_cut M xfer roots conj keep positive d lxfer hpc R x B hcut
    have hNN : numRight M xfer roots conj keep positive d lxfer hpc R e' * numRight M xfer roots conj keep positive d lxfer hpc R e' =
        numRight M xfer roots conj keep positive d lxfer hpc R e' := by
      rw [← numRight_prod, he'.2.1]
    have hNG : numRight M xfer roots conj keep positive d lxfer hpc R e' * GG = GG * numRight M xfer roots conj keep positive d lxfer hpc R e' :=
      (pieceProj_numRight_comm M xfer roots conj keep positive d lxfer hpc R x e').symm
    have e3 : (numRight M xfer roots conj keep positive d lxfer hpc R e' ⊗ₖ (1 : Matrix (wordL M xfer roots conj keep positive d hpc B) (wordL M xfer roots conj keep positive d hpc B) ℂ)) *
        datumPiecePass (PassDatum.ofWord M xfer roots conj keep positive d lxfer hpc R B) x *
          ((leftMulR (frobRegAlg R) e ⊗ₖ (1 : Matrix (wordL M xfer roots conj keep positive d hpc B) (wordL M xfer roots conj keep positive d hpc B) ℂ)) ⊗ₖ (1 : Matrix DW DW ℂ)) =
        datumPiecePass (PassDatum.ofWord M xfer roots conj keep positive d lxfer hpc R B) x *
          ((leftMulR (frobRegAlg R) e ⊗ₖ (1 : Matrix (wordL M xfer roots conj keep positive d hpc B) (wordL M xfer roots conj keep positive d hpc B) ℂ)) ⊗ₖ (1 : Matrix DW DW ℂ)) := by
      rw [Matrix.mul_assoc, hcp, ← Matrix.mul_assoc, kronOne_mul_kronOne, hNG, ← kronOne_mul_kronOne,
        Matrix.mul_assoc, ← Matrix.mul_assoc (numRight M xfer roots conj keep positive d lxfer hpc R e' ⊗ₖ _),
        kronOne_mul_kronOne, hNN]
    simp only [Matrix.mul_assoc] at e3 ⊢
    rw [e3]
  refine eq_top_iff.mpr fun ⟨h, hh⟩ _ => ?_
  -- the maps of the calculus at `e` with a transport form a subspace containing the generators
  let Wsp : Submodule ℂ (Matrix (Fin k × (wordL M xfer roots conj keep positive d hpc B')) (Fin k × (wordL M xfer roots conj keep positive d hpc B)) ℂ) :=
    { carrier := {h | ∃ h' ∈ calcW M xfer roots conj keep positive d lxfer hpc hper R B B' e',
        OneRelW M xfer roots conj keep positive d lxfer hpc R x B B' e h h'}
      add_mem' := fun {a b} ⟨a', ha', ra⟩ ⟨b', hb', rb⟩ =>
        ⟨a' + b', Submodule.add_mem _ ha' hb', oneRelW_add M xfer roots conj keep positive d lxfer hpc R ra rb⟩
      zero_mem' := ⟨0, Submodule.zero_mem _, oneRelW_zero M xfer roots conj keep positive d lxfer hpc R x B B' e⟩
      smul_mem' := fun c a ⟨a', ha', ra⟩ =>
        ⟨c • a', Submodule.smul_mem _ c ha', oneRelW_smul M xfer roots conj keep positive d lxfer hpc R c ra⟩ }
  have hsub : calcW M xfer roots conj keep positive d lxfer hpc hper R B B' e ≤ Wsp :=
    Submodule.span_le.mpr fun h hm => hgen h hm
  obtain ⟨h', hh', hr⟩ := hsub hh
  exact ⟨⟨(⟨h, hh⟩, ⟨h', hh'⟩), hr⟩, rfl⟩

/-- A pair of the graph is determined by its first map. -/
theorem tpGraphWFst_injective
    (he' : IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R e')
    (he'sp : regAlgProd (frobRegAlg R) e' (rightEndProj M xfer roots conj keep positive d lxfer hpc R GG) = e')
    (hcut : leftCut M xfer roots conj keep positive d lxfer hpc R e GG = rightCut M xfer roots conj keep positive d lxfer hpc R e' GG) :
    Function.Injective (tpGraphWFst M xfer roots conj keep positive d lxfer hpc hper R x B B' e e') := by
  refine (injective_iff_map_eq_zero _).mpr ?_
  rintro ⟨⟨⟨h, hh⟩, ⟨h', hh'⟩⟩, hr⟩ hk
  have h0 : h = 0 := congrArg Subtype.val hk
  subst h0
  have := oneRelW_fst_zero M xfer roots conj keep positive d lxfer hpc hper R x he' he'sp hcut hh' hr
  subst this
  rfl

/-- A pair of the graph with a vanishing second map vanishes. -/
theorem tpGraphWSnd_injective {O : OuterOpening (shoreFamily M)}
    (he : IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R e)
    (hC : InNumberedC M xfer roots conj keep positive d lxfer (partCFamily M xfer roots conj keep positive d hpc) R O e)
    (hle : regAlgProd (frobRegAlg R) e (leftEndProj M xfer roots conj keep positive d lxfer hpc R GG) = e)
    (he' : IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R e')
    (he'sp : regAlgProd (frobRegAlg R) e' (rightEndProj M xfer roots conj keep positive d lxfer hpc R GG) = e')
    (hcut : leftCut M xfer roots conj keep positive d lxfer hpc R e GG = rightCut M xfer roots conj keep positive d lxfer hpc R e' GG) :
    Function.Injective (tpGraphWSnd M xfer roots conj keep positive d lxfer hpc hper R x B B' e e') := by
  refine (injective_iff_map_eq_zero _).mpr ?_
  rintro ⟨⟨⟨h, hh⟩, ⟨h', hh'⟩⟩, hr⟩ hk
  have h0 : h' = 0 := congrArg Subtype.val hk
  subst h0
  have := oneRelW_snd_zero M xfer roots conj keep positive d lxfer hpc hper R x he hC hle hh hr
  subst this
  rfl

end Graph



end SymPlGH.Paper.Section15Steps
