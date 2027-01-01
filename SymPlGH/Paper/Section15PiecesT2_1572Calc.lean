module

public import SymPlGH.Paper.Section15PiecesT2_1572Lifts
public import SymPlGH.Paper.Section15PiecesT2_1572Coords

/-!
# The calculus of the lifts at a cut, at the family of Lemma 15.67(a)

The products over `𝒩` of the lifts `𝒩 ⊗ X̲₁ ⊗_𝒩 ⋯ ⊗_𝒩 𝒩 ⊗ X̲ₙ` of objects of grade zero, realised on
`𝒩 ⊗ X̲₁ ⊗ ⋯ ⊗ X̲ₙ`, with their maps, at a cut `e`.

* `wordL U`: the coordinates `X̲₁ ⊗ ⋯ ⊗ X̲ₙ` of a word `U` of bundles; `wordAppend`: `wordL (U ++ V) ≃ wordL U × wordL V`;
  `liftWordCarrier U`: the word as a carrier of the family (`𝒩` passes it letter by letter).
* `bundleWordCross`, `wordCross`: the passages of the bundles of two words through one another, letter by letter
  (Lemma 15.67); `liftWordCross U V`: the passage `c_{U,V}` of the lifts, beside the identity of `𝒩`.
* `liftWordProd f g`: the product `f ⊗_𝒩 g` of two maps of lifts, `(f ⊗ 1)(1_U ⊗_𝒩 g)`.
* `wordWC`, `WordRealisable`: the realisable maps of words of lifts; `IsWordLiftMap`: **a map of the lifts** between
  words: realisable, commuting with the two actions, and passed by the lift of every object of grade zero.
* `liftFrame`, `cutLiftCalc R e`: **the calculus of the lifts at the cut `e`**: the maps are the combinations of the cuts
  `L_e g` of the maps `g` of the lifts, the identity of `U` is `L_e ⊗ 1`, the crossings are `(L_e ⊗ 1) c_{U,V}`.
  `CutSignedCoords (cutLiftCalc R e)`: signed coordinates at the cut `e` (Theorem 13.32).

Paper: Lemmas 15.67, 15.71 and 15.75; Theorem 13.32.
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

local notation "Ls" => KindCharts.legString (shoreKindCharts M)

/-! ### Words of bundles -/

/-- **The coordinates of a word of bundles**: `X̲₁ ⊗ ⋯ ⊗ X̲ₙ`, the empty word on the unit string. -/
def wordL : List (LiftObj M xfer roots conj keep positive d hpc) → Type
  | [] => strType q []
  | B :: U => B.L × wordL U

/-- The coordinates of a word are finite. -/
def wordL.fintype : ∀ U : List (LiftObj M xfer roots conj keep positive d hpc), Fintype (wordL M xfer roots conj keep
    positive d hpc U)
  | [] => inferInstanceAs (Fintype (strType q []))
  | B :: U => @instFintypeProd _ _ B.fin (wordL.fintype U)

/-- The coordinates of a word have decidable equality. -/
def wordL.decEq : ∀ U : List (LiftObj M xfer roots conj keep positive d hpc), DecidableEq (wordL M xfer roots conj
    keep positive d hpc U)
  | [] => inferInstanceAs (DecidableEq (strType q []))
  | B :: U => @instDecidableEqProd _ _ B.dec (wordL.decEq U)

attribute [instance] wordL.fintype wordL.decEq

/-- **The coordinates of a concatenation**: `wordL (U ++ V) ≃ wordL U × wordL V`. -/
def wordAppend : ∀ U V : List (LiftObj M xfer roots conj keep positive d hpc),
    wordL M xfer roots conj keep positive d hpc (U ++ V) ≃
      wordL M xfer roots conj keep positive d hpc U × wordL M xfer roots conj keep positive d hpc V
  | [], _ => (Equiv.punitProd _).symm
  | _ :: U, V => (Equiv.prodCongr (Equiv.refl _) (wordAppend U V)).trans (Equiv.prodAssoc _ _ _).symm

/-- **A word of bundles as a carrier of the family**: the tensor product of the carriers of its bundles, `𝒩` passing
it letter by letter. -/
def liftWordCarrier : ∀ U : List (LiftObj M xfer roots conj keep positive d hpc),
    (Fp).Carrier (wordL M xfer roots conj keep positive d hpc U)
  | [] => jointLegCarrier lxfer (partCFamily M xfer roots conj keep positive d hpc) []
  | B :: U => (bundleJointCarrier lxfer (partCFamily M xfer roots conj keep positive d hpc) B).tensor (liftWordCarrier U)

/-! ### The passages of words of bundles -/

/-- **The passage of a bundle through a word of bundles**, letter by letter. -/
def bundleWordCross (B : LiftObj M xfer roots conj keep positive d hpc) :
    ∀ V : List (LiftObj M xfer roots conj keep positive d hpc),
      Matrix (wordL M xfer roots conj keep positive d hpc V × B.L) (B.L × wordL M xfer roots conj keep positive d hpc V) ℂ
  | [] => Matrix.of fun p r => if p.2 = r.1 then 1 else 0
  | C :: V =>
    (((1 : Matrix C.L C.L ℂ) ⊗ₖ bundleWordCross B V).submatrix (Equiv.prodAssoc _ _ _) id) *
      ((bundleCross M xfer roots conj keep positive d B C ⊗ₖ
        (1 : Matrix (wordL M xfer roots conj keep positive d hpc V) (wordL M xfer roots conj keep positive d hpc V) ℂ)).submatrix
        (Equiv.prodAssoc _ _ _).symm (Equiv.prodAssoc _ _ _).symm)

/-- **The passage of the bundles of a word through those of another**, letter by letter. -/
def wordCross : ∀ U V : List (LiftObj M xfer roots conj keep positive d hpc),
    Matrix (wordL M xfer roots conj keep positive d hpc V × wordL M xfer roots conj keep positive d hpc U)
      (wordL M xfer roots conj keep positive d hpc U × wordL M xfer roots conj keep positive d hpc V) ℂ
  | [], _ => Matrix.of fun p r => if p.1 = r.2 then 1 else 0
  | B :: U, V =>
    ((bundleWordCross M xfer roots conj keep positive d hpc B V ⊗ₖ
        (1 : Matrix (wordL M xfer roots conj keep positive d hpc U) (wordL M xfer roots conj keep positive d hpc U) ℂ)).submatrix
      (Equiv.prodAssoc _ _ _).symm id) *
      (((1 : Matrix B.L B.L ℂ) ⊗ₖ wordCross U V).submatrix (Equiv.prodAssoc _ _ _) (Equiv.prodAssoc _ _ _))

variable {Cs : (Fp).Coords} {k : ℕ} (R : Cs.FrameResolution k)

/-- The coordinates `𝒩 ⊗ X̲₁ ⊗ ⋯ ⊗ X̲ₙ` of the product of the lifts of a word. -/
abbrev liftL (k : ℕ) (U : List (LiftObj M xfer roots conj keep positive d hpc)) : Type :=
  Fin k × wordL M xfer roots conj keep positive d hpc U

/-- The coordinates of the lifts of a concatenation, split. -/
def liftAppend (U V : List (LiftObj M xfer roots conj keep positive d hpc)) :
    liftL M xfer roots conj keep positive d hpc k (U ++ V) ≃
      liftL M xfer roots conj keep positive d hpc k U × wordL M xfer roots conj keep positive d hpc V :=
  (Equiv.prodCongr (Equiv.refl _) (wordAppend M xfer roots conj keep positive d hpc U V)).trans
    (Equiv.prodAssoc _ _ _).symm

/-- **The passage `c_{U,V}` of the lifts of two words**: the passage of the bundles beside the identity of `𝒩`. -/
def liftWordCross (U V : List (LiftObj M xfer roots conj keep positive d hpc)) :
    Matrix (liftL M xfer roots conj keep positive d hpc k (V ++ U)) (liftL M xfer roots conj keep positive d hpc k (U ++ V)) ℂ :=
  ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ wordCross M xfer roots conj keep positive d hpc U V).submatrix
    (Equiv.prodCongr (Equiv.refl _) (wordAppend M xfer roots conj keep positive d hpc V U))
    (Equiv.prodCongr (Equiv.refl _) (wordAppend M xfer roots conj keep positive d hpc U V))

/-- **The product `f ⊗_𝒩 g` of two maps of lifts** of words, `(f ⊗ 1)(1_U ⊗_𝒩 g)`, with `1_U ⊗_𝒩 g` carried past the
word `U` by the passage of `𝒩`. -/
def liftWordProd {U U' V V' : List (LiftObj M xfer roots conj keep positive d hpc)}
    (f : Matrix (liftL M xfer roots conj keep positive d hpc k U') (liftL M xfer roots conj keep positive d hpc k U) ℂ)
    (g : Matrix (liftL M xfer roots conj keep positive d hpc k V') (liftL M xfer roots conj keep positive d hpc k V) ℂ) :
    Matrix (liftL M xfer roots conj keep positive d hpc k (U' ++ V')) (liftL M xfer roots conj keep positive d hpc k (U ++ V)) ℂ :=
  ((f ⊗ₖ (1 : Matrix (wordL M xfer roots conj keep positive d hpc V') (wordL M xfer roots conj keep positive d hpc V') ℂ)) *
    carriedPast M xfer roots conj keep positive d lxfer hpc R (liftWordCarrier M xfer roots conj keep positive d lxfer hpc U) g).submatrix
    (liftAppend M xfer roots conj keep positive d hpc U' V') (liftAppend M xfer roots conj keep positive d hpc U V)

/-! ### The maps of the lifts of words -/

/-- **A word of bundles as a wire**: the bundles at their normalized charts, side by side. -/
def wordWC : ∀ U : List (LiftObj M xfer roots conj keep positive d hpc),
    WordChart (FramedCyclicPresentation.localPalette D period) (wordL M xfer roots conj keep positive d hpc U)
  | [] => Ls []
  | B :: U => (bundleWC M B).tensor (wordWC U)

/-- **A realisable map of the lifts of words**: zero, or a realisable map of lifts between the words as carriers,
beside the bundles at their normalized charts (`LiftNumberingRealisable`, Lemma 13.28). -/
def WordRealisable {U U' : List (LiftObj M xfer roots conj keep positive d hpc)}
    (g : Matrix (liftL M xfer roots conj keep positive d hpc k U') (liftL M xfer roots conj keep positive d hpc k U) ℂ) : Prop :=
  g = 0 ∨ LiftNumberingRealisable M xfer roots conj keep positive d lxfer hpc hper R
    (liftWordCarrier M xfer roots conj keep positive d lxfer hpc U) (liftWordCarrier M xfer roots conj keep positive d lxfer hpc U')
    (wordWC M xfer roots conj keep positive d hpc U) (wordWC M xfer roots conj keep positive d hpc U') g

/-- The left action of `𝒩` on the lifts of a word: `L_z ⊗ 1`. -/
def wordLeft (U : List (LiftObj M xfer roots conj keep positive d hpc)) (z : Fin k → ℂ) :
    Matrix (liftL M xfer roots conj keep positive d hpc k U) (liftL M xfer roots conj keep positive d hpc k U) ℂ :=
  leftMulR (frobRegAlg R) z ⊗ₖ
    (1 : Matrix (wordL M xfer roots conj keep positive d hpc U) (wordL M xfer roots conj keep positive d hpc U) ℂ)

/-- The right action of `𝒩` on the lifts of a word, through the passage of `𝒩` through the word. -/
def wordRight (U : List (LiftObj M xfer roots conj keep positive d hpc)) (z : Fin k → ℂ) :
    Matrix (liftL M xfer roots conj keep positive d hpc k U) (liftL M xfer roots conj keep positive d hpc k U) ℂ :=
  SymPlGH.Paper.numberedRightAct (frobRegAlg R) (frobRefPass R (liftWordCarrier M xfer roots conj keep positive d lxfer hpc U)) z

/-- **A map of the lifts of words** (the proof of Lemma 15.71; Lemma 15.75): realisable, commuting with the two
actions of `𝒩`, and passed by the lift of every object `Z` of grade zero, `c_{U′,Z} (g ⊗ 1) = (1_Z ⊗ g) c_{U,Z}`, the
lifts taken whole (at all places at once). -/
def IsWordLiftMap {U U' : List (LiftObj M xfer roots conj keep positive d hpc)}
    (g : Matrix (liftL M xfer roots conj keep positive d hpc k U') (liftL M xfer roots conj keep positive d hpc k U) ℂ) : Prop :=
  WordRealisable M xfer roots conj keep positive d lxfer hpc hper R g ∧
    (∀ z, g * wordLeft M xfer roots conj keep positive d lxfer hpc R U z =
      wordLeft M xfer roots conj keep positive d lxfer hpc R U' z * g) ∧
    (∀ z, g * wordRight M xfer roots conj keep positive d lxfer hpc R U z =
      wordRight M xfer roots conj keep positive d lxfer hpc R U' z * g) ∧
    ∀ Z : LiftObj M xfer roots conj keep positive d hpc,
      liftWordCross M xfer roots conj keep positive d hpc U' [Z] *
          liftWordProd M xfer roots conj keep positive d lxfer hpc R g
            (1 : Matrix (liftL M xfer roots conj keep positive d hpc k [Z]) (liftL M xfer roots conj keep positive d hpc k [Z]) ℂ) =
        liftWordProd M xfer roots conj keep positive d lxfer hpc R
            (1 : Matrix (liftL M xfer roots conj keep positive d hpc k [Z]) (liftL M xfer roots conj keep positive d hpc k [Z]) ℂ) g *
          liftWordCross M xfer roots conj keep positive d hpc U [Z]

/-! ### The calculus of the lifts at a cut -/

/-- **The frame of the lifts**: the words of bundles, with the coordinates `𝒩 ⊗ X̲₁ ⊗ ⋯ ⊗ X̲ₙ`, the concatenation and
the product `f ⊗_𝒩 g` of maps. -/
abbrev liftFrame : MatFrame.{1} where
  Obj := List (LiftObj M xfer roots conj keep positive d hpc)
  L U := liftL M xfer roots conj keep positive d hpc k U
  prod U V := U ++ V
  prodMap f g := liftWordProd M xfer roots conj keep positive d lxfer hpc R f g

/-- **The calculus of the lifts at the cut `e`** (Lemma 15.75): the maps are the combinations of the cuts
`(L_e ⊗ 1) g` of the maps `g` of the lifts, the identity of a word is `L_e ⊗ 1`, the crossings are `(L_e ⊗ 1) c_{U,V}`, and the trace of the cut is `tr L_e`. -/
def cutLiftCalc (e : Fin k → ℂ) : CutCalc (liftFrame M xfer roots conj keep positive d lxfer hpc R) where
  maps U U' := Submodule.span ℂ {h | ∃ g, IsWordLiftMap M xfer roots conj keep positive d lxfer hpc hper R g ∧
    h = wordLeft M xfer roots conj keep positive d lxfer hpc R U' e * g}
  idm U := wordLeft M xfer roots conj keep positive d lxfer hpc R U e
  cross U V := wordLeft M xfer roots conj keep positive d lxfer hpc R (V ++ U) e *
    liftWordCross M xfer roots conj keep positive d hpc U V
  cutTrace := Matrix.trace (leftMulR (frobRegAlg R) e)

/-! ### Maps of left modules carried past a carrier, and the interchange law -/

section Interchange

/-- **A map of `𝒩` commuting with the left multiplications is a right multiplication**: `T = R_{T 1}`. -/
theorem eq_rightMulR_of_comm_leftMulR {Λ : Type} [Fintype Λ] [DecidableEq Λ] (A : RegAlgebra Λ ℂ)
    (hmu : ∀ i a, ∑ b, A.unit b * A.mul i (a, b) = if i = a then 1 else 0) (T : Matrix Λ Λ ℂ)
    (hT : ∀ z, T * leftMulR A z = leftMulR A z * T) : T = rightMulR A (T *ᵥ A.unit) := by
  have hv : ∀ x, T *ᵥ x = rightMulR A (T *ᵥ A.unit) *ᵥ x := by
    intro x
    rw [StepsBimoduleMaps.rightMulR_mulVec_eq, ← StepsBimoduleMaps.leftMulR_mulVec_unit A hmu x, Matrix.mulVec_mulVec,
      hT, ← Matrix.mulVec_mulVec, StepsBimoduleMaps.leftMulR_mulVec_unit A hmu x]
  ext i j
  have := congrFun (hv (Pi.single j 1)) i
  simpa [Matrix.mulVec_single] using this

variable {Y T T' : Type} [Fintype Y] [DecidableEq Y] [Fintype T] [DecidableEq T] [Fintype T'] [DecidableEq T']

/-- An operator `h ⊗ E` carried past a carrier: `(c^* (1 ⊗ h) c) ⊗ E`. -/
theorem carriedPast_kron (V : (Fp).Carrier Y) (h : Matrix (Fin k) (Fin k) ℂ) (E : Matrix T' T ℂ) :
    carriedPast M xfer roots conj keep positive d lxfer hpc R V (h ⊗ₖ E) =
      ((R.carrierPass V)ᴴ * ((1 : Matrix Y Y ℂ) ⊗ₖ h) * R.carrierPass V) ⊗ₖ E := by
  unfold carriedPast
  have e : ((1 : Matrix Y Y ℂ) ⊗ₖ (h ⊗ₖ E)).submatrix (Equiv.prodAssoc _ _ _) (Equiv.prodAssoc _ _ _) =
      ((1 : Matrix Y Y ℂ) ⊗ₖ h) ⊗ₖ E := by
    ext ⟨⟨a, b⟩, c⟩ ⟨⟨a', b'⟩, c'⟩
    simp [Matrix.kroneckerMap_apply, mul_assoc]
  rw [e, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]

/-- **A right multiplication carried past a carrier is the right action**: `1_Y ⊗_𝒩 (R_w ⊗ E) = ρ_Y(w) ⊗ E`. -/
theorem carriedPast_rightMulR_kron (V : (Fp).Carrier Y) (w : Fin k → ℂ) (E : Matrix T' T ℂ) :
    carriedPast M xfer roots conj keep positive d lxfer hpc R V (rightMulR (frobRegAlg R) w ⊗ₖ E) =
      SymPlGH.Paper.numberedRightAct (frobRegAlg R) (frobRefPass R V) w ⊗ₖ E := by
  rw [carriedPast_kron]
  have hP := frobRefPass_productLaw R V
  have hU := frobRefPass_unit R V
  have hL := passLeft_of_passMul (frobRegAlg R) _ hP
  rw [← SymPlGH.Paper.passRightAct_eq_numbered (frobRegAlg R) (frobRegAlg_assoc R) (frobRegAlg_mul_unit R) _ hL hU w]
  rfl

theorem carriedPast_add (V : (Fp).Carrier Y) (g g' : Matrix (Fin k × T') (Fin k × T) ℂ) :
    carriedPast M xfer roots conj keep positive d lxfer hpc R V (g + g') =
      carriedPast M xfer roots conj keep positive d lxfer hpc R V g +
        carriedPast M xfer roots conj keep positive d lxfer hpc R V g' := by
  unfold carriedPast
  rw [Matrix.kronecker_add]
  rw [show ∀ A B : Matrix (Y × (Fin k × T')) (Y × (Fin k × T)) ℂ,
      (A + B).submatrix (Equiv.prodAssoc Y (Fin k) T') (Equiv.prodAssoc Y (Fin k) T) =
        A.submatrix (Equiv.prodAssoc Y (Fin k) T') (Equiv.prodAssoc Y (Fin k) T) +
          B.submatrix (Equiv.prodAssoc Y (Fin k) T') (Equiv.prodAssoc Y (Fin k) T) from fun _ _ => rfl,
    Matrix.mul_add, Matrix.add_mul]

theorem carriedPast_zero (V : (Fp).Carrier Y) :
    carriedPast M xfer roots conj keep positive d lxfer hpc R V (0 : Matrix (Fin k × T') (Fin k × T) ℂ) = 0 := by
  unfold carriedPast
  rw [Matrix.kronecker_zero]
  rw [show (0 : Matrix (Y × (Fin k × T')) (Y × (Fin k × T)) ℂ).submatrix (Equiv.prodAssoc Y (Fin k) T')
      (Equiv.prodAssoc Y (Fin k) T) = 0 from rfl, Matrix.mul_zero, Matrix.zero_mul]

theorem carriedPast_sum (V : (Fp).Carrier Y) {ι : Type} (s : Finset ι) (g : ι → Matrix (Fin k × T') (Fin k × T) ℂ) :
    carriedPast M xfer roots conj keep positive d lxfer hpc R V (∑ i ∈ s, g i) =
      ∑ i ∈ s, carriedPast M xfer roots conj keep positive d lxfer hpc R V (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, carriedPast_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, carriedPast_add, ih]

/-- **A map of left modules carried past a carrier**: for `g` commuting with the left action, `1_Y ⊗_𝒩 g` is
`∑ ρ_Y(n_{t't}) ⊗ E_{t't}`, `n_{t't} = g_{t't} 1` the entries of `g` (right multiplications). -/
theorem carriedPast_of_leftLinear (V : (Fp).Carrier Y) (g : Matrix (Fin k × T') (Fin k × T) ℂ)
    (hg : ∀ z, g * (leftMulR (frobRegAlg R) z ⊗ₖ (1 : Matrix T T ℂ)) =
      (leftMulR (frobRegAlg R) z ⊗ₖ (1 : Matrix T' T' ℂ)) * g) :
    carriedPast M xfer roots conj keep positive d lxfer hpc R V g =
      ∑ t', ∑ t, SymPlGH.Paper.numberedRightAct (frobRegAlg R) (frobRefPass R V)
        (sliceBlock g t' t *ᵥ (frobRegAlg R).unit) ⊗ₖ Matrix.single t' t (1 : ℂ) := by
  have hb : ∀ t' t, sliceBlock g t' t = rightMulR (frobRegAlg R) (sliceBlock g t' t *ᵥ (frobRegAlg R).unit) := by
    intro t' t
    refine eq_rightMulR_of_comm_leftMulR (frobRegAlg R) (frobRegAlg_mul_unit R) _ fun z => ?_
    rw [← sliceBlock_mul_kron, hg, sliceBlock_kron_mul]
  conv_lhs => rw [eq_sum_blocks g]
  rw [carriedPast_sum]
  refine Finset.sum_congr rfl fun t' _ => ?_
  rw [carriedPast_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [hb t' t, carriedPast_rightMulR_kron, ← hb t' t]

/-- **The interchange law** of the product over `𝒩`: for a map `f` of right modules from `𝒩 ⊗ Y` to `𝒩 ⊗ Y′` and a
map `g` of left modules, `(f ⊗ 1)(1_Y ⊗_𝒩 g) = (1_{Y′} ⊗_𝒩 g)(f ⊗ 1)`. -/
theorem kron_mul_carriedPast {Y' : Type} [Fintype Y'] [DecidableEq Y'] (V : (Fp).Carrier Y) (V' : (Fp).Carrier Y')
    (f : Matrix (Fin k × Y') (Fin k × Y) ℂ)
    (hf : ∀ w, f * SymPlGH.Paper.numberedRightAct (frobRegAlg R) (frobRefPass R V) w =
      SymPlGH.Paper.numberedRightAct (frobRegAlg R) (frobRefPass R V') w * f)
    (g : Matrix (Fin k × T') (Fin k × T) ℂ)
    (hg : ∀ z, g * (leftMulR (frobRegAlg R) z ⊗ₖ (1 : Matrix T T ℂ)) =
      (leftMulR (frobRegAlg R) z ⊗ₖ (1 : Matrix T' T' ℂ)) * g) :
    (f ⊗ₖ (1 : Matrix T' T' ℂ)) * carriedPast M xfer roots conj keep positive d lxfer hpc R V g =
      carriedPast M xfer roots conj keep positive d lxfer hpc R V' g * (f ⊗ₖ (1 : Matrix T T ℂ)) := by
  rw [carriedPast_of_leftLinear M xfer roots conj keep positive d lxfer hpc R V g hg,
    carriedPast_of_leftLinear M xfer roots conj keep positive d lxfer hpc R V' g hg, Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun t' _ => ?_
  rw [Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, hf, Matrix.one_mul, Matrix.mul_one]

/-- **Carrying past a carrier is multiplicative**, the passage being unitary. -/
theorem carriedPast_mul {T'' : Type} [Fintype T''] [DecidableEq T''] (V : (Fp).Carrier Y)
    (g' : Matrix (Fin k × T'') (Fin k × T') ℂ) (g : Matrix (Fin k × T') (Fin k × T) ℂ) :
    carriedPast M xfer roots conj keep positive d lxfer hpc R V (g' * g) =
      carriedPast M xfer roots conj keep positive d lxfer hpc R V g' *
        carriedPast M xfer roots conj keep positive d lxfer hpc R V g := by
  have hc := (R.carrierPass_unitary V).2
  unfold carriedPast
  have hmid : (R.carrierPass V ⊗ₖ (1 : Matrix T' T' ℂ)) * ((R.carrierPass V)ᴴ ⊗ₖ (1 : Matrix T' T' ℂ)) = 1 := by
    rw [← Matrix.mul_kronecker_mul, hc, Matrix.one_mul, Matrix.one_kronecker_one]
  have hsub : ((1 : Matrix Y Y ℂ) ⊗ₖ (g' * g)).submatrix (Equiv.prodAssoc (Y) (Fin k) T'') (Equiv.prodAssoc (Y) (Fin k) T) =
      ((1 : Matrix Y Y ℂ) ⊗ₖ g').submatrix (Equiv.prodAssoc _ _ _) (Equiv.prodAssoc _ _ _) *
        ((1 : Matrix Y Y ℂ) ⊗ₖ g).submatrix (Equiv.prodAssoc _ _ _) (Equiv.prodAssoc _ _ _) := by
    rw [Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul, Matrix.one_mul]
  rw [hsub]
  calc _ = ((R.carrierPass V)ᴴ ⊗ₖ (1 : Matrix T'' T'' ℂ)) *
        ((1 : Matrix Y Y ℂ) ⊗ₖ g').submatrix (Equiv.prodAssoc _ _ _) (Equiv.prodAssoc _ _ _) *
        ((R.carrierPass V ⊗ₖ (1 : Matrix T' T' ℂ)) * ((R.carrierPass V)ᴴ ⊗ₖ (1 : Matrix T' T' ℂ))) *
        ((1 : Matrix Y Y ℂ) ⊗ₖ g).submatrix (Equiv.prodAssoc _ _ _) (Equiv.prodAssoc _ _ _) *
        (R.carrierPass V ⊗ₖ (1 : Matrix T T ℂ)) := by
          rw [hmid, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = _ := by simp only [Matrix.mul_assoc]

end Interchange

/-! ### The product over `𝒩` of maps of lifts, and the closure of the calculus -/

section Closure

/-- The identity of a word of bundles is realisable at their normalized charts. -/
theorem wordWC_wire : ∀ U : List (LiftObj M xfer roots conj keep positive d hpc),
    (wordWC M xfer roots conj keep positive d hpc U).Realisable (wordWC M xfer roots conj keep positive d hpc U) 1
  | [] => legString_wire (M := M) C positive []
  | B :: U => by
    have h := (bundleWC_wire M B).tensor (wordWC_wire U)
    simp only [Matrix.mul_one, Matrix.one_kronecker_one] at h
    convert h using 1 <;> first | rfl | exact HEq.rfl | (apply Subsingleton.helim; rfl)

/-- **The identity of a word of lifts is realisable.** -/
theorem wordRealisable_one (U : List (LiftObj M xfer roots conj keep positive d hpc)) :
    WordRealisable M xfer roots conj keep positive d lxfer hpc hper R
      (1 : Matrix (liftL M xfer roots conj keep positive d hpc k U) (liftL M xfer roots conj keep positive d hpc k U) ℂ) :=
  Or.inr (liftNumberingRealisable_one M xfer roots conj keep positive d lxfer hpc hper R
    (wordWC_wire M xfer roots conj keep positive d hpc U))

/-- **A composite of realisable maps of lifts is realisable.** -/
theorem wordRealisable_mul {U U' U'' : List (LiftObj M xfer roots conj keep positive d hpc)}
    {f : Matrix (liftL M xfer roots conj keep positive d hpc k U') (liftL M xfer roots conj keep positive d hpc k U) ℂ}
    {g : Matrix (liftL M xfer roots conj keep positive d hpc k U'') (liftL M xfer roots conj keep positive d hpc k U') ℂ}
    (hf : WordRealisable M xfer roots conj keep positive d lxfer hpc hper R f)
    (hg : WordRealisable M xfer roots conj keep positive d lxfer hpc hper R g) :
    WordRealisable M xfer roots conj keep positive d lxfer hpc hper R (g * f) := by
  rcases hf with rfl | hf
  · exact Or.inl (Matrix.mul_zero _)
  rcases hg with rfl | hg
  · exact Or.inl (Matrix.zero_mul _)
  exact Or.inr (liftNumberingRealisable_mul M xfer roots conj keep positive d lxfer hpc hper R hg hf)

/-- `1 ⊗_𝒩 1 = 1`, the passage being unitary. -/
theorem carriedPast_one {Y T : Type} [Fintype Y] [DecidableEq Y] [Fintype T] [DecidableEq T] (V : (Fp).Carrier Y) :
    carriedPast M xfer roots conj keep positive d lxfer hpc R V (1 : Matrix (Fin k × T) (Fin k × T) ℂ) = 1 := by
  unfold carriedPast
  rw [Matrix.one_kronecker_one, Matrix.submatrix_one_equiv, Matrix.mul_one, ← Matrix.mul_kronecker_mul,
    (R.carrierPass_unitary V).1, Matrix.mul_one, Matrix.one_kronecker_one]

theorem liftWordProd_one (U V : List (LiftObj M xfer roots conj keep positive d hpc)) :
    liftWordProd M xfer roots conj keep positive d lxfer hpc R
      (1 : Matrix (liftL M xfer roots conj keep positive d hpc k U) (liftL M xfer roots conj keep positive d hpc k U) ℂ)
      (1 : Matrix (liftL M xfer roots conj keep positive d hpc k V) (liftL M xfer roots conj keep positive d hpc k V) ℂ) =
      1 := by
  unfold liftWordProd
  rw [carriedPast_one, Matrix.mul_one, Matrix.one_kronecker_one, Matrix.submatrix_one_equiv]

/-- **The product over `𝒩` respects composition** (the interchange law): for `f` a map of right modules and `g′` a map
of left modules, `(f′ f) ⊗_𝒩 (g′ g) = (f′ ⊗_𝒩 g′)(f ⊗_𝒩 g)`. -/
theorem liftWordProd_mul {U U' U'' V V' V'' : List (LiftObj M xfer roots conj keep positive d hpc)}
    (f' : Matrix (liftL M xfer roots conj keep positive d hpc k U'') (liftL M xfer roots conj keep positive d hpc k U') ℂ)
    (f : Matrix (liftL M xfer roots conj keep positive d hpc k U') (liftL M xfer roots conj keep positive d hpc k U) ℂ)
    (g' : Matrix (liftL M xfer roots conj keep positive d hpc k V'') (liftL M xfer roots conj keep positive d hpc k V') ℂ)
    (g : Matrix (liftL M xfer roots conj keep positive d hpc k V') (liftL M xfer roots conj keep positive d hpc k V) ℂ)
    (hf : ∀ w, f * wordRight M xfer roots conj keep positive d lxfer hpc R U w =
      wordRight M xfer roots conj keep positive d lxfer hpc R U' w * f)
    (hg' : ∀ z, g' * wordLeft M xfer roots conj keep positive d lxfer hpc R V' z =
      wordLeft M xfer roots conj keep positive d lxfer hpc R V'' z * g') :
    liftWordProd M xfer roots conj keep positive d lxfer hpc R (f' * f) (g' * g) =
      liftWordProd M xfer roots conj keep positive d lxfer hpc R f' g' *
        liftWordProd M xfer roots conj keep positive d lxfer hpc R f g := by
  unfold liftWordProd
  rw [Matrix.submatrix_mul_equiv]
  congr 1
  have hx := kron_mul_carriedPast M xfer roots conj keep positive d lxfer hpc R
    (liftWordCarrier M xfer roots conj keep positive d lxfer hpc U)
    (liftWordCarrier M xfer roots conj keep positive d lxfer hpc U') f hf g' hg'
  rw [carriedPast_mul, ← Matrix.mul_one (1 : Matrix (wordL M xfer roots conj keep positive d hpc V'')
    (wordL M xfer roots conj keep positive d hpc V'') ℂ), Matrix.mul_kronecker_mul, Matrix.mul_one]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (f ⊗ₖ _), hx]
  simp only [Matrix.mul_assoc]

/-- **The identity is a map of the lifts.** -/
theorem isWordLiftMap_one (U : List (LiftObj M xfer roots conj keep positive d hpc)) :
    IsWordLiftMap M xfer roots conj keep positive d lxfer hpc hper R
      (1 : Matrix (liftL M xfer roots conj keep positive d hpc k U) (liftL M xfer roots conj keep positive d hpc k U) ℂ) :=
  ⟨wordRealisable_one M xfer roots conj keep positive d lxfer hpc hper R U, fun z => by rw [Matrix.one_mul, Matrix.mul_one],
    fun z => by rw [Matrix.one_mul, Matrix.mul_one],
    fun Z => by rw [liftWordProd_one, liftWordProd_one, Matrix.mul_one, Matrix.one_mul]⟩

/-- **A composite of maps of the lifts is a map of the lifts.** -/
theorem isWordLiftMap_mul {U U' U'' : List (LiftObj M xfer roots conj keep positive d hpc)}
    {f : Matrix (liftL M xfer roots conj keep positive d hpc k U') (liftL M xfer roots conj keep positive d hpc k U) ℂ}
    {g : Matrix (liftL M xfer roots conj keep positive d hpc k U'') (liftL M xfer roots conj keep positive d hpc k U') ℂ}
    (hf : IsWordLiftMap M xfer roots conj keep positive d lxfer hpc hper R f)
    (hg : IsWordLiftMap M xfer roots conj keep positive d lxfer hpc hper R g) :
    IsWordLiftMap M xfer roots conj keep positive d lxfer hpc hper R (g * f) := by
  obtain ⟨hfR, hfl, hfr, hfp⟩ := hf
  obtain ⟨hgR, hgl, hgr, hgp⟩ := hg
  refine ⟨wordRealisable_mul M xfer roots conj keep positive d lxfer hpc hper R hfR hgR,
    fun z => by rw [Matrix.mul_assoc, hfl, ← Matrix.mul_assoc, hgl, Matrix.mul_assoc],
    fun z => by rw [Matrix.mul_assoc, hfr, ← Matrix.mul_assoc, hgr, Matrix.mul_assoc], fun Z => ?_⟩
  have h1l : ∀ z, (1 : Matrix (liftL M xfer roots conj keep positive d hpc k [Z]) (liftL M xfer roots conj keep positive d hpc k [Z]) ℂ) *
      wordLeft M xfer roots conj keep positive d lxfer hpc R [Z] z =
      wordLeft M xfer roots conj keep positive d lxfer hpc R [Z] z * 1 := fun z => by rw [Matrix.one_mul, Matrix.mul_one]
  have h1r : ∀ w, (1 : Matrix (liftL M xfer roots conj keep positive d hpc k [Z]) (liftL M xfer roots conj keep positive d hpc k [Z]) ℂ) *
      wordRight M xfer roots conj keep positive d lxfer hpc R [Z] w =
      wordRight M xfer roots conj keep positive d lxfer hpc R [Z] w * 1 := fun w => by rw [Matrix.one_mul, Matrix.mul_one]
  have e1 := liftWordProd_mul M xfer roots conj keep positive d lxfer hpc R g f
    (1 : Matrix (liftL M xfer roots conj keep positive d hpc k [Z]) (liftL M xfer roots conj keep positive d hpc k [Z]) ℂ)
    (1 : Matrix (liftL M xfer roots conj keep positive d hpc k [Z]) (liftL M xfer roots conj keep positive d hpc k [Z]) ℂ) hfr h1l
  have e2 := liftWordProd_mul M xfer roots conj keep positive d lxfer hpc R
    (1 : Matrix (liftL M xfer roots conj keep positive d hpc k [Z]) (liftL M xfer roots conj keep positive d hpc k [Z]) ℂ)
    (1 : Matrix (liftL M xfer roots conj keep positive d hpc k [Z]) (liftL M xfer roots conj keep positive d hpc k [Z]) ℂ) g f h1r hgl
  rw [Matrix.mul_one] at e1 e2
  rw [e1, e2, ← Matrix.mul_assoc, hgp, Matrix.mul_assoc, hfp, ← Matrix.mul_assoc]

end Closure

/-! ### The calculus at a cut is closed -/

section CalcClosure

theorem wordLeft_idem {e : Fin k → ℂ} (he : regAlgProd (frobRegAlg R) e e = e)
    (U : List (LiftObj M xfer roots conj keep positive d hpc)) :
    wordLeft M xfer roots conj keep positive d lxfer hpc R U e * wordLeft M xfer roots conj keep positive d lxfer hpc R U e =
      wordLeft M xfer roots conj keep positive d lxfer hpc R U e := by
  unfold wordLeft
  rw [← Matrix.mul_kronecker_mul, ← leftMulR_regAlgProd _ (frobRegAlg_assoc R), he, Matrix.one_mul]

/-- **The identity of the calculus at a cut is a map of the calculus.** -/
theorem cutLiftCalc_idm_mem (e : Fin k → ℂ) (U : List (LiftObj M xfer roots conj keep positive d hpc)) :
    (cutLiftCalc M xfer roots conj keep positive d lxfer hpc hper R e).idm U ∈
      (cutLiftCalc M xfer roots conj keep positive d lxfer hpc hper R e).maps U U :=
  Submodule.subset_span ⟨1, isWordLiftMap_one M xfer roots conj keep positive d lxfer hpc hper R U,
    (Matrix.mul_one _).symm⟩

/-- **The maps of the calculus at a cut are closed under composition**, for a cut `e` with `e e = e`. -/
theorem cutLiftCalc_comp_mem {e : Fin k → ℂ} (he : regAlgProd (frobRegAlg R) e e = e)
    {U U' U'' : List (LiftObj M xfer roots conj keep positive d hpc)}
    {h : Matrix (liftL M xfer roots conj keep positive d hpc k U') (liftL M xfer roots conj keep positive d hpc k U) ℂ}
    {h' : Matrix (liftL M xfer roots conj keep positive d hpc k U'') (liftL M xfer roots conj keep positive d hpc k U') ℂ}
    (hh : h ∈ (cutLiftCalc M xfer roots conj keep positive d lxfer hpc hper R e).maps U U')
    (hh' : h' ∈ (cutLiftCalc M xfer roots conj keep positive d lxfer hpc hper R e).maps U' U'') :
    h' * h ∈ (cutLiftCalc M xfer roots conj keep positive d lxfer hpc hper R e).maps U U'' := by
  -- the generators compose to generators
  have gen : ∀ g g', IsWordLiftMap M xfer roots conj keep positive d lxfer hpc hper R
        (U := U) (U' := U') g →
      IsWordLiftMap M xfer roots conj keep positive d lxfer hpc hper R (U := U') (U' := U'') g' →
      (wordLeft M xfer roots conj keep positive d lxfer hpc R U'' e * g') *
          (wordLeft M xfer roots conj keep positive d lxfer hpc R U' e * g) ∈
        (cutLiftCalc M xfer roots conj keep positive d lxfer hpc hper R e).maps U U'' := by
    intro g g' hg hg'
    refine Submodule.subset_span ⟨g' * g, isWordLiftMap_mul M xfer roots conj keep positive d lxfer hpc hper R hg hg', ?_⟩
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc g', hg'.2.1 e, Matrix.mul_assoc, ← Matrix.mul_assoc _ _ (g' * g),
      wordLeft_idem M xfer roots conj keep positive d lxfer hpc R he]
  induction hh' using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨g', hg', rfl⟩ := hx
    induction hh using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨g, hg, rfl⟩ := hy
      exact gen g g' hg hg'
    | zero => rw [Matrix.mul_zero]; exact Submodule.zero_mem _
    | add y y' _ _ hy hy' => rw [Matrix.mul_add]; exact Submodule.add_mem _ hy hy'
    | smul c y _ hy => rw [Matrix.mul_smul]; exact Submodule.smul_mem _ c hy
  | zero => rw [Matrix.zero_mul]; exact Submodule.zero_mem _
  | add x x' _ _ hx hx' => rw [Matrix.add_mul]; exact Submodule.add_mem _ hx hx'
  | smul c x _ hx => rw [Matrix.smul_mul]; exact Submodule.smul_mem _ c hx

end CalcClosure

end SymPlGH.Paper.Section15Steps
