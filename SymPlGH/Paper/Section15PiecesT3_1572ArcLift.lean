module

public import SymPlGH.Paper.Section15PiecesT3_1572
public import SymPlGH.Paper.Section15PiecesChartStringDomainCalc
public import SymPlGH.Paper.Section15PiecesChartStringHerm
public import SymPlGH.Paper.Section15PiecesChartStepPhysical
public import SymPlGH.Paper.Section15PiecesT3_1572GapPieces
public import SymPlGH.Paper.Section15PiecesT2_1572DualWordTransport
public import SymPlGH.Paper.Section15PiecesChartUncutInside
public import SymPlGH.Paper.Section15PiecesChartRegularLetterUnitCol

/-!
# Lemma 15.76 ((T3) insertion): the vector of the projection of a system of labelled arcs

For a system `arc` of labelled arcs on a string `T_I` of pieces, cut by elements of `𝒞`, fixed by the pieces, with
`arc^* arc = ϰ` times a central projection `ẽ`, the projection `E_arc = ϰ⁻¹ arc arc^*` is the chart at `ẽ` of the
vector of a map of the calculus of the lifts at `ẽ` from the unit into the word of `T_I`: the arcs are realisable
(cups of doubled wires, projections of pieces, cuts by `𝒞`), so `E_arc` is a map of the lifts.

* `arcSystemM_arcProj_vec`: `E_arc = ch_ẽ(h)` for a map `h` of the calculus at `ẽ` from the unit;
* `arcSystemM_arcProj_vec_proj`: the same with `h` replaced by `P h`, `P` the projection onto the product of the
  algebras of the letters, when the chart factors through `P`.

Paper: Lemma 15.76, the proof (the vector of `E_arc`); Lemma 15.75 (T2e).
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

variable {Cs : (Fp).Coords} {k : ℕ} (R : Cs.FrameResolution k)

set_option quotPrecheck false in
set_option hygiene false in
local notation "zw" => zeroWord M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "LL" => liftL M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "cP" => R.carrierPass (doubledCarrier M xfer roots conj keep positive d lxfer hpc)

set_option quotPrecheck false in
set_option hygiene false in
local notation "Kc" => cutLiftCalc M xfer roots conj keep positive d lxfer hpc hper R

set_option quotPrecheck false in
set_option hygiene false in
local notation "Ch" => pieceStringChart M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "Uv" => mapUnitVec M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "PS" => pieceString M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "AS" => ArcSystemM (cP) (pieceProj M xfer roots conj keep positive d lxfer hpc R)

/-- **The vector of a system of arcs at a cut** (Lemma 15.76, the proof): the operator `(L_e ⊗ 1) T (a a^*) T` of
the string `T` of pieces is the chart at `e` of the vector of a map of the calculus of the lifts at `e` from the unit
into the word of the string. -/
def ArcVecClaim (e : Fin k → ℂ) (Ms : List (Cs.X pieceSort))
    (a : Matrix (Fin k × strType q (doubledWord Ms.length)) (Fin k × strType q (doubledWord 0)) ℂ) : Prop :=
  ∃ h ∈ (Kc e).maps [] (zw Ms.length), Ch e Ms (Uv h) =
    (leftMulR (frobRegAlg R) e ⊗ₖ (1 : Matrix (strType q (doubledWord Ms.length)) (strType q (doubledWord Ms.length)) ℂ)) *
      PS Ms * (a * aᴴ) * PS Ms

/-- **The vector of a system of arcs at every cut along its string** (Lemma 15.76, the proof): for every cut `e` of
`𝒞` from which the cuts are reached letter by letter along the string, the system has a vector at `e`. -/
def ArcVecClaimC (O : OuterOpening (shoreFamily M)) (Ms : List (Cs.X pieceSort))
    (a : Matrix (Fin k × strType q (doubledWord Ms.length)) (Fin k × strType q (doubledWord 0)) ℂ) : Prop :=
  ∀ {kk e e' : Fin k → ℂ},
    IsNumberedCutUnder M xfer roots conj keep positive d lxfer (partCFamily M xfer roots conj keep positive d hpc)
      R O kk e →
    WordChain M xfer roots conj keep positive d lxfer hpc R O Ms e e' →
    ArcVecClaim M xfer roots conj keep positive d lxfer hpc hper R e Ms a

/-- **The vectors of two systems of arcs side by side** (Lemma 15.76, the proof, (T2d)): the vector of `(f ⊗ 1) g` from
those of `f` and of `g`, at every cut along the string. -/
def ArcVecSide (O : OuterOpening (shoreFamily M)) (Sc : (Fin k → ℂ) → Prop) : Prop :=
  ∀ {M₁ M₂ : List (Cs.X pieceSort)} {f g}, AS Sc (frobRegAlg R) M₁ f → AS Sc (frobRegAlg R) M₂ g →
    ArcVecClaimC M xfer roots conj keep positive d lxfer hpc hper R O M₁ f →
    ArcVecClaimC M xfer roots conj keep positive d lxfer hpc hper R O M₂ g →
    ArcVecClaimC M xfer roots conj keep positive d lxfer hpc hper R O (M₁ ++ M₂) (placeFront (cP) M₁ M₂ f * g)

/-- **The vector of a system of arcs enclosing another** (Lemma 15.76, the proof, (T2d)): the vector of
`(1_U ⊗ g ⊗ 1_V) f` from those of `f` and of `g`, at every cut along the string. -/
def ArcVecEnclose (O : OuterOpening (shoreFamily M)) (Sc : (Fin k → ℂ) → Prop) : Prop :=
  ∀ {U V Mi : List (Cs.X pieceSort)} {f g}, AS Sc (frobRegAlg R) (U ++ V) f → AS Sc (frobRegAlg R) Mi g →
    ArcVecClaimC M xfer roots conj keep positive d lxfer hpc hper R O (U ++ V) f →
    ArcVecClaimC M xfer roots conj keep positive d lxfer hpc hper R O Mi g →
    ArcVecClaimC M xfer roots conj keep positive d lxfer hpc hper R O (U ++ (Mi ++ V)) (placeInside (cP) U Mi V g * f)

/-- The left multiplication of the lift of a word on a pure vector: `(L_e ⊗ 1)(1 ⊗ C) = e ⊗ C`. -/
theorem wordLeft_mulVec_chartPure (U : List (LiftObj M xfer roots conj keep positive d hpc)) (e : Fin k → ℂ)
    (C : wordL M xfer roots conj keep positive d hpc U → ℂ) :
    wordLeft M xfer roots conj keep positive d lxfer hpc R U e *ᵥ chartPure (frobRegAlg R).unit C = chartPure e C := by
  have h := StepsBimoduleMaps.leftMulR_mulVec_unit (frobRegAlg R) (frobRegAlg_mul_unit R) e
  funext ⟨i, w⟩
  simp only [wordLeft, chartPure, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
    Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [← congrFun h i]
  simp only [Matrix.mulVec, dotProduct, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

/-- **The vector of a cup from a pure column** (Lemma 15.76, the proof, one arc): if the cut of a pure column
`1 ⊗ C` from the unit into the word of `[x, y]` is a map of the calculus at `e`, and the action `Σ_w C(w) ρ(w)` of
`C` on the string, passed by `𝒩`, cut by `e` and by the pieces, is a nonzero multiple of that of the cup of the
doubled wire and its dual, then the cup has a vector at `e`. -/
theorem arcVecClaim_cup_of_col {e : Fin k → ℂ} (hc : IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R e)
    (x y : Cs.X pieceSort) (C : wordL M xfer roots conj keep positive d hpc (zw 2) → ℂ)
    (hC : wordLeft M xfer roots conj keep positive d lxfer hpc R (zw 2) e *
        vecCol M xfer roots conj keep positive d lxfer hpc R (zw 2) (chartPure (frobRegAlg R).unit C) ∈
      (Kc e).maps [] (zw 2))
    {c : ℂ} (hc0 : c ≠ 0)
    (hS : (leftMulR (frobRegAlg R) e ⊗ₖ (1 : Matrix (strType q (doubledWord 2)) (strType q (doubledWord 2)) ℂ)) *
        PS [x, y] * passedSlice (stringNumPass M xfer roots conj keep positive d lxfer hpc R 2)
          (∑ w, C w • stringSlices M xfer roots conj keep positive d hpc 2 w) * PS [x, y] =
      c • ((leftMulR (frobRegAlg R) e ⊗ₖ (1 : Matrix (strType q (doubledWord 2)) (strType q (doubledWord 2)) ℂ)) *
        PS [x, y] * (((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ doubledCup) * ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ doubledCup)ᴴ) *
        PS [x, y])) :
    ArcVecClaim M xfer roots conj keep positive d lxfer hpc hper R e [x, y]
      ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ doubledCup) := by
  set A := frobRegAlg R
  set I := (1 : Matrix (strType q (doubledWord 2)) (strType q (doubledWord 2)) ℂ)
  refine ⟨c⁻¹ • (wordLeft M xfer roots conj keep positive d lxfer hpc R (zw 2) e *
    vecCol M xfer roots conj keep positive d lxfer hpc R (zw 2) (chartPure A.unit C)), Submodule.smul_mem _ _ hC, ?_⟩
  have hU : Uv (c⁻¹ • (wordLeft M xfer roots conj keep positive d lxfer hpc R (zw 2) e *
      vecCol M xfer roots conj keep positive d lxfer hpc R (zw 2) (chartPure A.unit C))) = c⁻¹ • chartPure e C := by
    have h1 := chart_mapUnitVec_pure M xfer roots conj keep positive d lxfer hpc R (zw 2) C
    unfold mapUnitVec at h1 ⊢
    rw [Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, h1, wordLeft_mulVec_chartPure]
  have hA := frobRegAlg_assoc R
  have hmu := frobRegAlg_mul_unit R
  have hPL := passLeft_of_passMul A _ (frobRefPass_productLaw R (stringCarrier M xfer roots conj keep positive d lxfer hpc 2))
  have hPU := frobRefPass_unit R (stringCarrier M xfer roots conj keep positive d lxfer hpc 2)
  have hcore : stringChartU M xfer roots conj keep positive d lxfer hpc R 2 (chartPure e C) =
      (leftMulR A e ⊗ₖ I) * passedSlice (stringNumPass M xfer roots conj keep positive d lxfer hpc R 2)
        (∑ w, C w • stringSlices M xfer roots conj keep positive d hpc 2 w) :=
    liftChart_pure A hA hmu _ hPL hPU _ e C
  have hT : ∀ w, PS [x, y] * (leftMulR A w ⊗ₖ I) = (leftMulR A w ⊗ₖ I) * PS [x, y] :=
    fun w => chart_pieceString_leftLinear M xfer roots conj keep positive d lxfer hpc R [x, y] w
  have hLL : (leftMulR A e ⊗ₖ I) * (leftMulR A e ⊗ₖ I) = leftMulR A e ⊗ₖ I := by
    rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, ← leftMulR_regAlgProd A hA, hc.2.1]
  rw [hU, ← pieceStringChartLinear_apply, map_smul, pieceStringChartLinear_apply,
    chart_string_eq_uncut M xfer roots conj keep positive d lxfer hpc R e [x, y]]
  erw [hcore]
  have e1 : (leftMulR A e ⊗ₖ I) * (PS [x, y] * ((leftMulR A e ⊗ₖ I) *
      passedSlice (stringNumPass M xfer roots conj keep positive d lxfer hpc R 2)
        (∑ w, C w • stringSlices M xfer roots conj keep positive d hpc 2 w)) * PS [x, y]) =
      (leftMulR A e ⊗ₖ I) * PS [x, y] * passedSlice (stringNumPass M xfer roots conj keep positive d lxfer hpc R 2)
        (∑ w, C w • stringSlices M xfer roots conj keep positive d hpc 2 w) * PS [x, y] := by
    set Q := passedSlice (stringNumPass M xfer roots conj keep positive d lxfer hpc R 2)
        (∑ w, C w • stringSlices M xfer roots conj keep positive d hpc 2 w)
    calc (leftMulR A e ⊗ₖ I) * (PS [x, y] * ((leftMulR A e ⊗ₖ I) * Q) * PS [x, y])
        = (leftMulR A e ⊗ₖ I) * (PS [x, y] * (leftMulR A e ⊗ₖ I)) * Q * PS [x, y] := by
          simp only [Matrix.mul_assoc]
      _ = ((leftMulR A e ⊗ₖ I) * (leftMulR A e ⊗ₖ I)) * PS [x, y] * Q * PS [x, y] := by
          rw [hT]; simp only [Matrix.mul_assoc]
      _ = _ := by rw [hLL]
  rw [e1, hS, smul_smul, inv_mul_cancel₀ hc0, one_smul]

/-- The passage of `𝒩` through the string of two doubled wires is the passage through the two doubled wires one
after the other. -/
theorem carrierPass_stringCarrier_two {ι : Type} (x y : ι) :
    R.carrierPass (stringCarrier M xfer roots conj keep positive d lxfer hpc 2) = numPassString (cP) [x, y] := by
  rw [stringCarrier, R.carrierPass_ofEquiv, R.carrierPass_tensor, stringCarrier, R.carrierPass_ofEquiv,
    R.carrierPass_tensor, stringCarrier,
    carrierPass_jointLeg_nil M xfer roots conj keep positive d lxfer hpc (partCFamily M xfer roots conj keep positive d hpc) R]
  simp only [numPassString, passComp_eq_successive]
  rfl

/-- **The cup of the doubled wire passed by `𝒩`**: the slice `cup cup^*` passed through the string of two doubled
wires is `(1 ⊗ cup)(1 ⊗ cup)^*`. -/
theorem passedSlice_doubledCup :
    passedSlice (stringNumPass M xfer roots conj keep positive d lxfer hpc R 2) (doubledCup * doubledCupᴴ) =
      ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ doubledCup (q := q)) *
        ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ doubledCup (q := q))ᴴ := by
  set C2 := R.carrierPass (stringCarrier M xfer roots conj keep positive d lxfer hpc 2)
  let P0 : Matrix (strType q (doubledWord 0) × Fin k) (Fin k × strType q (doubledWord 0)) ℂ := passNil
  have hom0 := carrierPass_mul_of_hom R
    (doubledCup_hom M xfer roots conj keep positive d lxfer hpc (partCFamily M xfer roots conj keep positive d hpc) (q := q))
  rw [carrierPass_jointLeg_nil M xfer roots conj keep positive d lxfer hpc _ R,
    show R.carrierPass (jointLegCarrier lxfer (partCFamily M xfer roots conj keep positive d hpc) (doubledWord 2)) =
      numPassString (cP) [(), ()] from
      carrierPass_jointLeg_eq M xfer roots conj keep positive d lxfer hpc _ R [(), ()],
    ← carrierPass_stringCarrier_two M xfer roots conj keep positive d lxfer hpc R () ()] at hom0
  have hom : C2 * ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ doubledCup (q := q)) =
      (doubledCup (q := q) ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ)) * P0 := hom0
  have hu := R.carrierPass_unitary (stringCarrier M xfer roots conj keep positive d lxfer hpc 2)
  have hn : P0 * P0ᴴ = 1 := (passNil_unitary (k := k)).2
  rw [passedSlice_apply]
  change C2ᴴ * ((doubledCup * doubledCupᴴ) ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ)) * C2 = _
  have hk : (doubledCup * doubledCupᴴ) ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ) =
      ((doubledCup (q := q) ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ)) * P0) *
        ((doubledCup (q := q) ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ)) * P0)ᴴ := by
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc P0, hn, Matrix.one_mul,
      Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul, Matrix.one_mul]
  rw [hk, ← hom, Matrix.conjTranspose_mul]
  calc C2ᴴ * (C2 * ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ doubledCup (q := q)) *
        (((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ doubledCup (q := q))ᴴ * C2ᴴ)) * C2
      = (C2ᴴ * C2) * ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ doubledCup (q := q)) *
          ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ doubledCup (q := q))ᴴ * (C2ᴴ * C2) := by
        simp only [Matrix.mul_assoc]
    _ = _ := by rw [hu.1, Matrix.one_mul, Matrix.mul_one]

/-- **The vector of a cup from a pure column with the slices of the cup** (Lemma 15.76, the proof, one arc): if the
cut of `1 ⊗ C` is a map of the calculus at `e` and `Σ_w C(w) ρ(w) = c · cup cup^*`, `c ≠ 0`, the cup has a vector
at `e`. -/
theorem arcVecClaim_cup_of_slices {e : Fin k → ℂ} (hc : IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R e)
    (x y : Cs.X pieceSort) (C : wordL M xfer roots conj keep positive d hpc (zw 2) → ℂ)
    (hC : wordLeft M xfer roots conj keep positive d lxfer hpc R (zw 2) e *
        vecCol M xfer roots conj keep positive d lxfer hpc R (zw 2) (chartPure (frobRegAlg R).unit C) ∈
      (Kc e).maps [] (zw 2))
    {c : ℂ} (hc0 : c ≠ 0)
    (hS : ∑ w, C w • stringSlices M xfer roots conj keep positive d hpc 2 w = c • (doubledCup * doubledCupᴴ)) :
    ArcVecClaim M xfer roots conj keep positive d lxfer hpc hper R e [x, y]
      ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ doubledCup) := by
  refine arcVecClaim_cup_of_col M xfer roots conj keep positive d lxfer hpc hper R hc x y C hC hc0 ?_
  rw [hS, map_smul, passedSlice_doubledCup]
  simp only [Matrix.mul_smul, Matrix.smul_mul]

/-- The coordinates of `𝒩 ⊗ (Vᵛ V)^(1 + n)` split at one letter in front of a string are those split at the first
doubled wire. -/
theorem numSplit_single_eq {ι : Type} (x : ι) (V : List ι) :
    (numSplit (k := k) (q := q) [x] V) = doubledSplit (k := k) (q := q) V.length := by
  ext ⟨i, a, b, w⟩ <;> rfl

/-- **The first piece of a string absorbs its projection**: `((G ⊗ 1)(1 ⊗_𝒩 Y)) (G ⊗ 1) = (G ⊗ 1)(1 ⊗_𝒩 Y)` for
an operator `Y` on the rest commuting with the left actions. -/
theorem pieceHead_absorb {n : ℕ} (x : Cs.X pieceSort)
    (Y : Matrix (Fin k × strType q (doubledWord n)) (Fin k × strType q (doubledWord n)) ℂ)
    (hY : ∀ z, Y * (leftMulR (frobRegAlg R) z ⊗ₖ (1 : Matrix (strType q (doubledWord n)) _ ℂ)) =
      (leftMulR (frobRegAlg R) z ⊗ₖ (1 : Matrix (strType q (doubledWord n)) _ ℂ)) * Y) :
    ((pieceProj M xfer roots conj keep positive d lxfer hpc R x ⊗ₖ
        (1 : Matrix (strType q (doubledWord n)) (strType q (doubledWord n)) ℂ)) *
        afterDoubled M xfer roots conj keep positive d lxfer hpc R Y).submatrix (doubledSplit n) (doubledSplit n) *
      (pieceProj M xfer roots conj keep positive d lxfer hpc R x ⊗ₖ
        (1 : Matrix (strType q (doubledWord n)) (strType q (doubledWord n)) ℂ)).submatrix
          (doubledSplit n) (doubledSplit n) =
    ((pieceProj M xfer roots conj keep positive d lxfer hpc R x ⊗ₖ
        (1 : Matrix (strType q (doubledWord n)) (strType q (doubledWord n)) ℂ)) *
        afterDoubled M xfer roots conj keep positive d lxfer hpc R Y).submatrix (doubledSplit n) (doubledSplit n) := by
  rw [Matrix.submatrix_mul_equiv, Matrix.mul_assoc,
    ← chart_afterDoubled_comm M xfer roots conj keep positive d lxfer hpc R _
      (fun w => pieceProj_numRight_comm M xfer roots conj keep positive d lxfer hpc R x w) Y hY,
    ← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, pieceProj_idem, Matrix.one_mul]

/-- **The string of pieces absorbs the projection of one of its pieces**:
`T(U x V) (1_U ⊗ G_x ⊗ 1_V) = T(U x V)`. -/
theorem pieceString_mul_placeBetween_piece (x : Cs.X pieceSort) (V : List (Cs.X pieceSort)) :
    ∀ U : List (Cs.X pieceSort), PS (U ++ ([x] ++ V)) *
        placeBetween (cP) U [x] [x] V (pieceProj M xfer roots conj keep positive d lxfer hpc R x) =
      PS (U ++ ([x] ++ V))
  | [] => by
    show PS ([x] ++ V) * ((pieceProj M xfer roots conj keep positive d lxfer hpc R x ⊗ₖ
        (1 : Matrix (strType q (doubledWord V.length)) (strType q (doubledWord V.length)) ℂ)).submatrix
          (numSplit [x] V) (numSplit [x] V)) = PS ([x] ++ V)
    rw [numSplit_single_eq]
    exact pieceHead_absorb M xfer roots conj keep positive d lxfer hpc R x (PS V)
      (fun z => chart_pieceString_leftLinear M xfer roots conj keep positive d lxfer hpc R V z)
  | y :: U => by
    have hc := R.carrierPass_unitary (doubledCarrier M xfer roots conj keep positive d lxfer hpc)
    show ((pieceProj M xfer roots conj keep positive d lxfer hpc R y ⊗ₖ
        (1 : Matrix (strType q (doubledWord (U ++ ([x] ++ V)).length))
          (strType q (doubledWord (U ++ ([x] ++ V)).length)) ℂ)) *
        passOver (cP) (PS (U ++ ([x] ++ V)))).submatrix
          (doubledSplit (U ++ ([x] ++ V)).length) (doubledSplit (U ++ ([x] ++ V)).length) *
        (passOver (cP) (placeBetween (cP) U [x] [x] V
          (pieceProj M xfer roots conj keep positive d lxfer hpc R x))).submatrix
          (doubledSplit (U ++ ([x] ++ V)).length) (doubledSplit (U ++ ([x] ++ V)).length) = _
    rw [Matrix.submatrix_mul_equiv, Matrix.mul_assoc, passOver_mul hc.2,
      pieceString_mul_placeBetween_piece x V U]
    rfl

/-- **The vector of a cup at every cut along its string** (Lemma 15.76, the proof, one arc). -/
def ArcVecCup (O : OuterOpening (shoreFamily M)) : Prop :=
  ∀ x y : Cs.X pieceSort, ArcVecClaimC M xfer roots conj keep positive d lxfer hpc hper R O [x, y]
    ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ doubledCup)

/-- **The vector of a system of arcs followed by the projection of a piece** (Lemma 15.76, the proof): the string
of pieces already contains the projection, so the vector is unchanged. -/
theorem arcVecClaim_reader {e : Fin k → ℂ} {U V : List (Cs.X pieceSort)} (x : Cs.X pieceSort)
    {f : Matrix (Fin k × strType q (doubledWord (U ++ ([x] ++ V)).length)) (Fin k × strType q (doubledWord 0)) ℂ}
    (hf : ArcVecClaim M xfer roots conj keep positive d lxfer hpc hper R e (U ++ ([x] ++ V)) f) :
    ArcVecClaim M xfer roots conj keep positive d lxfer hpc hper R e (U ++ ([x] ++ V))
      (placeBetween (cP) U [x] [x] V (pieceProj M xfer roots conj keep positive d lxfer hpc R x) * f) := by
  obtain ⟨h, hh, hch⟩ := hf
  refine ⟨h, hh, ?_⟩
  set G := placeBetween (cP) U [x] [x] V (pieceProj M xfer roots conj keep positive d lxfer hpc R x)
  have h1 := pieceString_mul_placeBetween_piece M xfer roots conj keep positive d lxfer hpc R x V U
  have hT := chart_string_piece_herm M xfer roots conj keep positive d lxfer hpc R (U ++ ([x] ++ V))
  have h2 : Gᴴ * PS (U ++ ([x] ++ V)) = PS (U ++ ([x] ++ V)) := by
    have h3 := congrArg Matrix.conjTranspose h1
    rwa [Matrix.conjTranspose_mul, hT] at h3
  rw [hch, Matrix.conjTranspose_mul]
  calc _ = (leftMulR (frobRegAlg R) e ⊗ₖ (1 : Matrix (strType q (doubledWord (U ++ ([x] ++ V)).length))
          (strType q (doubledWord (U ++ ([x] ++ V)).length)) ℂ)) * (PS (U ++ ([x] ++ V)) * G) * (f * fᴴ) *
        (Gᴴ * PS (U ++ ([x] ++ V))) := by rw [h1, h2]
    _ = _ := by simp only [Matrix.mul_assoc]

/-- **An element of `𝒞` is a scalar on a cut** (Lemma 15.72(iii)): `e z = c e`. -/
theorem cut_inNumberedC_scalar (O : OuterOpening (shoreFamily M)) {kk e : Fin k → ℂ}
    (he : IsNumberedCutUnder M xfer roots conj keep positive d lxfer (partCFamily M xfer roots conj keep positive d hpc)
      R O kk e) {z : Fin k → ℂ}
    (hz : InNumberedC M xfer roots conj keep positive d lxfer (partCFamily M xfer roots conj keep positive d hpc) R O z) :
    ∃ c : ℂ, regAlgProd (frobRegAlg R) e z = c • e := by
  obtain ⟨heC, hes, hee, hek, he0, hmin⟩ := he
  have hself : IsNumberedCutUnder M xfer roots conj keep positive d lxfer
      (partCFamily M xfer roots conj keep positive d hpc) R O e e := by
    exact ⟨heC, hes, hee, hee, he0, hmin⟩
  obtain ⟨S, hS, -, -, hsc⟩ := numbered_cuts_under M xfer roots conj keep positive d lxfer
    (partCFamily M xfer roots conj keep positive d hpc) R O heC hes hee
  exact hsc e ((hS e).2 hself) z hz

/-- **The vector of a system of arcs cut by an element of `𝒞`** (Lemma 15.76, the proof): at a cut `e` the element
`z` is a scalar, so the vector is multiplied by a scalar. -/
theorem arcVecClaim_cut (O : OuterOpening (shoreFamily M)) {kk e : Fin k → ℂ}
    (he : IsNumberedCutUnder M xfer roots conj keep positive d lxfer (partCFamily M xfer roots conj keep positive d hpc)
      R O kk e) {Ms : List (Cs.X pieceSort)} {z : Fin k → ℂ}
    (hz : InNumberedC M xfer roots conj keep positive d lxfer (partCFamily M xfer roots conj keep positive d hpc) R O z)
    {f : Matrix (Fin k × strType q (doubledWord Ms.length)) (Fin k × strType q (doubledWord 0)) ℂ}
    (hfl : LeftLinStr (frobRegAlg R) (A := Ms) (B := []) f)
    (hf : ArcVecClaim M xfer roots conj keep positive d lxfer hpc hper R e Ms f) :
    ArcVecClaim M xfer roots conj keep positive d lxfer hpc hper R e Ms
      ((leftMulR (frobRegAlg R) z ⊗ₖ (1 : Matrix (strType q (doubledWord Ms.length)) _ ℂ)) * f) := by
  obtain ⟨h, hh, hch⟩ := hf
  have hAlg := inNumberedC_algebra M xfer roots conj keep positive d lxfer
    (partCFamily M xfer roots conj keep positive d hpc) R O
  set A := frobRegAlg R
  set zs := regAlgStar A z
  have hzs : InNumberedC M xfer roots conj keep positive d lxfer (partCFamily M xfer roots conj keep positive d hpc)
      R O zs := (hAlg.2.2.2.2.2.1 z hz).1
  have hadj : (leftMulR A z)ᴴ = leftMulR A zs := (hAlg.2.2.2.2.2.1 z hz).2.symm
  obtain ⟨c, hc⟩ := cut_inNumberedC_scalar M xfer roots conj keep positive d lxfer hpc R O he
    (hAlg.2.2.2.2.1 z zs hz hzs)
  refine ⟨c • h, Submodule.smul_mem _ _ hh, ?_⟩
  have hU : Uv (c • h) = c • Uv h := by
    unfold mapUnitVec
    rw [Matrix.smul_mulVec]
  rw [hU, ← pieceStringChartLinear_apply, map_smul, pieceStringChartLinear_apply, hch]
  set I := (1 : Matrix (strType q (doubledWord Ms.length)) (strType q (doubledWord Ms.length)) ℂ)
  set T := PS Ms
  have hT : ∀ w, T * (leftMulR A w ⊗ₖ I) = (leftMulR A w ⊗ₖ I) * T :=
    fun w => chart_pieceString_leftLinear M xfer roots conj keep positive d lxfer hpc R Ms w
  have hX : (f * fᴴ) * (leftMulR A zs ⊗ₖ I) = (leftMulR A zs ⊗ₖ I) * (f * fᴴ) := by
    have h1 : fᴴ * (leftMulR A zs ⊗ₖ I) =
        (leftMulR A zs ⊗ₖ (1 : Matrix (strType q (doubledWord 0)) (strType q (doubledWord 0)) ℂ)) * fᴴ := by
      have h2 := congrArg Matrix.conjTranspose (hfl z)
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker,
        Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, Matrix.conjTranspose_one, hadj] at h2
      exact h2
    rw [Matrix.mul_assoc, h1, ← Matrix.mul_assoc, ← hfl zs, Matrix.mul_assoc]
  have hL : ∀ w w', (leftMulR A w ⊗ₖ I) * (leftMulR A w' ⊗ₖ I) = leftMulR A (regAlgProd A w w') ⊗ₖ I := by
    intro w w'
    rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, leftMulR_regAlgProd A (frobRegAlg_assoc R)]
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, hadj]
  symm
  calc (leftMulR A e ⊗ₖ I) * T * ((leftMulR A z ⊗ₖ I) * f * (fᴴ * (leftMulR A zs ⊗ₖ I))) * T
      = (leftMulR A e ⊗ₖ I) * (T * (leftMulR A z ⊗ₖ I)) * ((f * fᴴ) * (leftMulR A zs ⊗ₖ I)) * T := by
        simp only [Matrix.mul_assoc]
    _ = ((leftMulR A e ⊗ₖ I) * ((leftMulR A z ⊗ₖ I) * (leftMulR A zs ⊗ₖ I))) * T * (f * fᴴ) * T := by
        rw [hT, hX]
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc T (leftMulR A zs ⊗ₖ I), hT]
        simp only [Matrix.mul_assoc]
    _ = c • ((leftMulR A e ⊗ₖ I) * T * (f * fᴴ) * T) := by
        rw [hL, hL, hc, leftMulR_smul', Matrix.smul_kronecker]
        simp only [Matrix.smul_mul]

/-- **Every system of labelled arcs has a vector at every cut along its string** (Lemma 15.76, the proof, by
induction on the arcs), given the vectors of systems side by side and enclosed. -/
theorem arcSystemM_arcVecClaimC (O : OuterOpening (shoreFamily M)) {Sc : (Fin k → ℂ) → Prop}
    (hSc : ∀ w, Sc w →
      InNumberedC M xfer roots conj keep positive d lxfer (partCFamily M xfer roots conj keep positive d hpc) R O w)
    (hS : ArcVecSide M xfer roots conj keep positive d lxfer hpc hper R O Sc)
    (hE : ArcVecEnclose M xfer roots conj keep positive d lxfer hpc hper R O Sc)
    (hcup : ArcVecCup M xfer roots conj keep positive d lxfer hpc hper R O)
    {Ms : List (Cs.X pieceSort)} {a} (ha : AS Sc (frobRegAlg R) Ms a) :
    ArcVecClaimC M xfer roots conj keep positive d lxfer hpc hper R O Ms a := by
  induction ha with
  | cup x y => exact hcup x y
  | side hf hg ihf ihg => exact hS hf hg ihf ihg
  | enclose hf hg ihf ihg => exact hE hf hg ihf ihg
  | reader x _ ih => exact fun he hch => arcVecClaim_reader M xfer roots conj keep positive d lxfer hpc hper R x (ih he hch)
  | @cut M' z f hz hf ih =>
    exact fun he hch => arcVecClaim_cut M xfer roots conj keep positive d lxfer hpc hper R O he (hSc z hz)
      (arcSystemM_printed_bimodule M xfer roots conj keep positive d lxfer hpc R (fun w hw => (hSc w hw).1) hf).2
      (ih he hch)

/-- **The projection of a system of labelled arcs is the chart of a map of the lifts** (Lemma 15.76, the proof): for a
system `a` of labelled arcs on a string `T_I` of pieces, cut by elements of `𝒞`, fixed by the pieces of `T_I`, with
`a^* a = ϰ` times a central projection `ẽ`, there is a map `h` of the calculus of the lifts at `ẽ` from the unit into
the word of `T_I` whose vector has the chart `E_arc = ϰ⁻¹ a a^*` at `ẽ`. -/
theorem arcSystemM_arcProj_vec (O : OuterOpening (shoreFamily M)) {Sc : (Fin k → ℂ) → Prop}
    (hSc : ∀ w, Sc w →
      InNumberedC M xfer roots conj keep positive d lxfer (partCFamily M xfer roots conj keep positive d hpc) R O w)
    {TI : List (Cs.X pieceSort)}
    {a : Matrix (Fin k × strType q (doubledWord TI.length)) (Fin k × strType q (doubledWord 0)) ℂ}
    (ha : ArcSystemM (cP) (pieceProj M xfer roots conj keep positive d lxfer hpc R) Sc (frobRegAlg R) TI a)
    (hfix : pieceString M xfer roots conj keep positive d lxfer hpc R TI * a = a)
    {κ : ℂ} (hκ : κ ≠ 0) {kk et : Fin k → ℂ}
    (het : IsNumberedCutUnder M xfer roots conj keep positive d lxfer (partCFamily M xfer roots conj keep positive d hpc)
      R O kk et)
    (haa : aᴴ * a = κ • (leftMulR (frobRegAlg R) et ⊗ₖ
      (1 : Matrix (strType q (doubledWord 0)) (strType q (doubledWord 0)) ℂ)))
    {et' : Fin k → ℂ} (hch : WordChain M xfer roots conj keep positive d lxfer hpc R O TI et et')
    (hS : ArcVecSide M xfer roots conj keep positive d lxfer hpc hper R O Sc)
    (hE : ArcVecEnclose M xfer roots conj keep positive d lxfer hpc hper R O Sc)
    (hcup : ArcVecCup M xfer roots conj keep positive d lxfer hpc hper R O) :
    ∃ h ∈ (Kc et).maps [] (zw TI.length), Ch et TI (Uv h) = κ⁻¹ • (a * aᴴ) := by
  obtain ⟨h, hh, hch⟩ := arcSystemM_arcVecClaimC M xfer roots conj keep positive d lxfer hpc hper R O hSc hS hE hcup ha het hch
  refine ⟨κ⁻¹ • h, Submodule.smul_mem _ _ hh, ?_⟩
  have hU : Uv (κ⁻¹ • h) = κ⁻¹ • Uv h := by
    unfold mapUnitVec
    rw [Matrix.smul_mulVec]
  rw [hU, ← pieceStringChartLinear_apply, map_smul, pieceStringChartLinear_apply, hch]
  congr 1
  set L := leftMulR (frobRegAlg R) et
  have hL := (arcSystemM_printed_bimodule M xfer roots conj keep positive d lxfer hpc R
    (fun w hw => (hSc w hw).1) ha).2 et
  have hLs : Lᴴ = L := by
    rw [frobRegAlg_leftMulR_adj R et, het.2.1]
  have hLL : L * L = L := by
    rw [show L * L = leftMulR (frobRegAlg R) (regAlgProd (frobRegAlg R) et et) from
      (leftMulR_regAlgProd (frobRegAlg R) (frobRegAlg_assoc R) et et).symm, het.2.2.1]
  set L0 := L ⊗ₖ (1 : Matrix (strType q (doubledWord 0)) (strType q (doubledWord 0)) ℂ)
  have hL0s : L0ᴴ = L0 := by rw [Matrix.conjTranspose_kronecker, hLs, Matrix.conjTranspose_one]
  have hL0L0 : L0 * L0 = L0 := by rw [← Matrix.mul_kronecker_mul, hLL, Matrix.one_mul]
  have haL : a * L0 = a := by
    have e1 : (a - a * L0)ᴴ * (a - a * L0) = aᴴ * a - aᴴ * a * L0 - L0 * (aᴴ * a) + L0 * (aᴴ * a) * L0 := by
      rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, hL0s, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub,
        Matrix.mul_assoc L0 aᴴ (a * L0), ← Matrix.mul_assoc aᴴ a L0, ← Matrix.mul_assoc L0 (aᴴ * a) L0,
        Matrix.mul_assoc L0 aᴴ a]
      abel
    have h0 : (a - a * L0)ᴴ * (a - a * L0) = 0 := by
      rw [e1, haa]
      simp only [Matrix.smul_mul, Matrix.mul_smul, hL0L0]
      abel
    exact (sub_eq_zero.mp (Matrix.conjTranspose_mul_self_eq_zero.mp h0)).symm
  have hT := chart_string_piece_herm M xfer roots conj keep positive d lxfer hpc R TI
  have haT : aᴴ * PS TI = aᴴ := by
    rw [← hT, ← Matrix.conjTranspose_mul, hfix]
  calc (L ⊗ₖ (1 : Matrix (strType q (doubledWord TI.length)) (strType q (doubledWord TI.length)) ℂ)) * PS TI *
        (a * aᴴ) * PS TI
      = (L ⊗ₖ (1 : Matrix (strType q (doubledWord TI.length)) (strType q (doubledWord TI.length)) ℂ)) *
          (PS TI * a) * (aᴴ * PS TI) := by simp only [Matrix.mul_assoc]
    _ = a * aᴴ := by rw [hfix, haT, hL, haL]

/-- **The same with the projection onto the product of the algebras of the letters** (Lemma 15.76, the proof): when
the chart at `ẽ` factors through the projection `P` onto `𝖠₁ ⊗_𝒩 ⋯ ⊗_𝒩 𝖠_N`, the vector of `P h` has the chart
`E_arc`, `h` a map of the calculus at `ẽ` from the unit. -/
theorem arcSystemM_arcProj_vec_proj (O : OuterOpening (shoreFamily M)) {Sc : (Fin k → ℂ) → Prop}
    (hSc : ∀ w, Sc w →
      InNumberedC M xfer roots conj keep positive d lxfer (partCFamily M xfer roots conj keep positive d hpc) R O w)
    {TI : List (Cs.X pieceSort)}
    {a : Matrix (Fin k × strType q (doubledWord TI.length)) (Fin k × strType q (doubledWord 0)) ℂ}
    (ha : ArcSystemM (cP) (pieceProj M xfer roots conj keep positive d lxfer hpc R) Sc (frobRegAlg R) TI a)
    (hfix : pieceString M xfer roots conj keep positive d lxfer hpc R TI * a = a)
    {κ : ℂ} (hκ : κ ≠ 0) {kk et : Fin k → ℂ}
    (het : IsNumberedCutUnder M xfer roots conj keep positive d lxfer (partCFamily M xfer roots conj keep positive d hpc)
      R O kk et)
    (haa : aᴴ * a = κ • (leftMulR (frobRegAlg R) et ⊗ₖ
      (1 : Matrix (strType q (doubledWord 0)) (strType q (doubledWord 0)) ℂ)))
    {et' : Fin k → ℂ} (hch : WordChain M xfer roots conj keep positive d lxfer hpc R O TI et et')
    (hS : ArcVecSide M xfer roots conj keep positive d lxfer hpc hper R O Sc)
    (hE : ArcVecEnclose M xfer roots conj keep positive d lxfer hpc hper R O Sc)
    (hcup : ArcVecCup M xfer roots conj keep positive d lxfer hpc hper R O)
    (p : Fin TI.length → Cs.X centreSortJ × Cs.X centreSortJ)
    (hfac : ∀ v, Ch et TI (stringDomainProj M xfer roots conj keep positive d lxfer hpc R et TI.length p *ᵥ v) =
      Ch et TI v) :
    ∃ h ∈ (Kc et).maps [] (zw TI.length),
      Ch et TI (Uv (stringDomainProj M xfer roots conj keep positive d lxfer hpc R et TI.length p * h)) =
        κ⁻¹ • (a * aᴴ) := by
  obtain ⟨h, hh, hch⟩ := arcSystemM_arcProj_vec M xfer roots conj keep positive d lxfer hpc hper R O hSc ha hfix hκ het haa hch hS hE hcup
  refine ⟨h, hh, ?_⟩
  have e : Uv (stringDomainProj M xfer roots conj keep positive d lxfer hpc R et TI.length p * h) =
      stringDomainProj M xfer roots conj keep positive d lxfer hpc R et TI.length p *ᵥ Uv h := by
    unfold mapUnitVec
    rw [Matrix.mulVec_mulVec]
  rw [e, hfac, hch]

end SymPlGH.Paper.Section15Steps
