module

public import SymPlGH.Paper.Section15PiecesT3_1572MatrixForm
public import SymPlGH.Paper.Section15PiecesT3_1572OmegaGap
public import SymPlGH.Paper.Section15Lemma1575StringProductMap

/-!
# Lemma 15.76 (T3): the reading of the inserted vector, for a vector of `T_I` that is a map of the calculus

The vector `x′` of `T_I` inserted in the gap is a map of the calculus at the cut `e`, a combination of the cuts of
maps of the lifts; what the reading of the inserted vector uses of it is that it commutes with the two actions of `𝒩`.

* `cutLiftCalc_actions_comm`: a map of the calculus at a central cut commutes with the left and with the right actions;
* `insVec_reading_of_comm`: **the matrix at `e` of the inserted vector `(1 ⊗ z ⊗ 1) x` is `(1 ⊗ φ ⊗ 1) ω(x)`** for a
  vector `z` of `T_I` whose column commutes with the two actions;
* `insVec_reading_of_mem`: the same for a vector `z` whose column is a map of the calculus at the central cut `e`;
* `lemma_15_76_iv_of_family_comm`, `lemma_15_76_iv_of_family_mem`: **the matrix form of Lemma 15.76** for such a vector.

Paper: Lemma 15.76 (T3); Lemma 15.75 (T2e); Theorem 13.32.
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
local notation "Z₀" => zeroAlgPairBundle M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "zw" => zeroWord M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "LL" => liftL M xfer roots conj keep positive d hpc

variable {Cs : (Fp).Coords} {k : ℕ} (R : Cs.FrameResolution k)

set_option quotPrecheck false in
set_option hygiene false in
local notation "Lf" => wordLeft M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "Rt" => wordRight M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "LWP" => liftWordProd M xfer roots conj keep positive d lxfer hpc R

variable {e : Fin k → ℂ}

set_option quotPrecheck false in
set_option hygiene false in
local notation "VC" => vecCol M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "CL" => cutLiftCalc M xfer roots conj keep positive d lxfer hpc hper R e

/-- **A map of the calculus at a central cut commutes with the two actions of `𝒩`**: with the left actions `L_z ⊗ 1`
and with the right actions through the passages. -/
theorem cutLiftCalc_actions_comm (hcen : RegAlgCentral (frobRegAlg R) e)
    {U U' : List (LiftObj M xfer roots conj keep positive d hpc)} {h : Matrix (LL k U') (LL k U) ℂ}
    (hh : h ∈ (CL).maps U U') :
    (∀ z, h * Lf U z = Lf U' z * h) ∧ ∀ z, h * Rt U z = Rt U' z * h :=
  ⟨cutLiftCalc_comm_wordLeft M xfer roots conj keep positive d lxfer hpc hper R hcen hh,
    cutLiftCalc_comm_wordRight M xfer roots conj keep positive d lxfer hpc hper R hh⟩


/-- **The matrix at a cut of the inserted vector** (Lemma 15.76): for a cut `e` (`e e = e`, its two actions equal
on the lifts of words), signed coordinates `K` of the calculus of the lifts at `e`, a vector `x` of the word of
`T₁ T₂` whose column is a map of the calculus, and a vector `z` of the word of `T_I` whose column commutes with the
two actions of `𝒩` and whose column in the coordinates carried along `T₁` is `φ`, the matrix of the vector `(1 ⊗ z ⊗ 1) x` is
`(1 ⊗ φ ⊗ 1) ω(x)`. -/
theorem insVec_reading_of_comm (he : regAlgProd (frobRegAlg R) e e = e) (hact : ∀ U, Rt U e = Lf U e)
    (K : CutSignedCoords CL)
    (hprod : ∀ {X X' Y Y' : List (LiftObj M xfer roots conj keep positive d hpc)}
      (f : Matrix (LL k X') (LL k X) ℂ) (g : Matrix (LL k Y') (LL k Y) ℂ),
      f ∈ (CL).maps X X' → g ∈ (CL).maps Y Y' → LWP f g ∈ (CL).maps (X ++ Y) (X' ++ Y'))
    {ι : Type} {T₁ TI T₂ : List ι} (x : LL k (zw (T₁ ++ T₂).length) → ℂ) (z : LL k (zw TI.length) → ℂ)
    (φ : Matrix (K.S (zw TI.length)) (K.S []) ℂ)
    (hφ : CarriedColumn M xfer roots conj keep positive d lxfer hpc hper R K T₁ TI z φ)
    (hx : VC _ x ∈ (CL).maps [] (zw (T₁ ++ T₂).length))
    (hzl : ∀ a, VC _ z * Lf [] a = Lf (zw TI.length) a * VC _ z)
    (hzr : ∀ a, VC _ z * Rt [] a = Rt (zw TI.length) a * VC _ z)
    (hF : LWP (Lf (zw T₁.length) e) (VC _ z) ∈ (CL).maps (zw T₁.length ++ []) (zw T₁.length ++ zw TI.length)) :
    K.ω [] (zw (T₁ ++ (TI ++ T₂)).length)
        (VC _ (insVec M xfer roots conj keep positive d lxfer hpc R T₁ TI T₂ x z)) =
      midCol M xfer roots conj keep positive d lxfer hpc hper R K T₁ TI T₂ φ *
        K.ω [] (zw (T₁ ++ T₂).length) (VC _ x) := by
  have h3 := zeroWord_split3 M xfer roots conj keep positive d hpc T₁ TI T₂
  have h2 := zeroWord_split2 M xfer roots conj keep positive d hpc T₁ T₂
  have h3L := zeroWord_split3L M xfer roots conj keep positive d hpc T₁ TI T₂
  have h2L := zeroWord_split2L M xfer roots conj keep positive d hpc T₁ T₂
  -- the placement commutes with the left actions
  have hPl : ∀ a, placeMid M xfer roots conj keep positive d lxfer hpc R T₁ TI T₂ (VC _ z) *
      Lf (zw (T₁ ++ T₂).length) a =
        Lf (zw (T₁ ++ (TI ++ T₂)).length) a * placeMid M xfer roots conj keep positive d lxfer hpc R T₁ TI T₂ (VC _ z) := by
    intro a
    unfold placeMid
    refine wordLeft_cast_comm M xfer roots conj keep positive d lxfer hpc R h3 h2 _ a ?_
    exact liftWordProd_wordLeft M xfer roots conj keep positive d lxfer hpc R
      (fun z => by rw [Matrix.one_mul, Matrix.mul_one]) (fun w => by rw [Matrix.one_mul, Matrix.mul_one])
      (fun z => liftWordProd_wordLeft M xfer roots conj keep positive d lxfer hpc R hzl hzr
        (fun z => by rw [Matrix.one_mul, Matrix.mul_one]) z) a
  have hPv : ∀ a, (placeMid M xfer roots conj keep positive d lxfer hpc R T₁ TI T₂ (VC _ z) * VC _ x) * Lf [] a =
      Lf _ a * (placeMid M xfer roots conj keep positive d lxfer hpc R T₁ TI T₂ (VC _ z) * VC _ x) := by
    intro a
    rw [Matrix.mul_assoc, vecCol_leftLinear, ← Matrix.mul_assoc, hPl, Matrix.mul_assoc]
  have hins : insVec M xfer roots conj keep positive d lxfer hpc R T₁ TI T₂ x z =
      (placeMid M xfer roots conj keep positive d lxfer hpc R T₁ TI T₂ (VC _ z) * VC _ x) *ᵥ
        unitVecNil M xfer roots conj keep positive d lxfer hpc R := by
    funext p
    simp only [insVec, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
      sum_wordL_nil M xfer roots conj keep positive d hpc, unitVecNil]
  have h1 : VC _ (insVec M xfer roots conj keep positive d lxfer hpc R T₁ TI T₂ x z) =
      placeMid M xfer roots conj keep positive d lxfer hpc R T₁ TI T₂ (VC _ z) * VC _ x := by
    rw [hins]
    exact vecCol_unit_eq M xfer roots conj keep positive d lxfer hpc R _ hPv
  have hv := cutLiftCalc_cut_mul M xfer roots conj keep positive d lxfer hpc hper R he hx
  have h12 : placeMid M xfer roots conj keep positive d lxfer hpc R T₁ TI T₂ (VC _ z) * VC _ x =
      (LWP (LWP (Lf (zw T₁.length) e) (VC _ z)) (Lf (zw T₂.length) e)).submatrix
        (liftCast M xfer roots conj keep positive d hpc h3L) (liftCast M xfer roots conj keep positive d hpc h2L) *
        VC _ x :=
    placeMid_core_cast M xfer roots conj keep positive d lxfer hpc R hact h3 h2 h3L h2L (VC _ z) hzl hzr _ hv
  have hC0 := hprod _ _ hF (cutLiftCalc_idm_mem M xfer roots conj keep positive d lxfer hpc hper R e (zw T₂.length))
  have hC : (LWP (LWP (Lf (zw T₁.length) e) (VC _ z)) (Lf (zw T₂.length) e)).submatrix
        (liftCast M xfer roots conj keep positive d hpc h3L) (liftCast M xfer roots conj keep positive d hpc h2L) ∈
      (CL).maps (zw (T₁ ++ T₂).length) (zw (T₁ ++ (TI ++ T₂)).length) :=
    maps_cast h2L.symm h3L.symm hC0
  have hωC : K.ω (zw (T₁ ++ T₂).length) (zw (T₁ ++ (TI ++ T₂)).length)
      ((LWP (LWP (Lf (zw T₁.length) e) (VC _ z)) (Lf (zw T₂.length) e)).submatrix
        (liftCast M xfer roots conj keep positive d hpc h3L) (liftCast M xfer roots conj keep positive d hpc h2L)) =
      (K.ω _ _ (LWP (LWP (Lf (zw T₁.length) e) (VC _ z)) (Lf (zw T₂.length) e))).submatrix
        (Equiv.cast (congrArg K.S h3L)) (Equiv.cast (congrArg K.S h2L)) :=
    omega_cast K h2L.symm h3L.symm _
  have hωprod : K.ω ((zw T₁.length ++ []) ++ zw T₂.length) ((zw T₁.length ++ zw TI.length) ++ zw T₂.length)
      (LWP (LWP (Lf (zw T₁.length) e) (VC _ z)) (Lf (zw T₂.length) e)) =
      ((((1 : Matrix (K.S (zw T₁.length)) (K.S (zw T₁.length)) ℂ) ⊗ₖ φ).submatrix
        (K.split (zw T₁.length) (zw TI.length)) (K.split (zw T₁.length) [])) ⊗ₖ
          (1 : Matrix (K.S (zw T₂.length)) (K.S (zw T₂.length)) ℂ)).submatrix
        (K.split (zw T₁.length ++ zw TI.length) (zw T₂.length)) (K.split (zw T₁.length ++ []) (zw T₂.length)) := by
    have hp := K.prod _ _ hF (cutLiftCalc_idm_mem M xfer roots conj keep positive d lxfer hpc hper R e (zw T₂.length))
    have hφ' := hφ
    unfold CarriedColumn at hφ'
    rw [hφ', K.id] at hp
    exact hp
  rw [h1, h12, K.comp _ _ hx hC, hωC, hωprod]
  rfl


/-- **The matrix at a cut of the inserted vector, for a map of the calculus** (Lemma 15.76): as
`insVec_reading_of_comm`, for a vector `z` of the word of `T_I` whose column is a map of the calculus at the central
cut `e`. -/
theorem insVec_reading_of_mem (he : regAlgProd (frobRegAlg R) e e = e) (hcen : RegAlgCentral (frobRegAlg R) e)
    (hact : ∀ U, Rt U e = Lf U e)
    (K : CutSignedCoords CL)
    (hprod : ∀ {X X' Y Y' : List (LiftObj M xfer roots conj keep positive d hpc)}
      (f : Matrix (LL k X') (LL k X) ℂ) (g : Matrix (LL k Y') (LL k Y) ℂ),
      f ∈ (CL).maps X X' → g ∈ (CL).maps Y Y' → LWP f g ∈ (CL).maps (X ++ Y) (X' ++ Y'))
    {ι : Type} {T₁ TI T₂ : List ι} (x : LL k (zw (T₁ ++ T₂).length) → ℂ) (z : LL k (zw TI.length) → ℂ)
    (φ : Matrix (K.S (zw TI.length)) (K.S []) ℂ)
    (hφ : CarriedColumn M xfer roots conj keep positive d lxfer hpc hper R K T₁ TI z φ)
    (hx : VC _ x ∈ (CL).maps [] (zw (T₁ ++ T₂).length))
    (hz : VC _ z ∈ (CL).maps [] (zw TI.length))
    (hF : LWP (Lf (zw T₁.length) e) (VC _ z) ∈ (CL).maps (zw T₁.length ++ []) (zw T₁.length ++ zw TI.length)) :
    K.ω [] (zw (T₁ ++ (TI ++ T₂)).length)
        (VC _ (insVec M xfer roots conj keep positive d lxfer hpc R T₁ TI T₂ x z)) =
      midCol M xfer roots conj keep positive d lxfer hpc hper R K T₁ TI T₂ φ *
        K.ω [] (zw (T₁ ++ T₂).length) (VC _ x) :=
  insVec_reading_of_comm M xfer roots conj keep positive d lxfer hpc hper R he hact K hprod x z φ hφ hx
    (cutLiftCalc_actions_comm M xfer roots conj keep positive d lxfer hpc hper R hcen hz).1
    (cutLiftCalc_actions_comm M xfer roots conj keep positive d lxfer hpc hper R hcen hz).2 hF

variable {u : (Z₀).L → ℂ}

set_option maxHeartbeats 1000000 in
/-- **Lemma 15.76 ((T3) insertion), the matrix form**, at the family of Lemma 15.67(a), from the family statement
`Lemma1576Family` (clauses (i) and (ii)), for a vector `x′` of `T_I` carried along `T₁` whose column commutes with the
two actions of `𝒩`: for every vector `x` of `T₁ T₂` at `e` (the vector of `X`), the vector of
`ins(X) = (1 ⊗ a ⊗ 1) X (1 ⊗ a^* ⊗ 1)` is `ϰ` times the inserted vector `x″`, and the matrix at `e` of that vector is
`ϰ (ψψ^* ⊗ ω_e(X))`, carried to the order of the points by the signed exchanges. -/
theorem lemma_15_76_iv_of_family_comm (O : OuterOpening (shoreFamily M)) {K : CutSignedCoords CL}
    (hfam : Lemma1576Family M xfer roots conj keep positive d lxfer hpc hper R (u := u) O)
    {Sc : (Fin k → ℂ) → Prop}
    (hSc : ∀ w, Sc w → InNumberedC M xfer roots conj keep positive d lxfer
      (partCFamily M xfer roots conj keep positive d hpc) R O w)
    {TI : List (Cs.X pieceSort)}
    {a : Matrix (Fin k × strType q (doubledWord TI.length)) (Fin k × strType q (doubledWord 0)) ℂ}
    (ha : ArcSystemM (R.carrierPass (doubledCarrier M xfer roots conj keep positive d lxfer hpc))
      (pieceProj M xfer roots conj keep positive d lxfer hpc R) Sc (frobRegAlg R) TI a)
    (hΘ : pieceString M xfer roots conj keep positive d lxfer hpc R TI * a = a)
    {κ : ℂ} (hκ : κ ≠ 0) {et : Fin k → ℂ}
    (he : IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R e)
    (hea : leftMulR (frobRegAlg R) e ⊗ₖ (1 : Matrix (Z₀).L (Z₀).L ℂ) =
      SymPlGH.Paper.numberedRightAct (frobRegAlg R)
        (frobRefPass R (bundleJointCarrier lxfer (partCFamily M xfer roots conj keep positive d hpc) (Z₀))) e)
    (het : IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R et)
    (haa : aᴴ * a = κ • (leftMulR (frobRegAlg R) et ⊗ₖ
      (1 : Matrix (strType q (doubledWord 0)) (strType q (doubledWord 0)) ℂ)))
    {z : LL k (zw TI.length) → ℂ}
    (hz : pieceStringChart M xfer roots conj keep positive d lxfer hpc R et TI z = κ⁻¹ • (a * aᴴ))
    (T₁ T₂ : List (Cs.X pieceSort)) (x' : LL k (zw TI.length) → ℂ)
    (hrun : (leftMulR (frobRegAlg R) e ⊗ₖ
        (1 : Matrix (strType q (doubledWord T₁.length)) (strType q (doubledWord T₁.length)) ℂ)) *
        pieceString M xfer roots conj keep positive d lxfer hpc R T₁ =
      pieceString M xfer roots conj keep positive d lxfer hpc R T₁ *
        numRightString M xfer roots conj keep positive d lxfer hpc R T₁.length et)
    (hT : pieceStringChart M xfer roots conj keep positive d lxfer hpc R e (T₁ ++ (TI ++ T₂))
        (insVec M xfer roots conj keep positive d lxfer hpc R T₁ TI T₂
          (chartPure (frobRegAlg R).unit (stringUnitVec M xfer roots conj keep positive d hpc u (T₁ ++ T₂).length)) x') =
      (leftMulR (frobRegAlg R) e ⊗ₖ
          (1 : Matrix (strType q (doubledWord (T₁ ++ (TI ++ T₂)).length))
            (strType q (doubledWord (T₁ ++ (TI ++ T₂)).length)) ℂ)) *
        pieceString M xfer roots conj keep positive d lxfer hpc R (T₁ ++ (TI ++ T₂)) *
        placeBetween (R.carrierPass (doubledCarrier M xfer roots conj keep positive d lxfer hpc)) T₁ TI TI T₂
          (pieceStringChart M xfer roots conj keep positive d lxfer hpc R et TI z))
    (hee : regAlgProd (frobRegAlg R) e e = e)
    (hact : ∀ U, wordRight M xfer roots conj keep positive d lxfer hpc R U e =
      wordLeft M xfer roots conj keep positive d lxfer hpc R U e)
    (hprod : ∀ {X X' Y Y' : List (LiftObj M xfer roots conj keep positive d hpc)}
      (f : Matrix (LL k X') (LL k X) ℂ) (g : Matrix (LL k Y') (LL k Y) ℂ),
      f ∈ (CL).maps X X' → g ∈ (CL).maps Y Y' →
      liftWordProd M xfer roots conj keep positive d lxfer hpc R f g ∈ (CL).maps (X ++ Y) (X' ++ Y'))
    (x : LL k (zw (T₁ ++ T₂).length) → ℂ) (φ : Matrix (K.S (zw TI.length)) (K.S []) ℂ)
    (hφ : CarriedColumn M xfer roots conj keep positive d lxfer hpc hper R K T₁ TI x' φ)
    (hx : vecCol M xfer roots conj keep positive d lxfer hpc R _ x ∈ (CL).maps [] (zw (T₁ ++ T₂).length))
    (hzl : ∀ a, vecCol M xfer roots conj keep positive d lxfer hpc R _ x' * wordLeft M xfer roots conj keep positive d lxfer hpc R [] a =
      wordLeft M xfer roots conj keep positive d lxfer hpc R (zw TI.length) a * vecCol M xfer roots conj keep positive d lxfer hpc R _ x')
    (hzr : ∀ a, vecCol M xfer roots conj keep positive d lxfer hpc R _ x' * wordRight M xfer roots conj keep positive d lxfer hpc R [] a =
      wordRight M xfer roots conj keep positive d lxfer hpc R (zw TI.length) a * vecCol M xfer roots conj keep positive d lxfer hpc R _ x')
    (hF : liftWordProd M xfer roots conj keep positive d lxfer hpc R
        (wordLeft M xfer roots conj keep positive d lxfer hpc R (zw T₁.length) e)
        (vecCol M xfer roots conj keep positive d lxfer hpc R _ x') ∈
      (CL).maps (zw T₁.length ++ []) (zw T₁.length ++ zw TI.length))
    (B₁ : ZeroWordReading M xfer roots conj keep positive d lxfer hpc hper R K T₁.length)
    (BI : ZeroWordReading M xfer roots conj keep positive d lxfer hpc hper R K TI.length)
    (B₂ : ZeroWordReading M xfer roots conj keep positive d lxfer hpc hper R K T₂.length)
    (ψ : BI.W → ℂ)
    (hψ : ZeroWordReading.read M xfer roots conj keep positive d lxfer hpc hper BI
        (unitColVec M xfer roots conj keep positive d lxfer hpc hper φ) = Matrix.vecMulVec ψ (star ψ)) :
    insM (R.carrierPass (doubledCarrier M xfer roots conj keep positive d lxfer hpc)) T₁ TI T₂ a
        (pieceStringChart M xfer roots conj keep positive d lxfer hpc R e (T₁ ++ T₂) x) =
      κ • pieceStringChart M xfer roots conj keep positive d lxfer hpc R e (T₁ ++ (TI ++ T₂))
        (insVec M xfer roots conj keep positive d lxfer hpc R T₁ TI T₂ x x') ∧
    readTriple M xfer roots conj keep positive d lxfer hpc hper T₁ TI T₂ B₁ BI B₂
        (unitColVec M xfer roots conj keep positive d lxfer hpc hper
          (K.ω [] (zw (T₁ ++ (TI ++ T₂)).length)
            (vecCol M xfer roots conj keep positive d lxfer hpc R _
              (κ • insVec M xfer roots conj keep positive d lxfer hpc R T₁ TI T₂ x x')))) =
      κ • gapSigned BI.par B₂.par
        (readPair M xfer roots conj keep positive d lxfer hpc hper T₁ T₂ B₁ B₂
          (unitColVec M xfer roots conj keep positive d lxfer hpc hper
            (K.ω [] (zw (T₁ ++ T₂).length) (vecCol M xfer roots conj keep positive d lxfer hpc R _ x))))
        (Matrix.vecMulVec ψ (star ψ)) := by
  obtain ⟨-, hii, -⟩ := hfam hSc ha hΘ hκ he hea het haa hz T₁ T₂ x' hrun hT
  refine ⟨hii x, ?_⟩
  have hcol := insVec_reading_of_comm M xfer roots conj keep positive d lxfer hpc hper R hee hact K hprod x x' φ hφ hx hzl hzr hF
  rw [vecCol_smul, LinearMap.map_smul, hcol, readTriple_smul, ← hψ]
  congr 1
  exact readTriple_midCol M xfer roots conj keep positive d lxfer hpc hper T₁ TI T₂ B₁ BI B₂ φ
    (fun ⟨a₁⟩ sI t h => carriedColumn_par M xfer roots conj keep positive d lxfer hpc hper T₁ TI x' φ hφ hF a₁ sI t h)
    _

set_option maxHeartbeats 1000000 in
/-- **Lemma 15.76 ((T3) insertion), the matrix form**, as `lemma_15_76_iv_of_family_comm`, for a vector `x′` of `T_I`
whose column is a map of the calculus at the cut `e`. -/
theorem lemma_15_76_iv_of_family_mem (O : OuterOpening (shoreFamily M)) {K : CutSignedCoords CL}
    (hfam : Lemma1576Family M xfer roots conj keep positive d lxfer hpc hper R (u := u) O)
    {Sc : (Fin k → ℂ) → Prop}
    (hSc : ∀ w, Sc w → InNumberedC M xfer roots conj keep positive d lxfer
      (partCFamily M xfer roots conj keep positive d hpc) R O w)
    {TI : List (Cs.X pieceSort)}
    {a : Matrix (Fin k × strType q (doubledWord TI.length)) (Fin k × strType q (doubledWord 0)) ℂ}
    (ha : ArcSystemM (R.carrierPass (doubledCarrier M xfer roots conj keep positive d lxfer hpc))
      (pieceProj M xfer roots conj keep positive d lxfer hpc R) Sc (frobRegAlg R) TI a)
    (hΘ : pieceString M xfer roots conj keep positive d lxfer hpc R TI * a = a)
    {κ : ℂ} (hκ : κ ≠ 0) {et : Fin k → ℂ}
    (he : IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R e)
    (hea : leftMulR (frobRegAlg R) e ⊗ₖ (1 : Matrix (Z₀).L (Z₀).L ℂ) =
      SymPlGH.Paper.numberedRightAct (frobRegAlg R)
        (frobRefPass R (bundleJointCarrier lxfer (partCFamily M xfer roots conj keep positive d hpc) (Z₀))) e)
    (het : IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R et)
    (haa : aᴴ * a = κ • (leftMulR (frobRegAlg R) et ⊗ₖ
      (1 : Matrix (strType q (doubledWord 0)) (strType q (doubledWord 0)) ℂ)))
    {z : LL k (zw TI.length) → ℂ}
    (hz : pieceStringChart M xfer roots conj keep positive d lxfer hpc R et TI z = κ⁻¹ • (a * aᴴ))
    (T₁ T₂ : List (Cs.X pieceSort)) (x' : LL k (zw TI.length) → ℂ)
    (hrun : (leftMulR (frobRegAlg R) e ⊗ₖ
        (1 : Matrix (strType q (doubledWord T₁.length)) (strType q (doubledWord T₁.length)) ℂ)) *
        pieceString M xfer roots conj keep positive d lxfer hpc R T₁ =
      pieceString M xfer roots conj keep positive d lxfer hpc R T₁ *
        numRightString M xfer roots conj keep positive d lxfer hpc R T₁.length et)
    (hT : pieceStringChart M xfer roots conj keep positive d lxfer hpc R e (T₁ ++ (TI ++ T₂))
        (insVec M xfer roots conj keep positive d lxfer hpc R T₁ TI T₂
          (chartPure (frobRegAlg R).unit (stringUnitVec M xfer roots conj keep positive d hpc u (T₁ ++ T₂).length)) x') =
      (leftMulR (frobRegAlg R) e ⊗ₖ
          (1 : Matrix (strType q (doubledWord (T₁ ++ (TI ++ T₂)).length))
            (strType q (doubledWord (T₁ ++ (TI ++ T₂)).length)) ℂ)) *
        pieceString M xfer roots conj keep positive d lxfer hpc R (T₁ ++ (TI ++ T₂)) *
        placeBetween (R.carrierPass (doubledCarrier M xfer roots conj keep positive d lxfer hpc)) T₁ TI TI T₂
          (pieceStringChart M xfer roots conj keep positive d lxfer hpc R et TI z))
    (hee : regAlgProd (frobRegAlg R) e e = e)
    (hact : ∀ U, wordRight M xfer roots conj keep positive d lxfer hpc R U e =
      wordLeft M xfer roots conj keep positive d lxfer hpc R U e)
    (hprod : ∀ {X X' Y Y' : List (LiftObj M xfer roots conj keep positive d hpc)}
      (f : Matrix (LL k X') (LL k X) ℂ) (g : Matrix (LL k Y') (LL k Y) ℂ),
      f ∈ (CL).maps X X' → g ∈ (CL).maps Y Y' →
      liftWordProd M xfer roots conj keep positive d lxfer hpc R f g ∈ (CL).maps (X ++ Y) (X' ++ Y'))
    (x : LL k (zw (T₁ ++ T₂).length) → ℂ) (φ : Matrix (K.S (zw TI.length)) (K.S []) ℂ)
    (hφ : CarriedColumn M xfer roots conj keep positive d lxfer hpc hper R K T₁ TI x' φ)
    (hx : vecCol M xfer roots conj keep positive d lxfer hpc R _ x ∈ (CL).maps [] (zw (T₁ ++ T₂).length))
    (hzm : vecCol M xfer roots conj keep positive d lxfer hpc R _ x' ∈ (CL).maps [] (zw TI.length))
    (hF : liftWordProd M xfer roots conj keep positive d lxfer hpc R
        (wordLeft M xfer roots conj keep positive d lxfer hpc R (zw T₁.length) e)
        (vecCol M xfer roots conj keep positive d lxfer hpc R _ x') ∈
      (CL).maps (zw T₁.length ++ []) (zw T₁.length ++ zw TI.length))
    (B₁ : ZeroWordReading M xfer roots conj keep positive d lxfer hpc hper R K T₁.length)
    (BI : ZeroWordReading M xfer roots conj keep positive d lxfer hpc hper R K TI.length)
    (B₂ : ZeroWordReading M xfer roots conj keep positive d lxfer hpc hper R K T₂.length)
    (ψ : BI.W → ℂ)
    (hψ : ZeroWordReading.read M xfer roots conj keep positive d lxfer hpc hper BI
        (unitColVec M xfer roots conj keep positive d lxfer hpc hper φ) = Matrix.vecMulVec ψ (star ψ)) :
    insM (R.carrierPass (doubledCarrier M xfer roots conj keep positive d lxfer hpc)) T₁ TI T₂ a
        (pieceStringChart M xfer roots conj keep positive d lxfer hpc R e (T₁ ++ T₂) x) =
      κ • pieceStringChart M xfer roots conj keep positive d lxfer hpc R e (T₁ ++ (TI ++ T₂))
        (insVec M xfer roots conj keep positive d lxfer hpc R T₁ TI T₂ x x') ∧
    readTriple M xfer roots conj keep positive d lxfer hpc hper T₁ TI T₂ B₁ BI B₂
        (unitColVec M xfer roots conj keep positive d lxfer hpc hper
          (K.ω [] (zw (T₁ ++ (TI ++ T₂)).length)
            (vecCol M xfer roots conj keep positive d lxfer hpc R _
              (κ • insVec M xfer roots conj keep positive d lxfer hpc R T₁ TI T₂ x x')))) =
      κ • gapSigned BI.par B₂.par
        (readPair M xfer roots conj keep positive d lxfer hpc hper T₁ T₂ B₁ B₂
          (unitColVec M xfer roots conj keep positive d lxfer hpc hper
            (K.ω [] (zw (T₁ ++ T₂).length) (vecCol M xfer roots conj keep positive d lxfer hpc R _ x))))
        (Matrix.vecMulVec ψ (star ψ)) :=
  lemma_15_76_iv_of_family_comm M xfer roots conj keep positive d lxfer hpc hper R O hfam hSc ha hΘ hκ he hea het haa hz
    T₁ T₂ x' hrun hT hee hact hprod x φ hφ hx
    (cutLiftCalc_actions_comm M xfer roots conj keep positive d lxfer hpc hper R he.1 hzm).1
    (cutLiftCalc_actions_comm M xfer roots conj keep positive d lxfer hpc hper R he.1 hzm).2 hF B₁ BI B₂ ψ hψ

end SymPlGH.Paper.Section15Steps
