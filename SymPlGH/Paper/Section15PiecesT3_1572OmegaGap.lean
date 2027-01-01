module

public import SymPlGH.Paper.Section15PiecesT3_1572GapDefs
public import SymPlGH.Paper.Section15PiecesT2_1572CalcProd
public import SymPlGH.Paper.Section15PiecesT3_1572Omega
public import SymPlGH.Paper.Section15PiecesCalcAdjoint

/-!
# Lemma 15.76 (T3) at the family of Lemma 15.67(a): the reading of the inserted vector at a cut

For a cut `e` (idempotent, with equal actions on the lifts of words) and signed coordinates `K` of the calculus of
the lifts at `e`:

* `vecCol_leftLinear`: the column of a vector commutes with the left actions;
* `vecCol_unit_eq`: a map from `𝒩` commuting with the left actions is the column of its value at the unit;
* `placeMid_mul_cut`: on vectors cut by `e`, the placement `1 ⊗ g ⊗ 1` in the gap acts as
  `((L_e ⊗_𝒩 g) ⊗_𝒩 L_e)`, bracketed from the left;
* `insVec_reading`: **the matrix at `e` of the inserted vector `(1 ⊗ z ⊗ 1) x` is `(1 ⊗ φ ⊗ 1) ω(x)`**, `φ` the
  column of `z` in the coordinates carried along `T₁` (Lemma 15.76).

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

/-! ### Columns of vectors -/

/-- A left multiplication is linear in its argument. -/
theorem leftMulR_eq_sum_single (x : Fin k → ℂ) :
    leftMulR (frobRegAlg R) x = ∑ s, x s • leftMulR (frobRegAlg R) (Pi.single s 1) := by
  ext i b
  simp only [leftMulR, Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_eq_single a]
  · simp [Pi.single_apply, mul_comm]
  · intro s _ hs; simp [Pi.single_apply, Ne.symm hs]
  · simp

/-- The product `x δ_r` is the column `r` of the left multiplication by `x`. -/
theorem regAlgProd_single (x : Fin k → ℂ) (r : Fin k) :
    regAlgProd (frobRegAlg R) x (Pi.single r 1) = fun s => leftMulR (frobRegAlg R) x s r := by
  funext s
  simp only [regAlgProd, leftMulR, Matrix.of_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_eq_single r]
  · simp [Pi.single_apply]
  · intro b _ hb; simp [Pi.single_apply, hb]
  · simp

/-- The identity of the coordinates of the empty word. -/
theorem one_wordL_nil (x y : wordL M xfer roots conj keep positive d hpc []) :
    (1 : Matrix (wordL M xfer roots conj keep positive d hpc []) (wordL M xfer roots conj keep positive d hpc []) ℂ)
      x y = 1 := by
  rw [Matrix.one_apply, if_pos (show x = y from rfl)]

/-- **The column of a vector commutes with the left actions**: `vecCol v ∘ L_a = (L_a ⊗ 1) ∘ vecCol v`. -/
theorem vecCol_leftLinear (U : List (LiftObj M xfer roots conj keep positive d hpc)) (v : LL k U → ℂ)
    (a : Fin k → ℂ) :
    vecCol M xfer roots conj keep positive d lxfer hpc R U v * Lf [] a =
      Lf U a * vecCol M xfer roots conj keep positive d lxfer hpc R U v := by
  ext p ⟨r, t⟩
  have hcol : ∀ (N : Matrix (Fin k) (Fin k) ℂ) (w : LL k U → ℂ),
      ((N ⊗ₖ (1 : Matrix (wordL M xfer roots conj keep positive d hpc U)
        (wordL M xfer roots conj keep positive d hpc U) ℂ)) *ᵥ w) p =
        ∑ i, N p.1 i * w (i, p.2) := by
    intro N w
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply,
      mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  -- the left side
  have hl : (vecCol M xfer roots conj keep positive d lxfer hpc R U v * Lf [] a) p (r, t) =
      ∑ s, leftMulR (frobRegAlg R) a s r * ∑ i, leftMulR (frobRegAlg R) (Pi.single s 1) p.1 i * v (i, p.2) := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    simp only [sum_wordL_nil M xfer roots conj keep positive d hpc, wordLeft, Matrix.kroneckerMap_apply,
      one_wordL_nil, mul_one, vecCol, Matrix.of_apply, hcol]
    exact Finset.sum_congr rfl fun s _ => mul_comm _ _
  have hr : (Lf U a * vecCol M xfer roots conj keep positive d lxfer hpc R U v) p (r, t) =
      (((leftMulR (frobRegAlg R) a * leftMulR (frobRegAlg R) (Pi.single r 1)) ⊗ₖ
        (1 : Matrix (wordL M xfer roots conj keep positive d hpc U)
          (wordL M xfer roots conj keep positive d hpc U) ℂ)) *ᵥ v) p := by
    have h1 : (Lf U a * vecCol M xfer roots conj keep positive d lxfer hpc R U v) p (r, t) =
        (Lf U a *ᵥ ((leftMulR (frobRegAlg R) (Pi.single r 1) ⊗ₖ
          (1 : Matrix (wordL M xfer roots conj keep positive d hpc U)
            (wordL M xfer roots conj keep positive d hpc U) ℂ)) *ᵥ v)) p := rfl
    rw [h1, Matrix.mulVec_mulVec, wordLeft, ← Matrix.mul_kronecker_mul, Matrix.one_mul]
  rw [hl, hr, ← leftMulR_regAlgProd _ (frobRegAlg_assoc R), regAlgProd_single M xfer roots conj keep positive d lxfer hpc R, hcol,
    leftMulR_eq_sum_single M xfer roots conj keep positive d lxfer hpc R (fun s => leftMulR (frobRegAlg R) a s r)]
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  rw [Finset.sum_comm]

/-- The unit of `𝒩`, as a vector of the lift of the empty word. -/
def unitVecNil : LL k [] → ℂ := fun p => (frobRegAlg R).unit p.1

/-- `δ_r · 1 = δ_r`: the left multiplication by `δ_r` carries the unit to the basis vector at `r`. -/
theorem wordLeft_single_unit (r : Fin k) :
    Lf [] (Pi.single r 1) *ᵥ unitVecNil M xfer roots conj keep positive d lxfer hpc R = Pi.single (r, ()) 1 := by
  funext ⟨s, t⟩
  have h := frobRegAlg_mul_unit R s r
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, sum_wordL_nil M xfer roots conj keep positive d hpc,
    wordLeft, Matrix.kroneckerMap_apply, one_wordL_nil, mul_one, leftMulR, Matrix.of_apply, unitVecNil]
  have e1 : ∀ j, ∑ a, (frobRegAlg R).mul s (a, j) * (Pi.single r (1 : ℂ) : Fin k → ℂ) a = (frobRegAlg R).mul s (r, j) := by
    intro j
    rw [Finset.sum_eq_single r]
    · simp
    · intro b _ hb; simp [Pi.single_apply, hb]
    · simp
  simp only [e1]
  rw [show (∑ j, (frobRegAlg R).mul s (r, j) * (frobRegAlg R).unit j) =
      ∑ b, (frobRegAlg R).unit b * (frobRegAlg R).mul s (r, b) from
    Finset.sum_congr rfl fun _ _ => mul_comm _ _, h]
  by_cases hs : s = r
  · subst hs; simp [Pi.single_apply]; rfl
  · rw [if_neg hs, Pi.single_apply, if_neg]
    intro hh; exact hs (congrArg Prod.fst hh)

/-- **A map from `𝒩` commuting with the left actions is the column of its value at the unit.** -/
theorem vecCol_unit_eq {U : List (LiftObj M xfer roots conj keep positive d hpc)}
    (A : Matrix (LL k U) (LL k []) ℂ) (hA : ∀ a, A * Lf [] a = Lf U a * A) :
    vecCol M xfer roots conj keep positive d lxfer hpc R U (A *ᵥ unitVecNil M xfer roots conj keep positive d lxfer hpc R) = A := by
  ext p ⟨r, t⟩
  have h := hA (Pi.single r 1)
  simp only [vecCol, Matrix.of_apply]
  rw [Matrix.mulVec_mulVec]
  change ((Lf U (Pi.single r 1) * A) *ᵥ unitVecNil M xfer roots conj keep positive d lxfer hpc R) p = A p (r, t)
  rw [← h, ← Matrix.mulVec_mulVec, wordLeft_single_unit, Matrix.mulVec_single_one]
  rfl

/-! ### Reindexing along equalities of words -/

/-- The coordinates of the lift of a word along an equality of words, on a pair. -/
theorem liftCast_mk {U V : List (LiftObj M xfer roots conj keep positive d hpc)} (h : U = V) (i : Fin k)
    (w : wordL M xfer roots conj keep positive d hpc U) :
    liftCast M xfer roots conj keep positive d hpc h (i, w) = (i, Equiv.cast (congrArg (wordL M xfer roots conj keep
      positive d hpc) h) w) := by
  subst h; rfl

theorem cast_wordL_cons_gap (B : LiftObj M xfer roots conj keep positive d hpc)
    {X Y : List (LiftObj M xfer roots conj keep positive d hpc)} (h : X = Y)
    (h1 : wordL M xfer roots conj keep positive d hpc (B :: X) = wordL M xfer roots conj keep positive d hpc (B :: Y))
    (b : B.L) (w : wordL M xfer roots conj keep positive d hpc X) :
    cast h1 ((b, w) : wordL M xfer roots conj keep positive d hpc (B :: X)) =
      ((b, cast (congrArg (wordL M xfer roots conj keep positive d hpc) h) w) :
        wordL M xfer roots conj keep positive d hpc (B :: Y)) := by
  subst h; rfl

/-- **The regrouping of a word is the reading along the equality of words.** -/
theorem wordAssoc_cast : ∀ (U V W : List (LiftObj M xfer roots conj keep positive d hpc))
    (h : U ++ (V ++ W) = (U ++ V) ++ W) (w : wordL M xfer roots conj keep positive d hpc (U ++ (V ++ W))),
    wordAssoc M xfer roots conj keep positive d hpc U V W
      (Equiv.cast (congrArg (wordL M xfer roots conj keep positive d hpc) h) w) = w
  | [], V, W, h, w => rfl
  | B :: U, V, W, h, ⟨b, w⟩ => by
    have h' : U ++ (V ++ W) = (U ++ V) ++ W := List.append_assoc U V W |>.symm
    simp only [Equiv.cast_apply]
    rw [cast_wordL_cons_gap M xfer roots conj keep positive d hpc B h']
    exact Prod.ext rfl (wordAssoc_cast U V W h' w)

/-- A map commuting with the left actions, read along equalities of words. -/
theorem wordLeft_cast_comm {U V U' V' : List (LiftObj M xfer roots conj keep positive d hpc)} (h : U = V)
    (h' : U' = V') (Q : Matrix (LL k V) (LL k V') ℂ) (a : Fin k → ℂ) (hQ : Q * Lf V' a = Lf V a * Q) :
    Q.submatrix (liftCast M xfer roots conj keep positive d hpc h) (liftCast M xfer roots conj keep positive d hpc h') *
        Lf U' a =
      Lf U a * Q.submatrix (liftCast M xfer roots conj keep positive d hpc h)
        (liftCast M xfer roots conj keep positive d hpc h') := by
  subst h h'
  exact hQ

/-! ### Maps of the calculus at a cut -/

variable {e : Fin k → ℂ}

/-- **The maps of the calculus at a cut are cut by it**: `(L_e ⊗ 1) h = h`, for `e e = e`. -/
theorem cutLiftCalc_cut_mul (he : regAlgProd (frobRegAlg R) e e = e)
    {U U' : List (LiftObj M xfer roots conj keep positive d hpc)} {h : Matrix (LL k U') (LL k U) ℂ}
    (hh : h ∈ (cutLiftCalc M xfer roots conj keep positive d lxfer hpc hper R e).maps U U') :
    Lf U' e * h = h := by
  induction hh using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨g, _, rfl⟩ := hx
    rw [← Matrix.mul_assoc, wordLeft_idem M xfer roots conj keep positive d lxfer hpc R he]
  | zero => rw [Matrix.mul_zero]
  | add x y _ _ hx hy => rw [Matrix.mul_add, hx, hy]
  | smul c x _ hx => rw [Matrix.mul_smul, hx]

/-! ### The placement in the gap on vectors cut by `e` -/

/-- **On vectors cut by `e`, the placement in the gap is the product with the cuts**: for `e` with equal actions on
the lifts of words, `(1 ⊗ g ⊗ 1) v = (L_e ⊗_𝒩 g ⊗_𝒩 L_e) v` when `(L_e ⊗ 1) v = v`. -/
theorem placeMid_core (hact : ∀ U, Rt U e = Lf U e) {U₁ UI U₂ : List (LiftObj M xfer roots conj keep positive d hpc)}
    (g : Matrix (LL k UI) (LL k []) ℂ) (hgl : ∀ z, g * Lf [] z = Lf UI z * g) (hgr : ∀ w, g * Rt [] w = Rt UI w * g)
    (v : Matrix (LL k (U₁ ++ ([] ++ U₂))) (LL k []) ℂ) (hv : Lf (U₁ ++ ([] ++ U₂)) e * v = v) :
    LWP (1 : Matrix (LL k U₁) (LL k U₁) ℂ) (LWP g (1 : Matrix (LL k U₂) (LL k U₂) ℂ)) * v =
      LWP (Lf U₁ e) (LWP g (Lf U₂ e)) * v := by
  have hc2 : ∀ z, Lf U₂ e * Lf U₂ z = Lf U₂ z * Lf U₂ e := by
    intro z
    rw [← hact U₂]
    exact (wordLeft_wordRight_comm M xfer roots conj keep positive d lxfer hpc R U₂ z e).symm
  have hY : ∀ z, LWP g (Lf U₂ e) * Lf ([] ++ U₂) z = Lf (UI ++ U₂) z * LWP g (Lf U₂ e) :=
    fun z => liftWordProd_wordLeft M xfer roots conj keep positive d lxfer hpc R hgl hgr hc2 z
  have hstep1 : LWP (1 : Matrix (LL k U₁) (LL k U₁) ℂ) (LWP g (1 : Matrix (LL k U₂) (LL k U₂) ℂ)) * v =
      LWP (1 : Matrix (LL k U₁) (LL k U₁) ℂ) (LWP g (Lf U₂ e)) * v := by
    conv_lhs => rw [← hv, ← hact (U₁ ++ ([] ++ U₂)),
      wordRight_append M xfer roots conj keep positive d lxfer hpc R U₁ ([] ++ U₂),
      wordRight_append M xfer roots conj keep positive d lxfer hpc R [] U₂, ← Matrix.mul_assoc,
      ← liftWordProd_one_mul, ← liftWordProd_split, hact U₂]
  rw [hstep1]
  conv_lhs => rw [← hv, ← Matrix.mul_assoc,
    liftWordProd_wordLeft M xfer roots conj keep positive d lxfer hpc R
      (fun z => by rw [Matrix.one_mul, Matrix.mul_one]) (fun w => by rw [Matrix.one_mul, Matrix.mul_one]) hY e,
    wordLeft_append M xfer roots conj keep positive d lxfer hpc R U₁ (UI ++ U₂),
    ← liftWordProd_mul M xfer roots conj keep positive d lxfer hpc R _ _ _ _
      (fun w => by rw [Matrix.one_mul, Matrix.mul_one]) (fun z => by rw [Matrix.one_mul, Matrix.mul_one]),
    Matrix.mul_one, Matrix.one_mul]

/-- `placeMid_core` along equalities of words, bracketed from the left on the right side. -/
theorem placeMid_core_cast (hact : ∀ U, Rt U e = Lf U e)
    {U₁ UI U₂ O₂ O₃ : List (LiftObj M xfer roots conj keep positive d hpc)}
    (h₃ : O₃ = U₁ ++ (UI ++ U₂)) (h₂ : O₂ = U₁ ++ ([] ++ U₂)) (h₃L : O₃ = (U₁ ++ UI) ++ U₂)
    (h₂L : O₂ = (U₁ ++ []) ++ U₂)
    (g : Matrix (LL k UI) (LL k []) ℂ) (hgl : ∀ z, g * Lf [] z = Lf UI z * g) (hgr : ∀ w, g * Rt [] w = Rt UI w * g)
    (v : Matrix (LL k O₂) (LL k []) ℂ) (hv : Lf O₂ e * v = v) :
    (LWP (1 : Matrix (LL k U₁) (LL k U₁) ℂ) (LWP g (1 : Matrix (LL k U₂) (LL k U₂) ℂ))).submatrix
        (liftCast M xfer roots conj keep positive d hpc h₃) (liftCast M xfer roots conj keep positive d hpc h₂) * v =
      (LWP (LWP (Lf U₁ e) g) (Lf U₂ e)).submatrix (liftCast M xfer roots conj keep positive d hpc h₃L)
        (liftCast M xfer roots conj keep positive d hpc h₂L) * v := by
  subst h₃ h₂
  rw [liftWordProd_assoc, Matrix.submatrix_submatrix]
  have e3 : (Prod.map id (wordAssoc M xfer roots conj keep positive d hpc U₁ UI U₂)) ∘
      (liftCast (k := k) M xfer roots conj keep positive d hpc h₃L) = id := by
    funext ⟨i, w⟩
    simp only [Function.comp_apply, liftCast_mk, Prod.map_apply, id]
    rw [wordAssoc_cast M xfer roots conj keep positive d hpc _ _ _ h₃L]
  have e2 : (Prod.map id (wordAssoc M xfer roots conj keep positive d hpc U₁ [] U₂)) ∘
      (liftCast (k := k) M xfer roots conj keep positive d hpc h₂L) = id := by
    funext ⟨i, w⟩
    simp only [Function.comp_apply, liftCast_mk, Prod.map_apply, id]
    rw [wordAssoc_cast M xfer roots conj keep positive d hpc _ _ _ h₂L]
  rw [e3, e2, Matrix.submatrix_id_id]
  exact placeMid_core M xfer roots conj keep positive d lxfer hpc R hact g hgl hgr v hv

/-! ### The reading of the inserted vector -/

set_option quotPrecheck false in
set_option hygiene false in
local notation "VC" => vecCol M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "CL" => cutLiftCalc M xfer roots conj keep positive d lxfer hpc hper R e

/-- **The matrix at a cut of the inserted vector** (Lemma 15.76): for a cut `e` (`e e = e`, its two actions equal
on the lifts of words), signed coordinates `K` of the calculus of the lifts at `e`, a vector `x` of the word of
`T₁ T₂` whose column is a map of the calculus, and a vector `z` of the word of `T_I` whose column is a map of the
lifts and whose column in the coordinates carried along `T₁` is `φ`, the matrix of the vector `(1 ⊗ z ⊗ 1) x` is
`(1 ⊗ φ ⊗ 1) ω(x)`. -/
theorem insVec_reading (he : regAlgProd (frobRegAlg R) e e = e) (hact : ∀ U, Rt U e = Lf U e)
    (K : CutSignedCoords CL)
    (hprod : ∀ {X X' Y Y' : List (LiftObj M xfer roots conj keep positive d hpc)}
      (f : Matrix (LL k X') (LL k X) ℂ) (g : Matrix (LL k Y') (LL k Y) ℂ),
      f ∈ (CL).maps X X' → g ∈ (CL).maps Y Y' → LWP f g ∈ (CL).maps (X ++ Y) (X' ++ Y'))
    {ι : Type} {T₁ TI T₂ : List ι} (x : LL k (zw (T₁ ++ T₂).length) → ℂ) (z : LL k (zw TI.length) → ℂ)
    (φ : Matrix (K.S (zw TI.length)) (K.S []) ℂ)
    (hφ : CarriedColumn M xfer roots conj keep positive d lxfer hpc hper R K T₁ TI z φ)
    (hx : VC _ x ∈ (CL).maps [] (zw (T₁ ++ T₂).length))
    (hz : IsWordLiftMap M xfer roots conj keep positive d lxfer hpc hper R (VC _ z))
    (hF : LWP (Lf (zw T₁.length) e) (VC _ z) ∈ (CL).maps (zw T₁.length ++ []) (zw T₁.length ++ zw TI.length)) :
    K.ω [] (zw (T₁ ++ (TI ++ T₂)).length)
        (VC _ (insVec M xfer roots conj keep positive d lxfer hpc R T₁ TI T₂ x z)) =
      midCol M xfer roots conj keep positive d lxfer hpc hper R K T₁ TI T₂ φ *
        K.ω [] (zw (T₁ ++ T₂).length) (VC _ x) := by
  have hzl := hz.2.1
  have hzr := hz.2.2.1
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

end SymPlGH.Paper.Section15Steps
