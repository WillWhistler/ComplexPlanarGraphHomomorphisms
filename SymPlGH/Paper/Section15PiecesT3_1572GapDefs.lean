module

public import SymPlGH.Paper.Section15PiecesT3_1572
public import SymPlGH.Paper.Section15PiecesT2_1572String

/-!
# Lemma 15.76 ((T3) insertion) at the family of Lemma 15.67(a): the inserted vector and its reading

For a string `T = T₁ T_I T₂` of pieces, `n₁`, `n_I`, `n₂` the lengths of the three parts:

* `vecCol U v`: **the column of a vector** `v` of the lift of a word `U`: the map `n ↦ n v` from `𝒩` (the lift of
  the empty word) into the lift of `U`;
* `placeMid T₁ T_I T₂ g`: **a map from `𝒩` into the lift of the word of `T_I` placed in the gap**,
  `1_{T₁} ⊗_𝒩 g ⊗_𝒩 1_{T₂}`, from the lift of the word of `T₁ T₂` to that of `T₁ T_I T₂`;
* `insVec T₁ T_I T₂ x z`: **the vector `x` with the vector `z` inserted in the gap**, the vector of
  `(1 ⊗ z ⊗ 1) x`;
* `insUnit T₁ T_I T₂ u x`: **the vector `ι x`**: the unit `u` of `𝖠₀` inserted on every letter of `T_I`;
* `midCol K T₁ T_I T₂ φ`: for signed coordinates `K` of the lifts at a cut, `1 ⊗ φ ⊗ 1` on the super spaces, for a
  column `φ` of the super space of the word of `T_I`.

Paper: Lemma 15.76; Lemma 15.75 (T2e).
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

/-! ### Splitting the word of a string of pieces -/

/-- The word of `𝖠₀` on `T₁ T_I T₂` is the concatenation of the words on the three parts. -/
theorem zeroWord_split3 {ι : Type} (T₁ TI T₂ : List ι) :
    zw (T₁ ++ (TI ++ T₂)).length = zw T₁.length ++ (zw TI.length ++ zw T₂.length) := by
  simp only [zeroWord, List.length_append, List.replicate_add]

/-- The word of `𝖠₀` on `T₁ T₂` is the concatenation of the words on the two parts, the empty word between them. -/
theorem zeroWord_split2 {ι : Type} (T₁ T₂ : List ι) :
    zw (T₁ ++ T₂).length = zw T₁.length ++ ([] ++ zw T₂.length) := by
  simp only [zeroWord, List.length_append, List.replicate_add, List.nil_append]

/-- The coordinates of the lift of a word, along an equality of words. -/
def liftCast {U V : List (LiftObj M xfer roots conj keep positive d hpc)} (h : U = V) : LL k U ≃ LL k V :=
  Equiv.cast (congrArg (LL k) h)

/-! ### Columns of vectors and the placement in the gap -/

/-- **The column of a vector** `v` of the lift of a word `U`: the map `n ↦ n v` from `𝒩` into the lift of `U`, the
column at `e_j` being `(L_{e_j} ⊗ 1) v`. -/
def vecCol (U : List (LiftObj M xfer roots conj keep positive d hpc)) (v : LL k U → ℂ) :
    Matrix (LL k U) (LL k []) ℂ :=
  Matrix.of fun p r => ((leftMulR (frobRegAlg R) (Pi.single r.1 1) ⊗ₖ
    (1 : Matrix (wordL M xfer roots conj keep positive d hpc U) (wordL M xfer roots conj keep positive d hpc U) ℂ)) *ᵥ
      v) p

/-- **A map from `𝒩` into the lift of the word of `T_I` placed in the gap** of `T₁ T₂`: `1_{T₁} ⊗_𝒩 g ⊗_𝒩 1_{T₂}`,
from the lift of the word of `T₁ T₂` to that of `T₁ T_I T₂`, `g` carried past the word of `T₁` by the passage of
`𝒩`. -/
def placeMid {ι : Type} (T₁ TI T₂ : List ι) (g : Matrix (LL k (zw TI.length)) (LL k []) ℂ) :
    Matrix (LL k (zw (T₁ ++ (TI ++ T₂)).length)) (LL k (zw (T₁ ++ T₂).length)) ℂ :=
  (liftWordProd M xfer roots conj keep positive d lxfer hpc R (1 : Matrix (LL k (zw T₁.length)) (LL k (zw T₁.length)) ℂ)
      (liftWordProd M xfer roots conj keep positive d lxfer hpc R g
        (1 : Matrix (LL k (zw T₂.length)) (LL k (zw T₂.length)) ℂ))).submatrix
    (liftCast M xfer roots conj keep positive d hpc (zeroWord_split3 M xfer roots conj keep positive d hpc T₁ TI T₂))
    (liftCast M xfer roots conj keep positive d hpc (zeroWord_split2 M xfer roots conj keep positive d hpc T₁ T₂))

/-- **The vector `x` with the vector `z` inserted in the gap** (Lemma 15.76): the vector of `(1 ⊗ z ⊗ 1) x`, the
column `placeMid (vecCol z) * vecCol x` at the unit of `𝒩`. -/
def insVec {ι : Type} (T₁ TI T₂ : List ι) (x : LL k (zw (T₁ ++ T₂).length) → ℂ) (z : LL k (zw TI.length) → ℂ) :
    LL k (zw (T₁ ++ (TI ++ T₂)).length) → ℂ :=
  fun p => ∑ j, (placeMid M xfer roots conj keep positive d lxfer hpc R T₁ TI T₂
      (vecCol M xfer roots conj keep positive d lxfer hpc R _ z) * vecCol M xfer roots conj keep positive d lxfer hpc R _ x)
    p (j, ()) * (frobRegAlg R).unit j

/-! ### The unit of `𝖠₀` inserted in the gap -/

/-- The coordinates of the word of `T_I T₂` with those of `T_I` removed. -/
def gapDropI {ι : Type} (T₂ : List ι) : (TI : List ι) →
    wordL M xfer roots conj keep positive d hpc (zw (TI ++ T₂).length) →
      wordL M xfer roots conj keep positive d hpc (zw T₂.length)
  | [], w => w
  | _ :: TI, w => gapDropI T₂ TI w.2

/-- The weight of the unit `u` of `𝖠₀` at the coordinates of the letters of `T_I` in the word of `T_I T₂`. -/
def gapWeightI {ι : Type} (u : (Z₀).L → ℂ) (T₂ : List ι) : (TI : List ι) →
    wordL M xfer roots conj keep positive d hpc (zw (TI ++ T₂).length) → ℂ
  | [], _ => 1
  | _ :: TI, w => u w.1 * gapWeightI u T₂ TI w.2

/-- The coordinates of the word of `T₁ T_I T₂` with those of `T_I` removed. -/
def gapDrop {ι : Type} (TI T₂ : List ι) : (T₁ : List ι) →
    wordL M xfer roots conj keep positive d hpc (zw (T₁ ++ (TI ++ T₂)).length) →
      wordL M xfer roots conj keep positive d hpc (zw (T₁ ++ T₂).length)
  | [], w => gapDropI M xfer roots conj keep positive d hpc T₂ TI w
  | _ :: T₁, w => (w.1, gapDrop TI T₂ T₁ w.2)

/-- The weight of the unit `u` of `𝖠₀` at the coordinates of the letters of `T_I` in the word of `T₁ T_I T₂`. -/
def gapWeight {ι : Type} (u : (Z₀).L → ℂ) (TI T₂ : List ι) : (T₁ : List ι) →
    wordL M xfer roots conj keep positive d hpc (zw (T₁ ++ (TI ++ T₂)).length) → ℂ
  | [], w => gapWeightI M xfer roots conj keep positive d hpc u T₂ TI w
  | _ :: T₁, w => gapWeight u TI T₂ T₁ w.2

/-- **The vector `ι x`** (Lemma 15.76): the vector `x` of the lift of the word of `T₁ T₂` with the unit `u` of `𝖠₀`
inserted on every letter of `T_I`. -/
def insUnit {ι : Type} (u : (Z₀).L → ℂ) (T₁ TI T₂ : List ι) (x : LL k (zw (T₁ ++ T₂).length) → ℂ) :
    LL k (zw (T₁ ++ (TI ++ T₂)).length) → ℂ :=
  fun p => gapWeight M xfer roots conj keep positive d hpc u TI T₂ T₁ p.2 *
    x (p.1, gapDrop M xfer roots conj keep positive d hpc TI T₂ T₁ p.2)

/-! ### The reading in signed coordinates -/

variable {e : Fin k → ℂ}
  (K : CutSignedCoords (cutLiftCalc M xfer roots conj keep positive d lxfer hpc hper R e))

/-- The word of `𝖠₀` on `T₁ T_I T₂`, bracketed as `(T₁ T_I) T₂`. -/
theorem zeroWord_split3L {ι : Type} (T₁ TI T₂ : List ι) :
    zw (T₁ ++ (TI ++ T₂)).length = (zw T₁.length ++ zw TI.length) ++ zw T₂.length := by
  simp only [zeroWord, List.length_append, List.replicate_add, List.append_assoc]

/-- The word of `𝖠₀` on `T₁ T₂`, bracketed as `(T₁ ∅) T₂`. -/
theorem zeroWord_split2L {ι : Type} (T₁ T₂ : List ι) :
    zw (T₁ ++ T₂).length = (zw T₁.length ++ []) ++ zw T₂.length := by
  simp only [zeroWord, List.length_append, List.replicate_add, List.append_nil]

/-- **`1 ⊗ φ ⊗ 1` on the super spaces** of the signed coordinates `K`: for a column `φ` of the super space of the
word of `T_I`, the map `(1 ⊗ φ) ⊗ 1` from the super space of the word of `T₁ T₂` to that of `T₁ T_I T₂`, through the
splittings of `K`. -/
def midCol {ι : Type} (T₁ TI T₂ : List ι) (φ : Matrix (K.S (zw TI.length)) (K.S []) ℂ) :
    Matrix (K.S (zw (T₁ ++ (TI ++ T₂)).length)) (K.S (zw (T₁ ++ T₂).length)) ℂ :=
  let inner : Matrix (K.S (zw T₁.length ++ zw TI.length)) (K.S (zw T₁.length ++ [])) ℂ :=
    ((1 : Matrix (K.S (zw T₁.length)) (K.S (zw T₁.length)) ℂ) ⊗ₖ φ).submatrix
      (K.split (zw T₁.length) (zw TI.length)) (K.split (zw T₁.length) [])
  let outer : Matrix (K.S ((zw T₁.length ++ zw TI.length) ++ zw T₂.length))
      (K.S ((zw T₁.length ++ []) ++ zw T₂.length)) ℂ :=
    (inner ⊗ₖ (1 : Matrix (K.S (zw T₂.length)) (K.S (zw T₂.length)) ℂ)).submatrix
      (K.split (zw T₁.length ++ zw TI.length) (zw T₂.length)) (K.split (zw T₁.length ++ []) (zw T₂.length))
  outer.submatrix (Equiv.cast (congrArg K.S (zeroWord_split3L M xfer roots conj keep positive d hpc T₁ TI T₂)))
    (Equiv.cast (congrArg K.S (zeroWord_split2L M xfer roots conj keep positive d hpc T₁ T₂)))

/-- **The matrix of a vector of `T_I` in the coordinates carried along `T₁`**: `φ` is the column of `z` in the
coordinates carried along `T₁` when the reading of `1_{T₁} ⊗_𝒩 z` at the cut is `1 ⊗ φ`. -/
def CarriedColumn {ι : Type} (T₁ TI : List ι) (z : LL k (zw TI.length) → ℂ)
    (φ : Matrix (K.S (zw TI.length)) (K.S []) ℂ) : Prop :=
  K.ω (zw T₁.length ++ []) (zw T₁.length ++ zw TI.length)
      (liftWordProd M xfer roots conj keep positive d lxfer hpc R
        (wordLeft M xfer roots conj keep positive d lxfer hpc R (zw T₁.length) e)
        (vecCol M xfer roots conj keep positive d lxfer hpc R _ z)) =
    ((1 : Matrix (K.S (zw T₁.length)) (K.S (zw T₁.length)) ℂ) ⊗ₖ φ).submatrix
      (K.split (zw T₁.length) (zw TI.length)) (K.split (zw T₁.length) [])

end SymPlGH.Paper.Section15Steps
