module

public import SymPlGH.Paper.Section15PiecesT3_1572GapDefs
public import SymPlGH.Paper.Section15PiecesPassages1572
public import SymPlGH.Paper.Section15PiecesT2_1572String
public import SymPlGH.Paper.Section15PiecesStringRight1572

/-!
# Lemma 15.76 (T3): realisable projections on a string of pieces, their passage by the lifts and their vectors

For the string `𝒩 ⊗ (Vᵛ V)^n` of `n` doubled wires, with one numbering `𝒩` adjoined:

* `StringRealisableProj n X`: **a realisable projection on the string that commutes with the two actions**: a
  realisable map of the lifts `𝒩 ⊗ (Vᵛ V)^n → 𝒩 ⊗ (Vᵛ V)^n`, beside the doubled wires as carriers of the family
  (Lemma 13.28; Section 15, the head of Part D), idempotent, commuting with the left actions `L_z ⊗ 1` and with the
  right actions through the passages;
* `StringLiftPassed n X`: **the lift of every object of grade zero passes `X`** (the projection rule (15.relrule)):
  `R_{Z,T} (1_Z ⊗_𝒩 X) = (X ⊗ 1_Z) R_{Z,T}` for every bundle `Z`, `R_{Z,T}` the passage of `Z` through the string of
  legs beside the identity of `𝒩`;
* `stringOpVec xs X`: **the vector of an operator `X` on the string of the pieces `xs`**: the vector `v` with
  `⟨w, v⟩ = tr(P̂_T(w)^* X)` for every vector `w` of the product `𝖠₀^♮ ⊗_𝒩 ⋯ ⊗_𝒩 𝖠₀^♮`, `P̂_T` the action of the product
  on the string, `P̂_T^*(X)`; `stringOpMap xs X` its column, the map from `𝒩` into the lift of the word `𝖠₀ ⋯ 𝖠₀`.

Paper: Lemma 15.76 (T3); Lemma 15.75 (T2e), the proof, *two spaces*; Section 15.11, (L4).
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
local notation "DWn" => fun (n : ℕ) => strType q (doubledWord n)

/-- **A realisable projection on a string of `n` doubled wires that commutes with the two actions** (Lemma 15.76;
Lemma 13.28; Section 15, the head of Part D): a realisable map of the lifts `𝒩 ⊗ (Vᵛ V)^n → 𝒩 ⊗ (Vᵛ V)^n`, beside
the doubled wires as carriers of the family, idempotent, commuting with the left actions and with the right actions
of `𝒩`. -/
def StringRealisableProj (n : ℕ) (X : Matrix (Fin k × (DWn) n) (Fin k × (DWn) n) ℂ) : Prop :=
  LiftNumberingRealisable M xfer roots conj keep positive d lxfer hpc hper R
      (jointLegCarrier lxfer (partCFamily M xfer roots conj keep positive d hpc) (doubledWord n))
      (jointLegCarrier lxfer (partCFamily M xfer roots conj keep positive d hpc) (doubledWord n))
      (KindCharts.legString (shoreKindCharts M) (doubledWord n))
      (KindCharts.legString (shoreKindCharts M) (doubledWord n)) X ∧
    X * X = X ∧
    (∀ z, (leftMulR (frobRegAlg R) z ⊗ₖ (1 : Matrix ((DWn) n) ((DWn) n) ℂ)) * X =
      X * (leftMulR (frobRegAlg R) z ⊗ₖ (1 : Matrix ((DWn) n) ((DWn) n) ℂ))) ∧
    ∀ z, X * numRightString M xfer roots conj keep positive d lxfer hpc R n z =
      numRightString M xfer roots conj keep positive d lxfer hpc R n z * X

/-- **The lift of every object of grade zero passes an operator on the string** (15.relrule): for every bundle `Z`,
`(1 ⊗ R̲_{Z,T}) (c^* ⊗ 1)(1_Z ⊗ X)(c ⊗ 1) = (X ⊗ 1_Z)(1 ⊗ R̲_{Z,T})`, `T = (Vᵛ V)^n`, `R̲_{Z,T}` the passage of the
bundle through the string of legs and `c` the passage of `𝒩` through the bundle. -/
def StringLiftPassed (n : ℕ) (X : Matrix (Fin k × (DWn) n) (Fin k × (DWn) n) ℂ) : Prop :=
  ∀ Z : LiftObj M xfer roots conj keep positive d hpc,
    liftStrandPass (k := k) (bundlePassB M xfer roots conj keep positive d Z (doubledWord n)) *
        afterCarrier (bundleNumPass M xfer roots conj keep positive d lxfer hpc R Z) X =
      (X ⊗ₖ (1 : Matrix Z.L Z.L ℂ)) *
        liftStrandPass (k := k) (bundlePassB M xfer roots conj keep positive d Z (doubledWord n))

/-- **The vector of an operator on the string of the pieces `xs`** (Lemma 15.75 (T2e), *two spaces*): `P̂_T^*(X)`,
the vector `v` of the product `𝖠₀^♮ ⊗_𝒩 ⋯ ⊗_𝒩 𝖠₀^♮` with `⟨w, v⟩ = tr(P̂_T(w)^* X)` for every vector `w`. -/
def stringOpVec (xs : List (Cs.X pieceSort)) (X : Matrix (Fin k × (DWn) xs.length) (Fin k × (DWn) xs.length) ℂ) :
    LL k (zw xs.length) → ℂ :=
  fun p => Matrix.trace ((stringChartCore M xfer roots conj keep positive d lxfer hpc R xs (Pi.single p 1))ᴴ * X)

/-- **The map of the lifts from `𝒩` of an operator on the string of the pieces `xs`**: the column of its vector,
`η ↦ η P̂_T^*(X)`. -/
def stringOpMap (xs : List (Cs.X pieceSort)) (X : Matrix (Fin k × (DWn) xs.length) (Fin k × (DWn) xs.length) ℂ) :
    Matrix (LL k (zw xs.length)) (LL k []) ℂ :=
  vecCol M xfer roots conj keep positive d lxfer hpc R (zw xs.length) (stringOpVec M xfer roots conj keep positive d lxfer hpc R xs X)

/-- **The vector of an operator is linear in the operator.** -/
theorem stringOpVec_add (xs : List (Cs.X pieceSort)) (X Y : Matrix (Fin k × (DWn) xs.length) (Fin k × (DWn) xs.length) ℂ) :
    stringOpVec M xfer roots conj keep positive d lxfer hpc R xs (X + Y) =
      stringOpVec M xfer roots conj keep positive d lxfer hpc R xs X + stringOpVec M xfer roots conj keep positive d lxfer hpc R xs Y := by
  funext p
  simp only [stringOpVec, Matrix.mul_add, Matrix.trace_add, Pi.add_apply]

end SymPlGH.Paper.Section15Steps
