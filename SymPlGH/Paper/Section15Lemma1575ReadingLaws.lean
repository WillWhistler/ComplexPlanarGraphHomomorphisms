module


public import SymPlGH.Paper.Section15PiecesT2_1572DualWordTransport
public import SymPlGH.Paper.Section15Lemma1575AssemblyDefs

/-!
# Lemma 15.75 (T2b), (T2c): the products over `𝒩` and the passages under the transport, at the lifts of words

At the lifts of words of bundles, for cuts `e` and `ẽ` reached along a string with the labels `xs`:

* `StrRelWProdLaw`: **the transport respects products over `𝒩`**, the rule along the string for `h₁ ⊗_𝒩 h₂` and
  `h₁′ ⊗_𝒩 h₂′` following from the rules for `h₁, h₁′` and `h₂, h₂′` (the passage of a product of two lifts being made
  factor by factor, (L2));
* `StrRelWCrossLaw`: **the transport keeps the passages of the lifts**, the passage `c_{U,V}` cut by `e` going to the
  passage cut by `ẽ`;
* `SingleTransportLaw`: **the transport of a map of the lifts of single bundles** (`tpString`, Lemma 15.75 (T2a)) is the
  transport of its cut at the lifts of the one-letter words.

Paper: Lemma 15.75 (T2b), (T2c); the proof, *properties* (ii), (iii).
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
local notation "CL" => cutLiftCalc M xfer roots conj keep positive d lxfer hpc hper R

/-- **The transport respects products over `𝒩`** along the string `xs` from the cut `e` to the cut `ẽ = f`: for maps
`h₁`, `h₂` of the calculus at `e` and `h₁′`, `h₂′` at `ẽ` with `h₁ ↦ h₁′` and `h₂ ↦ h₂′`, `h₁ ⊗_𝒩 h₂ ↦ h₁′ ⊗_𝒩 h₂′`. -/
def StrRelWProdLaw (xs : List (Cs.X pieceSort)) (e f : Fin k → ℂ) : Prop :=
  ∀ (U U' V V' : List (LiftObj M xfer roots conj keep positive d hpc))
    (h₁ h₁' : Matrix (liftL M xfer roots conj keep positive d hpc k U') (liftL M xfer roots conj keep positive d hpc k U) ℂ)
    (h₂ h₂' : Matrix (liftL M xfer roots conj keep positive d hpc k V') (liftL M xfer roots conj keep positive d hpc k V) ℂ),
    h₁ ∈ (CL e).maps U U' → h₂ ∈ (CL e).maps V V' → h₁' ∈ (CL f).maps U U' → h₂' ∈ (CL f).maps V V' →
    StrRelW M xfer roots conj keep positive d lxfer hpc R xs U U' e h₁ h₁' →
    StrRelW M xfer roots conj keep positive d lxfer hpc R xs V V' e h₂ h₂' →
    StrRelW M xfer roots conj keep positive d lxfer hpc R xs (U ++ V) (U' ++ V') e
      (liftWordProd M xfer roots conj keep positive d lxfer hpc R h₁ h₂)
      (liftWordProd M xfer roots conj keep positive d lxfer hpc R h₁' h₂')

/-- **The transport keeps the passages of the lifts** along the string `xs` from the cut `e` to the cut `ẽ = f`: the
passage `c_{U,V}` cut by `e` goes to the passage cut by `ẽ`. -/
def StrRelWCrossLaw (xs : List (Cs.X pieceSort)) (e f : Fin k → ℂ) : Prop :=
  ∀ U V : List (LiftObj M xfer roots conj keep positive d hpc),
    StrRelW M xfer roots conj keep positive d lxfer hpc R xs (U ++ V) (V ++ U) e ((CL e).cross U V) ((CL f).cross U V)

/-- **The transport of a map of the lifts of single bundles is its transport at the one-letter words** along the
string `xs` from the cut `e` to the cut `ẽ = f`: for a map `g` of the lifts from `X^♮` to `X′^♮`, the cut `(L_e ⊗ 1) g`
and the transport `tp_{T₁}(g) ẽ`, read at the lifts of the words `[X]`, `[X′]`, are maps of the calculi at `e` and `ẽ`
related by the rule along the string. -/
def SingleTransportLaw (xs : List (Cs.X pieceSort)) (e f : Fin k → ℂ) : Prop :=
  ∀ (B B' : LiftObj M xfer roots conj keep positive d hpc) (g : Matrix (Fin k × B'.L) (Fin k × B.L) ℂ),
    IsLiftMap M xfer roots conj keep positive d lxfer hpc hper R g →
    (liftLeft M xfer roots conj keep positive d lxfer hpc R B' e * g).submatrix
        (chartSingleLift M xfer roots conj keep positive d hpc k B') (chartSingleLift M xfer roots conj keep positive d hpc k B) ∈
      (CL e).maps [B] [B'] ∧
    (tpString M xfer roots conj keep positive d lxfer hpc R B B' xs e f g).submatrix
        (chartSingleLift M xfer roots conj keep positive d hpc k B') (chartSingleLift M xfer roots conj keep positive d hpc k B) ∈
      (CL f).maps [B] [B'] ∧
    StrRelW M xfer roots conj keep positive d lxfer hpc R xs [B] [B'] e
      ((liftLeft M xfer roots conj keep positive d lxfer hpc R B' e * g).submatrix
        (chartSingleLift M xfer roots conj keep positive d hpc k B') (chartSingleLift M xfer roots conj keep positive d hpc k B))
      ((tpString M xfer roots conj keep positive d lxfer hpc R B B' xs e f g).submatrix
        (chartSingleLift M xfer roots conj keep positive d hpc k B') (chartSingleLift M xfer roots conj keep positive d hpc k B))

end SymPlGH.Paper.Section15Steps
