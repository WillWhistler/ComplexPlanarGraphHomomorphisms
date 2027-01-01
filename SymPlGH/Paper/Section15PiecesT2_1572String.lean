module

public import SymPlGH.Paper.Section15PiecesT2_1572Calc
public import SymPlGH.Paper.Section15PiecesBalancedChart

/-!
# Lemma 15.75 (T2e): the chart of a string of pieces, at the family of Lemma 15.67(a)

A string `T = Y₁ ⋯ Y_N` of pieces is the range of `pieceString xs` on `𝒩 ⊗ (Vᵛ V)^N`; the factor `𝖠ᵢ` of its letter
`Yᵢ` acts on it by the passage of the lift of `𝖠₀` through `Y₁ ⋯ Y_{i-1}`, followed by the chart of the letter `Yᵢ`
(the proof of Lemma 15.75, *the algebra of a string*).

* `liftWordPassDW U`: the passage of the bundles of a word through the doubled wire, letter by letter;
  `passBlockDW U w w′`: its block from the coordinate `w` to `w′`, an operator on `Vᵛ V`.
* `afterPassDW w K`: the operators `K_{w′}` on `𝒩 ⊗ T` placed after a doubled wire, through which the bundle coordinate
  `w` passes to `w′`: `(c^* ⊗ 1)(∑_{w′} B_{w w′} ⊗ K_{w′})(c ⊗ 1)`.
* `letterChart x a l`: the chart of the letter `x` (`balancedChart` at the piece `G_x`) on `a ⊗ e_l`.
* `stringChartCore xs v`: **the action `P̂_T` of the product `𝖠₀^♮ ⊗_𝒩 ⋯ ⊗_𝒩 𝖠₀^♮` on the string**, letter by letter:
  for `v = ∑ v(i,l,w′) (e_i ⊗ e_l) ⊗_𝒩 (1 ⊗ e_{w′})`, the chart of the first letter on `v(·,l,w′) ⊗ e_l` followed by
  the action of `1 ⊗ e_{w′}` passed through the first letter.
* `pieceStringChart R e xs v`: **the chart `ch_T` of the string at the cut `e`**: `(e T) P̂_T(v) T`.

Paper: Lemma 15.75 (T2e); the proof, *the algebra of a string*.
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
  {pc : (shoreFamily M).Tup bundleSort → ℂ} (hpc : IsPlace M bundleSort pc)

set_option quotPrecheck false in
set_option hygiene false in
local notation "Fp" => jointFamily lxfer (partCFamily M xfer roots conj keep positive d hpc)

/-! ### The passage of a word of bundles through the doubled wire -/

/-- **The passage of the bundles of a word through the doubled wire** `Vᵛ V`, letter by letter (Lemma 15.57): from
`X̲₁ ⊗ ⋯ ⊗ X̲ₙ ⊗ Vᵛ V` to `Vᵛ V ⊗ X̲₁ ⊗ ⋯ ⊗ X̲ₙ`. -/
def liftWordPassDW : ∀ U : List (LiftObj M xfer roots conj keep positive d hpc),
    Matrix (strType q [false, true] × wordL M xfer roots conj keep positive d hpc U)
      (wordL M xfer roots conj keep positive d hpc U × strType q [false, true]) ℂ
  | [] => Matrix.of fun p r => if p.1 = r.2 then 1 else 0
  | B :: U =>
    ((bundlePassB M xfer roots conj keep positive d B [false, true] ⊗ₖ
        (1 : Matrix (wordL M xfer roots conj keep positive d hpc U) (wordL M xfer roots conj keep positive d hpc U) ℂ)).submatrix
      (Equiv.prodAssoc _ _ _).symm id) *
      (((1 : Matrix B.L B.L ℂ) ⊗ₖ liftWordPassDW U).submatrix (Equiv.prodAssoc _ _ _) (Equiv.prodAssoc _ _ _))

/-- **The block of the passage** from the bundle coordinate `w` (before the doubled wire) to `w′` (after it), an
operator on `Vᵛ V`. -/
def passBlockDW (U : List (LiftObj M xfer roots conj keep positive d hpc))
    (w w' : wordL M xfer roots conj keep positive d hpc U) :
    Matrix (strType q [false, true]) (strType q [false, true]) ℂ :=
  Matrix.of fun y y' => liftWordPassDW M xfer roots conj keep positive d hpc U (y, w') (w, y')

variable {Cs : (Fp).Coords} {k : ℕ} (R : Cs.FrameResolution k)

/-- **Operators placed after a doubled wire, with a bundle coordinate passing it**: for the operators `K_{w′}` on
`𝒩 ⊗ T` and a bundle coordinate `w` before the doubled wire, `(c^* ⊗ 1)(∑_{w′} B_{w w′} ⊗ K_{w′})(c ⊗ 1)` on
`(𝒩 ⊗ Vᵛ V) ⊗ T`, `c` the passage of `𝒩` through the doubled wire. -/
def afterPassDW {T : Type} [Fintype T] [DecidableEq T] (U : List (LiftObj M xfer roots conj keep positive d hpc))
    (w : wordL M xfer roots conj keep positive d hpc U)
    (K : wordL M xfer roots conj keep positive d hpc U → Matrix (Fin k × T) (Fin k × T) ℂ) :
    Matrix ((Fin k × strType q [false, true]) × T) ((Fin k × strType q [false, true]) × T) ℂ :=
  ((R.carrierPass (doubledCarrier M xfer roots conj keep positive d lxfer hpc))ᴴ ⊗ₖ (1 : Matrix T T ℂ)) *
    (∑ w', passBlockDW M xfer roots conj keep positive d hpc U w w' ⊗ₖ K w').submatrix (Equiv.prodAssoc _ _ _)
      (Equiv.prodAssoc _ _ _) *
    (R.carrierPass (doubledCarrier M xfer roots conj keep positive d lxfer hpc) ⊗ₖ (1 : Matrix T T ℂ))

/-- **The chart of one letter** on `a ⊗ e_l` (Lemma 15.71): the balanced action of the lift of `𝖠₀` on the piece of the
label `x`. -/
def letterChart (x : Cs.X pieceSort) (a : Fin k → ℂ) (l : (zeroAlgPairBundle M xfer roots conj keep positive d hpc).L) :
    Matrix (Fin k × strType q [false, true]) (Fin k × strType q [false, true]) ℂ :=
  balancedChart (frobRegAlg R) (frobRefPass R (doubledCarrier M xfer roots conj keep positive d lxfer hpc))
    (SymPlGH.Evaluation.Odd.Codes.placeSlice (chartAction M xfer roots conj keep positive d hpc))
    (pieceProj M xfer roots conj keep positive d lxfer hpc R x) (fun p => if p.2 = l then a p.1 else 0)

/-- The word `𝖠₀ ⋯ 𝖠₀` of `n` copies of the bundle of `𝖠₀ = 𝔄 ⊗ 𝔄`. -/
abbrev zeroWord (n : ℕ) : List (LiftObj M xfer roots conj keep positive d hpc) :=
  List.replicate n (zeroAlgPairBundle M xfer roots conj keep positive d hpc)

/-- The vector `1 ⊗ e_w` of the lift of a word. -/
def unitVecW (U : List (LiftObj M xfer roots conj keep positive d hpc)) (w : wordL M xfer roots conj keep positive d hpc U) :
    liftL M xfer roots conj keep positive d hpc k U → ℂ :=
  fun p => if p.2 = w then (frobRegAlg R).unit p.1 else 0

/-- **The action `P̂_T` of the product of the lifts of `𝖠₀` on a string of pieces** (Lemma 15.75, *the algebra of a
string*), letter by letter: on the empty string the left multiplication; for `x :: xs` and
`v = ∑ v(i,l,w′) (e_i ⊗ e_l) ⊗_𝒩 (1 ⊗ e_{w′})`, the chart of the letter `x` on `v(·,l,w′) ⊗ e_l`, followed by the action
of `1 ⊗ e_{w′}` passed through the doubled wire of `x`. -/
def stringChartCore : (xs : List (Cs.X pieceSort)) →
    (liftL M xfer roots conj keep positive d hpc k (zeroWord M xfer roots conj keep positive d hpc xs.length) → ℂ) →
    Matrix (Fin k × strType q (doubledWord xs.length)) (Fin k × strType q (doubledWord xs.length)) ℂ
  | [], v => leftMulR (frobRegAlg R) (fun i => v (i, ())) ⊗ₖ
      (1 : Matrix (strType q (doubledWord 0)) (strType q (doubledWord 0)) ℂ)
  | x :: xs, v =>
    (∑ l, ∑ w', (letterChart M xfer roots conj keep positive d lxfer hpc R x (fun i => v (i, (l, w'))) l ⊗ₖ
        (1 : Matrix (strType q (doubledWord xs.length)) (strType q (doubledWord xs.length)) ℂ)) *
      afterPassDW M xfer roots conj keep positive d lxfer hpc R
        (zeroWord M xfer roots conj keep positive d hpc xs.length) w'
        (fun w'' => stringChartCore xs (unitVecW M xfer roots conj keep positive d lxfer hpc R _ w''))).submatrix
      (doubledSplit xs.length) (doubledSplit xs.length)

/-- **The chart `ch_T` of a string of pieces at the cut `e`** (Lemma 15.75 (T2e)): `(e T) P̂_T(v) T`, for a vector `v`
of the product `𝖠₀^♮ ⊗_𝒩 ⋯ ⊗_𝒩 𝖠₀^♮` of the lifts. -/
def pieceStringChart (e : Fin k → ℂ) (xs : List (Cs.X pieceSort))
    (v : liftL M xfer roots conj keep positive d hpc k (zeroWord M xfer roots conj keep positive d hpc xs.length) → ℂ) :
    Matrix (Fin k × strType q (doubledWord xs.length)) (Fin k × strType q (doubledWord xs.length)) ℂ :=
  (leftMulR (frobRegAlg R) e ⊗ₖ (1 : Matrix (strType q (doubledWord xs.length)) (strType q (doubledWord xs.length)) ℂ)) *
    pieceString M xfer roots conj keep positive d lxfer hpc R xs *
    stringChartCore M xfer roots conj keep positive d lxfer hpc R xs v *
    pieceString M xfer roots conj keep positive d lxfer hpc R xs

end SymPlGH.Paper.Section15Steps
