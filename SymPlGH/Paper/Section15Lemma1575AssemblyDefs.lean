module

public import SymPlGH.Paper.Section15PiecesT2_1572Along
public import SymPlGH.Paper.Section15PiecesT2_1572StringChartDefs
public import SymPlGH.Paper.Section15PiecesChartSingleMap
public import SymPlGH.Paper.Section15ZeroAlgSummandLift
public import SymPlGH.Paper.Section15Lemma1572ClauseFive

/-!
# Lemma 15.75 (T2) at the family of Lemma 15.67(a): the clauses

At the family of Lemma 15.67(a) with one numbering `𝒩` adjoined, for a string `T₁` of pieces with the labels `xs`,
a cut `e` at its start and the cut `ẽ` reached (`e T₁ = T₁ ẽ ≠ 0`, Lemma 15.74):

* `tpString`: **the transport** `tp_{T₁}(g) ẽ` of a map `g` of the lifts, the right multiplication by the entries of a
  solution of the transport rule along `T₁` (`StrRule`), cut by `ẽ`;
* `T2a`: existence and uniqueness of the transport, the cut by `ẽ` of a map of the lifts;
* `T2b`: the transport is a bijection of the calculi at `e` and `ẽ`, with its inverse a reading of calculi, and is made
  letter by letter;
* `T2c`: it keeps the numbers, the lifted maps and the numbered summands of the lift of `𝔄`;
* `T2d`: it is the identity at a string with a transparent map;
* `T2e`: the carried coordinates are signed coordinates at `ẽ`, and the chart of a string is an isomorphism of
  algebras onto the operators of `e T` commuting with the right action.

Paper: Lemma 15.75 (T2).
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
local notation "Obj" => LiftObj M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "bc" => bundleJointCarrier lxfer (partCFamily M xfer roots conj keep positive d hpc)

set_option quotPrecheck false in
set_option hygiene false in
local notation "Z₀" => zeroAlgPairBundle M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "B₀" => chartSlices M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "BA" => gradeZeroAlgBundle M xfer roots conj keep positive d hpc

variable {Cs : (Fp).Coords} {k : ℕ} (R : Cs.FrameResolution k)

set_option quotPrecheck false in
set_option hygiene false in
local notation "sL" => chartSingleLift M xfer roots conj keep positive d hpc k

set_option quotPrecheck false in
set_option hygiene false in
local notation "DWn" => fun (n : ℕ) => strType q (doubledWord n)

open Classical in
/-- **The transport along a string at a cut** (Lemma 15.75 (T2a)): for a map `g` from `𝒩 ⊗ X̲` to `𝒩 ⊗ X̲′`, the
right multiplication by the entries `n` of a solution of the transport rule
`R_{X′,T₁}(g ⊗ 1) = (1_{T₁} ⊗ n) R_{X,T₁}` on `e X^♮ ⊗_𝒩 T₁`, cut by the cut `ẽ` reached: `tp_{T₁}(g) ẽ`. -/
def tpString (B B' : Obj) (xs : List (Cs.X pieceSort)) (e f : Fin k → ℂ)
    (g : Matrix (Fin k × B'.L) (Fin k × B.L) ℂ) : Matrix (Fin k × B'.L) (Fin k × B.L) ℂ :=
  if h : ∃ n, StrRule M xfer roots conj keep positive d lxfer hpc R B B' xs g n e then
    rightMulMat (frobRegAlg R) fun x' x => regAlgProd (frobRegAlg R) (h.choose x' x) f
  else 0

/-- **(T2a)** at the cuts `e` and `ẽ = f` of a string with the labels `xs`: for every map `g` of the lifts from `X^♮`
to `X′^♮` the transport rule `R_{X′,T₁}(g ⊗ 1) = (1_{T₁} ⊗ n) R_{X,T₁}` on `e X^♮ ⊗_𝒩 T₁` has a solution `n` whose right
multiplication is a map of the lifts (realisable, as `g` is), the transport `tp_{T₁}(g) ẽ` being its cut by `ẽ`; and any
two solutions agree below `ẽ`. -/
def T2a (xs : List (Cs.X pieceSort)) (e f : Fin k → ℂ) : Prop :=
  ∀ (B B' : Obj) (g : Matrix (Fin k × B'.L) (Fin k × B.L) ℂ),
    IsLiftMap M xfer roots conj keep positive d lxfer hpc hper R g →
    (∃ n : B'.L → B.L → (Fin k → ℂ), StrRule M xfer roots conj keep positive d lxfer hpc R B B' xs g n e ∧
      IsLiftMap M xfer roots conj keep positive d lxfer hpc hper R (rightMulMat (frobRegAlg R) n) ∧
      tpString M xfer roots conj keep positive d lxfer hpc R B B' xs e f g =
        rightMulMat (frobRegAlg R) fun x' x => regAlgProd (frobRegAlg R) (n x' x) f) ∧
    ∀ n n' : B'.L → B.L → (Fin k → ℂ), StrRule M xfer roots conj keep positive d lxfer hpc R B B' xs g n e →
      StrRule M xfer roots conj keep positive d lxfer hpc R B B' xs g n' e →
      ∀ x' x, regAlgProd (frobRegAlg R) (n x' x) f = regAlgProd (frobRegAlg R) (n' x' x) f

/-- **The cut reached through one letter**: `e G_x = G_x e₁` with `e₁` a central projection below the right end
projection of the piece. -/
def OneLetterCut (x : Cs.X pieceSort) (e e₁ : Fin k → ℂ) : Prop :=
  IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R e₁ ∧
    regAlgProd (frobRegAlg R) e₁ (rightEndProj M xfer roots conj keep positive d lxfer hpc R
      (pieceProj M xfer roots conj keep positive d lxfer hpc R x)) = e₁ ∧
    leftCut M xfer roots conj keep positive d lxfer hpc R e (pieceProj M xfer roots conj keep positive d lxfer hpc R x) =
      rightCut M xfer roots conj keep positive d lxfer hpc R e₁ (pieceProj M xfer roots conj keep positive d lxfer hpc R x)

/-- **The transport is made letter by letter** (Lemma 15.75 (T2b)): through the first letter `x` of the string, from
`e` to the cut `e₁` reached, and then along the rest of the string, from `e₁` to `ẽ`. -/
def LetterByLetter (e f : Fin k → ℂ) : List (Cs.X pieceSort) → Prop
  | [] => True
  | x :: xs => ∀ e₁, OneLetterCut M xfer roots conj keep positive d lxfer hpc R x e e₁ →
      CutChain M xfer roots conj keep positive d lxfer hpc R xs e₁ f →
      ∀ (B B' : Obj) (g : Matrix (Fin k × B'.L) (Fin k × B.L) ℂ),
        IsLiftMap M xfer roots conj keep positive d lxfer hpc hper R g →
        tpString M xfer roots conj keep positive d lxfer hpc R B B' (x :: xs) e f g =
          tpString M xfer roots conj keep positive d lxfer hpc R B B' xs e₁ f
            (tpString M xfer roots conj keep positive d lxfer hpc R B B' [x] e e₁ g)

/-- **The transport along the dual string, inverse to the transport** at the cuts `e` and `ẽ = f` of the string
`xs`: a linear map `τ` of the matrices of the lifts of every pair of words carrying the maps of the calculus at `ẽ` into
those at `e`, onto them and injective on them (so the transport, its inverse, is a bijection from the maps of the
calculus at `e` onto those at `ẽ`), respecting composition, adjoints and products over `𝒩`, and inverse to the transport
on the maps of the lifts: `tp_{T₁}(g) ẽ` is a map of the calculus at `ẽ` with `τ(tp_{T₁}(g) ẽ) = g e`. -/
def InvTransport (xs : List (Cs.X pieceSort)) (e f : Fin k → ℂ)
    (τ : ∀ U U' : List Obj, Matrix (liftL M xfer roots conj keep positive d hpc k U')
      (liftL M xfer roots conj keep positive d hpc k U) ℂ →ₗ[ℂ]
      Matrix (liftL M xfer roots conj keep positive d hpc k U') (liftL M xfer roots conj keep positive d hpc k U) ℂ) :
    Prop :=
  (∀ U U' h, h ∈ (cutLiftCalc M xfer roots conj keep positive d lxfer hpc hper R f).maps U U' → τ U U' h ∈ (cutLiftCalc M xfer roots conj keep positive d lxfer hpc hper R e).maps U U') ∧
  (∀ U U' h, h ∈ (cutLiftCalc M xfer roots conj keep positive d lxfer hpc hper R e).maps U U' → ∃ h' ∈ (cutLiftCalc M xfer roots conj keep positive d lxfer hpc hper R f).maps U U', τ U U' h' = h) ∧
  (∀ U U' h, h ∈ (cutLiftCalc M xfer roots conj keep positive d lxfer hpc hper R f).maps U U' → τ U U' h = 0 → h = 0) ∧
  (∀ U U' U'' (f₁ : Matrix (liftL M xfer roots conj keep positive d hpc k U') (liftL M xfer roots conj keep positive d hpc k U) ℂ)
      (f₂ : Matrix (liftL M xfer roots conj keep positive d hpc k U'') (liftL M xfer roots conj keep positive d hpc k U') ℂ),
    f₁ ∈ (cutLiftCalc M xfer roots conj keep positive d lxfer hpc hper R f).maps U U' → f₂ ∈ (cutLiftCalc M xfer roots conj keep positive d lxfer hpc hper R f).maps U' U'' → τ U U'' (f₂ * f₁) = τ U' U'' f₂ * τ U U' f₁) ∧
  (∀ U U' h, h ∈ (cutLiftCalc M xfer roots conj keep positive d lxfer hpc hper R f).maps U U' → τ U' U hᴴ = (τ U U' h)ᴴ) ∧
  (∀ U U' V V' (f₁ : Matrix (liftL M xfer roots conj keep positive d hpc k U') (liftL M xfer roots conj keep positive d hpc k U) ℂ)
      (f₂ : Matrix (liftL M xfer roots conj keep positive d hpc k V') (liftL M xfer roots conj keep positive d hpc k V) ℂ),
    f₁ ∈ (cutLiftCalc M xfer roots conj keep positive d lxfer hpc hper R f).maps U U' → f₂ ∈ (cutLiftCalc M xfer roots conj keep positive d lxfer hpc hper R f).maps V V' →
    τ (U ++ V) (U' ++ V') (liftWordProd M xfer roots conj keep positive d lxfer hpc R f₁ f₂) =
      liftWordProd M xfer roots conj keep positive d lxfer hpc R (τ U U' f₁) (τ V V' f₂)) ∧
  ∀ (B B' : Obj) (g : Matrix (Fin k × B'.L) (Fin k × B.L) ℂ),
    IsLiftMap M xfer roots conj keep positive d lxfer hpc hper R g →
    (tpString M xfer roots conj keep positive d lxfer hpc R B B' xs e f g).submatrix (sL B') (sL B) ∈ (cutLiftCalc M xfer roots conj keep positive d lxfer hpc hper R f).maps [B] [B'] ∧
      τ [B] [B'] ((tpString M xfer roots conj keep positive d lxfer hpc R B B' xs e f g).submatrix (sL B') (sL B)) =
        (liftLeft M xfer roots conj keep positive d lxfer hpc R B' e * g).submatrix (sL B') (sL B)

/-- **(T2b)** at the cuts `e` and `ẽ = f`: the transport is a bijection from the maps of the calculus at `e` onto
those at `ẽ`, with the transport along the dual string as its inverse (`InvTransport`); it respects sums, composition,
products over `𝒩` and adjoints; and it is made letter by letter. -/
def T2b (xs : List (Cs.X pieceSort)) (e f : Fin k → ℂ) : Prop :=
  (∃ τ, InvTransport M xfer roots conj keep positive d lxfer hpc hper R xs e f τ) ∧
  LetterByLetter M xfer roots conj keep positive d lxfer hpc hper R e f xs

/-- **(T2c)** at the cuts `e` and `ẽ = f`: the transport keeps the numbers, a map `z ∈ 𝒞` with `ze = λe` going to
`λẽ`; it keeps the lifted maps, the lifts `1 ⊗ f^♮` of the maps `f` of `𝔉₀`, carrying their cut by `e` to their cut by `ẽ`;
it keeps the passages of the lifts, the passage `c_{U,V}` cut by `ẽ` going to the passage cut by `e` under the inverse
transport; and it keeps the numbered summands `𝔭_i` of the lift of `𝔄`. -/
def T2c (O : OuterOpening (shoreFamily M)) (xs : List (Cs.X pieceSort)) (e f : Fin k → ℂ) : Prop :=
  (∀ (B : Obj) (z : Fin k → ℂ) (c : ℂ),
    InNumberedC M xfer roots conj keep positive d lxfer (partCFamily M xfer roots conj keep positive d hpc) R O z →
    regAlgProd (frobRegAlg R) z e = c • e →
    tpString M xfer roots conj keep positive d lxfer hpc R B B xs e f
        (liftLeft M xfer roots conj keep positive d lxfer hpc R B z) =
      c • liftLeft M xfer roots conj keep positive d lxfer hpc R B f) ∧
  (∀ (B B' : Obj) (φ₀ : Matrix B'.X.Xo B.X.Xo ℂ) (φ : Matrix B'.L B.L ℂ), F0Map B.X B'.X φ₀ →
    IsLiftOf B.base B'.base φ₀ φ →
    tpString M xfer roots conj keep positive d lxfer hpc R B B' xs e f ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ φ) =
      liftLeft M xfer roots conj keep positive d lxfer hpc R B' f * ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ φ)) ∧
  (∃ τ, InvTransport M xfer roots conj keep positive d lxfer hpc hper R xs e f τ ∧
    ∀ U V : List Obj, τ (U ++ V) (V ++ U) ((cutLiftCalc M xfer roots conj keep positive d lxfer hpc hper R f).cross U V) =
      (cutLiftCalc M xfer roots conj keep positive d lxfer hpc hper R e).cross U V) ∧
  ∀ i : Cs.X centreSortJ,
    tpString M xfer roots conj keep positive d lxfer hpc R BA BA xs e f
        (zeroAlgSummand M xfer roots conj keep positive d lxfer hpc R i) =
      liftLeft M xfer roots conj keep positive d lxfer hpc R BA f *
        zeroAlgSummand M xfer roots conj keep positive d lxfer hpc R i

/-- **A transparent map at `e`** from `𝒩` into a string `T₁` of pieces: it commutes with the two actions of `𝒩`, is
passed unchanged by every lift, `R_{X,T₁}(1_X ⊗ ξ) = ξ ⊗ 1_X`, and does not vanish on `e`. -/
def TransparentAt (xs : List (Cs.X pieceSort)) (e : Fin k → ℂ)
    (ξ : Matrix (Fin k × (DWn) xs.length) (Fin k × (DWn) 0) ℂ) : Prop :=
  (∀ z, ξ * (leftMulR (frobRegAlg R) z ⊗ₖ (1 : Matrix ((DWn) 0) ((DWn) 0) ℂ)) =
    (leftMulR (frobRegAlg R) z ⊗ₖ (1 : Matrix ((DWn) xs.length) ((DWn) xs.length) ℂ)) * ξ) ∧
  (∀ z, ξ * numRightString M xfer roots conj keep positive d lxfer hpc R 0 z =
    numRightString M xfer roots conj keep positive d lxfer hpc R xs.length z * ξ) ∧
  (∀ B : Obj, stringLiftPass M xfer roots conj keep positive d lxfer hpc R B xs *
      carriedPast M xfer roots conj keep positive d lxfer hpc R (bc B) ξ =
    (ξ ⊗ₖ (1 : Matrix B.L B.L ℂ)) * stringLiftPass M xfer roots conj keep positive d lxfer hpc R B []) ∧
  ξ * (leftMulR (frobRegAlg R) e ⊗ₖ (1 : Matrix ((DWn) 0) ((DWn) 0) ℂ)) ≠ 0

/-- **(T2d)** at the cuts `e` and `ẽ = f`: when `ẽ = e` and a transparent map from `𝒩` into the string does not vanish
on `e`, the transport is the identity of the maps of the calculus at `e`. -/
def T2d (xs : List (Cs.X pieceSort)) (e f : Fin k → ℂ) : Prop :=
  f = e → (∃ ξ, TransparentAt M xfer roots conj keep positive d lxfer hpc R xs e ξ) →
    ∀ (B B' : Obj) (g : Matrix (Fin k × B'.L) (Fin k × B.L) ℂ),
      IsLiftMap M xfer roots conj keep positive d lxfer hpc hper R g →
      tpString M xfer roots conj keep positive d lxfer hpc R B B' xs e f g =
        liftLeft M xfer roots conj keep positive d lxfer hpc R B' e * g

/-- **The chart of a string of pieces at a cut is an isomorphism of algebras onto the operators of `eT` commuting with
the right action** (Lemma 15.75 (T2e), *the algebra of a string*): the chart `ch_T` of the string with the labels
`ys` at `e` respects products (formed with the passages of the factors through one another), carries the unit to the
identity `(L_e ⊗ 1) T` of `eT`, respects adjoints, and its range is the set of the operators `X` of `eT` commuting with
the right action of `𝒩`. -/
def StringChartIso (e : Fin k → ℂ) (ys : List (Cs.X pieceSort)) : Prop :=
  (∃ μ : Matrix (Z₀).L ((Z₀).L × (Z₀).L) ℂ, (∀ t l, B₀ t * B₀ l = ∑ j, μ j (t, l) • B₀ j) ∧
    ∀ v v' : liftL M xfer roots conj keep positive d hpc k (zeroWord M xfer roots conj keep positive d hpc ys.length) → ℂ,
      pieceStringChart M xfer roots conj keep positive d lxfer hpc R e ys v *
          pieceStringChart M xfer roots conj keep positive d lxfer hpc R e ys v' =
        pieceStringChart M xfer roots conj keep positive d lxfer hpc R e ys
          (liftChartProduct (frobRegAlg R) (wordNumPass M xfer roots conj keep positive d lxfer hpc R ys.length)
            (stringMul M xfer roots conj keep positive d hpc μ ys.length) v v')) ∧
  (∃ u : (Z₀).L → ℂ, ∑ l, u l • B₀ l = 1 ∧
    pieceStringChart M xfer roots conj keep positive d lxfer hpc R e ys
        (chartPure (frobRegAlg R).unit (stringUnitVec M xfer roots conj keep positive d hpc u ys.length)) =
      (leftMulR (frobRegAlg R) e ⊗ₖ (1 : Matrix ((DWn) ys.length) ((DWn) ys.length) ℂ)) *
        pieceString M xfer roots conj keep positive d lxfer hpc R ys) ∧
  (∃ Sw : Matrix (wordL M xfer roots conj keep positive d hpc (zeroWord M xfer roots conj keep positive d hpc ys.length))
      (wordL M xfer roots conj keep positive d hpc (zeroWord M xfer roots conj keep positive d hpc ys.length)) ℂ,
    ∀ a : liftL M xfer roots conj keep positive d hpc k (zeroWord M xfer roots conj keep positive d hpc ys.length) → ℂ,
      (pieceStringChart M xfer roots conj keep positive d lxfer hpc R e ys a)ᴴ =
        pieceStringChart M xfer roots conj keep positive d lxfer hpc R e ys
          (liftChartStar (frobRegAlg R) (wordNumPass M xfer roots conj keep positive d lxfer hpc R ys.length) Sw a)) ∧
  ∀ X : Matrix (Fin k × (DWn) ys.length) (Fin k × (DWn) ys.length) ℂ,
    (∃ v, pieceStringChart M xfer roots conj keep positive d lxfer hpc R e ys v = X) ↔
      ((leftMulR (frobRegAlg R) e ⊗ₖ (1 : Matrix ((DWn) ys.length) ((DWn) ys.length) ℂ)) *
          pieceString M xfer roots conj keep positive d lxfer hpc R ys * X = X ∧
        X * ((leftMulR (frobRegAlg R) e ⊗ₖ (1 : Matrix ((DWn) ys.length) ((DWn) ys.length) ℂ)) *
          pieceString M xfer roots conj keep positive d lxfer hpc R ys) = X ∧
        ∀ z, X * numRightString M xfer roots conj keep positive d lxfer hpc R ys.length z =
          numRightString M xfer roots conj keep positive d lxfer hpc R ys.length z * X)

/-- **(T2e)** at the cuts `e` and `ẽ = f`: the inverse of the transport is a reading of the calculus at `ẽ` in that
at `e` (linear, injective, respecting composition, identities, adjoints, products, the passages and the traces), so
that the signed coordinates `ω` at `e`, carried by the transport (`ω ∘ τ`), are signed coordinates at `ẽ`; and for
every string `T` of pieces running from the minimal realisable projection `k₀` above `e`, the chart of `T` at `e` is an
isomorphism of algebras onto the operators of `eT` commuting with the right action. -/
def T2e (xs : List (Cs.X pieceSort)) (k₀ e f : Fin k → ℂ) : Prop :=
  (∃ τ : CalcReading (cutLiftCalc M xfer roots conj keep positive d lxfer hpc hper R e)
      (cutLiftCalc M xfer roots conj keep positive d lxfer hpc hper R f),
    InvTransport M xfer roots conj keep positive d lxfer hpc hper R xs e f τ.τ ∧
    ∀ (ω : CutSignedCoords (cutLiftCalc M xfer roots conj keep positive d lxfer hpc hper R e)) U U'
      (h : Matrix (liftL M xfer roots conj keep positive d hpc k U') (liftL M xfer roots conj keep positive d hpc k U) ℂ),
      (ω.carried τ).ω U U' h = ω.ω U U' (τ.τ U U' h)) ∧
  ∀ L' : List (Cs.X pieceSort × (Fin k → ℂ)),
    (printedCuts M xfer roots conj keep positive d lxfer hpc R).StringRuns
      (MinimalRealisableCentralProj M xfer roots conj keep positive d lxfer hpc hper R) k₀
      (L'.map fun p => (pieceProj M xfer roots conj keep positive d lxfer hpc R p.1, p.2)) →
    StringChartIso M xfer roots conj keep positive d lxfer hpc R e (L'.map Prod.fst)

/-- **The chart of a cut piece is onto its algebra** at every piece and every cut `e` of `𝒞` below its left end
projection with `eG ≠ 0` ((15.chartonto), Lemma 15.72(ii)). -/
def PieceChartOnto (O : OuterOpening (shoreFamily M)) : Prop :=
  ∀ (x : Cs.X pieceSort) (e : Fin k → ℂ),
    IsNumberedCutUnder M xfer roots conj keep positive d lxfer (partCFamily M xfer roots conj keep positive d hpc) R O
      (leftEndProj M xfer roots conj keep positive d lxfer hpc R (pieceProj M xfer roots conj keep positive d lxfer hpc R x))
      e →
    leftCut M xfer roots conj keep positive d lxfer hpc R e (pieceProj M xfer roots conj keep positive d lxfer hpc R x) ≠ 0 →
    ∀ T ∈ cutPieceAlgebra M xfer roots conj keep positive d lxfer hpc R e
        (pieceProj M xfer roots conj keep positive d lxfer hpc R x),
      ∃ a, pieceChartN M xfer roots conj keep positive d lxfer hpc R e
        (pieceProj M xfer roots conj keep positive d lxfer hpc R x) a = T

/-- **The setting of (T2) from the facts on the pieces**: (15.leftright) from either end at every piece, the closure of
every piece from the right `d L_(sp′)` and from the left `d L_(sp)`, with one `d ≠ 0`, the chart of every cut piece onto its algebra, a string `T₁` of
pieces running from a minimal realisable `k₀`, and cuts `e ≤ k₀`, `ẽ` below the projection reached, with
`e T₁ = T₁ ẽ ≠ 0` (Lemma 15.74 (T1)). -/
def T2Setting (O : OuterOpening (shoreFamily M)) (L : List (Cs.X pieceSort × (Fin k → ℂ))) (k₀ e f : Fin k → ℂ) :
    Prop :=
  (∀ x, LeftRightAt M xfer roots conj keep positive d lxfer hpc R O x) ∧
  (∀ x, RightLeftAt M xfer roots conj keep positive d lxfer hpc R O x) ∧
  (∃ dd : ℂ, dd ≠ 0 ∧ ∀ x : Cs.X pieceSort,
    SymPlGH.Evaluation.Odd.Codes.ptrR (pieceProj M xfer roots conj keep positive d lxfer hpc R x) =
        dd • leftMulR (frobRegAlg R) (leftEndProj M xfer roots conj keep positive d lxfer hpc R
          (pieceProj M xfer roots conj keep positive d lxfer hpc R x)) ∧
      SymPlGH.Evaluation.Odd.Codes.ptrL (R.carrierPass (doubledCarrier M xfer roots conj keep positive d lxfer hpc) *
          pieceProj M xfer roots conj keep positive d lxfer hpc R x *
          (R.carrierPass (doubledCarrier M xfer roots conj keep positive d lxfer hpc))ᴴ) =
        dd • leftMulR (frobRegAlg R) (rightEndProj M xfer roots conj keep positive d lxfer hpc R
          (pieceProj M xfer roots conj keep positive d lxfer hpc R x))) ∧
  PieceChartOnto M xfer roots conj keep positive d lxfer hpc R O ∧
  MinimalRealisableCentralProj M xfer roots conj keep positive d lxfer hpc hper R k₀ ∧
  (printedCuts M xfer roots conj keep positive d lxfer hpc R).StringRuns
    (MinimalRealisableCentralProj M xfer roots conj keep positive d lxfer hpc hper R) k₀
    (L.map fun p => (pieceProj M xfer roots conj keep positive d lxfer hpc R p.1, p.2)) ∧
  IsNumberedCutUnder M xfer roots conj keep positive d lxfer (partCFamily M xfer roots conj keep positive d hpc) R O k₀ e ∧
  IsNumberedCutUnder M xfer roots conj keep positive d lxfer (partCFamily M xfer roots conj keep positive d hpc) R O
    (CutAlgebra.stringEnd k₀ (L.map fun p => (pieceProj M xfer roots conj keep positive d lxfer hpc R p.1, p.2))) f ∧
  (leftMulR (frobRegAlg R) e ⊗ₖ (1 : Matrix ((DWn) (L.map Prod.fst).length) ((DWn) (L.map Prod.fst).length) ℂ)) *
      pieceString M xfer roots conj keep positive d lxfer hpc R (L.map Prod.fst) =
    pieceString M xfer roots conj keep positive d lxfer hpc R (L.map Prod.fst) *
      numRightString M xfer roots conj keep positive d lxfer hpc R (L.map Prod.fst).length f ∧
  pieceString M xfer roots conj keep positive d lxfer hpc R (L.map Prod.fst) *
      numRightString M xfer roots conj keep positive d lxfer hpc R (L.map Prod.fst).length f ≠ 0

end SymPlGH.Paper.Section15Steps
