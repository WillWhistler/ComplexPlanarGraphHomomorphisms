module

public import SymPlGH.Paper.Section15Lemma1575AssemblyDefs
public import SymPlGH.Paper.Section15PiecesT3_1572GapDefs
public import SymPlGH.Paper.Section15PiecesT2_1572ActPassCore
public import SymPlGH.Paper.Section15PiecesT2_1572DualWordTransport

/-!
# Lemma 15.75 (T2e) at the family of Lemma 15.67(a): the algebra of a string in the signed coordinates

For signed coordinates `ω` of the calculus of the lifts at a cut `e` and a string `T = Y₁ ⋯ Y_N` of pieces:

* `stringDomainProj`, `stringDomain`: **the product `𝖠₁ ⊗_𝒩 ⋯ ⊗_𝒩 𝖠_N` of the algebras of the cut letters**, the
  balanced product of the domains of Step 8 at chosen pairs of numbered summands;
* `stringColOf`, `mapUnitVec`, `ReadingLaws`: the chart `ch_T` is an isomorphism of algebras, keeping inner products and
  adjoints, from the product onto the operators of `eT` commuting with the right action, and in the coordinates at `e`
  the product, with its multiplication, is the algebra of all matrices of a super space, of both parities;
* `InvTransportW`: the inverse of the transport on the words;
* `oneTensorStr`, `closeLeftStr`, `ptrLeftOf`: `1_{T₁} ⊗_𝒩 X`, the closure of the letters of `T₁` from the left, and
  the partial trace over the first factor;
* `T2eCoords`: for `T = T₁ T′`, `ω_e(1 ⊗ X) = 1 ⊗ ω(X)` in the coordinates carried along `T₁`, and the closure of the
  letters of `T₁` from the left is read as the partial trace over their factors;
* `T2Clauses`: (T2a) to (T2e).

Paper: Lemma 15.75 (T2e); Lemma 15.72, Step 8.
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

set_option quotPrecheck false in
set_option hygiene false in
local notation "zw" => zeroWord M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "LL" => liftL M xfer roots conj keep positive d hpc

/-- **The projection onto the product of the algebras of the cut letters** (Lemma 15.75 (T2e)): for pairs `(iₜ, jₜ)`
of numbered summands, one for every letter, the balanced product over `𝒩` of the projections of Step 8 onto the
parts of `e (𝒩 ⊗ 𝖠₀^♮)` at `(iₜ, jₜ)`, on the lift of the word `𝖠₀ ⋯ 𝖠₀`; on the empty word, `L_e`. -/
def stringDomainProj (e : Fin k → ℂ) :
    (n : ℕ) → (Fin n → Cs.X centreSortJ × Cs.X centreSortJ) → Matrix (LL k (zw n)) (LL k (zw n)) ℂ
  | 0, _ => wordLeft M xfer roots conj keep positive d lxfer hpc R [] e
  | n + 1, p => liftWordProd M xfer roots conj keep positive d lxfer hpc R (U := [Z₀]) (U' := [Z₀])
      ((chartDomainProj M xfer roots conj keep positive d lxfer hpc R e (p 0).1 (p 0).2).submatrix (sL (Z₀)) (sL (Z₀)))
      (stringDomainProj e n fun t => p t.succ)

/-- **The product `𝖠₁ ⊗_𝒩 ⋯ ⊗_𝒩 𝖠_N` of the algebras of the cut letters**, as a space of vectors of the lift of the
word `𝖠₀ ⋯ 𝖠₀`: the range of `stringDomainProj`. -/
def stringDomain (e : Fin k → ℂ) (n : ℕ) (p : Fin n → Cs.X centreSortJ × Cs.X centreSortJ) :
    Submodule ℂ (LL k (zw n) → ℂ) :=
  LinearMap.range (Matrix.toLin' (stringDomainProj M xfer roots conj keep positive d lxfer hpc R e n p))

/-- **The column of a matrix with one column** `S [] = *` of signed coordinates: the sum of its columns. -/
def stringColOf {S S₀ : Type} [Fintype S₀] (A : Matrix S S₀ ℂ) : S → ℂ := fun s => ∑ t, A s t

/-- **The vector of a map of the lifts from the unit** `𝒩` into the lift of a word: its value at the unit of `𝒩`. -/
def mapUnitVec {U : List (LiftObj M xfer roots conj keep positive d hpc)} (h : Matrix (LL k U) (LL k []) ℂ) : LL k U → ℂ :=
  h *ᵥ fun p => (frobRegAlg R).unit p.1

/-- **A reading of the algebra of a string in the signed coordinates at `e`** (Lemma 15.75 (T2e), *the algebra of a
string*, *two spaces*), for pairs of numbered summands for the letters, the product `μ` of `𝖠₀`, the adjoint
coefficients `Sw` of the word, the unit `one` of the product `𝖠_T = 𝖠₁ ⊗_𝒩 ⋯ ⊗_𝒩 𝖠_N` of the algebras of the cut
letters, the product `m` of `𝖠_T` as a map of the calculus, a super space `S_T` with a parity `par`, and the reading
`Ξ` of the coordinate space of `𝖠_T` as matrices of `S_T`. With `𝖣` the physical space of `𝖠_T` (`stringDomain`,
of dimension `d^{2N} tr L_e`) and `P` its projection:
* **physical**: `𝖣` is closed under the product of the word (formed with the passages of the factors through one
  another) and under adjoints, with the unit `one`; the chart `ch_T` is multiplicative on `𝖣`, carries `one` to the
  identity `(L_e ⊗ 1) T` of `eT`, respects adjoints, keeps the inner products (those of `𝖠_T` normalised by its unit: `⟨u, u⟩ tr(ch(v)^* ch(w)) =
  tr((L_e ⊗ 1) T) ⟨v, w⟩`), is injective on `𝖣`,
  and its image of `𝖣` is the set of the operators of `eT` commuting with the right action of `𝒩`;
* **signed**: `P` and `m` are maps of the calculus at `e`, `m` reads the product of `𝖣` on the maps from the unit;
  `Ξ` is a bijection from the coordinate space of `𝖠_T`, the range of `ω(P)` (of dimension `d^{2N}`), onto all
  matrices of `S_T`, of both parities, multiplicative for the product `ω(m)` read through the splitting of the
  coordinates, carrying the parity of the coordinates to that of `S_T` and the unit to `1`; the matrix of a map from
  the unit into `𝖠_T` lies in the coordinate space. -/
def ReadingLaws (e : Fin k → ℂ)
    (ω : CutSignedCoords (cutLiftCalc M xfer roots conj keep positive d lxfer hpc hper R e))
    (ys : List (Cs.X pieceSort)) (pairs : Fin ys.length → Cs.X centreSortJ × Cs.X centreSortJ)
    (μ : Matrix (Z₀).L ((Z₀).L × (Z₀).L) ℂ)
    (Sw : Matrix (wordL M xfer roots conj keep positive d hpc (zw ys.length))
      (wordL M xfer roots conj keep positive d hpc (zw ys.length)) ℂ)
    (one : LL k (zw ys.length) → ℂ)
    (m : Matrix (LL k (zw ys.length)) (LL k (zw ys.length ++ zw ys.length)) ℂ)
    (S : Type) [Fintype S] [DecidableEq S] (par : S → ZMod 2)
    (Ξ : (ω.S (zw ys.length) → ℂ) →ₗ[ℂ] Matrix S S ℂ) : Prop :=
  (∀ t l, B₀ t * B₀ l = ∑ j, μ j (t, l) • B₀ j) ∧
  (∀ v ∈ stringDomain M xfer roots conj keep positive d lxfer hpc R e ys.length pairs, ∀ w ∈ stringDomain M xfer roots conj keep positive d lxfer hpc R e ys.length pairs,
    liftChartProduct (frobRegAlg R) (wordNumPass M xfer roots conj keep positive d lxfer hpc R ys.length)
        (stringMul M xfer roots conj keep positive d hpc μ ys.length) v w ∈ stringDomain M xfer roots conj keep positive d lxfer hpc R e ys.length pairs ∧
    pieceStringChart M xfer roots conj keep positive d lxfer hpc R e ys (liftChartProduct (frobRegAlg R) (wordNumPass M xfer roots conj keep positive d lxfer hpc R ys.length)
        (stringMul M xfer roots conj keep positive d hpc μ ys.length) v w) =
      pieceStringChart M xfer roots conj keep positive d lxfer hpc R e ys v * pieceStringChart M xfer roots conj keep positive d lxfer hpc R e ys w) ∧
  (one ∈ stringDomain M xfer roots conj keep positive d lxfer hpc R e ys.length pairs ∧
    pieceStringChart M xfer roots conj keep positive d lxfer hpc R e ys one =
      (leftMulR (frobRegAlg R) e ⊗ₖ (1 : Matrix ((DWn) ys.length) ((DWn) ys.length) ℂ)) * pieceString M xfer roots conj keep positive d lxfer hpc R ys) ∧
  (∀ v ∈ stringDomain M xfer roots conj keep positive d lxfer hpc R e ys.length pairs,
    liftChartStar (frobRegAlg R) (wordNumPass M xfer roots conj keep positive d lxfer hpc R ys.length) Sw v ∈ stringDomain M xfer roots conj keep positive d lxfer hpc R e ys.length pairs ∧
    pieceStringChart M xfer roots conj keep positive d lxfer hpc R e ys (liftChartStar (frobRegAlg R) (wordNumPass M xfer roots conj keep positive d lxfer hpc R ys.length) Sw v) =
      (pieceStringChart M xfer roots conj keep positive d lxfer hpc R e ys v)ᴴ) ∧
  (star one ⬝ᵥ one ≠ 0 ∧ ∀ v ∈ stringDomain M xfer roots conj keep positive d lxfer hpc R e ys.length pairs, ∀ w ∈ stringDomain M xfer roots conj keep positive d lxfer hpc R e ys.length pairs,
    (star one ⬝ᵥ one) * Matrix.trace ((pieceStringChart M xfer roots conj keep positive d lxfer hpc R e ys v)ᴴ * pieceStringChart M xfer roots conj keep positive d lxfer hpc R e ys w) =
      Matrix.trace ((leftMulR (frobRegAlg R) e ⊗ₖ (1 : Matrix ((DWn) ys.length) ((DWn) ys.length) ℂ)) *
        pieceString M xfer roots conj keep positive d lxfer hpc R ys) * (star v ⬝ᵥ w)) ∧
  Set.InjOn (pieceStringChart M xfer roots conj keep positive d lxfer hpc R e ys) (stringDomain M xfer roots conj keep positive d lxfer hpc R e ys.length pairs) ∧
  (∀ X : Matrix (Fin k × (DWn) ys.length) (Fin k × (DWn) ys.length) ℂ,
    (∃ v ∈ stringDomain M xfer roots conj keep positive d lxfer hpc R e ys.length pairs, pieceStringChart M xfer roots conj keep positive d lxfer hpc R e ys v = X) ↔
    ((leftMulR (frobRegAlg R) e ⊗ₖ (1 : Matrix ((DWn) ys.length) ((DWn) ys.length) ℂ)) *
        pieceString M xfer roots conj keep positive d lxfer hpc R ys * X = X ∧
      X * ((leftMulR (frobRegAlg R) e ⊗ₖ (1 : Matrix ((DWn) ys.length) ((DWn) ys.length) ℂ)) *
        pieceString M xfer roots conj keep positive d lxfer hpc R ys) = X ∧
      ∀ z, X * numRightString M xfer roots conj keep positive d lxfer hpc R ys.length z = numRightString M xfer roots conj keep positive d lxfer hpc R ys.length z * X)) ∧
  stringDomainProj M xfer roots conj keep positive d lxfer hpc R e ys.length pairs ∈ (cutLiftCalc M xfer roots conj keep positive d lxfer hpc hper R e).maps (zw ys.length) (zw ys.length) ∧
  m ∈ (cutLiftCalc M xfer roots conj keep positive d lxfer hpc hper R e).maps (zw ys.length ++ zw ys.length) (zw ys.length) ∧
  (∀ v ∈ stringDomain M xfer roots conj keep positive d lxfer hpc R e ys.length pairs, ∀ w ∈ stringDomain M xfer roots conj keep positive d lxfer hpc R e ys.length pairs,
    vecCol M xfer roots conj keep positive d lxfer hpc R (zw ys.length) v ∈ (cutLiftCalc M xfer roots conj keep positive d lxfer hpc hper R e).maps [] (zw ys.length) →
    vecCol M xfer roots conj keep positive d lxfer hpc R (zw ys.length) w ∈ (cutLiftCalc M xfer roots conj keep positive d lxfer hpc hper R e).maps [] (zw ys.length) →
    m * liftWordProd M xfer roots conj keep positive d lxfer hpc R (vecCol M xfer roots conj keep positive d lxfer hpc R (zw ys.length) v) (vecCol M xfer roots conj keep positive d lxfer hpc R (zw ys.length) w) =
      vecCol M xfer roots conj keep positive d lxfer hpc R (zw ys.length) (liftChartProduct (frobRegAlg R) (wordNumPass M xfer roots conj keep positive d lxfer hpc R ys.length)
        (stringMul M xfer roots conj keep positive d hpc μ ys.length) v w)) ∧
  Set.BijOn Ξ (LinearMap.range (Matrix.toLin' (ω.ω (zw ys.length) (zw ys.length)
    (stringDomainProj M xfer roots conj keep positive d lxfer hpc R e ys.length pairs)))) Set.univ ∧
  (∀ c₁ ∈ LinearMap.range (Matrix.toLin' (ω.ω (zw ys.length) (zw ys.length) (stringDomainProj M xfer roots conj keep positive d lxfer hpc R e ys.length pairs))),
    ∀ c₂ ∈ LinearMap.range (Matrix.toLin' (ω.ω (zw ys.length) (zw ys.length) (stringDomainProj M xfer roots conj keep positive d lxfer hpc R e ys.length pairs))),
      Ξ (ω.ω (zw ys.length ++ zw ys.length) (zw ys.length) m *ᵥ
          fun s => c₁ (ω.split (zw ys.length) (zw ys.length) s).1 * c₂ (ω.split (zw ys.length) (zw ys.length) s).2) =
        Ξ c₁ * Ξ c₂) ∧
  (∀ c, Ξ (parityOpS (ω.par (zw ys.length)) *ᵥ c) = parityOpS par * Ξ c * parityOpS par) ∧
  (vecCol M xfer roots conj keep positive d lxfer hpc R (zw ys.length) one ∈ (cutLiftCalc M xfer roots conj keep positive d lxfer hpc hper R e).maps [] (zw ys.length) ∧
    Ξ (stringColOf (ω.ω [] (zw ys.length) (vecCol M xfer roots conj keep positive d lxfer hpc R (zw ys.length) one))) = 1) ∧
  ∀ z ∈ (cutLiftCalc M xfer roots conj keep positive d lxfer hpc hper R e).maps [] (zw ys.length), stringDomainProj M xfer roots conj keep positive d lxfer hpc R e ys.length pairs * z = z →
    stringColOf (ω.ω [] (zw ys.length) z) ∈
      LinearMap.range (Matrix.toLin' (ω.ω (zw ys.length) (zw ys.length) (stringDomainProj M xfer roots conj keep positive d lxfer hpc R e ys.length pairs)))

/-- **`1_{T₁} ⊗_𝒩 X`** for an operator `X` on the lift `𝒩 ⊗ (Vᵛ V)^{n′}` of a string `T′`, on the string `T₁ T′`,
letter by letter: `X` placed after the doubled wires of the letters of `T₁`. -/
def oneTensorStr (T' : List (Cs.X pieceSort)) :
    (T₁ : List (Cs.X pieceSort)) → Matrix (Fin k × (DWn) T'.length) (Fin k × (DWn) T'.length) ℂ →
      Matrix (Fin k × (DWn) (T₁ ++ T').length) (Fin k × (DWn) (T₁ ++ T').length) ℂ
  | [], X => X
  | _ :: T₁, X => (afterDoubled M xfer roots conj keep positive d lxfer hpc R (oneTensorStr T' T₁ X)).submatrix
      (doubledSplit (T₁ ++ T').length) (doubledSplit (T₁ ++ T').length)

/-- **The closure of the letters of `T₁` from the left** of an operator on the lift of the string `T₁ T′`, letter by
letter: the doubled wire of each letter closed from the left, the numbering carried past it ((15.tpt)). -/
def closeLeftStr (T' : List (Cs.X pieceSort)) :
    (T₁ : List (Cs.X pieceSort)) → Matrix (Fin k × (DWn) (T₁ ++ T').length) (Fin k × (DWn) (T₁ ++ T').length) ℂ →
      Matrix (Fin k × (DWn) T'.length) (Fin k × (DWn) T'.length) ℂ
  | [], Y => Y
  | _ :: T₁, Y => closeLeftStr T' T₁ (closeLeftBeside (R.carrierPass (doubledCarrier M xfer roots conj keep positive d lxfer hpc))
      (Y.submatrix (doubledSplit (T₁ ++ T').length).symm (doubledSplit (T₁ ++ T').length).symm))

/-- **The partial trace over the first factor** of a matrix of a space split as `S₁ × S₂`. -/
def ptrLeftOf {S S₁ S₂ : Type} [Fintype S₁] (σ : S ≃ S₁ × S₂) (A : Matrix S S ℂ) : Matrix S₂ S₂ ℂ :=
  Matrix.of fun a b => ∑ s, A (σ.symm (s, a)) (σ.symm (s, b))

/-- The word of a string `T₁ T′` is the word of `T₁` followed by that of `T′`. -/
theorem zw_append (T₁ T' : List (Cs.X pieceSort)) :
    zw (T₁ ++ T').length = zw T₁.length ++ zw T'.length := by
  simp only [zeroWord, List.length_append, List.replicate_add]

/-- **The inverse of the transport on the words** along the string `xs` at the cuts `e` and `ẽ = f`: on every map `h′` of
the calculus at `ẽ` between the lifts of two words, `τ h′` is a map at `e` whose transport along the string is `h′`,
`R_{X′,T₁}(τ h′ ⊗ 1) = (1_{T₁} ⊗ h′) R_{X,T₁}` on `e X^♮ ⊗_𝒩 T₁` (the transport along the dual string). -/
def InvTransportW (xs : List (Cs.X pieceSort)) (e f : Fin k → ℂ)
    (τ : ∀ U U' : List (LiftObj M xfer roots conj keep positive d hpc), Matrix (LL k U') (LL k U) ℂ →ₗ[ℂ]
      Matrix (LL k U') (LL k U) ℂ) : Prop :=
  ∀ (U U' : List (LiftObj M xfer roots conj keep positive d hpc)) (h' : Matrix (LL k U') (LL k U) ℂ),
    h' ∈ calcW M xfer roots conj keep positive d lxfer hpc hper R U U' f → StrRelW M xfer roots conj keep positive d lxfer hpc R xs U U' e (τ U U' h') h'

/-- **(T2e) in the signed coordinates** at the cuts `e` and `ẽ = f` of the string `T₁ = xs` from `k₀` to `k₁`: for
signed coordinates `ω` at `e` and a reading `τ` of the calculus at `ẽ` in that at `e` inverse to the transport, on the maps
of the lifts and on the words (`InvTransportW`),
* for every string `T` running from `k₀`, the algebra of `T` has a reading in the coordinates at `e` (`ReadingLaws`):
  `ch_T` is an isomorphism of algebras keeping inner products and adjoints from `𝖠_T` onto the operators of `eT`
  commuting with the right action, and in the coordinates at `e` the object `𝖠_T`, with its multiplication, is the
  algebra of all matrices of `S_T`;
* for `T = T₁ T′` with `T′` running from `k₁`, readings of `T` and `T₁` at `e` and of `T′` at `ẽ` in the carried
  coordinates, the physical space of `T` being the balanced product of those of `T₁` and `T′`, with a splitting
  `S_T ≃ S₁ × S_{T′}` reading the product of two coordinate vectors as in the graded tensor product,
  `Ξ(c₁ ⊗ c′) = Ξ₁(c₁) ⊗ Ξ′(c′₀) + Ξ₁(c₁) γ₁ ⊗ Ξ′(c′₁)` (`c′₀`, `c′₁` the even and odd parts, `γ₁` the parity), such that:
  `ch_T(u₁ ⊗ x′) = 1_{T₁} ⊗ ch_{T′}(tp_{T₁}(x′))` for every map `x′` of the calculus at `e` from the unit into `𝖠_{T′}`;
  `ω_e(1 ⊗ X) = 1 ⊗ ω(X)` for the vector `b ∈ 𝖠_{T′}` at `ẽ` of an operator `X` of `ẽ T′`, the vector of `1 ⊗ X` at `e` read in
  the coordinates at `e` and the vector of `X` in the coordinates carried along `T₁`;
  and for an operator `K` on `eT` passed by the lifts, with the vector `z ∈ 𝖠_T` at `e`, the operator `K′` left by the closure of
  the letters of `T₁` from the left has the vector `n` at `ẽ` with `τ(n) = (u₁^♯ ⊗ 1) z`, `u₁^♯ = D₁ u₁^*` the dual of the
  unit `u₁` of `𝖠_{T₁}` for the inner product in which `u₁^* u₁ = resdim e` (a nonzero multiple `D₁` of the inner
  product of the lift, fixed by `T₁`), and its matrix at `ẽ` is the partial trace over `S₁` of the matrix of `K` at
  `e`. -/
def T2eCoords (xs : List (Cs.X pieceSort)) (k₀ k₁ e f : Fin k → ℂ) : Prop :=
  ∀ (ω : CutSignedCoords (cutLiftCalc M xfer roots conj keep positive d lxfer hpc hper R e)) (τ : CalcReading (cutLiftCalc M xfer roots conj keep positive d lxfer hpc hper R e) (cutLiftCalc M xfer roots conj keep positive d lxfer hpc hper R f)),
    InvTransport M xfer roots conj keep positive d lxfer hpc hper R xs e f τ.τ →
    InvTransportW M xfer roots conj keep positive d lxfer hpc hper R xs e f τ.τ →
    (∀ L' : List (Cs.X pieceSort × (Fin k → ℂ)),
      (printedCuts M xfer roots conj keep positive d lxfer hpc R).StringRuns (MinimalRealisableCentralProj M xfer roots conj keep positive d lxfer hpc hper R) k₀
        (L'.map fun p => (pieceProj M xfer roots conj keep positive d lxfer hpc R p.1, p.2)) →
      ∃ (pairs : Fin (L'.map Prod.fst).length → Cs.X centreSortJ × Cs.X centreSortJ) (μ : Matrix (Z₀).L ((Z₀).L × (Z₀).L) ℂ)
        (Sw : Matrix (wordL M xfer roots conj keep positive d hpc (zw (L'.map Prod.fst).length)) (wordL M xfer roots conj keep positive d hpc (zw (L'.map Prod.fst).length)) ℂ)
        (one : LL k (zw (L'.map Prod.fst).length) → ℂ) (m : Matrix (LL k (zw (L'.map Prod.fst).length)) (LL k ((zw (L'.map Prod.fst).length) ++ (zw (L'.map Prod.fst).length))) ℂ)
        (S : Type) (_ : Fintype S) (_ : DecidableEq S) (par : S → ZMod 2)
        (Ξ : (ω.S (zw (L'.map Prod.fst).length) → ℂ) →ₗ[ℂ] Matrix S S ℂ),
        ReadingLaws M xfer roots conj keep positive d lxfer hpc hper R e ω (L'.map Prod.fst) pairs μ Sw one m S par Ξ) ∧
    ∀ L' : List (Cs.X pieceSort × (Fin k → ℂ)),
      (printedCuts M xfer roots conj keep positive d lxfer hpc R).StringRuns (MinimalRealisableCentralProj M xfer roots conj keep positive d lxfer hpc hper R) k₁
        (L'.map fun p => (pieceProj M xfer roots conj keep positive d lxfer hpc R p.1, p.2)) →
      ∃ (pairs : Fin (xs ++ L'.map Prod.fst).length → Cs.X centreSortJ × Cs.X centreSortJ) (μ : Matrix (Z₀).L ((Z₀).L × (Z₀).L) ℂ)
        (Sw : Matrix (wordL M xfer roots conj keep positive d hpc (zw (xs ++ L'.map Prod.fst).length)) (wordL M xfer roots conj keep positive d hpc (zw (xs ++ L'.map Prod.fst).length)) ℂ)
        (one : LL k (zw (xs ++ L'.map Prod.fst).length) → ℂ) (m : Matrix (LL k (zw (xs ++ L'.map Prod.fst).length)) (LL k ((zw (xs ++ L'.map Prod.fst).length) ++ (zw (xs ++ L'.map Prod.fst).length))) ℂ)
        (S : Type) (_ : Fintype S) (_ : DecidableEq S) (par : S → ZMod 2)
        (Ξ : (ω.S (zw (xs ++ L'.map Prod.fst).length) → ℂ) →ₗ[ℂ] Matrix S S ℂ)
        (pairs₁ : Fin xs.length → Cs.X centreSortJ × Cs.X centreSortJ) (μ₁ : Matrix (Z₀).L ((Z₀).L × (Z₀).L) ℂ)
        (Sw₁ : Matrix (wordL M xfer roots conj keep positive d hpc (zw xs.length)) (wordL M xfer roots conj keep positive d hpc (zw xs.length)) ℂ)
        (one₁ : LL k (zw xs.length) → ℂ) (m₁ : Matrix (LL k (zw xs.length)) (LL k ((zw xs.length) ++ (zw xs.length))) ℂ)
        (S₁ : Type) (_ : Fintype S₁) (_ : DecidableEq S₁) (par₁ : S₁ → ZMod 2)
        (Ξ₁ : (ω.S (zw xs.length) → ℂ) →ₗ[ℂ] Matrix S₁ S₁ ℂ)
        (pairs' : Fin (L'.map Prod.fst).length → Cs.X centreSortJ × Cs.X centreSortJ) (μ' : Matrix (Z₀).L ((Z₀).L × (Z₀).L) ℂ)
        (Sw' : Matrix (wordL M xfer roots conj keep positive d hpc (zw (L'.map Prod.fst).length)) (wordL M xfer roots conj keep positive d hpc (zw (L'.map Prod.fst).length)) ℂ)
        (one' : LL k (zw (L'.map Prod.fst).length) → ℂ) (m' : Matrix (LL k (zw (L'.map Prod.fst).length)) (LL k ((zw (L'.map Prod.fst).length) ++ (zw (L'.map Prod.fst).length))) ℂ)
        (S' : Type) (_ : Fintype S') (_ : DecidableEq S') (par' : S' → ZMod 2)
        (Ξ' : ((ω.carried τ).S (zw (L'.map Prod.fst).length) → ℂ) →ₗ[ℂ] Matrix S' S' ℂ)
        (σ : S ≃ S₁ × S'),
        ReadingLaws M xfer roots conj keep positive d lxfer hpc hper R e ω (xs ++ L'.map Prod.fst) pairs μ Sw one m S par Ξ ∧
        ReadingLaws M xfer roots conj keep positive d lxfer hpc hper R e ω xs pairs₁ μ₁ Sw₁ one₁ m₁ S₁ par₁ Ξ₁ ∧
        ReadingLaws M xfer roots conj keep positive d lxfer hpc hper R f (ω.carried τ) (L'.map Prod.fst) pairs' μ' Sw' one' m' S' par' Ξ' ∧
        (stringDomainProj M xfer roots conj keep positive d lxfer hpc R e (xs ++ L'.map Prod.fst).length pairs).submatrix (Equiv.cast (congrArg (fun U => LL k U) (zw_append (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep) (positive := positive) (d := d) (lxfer := lxfer) (hpc := hpc) xs (L'.map Prod.fst)))).symm (Equiv.cast (congrArg (fun U => LL k U) (zw_append (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep) (positive := positive) (d := d) (lxfer := lxfer) (hpc := hpc) xs (L'.map Prod.fst)))).symm =
          liftWordProd M xfer roots conj keep positive d lxfer hpc R (stringDomainProj M xfer roots conj keep positive d lxfer hpc R e xs.length pairs₁)
            (τ.τ (zw (L'.map Prod.fst).length) (zw (L'.map Prod.fst).length) (stringDomainProj M xfer roots conj keep positive d lxfer hpc R f (L'.map Prod.fst).length pairs')) ∧
        (∀ c₁ ∈ LinearMap.range (Matrix.toLin' (ω.ω (zw xs.length) (zw xs.length) (stringDomainProj M xfer roots conj keep positive d lxfer hpc R e xs.length pairs₁))),
          ∀ c' ∈ LinearMap.range (Matrix.toLin' ((ω.carried τ).ω (zw (L'.map Prod.fst).length) (zw (L'.map Prod.fst).length) (stringDomainProj M xfer roots conj keep positive d lxfer hpc R f (L'.map Prod.fst).length pairs'))),
            Ξ (fun s => c₁ (ω.split (zw xs.length) (zw (L'.map Prod.fst).length) (Equiv.cast (congrArg ω.S (zw_append (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep) (positive := positive) (d := d) (lxfer := lxfer) (hpc := hpc) xs (L'.map Prod.fst))) s)).1 *
                c' (ω.split (zw xs.length) (zw (L'.map Prod.fst).length) (Equiv.cast (congrArg ω.S (zw_append (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep) (positive := positive) (d := d) (lxfer := lxfer) (hpc := hpc) xs (L'.map Prod.fst))) s)).2) =
              (Ξ₁ c₁ ⊗ₖ Ξ' ((1 / 2 : ℂ) • (c' + parityOpS ((ω.carried τ).par (zw (L'.map Prod.fst).length)) *ᵥ c')) +
                (Ξ₁ c₁ * parityOpS par₁) ⊗ₖ Ξ' ((1 / 2 : ℂ) • (c' - parityOpS ((ω.carried τ).par (zw (L'.map Prod.fst).length)) *ᵥ c'))).submatrix σ σ) ∧
        (∀ x' ∈ (cutLiftCalc M xfer roots conj keep positive d lxfer hpc hper R e).maps [] (zw (L'.map Prod.fst).length),
          ∀ b ∈ (cutLiftCalc M xfer roots conj keep positive d lxfer hpc hper R f).maps [] (zw (L'.map Prod.fst).length), τ.τ [] (zw (L'.map Prod.fst).length) b = x' →
            pieceStringChart M xfer roots conj keep positive d lxfer hpc R e (xs ++ L'.map Prod.fst)
                (mapUnitVec M xfer roots conj keep positive d lxfer hpc R ((liftWordProd M xfer roots conj keep positive d lxfer hpc R (vecCol M xfer roots conj keep positive d lxfer hpc R (zw xs.length) one₁) x').submatrix
                  (Equiv.cast (congrArg (fun U => LL k U) (zw_append (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep) (positive := positive) (d := d) (lxfer := lxfer) (hpc := hpc) xs (L'.map Prod.fst)))) id)) =
              (leftMulR (frobRegAlg R) e ⊗ₖ (1 : Matrix ((DWn) (xs ++ L'.map Prod.fst).length) ((DWn) (xs ++ L'.map Prod.fst).length) ℂ)) *
                pieceString M xfer roots conj keep positive d lxfer hpc R (xs ++ L'.map Prod.fst) *
                oneTensorStr M xfer roots conj keep positive d lxfer hpc R (L'.map Prod.fst) xs (pieceStringChart M xfer roots conj keep positive d lxfer hpc R f (L'.map Prod.fst) (mapUnitVec M xfer roots conj keep positive d lxfer hpc R b)) *
                pieceString M xfer roots conj keep positive d lxfer hpc R (xs ++ L'.map Prod.fst)) ∧
        (∀ b ∈ (cutLiftCalc M xfer roots conj keep positive d lxfer hpc hper R f).maps [] (zw (L'.map Prod.fst).length), ∀ z ∈ (cutLiftCalc M xfer roots conj keep positive d lxfer hpc hper R e).maps [] (zw (xs ++ L'.map Prod.fst).length),
          stringDomainProj M xfer roots conj keep positive d lxfer hpc R f (L'.map Prod.fst).length pairs' * b = b →
          stringDomainProj M xfer roots conj keep positive d lxfer hpc R e (xs ++ L'.map Prod.fst).length pairs * z = z →
          pieceStringChart M xfer roots conj keep positive d lxfer hpc R e (xs ++ L'.map Prod.fst) (mapUnitVec M xfer roots conj keep positive d lxfer hpc R z) =
              (leftMulR (frobRegAlg R) e ⊗ₖ (1 : Matrix ((DWn) (xs ++ L'.map Prod.fst).length) ((DWn) (xs ++ L'.map Prod.fst).length) ℂ)) *
                pieceString M xfer roots conj keep positive d lxfer hpc R (xs ++ L'.map Prod.fst) *
                oneTensorStr M xfer roots conj keep positive d lxfer hpc R (L'.map Prod.fst) xs (pieceStringChart M xfer roots conj keep positive d lxfer hpc R f (L'.map Prod.fst) (mapUnitVec M xfer roots conj keep positive d lxfer hpc R b)) *
                pieceString M xfer roots conj keep positive d lxfer hpc R (xs ++ L'.map Prod.fst) →
            ω.ω [] ((zw xs.length) ++ (zw (L'.map Prod.fst).length)) (z.submatrix (Equiv.cast (congrArg (fun U => LL k U) (zw_append (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep) (positive := positive) (d := d) (lxfer := lxfer) (hpc := hpc) xs (L'.map Prod.fst)))).symm id) =
              (ω.ω [] (zw xs.length) (vecCol M xfer roots conj keep positive d lxfer hpc R (zw xs.length) one₁) ⊗ₖ (ω.carried τ).ω [] (zw (L'.map Prod.fst).length) b).submatrix
                (ω.split (zw xs.length) (zw (L'.map Prod.fst).length)) (ω.split [] [])) ∧
        ∃ D₁ : ℂ, D₁ ≠ 0 ∧
        ∀ z ∈ (cutLiftCalc M xfer roots conj keep positive d lxfer hpc hper R e).maps [] (zw (xs ++ L'.map Prod.fst).length), ∀ n ∈ (cutLiftCalc M xfer roots conj keep positive d lxfer hpc hper R f).maps [] (zw (L'.map Prod.fst).length),
          stringDomainProj M xfer roots conj keep positive d lxfer hpc R e (xs ++ L'.map Prod.fst).length pairs * z = z →
          stringDomainProj M xfer roots conj keep positive d lxfer hpc R f (L'.map Prod.fst).length pairs' * n = n →
          pieceStringChart M xfer roots conj keep positive d lxfer hpc R f (L'.map Prod.fst) (mapUnitVec M xfer roots conj keep positive d lxfer hpc R n) =
              closeLeftStr M xfer roots conj keep positive d lxfer hpc R (L'.map Prod.fst) xs (pieceStringChart M xfer roots conj keep positive d lxfer hpc R e (xs ++ L'.map Prod.fst) (mapUnitVec M xfer roots conj keep positive d lxfer hpc R z)) →
            τ.τ [] (zw (L'.map Prod.fst).length) n = liftWordProd M xfer roots conj keep positive d lxfer hpc R (vecCol M xfer roots conj keep positive d lxfer hpc R (zw xs.length) (star D₁ • one₁))ᴴ (1 : Matrix (LL k (zw (L'.map Prod.fst).length)) (LL k (zw (L'.map Prod.fst).length)) ℂ) *
                z.submatrix (Equiv.cast (congrArg (fun U => LL k U) (zw_append (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep) (positive := positive) (d := d) (lxfer := lxfer) (hpc := hpc) xs (L'.map Prod.fst)))).symm id ∧
            Ξ' (stringColOf ((ω.carried τ).ω [] (zw (L'.map Prod.fst).length) n)) = ptrLeftOf σ (Ξ (stringColOf (ω.ω [] (zw (xs ++ L'.map Prod.fst).length) z)))

/-- **Lemma 15.75 (T2)** at the cuts `e` and `ẽ = f` of a string with the labels `xs` from `k₀` to `k₁`: the clauses
(T2a) to (T2e). -/
def T2Clauses (O : OuterOpening (shoreFamily M)) (xs : List (Cs.X pieceSort)) (k₀ k₁ e f : Fin k → ℂ) : Prop :=
  T2a M xfer roots conj keep positive d lxfer hpc hper R xs e f ∧
  T2b M xfer roots conj keep positive d lxfer hpc hper R xs e f ∧
  T2c M xfer roots conj keep positive d lxfer hpc hper R O xs e f ∧
  T2d M xfer roots conj keep positive d lxfer hpc hper R xs e f ∧
  T2e M xfer roots conj keep positive d lxfer hpc hper R xs k₀ e f ∧
  T2eCoords M xfer roots conj keep positive d lxfer hpc hper R xs k₀ k₁ e f

end SymPlGH.Paper.Section15Steps
