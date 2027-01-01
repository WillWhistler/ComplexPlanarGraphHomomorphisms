module

public import SymPlGH.Paper.Section15Lemma1575AssemblyDefsE
public import SymPlGH.Paper.Section15PiecesT3_1572StringL4Defs

/-!
# Lemma 15.75 (T2e) as printed at the family of Lemma 15.67(a): the adjoint and the closure from the right

For signed coordinates `ω` of the calculus of the lifts at a cut `e` and a string `T` of pieces:

* `ReadingKeepsAdjoints`, `ReadingLawsStar`: a reading `Ξ` of the algebra of `T` as the matrices of `S_T`
  (`ReadingLaws`) that **reads the adjoint element as the adjoint matrix**: when the vectors `z`, `z′` at `e` of
  operators of `eT` have charts adjoint to one another, `Ξ(ω z′) = Ξ(ω z)ᴴ`;
* `StringLiftOp`, `CutKindOp`, `KindHasVector`: the maps of the lifts on a string, the operators on `eT` of the
  kind of (T2e) (cuts of combinations of them), and their vectors at `e`;
* `closeRightStr`, `ptrRightOf`: the closure of the last letters of a string from the right by their cups (the partial
  trace over their doubled wires), and the partial trace over the second factor;
* `T2eCoordsFull`: (T2e) in the signed coordinates as printed: `T2eCoords` with every reading keeping adjoints and
  every operator of the kind of (T2e) having a vector; the closures of such an operator from the left and from the
  right operators of the same kind; and the closure of the letters of `T′` in `T = T₁ T′` from the right read as the
  partial trace over their factors;
* `T2ClausesFull`: (T2a) to (T2e) as printed.

Paper: Lemma 15.75 (T2e); clause (AL4).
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

/-- The coordinates of `𝒩 ⊗ (Vᵛ V)^{m + n}`, the string of `T₁ T′` with `m` and `n` letters, as those of
`𝒩 ⊗ (Vᵛ V)^m` followed by those of `(Vᵛ V)^n`. -/
def stringSplitRight {q k : ℕ} {ι : Type} (T₁ T' : List ι) :
    Fin k × strType q (doubledWord (T₁ ++ T').length) ≃
      (Fin k × strType q (doubledWord T₁.length)) × strType q (doubledWord T'.length) :=
  (Equiv.prodCongr (Equiv.refl _)
    ((Equiv.cast (congrArg (fun n => strType q (doubledWord n))
      (by rw [List.length_append, Nat.add_comm]))).trans (doubledAppend T'.length T₁.length))).trans
    (Equiv.prodAssoc _ _ _).symm

/-- **The closure of the letters of `T′` from the right** of an operator on the lift of the string `T₁ T′`: the doubled
wires of the letters of `T′` closed by their cups on the right, the partial trace over their coordinates. -/
def closeRightStr {q k : ℕ} {ι : Type} (T₁ T' : List ι)
    (Y : Matrix (Fin k × strType q (doubledWord (T₁ ++ T').length)) (Fin k × strType q (doubledWord (T₁ ++ T').length)) ℂ) :
    Matrix (Fin k × strType q (doubledWord T₁.length)) (Fin k × strType q (doubledWord T₁.length)) ℂ :=
  Matrix.of fun a b => ∑ t, Y ((stringSplitRight T₁ T').symm (a, t)) ((stringSplitRight T₁ T').symm (b, t))

/-- **The partial trace over the second factor** of a matrix of a space split as `S₁ × S₂`. -/
def ptrRightOf {S S₁ S₂ : Type} [Fintype S₂] (σ : S ≃ S₁ × S₂) (A : Matrix S S ℂ) : Matrix S₁ S₁ ℂ :=
  Matrix.of fun a b => ∑ s, A (σ.symm (a, s)) (σ.symm (b, s))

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


/-- **A map of the lifts on a string**: a realisable operator on `𝒩 ⊗ (Vᵛ V)^n` commuting with the two actions of `𝒩`
and with the passages of the lifts of all objects of grade zero through the string. -/
def StringLiftOp (n : ℕ) (X : Matrix (Fin k × (DWn) n) (Fin k × (DWn) n) ℂ) : Prop :=
  LiftNumberingRealisable M xfer roots conj keep positive d lxfer hpc hper R
      (jointLegCarrier lxfer (partCFamily M xfer roots conj keep positive d hpc) (doubledWord n))
      (jointLegCarrier lxfer (partCFamily M xfer roots conj keep positive d hpc) (doubledWord n))
      (KindCharts.legString (shoreKindCharts M) (doubledWord n))
      (KindCharts.legString (shoreKindCharts M) (doubledWord n)) X ∧
    (∀ z, (leftMulR (frobRegAlg R) z ⊗ₖ (1 : Matrix ((DWn) n) ((DWn) n) ℂ)) * X =
      X * (leftMulR (frobRegAlg R) z ⊗ₖ (1 : Matrix ((DWn) n) ((DWn) n) ℂ))) ∧
    (∀ z, X * numRightString M xfer roots conj keep positive d lxfer hpc R n z =
      numRightString M xfer roots conj keep positive d lxfer hpc R n z * X) ∧
    StringLiftPassed M xfer roots conj keep positive d lxfer hpc R n X

/-- **An operator on `eT` of the kind of (T2e)**: the cut `(L_e ⊗ 1) T K₀ T` by `e` and the pieces of `T` of a
combination `K₀` of maps of the lifts on the string. -/
def CutKindOp (e : Fin k → ℂ) (ys : List (Cs.X pieceSort))
    (K : Matrix (Fin k × (DWn) ys.length) (Fin k × (DWn) ys.length) ℂ) : Prop :=
  ∃ K₀ ∈ Submodule.span ℂ {X | StringLiftOp M xfer roots conj keep positive d lxfer hpc hper R ys.length X},
    K = (leftMulR (frobRegAlg R) e ⊗ₖ (1 : Matrix ((DWn) ys.length) ((DWn) ys.length) ℂ)) *
      pieceString M xfer roots conj keep positive d lxfer hpc R ys * K₀ *
      pieceString M xfer roots conj keep positive d lxfer hpc R ys

/-- **An operator of the kind has a vector at `e`** (Lemma 15.75 (T2e)): it is the chart of a map of the calculus at
`e` from the unit into the product of the factors, fixed by the domain projection. -/
def KindHasVector (e : Fin k → ℂ) (ys : List (Cs.X pieceSort))
    (pairs : Fin ys.length → Cs.X centreSortJ × Cs.X centreSortJ) : Prop :=
  ∀ K, CutKindOp M xfer roots conj keep positive d lxfer hpc hper R e ys K →
    ∃ z ∈ (cutLiftCalc M xfer roots conj keep positive d lxfer hpc hper R e).maps [] (zw ys.length),
      stringDomainProj M xfer roots conj keep positive d lxfer hpc R e ys.length pairs * z = z ∧
      pieceStringChart M xfer roots conj keep positive d lxfer hpc R e ys (mapUnitVec M xfer roots conj keep positive d lxfer hpc R z) = K

/-- **The adjoint element is read as the adjoint matrix** (Lemma 15.75 (T2e), clause (AL4)): for vectors `z`, `z′` at
`e` of operators of `eT` (maps of the calculus at `e` from the unit into the lift of the word, fixed by the domain
projection) whose charts are adjoint, `ch_T(z′) = ch_T(z)ᴴ`, the reading of `z′` is the adjoint matrix of the reading
of `z`, for the inner product of `S_T` in which its basis is orthonormal. -/
def ReadingKeepsAdjoints (e : Fin k → ℂ)
    (ω : CutSignedCoords (cutLiftCalc M xfer roots conj keep positive d lxfer hpc hper R e))
    (ys : List (Cs.X pieceSort)) (pairs : Fin ys.length → Cs.X centreSortJ × Cs.X centreSortJ)
    (S : Type) [Fintype S] [DecidableEq S]
    (Ξ : (ω.S (zw ys.length) → ℂ) →ₗ[ℂ] Matrix S S ℂ) : Prop :=
  ∀ z ∈ (cutLiftCalc M xfer roots conj keep positive d lxfer hpc hper R e).maps [] (zw ys.length),
    stringDomainProj M xfer roots conj keep positive d lxfer hpc R e ys.length pairs * z = z →
    ∀ z' ∈ (cutLiftCalc M xfer roots conj keep positive d lxfer hpc hper R e).maps [] (zw ys.length),
    stringDomainProj M xfer roots conj keep positive d lxfer hpc R e ys.length pairs * z' = z' →
    pieceStringChart M xfer roots conj keep positive d lxfer hpc R e ys (mapUnitVec M xfer roots conj keep positive d lxfer hpc R z') =
        (pieceStringChart M xfer roots conj keep positive d lxfer hpc R e ys (mapUnitVec M xfer roots conj keep positive d lxfer hpc R z))ᴴ →
      Ξ (stringColOf (ω.ω [] (zw ys.length) z')) = (Ξ (stringColOf (ω.ω [] (zw ys.length) z)))ᴴ

/-- **A reading of the algebra of a string keeping adjoints**: `ReadingLaws`, `ReadingKeepsAdjoints`, and every
operator of the kind on `eT` the chart of a vector at `e` (`KindHasVector`), so that it has a matrix at `e`. -/
def ReadingLawsStar (e : Fin k → ℂ)
    (ω : CutSignedCoords (cutLiftCalc M xfer roots conj keep positive d lxfer hpc hper R e))
    (ys : List (Cs.X pieceSort)) (pairs : Fin ys.length → Cs.X centreSortJ × Cs.X centreSortJ)
    (μ : Matrix (Z₀).L ((Z₀).L × (Z₀).L) ℂ)
    (Sw : Matrix (wordL M xfer roots conj keep positive d hpc (zw ys.length))
      (wordL M xfer roots conj keep positive d hpc (zw ys.length)) ℂ)
    (one : LL k (zw ys.length) → ℂ)
    (m : Matrix (LL k (zw ys.length)) (LL k (zw ys.length ++ zw ys.length)) ℂ)
    (S : Type) [Fintype S] [DecidableEq S] (par : S → ZMod 2)
    (Ξ : (ω.S (zw ys.length) → ℂ) →ₗ[ℂ] Matrix S S ℂ) : Prop :=
  ReadingLaws M xfer roots conj keep positive d lxfer hpc hper R e ω ys pairs μ Sw one m S par Ξ ∧
    ReadingKeepsAdjoints M xfer roots conj keep positive d lxfer hpc hper R e ω ys pairs S Ξ ∧
    KindHasVector M xfer roots conj keep positive d lxfer hpc hper R e ys pairs

/-- **(T2e) in the signed coordinates, as printed** at the cuts `e` and `ẽ = f` of the string `T₁ = xs` from `k₀`
to `k₁`: the clauses of `T2eCoords`, every reading of the algebra of a string reading the adjoint element as the
adjoint matrix and every operator of the kind of (T2e) on `eT` being the chart of a vector at `e`
(`ReadingLawsStar`); for `T = T₁ T′`, the closure of such an operator from the left is of the same kind on `ẽT′`, and
from the right of the same kind on `eT₁`; and the closure of the letters of `T′` from the right read as
the partial trace over their factors: for the vector `z ∈ 𝖠_T` at `e` of an operator of `eT` and the vector `n ∈ 𝖠_{T₁}`
at `e` of the operator of `eT₁` left by the closure of the letters of `T′` by their cups from the right, the matrix of
`n` at `e` is the partial trace over `S′` of the matrix of `z` at `e`. -/
def T2eCoordsFull (xs : List (Cs.X pieceSort)) (k₀ k₁ e f : Fin k → ℂ) : Prop :=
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
        ReadingLawsStar M xfer roots conj keep positive d lxfer hpc hper R e ω (L'.map Prod.fst) pairs μ Sw one m S par Ξ) ∧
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
        ReadingLawsStar M xfer roots conj keep positive d lxfer hpc hper R e ω (xs ++ L'.map Prod.fst) pairs μ Sw one m S par Ξ ∧
        ReadingLawsStar M xfer roots conj keep positive d lxfer hpc hper R e ω xs pairs₁ μ₁ Sw₁ one₁ m₁ S₁ par₁ Ξ₁ ∧
        ReadingLawsStar M xfer roots conj keep positive d lxfer hpc hper R f (ω.carried τ) (L'.map Prod.fst) pairs' μ' Sw' one' m' S' par' Ξ' ∧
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
        (∀ K, CutKindOp M xfer roots conj keep positive d lxfer hpc hper R e (xs ++ L'.map Prod.fst) K →
          CutKindOp M xfer roots conj keep positive d lxfer hpc hper R f (L'.map Prod.fst)
            (closeLeftStr M xfer roots conj keep positive d lxfer hpc R (L'.map Prod.fst) xs K) ∧
          CutKindOp M xfer roots conj keep positive d lxfer hpc hper R e xs (closeRightStr (q := q) xs (L'.map Prod.fst) K)) ∧
        (∀ z ∈ (cutLiftCalc M xfer roots conj keep positive d lxfer hpc hper R e).maps [] (zw (xs ++ L'.map Prod.fst).length),
          stringDomainProj M xfer roots conj keep positive d lxfer hpc R e (xs ++ L'.map Prod.fst).length pairs * z = z →
          ∀ n ∈ (cutLiftCalc M xfer roots conj keep positive d lxfer hpc hper R e).maps [] (zw xs.length),
          stringDomainProj M xfer roots conj keep positive d lxfer hpc R e xs.length pairs₁ * n = n →
          pieceStringChart M xfer roots conj keep positive d lxfer hpc R e xs (mapUnitVec M xfer roots conj keep positive d lxfer hpc R n) =
              closeRightStr (q := q) xs (L'.map Prod.fst) (pieceStringChart M xfer roots conj keep positive d lxfer hpc R e (xs ++ L'.map Prod.fst) (mapUnitVec M xfer roots conj keep positive d lxfer hpc R z)) →
            Ξ₁ (stringColOf (ω.ω [] (zw xs.length) n)) = ptrRightOf σ (Ξ (stringColOf (ω.ω [] (zw (xs ++ L'.map Prod.fst).length) z)))) ∧
        ∃ D₁ : ℂ, D₁ ≠ 0 ∧
        ∀ z ∈ (cutLiftCalc M xfer roots conj keep positive d lxfer hpc hper R e).maps [] (zw (xs ++ L'.map Prod.fst).length), ∀ n ∈ (cutLiftCalc M xfer roots conj keep positive d lxfer hpc hper R f).maps [] (zw (L'.map Prod.fst).length),
          stringDomainProj M xfer roots conj keep positive d lxfer hpc R e (xs ++ L'.map Prod.fst).length pairs * z = z →
          stringDomainProj M xfer roots conj keep positive d lxfer hpc R f (L'.map Prod.fst).length pairs' * n = n →
          pieceStringChart M xfer roots conj keep positive d lxfer hpc R f (L'.map Prod.fst) (mapUnitVec M xfer roots conj keep positive d lxfer hpc R n) =
              closeLeftStr M xfer roots conj keep positive d lxfer hpc R (L'.map Prod.fst) xs (pieceStringChart M xfer roots conj keep positive d lxfer hpc R e (xs ++ L'.map Prod.fst) (mapUnitVec M xfer roots conj keep positive d lxfer hpc R z)) →
            τ.τ [] (zw (L'.map Prod.fst).length) n = liftWordProd M xfer roots conj keep positive d lxfer hpc R (vecCol M xfer roots conj keep positive d lxfer hpc R (zw xs.length) (star D₁ • one₁))ᴴ (1 : Matrix (LL k (zw (L'.map Prod.fst).length)) (LL k (zw (L'.map Prod.fst).length)) ℂ) *
                z.submatrix (Equiv.cast (congrArg (fun U => LL k U) (zw_append (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep) (positive := positive) (d := d) (lxfer := lxfer) (hpc := hpc) xs (L'.map Prod.fst)))).symm id ∧
            Ξ' (stringColOf ((ω.carried τ).ω [] (zw (L'.map Prod.fst).length) n)) = ptrLeftOf σ (Ξ (stringColOf (ω.ω [] (zw (xs ++ L'.map Prod.fst).length) z)))

/-- **Lemma 15.75 (T2)** as printed at the cuts `e` and `ẽ = f` of a string with the labels `xs` from `k₀` to `k₁`:
the clauses (T2a) to (T2e), (T2e) in the signed coordinates as printed (`T2eCoordsFull`). -/
def T2ClausesFull (O : OuterOpening (shoreFamily M)) (xs : List (Cs.X pieceSort)) (k₀ k₁ e f : Fin k → ℂ) : Prop :=
  T2a M xfer roots conj keep positive d lxfer hpc hper R xs e f ∧
  T2b M xfer roots conj keep positive d lxfer hpc hper R xs e f ∧
  T2c M xfer roots conj keep positive d lxfer hpc hper R O xs e f ∧
  T2d M xfer roots conj keep positive d lxfer hpc hper R xs e f ∧
  T2e M xfer roots conj keep positive d lxfer hpc hper R xs k₀ e f ∧
  T2eCoordsFull M xfer roots conj keep positive d lxfer hpc hper R xs k₀ k₁ e f

end SymPlGH.Paper.Section15Steps
