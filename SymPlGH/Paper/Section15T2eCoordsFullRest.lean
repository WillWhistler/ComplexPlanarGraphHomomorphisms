module

public import SymPlGH.Paper.Section15Lemma1575SignedGlue
public import SymPlGH.Paper.Section15Lemma1575T2eCoordsRest
public import SymPlGH.Paper.Section15ReadingAdjointOfIso

/-!
# Lemma 15.75 (T2e) as printed: the rest of a string

* `t2eCoordsFull_rest_of_readings`: clause (ii) of `T2eCoordsFull` for `T = T₁ T′`: the clause (ii) of `T2eCoords` at
  the Koszul reading of `T`, the three readings keeping adjoints and giving the operators of the kind their vectors (the
  reading of `T` keeping adjoints because it is isometric, `readingKeepsAdjoints_of_iso`), the closures of an operator
  of the kind from the left and from the right of the same kind, and the closure from the right read as the partial
  trace.

Paper: Lemma 15.75 (T2e) and its proof, *the rest of a string*.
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

/-- **Clause (ii) of (T2e) in the signed coordinates, as printed**, for `T = T₁ T′` with `T₁ = xs` and `T′ = ys` at
the cuts `e` and `ẽ = f`: the body of clause (ii) of `T2eCoordsFull`. -/
def T2eRestFull (e f : Fin k → ℂ)
    (ω : CutSignedCoords (cutLiftCalc M xfer roots conj keep positive d lxfer hpc hper R e))
    (τ : CalcReading (cutLiftCalc M xfer roots conj keep positive d lxfer hpc hper R e)
      (cutLiftCalc M xfer roots conj keep positive d lxfer hpc hper R f))
    (xs ys : List (Cs.X pieceSort)) : Prop :=
      ∃ (pairs :
 Fin (xs ++ ys).length → Cs.X centreSortJ × Cs.X centreSortJ) (μ : Matrix (Z₀).L ((Z₀).L × (Z₀).L) ℂ)
        (Sw : Matrix (wordL M xfer roots conj keep positive d hpc (zw (xs ++ ys).length)) (wordL M xfer roots conj keep positive d hpc (zw (xs ++ ys).length)) ℂ)
        (one : LL k (zw (xs ++ ys).length) → ℂ) (m : Matrix (LL k (zw (xs ++ ys).length)) (LL k ((zw (xs ++ ys).length) ++ (zw (xs ++ ys).length))) ℂ)
        (S : Type) (_ : Fintype S) (_ : DecidableEq S) (par : S → ZMod 2)
        (Ξ : (ω.S (zw (xs ++ ys).length) → ℂ) →ₗ[ℂ] Matrix S S ℂ)
        (pairs₁ : Fin xs.length → Cs.X centreSortJ × Cs.X centreSortJ) (μ₁ : Matrix (Z₀).L ((Z₀).L × (Z₀).L) ℂ)
        (Sw₁ : Matrix (wordL M xfer roots conj keep positive d hpc (zw xs.length)) (wordL M xfer roots conj keep positive d hpc (zw xs.length)) ℂ)
        (one₁ : LL k (zw xs.length) → ℂ) (m₁ : Matrix (LL k (zw xs.length)) (LL k ((zw xs.length) ++ (zw xs.length))) ℂ)
        (S₁ : Type) (_ : Fintype S₁) (_ : DecidableEq S₁) (par₁ : S₁ → ZMod 2)
        (Ξ₁ : (ω.S (zw xs.length) → ℂ) →ₗ[ℂ] Matrix S₁ S₁ ℂ)
        (pairs' : Fin ys.length → Cs.X centreSortJ × Cs.X centreSortJ) (μ' : Matrix (Z₀).L ((Z₀).L × (Z₀).L) ℂ)
        (Sw' : Matrix (wordL M xfer roots conj keep positive d hpc (zw ys.length)) (wordL M xfer roots conj keep positive d hpc (zw ys.length)) ℂ)
        (one' : LL k (zw ys.length) → ℂ) (m' : Matrix (LL k (zw ys.length)) (LL k ((zw ys.length) ++ (zw ys.length))) ℂ)
        (S' : Type) (_ : Fintype S') (_ : DecidableEq S') (par' : S' → ZMod 2)
        (Ξ' : ((ω.carried τ).S (zw ys.length) → ℂ) →ₗ[ℂ] Matrix S' S' ℂ)
        (σ : S ≃ S₁ × S'),
        ReadingLawsStar M xfer roots conj keep positive d lxfer hpc hper R e ω (xs ++ ys) pairs μ Sw one m S par Ξ ∧
        ReadingLawsStar M xfer roots conj keep positive d lxfer hpc hper R e ω xs pairs₁ μ₁ Sw₁ one₁ m₁ S₁ par₁ Ξ₁ ∧
        ReadingLawsStar M xfer roots conj keep positive d lxfer hpc hper R f (ω.carried τ) ys pairs' μ' Sw' one' m' S' par' Ξ' ∧
        (stringDomainProj M xfer roots conj keep positive d lxfer hpc R e (xs ++ ys).length pairs).submatrix (Equiv.cast (congrArg (fun U => LL k U) (zw_append (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep) (positive := positive) (d := d) (lxfer := lxfer) (hpc := hpc) xs ys))).symm (Equiv.cast (congrArg (fun U => LL k U) (zw_append (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep) (positive := positive) (d := d) (lxfer := lxfer) (hpc := hpc) xs ys))).symm =
          liftWordProd M xfer roots conj keep positive d lxfer hpc R (stringDomainProj M xfer roots conj keep positive d lxfer hpc R e xs.length pairs₁)
            (τ.τ (zw ys.length) (zw ys.length) (stringDomainProj M xfer roots conj keep positive d lxfer hpc R f ys.length pairs')) ∧
        (∀ c₁ ∈ LinearMap.range (Matrix.toLin' (ω.ω (zw xs.length) (zw xs.length) (stringDomainProj M xfer roots conj keep positive d lxfer hpc R e xs.length pairs₁))),
          ∀ c' ∈ LinearMap.range (Matrix.toLin' ((ω.carried τ).ω (zw ys.length) (zw ys.length) (stringDomainProj M xfer roots conj keep positive d lxfer hpc R f ys.length pairs'))),
            Ξ (fun s => c₁ (ω.split (zw xs.length) (zw ys.length) (Equiv.cast (congrArg ω.S (zw_append (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep) (positive := positive) (d := d) (lxfer := lxfer) (hpc := hpc) xs ys)) s)).1 *
                c' (ω.split (zw xs.length) (zw ys.length) (Equiv.cast (congrArg ω.S (zw_append (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep) (positive := positive) (d := d) (lxfer := lxfer) (hpc := hpc) xs ys)) s)).2) =
              (Ξ₁ c₁ ⊗ₖ Ξ' ((1 / 2 : ℂ) • (c' + parityOpS ((ω.carried τ).par (zw ys.length)) *ᵥ c')) +
                (Ξ₁ c₁ * parityOpS par₁) ⊗ₖ Ξ' ((1 / 2 : ℂ) • (c' - parityOpS ((ω.carried τ).par (zw ys.length)) *ᵥ c'))).submatrix σ σ) ∧
        (∀ x' ∈ (cutLiftCalc M xfer roots conj keep positive d lxfer hpc hper R e).maps [] (zw ys.length),
          ∀ b ∈ (cutLiftCalc M xfer roots conj keep positive d lxfer hpc hper R f).maps [] (zw ys.length), τ.τ [] (zw ys.length) b = x' →
            pieceStringChart M xfer roots conj keep positive d lxfer hpc R e (xs ++ ys)
                (mapUnitVec M xfer roots conj keep positive d lxfer hpc R ((liftWordProd M xfer roots conj keep positive d lxfer hpc R (vecCol M xfer roots conj keep positive d lxfer hpc R (zw xs.length) one₁) x').submatrix
                  (Equiv.cast (congrArg (fun U => LL k U) (zw_append (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep) (positive := positive) (d := d) (lxfer := lxfer) (hpc := hpc) xs ys))) id)) =
              (leftMulR (frobRegAlg R) e ⊗ₖ (1 : Matrix ((DWn) (xs ++ ys).length) ((DWn) (xs ++ ys).length) ℂ)) *
                pieceString M xfer roots conj keep positive d lxfer hpc R (xs ++ ys) *
                oneTensorStr M xfer roots conj keep positive d lxfer hpc R ys xs (pieceStringChart M xfer roots conj keep positive d lxfer hpc R f ys (mapUnitVec M xfer roots conj keep positive d lxfer hpc R b)) *
                pieceString M xfer roots conj keep positive d lxfer hpc R (xs ++ ys)) ∧
        (∀ b ∈ (cutLiftCalc M xfer roots conj keep positive d lxfer hpc hper R f).maps [] (zw ys.length), ∀ z ∈ (cutLiftCalc M xfer roots conj keep positive d lxfer hpc hper R e).maps [] (zw (xs ++ ys).length),
          stringDomainProj M xfer roots conj keep positive d lxfer hpc R f ys.length pairs' * b = b →
          stringDomainProj M xfer roots conj keep positive d lxfer hpc R e (xs ++ ys).length pairs * z = z →
          pieceStringChart M xfer roots conj keep positive d lxfer hpc R e (xs ++ ys) (mapUnitVec M xfer roots conj keep positive d lxfer hpc R z) =
              (leftMulR (frobRegAlg R) e ⊗ₖ (1 : Matrix ((DWn) (xs ++ ys).length) ((DWn) (xs ++ ys).length) ℂ)) *
                pieceString M xfer roots conj keep positive d lxfer hpc R (xs ++ ys) *
                oneTensorStr M xfer roots conj keep positive d lxfer hpc R ys xs (pieceStringChart M xfer roots conj keep positive d lxfer hpc R f ys (mapUnitVec M xfer roots conj keep positive d lxfer hpc R b)) *
                pieceString M xfer roots conj keep positive d lxfer hpc R (xs ++ ys) →
            ω.ω [] ((zw xs.length) ++ (zw ys.length)) (z.submatrix (Equiv.cast (congrArg (fun U => LL k U) (zw_append (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep) (positive := positive) (d := d) (lxfer := lxfer) (hpc := hpc) xs ys))).symm id) =
              (ω.ω [] (zw xs.length) (vecCol M xfer roots conj keep positive d lxfer hpc R (zw xs.length) one₁) ⊗ₖ (ω.carried τ).ω [] (zw ys.length) b).submatrix
                (ω.split (zw xs.length) (zw ys.length)) (ω.split [] [])) ∧
        (∀ K, CutKindOp M xfer roots conj keep positive d lxfer hpc hper R e (xs ++ ys) K →
          CutKindOp M xfer roots conj keep positive d lxfer hpc hper R f ys
            (closeLeftStr M xfer roots conj keep positive d lxfer hpc R ys xs K) ∧
          CutKindOp M xfer roots conj keep positive d lxfer hpc hper R e xs (closeRightStr (q := q) xs ys K)) ∧
        (∀ z ∈ (cutLiftCalc M xfer roots conj keep positive d lxfer hpc hper R e).maps [] (zw (xs ++ ys).length),
          stringDomainProj M xfer roots conj keep positive d lxfer hpc R e (xs ++ ys).length pairs * z = z →
          ∀ n ∈ (cutLiftCalc M xfer roots conj keep positive d lxfer hpc hper R e).maps [] (zw xs.length),
          stringDomainProj M xfer roots conj keep positive d lxfer hpc R e xs.length pairs₁ * n = n →
          pieceStringChart M xfer roots conj keep positive d lxfer hpc R e xs (mapUnitVec M xfer roots conj keep positive d lxfer hpc R n) =
              closeRightStr (q := q) xs ys (pieceStringChart M xfer roots conj keep positive d lxfer hpc R e (xs ++ ys) (mapUnitVec M xfer roots conj keep positive d lxfer hpc R z)) →
            Ξ₁ (stringColOf (ω.ω [] (zw xs.length) n)) = ptrRightOf σ (Ξ (stringColOf (ω.ω [] (zw (xs ++ ys).length) z)))) ∧
        ∃ D₁ : ℂ, D₁ ≠ 0 ∧
        ∀ z ∈ (cutLiftCalc M xfer roots conj keep positive d lxfer hpc hper R e).maps [] (zw (xs ++ ys).length), ∀ n ∈ (cutLiftCalc M xfer roots conj keep positive d lxfer hpc hper R f).maps [] (zw ys.length),
          stringDomainProj M xfer roots conj keep positive d lxfer hpc R e (xs ++ ys).length pairs * z = z →
          stringDomainProj M xfer roots conj keep positive d lxfer hpc R f ys.length pairs' * n = n →
          pieceStringChart M xfer roots conj keep positive d lxfer hpc R f ys (mapUnitVec M xfer roots conj keep positive d lxfer hpc R n) =
              closeLeftStr M xfer roots conj keep positive d lxfer hpc R ys xs (pieceStringChart M xfer roots conj keep positive d lxfer hpc R e (xs ++ ys) (mapUnitVec M xfer roots conj keep positive d lxfer hpc R z)) →
            τ.τ [] (zw ys.length) n = liftWordProd M xfer roots conj keep positive d lxfer hpc R (vecCol M xfer roots conj keep positive d lxfer hpc R (zw xs.length) (star D₁ • one₁))ᴴ (1 : Matrix (LL k (zw ys.length)) (LL k (zw ys.length)) ℂ) *
                z.submatrix (Equiv.cast (congrArg (fun U => LL k U) (zw_append (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep) (positive := positive) (d := d) (lxfer := lxfer) (hpc := hpc) xs ys))).symm id ∧
            Ξ' (stringColOf ((ω.carried τ).ω [] (zw ys.length) n)) = ptrLeftOf σ (Ξ (stringColOf (ω.ω [] (zw (xs ++ ys).length) z)))

/-- **Clause (ii) of (T2e) in the signed coordinates, as printed** (Lemma 15.75 (T2e), *the rest of a string*): the
readings keeping adjoints and giving vectors, the Koszul reading of `T` keeping adjoints as it is isometric, the
closures of an operator of the kind of the same kind, the closure from the right read as the partial trace, and: for `T = T₁ T′`,
from the readings of `T₁` at `e` and of `T′` at `ẽ` in the coordinates carried from `e`, the physical clauses of `T`,
the projection identity `P_T = P₁ ⊗_𝒩 τ(P′)`, the graded product and the unit of `T`, and the identities of the rest of
a string at the Koszul reading `Ξ(c₁ ⊗ c′) = Ξ₁ c₁ γ^{|c′|} ⊗ Ξ′ c′` of `T` (with `S_T = S₁ × S′`). -/
theorem t2eCoordsFull_rest_of_readings (O : OuterOpening (shoreFamily M)) (e f : Fin k → ℂ)
    (ω : CutSignedCoords (cutLiftCalc M xfer roots conj keep positive d lxfer hpc hper R e))
    (τ : CalcReading (cutLiftCalc M xfer roots conj keep positive d lxfer hpc hper R e)
      (cutLiftCalc M xfer roots conj keep positive d lxfer hpc hper R f))
    (he : regAlgProd (frobRegAlg R) e e = e) (hcen : RegAlgCentral (frobRegAlg R) e)
    (xs ys : List (Cs.X pieceSort))
    (pairs₁ : Fin xs.length → Cs.X centreSortJ × Cs.X centreSortJ) (μ₁ : Matrix (Z₀).L ((Z₀).L × (Z₀).L) ℂ)
    (Sw₁ : Matrix (wordL M xfer roots conj keep positive d hpc (zw xs.length)) (wordL M xfer roots conj keep positive d hpc (zw xs.length)) ℂ)
    (one₁ : LL k (zw xs.length) → ℂ) (m₁ : Matrix (LL k (zw xs.length)) (LL k (zw xs.length ++ zw xs.length)) ℂ)
    (S₁ : Type) [Fintype S₁] [DecidableEq S₁] (par₁ : S₁ → ZMod 2) (Ξ₁ : (ω.S (zw xs.length) → ℂ) →ₗ[ℂ] Matrix S₁ S₁ ℂ)
    (RL₁ : ReadingLaws M xfer roots conj keep positive d lxfer hpc hper R e ω xs pairs₁ μ₁ Sw₁ one₁ m₁ S₁ par₁ Ξ₁)
    (pairs' : Fin ys.length → Cs.X centreSortJ × Cs.X centreSortJ) (μ' : Matrix (Z₀).L ((Z₀).L × (Z₀).L) ℂ)
    (Sw' : Matrix (wordL M xfer roots conj keep positive d hpc (zw ys.length)) (wordL M xfer roots conj keep positive d hpc (zw ys.length)) ℂ)
    (one' : LL k (zw ys.length) → ℂ) (m' : Matrix (LL k (zw ys.length)) (LL k (zw ys.length ++ zw ys.length)) ℂ)
    (S' : Type) [Fintype S'] [DecidableEq S'] (par' : S' → ZMod 2)
    (Ξ' : ((ω.carried τ).S (zw ys.length) → ℂ) →ₗ[ℂ] Matrix S' S' ℂ)
    (RL' : ReadingLaws M xfer roots conj keep positive d lxfer hpc hper R f (ω.carried τ) ys pairs' μ' Sw' one' m' S' par' Ξ')
    (pairs : Fin (xs ++ ys).length → Cs.X centreSortJ × Cs.X centreSortJ) (μ : Matrix (Z₀).L ((Z₀).L × (Z₀).L) ℂ)
    (Sw : Matrix (wordL M xfer roots conj keep positive d hpc (zw (xs ++ ys).length)) (wordL M xfer roots conj keep positive d hpc (zw (xs ++ ys).length)) ℂ)
    (one : LL k (zw (xs ++ ys).length) → ℂ)
    (hphT : ReadingLawsPhys M xfer roots conj keep positive d lxfer hpc R e (xs ++ ys) pairs μ Sw one)
    (hP : stringDomainProj M xfer roots conj keep positive d lxfer hpc R e (xs ++ ys).length pairs ∈
      (cutLiftCalc M xfer roots conj keep positive d lxfer hpc hper R e).maps (zw (xs ++ ys).length) (zw (xs ++ ys).length))
    (hm : strProdMap M xfer roots conj keep positive d lxfer hpc R e μ (xs ++ ys).length ∈
      (cutLiftCalc M xfer roots conj keep positive d lxfer hpc hper R e).maps
        (zw (xs ++ ys).length ++ zw (xs ++ ys).length) (zw (xs ++ ys).length))
    (hone : vecCol M xfer roots conj keep positive d lxfer hpc R (zw (xs ++ ys).length) one ∈
      (cutLiftCalc M xfer roots conj keep positive d lxfer hpc hper R e).maps [] (zw (xs ++ ys).length))
    (happ : (stringDomainProj M xfer roots conj keep positive d lxfer hpc R e (xs ++ ys).length pairs).submatrix
        (Equiv.cast (congrArg (fun U => LL k U) (zw_append M xfer roots conj keep positive d lxfer hpc xs ys))).symm
        (Equiv.cast (congrArg (fun U => LL k U) (zw_append M xfer roots conj keep positive d lxfer hpc xs ys))).symm =
      liftWordProd M xfer roots conj keep positive d lxfer hpc R
        (stringDomainProj M xfer roots conj keep positive d lxfer hpc R e xs.length pairs₁)
        (τ.τ (zw ys.length) (zw ys.length) (stringDomainProj M xfer roots conj keep positive d lxfer hpc R f ys.length pairs')))
    (hglue : GradedGlue (splitT M xfer roots conj keep positive d lxfer hpc hper R e ω xs ys)
      (ω.par (zw xs.length)) (ω.par (zw ys.length))
      (ω.ω (zw xs.length ++ zw xs.length) (zw xs.length) m₁) (ω.split (zw xs.length) (zw xs.length))
      ((ω.carried τ).ω (zw ys.length ++ zw ys.length) (zw ys.length) m') (ω.split (zw ys.length) (zw ys.length))
      (ω.ω (zw (xs ++ ys).length ++ zw (xs ++ ys).length) (zw (xs ++ ys).length)
        (strProdMap M xfer roots conj keep positive d lxfer hpc R e μ (xs ++ ys).length))
      (ω.split (zw (xs ++ ys).length) (zw (xs ++ ys).length)))
    (hunit : stringColOf (ω.ω [] (zw (xs ++ ys).length) (vecCol M xfer roots conj keep positive d lxfer hpc R (zw (xs ++ ys).length) one)) =
      tensV (splitT M xfer roots conj keep positive d lxfer hpc hper R e ω xs ys)
        (stringColOf (ω.ω [] (zw xs.length) (vecCol M xfer roots conj keep positive d lxfer hpc R (zw xs.length) one₁)))
        (stringColOf ((ω.carried τ).ω [] (zw ys.length) (vecCol M xfer roots conj keep positive d lxfer hpc R (zw ys.length) one'))))
    (hc :
        (∀ x' ∈ (cutLiftCalc M xfer roots conj keep positive d lxfer hpc hper R e).maps [] (zw ys.length),
          ∀ b ∈ (cutLiftCalc M xfer roots conj keep positive d lxfer hpc hper R f).maps [] (zw ys.length), τ.τ [] (zw ys.length) b = x' →
            pieceStringChart M xfer roots conj keep positive d lxfer hpc R e (xs ++ ys)
                (mapUnitVec M xfer roots conj keep positive d lxfer hpc R ((liftWordProd M xfer roots conj keep positive d lxfer hpc R (vecCol M xfer roots conj keep positive d lxfer hpc R (zw xs.length) one₁) x').submatrix
                  (Equiv.cast (congrArg (fun U => LL k U) (zw_append (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep) (positive := positive) (d := d) (lxfer := lxfer) (hpc := hpc) xs ys))) id)) =
              (leftMulR (frobRegAlg R) e ⊗ₖ (1 : Matrix ((DWn) (xs ++ ys).length) ((DWn) (xs ++ ys).length) ℂ)) *
                pieceString M xfer roots conj keep positive d lxfer hpc R (xs ++ ys) *
                oneTensorStr M xfer roots conj keep positive d lxfer hpc R ys xs (pieceStringChart M xfer roots conj keep positive d lxfer hpc R f ys (mapUnitVec M xfer roots conj keep positive d lxfer hpc R b)) *
                pieceString M xfer roots conj keep positive d lxfer hpc R (xs ++ ys)))
    (hd :
        (∀ b ∈ (cutLiftCalc M xfer roots conj keep positive d lxfer hpc hper R f).maps [] (zw ys.length), ∀ z ∈ (cutLiftCalc M xfer roots conj keep positive d lxfer hpc hper R e).maps [] (zw (xs ++ ys).length),
          stringDomainProj M xfer roots conj keep positive d lxfer hpc R f ys.length pairs' * b = b →
          stringDomainProj M xfer roots conj keep positive d lxfer hpc R e (xs ++ ys).length pairs * z = z →
          pieceStringChart M xfer roots conj keep positive d lxfer hpc R e (xs ++ ys) (mapUnitVec M xfer roots conj keep positive d lxfer hpc R z) =
              (leftMulR (frobRegAlg R) e ⊗ₖ (1 : Matrix ((DWn) (xs ++ ys).length) ((DWn) (xs ++ ys).length) ℂ)) *
                pieceString M xfer roots conj keep positive d lxfer hpc R (xs ++ ys) *
                oneTensorStr M xfer roots conj keep positive d lxfer hpc R ys xs (pieceStringChart M xfer roots conj keep positive d lxfer hpc R f ys (mapUnitVec M xfer roots conj keep positive d lxfer hpc R b)) *
                pieceString M xfer roots conj keep positive d lxfer hpc R (xs ++ ys) →
            ω.ω [] ((zw xs.length) ++ (zw ys.length)) (z.submatrix (Equiv.cast (congrArg (fun U => LL k U) (zw_append (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep) (positive := positive) (d := d) (lxfer := lxfer) (hpc := hpc) xs ys))).symm id) =
              (ω.ω [] (zw xs.length) (vecCol M xfer roots conj keep positive d lxfer hpc R (zw xs.length) one₁) ⊗ₖ (ω.carried τ).ω [] (zw ys.length) b).submatrix
                (ω.split (zw xs.length) (zw ys.length)) (ω.split [] [])))
    (he' :
        ∃ D₁ : ℂ, D₁ ≠ 0 ∧
        ∀ z ∈ (cutLiftCalc M xfer roots conj keep positive d lxfer hpc hper R e).maps [] (zw (xs ++ ys).length), ∀ n ∈ (cutLiftCalc M xfer roots conj keep positive d lxfer hpc hper R f).maps [] (zw ys.length),
          stringDomainProj M xfer roots conj keep positive d lxfer hpc R e (xs ++ ys).length pairs * z = z →
          stringDomainProj M xfer roots conj keep positive d lxfer hpc R f ys.length pairs' * n = n →
          pieceStringChart M xfer roots conj keep positive d lxfer hpc R f ys (mapUnitVec M xfer roots conj keep positive d lxfer hpc R n) =
              closeLeftStr M xfer roots conj keep positive d lxfer hpc R ys xs (pieceStringChart M xfer roots conj keep positive d lxfer hpc R e (xs ++ ys) (mapUnitVec M xfer roots conj keep positive d lxfer hpc R z)) →
            τ.τ [] (zw ys.length) n = liftWordProd M xfer roots conj keep positive d lxfer hpc R (vecCol M xfer roots conj keep positive d lxfer hpc R (zw xs.length) (star D₁ • one₁))ᴴ (1 : Matrix (LL k (zw ys.length)) (LL k (zw ys.length)) ℂ) *
                z.submatrix (Equiv.cast (congrArg (fun U => LL k U) (zw_append (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep) (positive := positive) (d := d) (lxfer := lxfer) (hpc := hpc) xs ys))).symm id ∧
            Ξ' (stringColOf ((ω.carried τ).ω [] (zw ys.length) n)) = ptrLeftOf (Equiv.refl (S₁ × S')) ((koszulRead (splitT M xfer roots conj keep positive d lxfer hpc hper R e ω xs ys) (ω.par (zw ys.length)) par₁ Ξ₁ Ξ') (stringColOf (ω.ω [] (zw (xs ++ ys).length) z))))
    (hA₁ : ReadingKeepsAdjoints M xfer roots conj keep positive d lxfer hpc hper R e ω xs pairs₁ S₁ Ξ₁)
    (hK₁ : KindHasVector M xfer roots conj keep positive d lxfer hpc hper R e xs pairs₁)
    (hA' : ReadingKeepsAdjoints M xfer roots conj keep positive d lxfer hpc hper R f (ω.carried τ) ys pairs' S' Ξ')
    (hK' : KindHasVector M xfer roots conj keep positive d lxfer hpc hper R f ys pairs')
    (hcT : IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R e)
    (hCT : InNumberedC M xfer roots conj keep positive d lxfer (partCFamily M xfer roots conj keep positive d hpc) R O e)
    (hPT : stringDomainProj M xfer roots conj keep positive d lxfer hpc R e (xs ++ ys).length pairs *
      stringDomainProj M xfer roots conj keep positive d lxfer hpc R e (xs ++ ys).length pairs =
      stringDomainProj M xfer roots conj keep positive d lxfer hpc R e (xs ++ ys).length pairs)
    {ν₁ ν₂ δT : ℂ}
    (hi₁ : ReadIso (LinearMap.range (Matrix.toLin' (ω.ω (zw xs.length) (zw xs.length)
      (stringDomainProj M xfer roots conj keep positive d lxfer hpc R e xs.length pairs₁)))) Ξ₁ ν₁)
    (hi' : ReadIso (LinearMap.range (Matrix.toLin' ((ω.carried τ).ω (zw ys.length) (zw ys.length)
      (stringDomainProj M xfer roots conj keep positive d lxfer hpc R f ys.length pairs')))) Ξ' ν₂)
    (hmetT : ChartDualMetric M xfer roots conj keep positive d lxfer hpc hper R e ω (xs ++ ys) pairs δT)
    (hδT : (leftMulR (frobRegAlg R) e).trace * δT ≠ 0)
    (hET : ((leftMulR (frobRegAlg R) e ⊗ₖ (1 : Matrix ((DWn) (xs ++ ys).length) ((DWn) (xs ++ ys).length) ℂ)) *
      pieceString M xfer roots conj keep positive d lxfer hpc R (xs ++ ys))ᴴ =
      (leftMulR (frobRegAlg R) e ⊗ₖ (1 : Matrix ((DWn) (xs ++ ys).length) ((DWn) (xs ++ ys).length) ℂ)) *
        pieceString M xfer roots conj keep positive d lxfer hpc R (xs ++ ys))
    (hKT : KindHasVector M xfer roots conj keep positive d lxfer hpc hper R e (xs ++ ys) pairs)
    (hsame : ∀ K, CutKindOp M xfer roots conj keep positive d lxfer hpc hper R e (xs ++ ys) K →
      CutKindOp M xfer roots conj keep positive d lxfer hpc hper R f ys
        (closeLeftStr M xfer roots conj keep positive d lxfer hpc R ys xs K) ∧
      CutKindOp M xfer roots conj keep positive d lxfer hpc hper R e xs (closeRightStr (q := q) xs ys K))
    (hright : ∀ z ∈ (cutLiftCalc M xfer roots conj keep positive d lxfer hpc hper R e).maps [] (zw (xs ++ ys).length),
      stringDomainProj M xfer roots conj keep positive d lxfer hpc R e (xs ++ ys).length pairs * z = z →
      ∀ n ∈ (cutLiftCalc M xfer roots conj keep positive d lxfer hpc hper R e).maps [] (zw xs.length),
      stringDomainProj M xfer roots conj keep positive d lxfer hpc R e xs.length pairs₁ * n = n →
      pieceStringChart M xfer roots conj keep positive d lxfer hpc R e xs (mapUnitVec M xfer roots conj keep positive d lxfer hpc R n) =
          closeRightStr (q := q) xs ys (pieceStringChart M xfer roots conj keep positive d lxfer hpc R e (xs ++ ys) (mapUnitVec M xfer roots conj keep positive d lxfer hpc R z)) →
        Ξ₁ (stringColOf (ω.ω [] (zw xs.length) n)) = ptrRightOf (Equiv.refl (S₁ × S')) ((koszulRead (splitT M xfer roots conj keep positive d lxfer hpc hper R e ω xs ys) (ω.par (zw ys.length)) par₁ Ξ₁ Ξ') (stringColOf (ω.ω [] (zw (xs ++ ys).length) z)))) :
      ∃ (pairs :
 Fin (xs ++ ys).length → Cs.X centreSortJ × Cs.X centreSortJ) (μ : Matrix (Z₀).L ((Z₀).L × (Z₀).L) ℂ)
        (Sw : Matrix (wordL M xfer roots conj keep positive d hpc (zw (xs ++ ys).length)) (wordL M xfer roots conj keep positive d hpc (zw (xs ++ ys).length)) ℂ)
        (one : LL k (zw (xs ++ ys).length) → ℂ) (m : Matrix (LL k (zw (xs ++ ys).length)) (LL k ((zw (xs ++ ys).length) ++ (zw (xs ++ ys).length))) ℂ)
        (S : Type) (_ : Fintype S) (_ : DecidableEq S) (par : S → ZMod 2)
        (Ξ : (ω.S (zw (xs ++ ys).length) → ℂ) →ₗ[ℂ] Matrix S S ℂ)
        (pairs₁ : Fin xs.length → Cs.X centreSortJ × Cs.X centreSortJ) (μ₁ : Matrix (Z₀).L ((Z₀).L × (Z₀).L) ℂ)
        (Sw₁ : Matrix (wordL M xfer roots conj keep positive d hpc (zw xs.length)) (wordL M xfer roots conj keep positive d hpc (zw xs.length)) ℂ)
        (one₁ : LL k (zw xs.length) → ℂ) (m₁ : Matrix (LL k (zw xs.length)) (LL k ((zw xs.length) ++ (zw xs.length))) ℂ)
        (S₁ : Type) (_ : Fintype S₁) (_ : DecidableEq S₁) (par₁ : S₁ → ZMod 2)
        (Ξ₁ : (ω.S (zw xs.length) → ℂ) →ₗ[ℂ] Matrix S₁ S₁ ℂ)
        (pairs' : Fin ys.length → Cs.X centreSortJ × Cs.X centreSortJ) (μ' : Matrix (Z₀).L ((Z₀).L × (Z₀).L) ℂ)
        (Sw' : Matrix (wordL M xfer roots conj keep positive d hpc (zw ys.length)) (wordL M xfer roots conj keep positive d hpc (zw ys.length)) ℂ)
        (one' : LL k (zw ys.length) → ℂ) (m' : Matrix (LL k (zw ys.length)) (LL k ((zw ys.length) ++ (zw ys.length))) ℂ)
        (S' : Type) (_ : Fintype S') (_ : DecidableEq S') (par' : S' → ZMod 2)
        (Ξ' : ((ω.carried τ).S (zw ys.length) → ℂ) →ₗ[ℂ] Matrix S' S' ℂ)
        (σ : S ≃ S₁ × S'),
        ReadingLawsStar M xfer roots conj keep positive d lxfer hpc hper R e ω (xs ++ ys) pairs μ Sw one m S par Ξ ∧
        ReadingLawsStar M xfer roots conj keep positive d lxfer hpc hper R e ω xs pairs₁ μ₁ Sw₁ one₁ m₁ S₁ par₁ Ξ₁ ∧
        ReadingLawsStar M xfer roots conj keep positive d lxfer hpc hper R f (ω.carried τ) ys pairs' μ' Sw' one' m' S' par' Ξ' ∧
        (stringDomainProj M xfer roots conj keep positive d lxfer hpc R e (xs ++ ys).length pairs).submatrix (Equiv.cast (congrArg (fun U => LL k U) (zw_append (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep) (positive := positive) (d := d) (lxfer := lxfer) (hpc := hpc) xs ys))).symm (Equiv.cast (congrArg (fun U => LL k U) (zw_append (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep) (positive := positive) (d := d) (lxfer := lxfer) (hpc := hpc) xs ys))).symm =
          liftWordProd M xfer roots conj keep positive d lxfer hpc R (stringDomainProj M xfer roots conj keep positive d lxfer hpc R e xs.length pairs₁)
            (τ.τ (zw ys.length) (zw ys.length) (stringDomainProj M xfer roots conj keep positive d lxfer hpc R f ys.length pairs')) ∧
        (∀ c₁ ∈ LinearMap.range (Matrix.toLin' (ω.ω (zw xs.length) (zw xs.length) (stringDomainProj M xfer roots conj keep positive d lxfer hpc R e xs.length pairs₁))),
          ∀ c' ∈ LinearMap.range (Matrix.toLin' ((ω.carried τ).ω (zw ys.length) (zw ys.length) (stringDomainProj M xfer roots conj keep positive d lxfer hpc R f ys.length pairs'))),
            Ξ (fun s => c₁ (ω.split (zw xs.length) (zw ys.length) (Equiv.cast (congrArg ω.S (zw_append (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep) (positive := positive) (d := d) (lxfer := lxfer) (hpc := hpc) xs ys)) s)).1 *
                c' (ω.split (zw xs.length) (zw ys.length) (Equiv.cast (congrArg ω.S (zw_append (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep) (positive := positive) (d := d) (lxfer := lxfer) (hpc := hpc) xs ys)) s)).2) =
              (Ξ₁ c₁ ⊗ₖ Ξ' ((1 / 2 : ℂ) • (c' + parityOpS ((ω.carried τ).par (zw ys.length)) *ᵥ c')) +
                (Ξ₁ c₁ * parityOpS par₁) ⊗ₖ Ξ' ((1 / 2 : ℂ) • (c' - parityOpS ((ω.carried τ).par (zw ys.length)) *ᵥ c'))).submatrix σ σ) ∧
        (∀ x' ∈ (cutLiftCalc M xfer roots conj keep positive d lxfer hpc hper R e).maps [] (zw ys.length),
          ∀ b ∈ (cutLiftCalc M xfer roots conj keep positive d lxfer hpc hper R f).maps [] (zw ys.length), τ.τ [] (zw ys.length) b = x' →
            pieceStringChart M xfer roots conj keep positive d lxfer hpc R e (xs ++ ys)
                (mapUnitVec M xfer roots conj keep positive d lxfer hpc R ((liftWordProd M xfer roots conj keep positive d lxfer hpc R (vecCol M xfer roots conj keep positive d lxfer hpc R (zw xs.length) one₁) x').submatrix
                  (Equiv.cast (congrArg (fun U => LL k U) (zw_append (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep) (positive := positive) (d := d) (lxfer := lxfer) (hpc := hpc) xs ys))) id)) =
              (leftMulR (frobRegAlg R) e ⊗ₖ (1 : Matrix ((DWn) (xs ++ ys).length) ((DWn) (xs ++ ys).length) ℂ)) *
                pieceString M xfer roots conj keep positive d lxfer hpc R (xs ++ ys) *
                oneTensorStr M xfer roots conj keep positive d lxfer hpc R ys xs (pieceStringChart M xfer roots conj keep positive d lxfer hpc R f ys (mapUnitVec M xfer roots conj keep positive d lxfer hpc R b)) *
                pieceString M xfer roots conj keep positive d lxfer hpc R (xs ++ ys)) ∧
        (∀ b ∈ (cutLiftCalc M xfer roots conj keep positive d lxfer hpc hper R f).maps [] (zw ys.length), ∀ z ∈ (cutLiftCalc M xfer roots conj keep positive d lxfer hpc hper R e).maps [] (zw (xs ++ ys).length),
          stringDomainProj M xfer roots conj keep positive d lxfer hpc R f ys.length pairs' * b = b →
          stringDomainProj M xfer roots conj keep positive d lxfer hpc R e (xs ++ ys).length pairs * z = z →
          pieceStringChart M xfer roots conj keep positive d lxfer hpc R e (xs ++ ys) (mapUnitVec M xfer roots conj keep positive d lxfer hpc R z) =
              (leftMulR (frobRegAlg R) e ⊗ₖ (1 : Matrix ((DWn) (xs ++ ys).length) ((DWn) (xs ++ ys).length) ℂ)) *
                pieceString M xfer roots conj keep positive d lxfer hpc R (xs ++ ys) *
                oneTensorStr M xfer roots conj keep positive d lxfer hpc R ys xs (pieceStringChart M xfer roots conj keep positive d lxfer hpc R f ys (mapUnitVec M xfer roots conj keep positive d lxfer hpc R b)) *
                pieceString M xfer roots conj keep positive d lxfer hpc R (xs ++ ys) →
            ω.ω [] ((zw xs.length) ++ (zw ys.length)) (z.submatrix (Equiv.cast (congrArg (fun U => LL k U) (zw_append (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep) (positive := positive) (d := d) (lxfer := lxfer) (hpc := hpc) xs ys))).symm id) =
              (ω.ω [] (zw xs.length) (vecCol M xfer roots conj keep positive d lxfer hpc R (zw xs.length) one₁) ⊗ₖ (ω.carried τ).ω [] (zw ys.length) b).submatrix
                (ω.split (zw xs.length) (zw ys.length)) (ω.split [] [])) ∧
        (∀ K, CutKindOp M xfer roots conj keep positive d lxfer hpc hper R e (xs ++ ys) K →
          CutKindOp M xfer roots conj keep positive d lxfer hpc hper R f ys
            (closeLeftStr M xfer roots conj keep positive d lxfer hpc R ys xs K) ∧
          CutKindOp M xfer roots conj keep positive d lxfer hpc hper R e xs (closeRightStr (q := q) xs ys K)) ∧
        (∀ z ∈ (cutLiftCalc M xfer roots conj keep positive d lxfer hpc hper R e).maps [] (zw (xs ++ ys).length),
          stringDomainProj M xfer roots conj keep positive d lxfer hpc R e (xs ++ ys).length pairs * z = z →
          ∀ n ∈ (cutLiftCalc M xfer roots conj keep positive d lxfer hpc hper R e).maps [] (zw xs.length),
          stringDomainProj M xfer roots conj keep positive d lxfer hpc R e xs.length pairs₁ * n = n →
          pieceStringChart M xfer roots conj keep positive d lxfer hpc R e xs (mapUnitVec M xfer roots conj keep positive d lxfer hpc R n) =
              closeRightStr (q := q) xs ys (pieceStringChart M xfer roots conj keep positive d lxfer hpc R e (xs ++ ys) (mapUnitVec M xfer roots conj keep positive d lxfer hpc R z)) →
            Ξ₁ (stringColOf (ω.ω [] (zw xs.length) n)) = ptrRightOf σ (Ξ (stringColOf (ω.ω [] (zw (xs ++ ys).length) z)))) ∧
        ∃ D₁ : ℂ, D₁ ≠ 0 ∧
        ∀ z ∈ (cutLiftCalc M xfer roots conj keep positive d lxfer hpc hper R e).maps [] (zw (xs ++ ys).length), ∀ n ∈ (cutLiftCalc M xfer roots conj keep positive d lxfer hpc hper R f).maps [] (zw ys.length),
          stringDomainProj M xfer roots conj keep positive d lxfer hpc R e (xs ++ ys).length pairs * z = z →
          stringDomainProj M xfer roots conj keep positive d lxfer hpc R f ys.length pairs' * n = n →
          pieceStringChart M xfer roots conj keep positive d lxfer hpc R f ys (mapUnitVec M xfer roots conj keep positive d lxfer hpc R n) =
              closeLeftStr M xfer roots conj keep positive d lxfer hpc R ys xs (pieceStringChart M xfer roots conj keep positive d lxfer hpc R e (xs ++ ys) (mapUnitVec M xfer roots conj keep positive d lxfer hpc R z)) →
            τ.τ [] (zw ys.length) n = liftWordProd M xfer roots conj keep positive d lxfer hpc R (vecCol M xfer roots conj keep positive d lxfer hpc R (zw xs.length) (star D₁ • one₁))ᴴ (1 : Matrix (LL k (zw ys.length)) (LL k (zw ys.length)) ℂ) *
                z.submatrix (Equiv.cast (congrArg (fun U => LL k U) (zw_append (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep) (positive := positive) (d := d) (lxfer := lxfer) (hpc := hpc) xs ys))).symm id ∧
            Ξ' (stringColOf ((ω.carried τ).ω [] (zw ys.length) n)) = ptrLeftOf σ (Ξ (stringColOf (ω.ω [] (zw (xs ++ ys).length) z))) := by
  have hsg₁ := RL₁.2.2.2.2.2.2.2
  have hsg' := RL'.2.2.2.2.2.2.2
  have hsg := readingLawsSigned_glue M xfer roots conj keep positive d lxfer hpc hper R e f ω τ xs ys pairs₁ μ₁ Sw₁ one₁ m₁
    S₁ par₁ Ξ₁ hsg₁ pairs' μ' Sw' one' m' S' par' Ξ' hsg' pairs μ Sw one
    (strProdMap M xfer roots conj keep positive d lxfer hpc R e μ (xs ++ ys).length) hP hm
    (fun v _ w _ hv hw => strProdMap_vecCol M xfer roots conj keep positive d lxfer hpc hper R he hcen μ _ hv hw) hone
    (splitT_range M xfer roots conj keep positive d lxfer hpc hper R e f ω τ xs ys pairs pairs₁ pairs' hsg₁.1 hsg'.1 happ)
    (splitT_par M xfer roots conj keep positive d lxfer hpc hper R e ω xs ys) hglue hunit
  have RLT := readingLaws_of_phys_signed M xfer roots conj keep positive d lxfer hpc hper R e ω _ _ _ _ _ _ _ _ _ hphT hsg
  have hiT0 := koszulRead_iso (splitT M xfer roots conj keep positive d lxfer hpc hper R e ω xs ys)
    ((ω.carried τ).par (zw ys.length)) par₁ par' hi₁ hi' RL'.2.2.2.2.2.2.2.2.2.2.2.2.1
    (omega_range_evV (ω.carried τ) hsg'.1)
  have hiT := (congrArg (fun V => ReadIso V (koszulRead (splitT M xfer roots conj keep positive d lxfer hpc hper R e ω xs ys)
      (ω.par (zw ys.length)) par₁ Ξ₁ Ξ') (ν₁ * ν₂))
    (splitT_range M xfer roots conj keep positive d lxfer hpc hper R e f ω τ xs ys pairs pairs₁ pairs' hsg₁.1 hsg'.1 happ)).mpr hiT0
  exact ⟨pairs, μ, Sw, one, strProdMap M xfer roots conj keep positive d lxfer hpc R e μ (xs ++ ys).length, S₁ × S',
    inferInstance, inferInstance, fun s => par₁ s.1 + par' s.2,
    koszulRead (splitT M xfer roots conj keep positive d lxfer hpc hper R e ω xs ys) (ω.par (zw ys.length)) par₁ Ξ₁ Ξ',
    pairs₁, μ₁, Sw₁, one₁, m₁, S₁, inferInstance, inferInstance, par₁, Ξ₁,
    pairs', μ', Sw', one', m', S', inferInstance, inferInstance, par', Ξ', Equiv.refl _,
    ⟨RLT, readingKeepsAdjoints_of_iso M xfer roots conj keep positive d lxfer hpc hper R e ω (xs ++ ys) pairs μ Sw one _ _ _ _ RLT
      hiT hmetT hδT
      (chart_domain_fix_vecCol M xfer roots conj keep positive d lxfer hpc hper R O hcT hCT (xs ++ ys).length pairs hPT RLT.2.2.1.1)
      hET (readingLaws_product M xfer roots conj keep positive d lxfer hpc hper R O e hcT hCT ω (xs ++ ys) pairs μ Sw one _ _ _ _ RLT hPT),
      hKT⟩,
    ⟨RL₁, hA₁, hK₁⟩, ⟨RL', hA', hK'⟩, happ,
    fun c₁ _ c' _ => koszulRead_splitT_tens M xfer roots conj keep positive d lxfer hpc hper R e ω xs ys par₁ Ξ₁ Ξ' c₁ c',
    hc, hd, hsame, hright, he'⟩

end SymPlGH.Paper.Section15Steps
