module

public import SymPlGH.Paper.Section15Lemma1575T2eCoordsRest
public import SymPlGH.Paper.Section15Lemma1575T2eCoordsReach
public import SymPlGH.Paper.Section15Lemma1575RunStepsPath
public import SymPlGH.Paper.Section15Lemma1575ReadingChain
public import SymPlGH.Paper.Section15PiecesChartClosePath

/-!
# Lemma 15.75 (T2e) in the signed coordinates, assembled

* `t2eCoords_clause_i`: clause (i): the readings of the algebras of all strings running from `k₀`;
* `t2eCoords_of_inputs`: `T2eCoords` from the readings along the paths of the runs and the inputs of the rest of a
  string.

Paper: Lemma 15.75 (T2e).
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


set_option quotPrecheck false in
set_option hygiene false in
local notation "TSe" => T2Setting M xfer roots conj keep positive d lxfer hpc hper R

set_option quotPrecheck false in
set_option hygiene false in
local notation "CL" => cutLiftCalc M xfer roots conj keep positive d lxfer hpc hper R

set_option quotPrecheck false in
set_option hygiene false in
local notation "PathG" => ChartClosePath M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "PA" => Cs.X centreSortJ × Cs.X centreSortJ

/-- **Clause (i) of (T2e) in the signed coordinates** (Lemma 15.75 (T2e)): in the setting of (T2) from `e`, for signed
coordinates `ω` at `e`, the algebra of every string running from `k₀` has a reading in `ω`: the string reaches a cut
(Lemma 15.74 (T1)), the setting of (T2) holds along it, it has a path of chosen pairs, and the readings along the
paths of the runs give the reading. -/
theorem t2eCoords_clause_i (O : OuterOpening (shoreFamily M))
    (hletter : ChartGramActiveLetters M xfer roots conj keep positive d lxfer hpc R O)
    (Hruns : ∀ (L : List (Cs.X pieceSort × (Fin k → ℂ))) (kk c f : Fin k → ℂ), TSe O L kk c f →
      ∀ (ω : CutSignedCoords (CL c)) (p : Fin (L.map Prod.fst).length → PA), PathG O (L.map Prod.fst) c f p →
      ∃ (μ : Matrix (Z₀).L ((Z₀).L × (Z₀).L) ℂ)
        (Sw : Matrix (wordL M xfer roots conj keep positive d hpc (zw (L.map Prod.fst).length))
          (wordL M xfer roots conj keep positive d hpc (zw (L.map Prod.fst).length)) ℂ)
        (one : LL k (zw (L.map Prod.fst).length) → ℂ)
        (m : Matrix (LL k (zw (L.map Prod.fst).length)) (LL k ((zw (L.map Prod.fst).length) ++ (zw (L.map Prod.fst).length))) ℂ)
        (S : Type) (_ : Fintype S) (_ : DecidableEq S) (par : S → ZMod 2)
        (Ξ : (ω.S (zw (L.map Prod.fst).length) → ℂ) →ₗ[ℂ] Matrix S S ℂ),
        ReadingLaws M xfer roots conj keep positive d lxfer hpc hper R c ω (L.map Prod.fst) p μ Sw one m S par Ξ)
    (L : List (Cs.X pieceSort × (Fin k → ℂ))) {k₀ e f : Fin k → ℂ} (h : TSe O L k₀ e f)
    (ω : CutSignedCoords (CL e)) (L' : List (Cs.X pieceSort × (Fin k → ℂ)))
    (hL' : (printedCuts M xfer roots conj keep positive d lxfer hpc R).StringRuns
      (MinimalRealisableCentralProj M xfer roots conj keep positive d lxfer hpc hper R) k₀
      (L'.map fun p => (pieceProj M xfer roots conj keep positive d lxfer hpc R p.1, p.2))) :
    ∃ (pairs : Fin (L'.map Prod.fst).length → Cs.X centreSortJ × Cs.X centreSortJ) (μ : Matrix (Z₀).L ((Z₀).L × (Z₀).L) ℂ)
      (Sw : Matrix (wordL M xfer roots conj keep positive d hpc (zw (L'.map Prod.fst).length))
        (wordL M xfer roots conj keep positive d hpc (zw (L'.map Prod.fst).length)) ℂ)
      (one : LL k (zw (L'.map Prod.fst).length) → ℂ)
      (m : Matrix (LL k (zw (L'.map Prod.fst).length)) (LL k ((zw (L'.map Prod.fst).length) ++ (zw (L'.map Prod.fst).length))) ℂ)
      (S : Type) (_ : Fintype S) (_ : DecidableEq S) (par : S → ZMod 2)
      (Ξ : (ω.S (zw (L'.map Prod.fst).length) → ℂ) →ₗ[ℂ] Matrix S S ℂ),
      ReadingLaws M xfer roots conj keep positive d lxfer hpc hper R e ω (L'.map Prod.fst) pairs μ Sw one m S par Ξ := by
  obtain ⟨hleft, hright, hclose, honto, hk₀, -, he, -⟩ := h
  obtain ⟨f', hr⟩ := stringReach_of_runs M xfer roots conj keep positive d lxfer hpc hper R O hleft hright L' hk₀ hL' he
  have hTS := t2Setting_of_reach M xfer roots conj keep positive d lxfer hpc hper R O hleft hright hclose honto L' hk₀
    hL' he hr
  have hw := wordChain_of_setting M xfer roots conj keep positive d lxfer hpc hper R O L' hTS
  obtain ⟨dd, hdd, htr⟩ := hclose
  obtain ⟨p, hp⟩ := chart_close_path_choose M xfer roots conj keep positive d lxfer hpc R O (L'.map Prod.fst) hdd
    (fun x => (htr x).1) hletter hw
  obtain ⟨μ, Sw, one, m, S, i, j, par, Ξ, RL⟩ := Hruns L' k₀ e f' hTS ω p hp
  exact ⟨p, μ, Sw, one, m, S, i, j, par, Ξ, RL⟩

/-- **(T2e) in the signed coordinates from its inputs** (Lemma 15.75 (T2e)): in the setting of (T2) along the string
`L` from `e` to `ẽ = f`, from the readings along the paths of all runs (clause (i)) and the inputs of the rest of a
string for every string running from the projection reached (clause (ii)). -/
theorem t2eCoords_of_inputs (O : OuterOpening (shoreFamily M))
    (hletter : ChartGramActiveLetters M xfer roots conj keep positive d lxfer hpc R O)
    (Hruns : ∀ (L : List (Cs.X pieceSort × (Fin k → ℂ))) (kk c f : Fin k → ℂ), TSe O L kk c f →
      ∀ (ω : CutSignedCoords (CL c)) (p : Fin (L.map Prod.fst).length → PA), PathG O (L.map Prod.fst) c f p →
      ∃ (μ : Matrix (Z₀).L ((Z₀).L × (Z₀).L) ℂ)
        (Sw : Matrix (wordL M xfer roots conj keep positive d hpc (zw (L.map Prod.fst).length))
          (wordL M xfer roots conj keep positive d hpc (zw (L.map Prod.fst).length)) ℂ)
        (one : LL k (zw (L.map Prod.fst).length) → ℂ)
        (m : Matrix (LL k (zw (L.map Prod.fst).length)) (LL k ((zw (L.map Prod.fst).length) ++ (zw (L.map Prod.fst).length))) ℂ)
        (S : Type) (_ : Fintype S) (_ : DecidableEq S) (par : S → ZMod 2)
        (Ξ : (ω.S (zw (L.map Prod.fst).length) → ℂ) →ₗ[ℂ] Matrix S S ℂ),
        ReadingLaws M xfer roots conj keep positive d lxfer hpc hper R c ω (L.map Prod.fst) p μ Sw one m S par Ξ)
    (L : List (Cs.X pieceSort × (Fin k → ℂ))) {k₀ e f : Fin k → ℂ} (h : TSe O L k₀ e f)
    (he : regAlgProd (frobRegAlg R) e e = e) (hcen : RegAlgCentral (frobRegAlg R) e)
    (Hrest : ∀ (ω : CutSignedCoords (CL e)) (τ : CalcReading (CL e) (CL f)),
      InvTransport M xfer roots conj keep positive d lxfer hpc hper R (L.map Prod.fst) e f τ.τ →
      InvTransportW M xfer roots conj keep positive d lxfer hpc hper R (L.map Prod.fst) e f τ.τ →
      ∀ L' : List (Cs.X pieceSort × (Fin k → ℂ)),
      (printedCuts M xfer roots conj keep positive d lxfer hpc R).StringRuns
        (MinimalRealisableCentralProj M xfer roots conj keep positive d lxfer hpc hper R)
        (CutAlgebra.stringEnd k₀ (L.map fun p => (pieceProj M xfer roots conj keep positive d lxfer hpc R p.1, p.2)))
        (L'.map fun p => (pieceProj M xfer roots conj keep positive d lxfer hpc R p.1, p.2)) →
      RestInputs M xfer roots conj keep positive d lxfer hpc hper R e f ω τ (L.map Prod.fst) (L'.map Prod.fst)) :
    T2eCoords M xfer roots conj keep positive d lxfer hpc hper R (L.map Prod.fst) k₀
      (CutAlgebra.stringEnd k₀ (L.map fun p => (pieceProj M xfer roots conj keep positive d lxfer hpc R p.1, p.2))) e f := by
  intro ω τ hinv hinvW
  exact ⟨fun L' hL' => t2eCoords_clause_i M xfer roots conj keep positive d lxfer hpc hper R O hletter Hruns L h ω L' hL',
    fun L' hL' => t2eCoords_rest_of_inputs M xfer roots conj keep positive d lxfer hpc hper R e f ω τ he hcen
      (L.map Prod.fst) (L'.map Prod.fst) (Hrest ω τ hinv hinvW L' hL')⟩

end SymPlGH.Paper.Section15Steps
