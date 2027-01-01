module

public import SymPlGH.Paper.Section15PiecesChartDualAppend
public import SymPlGH.Paper.Section15Lemma1575RunStepsPath

/-!
# A reading with trace density along each run
-/

@[expose] public section
noncomputable section
namespace SymPlGH.Paper.Section15Steps

open Matrix
open scoped Classical
open SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024

open SymPlGH.Evaluation.Odd.Codes
open scoped ComplexOrder

open SymPlGH.Even.Record (PassReaderNatural)

set_option linter.unusedSectionVars false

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

variable {Cs : (Fp).Coords} {k : ℕ} (R : Cs.FrameResolution k) (u : (Z₀).L → ℂ)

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

set_option quotPrecheck false in
set_option hygiene false in
local notation "StP" => stringDomainProj M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "SPM" => strProdMap M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "oneV" => fun (c : Fin k → ℂ) (n : ℕ) (p : Fin n → PA) =>
  StP c n p *ᵥ chartPure (frobRegAlg R).unit (stringUnitVec M xfer roots conj keep positive d hpc u n)

set_option maxHeartbeats 1600000 in
/-- The reading along a run, including its trace law and the norm of the raw
unit. Only the empty and one-letter inputs carry extra data. -/
theorem chart_dual_runs (dd : ℂ) (O : OuterOpening (shoreFamily M))
    (hone : OnePieceAll M xfer roots conj keep positive d lxfer hpc hper R O)
    (hsurj : OnePieceOnto M xfer roots conj keep positive d lxfer hpc hper R O)
    (hlaws : ∀ (x : Cs.X pieceSort) (k₁ kk c c₁ : Fin k → ℂ), TSe O [(x, k₁)] kk c c₁ →
      StrRelWProdLaw M xfer roots conj keep positive d lxfer hpc hper R [x] c c₁ ∧
      StrRelWCrossLaw M xfer roots conj keep positive d lxfer hpc hper R [x] c c₁ ∧
      SingleTransportLaw M xfer roots conj keep positive d lxfer hpc hper R [x] c c₁)
    (μ : Matrix (Z₀).L ((Z₀).L × (Z₀).L) ℂ)
    (Sw : (n : ℕ) → Matrix (wordL M xfer roots conj keep positive d hpc (zw n)) (wordL M xfer roots conj keep positive d hpc (zw n)) ℂ)
    (hcut : ∀ (L : List (Cs.X pieceSort × (Fin k → ℂ))) (kk c f : Fin k → ℂ), TSe O L kk c f →
      regAlgProd (frobRegAlg R) c c = c ∧ RegAlgCentral (frobRegAlg R) c)
    (HN : ∀ (kk c f : Fin k → ℂ), TSe O [] kk c f → ∀ (ω : CutSignedCoords (CL c)) (p : Fin 0 → PA),
      ∃ (S : Type) (_ : Fintype S) (_ : DecidableEq S) (par : S → ZMod 2) (Ξ : (ω.S (zw 0) → ℂ) →ₗ[ℂ] Matrix S S ℂ) (δ : ℂ),
        ChartDualReading M xfer roots conj keep positive d lxfer hpc hper R c ω [] p μ (Sw 0) ((oneV) c 0 p) (SPM c μ 0) S par Ξ dd δ)
    (HL : ∀ (x : Cs.X pieceSort) (k₁ kk c c₁ : Fin k → ℂ), TSe O [(x, k₁)] kk c c₁ →
      ∀ (ω : CutSignedCoords (CL c)) (p : Fin 1 → PA), PathG O [x] c c₁ p →
      ∃ (S : Type) (_ : Fintype S) (_ : DecidableEq S) (par : S → ZMod 2) (Ξ : (ω.S (zw 1) → ℂ) →ₗ[ℂ] Matrix S S ℂ) (δ : ℂ),
        ChartDualReading M xfer roots conj keep positive d lxfer hpc hper R c ω [x] p μ (Sw 1) ((oneV) c 1 p) (SPM c μ 1) S par Ξ dd δ)
    (Hphys : ∀ (L : List (Cs.X pieceSort × (Fin k → ℂ))) (kk c f : Fin k → ℂ), TSe O L kk c f →
      ∀ p : Fin (L.map Prod.fst).length → PA, PathG O (L.map Prod.fst) c f p →
      ReadingLawsPhys M xfer roots conj keep positive d lxfer hpc R c (L.map Prod.fst) p μ (Sw (L.map Prod.fst).length)
        ((oneV) c (L.map Prod.fst).length p))
    (Hstep : ∀ (x : Cs.X pieceSort) (k₁ : Fin k → ℂ) (L : List (Cs.X pieceSort × (Fin k → ℂ))) (kk c c₁ f : Fin k → ℂ),
      TSe O [(x, k₁)] kk c c₁ → TSe O L k₁ c₁ f →
      ∀ (τ : CalcReading (CL c) (CL c₁)),
      InvTransport M xfer roots conj keep positive d lxfer hpc hper R [x] c c₁ τ.τ →
      InvTransportW M xfer roots conj keep positive d lxfer hpc hper R [x] c c₁ τ.τ →
      ∀ (ω : CutSignedCoords (CL c)) (p₁ : Fin 1 → PA) (p₂ : Fin (L.map Prod.fst).length → PA),
      PathG O [x] c c₁ p₁ → PathG O (L.map Prod.fst) c₁ f p₂ →
      StP c ([x] ++ L.map Prod.fst).length (chartAppendPairs [x] (L.map Prod.fst) p₁ p₂) ∈
          (CL c).maps (zw ([x] ++ L.map Prod.fst).length) (zw ([x] ++ L.map Prod.fst).length) ∧
        SPM c μ ([x] ++ L.map Prod.fst).length ∈
          (CL c).maps (zw ([x] ++ L.map Prod.fst).length ++ zw ([x] ++ L.map Prod.fst).length)
            (zw ([x] ++ L.map Prod.fst).length) ∧
        vecCol M xfer roots conj keep positive d lxfer hpc R (zw ([x] ++ L.map Prod.fst).length)
            ((oneV) c ([x] ++ L.map Prod.fst).length (chartAppendPairs [x] (L.map Prod.fst) p₁ p₂)) ∈
          (CL c).maps [] (zw ([x] ++ L.map Prod.fst).length) ∧
        (StP c ([x] ++ L.map Prod.fst).length (chartAppendPairs [x] (L.map Prod.fst) p₁ p₂)).submatrix
            (Equiv.cast (congrArg (fun U => LL k U) (zw_append M xfer roots conj keep positive d lxfer hpc [x] (L.map Prod.fst)))).symm
            (Equiv.cast (congrArg (fun U => LL k U) (zw_append M xfer roots conj keep positive d lxfer hpc [x] (L.map Prod.fst)))).symm =
          liftWordProd M xfer roots conj keep positive d lxfer hpc R (StP c [x].length p₁)
            (τ.τ (zw (L.map Prod.fst).length) (zw (L.map Prod.fst).length) (StP c₁ (L.map Prod.fst).length p₂)) ∧
        GradedGlue (splitT M xfer roots conj keep positive d lxfer hpc hper R c ω [x] (L.map Prod.fst))
          (ω.par (zw [x].length)) (ω.par (zw (L.map Prod.fst).length))
          (ω.ω (zw [x].length ++ zw [x].length) (zw [x].length) (SPM c μ [x].length))
          (ω.split (zw [x].length) (zw [x].length))
          ((ω.carried τ).ω (zw (L.map Prod.fst).length ++ zw (L.map Prod.fst).length) (zw (L.map Prod.fst).length)
            (SPM c₁ μ (L.map Prod.fst).length))
          (ω.split (zw (L.map Prod.fst).length) (zw (L.map Prod.fst).length))
          (ω.ω (zw ([x] ++ L.map Prod.fst).length ++ zw ([x] ++ L.map Prod.fst).length) (zw ([x] ++ L.map Prod.fst).length)
            (SPM c μ ([x] ++ L.map Prod.fst).length))
          (ω.split (zw ([x] ++ L.map Prod.fst).length) (zw ([x] ++ L.map Prod.fst).length)) ∧
        stringColOf (ω.ω [] (zw ([x] ++ L.map Prod.fst).length) (vecCol M xfer roots conj keep positive d lxfer hpc R
            (zw ([x] ++ L.map Prod.fst).length)
            ((oneV) c ([x] ++ L.map Prod.fst).length (chartAppendPairs [x] (L.map Prod.fst) p₁ p₂)))) =
          tensV (splitT M xfer roots conj keep positive d lxfer hpc hper R c ω [x] (L.map Prod.fst))
            (stringColOf (ω.ω [] (zw [x].length) (vecCol M xfer roots conj keep positive d lxfer hpc R (zw [x].length)
              ((oneV) c [x].length p₁))))
            (stringColOf ((ω.carried τ).ω [] (zw (L.map Prod.fst).length) (vecCol M xfer roots conj keep positive d lxfer hpc R
              (zw (L.map Prod.fst).length) ((oneV) c₁ (L.map Prod.fst).length p₂))))) :
    ∀ (L : List (Cs.X pieceSort × (Fin k → ℂ))) (kk c f : Fin k → ℂ), TSe O L kk c f →
      ∀ (ω : CutSignedCoords (CL c)) (p : Fin (L.map Prod.fst).length → PA), PathG O (L.map Prod.fst) c f p →
      ∃ (S : Type) (_ : Fintype S) (_ : DecidableEq S) (par : S → ZMod 2)
        (Ξ : (ω.S (zw (L.map Prod.fst).length) → ℂ) →ₗ[ℂ] Matrix S S ℂ) (δ : ℂ),
        ChartDualReading M xfer roots conj keep positive d lxfer hpc hper R c ω (L.map Prod.fst) p μ
          (Sw (L.map Prod.fst).length) ((oneV) c (L.map Prod.fst).length p) (SPM c μ (L.map Prod.fst).length) S par Ξ dd δ := by
  intro L
  induction L with
  | nil =>
    intro kk c f h ω p _
    exact HN kk c f h ω p
  | cons a L ih =>
    obtain ⟨x, k₁⟩ := a
    intro kk c f h ω p₀ hp
    let p : Fin (x :: L.map Prod.fst).length → PA := p₀
    change PathG O (x :: L.map Prod.fst) c f p at hp
    change ∃ (S : Type) (_ : Fintype S) (_ : DecidableEq S) (par : S → ZMod 2)
      (Ξ : (ω.S (zw (x :: L.map Prod.fst).length) → ℂ) →ₗ[ℂ] Matrix S S ℂ) (δ : ℂ),
      ChartDualReading M xfer roots conj keep positive d lxfer hpc hper R c ω (x :: L.map Prod.fst) p μ
        (Sw (x :: L.map Prod.fst).length) ((oneV) c (x :: L.map Prod.fst).length p)
        (SPM c μ (x :: L.map Prod.fst).length) S par Ξ dd δ
    obtain ⟨c₁, h1, h2⟩ := t2Setting_cons_split M xfer roots conj keep positive d lxfer hpc hper R O x k₁ L h
    obtain ⟨hp1, hp2⟩ := chartClosePath_cons_split M xfer roots conj keep positive d lxfer hpc R O x
      (L.map Prod.fst) (p := p) hp (oneLetterCut_of_t2Setting M xfer roots conj keep positive d lxfer hpc hper R O x h1)
    obtain ⟨hprod, hcross, hsingle⟩ := hlaws x k₁ kk c c₁ h1
    obtain ⟨τ, hinv, hinvW, -⟩ := transportReading_of_step M xfer roots conj keep positive d lxfer hpc hper R O x h1
      hone hsurj hprod hcross hsingle
    obtain ⟨S₁, i₁, j₁, par₁, Ξ₁, δ₁, RL₁⟩ := HL x k₁ kk c c₁ h1 ω (fun _ => p 0) hp1
    obtain ⟨S', i', j', par', Ξ', δ', RL'⟩ := ih k₁ c₁ f h2 (ω.carried τ) (fun t => p t.succ) hp2
    obtain ⟨hP, hm, hone', happ, hglue, hunit⟩ := Hstep x k₁ L kk c c₁ f h1 h2 τ hinv hinvW ω (fun _ => p 0)
      (fun t => p t.succ) hp1 hp2
    have hpairs : chartAppendPairs [x] (L.map Prod.fst) (fun _ => p 0) (fun t => p t.succ) = p := by
      change Fin.cons (p 0) (fun t => p t.succ) = p
      exact Fin.cons_self_tail p
    have hphT := Hphys ((x, k₁) :: L) kk c f h p hp
    obtain ⟨he, hcen⟩ := hcut _ kk c f h
    have RL := chart_dual_append M xfer roots conj keep positive d lxfer hpc hper R c c₁ ω τ he hcen [x] (L.map Prod.fst)
      (fun _ => p 0) μ (Sw 1) ((oneV) c 1 (fun _ => p 0)) (SPM c μ 1) S₁ par₁ Ξ₁ RL₁
      (fun t => p t.succ) μ (Sw (L.map Prod.fst).length) ((oneV) c₁ (L.map Prod.fst).length (fun t => p t.succ))
      (SPM c₁ μ (L.map Prod.fst).length) S' par' Ξ' RL'
      (chartAppendPairs [x] (L.map Prod.fst) (fun _ => p 0) (fun t => p t.succ)) μ (Sw (L.map Prod.fst).length.succ)
      ((oneV) c ([x] ++ L.map Prod.fst).length (chartAppendPairs [x] (L.map Prod.fst) (fun _ => p 0) (fun t => p t.succ)))
      (by rw [hpairs]; exact hphT) hP hm hone' happ hglue hunit
    rw [hpairs] at RL
    exact ⟨S₁ × S', inferInstance, inferInstance, _, _, δ₁ * δ', RL⟩


end SymPlGH.Paper.Section15Steps

