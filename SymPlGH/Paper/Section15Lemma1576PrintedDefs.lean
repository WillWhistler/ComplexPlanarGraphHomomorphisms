module

public import SymPlGH.Paper.Section15PiecesInsertionAtCell
public import SymPlGH.Paper.Section15Lemma1575PrintedT2eDefs

/-!
# Lemma 15.76 ((T3) insertion) as printed at a numbered cell

* `InsertionAtCellPrinted`: **Lemma 15.76 as printed** at a cell: for a string `T = T₁ T_I T₂` from a minimal
  realisable central projection `k₀`, a cut `e ≤ k₀`, the cut `ẽ` and the minimal realisable central projection
  `k_{T₁}` reached after `T₁`, and a nonzero system `arc` of labelled arcs on `T_I` (the cuts in it by realisable
  central projections), cut by `k_{T₁}`: `arc^* arc = ϰ k_{T₁}` with `ϰ > 0`; the matrix of
  `E_arc = ϰ⁻¹ arc arc^*` at `ẽ`, in the coordinates carried along `T₁`, is `φφ^*` for a unit vector `φ` of definite
  parity; for every realisable projection `X` on the string `T₁ T₂` from `k₀` (`(L_{k₀} ⊗ 1) T₁T₂ X = X`)
  commuting with the two actions, the insertion
  `(1 ⊗ arc ⊗ 1) X (1 ⊗ arc^* ⊗ 1)` is `ϰ` times a realisable projection on `T` commuting with the two actions; the lift
  of every object of grade zero passes `arc`; and the matrix of the insertion, with the factor `ϰ` (the clauses of
  `InsertionAtCell`).

Paper: Lemma 15.76.
-/

@[expose] public section
noncomputable section
namespace SymPlGH.Paper.Section15Steps

open Matrix
open scoped Classical
open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

open SymPlGH.Paper.Section15 SymPlGH.Evaluation.Odd.Record.RNatCell



variable {q₀ : ℕ} {P : Presentation q₀ q₀} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S₀ : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Yc : RNatCell S₀ C finite)
  (hper : 2 < period)

set_option quotPrecheck false in
set_option hygiene false in
local notation "zw" => zeroWord Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "LL" => liftL Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "CL" => cutLiftCalc Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc hper Rs

set_option quotPrecheck false in
set_option hygiene false in
local notation "vc" => vecCol Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs

set_option quotPrecheck false in
set_option hygiene false in
local notation "Ch" => pieceStringChart Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs

set_option quotPrecheck false in
set_option hygiene false in
local notation "Ps" => pieceString Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs

set_option quotPrecheck false in
set_option hygiene false in
local notation "MU" => mapUnitVec Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs

set_option quotPrecheck false in
set_option hygiene false in
local notation "DWn" => fun (n : ℕ) => strType q₀ (doubledWord n)

set_option maxHeartbeats 1200000 in
/-- **Lemma 15.76 ((T3) insertion) as printed** at a numbered cell: for a string `T = T₁ T_I T₂` from a minimal
realisable central projection `k₀`, a cut `e ≤ k₀`, the cut `ẽ` reached after `T₁` and the minimal realisable
central projection `k_{T₁}` at the end of `T₁`, and a nonzero product `arc` of labelled arcs on `T_I` (cut by
realisable central projections), cut by `k_{T₁}`: there is `ϰ > 0` with `arc^* arc = ϰ k_{T₁}`; for signed
coordinates `ω` at `e` and the inverse `τ` of the transport along `T₁`, the algebra of `T_I` at `ẽ` has a reading in
the carried coordinates that keeps adjoints, in which the vector of `E_arc = ϰ⁻¹ arc arc^*` at `ẽ` has the matrix
`φφ^*` for a unit vector `φ` of definite parity; for every realisable projection `X` on the string `T₁ T₂` from
`k₀` (`(L_{k₀} ⊗ 1) T₁T₂ X = X`) commuting with the two actions, the insertion `(1 ⊗ arc ⊗ 1) X (1 ⊗ arc^* ⊗ 1)` is `ϰ` times a realisable projection on `T` commuting with
the two actions; and the clauses of `InsertionAtCell` with the factor `ϰ`: the lift of
every object of grade zero passes `arc`, and the vector and the matrix of the insertion. -/
def InsertionAtCellPrinted
    {pc : CodeFamily.Tup (shoreFamily Yc.M) bundleSort → ℂ} (hpc : IsPlace Yc.M bundleSort pc)
    {Cs : (jointFamily Yc.lxfer (partCFamily Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror hpc)).Coords} {k : ℕ} (Rs : Cs.FrameResolution k)
    (O : OuterOpening (shoreFamily Yc.M)) : Prop :=
    ∀ (Lw : List (Cs.X pieceSort × (Fin k → ℂ))) {k₀ : Fin k → ℂ}
    (_hk₀ : MinimalRealisableCentralProj Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc hper Rs k₀)
    (_hL : (printedCuts Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs).StringRuns (MinimalRealisableCentralProj Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc hper Rs) k₀
      (Lw.map fun p => (pieceProj Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs p.1, p.2))),
    ∀ (Lw₁ LwI Lw₂ : List (Cs.X pieceSort × (Fin k → ℂ))), Lw = Lw₁ ++ (LwI ++ Lw₂) →
    let ws₁ := Lw₁.map Prod.fst
    let ws₂ := Lw₂.map Prod.fst
    let wsI := LwI.map Prod.fst
    let ws := ws₁ ++ ws₂
    let ws' := ws₁ ++ (wsI ++ ws₂)
    ∀ {e : Fin k → ℂ}, IsNumberedCutUnder Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer (partCFamily Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror hpc) Rs O k₀ e →
    ∀ {et : Fin k → ℂ}, (printedCuts Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs).StringReach (IsCProj Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs O) e
        (Lw₁.map fun p => (pieceProj Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs p.1, p.2)) et →
    ∀ {Sc : (Fin k → ℂ) → Prop}, (∀ w, Sc w → RealisableCentralProj Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc hper Rs w) →
    ∀ {arc : Matrix (Fin k × strType q₀ (doubledWord wsI.length)) (Fin k × strType q₀ (doubledWord 0)) ℂ},
    ArcSystemM (Rs.carrierPass (doubledCarrier Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc)) (pieceProj Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs) Sc (frobRegAlg Rs)
      wsI arc →
    Ps wsI * arc = arc →
    arc * (leftMulR (frobRegAlg Rs) (CutAlgebra.stringEnd k₀ (Lw₁.map fun p => (pieceProj Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs p.1, p.2))) ⊗ₖ (1 : Matrix ((DWn) 0) ((DWn) 0) ℂ)) = arc → arc ≠ 0 →
    ∃ ϰ : ℝ, 0 < ϰ ∧
    arcᴴ * arc = (ϰ : ℂ) • (leftMulR (frobRegAlg Rs) (CutAlgebra.stringEnd k₀ (Lw₁.map fun p => (pieceProj Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs p.1, p.2))) ⊗ₖ (1 : Matrix ((DWn) 0) ((DWn) 0) ℂ)) ∧
    (∀ (ω : CutSignedCoords (CL e)) (τ : CalcReading (CL e) (CL et)),
      InvTransport Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc hper Rs ws₁ e et τ.τ →
      InvTransportW Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc hper Rs ws₁ e et τ.τ →
      ∃ (pairs : Fin wsI.length → Cs.X centreSortJ × Cs.X centreSortJ)
        (μ : Matrix (zeroAlgPairBundle Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror hpc).L
          ((zeroAlgPairBundle Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror hpc).L ×
            (zeroAlgPairBundle Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror hpc).L) ℂ)
        (Sw : Matrix (wordL Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror hpc (zw wsI.length))
          (wordL Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror hpc (zw wsI.length)) ℂ)
        (one : LL k (zw wsI.length) → ℂ) (m : Matrix (LL k (zw wsI.length)) (LL k (zw wsI.length ++ zw wsI.length)) ℂ)
        (S : Type) (_ : Fintype S) (_ : DecidableEq S) (par : S → ZMod 2)
        (Ξ : ((ω.carried τ).S (zw wsI.length) → ℂ) →ₗ[ℂ] Matrix S S ℂ),
        ReadingLawsStar Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc hper Rs et
          (ω.carried τ) wsI pairs μ Sw one m S par Ξ ∧
        ∃ b ∈ (CL et).maps [] (zw wsI.length),
          stringDomainProj Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs et wsI.length pairs * b = b ∧
          Ch et wsI (MU b) = (leftMulR (frobRegAlg Rs) et ⊗ₖ (1 : Matrix ((DWn) wsI.length) ((DWn) wsI.length) ℂ)) *
            Ps wsI * (((ϰ : ℂ))⁻¹ • (arc * arcᴴ)) * Ps wsI ∧
          ∃ φ : S → ℂ, star φ ⬝ᵥ φ = 1 ∧ (∃ a : ZMod 2, ∀ s, φ s ≠ 0 → par s = a) ∧
            Ξ (stringColOf ((ω.carried τ).ω [] (zw wsI.length) b)) = Matrix.vecMulVec φ (star φ)) ∧
    (    (∀ X : Matrix (Fin k × (DWn) ws.length) (Fin k × (DWn) ws.length) ℂ,
      StringRealisableOp Yc hper hpc Rs ws.length X → X * X = X →
      (leftMulR (frobRegAlg Rs) k₀ ⊗ₖ (1 : Matrix ((DWn) ws.length) ((DWn) ws.length) ℂ)) * Ps ws * X = X →
      (∀ z, (leftMulR (frobRegAlg Rs) z ⊗ₖ (1 : Matrix ((DWn) ws.length) ((DWn) ws.length) ℂ)) * X =
        X * (leftMulR (frobRegAlg Rs) z ⊗ₖ (1 : Matrix ((DWn) ws.length) ((DWn) ws.length) ℂ))) →
      (∀ z, X * numRightString Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs ws.length z = numRightString Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs ws.length z * X) →
      ∃ Y : Matrix (Fin k × (DWn) ws'.length) (Fin k × (DWn) ws'.length) ℂ,
        StringRealisableOp Yc hper hpc Rs ws'.length Y ∧ Y * Y = Y ∧
        (∀ z, (leftMulR (frobRegAlg Rs) z ⊗ₖ (1 : Matrix ((DWn) ws'.length) ((DWn) ws'.length) ℂ)) * Y =
          Y * (leftMulR (frobRegAlg Rs) z ⊗ₖ (1 : Matrix ((DWn) ws'.length) ((DWn) ws'.length) ℂ))) ∧
        (∀ z, Y * numRightString Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs ws'.length z = numRightString Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs ws'.length z * Y) ∧
        insM (Rs.carrierPass (doubledCarrier Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc)) ws₁ wsI ws₂ arc X =
          (ϰ : ℂ) • Y) ∧
    ArcPassLift Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc (partCFamily Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror hpc) Rs (A := LwI.map Prod.fst) (B := []) arc ∧
    ∃ x' : LL k (zw wsI.length) → ℂ, vc _ x' ∈ (CL e).maps [] (zw wsI.length) ∧
    ∀ X : Matrix (Fin k × (DWn) ws.length) (Fin k × (DWn) ws.length) ℂ,
    StringRealisableOp Yc hper hpc Rs ws.length X → X * X = X →
    (∀ z, (leftMulR (frobRegAlg Rs) z ⊗ₖ (1 : Matrix ((DWn) ws.length) ((DWn) ws.length) ℂ)) * X =
      X * (leftMulR (frobRegAlg Rs) z ⊗ₖ (1 : Matrix ((DWn) ws.length) ((DWn) ws.length) ℂ))) →
    (∀ z, X * numRightString Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs ws.length z = numRightString Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs ws.length z * X) →
    (∃ h ∈ (CL e).maps [] (zw ws.length), Ch e ws (MU h) = (leftMulR (frobRegAlg Rs) e ⊗ₖ (1 : Matrix ((DWn) ws.length) ((DWn) ws.length) ℂ)) * Ps ws * X * Ps ws) ∧
    ∀ h ∈ (CL e).maps [] (zw ws.length), Ch e ws (MU h) = (leftMulR (frobRegAlg Rs) e ⊗ₖ (1 : Matrix ((DWn) ws.length) ((DWn) ws.length) ℂ)) * Ps ws * X * Ps ws →
      insM (Rs.carrierPass (doubledCarrier Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc)) ws₁ wsI ws₂ arc ((leftMulR (frobRegAlg Rs) e ⊗ₖ (1 : Matrix ((DWn) ws.length) ((DWn) ws.length) ℂ)) * Ps ws * X * Ps ws) =
          (ϰ : ℂ) • Ch e ws' (insVec Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs ws₁ wsI ws₂ (MU h) x') ∧
      (∀ (K : CutSignedCoords (CL e)) (φ : Matrix (K.S (zw wsI.length)) (K.S []) ℂ),
        CarriedColumn Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc hper Rs K ws₁ wsI x' φ →
        K.ω [] (zw ws'.length) (vc _ (insVec Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs ws₁ wsI ws₂ (MU h) x')) =
          midCol Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc hper Rs K ws₁ wsI ws₂ φ * K.ω [] (zw ws.length) h) ∧
      (∀ (K : CutSignedCoords (CL e)) (φ : Matrix (K.S (zw wsI.length)) (K.S []) ℂ),
        CarriedColumn Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc hper Rs K ws₁ wsI x' φ →
        ∀ (B₁ : ZeroWordReading Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc hper Rs K ws₁.length)
          (BI : ZeroWordReading Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc hper Rs K wsI.length)
          (B₂ : ZeroWordReading Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc hper Rs K ws₂.length) (ψ : BI.W → ℂ),
        ZeroWordReading.read Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc hper BI (unitColVec Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc hper φ) =
          Matrix.vecMulVec ψ (star ψ) →
        readTriple Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc hper ws₁ wsI ws₂ B₁ BI B₂
            (unitColVec Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc hper
              (K.ω [] (zw ws'.length)
                (vc _ ((ϰ : ℂ) • insVec Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs ws₁ wsI ws₂ (MU h) x')))) =
          (ϰ : ℂ) • gapSigned BI.par B₂.par
            (readPair Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc hper ws₁ ws₂ B₁ B₂
              (unitColVec Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc hper (K.ω [] (zw ws.length) h)))
            (Matrix.vecMulVec ψ (star ψ))))

end SymPlGH.Paper.Section15Steps
