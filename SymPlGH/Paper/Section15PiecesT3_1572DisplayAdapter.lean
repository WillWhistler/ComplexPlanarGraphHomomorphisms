module

public import SymPlGH.Paper.Section15PiecesT3_1572PrintedCells
public import SymPlGH.Paper.Section15PiecesT3_1572OneFactor
public import SymPlGH.Paper.Section15Lemma1575ReadingSetting

/-!
# Lemma 15.76 ((T3) insertion) at the cells: the display of (T2e) for the insertion

* `t3DisplayInputs_of_setting`: in the setting of (T2) along `T₁`, the transport along the dual string and the
  clauses of (T2e) in the signed coordinates for `T₁` give `T3DisplayInputs`.

Paper: Lemma 15.76, the proof; Lemma 15.75 (T2e).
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

open SymPlGH.Paper.Section15 SymPlGH.Evaluation.Odd.Record.RNatCell

variable {q₀ : ℕ} {P : Presentation q₀ q₀} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S₀ : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Yc : RNatCell S₀ C finite)
  (hper : 2 < period)

set_option quotPrecheck false in
set_option hygiene false in
local notation "Z₀" => zeroAlgPairBundle Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "zw" => zeroWord Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "LL" => liftL Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "LO" => LiftObj Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "CL" => cutLiftCalc Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc hper Rs

set_option quotPrecheck false in
set_option hygiene false in
local notation "LWP" => liftWordProd Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs

set_option quotPrecheck false in
set_option hygiene false in
local notation "vc" => vecCol Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs

set_option quotPrecheck false in
set_option hygiene false in
local notation "Lf" => wordLeft Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs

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
local notation "UN" => fun (u : (Z₀).L → ℂ) (n : ℕ) => chartPure (frobRegAlg Rs).unit (stringUnitVec Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror hpc u n)

set_option quotPrecheck false in
set_option hygiene false in
local notation "DWn" => fun (n : ℕ) => strType q₀ (doubledWord n)


/-- **The display of (T2e) for the insertion** (Lemma 15.75 (T2e), read for Lemma 15.76): in the setting of (T2) along
the string `L₁` of the pieces `T₁` from `k₀`, from the transport of products over `𝒩` along the string, (T2e) in
signed coordinates `ω` at `e`, a string `L′` from the projection reached after `T₁` with the pieces `T_I T₂`, and
the display of the unit of the algebra of `T₁` beside a map from the unit (`T3OneDisplay`), the inputs `T3DisplayInputs` hold, the reading `τ` being the
transport along the dual string. -/
theorem t3DisplayInputs_of_setting {pc : CodeFamily.Tup (shoreFamily Yc.M) bundleSort → ℂ}
    (hpc : IsPlace Yc.M bundleSort pc)
    {Cs : (jointFamily Yc.lxfer (partCFamily Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror hpc)).Coords} {k : ℕ} (Rs : Cs.FrameResolution k)
    (O : OuterOpening (shoreFamily Yc.M))
    (u : (Z₀).L → ℂ) (L₁ : List (Cs.X pieceSort × (Fin k → ℂ))) (TI T₂ : List (Cs.X pieceSort)) (k₀ e et : Fin k → ℂ)
    (hset : T2Setting Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc hper Rs O L₁ k₀ e et)
    (hprodLaw : ∀ (L₁ : List (Cs.X pieceSort × (Fin k → ℂ))) {k₀' e' f' : Fin k → ℂ},
      T2Setting Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc hper Rs O L₁ k₀' e' f' →
      StrRelWProdLaw Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc hper Rs (L₁.map Prod.fst) e' f')
    (hT2e : ∀ (L₁ : List (Cs.X pieceSort × (Fin k → ℂ))) {k₀' e' f' : Fin k → ℂ},
      T2Setting Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc hper Rs O L₁ k₀' e' f' →
      T2eCoords Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc hper Rs (L₁.map Prod.fst) k₀'
        (CutAlgebra.stringEnd k₀' (L₁.map fun p => (pieceProj Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs p.1, p.2))) e' f')
    (ω : CutSignedCoords (CL e))
    (L' : List (Cs.X pieceSort × (Fin k → ℂ)))
    (hruns : (printedCuts Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs).StringRuns (MinimalRealisableCentralProj Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc hper Rs)
      (CutAlgebra.stringEnd k₀ (L₁.map fun p => (pieceProj Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs p.1, p.2)))
      (L'.map fun p => (pieceProj Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs p.1, p.2)))
    (hL' : L'.map Prod.fst = TI ++ T₂)
    (hOne : T3OneDisplay Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs hper O u) :
    T3DisplayInputs Yc hper hpc Rs u (L₁.map Prod.fst) TI T₂ e et := by
  obtain ⟨τ, hInv, hInvW, hlift⟩ := transportReading_of_setting_of_prod Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc hper Rs O L₁ hset
    (hprodLaw L₁ hset)
  obtain ⟨-, hB⟩ := hT2e L₁ hset ω τ hInv hInvW
  obtain ⟨pairs, μ, Sw, one, m, S, _, _, par, Ξ, pairs₁, μ₁, Sw₁, one₁, m₁, S₁, _, _, par₁, Ξ₁, pairs', μ', Sw', one', m',
    S', _, _, par', Ξ', σ, hRLT, hRL₁, -, hsplitP, -, hc, -⟩ := hB L' hruns
  have hf := hset.2.2.2.2.2.2.2.1
  have hQ := τ.maps _ (stringDomainProj_mem_cutLiftCalc Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc hper Rs O ⟨hf.1.1, hf.2.2.1, hf.2.1⟩ hf.1
    (L'.map Prod.fst).length pairs')
  have hone := hOne hset.2.2.2.2.2.2.1 ω (L₁.map Prod.fst) (L'.map Prod.fst) pairs μ Sw one m S _ _ par Ξ pairs₁ μ₁
    Sw₁ one₁ m₁ S₁ _ _ par₁ Ξ₁ _ hRLT hRL₁ hQ hsplitP
  have hprod := hInv.2.2.2.2.2.1
  let Pone : List (Cs.X pieceSort) → Prop := fun T' => ∀ X : Matrix (LL k (zw T'.length)) (LL k []) ℂ,
      Ch e ((L₁.map Prod.fst) ++ T') (MU ((LWP (vc (zw (L₁.map Prod.fst).length) one₁) X).submatrix
          (Equiv.cast (congrArg (fun U => LL k U) (zw_append Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc (L₁.map Prod.fst) T'))) id)) =
        Ch e ((L₁.map Prod.fst) ++ T') (MU ((LWP (vc (zw (L₁.map Prod.fst).length) (UN u (L₁.map Prod.fst).length)) X).submatrix
          (Equiv.cast (congrArg (fun U => LL k U) (zw_append Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc (L₁.map Prod.fst) T'))) id))
  let Pc : List (Cs.X pieceSort) → Prop := fun T' =>
    ∀ X ∈ (CL e).maps [] (zw T'.length), ∀ b ∈ (CL et).maps [] (zw T'.length),
      τ.τ [] (zw T'.length) b = X →
        Ch e ((L₁.map Prod.fst) ++ T') (MU ((LWP (vc (zw (L₁.map Prod.fst).length) one₁) X).submatrix
            (Equiv.cast (congrArg (fun U => LL k U) (zw_append Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc (L₁.map Prod.fst) T'))) id)) =
          (leftMulR (frobRegAlg Rs) e ⊗ₖ (1 : Matrix ((DWn) ((L₁.map Prod.fst) ++ T').length) ((DWn) ((L₁.map Prod.fst) ++ T').length) ℂ)) *
            Ps ((L₁.map Prod.fst) ++ T') *
            oneTensorStr Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs T' (L₁.map Prod.fst) (Ch et T' (MU b)) * Ps ((L₁.map Prod.fst) ++ T')
  have hone' : Pone (L'.map Prod.fst) := hone
  have hc' : Pc (L'.map Prod.fst) := hc
  rw [hL'] at hone' hc'
  exact ⟨τ.τ, one₁, fun U U' h hh => τ.maps h hh, hprod, hlift, hone', hc'⟩

end SymPlGH.Paper.Section15Steps
