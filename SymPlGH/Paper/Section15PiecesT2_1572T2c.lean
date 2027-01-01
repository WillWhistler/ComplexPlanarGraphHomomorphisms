module

public import SymPlGH.Paper.Section15Lemma1575AssemblyChain
public import SymPlGH.Paper.Section15PiecesT2_1572Numbers
public import SymPlGH.Paper.Section15PiecesT2_1572T2cPass

/-!
# Lemma 15.75 (T2c) in the setting of (T2)

In the setting of (T2), with the reading `τ` of the calculus at `ẽ` in that at `e` inverse to the transport ((T2b),
(T2e)), the transport along the string keeps the numbers, `λ e` going to `λ ẽ`; it keeps the lifted maps `1 ⊗ f^♮` of
the maps `f` of `𝔉₀`, carrying their cut by `e` to their cut by `ẽ`; it keeps the passages of the lifts, `τ` carrying the
passage `c_{U,V}` cut by `ẽ` to the passage cut by `e`; and it keeps the numbered summands `𝔭_i` of the lift of `𝔄`.

* `t2c_printed_of_setting`: **(T2c)** in the setting of (T2).

Paper: Lemma 15.75 (T2c); the proof, (iii), (iv), (vi) and *the numbered summands are kept*.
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
local notation "BA" => gradeZeroAlgBundle M xfer roots conj keep positive d hpc

variable {Cs : (Fp).Coords} {k : ℕ} (R : Cs.FrameResolution k)

/-- **(T2c)** in the setting of (T2) (Lemma 15.75), with the reading `τ` of the calculus at `ẽ` in that at `e` inverse
to the transport: the transport keeps the numbers, the lifted maps `1 ⊗ f^♮` of the maps `f` of `𝔉₀`, the passages of
the lifts and the numbered summands `𝔭_i` of the lift of `𝔄`. -/
theorem t2c_printed_of_setting (O : OuterOpening (shoreFamily M)) (L : List (Cs.X pieceSort × (Fin k → ℂ)))
    {k₀ e f : Fin k → ℂ} (h : T2Setting M xfer roots conj keep positive d lxfer hpc hper R O L k₀ e f)
    (hτ : ∃ τ : CalcReading (cutLiftCalc M xfer roots conj keep positive d lxfer hpc hper R e)
      (cutLiftCalc M xfer roots conj keep positive d lxfer hpc hper R f),
      InvTransport M xfer roots conj keep positive d lxfer hpc hper R (L.map Prod.fst) e f τ.τ) :
    (∀ (B : Obj) (z : Fin k → ℂ) (c : ℂ),
      InNumberedC M xfer roots conj keep positive d lxfer (partCFamily M xfer roots conj keep positive d hpc) R O z →
      regAlgProd (frobRegAlg R) z e = c • e →
      tpString M xfer roots conj keep positive d lxfer hpc R B B (L.map Prod.fst) e f
          (liftLeft M xfer roots conj keep positive d lxfer hpc R B z) =
        c • liftLeft M xfer roots conj keep positive d lxfer hpc R B f) ∧
    (∀ (B B' : Obj) {f₀ : Matrix B'.X.Xo B.X.Xo ℂ} (fl : Matrix B'.L B.L ℂ), F0Map B.X B'.X f₀ →
      IsLiftOf B.base B'.base f₀ fl →
      tpString M xfer roots conj keep positive d lxfer hpc R B B' (L.map Prod.fst) e f
          ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ fl) =
        liftLeft M xfer roots conj keep positive d lxfer hpc R B' f * ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ fl)) ∧
    (∃ τ, InvTransport M xfer roots conj keep positive d lxfer hpc hper R (L.map Prod.fst) e f τ ∧
      ∀ U V : List Obj, τ (U ++ V) (V ++ U) ((cutLiftCalc M xfer roots conj keep positive d lxfer hpc hper R f).cross U V) =
        (cutLiftCalc M xfer roots conj keep positive d lxfer hpc hper R e).cross U V) ∧
    ∀ i : Cs.X centreSortJ,
      tpString M xfer roots conj keep positive d lxfer hpc R (BA) (BA) (L.map Prod.fst) e f
          (zeroAlgSummand M xfer roots conj keep positive d lxfer hpc R i) =
        liftLeft M xfer roots conj keep positive d lxfer hpc R (BA) f *
          zeroAlgSummand M xfer roots conj keep positive d lxfer hpc R i := by
  have hch := cutChain_of_setting M xfer roots conj keep positive d lxfer hpc hper R O L h
  have heC := h.2.2.2.2.2.2.1
  have hfC := h.2.2.2.2.2.2.2.1
  have he : IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R e := ⟨heC.1.1, heC.2.2.1, heC.2.1⟩
  have hf : RegAlgCentral (frobRegAlg R) f := hfC.1.1
  refine ⟨fun B z c _ hz => tpString_liftLeft_number M xfer roots conj keep positive d lxfer hpc R B _ he hf hch hz,
    fun B B' f₀ fl hf₀ hfl => tpString_liftF0 M xfer roots conj keep positive d lxfer hpc R hf₀ fl hfl _ he hf hch,
    ?_, fun i => tpString_zeroAlgSummand M xfer roots conj keep positive d lxfer hpc R i _ he hf hch⟩
  obtain ⟨τ, hinv⟩ := hτ
  exact ⟨τ.τ, hinv, fun U V => τ.cross U V⟩

end SymPlGH.Paper.Section15Steps
