module

public import SymPlGH.Paper.Section15BundlesPartCFamily
public import SymPlGH.Paper.Section15PairsOfLoopsProduct
public import SymPlGH.Paper.Section15StepsBundlesCoarseFree

/-!
# Lemma 15.68: the action of the bundles of `J` and `J′` on the doubled wire

Lemma 15.68 ((5d) the labels act on the doubled wire), Lemma 15.61 (the chart of the doubled wire), Lemma 15.67.

An element `y` of the doubled wire `𝖢` acts on `V` by the matrix `ŷ = f^{-1/2} χ(y)`: the coordinate `e_ψ ⊗ e_φ` of
`F_R ⊗ F_L` by `Q_ψ P_φ` (`loopHat`). A pair `x ⊗ y` of the string `𝖢 𝖢` acts on the doubled wire `Vᵛ V`, the first
letter on `Vᵛ` from the right and the second on `V` from the left (`pairHatAct`). The lift `X^♮` of an object acting
in this way acts on the doubled wire: carried past the letter `Vᵛ` by `ψ : X^♮ ⊗_𝒪 H → H ⊗ X` (the passage cut at
the place, where the lift is the object itself), the object acting at the junction, and the lists read by `𝟙^*`
(`liftPairAct`). For the bundles of `J` and `J′` this is the action `υ_J` of Lemma 15.68 (`bundlePairAct`).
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

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd SymPlGH.TwoSorted
  SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Decision.Spaces
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section Hat

variable {q : ℕ} {Hc : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)} {X : SupportFinePalette Hc S T}
  {CR : MaskedHadamardClassNumbering Hc S} {CL : MaskedHadamardClassNumbering Hcᵀ T} (d : FineCodeData X CR CL)

/-- **The matrix of a fine class on `V`**: `Q_ψ` for a fine class `ψ` of columns (`F_R`), `P_φ` for a fine class `φ`
of rows (`F_L`). -/
def fineCornerOf : (b : Bool) → fineWire d b → Matrix (Fin q) (Fin q) ℂ
  | true, ψ => fineColumnCorner CL ψ
  | false, φ => fineRowCorner CR φ

/-- **The matrix `ŵ = f^{-1/2} χ(w)` of a coordinate of the doubled wire** (Lemma 15.61): `Q_ψ P_φ` for
`w = e_ψ ⊗ e_φ` of `𝖢 = F_R F_L` (`b = true`), `P_φ Q_ψ` in the other order (`b = false`). -/
def loopHat (b : Bool) (w : stringWire d (loopWord b)) : Matrix (Fin q) (Fin q) ℂ :=
  fineCornerOf d b w.1 * fineCornerOf d (!b) w.2.1

/-- **The action of a pair on the doubled wire** (Lemma 15.68): the vector `x` of an object on the string `𝖢 𝖢`
(through its inclusion), each coordinate `w₁ ⊗ w₂` acting on `Vᵛ V` by `ŵ₁` on `Vᵛ` from the right and `ŵ₂` on `V`
from the left. -/
def pairHatAct (b : Bool) {Xo : Type} [Fintype Xo] (incl : Matrix (stringWire d (pairWord b)) Xo ℂ) (x : Xo) :
    Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ :=
  Matrix.of fun o i => ∑ z, incl z x * loopHat d b (pairSplit d b z).1 i.1 o.1 *
    loopHat d b (pairSplit d b z).2 o.2 i.2

end Hat

section Lift

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  {M : pair.ShoreMatrices C finite charts} {pc : CodeFamily.Tup (shoreFamily M) bundleSort → ℂ}
  {Xo : Type} [Fintype Xo] [DecidableEq Xo]
  {cX : ∀ T : List Bool, Matrix ((CodeFamily.Tup (shoreFamily M) bundleSort × strType q (padded T)) × Xo)
    (Xo × (CodeFamily.Tup (shoreFamily M) bundleSort × strType q (padded T))) ℂ}

/-- **The lift carried past `Vᵛ` and cut at the place**: `ψ` after the identification of `X̲ ⊗ Vᵛ` with
`X^♮ ⊗_𝒪 (𝒪 ⊗ Vᵛ)`, a map `X̲ ⊗ Vᵛ → (𝒪 ⊗ Vᵛ) ⊗ X`. -/
def liftPastDual (Y : PlaceLift (M := M) (sort := bundleSort) (pc := pc) Xo cX) :
    Matrix ((CodeFamily.Tup (shoreFamily M) bundleSort × strType q [false]) × Xo) (Y.Λ.L × strType q [false]) ℂ :=
  Y.Λ.ψ * freeR (F := shoreFamily M) (strType q [false]) Y.Λ.bim.r

/-- **The action of the lift of an object on the doubled wire** (Lemma 15.68): the lift is carried past `Vᵛ` and
cut at the place (`liftPastDual`), the object acts at the junction by `a`, and the lists are read by `𝟙^*`:
`υ(l)(c ⊗ m) = Σ_{g, c', x} ψ̃((g, c'), x; l, c) a(x)(c' ⊗ m)`. -/
def liftPairAct (Y : PlaceLift (M := M) (sort := bundleSort) (pc := pc) Xo cX)
    (a : Xo → Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ) :
    Matrix (Fin q × Fin q) (Y.Λ.L × (Fin q × Fin q)) ℂ :=
  Matrix.of fun o p => ∑ g, ∑ c : Fin q, ∑ x, liftPastDual Y ((g, (c, ())), x) (p.1, (p.2.1, ())) *
    a x o (c, p.2.2)

end Lift

section Bundles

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
  {pc : (shoreFamily M).Tup bundleSort → ℂ}

/-- **The action `υ_J` of the bundle of `J` (`b = true`) or `J′` (`b = false`) on the doubled wire** (Lemma 15.68):
the action of the lift of the object of the pairs of loops by the matrices of its pairs, scaled by `c^{-1/2}`, `c` the
Gram of the product of the pairs (the factor of the normalised product of the bundle). -/
def bundlePairAct (hpc : IsPlace M bundleSort pc) (b : Bool) :
    Matrix (Fin q × Fin q) ((pairLoopsBundle M xfer roots conj keep positive d hpc b).L × (Fin q × Fin q)) ℂ :=
  (((Real.sqrt (pairLoopsScale M xfer roots conj keep positive d hpc b) : ℝ) : ℂ))⁻¹ •
    liftPairAct (pairLoopsBundle M xfer roots conj keep positive d hpc b).base
      (pairHatAct d b (pairLoopsBundle M xfer roots conj keep positive d hpc b).X.incl)

end Bundles

end SymPlGH.Paper.Section15Steps
