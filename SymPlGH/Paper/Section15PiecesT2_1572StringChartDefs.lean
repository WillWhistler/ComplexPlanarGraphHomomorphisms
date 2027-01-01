module

public import SymPlGH.Paper.Section15PiecesT2_1572String
public import SymPlGH.Paper.Section15PiecesChartPiece1572
public import SymPlGH.Evaluation.Odd.Record.FrobFusedTies

/-!
# Lemma 15.75 (T2e): the uncut action of the product of the lifts of `𝖠₀` on a string of pieces

For a string `T = Y₁ ⋯ Y_N` of pieces on `𝒩 ⊗ (Vᵛ V)^N`, the product `𝖠₀^♮ ⊗_𝒩 ⋯ ⊗_𝒩 𝖠₀^♮` of `N` lifts of
`𝖠₀ = 𝔄 ⊗ 𝔄` is realised on `𝒩 ⊗ X̲`, `X̲ = 𝖢𝖢 ⊗ ⋯ ⊗ 𝖢𝖢` the word of `N` bundles of `𝖠₀`.

* `stringCarrier n`: the string `(Vᵛ V)^n` as a carrier of the family, the doubled wires one after the other;
  `stringNumPass n`, `wordNumPass n`: the passages of `𝒩` through the string and through the word of `n` bundles.
* `stringSlices n w`: **the action of a coordinate `w` of the word on the string `(Vᵛ V)^n`**, letter by letter: the
  first coordinate `l` acts on the first doubled wire by the slice `B_l` after the rest `w′` of the word has passed it,
  `ρ(l, w′) = ∑_{w″} B_l R_{w′ w″} ⊗ ρ(w″)`.
* `wordPastZero n`: the passage of the word of `n` bundles through one bundle of `𝖠₀`, letter by letter;
  `stringMul μ n`: **the product of the word formed with the passages of its factors through one another**,
  `(l, w)(m, u) = ∑ μ(l m′) ⊗ (w′ u)` with `(m′, w′)` the passage of `w` through `m`; `stringUnitVec u n`: its unit.
* `stringChartU n`: **the uncut action of the product of the lifts on the string**, the balanced extension of the
  slices through the numbering.

Paper: Lemma 15.75 (T2e); the proof, *the algebra of a string*.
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
  {pc : (shoreFamily M).Tup bundleSort → ℂ} (hpc : IsPlace M bundleSort pc)

set_option quotPrecheck false in
set_option hygiene false in
local notation "Fp" => jointFamily lxfer (partCFamily M xfer roots conj keep positive d hpc)

set_option quotPrecheck false in
set_option hygiene false in
local notation "Z₀" => zeroAlgPairBundle M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "Wd" => fun n => wordL M xfer roots conj keep positive d hpc (zeroWord M xfer roots conj keep positive d hpc n)

/-! ### The string as a carrier, and the passages of `𝒩` -/

/-- **The string `(Vᵛ V)^n` of doubled wires as a carrier of the family**: the doubled wires one after the other. -/
def stringCarrier : (n : ℕ) → (Fp).Carrier (strType q (doubledWord n))
  | 0 => jointLegCarrier lxfer (partCFamily M xfer roots conj keep positive d hpc) []
  | n + 1 => ((doubledCarrier M xfer roots conj keep positive d lxfer hpc).tensor (stringCarrier n)).ofEquiv
      (strAppendEquiv [false, true] (doubledWord n))

variable {Cs : (Fp).Coords} {k : ℕ} (R : Cs.FrameResolution k)

/-- **The passage of `𝒩` through the string `(Vᵛ V)^n`.** -/
abbrev stringNumPass (n : ℕ) : RefPassage (Fin k) (strType q (doubledWord n)) ℂ :=
  frobRefPass R (stringCarrier M xfer roots conj keep positive d lxfer hpc n)

/-- **The passage of `𝒩` through the word of `n` bundles of `𝖠₀`.** -/
abbrev wordNumPass (n : ℕ) : RefPassage (Fin k) ((Wd) n) ℂ :=
  frobRefPass R (liftWordCarrier M xfer roots conj keep positive d lxfer hpc
    (zeroWord M xfer roots conj keep positive d hpc n))

/-! ### The action of the word on the string -/

/-- **The action of a coordinate of the word of `n` bundles of `𝖠₀` on the string `(Vᵛ V)^n`** (Lemma 15.75, *the
algebra of a string*): `ρ(l, w′) = ∑_{w″} B_l R_{w′ w″} ⊗ ρ(w″)`, the rest `w′` of the word passing the first doubled
wire and acting on the rest of the string, the first coordinate acting on the first doubled wire. -/
def stringSlices : (n : ℕ) → (Wd) n → Matrix (strType q (doubledWord n)) (strType q (doubledWord n)) ℂ
  | 0, _ => 1
  | n + 1, w =>
    (∑ w', (chartSlices M xfer roots conj keep positive d hpc w.1 *
        passBlockDW M xfer roots conj keep positive d hpc (zeroWord M xfer roots conj keep positive d hpc n) w.2 w') ⊗ₖ
        stringSlices n w').submatrix (strAppendEquiv [false, true] (doubledWord n))
      (strAppendEquiv [false, true] (doubledWord n))

/-- **The passage of the word of `n` bundles of `𝖠₀` through one bundle of `𝖠₀`**, letter by letter, the last letter
first: from `X̲ ⊗ 𝖢𝖢` to `𝖢𝖢 ⊗ X̲`. -/
def wordPastZero : (n : ℕ) → Matrix ((Z₀).L × (Wd) n) ((Wd) n × (Z₀).L) ℂ
  | 0 => Matrix.of fun p r => if p.1 = r.2 then 1 else 0
  | n + 1 => Matrix.of fun p r => ∑ m', bundleCross M xfer roots conj keep positive d (Z₀) (Z₀) (p.1, p.2.1) (r.1.1, m') *
      wordPastZero n (m', p.2.2) (r.1.2, r.2)

/-- **The product of the word of `n` bundles of `𝖠₀`, formed with the passages of the factors through one another**
(Lemma 15.75, *the algebra of a string*): for the product `μ` of `𝖠₀`, `(l, w)(m, u) = ∑ μ(l m′) ⊗ (w′ u)`, where
`m′ ⊗ w′` is the passage of `w` through `m`. -/
def stringMul (μ : Matrix (Z₀).L ((Z₀).L × (Z₀).L) ℂ) : (n : ℕ) → Matrix ((Wd) n) ((Wd) n × (Wd) n) ℂ
  | 0 => fun _ _ => 1
  | n + 1 => fun j p => ∑ b, ∑ m', wordPastZero M xfer roots conj keep positive d hpc n (m', b) (p.1.2, p.2.1) *
      μ j.1 (p.1.1, m') * stringMul μ n j.2 (b, p.2.2)

/-- **The unit of the word**: the unit `u` of `𝖠₀` on every letter. -/
def stringUnitVec (u : (Z₀).L → ℂ) : (n : ℕ) → (Wd) n → ℂ
  | 0, _ => 1
  | n + 1, w => u w.1 * stringUnitVec u n w.2

/-- **The uncut action of the product of the lifts of `𝖠₀` on the string `𝒩 ⊗ (Vᵛ V)^n`**: the balanced extension
of the action of the word through the numbering. -/
def stringChartU (n : ℕ) :
    (liftL M xfer roots conj keep positive d hpc k (zeroWord M xfer roots conj keep positive d hpc n) → ℂ) →ₗ[ℂ]
      Matrix (Fin k × strType q (doubledWord n)) (Fin k × strType q (doubledWord n)) ℂ :=
  liftChart (frobRegAlg R) (stringNumPass M xfer roots conj keep positive d lxfer hpc R n)
    (stringSlices M xfer roots conj keep positive d hpc n)

end SymPlGH.Paper.Section15Steps
