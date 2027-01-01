module

public import SymPlGH.Paper.Section15Lemma1575AssemblyDefsE

/-!
# Lemma 15.75 (T2e): the chart of a string on the product of the algebras of its letters

For a string `T = Y₁ ⋯ Y_N` of pieces and the product `𝖠_T = 𝖠₁ ⊗_𝒩 ⋯ ⊗_𝒩 𝖠_N` of the algebras of its cut letters
(`stringDomain`):

* `ReadingLawsPhys`: the chart `ch_T` is multiplicative on `𝖠_T`, carries its unit to the identity `(L_e ⊗ 1) T` of
  `eT`, respects adjoints, keeps the inner products (normalised by the unit: `‖one‖² tr(K*K′) = tr((L_e ⊗ 1) T) ⟨v, w⟩`), is injective on `𝖠_T`, and its image of
  `𝖠_T` is the set of the operators on `eT` commuting with the right action;
* `readingLawsPhys_of_inputs`: these laws from the laws of the chart on the whole word (products, unit, adjoints,
  image), the vanishing of the chart on the other parts of the lift of `𝖠₀ ⋯ 𝖠₀`, the closure of `𝖠_T` under the
  product and the adjoint, and the inner products on `𝖠_T`.

Paper: Lemma 15.75 (T2e) and its proof, *the algebra of a string*, *the map `ch_T` keeps inner products*, *it is onto*.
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
local notation "B₀" => chartSlices M xfer roots conj keep positive d hpc

variable {Cs : (Fp).Coords} {k : ℕ} (R : Cs.FrameResolution k)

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
local notation "chT" => pieceStringChart M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "dom" => stringDomain M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "mulT" => fun (n : ℕ) (μ : Matrix (Z₀).L ((Z₀).L × (Z₀).L) ℂ) =>
  liftChartProduct (frobRegAlg R) (wordNumPass M xfer roots conj keep positive d lxfer hpc R n)
    (stringMul M xfer roots conj keep positive d hpc μ n)

set_option quotPrecheck false in
set_option hygiene false in
local notation "starT" => fun (n : ℕ) => liftChartStar (frobRegAlg R) (wordNumPass M xfer roots conj keep positive d lxfer hpc R n)

set_option quotPrecheck false in
set_option hygiene false in
local notation "idT" => fun (e : Fin k → ℂ) (ys : List (Cs.X pieceSort)) =>
  (leftMulR (frobRegAlg R) e ⊗ₖ (1 : Matrix ((DWn) ys.length) ((DWn) ys.length) ℂ)) *
    pieceString M xfer roots conj keep positive d lxfer hpc R ys

/-- **The chart of a string on the product of the algebras of its cut letters** (Lemma 15.75 (T2e)), for pairs of
numbered summands for the letters, the product `μ` of `𝖠₀`, the adjoint coefficients `Sw` of the word and the unit
`one` of `𝖣 = 𝖠₁ ⊗_𝒩 ⋯ ⊗_𝒩 𝖠_N`:
* `μ` is the product of `𝖠₀` on the slices, and `𝖣` is closed under the product of the word (formed with the passages
  of the factors through one another), with the unit `one`, and under adjoints;
* the chart `ch_T` is multiplicative on `𝖣`, carries `one` to the identity `(L_e ⊗ 1) T` of `eT`, respects adjoints,
  keeps the inner products (normalised by the unit: `‖one‖² tr(K*K′) = tr((L_e ⊗ 1) T) ⟨v, w⟩`), is injective on `𝖣`, and its image of `𝖣` is the set of the
  operators of `eT` commuting with the right action of `𝒩`. -/
def ReadingLawsPhys (e : Fin k → ℂ) (ys : List (Cs.X pieceSort))
    (pairs : Fin ys.length → Cs.X centreSortJ × Cs.X centreSortJ) (μ : Matrix (Z₀).L ((Z₀).L × (Z₀).L) ℂ)
    (Sw : Matrix (wordL M xfer roots conj keep positive d hpc (zw ys.length))
      (wordL M xfer roots conj keep positive d hpc (zw ys.length)) ℂ)
    (one : LL k (zw ys.length) → ℂ) : Prop :=
  (∀ t l, B₀ t * B₀ l = ∑ j, μ j (t, l) • B₀ j) ∧
  (∀ v ∈ dom e ys.length pairs, ∀ w ∈ dom e ys.length pairs,
    (mulT) ys.length μ v w ∈ dom e ys.length pairs ∧ chT e ys ((mulT) ys.length μ v w) = chT e ys v * chT e ys w) ∧
  (one ∈ dom e ys.length pairs ∧ chT e ys one = (idT) e ys) ∧
  (∀ v ∈ dom e ys.length pairs,
    (starT) ys.length Sw v ∈ dom e ys.length pairs ∧ chT e ys ((starT) ys.length Sw v) = (chT e ys v)ᴴ) ∧
  (star one ⬝ᵥ one ≠ 0 ∧ ∀ v ∈ dom e ys.length pairs, ∀ w ∈ dom e ys.length pairs,
    (star one ⬝ᵥ one) * Matrix.trace ((chT e ys v)ᴴ * chT e ys w) = Matrix.trace ((idT) e ys) * (star v ⬝ᵥ w)) ∧
  Set.InjOn (chT e ys) (dom e ys.length pairs) ∧
  (∀ X : Matrix (Fin k × (DWn) ys.length) (Fin k × (DWn) ys.length) ℂ,
    (∃ v ∈ dom e ys.length pairs, chT e ys v = X) ↔
    ((idT) e ys * X = X ∧ X * (idT) e ys = X ∧
      ∀ z, X * numRightString M xfer roots conj keep positive d lxfer hpc R ys.length z =
        numRightString M xfer roots conj keep positive d lxfer hpc R ys.length z * X))

omit [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] in
/-- A chart that keeps the inner products up to a nonzero factor on a space of vectors is injective there. -/
theorem injOn_of_trace_inner {V T : Type} [Fintype V] [Fintype T] (f : (V → ℂ) → Matrix T T ℂ) (D : Set (V → ℂ))
    (c : ℂ) (hc : c ≠ 0) (h : ∀ v ∈ D, ∀ w ∈ D, Matrix.trace ((f v)ᴴ * f w) = c * (star v ⬝ᵥ w)) :
    Set.InjOn f D := by
  intro v hv w hw hvw
  have h1 := h v hv v hv
  have h2 := h v hv w hw
  have h3 := h w hw v hv
  have h4 := h w hw w hw
  rw [hvw] at h1 h2 h3
  have hz : c * (star (v - w) ⬝ᵥ (v - w)) = 0 := by
    have e : star (v - w) ⬝ᵥ (v - w) = star v ⬝ᵥ v - star v ⬝ᵥ w - (star w ⬝ᵥ v - star w ⬝ᵥ w) := by
      rw [star_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub]
    rw [e, mul_sub, mul_sub, mul_sub, ← h1, ← h2, ← h3, ← h4]
    ring
  have h0 : star (v - w) ⬝ᵥ (v - w) = 0 := (mul_eq_zero.mp hz).resolve_left hc
  exact sub_eq_zero.mp (dotProduct_star_self_eq_zero.mp h0)

/-- **The chart of a string on `𝖠₁ ⊗_𝒩 ⋯ ⊗_𝒩 𝖠_N`** (Lemma 15.75 (T2e); its proof, *the algebra of a string*,
*the map `ch_T` keeps inner products*, *it is onto*): from the laws of the chart on the whole lift of the word
`𝖠₀ ⋯ 𝖠₀` (products, the unit `u` of `𝖠₀` on every letter, adjoints, its image the operators of `eT` commuting with the
right action), the vanishing of the chart on the other parts of the lift (`ch_T ∘ P = ch_T` for the projection `P`
onto `𝖣`), the closure of `𝖣` under the product and the adjoint, and the inner products on `𝖣`, the chart has the
laws `ReadingLawsPhys` on `𝖣`, with the unit `P (1 ⊗ u ⊗ ⋯ ⊗ u)`. -/
theorem readingLawsPhys_of_inputs (e : Fin k → ℂ) (ys : List (Cs.X pieceSort))
    (pairs : Fin ys.length → Cs.X centreSortJ × Cs.X centreSortJ) (μ : Matrix (Z₀).L ((Z₀).L × (Z₀).L) ℂ)
    (Sw : Matrix (wordL M xfer roots conj keep positive d hpc (zw ys.length))
      (wordL M xfer roots conj keep positive d hpc (zw ys.length)) ℂ) (u : (Z₀).L → ℂ)
    (hB : ∀ t l, B₀ t * B₀ l = ∑ j, μ j (t, l) • B₀ j)
    (hmul : ∀ v v' : LL k (zw ys.length) → ℂ, chT e ys v * chT e ys v' = chT e ys ((mulT) ys.length μ v v'))
    (hunit : chT e ys (chartPure (frobRegAlg R).unit (stringUnitVec M xfer roots conj keep positive d hpc u ys.length)) =
      (idT) e ys)
    (hstar : ∀ a : LL k (zw ys.length) → ℂ, (chT e ys a)ᴴ = chT e ys ((starT) ys.length Sw a))
    (hrange : ∀ X : Matrix (Fin k × (DWn) ys.length) (Fin k × (DWn) ys.length) ℂ,
      (∃ v, chT e ys v = X) ↔
      ((idT) e ys * X = X ∧ X * (idT) e ys = X ∧
        ∀ z, X * numRightString M xfer roots conj keep positive d lxfer hpc R ys.length z =
          numRightString M xfer roots conj keep positive d lxfer hpc R ys.length z * X))
    (hfac : ∀ v : LL k (zw ys.length) → ℂ,
      chT e ys (stringDomainProj M xfer roots conj keep positive d lxfer hpc R e ys.length pairs *ᵥ v) = chT e ys v)
    (hmulD : ∀ v ∈ dom e ys.length pairs, ∀ w ∈ dom e ys.length pairs, (mulT) ys.length μ v w ∈ dom e ys.length pairs)
    (hstarD : ∀ v ∈ dom e ys.length pairs, (starT) ys.length Sw v ∈ dom e ys.length pairs)
    (htr : Matrix.trace ((idT) e ys) ≠ 0)
    (hone : star (stringDomainProj M xfer roots conj keep positive d lxfer hpc R e ys.length pairs *ᵥ
        chartPure (frobRegAlg R).unit (stringUnitVec M xfer roots conj keep positive d hpc u ys.length)) ⬝ᵥ
      (stringDomainProj M xfer roots conj keep positive d lxfer hpc R e ys.length pairs *ᵥ
        chartPure (frobRegAlg R).unit (stringUnitVec M xfer roots conj keep positive d hpc u ys.length)) ≠ 0)
    (hip : ∀ v ∈ dom e ys.length pairs, ∀ w ∈ dom e ys.length pairs,
      (star (stringDomainProj M xfer roots conj keep positive d lxfer hpc R e ys.length pairs *ᵥ
          chartPure (frobRegAlg R).unit (stringUnitVec M xfer roots conj keep positive d hpc u ys.length)) ⬝ᵥ
        (stringDomainProj M xfer roots conj keep positive d lxfer hpc R e ys.length pairs *ᵥ
          chartPure (frobRegAlg R).unit (stringUnitVec M xfer roots conj keep positive d hpc u ys.length))) *
        Matrix.trace ((chT e ys v)ᴴ * chT e ys w) = Matrix.trace ((idT) e ys) * (star v ⬝ᵥ w)) :
    ReadingLawsPhys M xfer roots conj keep positive d lxfer hpc R e ys pairs μ Sw
      (stringDomainProj M xfer roots conj keep positive d lxfer hpc R e ys.length pairs *ᵥ
        chartPure (frobRegAlg R).unit (stringUnitVec M xfer roots conj keep positive d hpc u ys.length)) := by
  have hmemP : ∀ x : LL k (zw ys.length) → ℂ,
      stringDomainProj M xfer roots conj keep positive d lxfer hpc R e ys.length pairs *ᵥ x ∈ dom e ys.length pairs :=
    fun x => ⟨x, rfl⟩
  have hipc : ∀ v ∈ dom e ys.length pairs, ∀ w ∈ dom e ys.length pairs,
      Matrix.trace ((chT e ys v)ᴴ * chT e ys w) =
        (Matrix.trace ((idT) e ys) / (star (stringDomainProj M xfer roots conj keep positive d lxfer hpc R e ys.length pairs *ᵥ
          chartPure (frobRegAlg R).unit (stringUnitVec M xfer roots conj keep positive d hpc u ys.length)) ⬝ᵥ
        (stringDomainProj M xfer roots conj keep positive d lxfer hpc R e ys.length pairs *ᵥ
          chartPure (frobRegAlg R).unit (stringUnitVec M xfer roots conj keep positive d hpc u ys.length)))) *
          (star v ⬝ᵥ w) := fun v hv w hw => by
    rw [div_mul_eq_mul_div, eq_div_iff hone, mul_comm, hip v hv w hw]
  refine ⟨hB, fun v hv w hw => ⟨hmulD v hv w hw, (hmul v w).symm⟩, ⟨hmemP _, by rw [hfac, hunit]⟩,
    fun v hv => ⟨hstarD v hv, (hstar v).symm⟩, ⟨hone, hip⟩, injOn_of_trace_inner _ _ _ (div_ne_zero htr hone) hipc, fun X => ?_⟩
  rw [← hrange X]
  constructor
  · rintro ⟨v, -, hv⟩
    exact ⟨v, hv⟩
  · rintro ⟨v, hv⟩
    exact ⟨_, hmemP v, by rw [hfac, hv]⟩

/-- **`𝖠_T` is closed under the product and the adjoint of the word** (Lemma 15.75, *the algebra of a string*): when
the projection `P` onto `𝖠_T` is the multiplication by a central self-adjoint element of the word algebra
(`P(a) b = P(a b)` and `P(a)^† = P(a^†)`), its range is closed under the product and the adjoint. -/
theorem stringDomain_closed_of_central (e : Fin k → ℂ) (n : ℕ)
    (pairs : Fin n → Cs.X centreSortJ × Cs.X centreSortJ) (μ : Matrix (Z₀).L ((Z₀).L × (Z₀).L) ℂ)
    (Sw : Matrix (wordL M xfer roots conj keep positive d hpc (zw n)) (wordL M xfer roots conj keep positive d hpc (zw n)) ℂ)
    (hPmul : ∀ a b : LL k (zw n) → ℂ,
      (mulT) n μ (stringDomainProj M xfer roots conj keep positive d lxfer hpc R e n pairs *ᵥ a) b =
        stringDomainProj M xfer roots conj keep positive d lxfer hpc R e n pairs *ᵥ (mulT) n μ a b)
    (hPstar : ∀ a : LL k (zw n) → ℂ,
      (starT) n Sw (stringDomainProj M xfer roots conj keep positive d lxfer hpc R e n pairs *ᵥ a) =
        stringDomainProj M xfer roots conj keep positive d lxfer hpc R e n pairs *ᵥ (starT) n Sw a) :
    (∀ v ∈ dom e n pairs, ∀ w ∈ dom e n pairs, (mulT) n μ v w ∈ dom e n pairs) ∧
      ∀ v ∈ dom e n pairs, (starT) n Sw v ∈ dom e n pairs := by
  refine ⟨?_, ?_⟩
  · rintro _ ⟨a, rfl⟩ w -
    exact ⟨(mulT) n μ a w, (hPmul a w).symm⟩
  · rintro _ ⟨a, rfl⟩
    exact ⟨(starT) n Sw a, (hPstar a).symm⟩

end SymPlGH.Paper.Section15Steps
