module

public import SymPlGH.Paper.Section15PiecesChartOnActiveRange
public import SymPlGH.Paper.Section15PiecesChartSignedReading

/-!
# Lemma 15.72(ii) at the family of Lemma 15.67(a): the chart of a cut piece on its domain

At the family of the label wires of the grades, the centre, `J` and `J′` with the coarse label wires, with one
numbering `𝒩` of the whole family adjoined, over `ℂ`: let `G` be the projection of a piece, `e ≤ sp′` a central
projection of `𝒩` in `𝒞` with `eG ≠ 0`.

* `gram_eq_of_compression`: a sesquilinear form whose quadratic form is `c` times the standard one on a subspace is
  `c` times the standard form there (polarisation).
* `cutPiece_chart_physical`: **the chart is a unitary isomorphism of algebras, respecting adjoints, from its domain
  `𝖠` onto the algebra of the cut piece**, at a pair `i`, `j` of numbered summands of the grade-zero algebra between
  which the piece lies: it takes values in the algebra of the cut piece, is injective on `𝖠` and onto,
  `tr (ch(a)^* ch(b)) = c ⟨a, b⟩` with `c > 0`, it carries the numbered product, adjoint and unit of the lift to the
  product, adjoint and unit `eG` of the operators, and `eG = Gẽ` for a central projection `ẽ`.

Paper: Lemma 15.72(i), (ii) ((15.leftright), (15.chartonto)); Lemma 15.71 ((15.chartgram)).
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

/-! ### Polarisation on a subspace -/

section Polar

variable {n : Type} [Fintype n] [DecidableEq n]

/-- **Polarisation on a subspace**: if `⟨a, Γ a⟩ = c ⟨a, a⟩` on a subspace `D`, then `⟨a, Γ b⟩ = c ⟨a, b⟩` on `D`. -/
theorem gram_eq_of_compression (Γ : Matrix n n ℂ) (D : Submodule ℂ (n → ℂ)) (c : ℂ)
    (h : ∀ a ∈ D, star a ⬝ᵥ Γ *ᵥ a = c * (star a ⬝ᵥ a)) :
    ∀ a ∈ D, ∀ b ∈ D, star a ⬝ᵥ Γ *ᵥ b = c * (star a ⬝ᵥ b) := by
  set f : (n → ℂ) → (n → ℂ) → ℂ := fun a b => star a ⬝ᵥ (Γ - c • (1 : Matrix n n ℂ)) *ᵥ b with hf
  have hq : ∀ a ∈ D, f a a = 0 := fun a ha => by
    simp only [hf, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub, dotProduct_smul,
      smul_eq_mul, h a ha, sub_self]
  have hadd : ∀ a b, f (a + b) (a + b) = f a a + f b b + f a b + f b a := fun a b => by
    simp only [hf, star_add, Matrix.mulVec_add, dotProduct_add, add_dotProduct]
    ring
  have hsm : ∀ a b, f (Complex.I • a + b) (Complex.I • a + b) =
      f a a + f b b + (-Complex.I) * f a b + Complex.I * f b a := fun a b => by
    have hI : star (Complex.I • a) = (-Complex.I) • star a := by
      rw [star_smul, Complex.star_def, Complex.conj_I]
    have h2 : ∀ (v w : n → ℂ), star v ⬝ᵥ (Γ - c • (1 : Matrix n n ℂ)) *ᵥ w = f v w := fun _ _ => rfl
    simp only [hf, star_add, hI, Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add, add_dotProduct,
      dotProduct_smul, smul_dotProduct, smul_eq_mul]
    have hII : Complex.I * Complex.I = -1 := Complex.I_mul_I
    linear_combination (-(star a ⬝ᵥ (Γ - c • (1 : Matrix n n ℂ)) *ᵥ a)) * hII
  intro a ha b hb
  have e1 := hadd a b
  have e2 := hsm a b
  rw [hq _ (D.add_mem ha hb), hq a ha, hq b hb] at e1
  rw [hq _ (D.add_mem (D.smul_mem _ ha) hb), hq a ha, hq b hb] at e2
  have hab : f b a = - f a b := by linear_combination -e1
  rw [hab] at e2
  have h0 : f a b = 0 := by
    have : (-2 * Complex.I) * f a b = 0 := by linear_combination -e2
    rcases mul_eq_zero.mp this with h | h
    · exfalso; simp [Complex.ext_iff] at h
    · exact h
  have := h0
  simp only [hf, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub, dotProduct_smul,
    smul_eq_mul, sub_eq_zero] at this
  exact this

end Polar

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


variable {Cs : (Fp).Coords} {k : ℕ} (R : Cs.FrameResolution k)

set_option quotPrecheck false in
set_option hygiene false in
local notation "NL" => numLeft M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "NR" => numRight M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "cP" => R.carrierPass (doubledCarrier M xfer roots conj keep positive d lxfer hpc)

set_option quotPrecheck false in
set_option hygiene false in
local notation "DW" => strType q [false, true]

set_option quotPrecheck false in
set_option hygiene false in
local notation "CA" => cutPieceAlgebra M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "LC" => leftCut M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "G₀" => pieceProj M xfer roots conj keep positive d lxfer hpc R x

set_option quotPrecheck false in
set_option hygiene false in
local notation "Ch" => pieceChartN M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "Z₀" => zeroAlgPairBundle M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "U₀" => bundleJointCarrier lxfer (partCFamily M xfer roots conj keep positive d hpc) (Z₀)

/-- **The chart of a cut piece is a unitary isomorphism of algebras, respecting adjoints, from its domain onto the
algebra of the cut piece** (Lemma 15.72(ii), (15.chartonto), (15.chartgram); with (i), (15.leftright)): at a central
projection `e ≤ sp′` in `𝒞` with `eG ≠ 0`, from the two closures of the piece (Step 6), the dimension `d² tr L_e` of
the domain `𝖠` and the scalar compression of the Gram of the chart to `𝖠` (Step 8), at numbered summands `i`, `j`
of the grade-zero algebra between which the piece lies. -/
theorem cutPiece_chart_physical (x : Cs.X pieceSort) {e : Fin k → ℂ}
    (hc : IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R e)
    {O : OuterOpening (shoreFamily M)}
    (hC : InNumberedC M xfer roots conj keep positive d lxfer (partCFamily M xfer roots conj keep positive d hpc) R O e)
    (i j : Cs.X centreSortJ) {sp' sp : Fin k → ℂ} {r₀ : ℂ}
    (hsp : G₀ * NR sp = G₀)
    (hL : SymPlGH.Evaluation.Odd.Codes.ptrR G₀ = r₀ • leftMulR (frobRegAlg R) sp')
    (hRw : SymPlGH.Evaluation.Odd.Codes.ptrL (cP * G₀ * (cP)ᴴ) = r₀ • leftMulR (frobRegAlg R) sp)
    (hle : regAlgProd (frobRegAlg R) e sp' = e)
    (hd : (Module.finrank ℂ (chartDomain M xfer roots conj keep positive d lxfer hpc R e i j) : ℂ) =
      r₀ ^ 2 * Matrix.trace (leftMulR (frobRegAlg R) e))
    (hs : ∃ c : ℂ, ∀ a ∈ chartDomain M xfer roots conj keep positive d lxfer hpc R e i j,
      star a ⬝ᵥ pieceChartGram₀ M xfer roots conj keep positive d lxfer hpc R x *ᵥ a = c * (star a ⬝ᵥ a))
    (ha : ∃ a ∈ chartDomain M xfer roots conj keep positive d lxfer hpc R e i j, Ch e G₀ a ≠ 0) :
    (∀ a ∈ chartDomain M xfer roots conj keep positive d lxfer hpc R e i j, Ch e G₀ a ∈ CA e G₀) ∧
    Set.InjOn (Ch e G₀) (chartDomain M xfer roots conj keep positive d lxfer hpc R e i j) ∧
    (∀ T ∈ CA e G₀, ∃ a ∈ chartDomain M xfer roots conj keep positive d lxfer hpc R e i j, Ch e G₀ a = T) ∧
    (∃ c : ℂ, 0 < c ∧ ∀ a ∈ chartDomain M xfer roots conj keep positive d lxfer hpc R e i j,
      ∀ b ∈ chartDomain M xfer roots conj keep positive d lxfer hpc R e i j,
        ((Ch e G₀ a)ᴴ * Ch e G₀ b).trace = c * (star a ⬝ᵥ b)) ∧
    (∃ (μ : Matrix (Z₀).L ((Z₀).L × (Z₀).L) ℂ) (S : Matrix (Z₀).L (Z₀).L ℂ) (u : (Z₀).L → ℂ),
      (∀ a b, Ch e G₀ a * Ch e G₀ b = Ch e G₀ (liftChartProduct (frobRegAlg R) (frobRefPass R (U₀)) μ a b)) ∧
      (∀ a, (Ch e G₀ a)ᴴ = Ch e G₀ (liftChartStar (frobRegAlg R) (frobRefPass R (U₀)) S a)) ∧
      Ch e G₀ (chartPure (frobRegAlg R).unit u) = LC e G₀) ∧
    ∃ r, IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R r ∧
      rightCut M xfer roots conj keep positive d lxfer hpc R r G₀ = LC e G₀ := by
  have he := chart_cut_agree M xfer roots conj keep positive d lxfer hpc R hC
  obtain ⟨hval, hi, hon, hcut⟩ := pieceChartN_bijOn_of_active M xfer roots conj keep positive d lxfer hpc R x hc hC
    i j hsp hL hRw hle hd hs ha
  obtain ⟨c, hcs⟩ := hs
  have hpol := gram_eq_of_compression _ _ c hcs
  have hgram : ∀ a ∈ chartDomain M xfer roots conj keep positive d lxfer hpc R e i j,
      ∀ b ∈ chartDomain M xfer roots conj keep positive d lxfer hpc R e i j,
        ((Ch e G₀ a)ᴴ * Ch e G₀ b).trace = c * (star a ⬝ᵥ b) := fun a ha' b hb => by
    have hg := pieceChartOn_gram M xfer roots conj keep positive d lxfer hpc R x hc he i j ⟨a, ha'⟩ ⟨b, hb⟩
    rw [hpol a ha' b hb] at hg
    exact hg
  have hpos : 0 < c := by
    obtain ⟨a, ha', hne⟩ := ha
    have hg := hgram a ha' a ha'
    have hA : a ≠ 0 := fun h0 => hne (by rw [h0, map_zero])
    have ht : 0 < ((Ch e G₀ a)ᴴ * Ch e G₀ a).trace := by
      rw [← Matrix.star_vec_dotProduct_vec]
      exact dotProduct_star_self_pos_iff.mpr (fun h => hne (Matrix.vec_eq_zero_iff.mp h))
    have hsa : 0 < star a ⬝ᵥ a := dotProduct_star_self_pos_iff.mpr hA
    rw [hg] at ht
    obtain ⟨hs1, hs2⟩ := Complex.pos_iff.mp hsa
    obtain ⟨ht1, ht2⟩ := Complex.pos_iff.mp ht
    rw [Complex.mul_re] at ht1
    rw [Complex.mul_im] at ht2
    rw [← hs2] at ht1 ht2
    have h3 : c.im * (star a ⬝ᵥ a).re = 0 := by linarith
    have hci : c.im = 0 := (mul_eq_zero.mp h3).resolve_right hs1.ne'
    have h4 : 0 < c.re * (star a ⬝ᵥ a).re := by linarith
    refine Complex.pos_iff.mpr ⟨?_, hci.symm⟩
    by_contra hneg
    push_neg at hneg
    nlinarith
  obtain ⟨μ, hμ⟩ := pieceChartN_mul_printed M xfer roots conj keep positive d lxfer hpc R hc he x
  obtain ⟨S, hS⟩ := pieceChartN_star_central M xfer roots conj keep positive d lxfer hpc R hc he x
  obtain ⟨u, -, hu⟩ := pieceChartN_unit_exists M xfer roots conj keep positive d lxfer hpc R
    (leftCut_pieceProj_idem M xfer roots conj keep positive d lxfer hpc R hc x)
  exact ⟨hval, hi, hon, ⟨c, hpos, hgram⟩, ⟨μ, S, u, hμ, hS, hu⟩, hcut⟩

end SymPlGH.Paper.Section15Steps
