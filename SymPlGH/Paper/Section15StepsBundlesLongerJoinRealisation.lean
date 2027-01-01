module

public import SymPlGH.Paper.Section15StepsBundlesLongerJoinEncoding

/-!
# Section 15.11, Lemma 15.56 (vi): the realisation of the lift over the longer lists is `Γ^* (ρ_X ⊗ 1)`

Let `𝒩' = 𝒩 ⊗ ℛ` be a list algebra with further numbers, `X` an object of grade zero at a place of `𝒩` (at the
passages of Lemma 15.39) whose lift over `𝒩` lies on the range of an isometry `i`, and `ρ_X` the realisation of that
lift read out of the string of `X` (Lemma 15.46). The realisation of the lift over `𝒩'`, read out of the same string
by the readouts over `𝒩'`, is `ρ'_X = Γ^* (ρ_X ⊗ 1)`: with the further lists joined on every wire, the readout, the
inclusion of `X` into its string and the encoding over `𝒩'` are those over `𝒩` beside `ℛ`, and the embedding of
`X^♮ ⊗ ℛ` into the space of the lift over `𝒩'` is the regrouping.

* `beside_assemble`: the composite of the three maps beside `ℛ`, closed by the embedding;
* `realOf_longer`: **Lemma 15.56 (vi), the realisation over `𝒩'` is `Γ^* (ρ_X ⊗ 1)`**.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section Generic

variable {R : Type} [Fintype R] [DecidableEq R] {Xo H M L : Type} [Fintype Xo] [DecidableEq Xo] [Fintype H]
  [DecidableEq H] [Fintype M] [DecidableEq M] [Fintype L] [DecidableEq L]

/-- The regrouping `(X ⊗ (H ⊗ M)) ⊗ ℛ → (H ⊗ (X ⊗ M)) ⊗ ℛ` after `i ⊗ 1` is `i` read on `H ⊗ X ⊗ M`, beside `ℛ`. -/
theorem longIdx2_mul_kron (i : Matrix (Xo × (H × M)) L ℂ) :
    (1 : Matrix ((H × (Xo × M)) × R) ((H × (Xo × M)) × R) ℂ).submatrix id (longIdx2 Xo H M R) *
        (i ⊗ₖ (1 : Matrix R R ℂ)) =
      (i.submatrix (hxmEquiv Xo H M).symm id) ⊗ₖ (1 : Matrix R R ℂ) := by
  ext ⟨⟨h, x, m⟩, r⟩ ⟨l, r'⟩
  rw [Matrix.mul_apply, Finset.sum_eq_single ((longIdx2 Xo H M R).symm ((h, (x, m)), r))]
  · simp [longIdx2, hxmEquiv, Matrix.one_apply]
  · intro b _ hb
    simp only [submatrix_apply, id, Matrix.one_apply]
    split_ifs with h'
    · exact absurd (by rw [h', Equiv.symm_apply_apply] : b = (longIdx2 Xo H M R).symm ((h, (x, m)), r)) hb
    · rw [zero_mul]
  · simp

variable {T T' Wg Wg' Hx Hx' Lg : Type} [Fintype T] [DecidableEq T] [Fintype T'] [DecidableEq T'] [Fintype Wg]
  [DecidableEq Wg] [Fintype Wg'] [DecidableEq Wg'] [Fintype Hx] [DecidableEq Hx] [Fintype Hx'] [DecidableEq Hx']
  [Fintype Lg] [DecidableEq Lg]

/-- **The composite beside `ℛ`, closed by the embedding**: if `Γ (J' I' V') = ((J I V) ⊗ 1) g` and `g E = P`, with
`P (i ⊗ 1) = i₂ ⊗ 1`, then `Γ (J' I' V' (E (i ⊗ 1))) = (J I V i₂) ⊗ 1`. -/
theorem beside_assemble {Γ : Matrix (T × R) T' ℂ} {J' : Matrix T' Wg' ℂ} {I' : Matrix Wg' Hx' ℂ}
    {V' : Matrix Hx' Hx' ℂ} {J : Matrix T Wg ℂ} {I : Matrix Wg Hx ℂ} {V : Matrix Hx Hx ℂ}
    {g : Matrix (Hx × R) Hx' ℂ} {E : Matrix Hx' (Lg × R) ℂ} {Pm : Matrix (Hx × R) (Lg × R) ℂ}
    {i : Matrix Lg L ℂ} {i₂ : Matrix Hx L ℂ}
    (hJ : Γ * (J' * (I' * V')) = ((J * (I * V)) ⊗ₖ (1 : Matrix R R ℂ)) * g) (hE : g * E = Pm)
    (hP : Pm * (i ⊗ₖ (1 : Matrix R R ℂ)) = i₂ ⊗ₖ (1 : Matrix R R ℂ)) :
    Γ * (J' * I' * V' * (E * (i ⊗ₖ (1 : Matrix R R ℂ)))) = (J * I * V * i₂) ⊗ₖ (1 : Matrix R R ℂ) := by
  calc Γ * (J' * I' * V' * (E * (i ⊗ₖ (1 : Matrix R R ℂ))))
      = Γ * (J' * (I' * V')) * E * (i ⊗ₖ (1 : Matrix R R ℂ)) := by simp only [Matrix.mul_assoc]
    _ = ((J * (I * V)) ⊗ₖ (1 : Matrix R R ℂ)) * (g * E) * (i ⊗ₖ (1 : Matrix R R ℂ)) := by
        rw [hJ]; simp only [Matrix.mul_assoc]
    _ = ((J * (I * V)) ⊗ₖ (1 : Matrix R R ℂ)) * (i₂ ⊗ₖ (1 : Matrix R R ℂ)) := by
        rw [hE, Matrix.mul_assoc, hP]
    _ = _ := by rw [← mul_kronecker_mul, Matrix.mul_one]; simp only [Matrix.mul_assoc]

/-- A matrix after an isometry `Γ`, read back through `Γ^*`. -/
theorem eq_adjoint_mul_of_mul_eq {A B C' : Type} [Fintype A] [Fintype B] [DecidableEq B] {Γ : Matrix A B ℂ}
    (hΓ : Γᴴ * Γ = 1) {Y : Matrix B C' ℂ} {Z : Matrix A C' ℂ} (h : Γ * Y = Z) : Y = Γᴴ * Z := by
  rw [← h, ← Matrix.mul_assoc, hΓ, Matrix.one_mul]

end Generic

section Longer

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
  {n Pt : ℕ} (s : Fin (n + 2) → Bool) (t : Fin (Pt + 1) → Bool) {pc : (shoreFamily M).Tup s → ℂ}

/-- **Lemma 15.56 (vi), the realisation of the lift over the longer lists**: for an object `X` of grade zero at a place
of `𝒩`, at the passages of Lemma 15.39, whose lift over `𝒩` lies on the range of an isometry `i`, the realisation of
the lift over `𝒩' = 𝒩 ⊗ ℛ` read out of the string of `X` by the readouts over `𝒩'` (Lemma 15.46) is
`ρ'_X = Γ^* (ρ_X ⊗ 1)`, `ρ_X` the realisation of the lift over `𝒩` read out by the readouts over `𝒩`. -/
theorem realOf_longer (hpc : IsPlace M s pc)
    (X : GradeZeroRange M d s pc (fun T => Corner.bothSidesFP M xfer roots conj keep positive d s hpc (padded T)))
    {L : Type} [Fintype L] [DecidableEq L]
    (i : Matrix (X.Xo × (((shoreFamily M).Tup s × strType q [false]) × ((shoreFamily M).Tup s × strType q [true]))) L ℂ)
    (hi : iᴴ * i = 1)
    (hii : i * iᴴ = hostPiFull pc ((pair.rightSupport.card : ℝ) * pair.leftSupport.card * (q : ℝ)⁻¹) (X.pass [])) :
    realOf (placeReadout (N := Pt + 1 + (n + 1)) M d (CodeFamily.appendSort t s) ((shoreFamily M).appendedConst t s pc)
        (Corner.bothSidesFP (N := Pt + 1 + (n + 1)) M xfer roots conj keep positive d (CodeFamily.appendSort t s)
          (isPlace_appended M s t hpc)))
      (X := GradeZeroRange.longer M d t X (fun T => Corner.bothSidesFP (N := Pt + 1 + (n + 1)) M xfer roots conj keep
        positive d (CodeFamily.appendSort t s) (isPlace_appended M s t hpc) (padded T)))
      (longerPlaceLift M xfer roots conj keep positive d s t hpc X
        (GradeZeroRange.longer_keepsAll M xfer roots conj keep positive d s t hpc X) i hi hii) =
      longerReal M xfer roots conj keep positive d s t hpc X i hi hii := by
  have hk' := GradeZeroRange.longer_keepsAll M xfer roots conj keep positive d s t hpc X
  have H := longerHostHyps M xfer roots conj keep positive d s hpc X
  have H' := longerHostHyps M xfer roots conj keep positive d (N := Pt + 1 + n) (CodeFamily.appendSort t s)
    (isPlace_appended M s t hpc) (GradeZeroRange.longer M d t X (fun T => Corner.bothSidesFP (N := Pt + 1 + (n + 1))
      M xfer roots conj keep positive d (CodeFamily.appendSort t s) (isPlace_appended M s t hpc) (padded T)))
  have hL := realOf_eq_genSandwich M d (k := Pt + 1 + n) (CodeFamily.appendSort t s) (isPlace_appended M s t hpc)
    _ H' (longerPlaceLift M xfer roots conj keep positive d s t hpc X hk' i hi hii)
    (longLiftIso (besideEmbed M s t (longerPassN M xfer roots conj keep positive d s t hpc X)) i) rfl
    (placeReadout (N := Pt + 1 + (n + 1)) M d (CodeFamily.appendSort t s) ((shoreFamily M).appendedConst t s pc)
        (Corner.bothSidesFP (N := Pt + 1 + (n + 1)) M xfer roots conj keep positive d (CodeFamily.appendSort t s)
          (isPlace_appended M s t hpc)))
  have hS := realOf_eq_genSandwich M d s hpc X H (longerBaseLift M xfer roots conj keep positive d s hpc X i hi hii) i rfl
    (placeReadout M d s pc (Corner.bothSidesFP M xfer roots conj keep positive d s hpc))
  have rJ := joinRule_stringJ M xfer roots conj keep positive d s t hpc
    ((((pair.rightSupport.card : ℝ) * pair.leftSupport.card * (q : ℝ)⁻¹ : ℝ)) : ℂ) X.word
  have rI := joinRule_inclHXM M xfer roots conj keep positive d s t hpc X
  have rE := joinRule_encodingSandwich M xfer roots conj keep positive d s t hpc X
    ((pair.rightSupport.card : ℝ) * pair.leftSupport.card * (q : ℝ)⁻¹)
  have rAll := (rE.comp rI).comp rJ
  unfold JoinRule at rAll
  have hcl := joinProd_longEmbed (shoreFamily M) t (objRhoOf M d X.word X.incl t)ᴴ
    (longPhi (shoreFamily M) s t ((shoreKindCharts M).strCarrier [true]))
    (longOut (shoreFamily M) s t ((shoreKindCharts M).strCarrier [false]))
    (longOut (shoreFamily M) s t ((shoreKindCharts M).strCarrier [true]))
    (furtherPass_unitAcross (shoreFamily M) s t _)
    (longerPassN_unitary M xfer roots conj keep positive d s t hpc X hk').1
    (longOut_unitary (shoreFamily M) s t _).1 (longOut_unitary (shoreFamily M) s t _).1
  have hsub : (longLiftIso (besideEmbed M s t (longerPassN M xfer roots conj keep positive d s t hpc X)) i).submatrix
      (hxmEquiv X.Xo ((shoreFamily M).Tup (CodeFamily.appendSort t s) × strType q [false])
        ((shoreFamily M).Tup (CodeFamily.appendSort t s) × strType q [true])).symm id =
      (besideEmbed M s t (longerPassN M xfer roots conj keep positive d s t hpc X)).submatrix
        (hxmEquiv X.Xo ((shoreFamily M).Tup (CodeFamily.appendSort t s) × strType q [false])
          ((shoreFamily M).Tup (CodeFamily.appendSort t s) × strType q [true])).symm id *
        (i ⊗ₖ (1 : Matrix ((shoreFamily M).Tup t) ((shoreFamily M).Tup t) ℂ)) := by
    unfold longLiftIso
    ext a b
    simp only [submatrix_apply, Matrix.mul_apply, id]
  have key := beside_assemble rAll hcl (longIdx2_mul_kron i)
  have uT := longOut_unitary (shoreFamily M) s t ((shoreKindCharts M).strCarrier (realPow (wordLen X.word)))
  rw [hL]
  erw [hsub]
  unfold longerReal longerBaseReal
  rw [hS]
  exact eq_adjoint_mul_of_mul_eq uT.2 key

end Longer

end SymPlGH.Paper.Section15Steps
