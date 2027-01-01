module

public import SymPlGH.Evaluation.Odd.Structure.ChargedPassage
public import SymPlGH.Problem.Masked.MaskedAnchorCap
public import SymPlGH.Evaluation.Odd.Structure.SupportPairCharts
public import SymPlGH.Problem.Masked.MaskedHadamardSourceTransport

/-!
# The corner of the masked passage (Section 44)

With `M^R_(JJ') := U Q_(JJ') U^*` the blocks of `O_R` on `V` and `Z_0` the sum of the
`|v^λ_(J_0 J_0)⟩⟨v^λ_(J_0 J_0)|`, `M^R_(JJ') Z_0 = [J = J'] Z_0`: `O_R` passes `U Y` by the literal exchange; on the
charged wire the point-point coefficient is the mask of `J_*` in opposite coordinates, which for the first
construction is `U 1_S U^*` in original coordinates, and the input field is transparent (Lemma 15.16).

In the coordinates of the charged carrier (before the source) the blocks of the charged passage
`P` of `O_R` are `Q_{JJ'}`. With `J_0` the reference class and `1_S` the diagonal mask:

* `SForm.Q_anchor` / `chargedPassage_point_block`: the point–point block is the mask,
  `P_{J_0 J_0} = 1_S` (rank `|S| = m`);
* `chargedPassage_block_mul_mask`: `P_{J J'} 1_S = [J = J'] 1_S` (the literal exchange on the masked
  space `Y`);
* after the transport by any unitary `U` (the normalized source), `U P_{JJ'} U^*` and `Z_0 = U 1_S U^*`
  satisfy the same identities, and `Z_0` fixes `U w` for every `w` supported on `S` (the seed lies
  in the corner) — `transported_corner`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Evaluation.Odd.Structure.SForm

open Matrix
open scoped Matrix BigOperators ComplexConjugate

variable {Λ ρ 𝒥 σ : Type} [Fintype Λ] [Fintype ρ] [Fintype 𝒥] [Fintype σ]
  [DecidableEq Λ] [DecidableEq ρ] [DecidableEq 𝒥] [DecidableEq σ]
  {H : Matrix (Λ × ρ) (𝒥 × σ) ℂ} {F : SForm H} {J₀ : 𝒥}

/-- **The point–point block is the anchor mask**: `Q_{J₀J₀}` is the diagonal projection onto the
coordinates of the class `J₀`. -/
theorem D_anchor (g : F.Gauged J₀) :
    F.D J₀ J₀ = Matrix.diagonal fun x => if x.2 = J₀ then 1 else 0 := by
  ext x y
  simp only [D, Matrix.diagonal_apply, F.w_diag g]
  by_cases h1 : x.1 = y.1 <;> by_cases h2 : x.2 = J₀ <;> by_cases h3 : y.2 = J₀ <;>
    simp_all [Prod.ext_iff, eq_comm]

/-- At the anchor index the gauged corner matrix `Q` is the diagonal indicator of the anchor. -/
theorem Q_anchor (g : F.Gauged J₀) :
    F.Q J₀ J₀ = Matrix.diagonal fun y => if y.1 = J₀ then 1 else 0 := by
  by_cases empty : Fintype.card Λ = 0
  · have : IsEmpty σ := Fintype.card_eq_zero_iff.mp (g.squareA ▸ empty)
    ext ⟨A, s⟩
    exact isEmptyElim s
  have hΛ : (Fintype.card Λ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr empty
  ext ⟨A, s⟩ ⟨A', s'⟩
  have col := congrFun (congrFun (g.colA J₀) s) s'
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] at col
  simp only [Q, D_anchor g, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Matrix.mul_diagonal,
    Matrix.conjTranspose_apply, Fintype.sum_prod_type, G, Matrix.diagonal_apply]
  have inner : ∀ l : Λ, (∑ B : 𝒥, star (if B = A then F.A B l s else 0) * (if B = J₀ then 1 else 0) *
      (if B = A' then F.A B l s' else 0)) =
      if A = J₀ ∧ A' = J₀ then star (F.A J₀ l s) * F.A J₀ l s' else 0 := by
    intro l
    rw [Finset.sum_eq_single A]
    · by_cases hA : A = J₀ <;> by_cases hA' : A' = J₀ <;> by_cases e : A = A' <;>
        simp_all
    · intro B _ hB
      simp [hB]
    · intro h
      exact absurd (Finset.mem_univ A) h
  have inner2 : ∀ (x : Λ) (x₁ : 𝒥), (∑ x₂ : Λ, ∑ x₃ : 𝒥, star (if x₃ = A then F.A x₃ x₂ s else 0) *
      (if (x₂, x₃) = (x, x₁) then (if x₃ = J₀ then (1 : ℂ) else 0) else 0)) =
      star (if x₁ = A then F.A x₁ x s else 0) * (if x₁ = J₀ then 1 else 0) := by
    intro x x₁
    rw [← Fintype.sum_prod_type' (f := fun x₂ x₃ => star (if x₃ = A then F.A x₃ x₂ s else 0) *
      (if (x₂, x₃) = (x, x₁) then (if x₃ = J₀ then (1 : ℂ) else 0) else 0)),
      Finset.sum_eq_single (x, x₁)]
    · simp
    · intro b _ hb
      simp [hb]
    · intro h
      exact absurd (Finset.mem_univ _) h
  simp only [inner2, inner]
  by_cases hA : A = J₀ <;> by_cases hA' : A' = J₀
  · subst hA hA'
    simp only [and_self, ite_true, Prod.mk.injEq, true_and]
    rw [col]
    by_cases e : s = s' <;> simp [e, hΛ]
  all_goals
    simp_all [Prod.mk.injEq]
    try (intro h; exact absurd h.symm ‹_›)

end SymPlGH.Evaluation.Odd.Structure.SForm

namespace SymPlGH.TwoSorted.MaskedHadamardClassNumbering

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Structure
open scoped Classical Matrix

variable {I : Type} [Fintype I] [DecidableEq I] {H : Matrix I I ℂ} {S : Finset I}
  (C : MaskedHadamardClassNumbering H S)

/-- The diagonal mask `1_S` on the carrier. -/
abbrev maskDiagonal : Matrix I I ℂ := Matrix.diagonal fun a => if a ∈ S then 1 else 0

/-- **The point–point block of the charged passage is the mask** (Lemma 15.16): at the reference
class, `P_{J₀J₀} = 1_S`. -/
theorem chargedPassage_point_block (F : MaskedDoubleHadamardForm C) (hadamard : H.IsHadamard) :
    passageBlock C.chargedPassage C.referenceClass C.referenceClass = maskDiagonal (S := S) := by
  rw [MaskedDoubleHadamardForm.passageBlock_chargedPassage_eq_Q F hadamard,
    SForm.Q_anchor (MaskedDoubleHadamardForm.gaugedSForm_gauged F hadamard)]
  ext a b
  simp only [Matrix.submatrix_apply, Matrix.diagonal_apply, C.column.injective.eq_iff, C.maskClass]

/-- **The literal exchange on the masked space** (Lemma 15.16): `P_{J J'} 1_S = [J = J'] 1_S`. -/
theorem chargedPassage_block_mul_mask (F : MaskedDoubleHadamardForm C) (hadamard : H.IsHadamard)
    (J J' : Fin (Fintype.card I / S.card)) :
    passageBlock C.chargedPassage J J' * maskDiagonal (S := S) =
      if J = J' then maskDiagonal (S := S) else 0 := by
  ext a b
  rw [Matrix.mul_diagonal]
  by_cases inside : b ∈ S
  · rw [C.chargedPassage_at_mask F hadamard J' J a b inside]
    by_cases e : J = J' <;> by_cases ab : a = b <;>
      simp [e, ab, inside, Matrix.one_apply, maskDiagonal, Matrix.diagonal_apply]
  · by_cases e : J = J'
    · simp only [e, ite_true, maskDiagonal, Matrix.diagonal_apply, inside, ite_false, mul_zero]
      by_cases ab : a = b
      · subst ab; simp [inside]
      · simp [ab]
    · simp [e, inside, maskDiagonal, Matrix.diagonal_apply]

/-- **The corner after the source** (Lemma 15.16): for a unitary `U` (the normalized
source), `Z₀ := U 1_S Uᴴ` is the point–point block of the transported passage, a projection of trace
`|S|`, every transported block acts on its range by the literal exchange, and `Z₀` fixes `U w` for every
`w` supported on `S` (the seed lies in the corner). -/
theorem transported_corner (F : MaskedDoubleHadamardForm C) (hadamard : H.IsHadamard)
    (U : Matrix I I ℂ) (unitary : Uᴴ * U = 1) :
    let P := transportCodePassage U C.chargedPassage
    let Z₀ := U * maskDiagonal (S := S) * Uᴴ
    passageBlock P C.referenceClass C.referenceClass = Z₀ ∧
      Z₀ * Z₀ = Z₀ ∧ Z₀ᴴ = Z₀ ∧ Z₀.trace = S.card ∧
      (∀ J J', passageBlock P J J' * Z₀ = if J = J' then Z₀ else 0) ∧
      ∀ w : I → ℂ, (∀ a, a ∉ S → w a = 0) → Z₀ *ᵥ (U *ᵥ w) = U *ᵥ w := by
  intro P Z₀
  have block (J J') : passageBlock P J J' = U * passageBlock C.chargedPassage J J' * Uᴴ :=
    transportCodePassage_block U C.chargedPassage J J'
  have maskIdem : maskDiagonal (S := S) * maskDiagonal (S := S) = maskDiagonal (S := S) := by
    rw [Matrix.diagonal_mul_diagonal]
    congr 1
    funext a
    by_cases h : a ∈ S <;> simp [h]
  refine ⟨by rw [block, C.chargedPassage_point_block F hadamard], ?_, ?_, ?_, fun J J' => ?_, fun w out => ?_⟩
  · calc Z₀ * Z₀ = U * (maskDiagonal (S := S) * (Uᴴ * U) * maskDiagonal (S := S)) * Uᴴ := by
          simp only [Z₀, Matrix.mul_assoc]
      _ = Z₀ := by rw [unitary, Matrix.mul_one, maskIdem]
  · simp only [Z₀, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.diagonal_conjTranspose,
      Matrix.mul_assoc]
    congr 2
    ext a b
    by_cases h : a ∈ S <;> simp [Matrix.diagonal_apply, h]
  · rw [show Z₀ = U * (maskDiagonal (S := S) * Uᴴ) from Matrix.mul_assoc _ _ _, Matrix.trace_mul_comm,
      Matrix.mul_assoc, unitary, Matrix.mul_one, Matrix.trace_diagonal]
    simp [Finset.sum_ite_mem]
  · rw [block]
    calc U * passageBlock C.chargedPassage J J' * Uᴴ * Z₀ =
        U * (passageBlock C.chargedPassage J J' * maskDiagonal (S := S)) * Uᴴ := by
          simp only [Z₀, Matrix.mul_assoc]
          rw [← Matrix.mul_assoc Uᴴ U, unitary, Matrix.one_mul]
      _ = _ := by
          rw [C.chargedPassage_block_mul_mask F hadamard]
          by_cases e : J = J' <;> simp [e, Z₀, Matrix.mul_assoc]
  · have fix : maskDiagonal (S := S) *ᵥ w = w := by
      funext a
      by_cases h : a ∈ S <;> simp [Matrix.mulVec_diagonal, h, out a]
    simp only [Z₀, ← Matrix.mulVec_mulVec]
    rw [show Uᴴ *ᵥ (U *ᵥ w) = w by rw [Matrix.mulVec_mulVec, unitary, Matrix.one_mulVec], fix]

end SymPlGH.TwoSorted.MaskedHadamardClassNumbering

namespace SymPlGH.Evaluation.Odd

open Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition
open scoped Classical Matrix

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀}
  {period : ℕ}

set_option maxHeartbeats 1000000 in
/-- **The corner of the masked passage at a support pair of a cyclic datum** (Lemma 15.16): on the charged wire after
the normalized source `U`, the point–point block of `O_R` is
`Z₀ = U 1_S Uᴴ`, a projection of trace `|S|`; every block of `O_R` acts on its range by the literal
exchange; and `Z₀` fixes `U w` for every `w` supported on `S`. -/
theorem OddSupportPair.corner_of_cyclic
    (C : FramedCyclicPresentation D period)
    (pair : OddSupportPair (FramedCyclicPresentation.localPalette D period))
    (charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport) :
    let U := MaskedDoubleHadamardForm.normalizedSource (core D.presentation)
    let P_L := transportCodePassage U charts.right.chargedPassage
    let Z₀ := U * MaskedHadamardClassNumbering.maskDiagonal (S := pair.rightSupport) * Uᴴ
    passageBlock P_L charts.right.referenceClass charts.right.referenceClass = Z₀ ∧
      Z₀ * Z₀ = Z₀ ∧ Z₀ᴴ = Z₀ ∧ Z₀.trace = pair.rightSupport.card ∧
      (∀ J J', passageBlock P_L J J' * Z₀ = if J = J' then Z₀ else 0) ∧
      ∀ w : Fin q → ℂ, (∀ a, a ∉ pair.rightSupport → w a = 0) → Z₀ *ᵥ (U *ᵥ w) = U *ᵥ w := by
  intro U P_L Z₀
  obtain ⟨a, _⟩ := pair.right.rightSupport_nonempty
  have positive : 0 < q := a.pos
  have hadamard := core_isHadamard_of_cyclic C positive
  have : Nonempty (Fin q) := ⟨a⟩
  have u := normalizedHadamard_unitary (core D.presentation) hadamard
  exact charts.right.transported_corner charts.rightForm hadamard U u.1

end SymPlGH.Evaluation.Odd
