module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellCodeSymmRead
public import SymPlGH.Evaluation.Odd.Record.Opened.OpenedMembers

@[expose] public section

attribute [local simp] Function.swap

/-!
# The symmetry of the crossings of two new codes from their cut opened cables (Section 15)

Lemma 15.16 (`c_(Y,X) c_(X,Y) = 1` on the ranges), Lemma 15.17 (the crossing
of a new code through another is the restriction to the realisation of the second of the passage of the first through
the physical word).

The crossing of a new code through another is the compression of the passage of its opened word through the opened
word of the other (`crossW_eq`), and the range of the first may be cut at the input (`newCross_eq_cut`). So the
crossing of the second through the first after the crossing of the first through the second is the compression of the
two cut opened cables, with the projections of the codes between them. When the two crossings are isometries, a
compression to the projections of the codes that fixes them is the identity on them (`mul_mul_proj_of_compress`), and
the two crossings are adjoint on the codes (`newCross_symm_of_cut`).
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd
  SymPlGH.Evaluation.Odd.Codes SymPlGH.Evaluation.Odd.Structure
open scoped Kronecker ComplexOrder

section Contract

variable {n : Type} [Fintype n] [DecidableEq n]

/-- **An isometry fixing a projection under compression fixes it**: `Q X Q = Q` and `Xᴴ X = 1` give `X Q = Q`. -/
theorem mul_proj_of_compress {X Q : Matrix n n ℂ} (hX : Xᴴ * X = 1) (hQ : Qᴴ = Q) (hQQ : Q * Q = Q)
    (h : Q * X * Q = Q) : X * Q = Q := by
  have h' : Q * Xᴴ * Q = Q := by
    have := congrArg Matrix.conjTranspose h
    simpa only [Matrix.conjTranspose_mul, hQ, Matrix.mul_assoc] using this
  have hz : (X * Q - Q)ᴴ * (X * Q - Q) = 0 := by
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, hQ, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub]
    have e1 : Q * Xᴴ * (X * Q) = Q := by rw [Matrix.mul_assoc, ← Matrix.mul_assoc Xᴴ, hX, Matrix.one_mul, hQQ]
    have e2 : Q * Xᴴ * Q = Q := h'
    have e3 : Q * (X * Q) = Q := by rw [← Matrix.mul_assoc, h]
    rw [e1, e2, e3, hQQ]
    simp
  exact sub_eq_zero.mp (Matrix.conjTranspose_mul_self_eq_zero.mp hz)

/-- **Two isometries fixing a projection under compression with a projection between them**: `Q₁ A Q₂ B Q₁ = Q₁`
with `A`, `B` isometries gives `A B Q₁ = Q₁`. -/
theorem mul_mul_proj_of_compress {m : Type} [Fintype m] [DecidableEq m] {A : Matrix n m ℂ} {B : Matrix m n ℂ}
    {Q₁ : Matrix n n ℂ} {Q₂ : Matrix m m ℂ} (hA : Aᴴ * A = 1) (hB : Bᴴ * B = 1) (hQ₁ : Q₁ᴴ = Q₁)
    (hQ₁₁ : Q₁ * Q₁ = Q₁) (hQ₂ : Q₂ᴴ = Q₂) (hQ₂₂ : Q₂ * Q₂ = Q₂) (h : Q₁ * A * Q₂ * B * Q₁ = Q₁) :
    A * B * Q₁ = Q₁ := by
  have hA' : ∀ X : Matrix m n ℂ, Aᴴ * (A * X) = X := fun X => by rw [← Matrix.mul_assoc, hA, Matrix.one_mul]
  have hB' : ∀ X : Matrix n n ℂ, Bᴴ * (B * X) = X := fun X => by rw [← Matrix.mul_assoc, hB, Matrix.one_mul]
  have hQ₂' : ∀ X : Matrix m n ℂ, Q₂ * (Q₂ * X) = Q₂ * X := fun X => by rw [← Matrix.mul_assoc, hQ₂₂]
  have h' : Q₁ * (A * (Q₂ * (B * Q₁))) = Q₁ := by simpa only [Matrix.mul_assoc] using h
  have h'' : Q₁ * (Bᴴ * (Q₂ * (Aᴴ * Q₁))) = Q₁ := by
    have e := congrArg Matrix.conjTranspose h'
    simpa only [Matrix.conjTranspose_mul, hQ₁, hQ₂, Matrix.mul_assoc] using e
  have hsum : ((Q₁ * A * Q₂)ᴴ - Q₂ * B * Q₁)ᴴ * ((Q₁ * A * Q₂)ᴴ - Q₂ * B * Q₁) +
      ((1 - Q₂) * B * Q₁)ᴴ * ((1 - Q₂) * B * Q₁) + (Q₁ * A * (1 - Q₂)) * (Q₁ * A * (1 - Q₂))ᴴ +
      (Q₁ * (1 - A * Aᴴ)) * (Q₁ * (1 - A * Aᴴ))ᴴ = 0 := by
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_sub, Matrix.conjTranspose_conjTranspose, hQ₁, hQ₂,
      Matrix.mul_sub, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc, hA', hB', hQ₂', h', h'']
    rw [hQ₁₁]
    abel
  have n1 := (Matrix.posSemidef_conjTranspose_mul_self ((Q₁ * A * Q₂)ᴴ - Q₂ * B * Q₁)).trace_nonneg
  have n2 := (Matrix.posSemidef_conjTranspose_mul_self ((1 - Q₂) * B * Q₁)).trace_nonneg
  have n3 := (Matrix.posSemidef_self_mul_conjTranspose (Q₁ * A * (1 - Q₂))).trace_nonneg
  have n4 := (Matrix.posSemidef_self_mul_conjTranspose (Q₁ * (1 - A * Aᴴ))).trace_nonneg
  have tz := congrArg Matrix.trace hsum
  rw [Matrix.trace_add, Matrix.trace_add, Matrix.trace_add, Matrix.trace_zero] at tz
  have a1 := (add_eq_zero_iff_of_nonneg (add_nonneg (add_nonneg n1 n2) n3) n4).1 tz
  have a2 := (add_eq_zero_iff_of_nonneg (add_nonneg n1 n2) n3).1 a1.1
  have z2 := ((add_eq_zero_iff_of_nonneg n1 n2).1 a2.1).2
  have hW0 := Matrix.trace_conjTranspose_mul_self_eq_zero_iff.1 z2
  have hQB : Q₂ * (B * Q₁) = B * Q₁ := by
    rw [Matrix.sub_mul, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc] at hW0
    exact (sub_eq_zero.1 hW0).symm
  have hX : (A * B)ᴴ * (A * B) = 1 := by
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Aᴴ, hA, Matrix.one_mul, hB]
  refine mul_proj_of_compress hX hQ₁ hQ₁₁ ?_
  calc Q₁ * (A * B) * Q₁ = Q₁ * (A * (B * Q₁)) := by simp only [Matrix.mul_assoc]
    _ = Q₁ * (A * (Q₂ * (B * Q₁))) := by rw [hQB]
    _ = Q₁ := h'

end Contract

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair}

/-- The range of a new code is idempotent. -/
theorem OpenedCode.E_idem (O : OpenedCode S) : O.emb * O.embᴴ * (O.emb * O.embᴴ) = O.emb * O.embᴴ := by
  rw [← Matrix.mul_assoc, O.E_emb]

/-- **The crossing of a new code through another, cut by the range of the first at the input**: the compression of
the cut opened cable. -/
theorem newCross_eq_cut (Os Ot : OpenedCode S) :
    newCross Os Ot = (Ot.emb ⊗ₖ Os.emb)ᴴ * Os.cutCable Ot.word * (Os.emb ⊗ₖ Ot.emb) := by
  rw [← crossW_eq]
  unfold OpenedCode.cutCable
  have e : (Os.emb * Os.embᴴ) ⊗ₖ (1 : Matrix (openedIdx S Ot.word) (openedIdx S Ot.word) ℂ) * (Os.emb ⊗ₖ Ot.emb) =
      Os.emb ⊗ₖ Ot.emb := by
    rw [← Matrix.mul_kronecker_mul, Os.E_emb, Matrix.one_mul]
  rw [Matrix.mul_assoc _ (Os.openedCable Ot.word * _), Matrix.mul_assoc (Os.openedCable Ot.word), e]
  simp only [Matrix.mul_assoc]
  rfl

/-- The isometry of a code carries its projection to the projection read on its range. -/
theorem OpenedCode.emb_P (O : OpenedCode S) : O.emb * O.code.P = O.emb * O.code.P * O.embᴴ * O.emb := by
  rw [Matrix.mul_assoc _ O.embᴴ, O.embIso, Matrix.mul_one]

/-- The projection of a code read on its range is Hermitian. -/
theorem OpenedCode.projRange_herm (O : OpenedCode S) :
    (O.emb * O.code.P * O.embᴴ)ᴴ = O.emb * O.code.P * O.embᴴ := by
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, O.code.adj,
    Matrix.mul_assoc]

/-- The projection of a code compressed from its reading on the range. -/
theorem OpenedCode.compress_P (O : OpenedCode S) : O.embᴴ * (O.emb * O.code.P * O.embᴴ) * O.emb = O.code.P := by
  rw [Matrix.mul_assoc, Matrix.mul_assoc, O.embIso, Matrix.mul_one, ← Matrix.mul_assoc, O.embIso, Matrix.one_mul]

/-- **(Section 15) for two new codes from their cut opened cables**: when the passages of each code through the opened
word of the other keep the range of the other, and the two cut opened cables one after the other, with the
projections of the two codes read on their ranges at the input, between them and at the output, fix those
projections, the crossing of the second through the first is the adjoint of the crossing of the first through the
second on the codes. -/
theorem newCross_symm_of_cut (Os Ot : OpenedCode S)
    (hst : ∀ b b' : Os.code.H, passageBlock (Os.cable Ot.word) b b' * (Ot.emb * Ot.embᴴ) =
      (Ot.emb * Ot.embᴴ) * passageBlock (Os.cable Ot.word) b b')
    (hts : ∀ b b' : Ot.code.H, passageBlock (Ot.cable Os.word) b b' * (Os.emb * Os.embᴴ) =
      (Os.emb * Os.embᴴ) * passageBlock (Ot.cable Os.word) b b')
    (hcut : ((Ot.emb * Ot.code.P * Ot.embᴴ) ⊗ₖ (Os.emb * Os.code.P * Os.embᴴ)) * Os.cutCable Ot.word *
        ((Os.emb * Os.code.P * Os.embᴴ) ⊗ₖ (Ot.emb * Ot.code.P * Ot.embᴴ)) * Ot.cutCable Os.word *
        ((Ot.emb * Ot.code.P * Ot.embᴴ) ⊗ₖ (Os.emb * Os.code.P * Os.embᴴ)) =
      (Ot.emb * Ot.code.P * Ot.embᴴ) ⊗ₖ (Os.emb * Os.code.P * Os.embᴴ)) :
    newCross Ot Os * (Ot.code.P ⊗ₖ Os.code.P) = (newCross Os Ot)ᴴ * (Ot.code.P ⊗ₖ Os.code.P) := by
  have iso : ∀ (O₁ O₂ : OpenedCode S), (∀ b b' : O₁.code.H, passageBlock (O₁.cable O₂.word) b b' *
      (O₂.emb * O₂.embᴴ) = (O₂.emb * O₂.embᴴ) * passageBlock (O₁.cable O₂.word) b b') →
      (newCross O₁ O₂)ᴴ * newCross O₁ O₂ = 1 := by
    intro O₁ O₂ hk
    have hkX := (matrixCarrierNaturality_iff_block (O₁.cable O₂.word) (O₁.cable O₂.word) (O₂.emb * O₂.embᴴ)).mpr hk
    exact ((O₁.cable_laws O₂.word).restrictCarrier O₂.emb O₂.embIso hkX).iso
  have proj : ∀ (O₁ O₂ : OpenedCode S), (O₁.code.P ⊗ₖ O₂.code.P)ᴴ = O₁.code.P ⊗ₖ O₂.code.P ∧
      (O₁.code.P ⊗ₖ O₂.code.P) * (O₁.code.P ⊗ₖ O₂.code.P) = O₁.code.P ⊗ₖ O₂.code.P := fun O₁ O₂ =>
    ⟨by rw [Matrix.conjTranspose_kronecker, O₁.code.adj, O₂.code.adj],
      by rw [← Matrix.mul_kronecker_mul, O₁.code.idem, O₂.code.idem]⟩
  have cmpr : ∀ (O₁ O₂ : OpenedCode S), (O₁.emb ⊗ₖ O₂.emb)ᴴ *
      ((O₁.emb * O₁.code.P * O₁.embᴴ) ⊗ₖ (O₂.emb * O₂.code.P * O₂.embᴴ)) * (O₁.emb ⊗ₖ O₂.emb) =
        O₁.code.P ⊗ₖ O₂.code.P := fun O₁ O₂ => by
    rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, O₁.compress_P,
      O₂.compress_P]
  have lift : ∀ (O₁ O₂ : OpenedCode S), (O₁.emb ⊗ₖ O₂.emb) * (O₁.code.P ⊗ₖ O₂.code.P) =
      ((O₁.emb * O₁.code.P * O₁.embᴴ) ⊗ₖ (O₂.emb * O₂.code.P * O₂.embᴴ)) * (O₁.emb ⊗ₖ O₂.emb) := fun O₁ O₂ => by
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, ← O₁.emb_P, ← O₂.emb_P]
  have lift' : ∀ (O₁ O₂ : OpenedCode S), (O₁.code.P ⊗ₖ O₂.code.P) * (O₁.emb ⊗ₖ O₂.emb)ᴴ =
      (O₁.emb ⊗ₖ O₂.emb)ᴴ * ((O₁.emb * O₁.code.P * O₁.embᴴ) ⊗ₖ (O₂.emb * O₂.code.P * O₂.embᴴ)) := fun O₁ O₂ => by
    have h := congrArg Matrix.conjTranspose (lift O₁ O₂)
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, (proj O₁ O₂).1, Matrix.conjTranspose_kronecker
      (O₁.emb * O₁.code.P * O₁.embᴴ), O₁.projRange_herm, O₂.projRange_herm] at h
    exact h
  have mid : (Os.emb ⊗ₖ Ot.emb) * (Os.code.P ⊗ₖ Ot.code.P) * (Os.emb ⊗ₖ Ot.emb)ᴴ =
      (Os.emb * Os.code.P * Os.embᴴ) ⊗ₖ (Ot.emb * Ot.code.P * Ot.embᴴ) := by
    rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
  have hcmp : (Ot.code.P ⊗ₖ Os.code.P) * newCross Os Ot * (Os.code.P ⊗ₖ Ot.code.P) * newCross Ot Os *
      (Ot.code.P ⊗ₖ Os.code.P) = Ot.code.P ⊗ₖ Os.code.P := by
    rw [newCross_eq_cut Os Ot, newCross_eq_cut Ot Os]
    calc (Ot.code.P ⊗ₖ Os.code.P) * ((Ot.emb ⊗ₖ Os.emb)ᴴ * Os.cutCable Ot.word * (Os.emb ⊗ₖ Ot.emb)) *
          (Os.code.P ⊗ₖ Ot.code.P) * ((Os.emb ⊗ₖ Ot.emb)ᴴ * Ot.cutCable Os.word * (Ot.emb ⊗ₖ Os.emb)) *
          (Ot.code.P ⊗ₖ Os.code.P)
        = ((Ot.code.P ⊗ₖ Os.code.P) * (Ot.emb ⊗ₖ Os.emb)ᴴ) * Os.cutCable Ot.word *
            ((Os.emb ⊗ₖ Ot.emb) * (Os.code.P ⊗ₖ Ot.code.P) * (Os.emb ⊗ₖ Ot.emb)ᴴ) * Ot.cutCable Os.word *
            ((Ot.emb ⊗ₖ Os.emb) * (Ot.code.P ⊗ₖ Os.code.P)) := by simp only [Matrix.mul_assoc]
      _ = (Ot.emb ⊗ₖ Os.emb)ᴴ * (((Ot.emb * Ot.code.P * Ot.embᴴ) ⊗ₖ (Os.emb * Os.code.P * Os.embᴴ)) *
            Os.cutCable Ot.word * ((Os.emb * Os.code.P * Os.embᴴ) ⊗ₖ (Ot.emb * Ot.code.P * Ot.embᴴ)) *
            Ot.cutCable Os.word * ((Ot.emb * Ot.code.P * Ot.embᴴ) ⊗ₖ (Os.emb * Os.code.P * Os.embᴴ))) *
            (Ot.emb ⊗ₖ Os.emb) := by
          rw [lift' Ot Os, mid, lift Ot Os]; simp only [Matrix.mul_assoc]
      _ = Ot.code.P ⊗ₖ Os.code.P := by rw [hcut, cmpr]
  have hmul := mul_mul_proj_of_compress (iso Os Ot hst) (iso Ot Os hts) (proj Ot Os).1 (proj Ot Os).2
    (proj Os Ot).1 (proj Os Ot).2 hcmp
  exact newCross_symm_of_mul Os Ot hst hmul

end SymPlGH.Evaluation.Odd.Record
