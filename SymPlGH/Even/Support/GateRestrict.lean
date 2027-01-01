module

public import SymPlGH.Even.Support.CodeCube
public import SymPlGH.Core.RestrictedProbePassageUnitary
public import SymPlGH.Core.GradedRightCarryClassRead
public import SymPlGH.Core.SuccessivePassageUnitarity
public import SymPlGH.Evaluation.Ordinary.SumReorder

/-!
# Gate squares of restricted and composite codes

Section 14 (for `W`, `P = Q_(s')`, `A = A_s`: `h_(Q_(s'),W)` is the restriction of the
cable of the passage of `W` through `A_(s')`, and `c^t_(P,A_s)` that of the cable of the crossing; on each rail of
`End(A_(s'))` the square is the source cube (Q) of `W`, and on the second rail its bent form, restricted to `Q_(s')`;
for `W`, `P = D_R`, `A = A_L`: the cube of `W` restricted on `A_R` to the class range). In the form
`successiveCablePassage L R * (S ⊗ₖ 1) = (1 ⊗ₖ T) * successiveCablePassage R L` of the source cube, with the strand
`L` (colours `C`) and the passing code `R` (colours `O`):

* `gateCube_successive`: two cubes with the same strand compose along the code, the code passing as the successive
  passage of the two and the crossings composing as `successiveCablePassage S₁ S₂`;
* `gateCube_restrict`: a cube restricts to a range of the code kept by the passage and by both crossings;
* `matrixPassNatural_of_keeps`, `gateCube_oppositeCode`: the cable of the crossings restricted to a kept range, and
  the cube of the carrier with the opposite code on both rails restricted to the atoms of the code.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Even.Support

open SymPlGH.CopyPartition Matrix
open scoped Matrix Kronecker BigOperators ComplexOrder

section Sums

variable {M : Type} [AddCommMonoid M] {α β γ δ : Type} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]

/-- Reordering four nested sums: `Σ_a Σ_b Σ_c Σ_d = Σ_d Σ_c Σ_a Σ_b`. -/
theorem sum4_perm_dcab (F : α → β → γ → δ → M) :
    ∑ a, ∑ b, ∑ c, ∑ d, F a b c d = ∑ d, ∑ c, ∑ a, ∑ b, F a b c d := by
  calc
    _ = ∑ a, ∑ b, ∑ d, ∑ c, F a b c d :=
      Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ a, ∑ d, ∑ b, ∑ c, F a b c d := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ d, ∑ a, ∑ b, ∑ c, F a b c d := Finset.sum_comm
    _ = ∑ d, ∑ a, ∑ c, ∑ b, F a b c d :=
      Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm

/-- Reordering three nested sums: `Σ_a Σ_b Σ_c = Σ_b Σ_c Σ_a`. -/
theorem sum3_perm_bca (F : α → β → γ → M) : ∑ a, ∑ b, ∑ c, F a b c = ∑ b, ∑ c, ∑ a, F a b c :=
  (SymPlGH.Evaluation.Ordinary.sum3_rot fun (b : β) (c : γ) (a : α) => F a b c).symm

end Sums

section Successive

variable {X C O₁ O₂ : Type} [Fintype X] [DecidableEq X] [Fintype C] [DecidableEq C]
  [Fintype O₁] [DecidableEq O₁] [Fintype O₂] [DecidableEq O₂]

/-- **Gate squares compose along the code** (Section 14, a braid relation with every letter of a word gives the
braid relation with the ordered composite crossing): the cubes of a strand `L` with two codes `R₁`, `R₂` give the
cube of `L` with their successive passage, the crossings composing as successive passages. -/
theorem gateCube_successive (L : Matrix (X × C) (C × X) ℂ) (R₁ : Matrix (X × O₁) (O₁ × X) ℂ)
    (R₂ : Matrix (X × O₂) (O₂ × X) ℂ) (S₁ T₁ : Matrix (C × O₁) (O₁ × C) ℂ) (S₂ T₂ : Matrix (C × O₂) (O₂ × C) ℂ)
    (h₁ : successiveCablePassage L R₁ * (S₁ ⊗ₖ (1 : Matrix X X ℂ)) =
      ((1 : Matrix X X ℂ) ⊗ₖ T₁) * successiveCablePassage R₁ L)
    (h₂ : successiveCablePassage L R₂ * (S₂ ⊗ₖ (1 : Matrix X X ℂ)) =
      ((1 : Matrix X X ℂ) ⊗ₖ T₂) * successiveCablePassage R₂ L) :
    successiveCablePassage L (successiveCablePassage R₁ R₂) *
        (successiveCablePassage S₁ S₂ ⊗ₖ (1 : Matrix X X ℂ)) =
      ((1 : Matrix X X ℂ) ⊗ₖ successiveCablePassage T₁ T₂) *
        successiveCablePassage (successiveCablePassage R₁ R₂) L := by
  have b₁ := (cube_iff_blocks L R₁ S₁ T₁).mp h₁
  have b₂ := (cube_iff_blocks L R₂ S₂ T₂).mp h₂
  apply (cube_iff_blocks L (successiveCablePassage R₁ R₂) (successiveCablePassage S₁ S₂)
    (successiveCablePassage T₁ T₂)).mpr
  rintro b ⟨z₁, z₂⟩ ⟨y₁, y₂⟩ x
  have cross (M : Matrix (C × O₁) (O₁ × C) ℂ) (N : Matrix (C × O₂) (O₂ × C) ℂ) (f : C) (c₁ : O₁) (c₂ : O₂)
      (y₁ : O₁) (y₂ : O₂) (x : C) :
      successiveCablePassage M N (f, (c₁, c₂)) ((y₁, y₂), x) = ∑ f' : C, M (f, c₁) (y₁, f') * N (f', c₂) (y₂, x) := by
    simp only [successiveCablePassage, passageBlock, Matrix.mul_apply]
  have blockR (z₁ c₁ : O₁) (z₂ c₂ : O₂) :
      passageBlock (successiveCablePassage R₁ R₂) (z₁, z₂) (c₁, c₂) =
        passageBlock R₁ z₁ c₁ * passageBlock R₂ z₂ c₂ := rfl
  have e₁ : (∑ p : C × (O₁ × O₂), successiveCablePassage S₁ S₂ p ((y₁, y₂), x) •
        (passageBlock L b p.1 * passageBlock (successiveCablePassage R₁ R₂) (z₁, z₂) p.2)) =
      ∑ f' : C, ∑ c₂ : O₂, S₂ (f', c₂) (y₂, x) •
        ((∑ p : C × O₁, S₁ p (y₁, f') • (passageBlock L b p.1 * passageBlock R₁ z₁ p.2)) *
          passageBlock R₂ z₂ c₂) := by
    simp only [Fintype.sum_prod_type, cross, blockR, Finset.sum_smul, Finset.smul_sum, Matrix.sum_mul,
      Matrix.smul_mul, smul_smul, Matrix.mul_assoc]
    conv_lhs => rw [sum4_perm_dcab]
    refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun _ _ => ?_
    congr 1
    ring
  have e₃ : (∑ f' : C, ∑ c₂ : O₂, S₂ (f', c₂) (y₂, x) •
        ((∑ p : O₁ × C, T₁ (b, z₁) p • (passageBlock R₁ p.1 y₁ * passageBlock L p.2 f')) *
          passageBlock R₂ z₂ c₂)) =
      ∑ p : O₁ × C, T₁ (b, z₁) p • (passageBlock R₁ p.1 y₁ *
        ∑ q : C × O₂, S₂ q (y₂, x) • (passageBlock L p.2 q.1 * passageBlock R₂ z₂ q.2)) := by
    simp only [Fintype.sum_prod_type, Finset.smul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.smul_mul,
      Matrix.mul_smul, smul_smul, Matrix.mul_assoc]
    conv_lhs => rw [SymPlGH.Evaluation.Ordinary.sum_perm4]
    refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun _ _ => ?_
    congr 1
    ring
  have e₅ : (∑ p : O₁ × C, T₁ (b, z₁) p • (passageBlock R₁ p.1 y₁ *
        ∑ q : O₂ × C, T₂ (p.2, z₂) q • (passageBlock R₂ q.1 y₂ * passageBlock L q.2 x))) =
      ∑ p : (O₁ × O₂) × C, successiveCablePassage T₁ T₂ (b, (z₁, z₂)) p •
        (passageBlock (successiveCablePassage R₁ R₂) p.1 (y₁, y₂) * passageBlock L p.2 x) := by
    simp only [Fintype.sum_prod_type, cross, blockR, Finset.sum_smul, Finset.smul_sum, Matrix.mul_sum,
      Matrix.mul_smul, smul_smul, Matrix.mul_assoc]
    refine Finset.sum_congr rfl fun _ _ => ?_
    conv_lhs => rw [sum3_perm_bca]
  calc
    _ = _ := e₁
    _ = ∑ f' : C, ∑ c₂ : O₂, S₂ (f', c₂) (y₂, x) •
          ((∑ p : O₁ × C, T₁ (b, z₁) p • (passageBlock R₁ p.1 y₁ * passageBlock L p.2 f')) *
            passageBlock R₂ z₂ c₂) := by
      simp only [b₁ b z₁ y₁]
    _ = _ := e₃
    _ = ∑ p : O₁ × C, T₁ (b, z₁) p • (passageBlock R₁ p.1 y₁ *
          ∑ q : O₂ × C, T₂ (p.2, z₂) q • (passageBlock R₂ q.1 y₂ * passageBlock L q.2 x)) := by
      simp only [b₂ _ z₂ y₂ x]
    _ = _ := e₅

end Successive

section Restrict

variable {X C O Z : Type} [Fintype X] [DecidableEq X] [Fintype C] [DecidableEq C] [Fintype O] [DecidableEq O]
  [Fintype Z] [DecidableEq Z]

/-- **A gate square restricts to a kept range of the code** (Section 14, restriction to `Q_(s')` and to the class
range): if the passage `R` of the code and the two crossings `S`, `T` restrict along an isometry `B` of the colours of
the code to `h`, `S'`, `T'`, the cube of `R` gives the cube of `h`. -/
theorem gateCube_restrict (L : Matrix (X × C) (C × X) ℂ) (R : Matrix (X × O) (O × X) ℂ)
    (S T : Matrix (C × O) (O × C) ℂ) (h : Matrix (X × Z) (Z × X) ℂ) (S' T' : Matrix (C × Z) (Z × C) ℂ)
    (B : Matrix O Z ℂ) (iso : Bᴴ * B = 1)
    (hR : MatrixPassNatural h R B) (hS : MatrixPassNatural S' S B) (hT : MatrixPassNatural T' T B)
    (cube : successiveCablePassage L R * (S ⊗ₖ (1 : Matrix X X ℂ)) =
      ((1 : Matrix X X ℂ) ⊗ₖ T) * successiveCablePassage R L) :
    successiveCablePassage L h * (S' ⊗ₖ (1 : Matrix X X ℂ)) =
      ((1 : Matrix X X ℂ) ⊗ₖ T') * successiveCablePassage h L := by
  have left : MatrixPassNatural (successiveCablePassage L h) (successiveCablePassage L R)
      ((1 : Matrix C C ℂ) ⊗ₖ B) :=
    MatrixPassNatural.kronecker (MatrixPassNatural.one L) hR
  have right : MatrixPassNatural (successiveCablePassage h L) (successiveCablePassage R L)
      (B ⊗ₖ (1 : Matrix C C ℂ)) :=
    MatrixPassNatural.kronecker hR (MatrixPassNatural.one L)
  unfold MatrixPassNatural at left right hS hT
  have eIso : ((1 : Matrix X X ℂ) ⊗ₖ ((1 : Matrix C C ℂ) ⊗ₖ B))ᴴ * ((1 : Matrix X X ℂ) ⊗ₖ ((1 : Matrix C C ℂ) ⊗ₖ B)) =
      1 := by
    simp only [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
      Matrix.mul_one, iso, Matrix.one_kronecker_one]
  have s1 : (((1 : Matrix C C ℂ) ⊗ₖ B) ⊗ₖ (1 : Matrix X X ℂ)) * (S' ⊗ₖ (1 : Matrix X X ℂ)) =
      (S ⊗ₖ (1 : Matrix X X ℂ)) * ((B ⊗ₖ (1 : Matrix C C ℂ)) ⊗ₖ (1 : Matrix X X ℂ)) := by
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, hS]
  have t1 : ((1 : Matrix X X ℂ) ⊗ₖ T) * ((1 : Matrix X X ℂ) ⊗ₖ (B ⊗ₖ (1 : Matrix C C ℂ))) =
      ((1 : Matrix X X ℂ) ⊗ₖ ((1 : Matrix C C ℂ) ⊗ₖ B)) * ((1 : Matrix X X ℂ) ⊗ₖ T') := by
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, hT]
  have key : ((1 : Matrix X X ℂ) ⊗ₖ ((1 : Matrix C C ℂ) ⊗ₖ B)) *
        (successiveCablePassage L h * (S' ⊗ₖ (1 : Matrix X X ℂ))) =
      ((1 : Matrix X X ℂ) ⊗ₖ ((1 : Matrix C C ℂ) ⊗ₖ B)) *
        (((1 : Matrix X X ℂ) ⊗ₖ T') * successiveCablePassage h L) := by
    calc
      _ = (((1 : Matrix X X ℂ) ⊗ₖ ((1 : Matrix C C ℂ) ⊗ₖ B)) * successiveCablePassage L h) *
            (S' ⊗ₖ (1 : Matrix X X ℂ)) := by rw [Matrix.mul_assoc]
      _ = (successiveCablePassage L R * (((1 : Matrix C C ℂ) ⊗ₖ B) ⊗ₖ (1 : Matrix X X ℂ))) *
            (S' ⊗ₖ (1 : Matrix X X ℂ)) := by rw [left]
      _ = successiveCablePassage L R * ((S ⊗ₖ (1 : Matrix X X ℂ)) *
            ((B ⊗ₖ (1 : Matrix C C ℂ)) ⊗ₖ (1 : Matrix X X ℂ))) := by rw [Matrix.mul_assoc, s1]
      _ = (successiveCablePassage L R * (S ⊗ₖ (1 : Matrix X X ℂ))) *
            ((B ⊗ₖ (1 : Matrix C C ℂ)) ⊗ₖ (1 : Matrix X X ℂ)) := by rw [Matrix.mul_assoc]
      _ = ((1 : Matrix X X ℂ) ⊗ₖ T) * (successiveCablePassage R L *
            ((B ⊗ₖ (1 : Matrix C C ℂ)) ⊗ₖ (1 : Matrix X X ℂ))) := by rw [cube, Matrix.mul_assoc]
      _ = ((1 : Matrix X X ℂ) ⊗ₖ T) * (((1 : Matrix X X ℂ) ⊗ₖ (B ⊗ₖ (1 : Matrix C C ℂ))) *
            successiveCablePassage h L) := by rw [right]
      _ = (((1 : Matrix X X ℂ) ⊗ₖ ((1 : Matrix C C ℂ) ⊗ₖ B)) * ((1 : Matrix X X ℂ) ⊗ₖ T')) *
            successiveCablePassage h L := by rw [← Matrix.mul_assoc, t1]
      _ = _ := by rw [Matrix.mul_assoc]
  have cancel := congrArg (fun M => ((1 : Matrix X X ℂ) ⊗ₖ ((1 : Matrix C C ℂ) ⊗ₖ B))ᴴ * M) key
  simpa only [← Matrix.mul_assoc, eIso, Matrix.one_mul] using cancel

/-- **A kept range gives the restricted passage of the code** (Section 13): if the blocks of the inverse `Uᴴ`
of a unitary crossing keep the range of an isometry `B`, the code read on `B` passes the strand by
`(restrictProbePassage B Uᴴ)ᴴ`, the restriction of `U`. -/
theorem matrixPassNatural_of_keeps (U : Matrix (C × O) (O × C) ℂ) (uCoiso : U * Uᴴ = 1)
    (B : Matrix O Z ℂ) (iso : Bᴴ * B = 1)
    (keeps : ∀ a b (v : Z → ℂ), ∃ w : Z → ℂ, passageBlock Uᴴ a b *ᵥ (B *ᵥ v) = B *ᵥ w) :
    MatrixPassNatural (restrictProbePassage B Uᴴ)ᴴ U B := by
  have slide := restrictProbePassage_block_slide B iso Uᴴ keeps
  have carrier := (matrixCarrierNaturality_iff_block (restrictProbePassage B Uᴴ) Uᴴ B).mpr slide
  have unitary := restrictProbePassage_unitary B iso Uᴴ (by rw [Matrix.conjTranspose_conjTranspose]; exact uCoiso)
    keeps
  have back : MatrixPassNatural U (restrictProbePassage B Uᴴ)ᴴ Bᴴ := by
    unfold MatrixPassNatural
    have e := congrArg Matrix.conjTranspose carrier
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
      Matrix.conjTranspose_conjTranspose] at e
    exact e.symm
  have forward := MatrixPassNatural.adjoint back uCoiso
    (by rw [Matrix.conjTranspose_conjTranspose]; exact unitary.2)
  simpa only [Matrix.conjTranspose_conjTranspose] using forward

end Restrict

section Opposite

variable {X C O Z : Type} [Fintype X] [DecidableEq X] [Fintype C] [DecidableEq C] [Fintype O] [DecidableEq O]
  [Fintype Z] [DecidableEq Z]

/-- **The opposite code passes a carrier through the strand** (Section 14, the case `W`, `P = Q_(s')`,
`A = A_s`): if the passage `h` of the code is the restriction to the atoms `B` of the cable of the passage `R` of the
other strand on both rails, and the blocks of the inverse cables of the crossings keep the atoms, the source cube
`Sa → Sb` of the carrier gives the gate square of the strand `L` and the code, with the restricted cables of the
crossings as `c^a`, `c^b`. -/
theorem gateCube_oppositeCode (L : Matrix (X × C) (C × X) ℂ) (R : Matrix (X × O) (O × X) ℂ)
    (Sa Sb : Matrix (C × O) (O × C) ℂ)
    (cube : successiveCablePassage L R * (Sa ⊗ₖ (1 : Matrix X X ℂ)) =
      ((1 : Matrix X X ℂ) ⊗ₖ Sb) * successiveCablePassage R L)
    (aIso : Saᴴ * Sa = 1) (aCoiso : Sa * Saᴴ = 1) (bIso : Sbᴴ * Sb = 1) (bCoiso : Sb * Sbᴴ = 1)
    (B : Matrix (O × O) Z ℂ) (iso : Bᴴ * B = 1) (h : Matrix (X × Z) (Z × X) ℂ)
    (hR : MatrixPassNatural h (successiveCablePassage R R) B)
    (keepsA : ∀ a b (v : Z → ℂ), ∃ w : Z → ℂ,
      passageBlock (successiveCablePassage Sa Sa)ᴴ a b *ᵥ (B *ᵥ v) = B *ᵥ w)
    (keepsB : ∀ a b (v : Z → ℂ), ∃ w : Z → ℂ,
      passageBlock (successiveCablePassage Sb Sb)ᴴ a b *ᵥ (B *ᵥ v) = B *ᵥ w) :
    successiveCablePassage L h * ((restrictProbePassage B (successiveCablePassage Sa Sa)ᴴ)ᴴ ⊗ₖ
        (1 : Matrix X X ℂ)) =
      ((1 : Matrix X X ℂ) ⊗ₖ (restrictProbePassage B (successiveCablePassage Sb Sb)ᴴ)ᴴ) *
        successiveCablePassage h L := by
  have double := gateCube_successive L R R Sa Sb Sa Sb cube cube
  have ua := successiveCablePassage_unitary Sa Sa aIso aCoiso aIso aCoiso
  have ub := successiveCablePassage_unitary Sb Sb bIso bCoiso bIso bCoiso
  exact gateCube_restrict L (successiveCablePassage R R) (successiveCablePassage Sa Sa)
    (successiveCablePassage Sb Sb) h _ _ B iso hR
    (matrixPassNatural_of_keeps _ ua.2 B iso keepsA) (matrixPassNatural_of_keeps _ ub.2 B iso keepsB)
    double

end Opposite

end SymPlGH.Even.Support
