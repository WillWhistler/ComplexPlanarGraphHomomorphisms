module

public import SymPlGH.Evaluation.Odd.Fine.LiftComposite
public import SymPlGH.Evaluation.Odd.Record.RecordChainTensor

/-!
# The square of a cable carried back from the frame of a lift (Section 15)

Lemma 15.17 (in the proof, transporting back through the two free presentations gives the identity
over `A`), Lemma 13.25 (the tensor rule: the second branch carried past the first word by its passage).

Let `G` be the realization of the passage of a strand through a word `W`, on the coordinates `K × (W × X)` and
`K × (X × W)`, `X` the coordinates of the word of the strand, `c` the unitary passage of the reference through the
word of the strand and `R₁` a map of `K × X` absorbed by `G` beside `W`. The square of the frame

`G (R₁ c^* ⊗ 1_W) (1_X ⊗ J) = (J ⊗ 1_X) G (R₁ c^* ⊗ 1_W)`

gives the square `G ((c ⊗ 1)^* (1 ⊗ J) (c ⊗ 1)) = (J ⊗ 1_X) G` of the map `J` tensored on the left through the passage
`c` and tensored on the right with the identity, in any coordinates of the two words (`cable_square_of_frame`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Fine

open Matrix
open scoped Kronecker

variable {K X W : Type} [Fintype K] [DecidableEq K] [Fintype X] [DecidableEq X] [Fintype W] [DecidableEq W]

/-- A map tensored on the right with the identity of a word is the Kronecker product, reassociated. -/
theorem openWhiskerRight_eq_kron_assoc (J : Matrix (K × W) (K × W) ℂ) :
    openWhiskerRight X J =
      (J ⊗ₖ (1 : Matrix X X ℂ)).submatrix (Equiv.prodAssoc K W X).symm (Equiv.prodAssoc K W X).symm := by
  ext ⟨k, w, x⟩ ⟨k', w', x'⟩
  simp [openWhiskerRight, Matrix.kroneckerMap_apply, Matrix.one_apply]

/-- A map beside a carrier is the Kronecker product with the identity. -/
theorem onSecondC_eq_one_kron {P Q : Type} (g : Matrix P Q ℂ) :
    onSecondC X g = (1 : Matrix X X ℂ) ⊗ₖ g := by
  ext ⟨x, p⟩ ⟨x', q⟩
  simp only [onSecondC, Matrix.of_apply, Matrix.kroneckerMap_apply, Matrix.one_apply]
  split_ifs <;> simp

/-- **The adjoint of the passage beside a word is the cable of the adjoint beside the word.** -/
theorem cableBesideW_conjTranspose (c : Matrix (X × K) (K × X) ℂ) :
    cableBesideW (W := W) cᴴ = (passFirstC c W)ᴴ := by
  ext ⟨k, x, w⟩ ⟨x', k', w'⟩
  simp only [cableBesideW, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Matrix.conjTranspose_apply,
    passFirstC, Matrix.of_apply, Matrix.one_apply, star_mul', apply_ite (star : ℂ → ℂ), star_one, star_zero]
  by_cases h : w = w'
  · subst h; simp
  · simp [h, Ne.symm h]

/-- Placing the cable `B` beside `W` is a reindexing of a Kronecker product. -/
theorem cableBesideW_eq_submatrix {P Q : Type} (B : Matrix (P × X) (X × Q) ℂ) :
    cableBesideW (W := W) B =
      (B ⊗ₖ (1 : Matrix W W ℂ)).submatrix (Equiv.prodAssoc P X W).symm (Equiv.prodAssoc X Q W).symm :=
  rfl

/-- **The cable beside a word of a composite with a map of the first coordinates** is the composite of that map
tensored with the identity of the word and the cable. -/
theorem cableBesideW_mul_left (R₁ : Matrix (K × X) (K × X) ℂ) {Q : Type} (B : Matrix (K × X) (X × Q) ℂ) :
    cableBesideW (W := W) (R₁ * B) = openWhiskerRight W R₁ * cableBesideW (W := W) B := by
  have hR : openWhiskerRight W R₁ =
      (R₁ ⊗ₖ (1 : Matrix W W ℂ)).submatrix (Equiv.prodAssoc K X W).symm (Equiv.prodAssoc K X W).symm := by
    ext ⟨k, x, w⟩ ⟨k', x', w'⟩
    simp [openWhiskerRight, Matrix.kroneckerMap_apply, Matrix.one_apply]
  rw [hR, cableBesideW_eq_submatrix, cableBesideW_eq_submatrix, Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul,
    Matrix.one_mul]

variable {S T : Type} [Fintype S] [DecidableEq S] [Fintype T] [DecidableEq T]

/-- **The square of a cable carried back from the frame of a lift** (Section 15): when a matrix `C` is the
realization `G` of the passage of a strand through a word `W` in some coordinates, absorbs `R₁` beside `W`, and
`G (R₁ c^* ⊗ 1_W)` is natural for `J`, with `c` unitary, then `C` carries the map `J` tensored on the left through the
passage `c` to `J` tensored on the right with the identity, in those coordinates. -/
theorem cable_square_of_frame (eS : S ≃ K × (X × W)) (eT : T ≃ K × (W × X)) {C : Matrix T S ℂ}
    {Q : Matrix S S ℂ} {P : Matrix T T ℂ} {G : Matrix (K × (W × X)) (K × (X × W)) ℂ}
    {R₁ : Matrix (K × X) (K × X) ℂ} {c : Matrix (X × K) (K × X) ℂ} {J : Matrix (K × W) (K × W) ℂ}
    (hC : C = G.submatrix eT eS) (hCR : C * (openWhiskerRight W R₁).submatrix eS eS = C) (hc : cᴴ * c = 1)
    (hQ : Q = (openWhiskerLeft c J).submatrix eS eS) (hP : P = (openWhiskerRight X J).submatrix eT eT)
    (hsq : G.submatrix (Equiv.prodAssoc K W X) id * cableBesideW (W := W) (R₁ * cᴴ) * ((1 : Matrix X X ℂ) ⊗ₖ J) =
      (J ⊗ₖ (1 : Matrix X X ℂ)) * (G.submatrix (Equiv.prodAssoc K W X) id * cableBesideW (W := W) (R₁ * cᴴ))) :
    C * Q = P * C := by
  have hrow : ∀ {A A' B B' : Type} [Fintype B] (e : A → A') (M : Matrix A' B ℂ) (N : Matrix B B' ℂ),
      M.submatrix e id * N = (M * N).submatrix e id := by
    intro A A' B B' _ e M N
    ext i j
    simp only [Matrix.mul_apply, Matrix.submatrix_apply, id]
  have hinj : ∀ A B : Matrix (K × (W × X)) (K × (X × W)) ℂ, A.submatrix eT eS = B.submatrix eT eS → A = B := by
    intro A B h
    have h' := congrArg (fun M => M.submatrix eT.symm eS.symm) h
    simpa only [Matrix.submatrix_submatrix, Equiv.self_comp_symm, Matrix.submatrix_id_id] using h'
  have hGR : G * openWhiskerRight W R₁ = G := by
    refine hinj _ _ ?_
    have h := hCR
    rw [hC, Matrix.submatrix_mul_equiv] at h
    exact h
  set G' := G.submatrix (Equiv.prodAssoc K W X) id with hG'
  have hGG : G = G'.submatrix (Equiv.prodAssoc K W X).symm id := by
    rw [hG', Matrix.submatrix_submatrix]
    simp only [Equiv.self_comp_symm, Function.comp_id, Matrix.submatrix_id_id]
  have hG'R : G' * openWhiskerRight W R₁ = G' := by
    rw [hG', hrow, hGR]
  have hPi : (passFirstC c W)ᴴ * passFirstC c W = 1 := by
    have hk : passFirstC c W = (c ⊗ₖ (1 : Matrix W W ℂ)).submatrix (Equiv.prodAssoc X K W).symm
        (Equiv.prodAssoc K X W).symm := by
      ext ⟨x, k, w⟩ ⟨k', x', w'⟩
      simp [passFirstC, Matrix.kroneckerMap_apply, Matrix.one_apply]
    rw [hk, Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv, Matrix.conjTranspose_kronecker,
      Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul, hc, Matrix.one_mul, Matrix.one_kronecker_one,
      Matrix.submatrix_one_equiv]
  rw [cableBesideW_mul_left, cableBesideW_conjTranspose, ← Matrix.mul_assoc G', hG'R] at hsq
  have key' : G' * openWhiskerLeft c J = (J ⊗ₖ (1 : Matrix X X ℂ)) * G' := by
    rw [openWhiskerLeft, onSecondC_eq_one_kron, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hsq, Matrix.mul_assoc,
      Matrix.mul_assoc, hPi, Matrix.mul_one]
  have key : G * openWhiskerLeft c J = openWhiskerRight X J * G := by
    rw [hGG, hrow, key', openWhiskerRight_eq_kron_assoc, Matrix.submatrix_mul_equiv]
  rw [hC, hQ, hP, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, key]

end SymPlGH.Evaluation.Odd.Fine
