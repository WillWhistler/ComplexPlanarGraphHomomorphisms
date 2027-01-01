module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.MultResolution
public import SymPlGH.Algebra.Super.Basic

/-!
# The multiplicity of type Q resolved by the grading

See Lemma 17.19.

On a block of type Q the multiplicity of the corner of a tag of `A` is the bit `c`: the parity of a coordinate. The
**parity projections** of a grading (`parityProj`) are `(1 ± Γ) / 2` (`parityProj_eq`); they commute with every
matrix commuting with the grading (`parityProj_comm`), and an odd involution exchanges them (`parityProj_swap`). So
when the tags and the units are even and an odd involution commutes with the tags (left multiplication by the odd
generator), the parity projections resolve the multiplicity two (`multResolution_parity`): an even tag is cut by them
to two parts exchanged by the involution, of equal rank, which add up to its rank (`rank_mul_parityProj_add`). An
even cup carries them to their transposes (`parityProj_cup`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon

open SymPlGH.Algebra.Super
open SymPlGH.Evaluation.Ordinary SymPlGH.Decision.Spaces Word
open SymPlGH.Evaluation.Odd.Overlap.ShiftClock (algNum)
open Matrix

section Matrices

variable {α : Type} [Fintype α] [DecidableEq α] (p : α → ZMod 2)

/-- **The parity projection** of a grading onto the coordinates of the parity `k`. -/
def parityProj (k : Fin 2) : Matrix α α ℂ := diagonal fun i => if p i = (k.val : ZMod 2) then 1 else 0

/-- The indicator of a parity as a combination of signs. -/
theorem sgn_cases_fin2 (k : Fin 2) (e : ZMod 2) :
    (if e = (k.val : ZMod 2) then (1 : ℂ) else 0) = (1 / 2 : ℂ) * (1 + sgn (k.val : ZMod 2) * sgn e) := by
  fin_cases k <;> rcases zmod2_cases e with rfl | rfl <;> norm_num [sgn_zero, sgn_one]

/-- **The parity projections are `(1 ± Γ) / 2`.** -/
theorem parityProj_eq (k : Fin 2) :
    parityProj p k = (1 / 2 : ℂ) • (1 + sgn (k.val : ZMod 2) • gradingOp p) := by
  ext i j
  by_cases h : i = j
  · subst h
    simp [parityProj, gradingOp, sgn_cases_fin2]
  · simp [parityProj, gradingOp, h]

/-- The parity projections are self-adjoint. -/
theorem parityProj_herm (k : Fin 2) : (parityProj p k)ᴴ = parityProj p k := by
  ext i j
  by_cases h : i = j
  · subst h; simp only [parityProj, conjTranspose_apply, diagonal_apply_eq]; split_ifs <;> simp
  · simp [parityProj, h, Ne.symm h]

/-- The parity projections are idempotent. -/
theorem parityProj_idem (k : Fin 2) : parityProj p k * parityProj p k = parityProj p k := by
  simp only [parityProj, diagonal_mul_diagonal]
  congr 1
  funext i
  split_ifs <;> simp

/-- The cast from `Fin 2` to `ZMod 2` is injective. -/
theorem fin2_cast_inj {k k' : Fin 2} (h : (k.val : ZMod 2) = (k'.val : ZMod 2)) : k = k' := by
  fin_cases k <;> fin_cases k' <;> first | rfl | exact absurd h (by decide)

/-- Distinct parity projections are orthogonal. -/
theorem parityProj_orth (k k' : Fin 2) (h : k ≠ k') : parityProj p k * parityProj p k' = 0 := by
  simp only [parityProj, diagonal_mul_diagonal]
  ext i j
  simp only [diagonal_apply, Matrix.zero_apply]
  split_ifs with h1 h2 h3 <;> try simp
  exact absurd (fin2_cast_inj (h2.symm.trans h3)) h

/-- The parity projections sum to the identity. -/
theorem parityProj_sum : ∑ k, parityProj p k = 1 := by
  rw [Fin.sum_univ_two]
  ext i j
  by_cases h : i = j
  · subst h
    simp only [parityProj, Matrix.add_apply, diagonal_apply_eq, one_apply_eq]
    rcases zmod2_cases (p i) with e | e <;> simp [e]
  · simp [parityProj, h]

/-- **The parity projections commute with a matrix commuting with the grading.** -/
theorem parityProj_comm (M : Matrix α α ℂ) (hM : M * gradingOp p = gradingOp p * M) (k : Fin 2) :
    parityProj p k * M = M * parityProj p k := by
  rw [parityProj_eq]
  simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one,
    hM]

/-- **An odd involution exchanges the parity projections.** -/
theorem parityProj_swap (U : Matrix α α ℂ) (hU : U * U = 1) (hUΓ : U * gradingOp p = -(gradingOp p * U)) (k : Fin 2) :
    U * parityProj p k * U = parityProj p (k + 1) := by
  have hs : sgn (((k + 1 : Fin 2).val : ℕ) : ZMod 2) = -sgn (k.val : ZMod 2) := by
    fin_cases k <;> simp [sgn_zero, sgn_one]
  have h2 : U * gradingOp p * U = -gradingOp p := by
    rw [hUΓ, Matrix.neg_mul, Matrix.mul_assoc, hU, Matrix.mul_one]
  rw [parityProj_eq, parityProj_eq, hs]
  simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add, Matrix.mul_one, hU]
  rw [h2, smul_neg, neg_smul]

/-- Maps commuting with the grading preserve the parity ranges. -/
theorem range_mul_parityProj_le (T : Matrix α α ℂ) (hT : T * gradingOp p = gradingOp p * T) (k : Fin 2) :
    LinearMap.range (T * parityProj p k).mulVecLin ≤ LinearMap.range (parityProj p k).mulVecLin := by
  rintro v ⟨x, rfl⟩
  refine ⟨T *ᵥ (parityProj p k *ᵥ x), ?_⟩
  simp only [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec]
  rw [← Matrix.mul_assoc, parityProj_comm p T hT k, Matrix.mul_assoc, parityProj_idem]

/-- The two parity ranges intersect trivially. -/
theorem range_parityProj_disjoint :
    LinearMap.range (parityProj p 0).mulVecLin ⊓ LinearMap.range (parityProj p 1).mulVecLin = ⊥ := by
  rw [eq_bot_iff]
  rintro v ⟨⟨x, hx⟩, ⟨y, hy⟩⟩
  simp only [Matrix.mulVecLin_apply] at hx hy
  have h0 : parityProj p 0 *ᵥ v = v := by rw [← hx, Matrix.mulVec_mulVec, parityProj_idem]
  rw [Submodule.mem_bot, ← h0, ← hy, Matrix.mulVec_mulVec, parityProj_orth p 0 1 (by decide), Matrix.zero_mulVec]

/-- **The two parity parts of an even matrix add up to its rank.** -/
theorem rank_mul_parityProj_add (T : Matrix α α ℂ) (hT : T * gradingOp p = gradingOp p * T) :
    (T * parityProj p 0).rank + (T * parityProj p 1).rank = T.rank := by
  have hsum : T = T * parityProj p 0 + T * parityProj p 1 := by
    rw [← Matrix.mul_add, ← Fin.sum_univ_two (f := parityProj p), parityProj_sum, Matrix.mul_one]
  have hdis : LinearMap.range (T * parityProj p 0).mulVecLin ⊓ LinearMap.range (T * parityProj p 1).mulVecLin = ⊥ :=
    eq_bot_iff.2 ((inf_le_inf (range_mul_parityProj_le p T hT 0) (range_mul_parityProj_le p T hT 1)).trans
      (range_parityProj_disjoint p).le)
  have hsup : LinearMap.range (T * parityProj p 0).mulVecLin ⊔ LinearMap.range (T * parityProj p 1).mulVecLin =
      LinearMap.range T.mulVecLin := by
    apply le_antisymm
    · refine sup_le ?_ ?_
      · rintro v ⟨x, rfl⟩
        exact ⟨parityProj p 0 *ᵥ x, by simp only [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec]⟩
      · rintro v ⟨x, rfl⟩
        exact ⟨parityProj p 1 *ᵥ x, by simp only [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec]⟩
    · rintro v ⟨x, rfl⟩
      have e : T.mulVecLin x = (T * parityProj p 0).mulVecLin x + (T * parityProj p 1).mulVecLin x := by
        simp only [Matrix.mulVecLin_apply, ← Matrix.add_mulVec, ← hsum]
      rw [e]
      exact Submodule.add_mem_sup ⟨x, rfl⟩ ⟨x, rfl⟩
  have h := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.range (T * parityProj p 0).mulVecLin)
    (LinearMap.range (T * parityProj p 1).mulVecLin)
  rw [hdis, hsup, finrank_bot, add_zero] at h
  simp only [← Matrix.finrank_range_mulVecLin]
  exact h.symm

/-- **An odd involution commuting with an even matrix gives its two parity parts equal ranks.** -/
theorem rank_mul_parityProj_swap (T U : Matrix α α ℂ) (hU : U * U = 1)
    (hUΓ : U * gradingOp p = -(gradingOp p * U)) (hUT : U * T = T * U) (k : Fin 2) :
    (T * parityProj p (k + 1)).rank = (T * parityProj p k).rank := by
  have hu' : IsUnit U.det := IsUnit.of_mul_eq_one U.det (by rw [← Matrix.det_mul, hU, Matrix.det_one])
  have e : T * parityProj p (k + 1) = U * (T * parityProj p k) * U := by
    rw [← parityProj_swap p U hU hUΓ k, ← Matrix.mul_assoc U T, hUT]
    simp only [Matrix.mul_assoc]
  rw [e, Matrix.rank_mul_eq_left_of_isUnit_det _ _ hu', Matrix.rank_mul_eq_right_of_isUnit_det _ _ hu']

/-- **An even cup carries the parity projections to their transposes.** -/
theorem parityProj_cup {β : Type} [Fintype β] [DecidableEq β] (q : β → ZMod 2) (C : Matrix α β ℂ)
    (hC : gradingOp p * C * gradingOp q = C) (k : Fin 2) :
    parityProj p k * C = C * (parityProj q k)ᵀ := by
  have hΓ : gradingOp p * C = C * gradingOp q := by
    calc gradingOp p * C = gradingOp p * C * gradingOp q * gradingOp q := by
          rw [Matrix.mul_assoc _ (gradingOp q), gradingOp_mul_self, Matrix.mul_one]
      _ = C * gradingOp q := by rw [hC]
  rw [parityProj_eq, parityProj_eq, transpose_smul, transpose_add, transpose_one, transpose_smul]
  have ht : (gradingOp q)ᵀ = gradingOp q := by simp [gradingOp]
  simp only [ht, Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one,
    hΓ]

end Matrices

section Resolution

variable {L : Type} {F : Alphabet L} {J₀ : Type} [Fintype J₀] [DecidableEq J₀] {R : RegularFibre F J₀} {y : L}
  {G : Type} {Blk : Type} {B : ℕ}

/-- **The parity projections resolve the multiplicity two of type Q** (Lemma 17.19, type Q): when the tags and the
units are even, an odd involution at every pair of labels commutes with the tags, and the tags have rank at most
`B * B * 2`. -/
theorem multResolution_parity
    (Tf : G → ∀ l m : J₀, Matrix (R.Idx (.letter y) l m) (R.Idx (.letter y) l m) ℂ)
    (ML MR : Blk → Fin B → Fin B → ∀ l m : J₀, Matrix (R.Idx (.letter y) l m) (R.Idx (.letter y) l m) ℂ)
    (par : ∀ l m : J₀, R.Idx (.letter y) l m → ZMod 2)
    (U : ∀ l m : J₀, Matrix (R.Idx (.letter y) l m) (R.Idx (.letter y) l m) ℂ)
    (hT : ∀ g l m, Tf g l m * gradingOp (par l m) = gradingOp (par l m) * Tf g l m)
    (hL : ∀ i p q l m, ML i p q l m * gradingOp (par l m) = gradingOp (par l m) * ML i p q l m)
    (hR : ∀ i p q l m, MR i p q l m * gradingOp (par l m) = gradingOp (par l m) * MR i p q l m)
    (hU : ∀ l m, U l m * U l m = 1) (hUΓ : ∀ l m, U l m * gradingOp (par l m) = -(gradingOp (par l m) * U l m))
    (hUT : ∀ g l m, U l m * Tf g l m = Tf g l m * U l m)
    (hrank : ∀ g l m, (Tf g l m).rank ≤ B * B * 2) :
    MultResolution Tf ML MR (fun k l m => parityProj (par l m) k) where
  herm k l m := parityProj_herm _ k
  idem k l m := parityProj_idem _ k
  orth k k' l m h := parityProj_orth _ k k' h
  sum l m := parityProj_sum _
  commT g k l m := (parityProj_comm _ _ (hT g l m) k).symm
  commL k i p q l m := parityProj_comm _ _ (hL i p q l m) k
  commR k i p q l m := parityProj_comm _ _ (hR i p q l m) k
  rank g k l m := by
    have hadd := rank_mul_parityProj_add (par l m) (Tf g l m) (hT g l m)
    have hsw := rank_mul_parityProj_swap (par l m) (Tf g l m) (U l m) (hU l m) (hUΓ l m) (hUT g l m) 0
    have h := hrank g l m
    have e1 : (0 + 1 : Fin 2) = 1 := rfl
    rw [e1] at hsw
    fin_cases k
    · show (Tf g l m * parityProj (par l m) 0).rank ≤ B * B
      omega
    · show (Tf g l m * parityProj (par l m) 1).rank ≤ B * B
      omega
  alg k l m i j := by
    simp only [parityProj, diagonal_apply]
    split_ifs
    · exact algNum.one_mem
    · exact algNum.zero_mem
    · exact algNum.zero_mem

end Resolution

end SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon
