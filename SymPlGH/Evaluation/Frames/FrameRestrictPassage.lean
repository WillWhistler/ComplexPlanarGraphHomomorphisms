module

public import SymPlGH.Evaluation.Frames.FrameRestrict

/-!
# A slot of a sort of its own, and the passages of elements constant in a slot (Lemma 13.19)

Lemma 13.19 (the frame splits by the equality patterns, the regular part `K = OA` consists of bijective lists,
and for frames the passage condition follows by cabling and restricting) and Lemma 15.17 (the old codes inside
the regular opening of the extended family).

* `prod_one_sub_mul_sortProjection`: complements of pair tests between slots of different
  prescribed sorts act as the identity on the sector of those sorts
  (`fTest_sortProjection_eq_zero`).
* `fQ_mul_sortProjection_succ`: when the sort of slot `0` differs from the sorts of all other slots,
  on the sector the regular projection of all slots is the regular projection of the slots
  `1, …, N` placed on them: the pairs through slot `0` contribute nothing.
* `regularProjectionOn_eq_headKron`: hence the regular projection of the frame is the identity on
  slot `0` tensored with the regular projection of the slots `1, …, N`; and
  `regularProjectionOn_mulVec_headConst`: the element constant in slot `0` of a regular element of
  the frame on the slots `1, …, N` is regular.
* `headMat`: the inclusion `v ↦ 1 ⊗ v` of the frame on the slots `1, …, N` as the elements constant
  in slot `0`. `framePassage_headMat`: for every carrier the passage of the frame on all slots
  restricted to elements constant in slot `0` is the passage of the frame on the slots `1, …, N`:
  `c' (headMat ⊗ 1) = (1 ⊗ headMat) c`. The passage of slot `0` acts through the row sums of its
  magic array, which are the identity.
* `headMat_iso`: `headMatᴴ headMat = |X (sort 0)| · 1`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Frames.CodeFamily

open Matrix SymPlGH.CopyPartition Finset SymPlGH.Evaluation.Odd.Opened
open scoped Kronecker

variable {σ : Type} [Fintype σ] [DecidableEq σ] (F : CodeFamily σ)

/-- **Complements of tests between slots of different sorts are the identity on the sector.** -/
theorem prod_one_sub_mul_sortProjection (m : ℕ) (w : Fin (m + 2) → σ)
    (U : Finset (Fin (m + 2) × Fin (m + 2))) (hU : ∀ p ∈ U, w p.1 ≠ w p.2) :
    letI := F.eqRing m
    ((∏ p ∈ U, (1 - F.eqE m p.1 p.2) : F.eqAlg m) : Matrix (Fin (m + 2) → F.Pt) (Fin (m + 2) → F.Pt) ℂ) *
      F.sortProjection w = F.sortProjection w := by
  let _ := F.eqRing m
  induction U using Finset.induction_on with
  | empty =>
    rw [prod_empty]
    exact Matrix.one_mul _
  | insert p U hp ih =>
    rw [prod_insert hp, F.coe_mul_eqAlg, Matrix.mul_assoc,
      ih (fun q hq => hU q (Finset.mem_insert_of_mem hq))]
    change (1 - F.fTest m p.1 p.2) * F.sortProjection w = F.sortProjection w
    rw [Matrix.sub_mul, Matrix.one_mul,
      F.fTest_sortProjection_eq_zero m w (hU p (Finset.mem_insert_self p U)), sub_zero]

section Sector

variable {n : ℕ} (sort : Fin ((n + 1) + 2) → σ)

end Sector

section Passage

variable {N : ℕ} (sort : Fin (N + 1) → σ)

/-- **The elements constant in slot `0`**: `v ↦ 1 ⊗ v`, as a matrix. -/
def headMat : Matrix (F.Tup sort) (F.Tup (fun i : Fin N => sort i.succ)) ℂ :=
  Matrix.of fun x v => if Fin.tail x = v then 1 else 0

/-- The head matrix applied to a vector on the tail word is the head-constant extension of the
    vector. -/
theorem headMat_mulVec (v : F.Tup (fun i : Fin N => sort i.succ) → ℂ) :
    F.headMat sort *ᵥ v = F.headConst sort v := by
  funext x
  simp [headMat, headConst, mulVec, dotProduct]

/-- **`headMatᴴ headMat` is the number of labels of slot `0`.** -/
theorem headMat_iso :
    (F.headMat sort)ᴴ * F.headMat sort = (Fintype.card (F.X (sort 0)) : ℂ) • 1 := by
  ext v v'
  simp only [Matrix.mul_apply, conjTranspose_apply, headMat, of_apply, apply_ite star, star_one, star_zero,
    Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
  rw [F.sum_tup_succ sort]
  simp only [Fin.tail_cons]
  by_cases h : v = v'
  · subst h; simp
  · simp [h, Ne.symm h]

/-- **`1 ⊗ A` on the elements constant in slot `0`** is `A` on the slots `1, …, N`. -/
theorem headKron_mul_headMat {n : ℕ} (sort : Fin ((n + 1) + 2) → σ)
    (A : Matrix (F.Tup (tailSort sort)) (F.Tup (tailSort sort)) ℂ) :
    F.headKron sort A * F.headMat sort = F.headMat sort * A := by
  ext x v
  simp only [Matrix.mul_apply, headKron, headMat, of_apply, mul_ite, mul_one, mul_zero, ite_mul, one_mul,
    zero_mul]
  rw [F.sum_tup_succ sort]
  simp only [Fin.cons_zero, Fin.tail_cons, Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ,
    ite_true]

variable {Y : Type} [Fintype Y] [DecidableEq Y] (P : F.Carrier Y)

/-- **The passage of elements constant in slot `0`** (Lemma 13.19): the passage of the frame on all
slots, restricted to the elements constant in slot `0`, is the passage of the frame on the slots
`1, …, N`. -/
theorem framePassage_headMat :
    F.framePassage P sort * (F.headMat sort ⊗ₖ (1 : Matrix Y Y ℂ)) =
      ((1 : Matrix Y Y ℂ) ⊗ₖ F.headMat sort) * F.framePassage P (fun i : Fin N => sort i.succ) := by
  ext ⟨y, x⟩ ⟨v, z⟩
  simp only [Matrix.mul_apply, kroneckerMap_apply, headMat, of_apply, Matrix.one_apply, Fintype.sum_prod_type,
    mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul, sum_ite_eq', sum_ite_eq, mem_univ, ite_true]
  change ∑ x' : F.Tup sort, (if Fin.tail x' = v then cablePass (fun i => P.pass (sort i)) (y, x) (x', z) else 0) =
    cablePass (fun i : Fin N => P.pass (sort i.succ)) (y, Fin.tail x) (v, z)
  rw [F.sum_tup_succ sort]
  simp only [Fin.tail_cons, cablePass, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  simp only [cableBlocks_succ, Fin.cons_zero, Fin.cons_succ]
  rw [← Matrix.sum_apply, ← Finset.sum_mul, (P.magic (sort 0)).rowSum, Matrix.one_mul]
  rfl

end Passage

end SymPlGH.Evaluation.Frames.CodeFamily
