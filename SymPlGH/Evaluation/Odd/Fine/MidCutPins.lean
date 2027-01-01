module

public import SymPlGH.Evaluation.Odd.Fine.MidCutMerge
public import SymPlGH.Evaluation.Odd.Structure.OuterPinPower

/-!
# The pins of several pairs cut in the middle are the pinned chain of the merges Lemma 15.17, Lemma 13.19

Lemma 15.17 (the pins of the points of positive rank in a word of `V` and `Vᵛ`), Lemma 15.17 (with
several independent pairs the merges are made one pair at a time), Lemma 13.19.

For a family `m x : K → K ⊗ Pr` of merges of one pair:

* `coevDiag Y`: the coevaluation vector `Σ_y e_y ⊗ e_y` of `Y ⊗ Y`; `pinBlockVec Z`: the blocks `Z g` read as vectors
  of `Y ⊗ Y`; `blockPin_coevDiag`: the pin of a family of blocks at a multiple of the coevaluation is that multiple of
  the blocks read as vectors;
* `midPinChain m p c`: **the merges of `p` pairs one after the other**, `m_(c 0)` after the merges of the later pairs;
* `kronPow_smul`: the tensor power of a multiple;
* `midPinChain_pinned`: **the chain of the pinned merges `(1 ⊗ W) m_x` is the power of the pin beside the chain of the
  merges**, `(1 ⊗ W^⊗p)` after the chain;
* `midPinChain_cut`: so, when every merge cuts the coevaluation in the middle into the pinned merge (`midCut_merge`
  or its outer form), the chain of the cut coevaluations is `a^p (1 ⊗ (pinBlockVec Z)^⊗p)` after the chain of the
  merges.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Evaluation.Odd.Fine

open Matrix SymPlGH.Evaluation.Frames.CodeFamily
open scoped Kronecker

variable {K Pr Y W : Type} [Fintype K] [DecidableEq K] [Fintype Pr] [DecidableEq Pr] [Fintype Y] [DecidableEq Y]
  [Fintype W] [DecidableEq W] {ι : Type}

/-- **The coevaluation vector of `Y ⊗ Y`**: `Σ_y e_y ⊗ e_y`. -/
def coevDiag (Y : Type) [Fintype Y] [DecidableEq Y] : Matrix (Y × Y) Unit ℂ :=
  Matrix.of fun y _ => if y.1 = y.2 then 1 else 0

/-- The blocks of a family read as vectors of `Y ⊗ Y`. -/
def pinBlockVec (Z : Pr → Matrix Y Y ℂ) : Matrix (Y × Y) Pr ℂ := Matrix.of fun y g => Z g y.1 y.2

/-- **The pin of a family of blocks at a multiple of the coevaluation** is that multiple of the blocks read as
vectors. -/
theorem blockPin_coevDiag (Z : Pr → Matrix Y Y ℂ) (a : ℂ) :
    blockPin Z (a • coevDiag Y) = a • pinBlockVec Z := by
  ext y g
  simp only [blockPin, coevDiag, pinBlockVec, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, mul_ite, mul_one,
    mul_zero, Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  ring

/-- **The merges of `p` pairs one after the other**: the merge of the first pair after the merges of the later
pairs. -/
def midPinChain (m : ι → Matrix (K × W) K ℂ) : (p : ℕ) → (Fin p → ι) → Matrix (K × powTy W p) K ℂ
  | 0, _ => Matrix.of fun a b => if a.1 = b then 1 else 0
  | p + 1, c => ((m (c 0) ⊗ₖ (1 : Matrix (powTy W p) (powTy W p) ℂ)) * midPinChain m p (fun j => c j.succ)).submatrix
      (Equiv.prodAssoc K W (powTy W p)).symm id

/-- Recursion for the middle pin chain: the chain of length `p + 1` is the first pin tensored with
    the identity, composed with the chain of the remaining pins, then re-bracketed. -/
theorem midPinChain_succ (m : ι → Matrix (K × W) K ℂ) (p : ℕ) (c : Fin (p + 1) → ι) :
    midPinChain m (p + 1) c =
      ((m (c 0) ⊗ₖ (1 : Matrix (powTy W p) (powTy W p) ℂ)) * midPinChain m p (fun j => c j.succ)).submatrix
        (Equiv.prodAssoc K W (powTy W p)).symm id := rfl

/-- The entries of the chain of `p + 1` merges. -/
theorem midPinChain_succ_apply (m : ι → Matrix (K × W) K ℂ) (p : ℕ) (c : Fin (p + 1) → ι) (a : K) (u : W)
    (v : powTy W p) (b : K) :
    midPinChain m (p + 1) c (a, (show powTy W (p + 1) from (u, v))) b =
      ∑ a', m (c 0) (a, u) a' * midPinChain m p (fun j => c j.succ) (a', v) b := by
  show (((m (c 0) ⊗ₖ (1 : Matrix (powTy W p) (powTy W p) ℂ)) * midPinChain m p (fun j => c j.succ)) ((a, u), v) b) = _
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- The Kronecker power of exponent `p + 1` is `M ⊗ₖ` the power of exponent `p`. -/
theorem kronPow_succ' (M : Matrix Y Pr ℂ) (p : ℕ) : kronPow M (p + 1) = M ⊗ₖ kronPow M p := rfl

/-- **The tensor power of a multiple** is the power of the scalar times the tensor power. -/
theorem kronPow_smul (M : Matrix Y Pr ℂ) (a : ℂ) : ∀ p, kronPow (a • M) p = a ^ p • kronPow M p
  | 0 => by
    change (1 : Matrix Unit Unit ℂ) = a ^ 0 • (1 : Matrix Unit Unit ℂ)
    rw [pow_zero, one_smul]
  | p + 1 => by
    rw [kronPow_succ', kronPow_succ', kronPow_smul M a p, Matrix.smul_kronecker, Matrix.kronecker_smul, smul_smul,
      pow_succ, mul_comm]
    rfl

/-- The step of the pinned chain: the pinned merge beside the pinned later chain is the pin beside the merge. -/
theorem pinned_step {U V : Type} [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V] (Wp : Matrix Y Pr ℂ)
    (Q : Matrix U V ℂ) (mx : Matrix (K × Pr) K ℂ) (N : Matrix (K × V) K ℂ) :
    ((((1 : Matrix K K ℂ) ⊗ₖ Wp) * mx) ⊗ₖ (1 : Matrix U U ℂ)) * (((1 : Matrix K K ℂ) ⊗ₖ Q) * N) =
      (((1 : Matrix K K ℂ) ⊗ₖ Wp) ⊗ₖ Q) * ((mx ⊗ₖ (1 : Matrix V V ℂ)) * N) := by
  rw [← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul, ← Matrix.mul_assoc,
    ← Matrix.mul_kronecker_mul, Matrix.mul_one]

/-- The identity beside a tensor product, reassociated. -/
theorem one_kron_kron_assoc {U V : Type} [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]
    (Wp : Matrix Y Pr ℂ) (Q : Matrix U V ℂ) :
    (1 : Matrix K K ℂ) ⊗ₖ (Wp ⊗ₖ Q) =
      (((1 : Matrix K K ℂ) ⊗ₖ Wp) ⊗ₖ Q).submatrix (Equiv.prodAssoc K Y U).symm (Equiv.prodAssoc K Pr V).symm := by
  ext ⟨a, y, u⟩ ⟨b, g, v⟩
  simp only [Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Equiv.prodAssoc_symm_apply, mul_assoc]

/-- **The chain of the pinned merges is the power of the pin beside the chain of the merges.** -/
theorem midPinChain_pinned (m : ι → Matrix (K × Pr) K ℂ) (Wp : Matrix Y Pr ℂ) :
    ∀ (p : ℕ) (c : Fin p → ι),
      midPinChain (fun x => ((1 : Matrix K K ℂ) ⊗ₖ Wp) * m x) p c =
        ((1 : Matrix K K ℂ) ⊗ₖ kronPow Wp p) * midPinChain m p c
  | 0, c => by
    ext ⟨a, u⟩ b
    change (if a = b then (1 : ℂ) else 0) =
      (((1 : Matrix K K ℂ) ⊗ₖ (1 : Matrix Unit Unit ℂ)) *
        Matrix.of fun (a : K × Unit) (b : K) => if a.1 = b then (1 : ℂ) else 0) (a, u) b
    rw [Matrix.one_kronecker_one, Matrix.one_mul, Matrix.of_apply]
  | p + 1, c => by
    rw [midPinChain_succ, midPinChain_succ, midPinChain_pinned m Wp p, pinned_step]
    refine (Matrix.submatrix_mul (((1 : Matrix K K ℂ) ⊗ₖ Wp) ⊗ₖ kronPow Wp p) _ (Equiv.prodAssoc K Y (powTy Y p)).symm
      (Equiv.prodAssoc K Pr (powTy Pr p)).symm id (Equiv.prodAssoc K Pr (powTy Pr p)).symm.bijective).trans ?_
    rw [← one_kron_kron_assoc]
    rfl

/-- **The coevaluation cut in the middle, read as a map of `K`**, is the pinned merge, from `midCut_merge`. -/
theorem midCut_merge_cut {Y' : Type} [Fintype Y'] [DecidableEq Y'] (c : Matrix (Y × K) (K × Y) ℂ)
    (m : Matrix (K × Pr) K ℂ) (z : Matrix K K ℂ) (cup : Matrix (Y × Y') Unit ℂ) (B : Matrix (Y × Y') Pr ℂ)
    (h : ltensorMat c (z ⊗ₖ (1 : Matrix Y' Y' ℂ)) * ((1 : Matrix K K ℂ) ⊗ₖ cup) =
      (((1 : Matrix K K ℂ) ⊗ₖ B) * m).submatrix id Prod.fst) :
    (ltensorMat c (z ⊗ₖ (1 : Matrix Y' Y' ℂ)) * ((1 : Matrix K K ℂ) ⊗ₖ cup)).submatrix id (fun t => (t, ())) =
      ((1 : Matrix K K ℂ) ⊗ₖ B) * m := by
  rw [h]
  rfl

end SymPlGH.Evaluation.Odd.Fine
