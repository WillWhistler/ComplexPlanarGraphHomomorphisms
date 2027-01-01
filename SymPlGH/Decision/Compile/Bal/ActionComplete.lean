module

public import SymPlGH.Decision.Compile.Bal.ActionIff
public import SymPlGH.Decision.Compile.Bal.BalModel

/-!
# Action slots read from bimodules over a reference pass the action checks

Section 43, completeness direction. If the action slots of a shape are, up to
renumbering the coordinates, the regular actions of the basis of a reference with a special dagger
Frobenius normalization on itself and its actions on bimodules (`Shape.ActModel`), they pass the
action checks (`Shape.ActModel.actionChecks`). This holds for the flat actions of letters over a
reference (`Shape.actionChecks_of_balData`).
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Decision.Compile.Bal

open CategoryTheory MulOpposite SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces.Pair
open SymPlGH.Decision.Compile
open scoped Matrix

section Reg

variable {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] (F : RefFrobenius K)

/-- The trace of the left regular action of `a` is the trace `τ a` of the reference. -/
theorem trace_regular_left (a : K) : Matrix.trace (F.regular.left a) = F.τ a := by
  have h : ∀ m, F.regular.left a m m = F.τ (a * (F.b m * F.b m)) := by
    intro m
    rw [BimCat.regular_left_apply, F.trace_comm, mul_assoc]
  simp only [Matrix.trace, Matrix.diag, h, ← map_sum, ← Finset.mul_sum, F.sum_sq, mul_one]

/-- The left regular action of a basis element has entries `τ(b_m b_i b_n)`. -/
theorem regular_left_b (i m n : Fin F.k) :
    F.regular.left (F.b i) m n = F.τ (F.b m * F.b i * F.b n) := by
  rw [BimCat.regular_left_apply, mul_assoc]

/-- The trace of a product of three left regular actions of basis elements is `τ` of the product of
    the basis elements. -/
theorem trace_regular_bbb (l i j : Fin F.k) :
    Matrix.trace (F.regular.left (F.b l) * F.regular.left (F.b i) * F.regular.left (F.b j)) =
      F.τ (F.b l * F.b i * F.b j) := by
  rw [← map_mul, ← map_mul, trace_regular_left]

end Reg

namespace Shape

variable (s : Shape) (A : ℕ → FM)

/-- **Action slots read from bimodules over a reference**, up to renumbering. -/
structure ActModel where
  K : Type
  [ring : Ring K]
  [alg : Algebra ℂ K]
  [star : StarRing K]
  F : RefFrobenius K
  e : Fin F.k ≃ Fin s.kdim
  hL : ∀ i, s.regL A (e i) = Matrix.reindex e e (F.regular.left (F.b i))
  hR : ∀ i, s.regR A (e i) = Matrix.reindex e e (F.regular.right (op (F.b i)))
  bim : ℕ → RefBimodule K
  eg : ∀ g, (bim g).ι ≃ Fin (s.dim g)
  hLg : ∀ g < s.dims.length, ∀ i, s.letL A g (e i) = Matrix.reindex (eg g) (eg g) ((bim g).left (F.b i))
  hRg : ∀ g < s.dims.length, ∀ i, s.letR A g (e i) = Matrix.reindex (eg g) (eg g) ((bim g).right (op (F.b i)))

attribute [instance] ActModel.ring ActModel.alg ActModel.star

variable {s A} (Q : s.ActModel A)

namespace ActModel

/-- Reindexing along an equivalence commutes with matrix multiplication. -/
theorem reindex_mul {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β] (e : α ≃ β)
    (M N : Matrix α α ℂ) : Matrix.reindex e e M * Matrix.reindex e e N = Matrix.reindex e e (M * N) :=
  (Matrix.reindexAlgEquiv ℂ ℂ e).map_mul M N |>.symm

/-- Reindexing the identity matrix gives the identity matrix. -/
theorem reindex_one {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β] (e : α ≃ β) :
    Matrix.reindex e e (1 : Matrix α α ℂ) = 1 := Matrix.submatrix_one_equiv _

/-- Reindexing a square matrix does not change its trace. -/
theorem trace_reindex {α β : Type*} [Fintype α] [Fintype β] (e : α ≃ β) (M : Matrix α α ℂ) :
    Matrix.trace (Matrix.reindex e e M) = Matrix.trace M := by
  simp only [Matrix.trace, Matrix.diag, Matrix.reindex_apply, Matrix.submatrix_apply]
  exact Equiv.sum_comp e.symm (fun i => M i i)

/-- Reindexing commutes with conjugate transpose. -/
theorem reindex_conjTranspose {α β : Type*} (e : α ≃ β) (M : Matrix α α ℂ) :
    (Matrix.reindex e e M)ᴴ = Matrix.reindex e e Mᴴ := rfl

/-- Reindexing commutes with finite sums. -/
theorem reindex_sum {α β ι : Type*} [Fintype α] [Fintype β] (e : α ≃ β) (t : Finset ι) (f : ι → Matrix α α ℂ) :
    Matrix.reindex e e (∑ x ∈ t, f x) = ∑ x ∈ t, Matrix.reindex e e (f x) := map_sum (Matrix.reindexLinearEquiv ℂ ℂ e e) _ _

/-- Reindexing commutes with scalar multiplication. -/
theorem reindex_smul {α β : Type*} (e : α ≃ β) (a : ℂ) (M : Matrix α α ℂ) :
    Matrix.reindex e e (a • M) = a • Matrix.reindex e e M := rfl

/-- The structure constants of the slots at the basis elements are `τ(b_l b_i b_j)`. -/
theorem cst_e (l i j : Fin Q.F.k) : s.cst A (Q.e l) (Q.e i) (Q.e j) = Q.F.τ (Q.F.b l * Q.F.b i * Q.F.b j) := by
  rw [cst, Q.hL, Q.hL, Q.hL, reindex_mul, reindex_mul, trace_reindex, trace_regular_bbb]

/-- The basis of the reference is orthonormal for its trace: `τ(bᵢ bⱼ)` is `1` when `i = j` and `0`
    otherwise. -/
theorem tau_bb (i j : Fin Q.F.k) : Q.F.τ (Q.F.b i * Q.F.b j) = if i = j then 1 else 0 := Q.F.orthonormal i j

/-- A product of two basis elements expands in the basis with coefficients `τ(b_l b_i b_j)`. -/
theorem expand_bb (i j : Fin Q.F.k) :
    Q.F.b i * Q.F.b j = ∑ l, Q.F.τ (Q.F.b l * Q.F.b i * Q.F.b j) • Q.F.b l := by
  conv_lhs => rw [← Q.F.expand (Q.F.b i * Q.F.b j)]
  simp only [mul_assoc]

/-- A sum over the reference coordinates may be taken through the numbering `Q.e`. -/
theorem sum_e {M : Type*} [AddCommMonoid M] (f : Fin s.kdim → M) : ∑ i, f i = ∑ i, f (Q.e i) :=
  (Equiv.sum_comp Q.e f).symm

/-- Passing to the opposite algebra commutes with finite sums. -/
theorem op_finsum' {ι : Type*} (t : Finset ι) (f : ι → Q.K) : op (∑ x ∈ t, f x) = ∑ x ∈ t, op (f x) :=
  map_sum (MulOpposite.opAddEquiv : Q.K ≃+ Q.Kᵐᵒᵖ) f t

/-- The left regular action of a basis element is self-adjoint. -/
theorem regL_sa (i : Fin Q.F.k) : (s.regL A (Q.e i))ᴴ = s.regL A (Q.e i) := by
  rw [Q.hL, reindex_conjTranspose, ← Q.F.regular.left_star, Q.F.sa]

include Q in
/-- **Slots read from bimodules over a reference pass the action checks.** -/
theorem actionChecks : s.ActionChecks A where
  sa i := by
    obtain ⟨i, rfl⟩ := Q.e.surjective i
    exact Q.regL_sa i
  orth i j := by
    obtain ⟨i, rfl⟩ := Q.e.surjective i
    obtain ⟨j, rfl⟩ := Q.e.surjective j
    rw [Q.hL, Q.hL, reindex_mul, trace_reindex, ← map_mul, trace_regular_left, Q.tau_bb]
    simp only [Q.e.injective.eq_iff]
  sumSq := by
    rw [Q.sum_e]
    simp only [Q.hL, reindex_mul, ← reindex_sum, ← map_mul, ← map_sum, Q.F.sum_sq, map_one, reindex_one]
  mul i j := by
    obtain ⟨i, rfl⟩ := Q.e.surjective i
    obtain ⟨j, rfl⟩ := Q.e.surjective j
    rw [Q.sum_e]
    simp only [Q.cst_e, Q.hL, reindex_mul, ← reindex_smul, ← reindex_sum, ← map_mul, ← map_smul, ← map_sum,
      ← Q.expand_bb]
  regLeft i m n := by
    obtain ⟨i, rfl⟩ := Q.e.surjective i
    obtain ⟨m, rfl⟩ := Q.e.surjective m
    obtain ⟨n, rfl⟩ := Q.e.surjective n
    rw [Q.cst_e, Q.hL, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply,
      Equiv.symm_apply_apply, regular_left_b]
  regRight i m n := by
    obtain ⟨i, rfl⟩ := Q.e.surjective i
    obtain ⟨m, rfl⟩ := Q.e.surjective m
    obtain ⟨n, rfl⟩ := Q.e.surjective n
    rw [Q.cst_e, Q.hR, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply,
      Equiv.symm_apply_apply, BimCat.regular_right_apply, unop_op, mul_assoc]
  letters g hg := by
    have hLg := Q.hLg g hg
    have hRg := Q.hRg g hg
    refine ⟨fun i j => ?_, ?_, fun i => ?_, fun i j => ?_, ?_, fun i => ?_, fun i j => ?_⟩
    · obtain ⟨i, rfl⟩ := Q.e.surjective i
      obtain ⟨j, rfl⟩ := Q.e.surjective j
      rw [Q.sum_e]
      simp only [Q.cst_e, hLg, reindex_mul, ← reindex_smul, ← reindex_sum, ← map_mul, ← map_smul, ← map_sum,
        ← Q.expand_bb]
    · rw [Q.sum_e]
      have ht : ∀ i, Matrix.trace (s.regL A (Q.e i)) = Q.F.τ (Q.F.b i * 1) := fun i => by
        rw [Q.hL, trace_reindex, trace_regular_left, mul_one]
      simp only [ht, hLg, ← reindex_smul, ← reindex_sum, ← map_smul, ← map_sum, Q.F.expand, map_one, reindex_one]
    · obtain ⟨i, rfl⟩ := Q.e.surjective i
      rw [hLg, reindex_conjTranspose, ← (Q.bim g).left_star, Q.F.sa]
    · obtain ⟨i, rfl⟩ := Q.e.surjective i
      obtain ⟨j, rfl⟩ := Q.e.surjective j
      rw [Q.sum_e, hRg, hRg, reindex_mul, ← map_mul,
        show (op (Q.F.b i) * op (Q.F.b j) : Q.Kᵐᵒᵖ) = op (Q.F.b j * Q.F.b i) from rfl, Q.expand_bb,
        Q.op_finsum', map_sum, reindex_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [Q.cst_e, hRg, MulOpposite.op_smul, map_smul, reindex_smul]
    · rw [Q.sum_e]
      have ht : ∀ i, Matrix.trace (s.regL A (Q.e i)) = Q.F.τ (Q.F.b i * 1) := fun i => by
        rw [Q.hL, trace_reindex, trace_regular_left, mul_one]
      calc ∑ i, Matrix.trace (s.regL A (Q.e i)) • s.letR A g (Q.e i)
          = ∑ i, Q.F.τ (Q.F.b i * 1) • Matrix.reindex (Q.eg g) (Q.eg g) ((Q.bim g).right (op (Q.F.b i))) :=
            Finset.sum_congr rfl fun i _ => by rw [ht, hRg]
        _ = Matrix.reindex (Q.eg g) (Q.eg g) ((Q.bim g).right (op (∑ i, Q.F.τ (Q.F.b i * 1) • Q.F.b i))) := by
            rw [Q.op_finsum', map_sum, reindex_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [MulOpposite.op_smul, map_smul, reindex_smul]
        _ = 1 := by rw [Q.F.expand, MulOpposite.op_one, map_one, reindex_one]
    · obtain ⟨i, rfl⟩ := Q.e.surjective i
      rw [hRg, reindex_conjTranspose, ← (Q.bim g).right_star, Q.F.sa]
    · obtain ⟨i, rfl⟩ := Q.e.surjective i
      obtain ⟨j, rfl⟩ := Q.e.surjective j
      rw [hLg, hRg, reindex_mul, reindex_mul, (Q.bim g).commute]

end ActModel

end Shape

end SymPlGH.Decision.Compile.Bal

namespace SymPlGH.Decision.Compile.Bal

open CategoryTheory MulOpposite SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces.Pair
open SymPlGH.Decision.Compile
open scoped Matrix

/-- The flat matrix of a matrix numbered along `E` is the matrix reindexed along `E`. -/
theorem fmat_matE {β : Type*} [Fintype β] [DecidableEq β] {r n : ℕ} (E : β ≃ Fin r) (hr : r = n)
    (M : Matrix β β ℂ) : fmat n (matE E E M) = Matrix.reindex (E.trans (finCongr hr)) (E.trans (finCongr hr)) M := by
  subst hr
  ext a b
  rw [fmat, matE_apply _ _ _ _ _ a.isLt b.isLt]
  simp

namespace Shape

variable {s : Shape} {A : ℕ → FM}

/-- **Flat actions of letters over a reference pass the action checks.** -/
theorem actionChecks_of_balData (D : BalData) (hk : D.F.k = s.kdim) (hdim : ∀ g, D.dim g = s.dim g)
    (hL : ∀ c, ∀ i < s.kdim, D.fL [c] i = fbox (s.cdim c) (s.cdim c) (s.mat A (s.actLIdx c i)))
    (hR : ∀ c, ∀ i < s.kdim, D.fR [c] i = fbox (s.cdim c) (s.cdim c) (s.mat A (s.actRIdx c i))) :
    s.ActionChecks A := by
  have hr0 : szL D.dimU (wflatU (canonW [0])) = s.kdim := by
    rw [show canonW [0] = leafW 0 from rfl, wflatU_leafW]; simp [szL, hk]
  have hrg : ∀ g, szL D.dimU (wflatU (canonW [g + 1])) = s.dim g := fun g => by
    rw [show canonW [g + 1] = leafW (g + 1) from rfl, wflatU_leafW]; simp [szL, hdim]
  have e0 : (D.bnum (canonW [0])).trans (finCongr hr0) = finCongr hk := Equiv.ext fun x => Fin.ext rfl
  have eg : ∀ g, (D.bnum (canonW [g + 1])).trans (finCongr (hrg g)) = (D.enum g).trans (finCongr (hdim g)) :=
    fun g => Equiv.ext fun x => Fin.ext rfl
  refine ActModel.actionChecks
    { K := D.K, F := D.F, e := finCongr hk, bim := fun g => (D.A g).bim,
      eg := fun g => (D.enum g).trans (finCongr (hdim g)), hL := fun i => ?_, hR := fun i => ?_,
      hLg := fun g _ i => ?_, hRg := fun g _ i => ?_ }
  · have h := hL 0 (finCongr hk i) (finCongr hk i).isLt
    rw [cdim_zero] at h
    show fmat s.kdim (s.mat A (s.actLIdx 0 (finCongr hk i))) = _
    rw [← fmat_fbox, ← h, BalData.fL, BalData.flatL, dite_of (show (finCongr hk i : ℕ) < D.F.k from i.isLt),
      fmat_matE _ hr0, e0]
    rfl
  · have h := hR 0 (finCongr hk i) (finCongr hk i).isLt
    rw [cdim_zero] at h
    show fmat s.kdim (s.mat A (s.actRIdx 0 (finCongr hk i))) = _
    rw [← fmat_fbox, ← h, BalData.fR, BalData.flatR, dite_of (show (finCongr hk i : ℕ) < D.F.k from i.isLt),
      fmat_matE _ hr0, e0]
    rfl
  · have h := hL (g + 1) (finCongr hk i) (finCongr hk i).isLt
    rw [cdim_succ] at h
    show fmat (s.dim g) (s.mat A (s.actLIdx (g + 1) (finCongr hk i))) = _
    rw [← fmat_fbox, ← h, BalData.fL, BalData.flatL, dite_of (show (finCongr hk i : ℕ) < D.F.k from i.isLt),
      fmat_matE _ (hrg g), eg]
    rfl
  · have h := hR (g + 1) (finCongr hk i) (finCongr hk i).isLt
    rw [cdim_succ] at h
    show fmat (s.dim g) (s.mat A (s.actRIdx (g + 1) (finCongr hk i))) = _
    rw [← fmat_fbox, ← h, BalData.fR, BalData.flatR, dite_of (show (finCongr hk i : ℕ) < D.F.k from i.isLt),
      fmat_matE _ (hrg g), eg]
    rfl

end Shape

end SymPlGH.Decision.Compile.Bal
