module

public import SymPlGH.Decision.Even.CertCloseW
public import SymPlGH.Decision.Even.CertModel

/-!
# The checks of the reference `ℂ` and of the symmetry of an even certificate

Section 42 (Lemma 43.2 with scalar coefficients, no symmetric letters and only the
identity maps `b`) with Lemma 43.1. When the reference has one basis element acting on the reference
and on every letter by the literal identity (`ScalarRef`), the left and right regular matrices and the actions
on every letter are identity matrices of size one or of the letter's dimension, and the action checks of
Section 43 hold (`actionChecks_of_scalarRef`). Without symmetric letters there are no checks of the symmetry
(`symChecks_of_nsym`). A header identity `([(1, 0, n)], [(1, 0, n)])` holds at every assignment
(`pairHolds_headerPair`).
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Even.Exist

open SymPlGH.Decision.Compile SymPlGH.Decision.Compile.Bal SymPlGH.Decision.Even SymPlGH.Decision.Even.Cert
open scoped Matrix

variable {s : Shape} {A : ℕ → FM}

/-- With a one-dimensional reference all basis indices are equal. -/
theorem fin_kdim_eq (hk : s.kdim = 1) (a b : Fin s.kdim) : a = b := Fin.ext (by omega)

/-- With scalar reference every left regular action is the identity. -/
theorem regL_eq_one (hs : ScalarRef s A) (i : Fin s.kdim) : s.regL A i = 1 := by
  have hi : i.val = 0 := by have h1 := i.isLt; have h2 := hs.kdim; omega
  have h0 := hs.actL 0
  have hc : s.cdim 0 = s.kdim := by simp [Shape.cdim]
  rw [hc] at h0
  unfold Shape.regL
  rw [show s.actLIdx 0 i = s.actLIdx 0 0 by rw [hi], ← fmat_fbox, h0, fmat_fid]

/-- With scalar reference every right regular action is the identity. -/
theorem regR_eq_one (hs : ScalarRef s A) (i : Fin s.kdim) : s.regR A i = 1 := by
  have hi : i.val = 0 := by have h1 := i.isLt; have h2 := hs.kdim; omega
  have h0 := hs.actR 0
  have hc : s.cdim 0 = s.kdim := by simp [Shape.cdim]
  rw [hc] at h0
  unfold Shape.regR
  rw [show s.actRIdx 0 i = s.actRIdx 0 0 by rw [hi], ← fmat_fbox, h0, fmat_fid]

/-- With scalar reference every left letter action is the identity. -/
theorem letL_eq_one (hs : ScalarRef s A) (g : ℕ) (i : Fin s.kdim) : s.letL A g i = 1 := by
  have hi : i.val = 0 := by have h1 := i.isLt; have h2 := hs.kdim; omega
  have h0 := hs.actL (g + 1)
  have hc : s.cdim (g + 1) = s.dim g := by simp [Shape.cdim]
  rw [hc] at h0
  unfold Shape.letL
  rw [show s.actLIdx (g + 1) i = s.actLIdx (g + 1) 0 by rw [hi], ← fmat_fbox, h0, fmat_fid]

/-- With scalar reference every right letter action is the identity. -/
theorem letR_eq_one (hs : ScalarRef s A) (g : ℕ) (i : Fin s.kdim) : s.letR A g i = 1 := by
  have hi : i.val = 0 := by have h1 := i.isLt; have h2 := hs.kdim; omega
  have h0 := hs.actR (g + 1)
  have hc : s.cdim (g + 1) = s.dim g := by simp [Shape.cdim]
  rw [hc] at h0
  unfold Shape.letR
  rw [show s.actRIdx (g + 1) i = s.actRIdx (g + 1) 0 by rw [hi], ← fmat_fbox, h0, fmat_fid]

/-- With a one-dimensional reference the trace of the identity is one. -/
theorem trace_one_kdim (hk : s.kdim = 1) : Matrix.trace (1 : Matrix (Fin s.kdim) (Fin s.kdim) ℂ) = 1 := by
  rw [Matrix.trace_one, Fintype.card_fin, hk, Nat.cast_one]

/-- With scalar reference every structure constant is one. -/
theorem cst_eq_one (hs : ScalarRef s A) (l i j : Fin s.kdim) : s.cst A l i j = 1 := by
  rw [Shape.cst, regL_eq_one hs, regL_eq_one hs, regL_eq_one hs, one_mul, one_mul, trace_one_kdim hs.kdim]

/-- With a one-dimensional reference a sum over the basis is its value at any index. -/
theorem sum_kdim {M : Type*} [AddCommMonoid M] (hk : s.kdim = 1) (f : Fin s.kdim → M) (i₀ : Fin s.kdim) :
    ∑ i, f i = f i₀ := by
  rw [Finset.sum_eq_single i₀ (fun b _ hb => absurd (fin_kdim_eq hk b i₀) hb) (fun h => absurd (Finset.mem_univ _) h)]

/-- **The action checks of Section 43 for the reference `ℂ`.** -/
theorem actionChecks_of_scalarRef (hs : ScalarRef s A) : s.ActionChecks A := by
  have hk := hs.kdim
  have i₀ : Fin s.kdim := ⟨0, by omega⟩
  refine ⟨fun i => ?_, fun i j => ?_, ?_, fun i j => ?_, fun i m n => ?_, fun i m n => ?_, fun g _ => ?_⟩
  · rw [regL_eq_one hs, Matrix.conjTranspose_one]
  · rw [regL_eq_one hs, regL_eq_one hs, one_mul, trace_one_kdim hk, ite_eq_left (fin_kdim_eq hk i j)]
  · rw [sum_kdim hk _ i₀, regL_eq_one hs, one_mul]
  · rw [regL_eq_one hs, regL_eq_one hs, one_mul, sum_kdim hk _ i₀, cst_eq_one hs, regL_eq_one hs, one_smul]
  · rw [regL_eq_one hs, cst_eq_one hs, Matrix.one_apply, ite_eq_left (fin_kdim_eq hk m n)]
  · rw [regR_eq_one hs, cst_eq_one hs, Matrix.one_apply, ite_eq_left (fin_kdim_eq hk m n)]
  · refine ⟨fun i j => ?_, ?_, fun i => ?_, fun i j => ?_, ?_, fun i => ?_, fun i j => ?_⟩
    · rw [letL_eq_one hs, letL_eq_one hs, one_mul, sum_kdim hk _ i₀, cst_eq_one hs, letL_eq_one hs, one_smul]
    · rw [sum_kdim hk _ i₀, regL_eq_one hs, trace_one_kdim hk, letL_eq_one hs, one_smul]
    · rw [letL_eq_one hs, Matrix.conjTranspose_one]
    · rw [letR_eq_one hs, letR_eq_one hs, one_mul, sum_kdim hk _ i₀, cst_eq_one hs, letR_eq_one hs, one_smul]
    · rw [sum_kdim hk _ i₀, regL_eq_one hs, trace_one_kdim hk, letR_eq_one hs, one_smul]
    · rw [letR_eq_one hs, Matrix.conjTranspose_one]
    · rw [letL_eq_one hs, letR_eq_one hs]

/-- **No checks of the symmetry without symmetric letters** (Lemma 43.1). -/
theorem symChecks_of_nsym (hn : s.nsym = 0) : s.SymChecks A := by
  intro y Ms _ φ hφ
  simp [Shape.symF, hn] at hφ

/-- **A header identity holds at every assignment.** -/
theorem pairHolds_headerPair (s' : Shape) (Λ : ℕ → FM) (n : ℕ) : PairHolds s' Λ (headerPair n) :=
  ⟨0, 0, fid 0, fid 0, rfl, rfl, rfl⟩

end SymPlGH.Decision.Even.Exist
