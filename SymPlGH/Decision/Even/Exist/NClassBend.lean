module

public import SymPlGH.Decision.Even.Exist.NativeClass

/-!
# Bending a leg of a member of a native class

Section 42 (binary and nullary COPY and their bends; re-rooting a strip at `l` gives the
opposite strip; a tree is a finite plane tree with bends allowed). The flat matrices of a native
class are closed under composition and Kronecker products, so a cup of two letters bends a leg: for the cup `C` of
the letters `ℓ'`, `ℓ` (a member from the empty word with the coordinate entries `[a = b]`) and a member `F` from
`ℓ X` to `Y`, the matrix `M(a·|Y| + y, x) = F(y, a·|X| + x)`, the first input leg of `F` bent to the first output
leg, is a member from `X` to `ℓ' Y` (`NClass.mem_bendL`): it is `(1_{ℓ'} ⊗ F)(C ⊗ 1_X)`.

The entries of products and Kronecker products of flat matrices at row-major indices (`fmul_lt`, `fkron_rm`,
`fadj_lt`, `fid_lt`) carry the calculation.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Decision.Even.Exist

open SymPlGH.Decision.Compile Finset
open scoped BigOperators

section FM

variable {A B : FM}

/-- If `a < m` and `b < n`, then `a n + b < m n`. -/
theorem rm_lt {a b n m : ℕ} (ha : a < m) (hb : b < n) : a * n + b < m * n := by nlinarith

/-- Inside the box, the entry of a flat product is the sum of the products of entries. -/
theorem fmul_lt {r n c i j : ℕ} (hi : i < r) (hj : j < c) :
    fmul r n c A B i j = ∑ k ∈ range n, A i k * B k j := by
  simp only [fmul, hi, hj, and_self, ite_true]

/-- Inside the box, the entry of a flat Kronecker product at row-major indices is the product of
    entries. -/
theorem fkron_rm {r₁ c₁ r₂ c₂ i₁ i₂ j₁ j₂ : ℕ} (hi₁ : i₁ < r₁) (hi₂ : i₂ < r₂) (hj₁ : j₁ < c₁) (hj₂ : j₂ < c₂) :
    fkron r₁ c₁ r₂ c₂ A B (i₁ * r₂ + i₂) (j₁ * c₂ + j₂) = A i₁ j₁ * B i₂ j₂ := by
  simp only [fkron, rm_lt hi₁ hi₂, rm_lt hj₁ hj₂, and_self, ite_true, LetterFamily.rowmajor_div hi₂,
    LetterFamily.rowmajor_mod hi₂, LetterFamily.rowmajor_div hj₂, LetterFamily.rowmajor_mod hj₂]

/-- Inside the box, the entry of a flat Kronecker product at indices given in row-major form is the
    product of entries. -/
theorem fkron_eq {r₁ c₁ r₂ c₂ i j i₁ i₂ j₁ j₂ : ℕ} (hi : i = i₁ * r₂ + i₂) (hj : j = j₁ * c₂ + j₂) (hi₁ : i₁ < r₁)
    (hi₂ : i₂ < r₂) (hj₁ : j₁ < c₁) (hj₂ : j₂ < c₂) : fkron r₁ c₁ r₂ c₂ A B i j = A i₁ j₁ * B i₂ j₂ := by
  subst hi hj
  exact fkron_rm hi₁ hi₂ hj₁ hj₂

/-- Inside the box, the flat adjoint has the conjugate transposed entries. -/
theorem fadj_lt {r c i j : ℕ} (hi : i < c) (hj : j < r) : fadj r c A i j = star (A j i) := by
  simp only [fadj, hi, hj, and_self, ite_true]

/-- Inside the box, the flat identity has entries `1` on the diagonal and `0` elsewhere. -/
theorem fid_lt {n i j : ℕ} (hj : j < n) : fid n i j = if i = j then 1 else 0 := by
  by_cases h : i = j
  · subst h; simp [fid, hj]
  · simp [fid, h]

/-- The contraction of a bend: the triple sum of the identity, the cup and the identity. -/
theorem sum_bend_delta {d n : ℕ} (G : ℕ → ℂ) {a j : ℕ} (ha : a < d) (hj : j < n) :
    (∑ k₁ ∈ range d, ∑ k₂ ∈ range d, ∑ k₃ ∈ range n,
      (if a = k₁ then (1 : ℂ) else 0) * G (k₂ * n + k₃) * ((if k₁ = k₂ then 1 else 0) * (if k₃ = j then 1 else 0))) =
      G (a * n + j) := by
  rw [Finset.sum_eq_single a (fun k₁ _ h => Finset.sum_eq_zero fun k₂ _ => Finset.sum_eq_zero fun k₃ _ => by
      rw [ite_eq_right (show ¬ (a = k₁) from fun e => h e.symm), zero_mul, zero_mul])
      (fun h => absurd (mem_range.2 ha) h)]
  rw [Finset.sum_eq_single a (fun k₂ _ h => Finset.sum_eq_zero fun k₃ _ => by
      rw [ite_eq_right (show ¬ (a = k₂) from fun e => h e.symm), zero_mul, mul_zero])
      (fun h => absurd (mem_range.2 ha) h)]
  rw [Finset.sum_eq_single j (fun k₃ _ h => by rw [ite_eq_right (show ¬ (k₃ = j) from h), mul_zero, mul_zero])
    (fun h => absurd (mem_range.2 hj) h)]
  simp

end FM

namespace NClass

variable {sz : ELtr → ℕ} (N : NClass sz)

/-- **Bending the first input leg of a member to the first output leg through a cup** (Section 42):
when `C` is the cup of the letters `ℓ'`, `ℓ`, a member from the empty word with the entries `[a = b]`, the matrix
`M(a·|Y| + y, x) = F(y, a·|X| + x)` is a member from `X` to `ℓ' Y` whenever `F` is a member from `ℓ X` to `Y`. -/
theorem mem_bendL {ℓ ℓ' : ELtr} {X Y : List ELtr} {F C M : FM}
    (hF : F ∈ N.N (ℓ :: X) Y) (hC : C ∈ N.N [] [ℓ', ℓ]) (hsz : sz ℓ' = sz ℓ)
    (hCv : ∀ a < sz ℓ, ∀ b < sz ℓ, C (a * sz ℓ + b) 0 = if a = b then 1 else 0)
    (hbox : Boxed (sz ℓ * eszL sz Y) (eszL sz X) M)
    (hM : ∀ a < sz ℓ, ∀ y < eszL sz Y, ∀ x < eszL sz X, M (a * eszL sz Y + y) x = F y (a * eszL sz X + x)) :
    M ∈ N.N X (ℓ' :: Y) := by
  have K₁ : _ ∈ N.N X (ℓ' :: ℓ :: X) := N.kron hC (N.id X)
  have K₂ := N.kron (N.id [ℓ']) hF
  have K := N.comp K₁ K₂
  have e₁ : eszL sz ([ℓ'] ++ Y) = sz ℓ * eszL sz Y := by rw [eszL_append, eszL_cons, eszL_nil, mul_one, hsz]
  have e₂ : eszL sz (ℓ' :: ℓ :: X) = sz ℓ * (sz ℓ * eszL sz X) := by rw [eszL_cons, eszL_cons, hsz]
  have e₄ : eszL sz [ℓ'] = sz ℓ := by rw [eszL_cons, eszL_nil, mul_one, hsz]
  have e₅ : eszL sz (ℓ :: X) = sz ℓ * eszL sz X := eszL_cons sz ℓ X
  have e₆ : eszL sz [ℓ', ℓ] = sz ℓ * sz ℓ := by rw [eszL_cons, eszL_cons, eszL_nil, mul_one, hsz]
  have e₇ : eszL sz ([] : List ELtr) = 1 := rfl
  rw [e₁, e₂, e₄, e₅, e₆, e₇] at K
  have hMK : M = fmul (sz ℓ * eszL sz Y) (sz ℓ * (sz ℓ * eszL sz X)) (eszL sz X)
      (fkron (sz ℓ) (sz ℓ) (eszL sz Y) (sz ℓ * eszL sz X) (fid (sz ℓ)) F)
      (fkron (sz ℓ * sz ℓ) 1 (eszL sz X) (eszL sz X) C (fid (eszL sz X))) := by
    refine Boxed.ext hbox (boxed_fmul _ _ _ _ _) fun i hi j hj => ?_
    obtain ⟨a, y, ha, hy, rfl⟩ : ∃ a y, a < sz ℓ ∧ y < eszL sz Y ∧ i = a * eszL sz Y + y :=
      ⟨i / eszL sz Y, i % eszL sz Y, div_lt_of_lt_mul' hi, Nat.mod_lt _ (pos_of_lt_mul_right hi),
        (Nat.div_add_mod' i _).symm⟩
    rw [hM a ha y hy j hj, fmul_lt hi hj, sum_range_mul]
    simp_rw [sum_range_mul]
    rw [← sum_bend_delta (fun m => F y m) ha hj]
    refine Finset.sum_congr rfl fun k₁ hk₁ => Finset.sum_congr rfl fun k₂ hk₂ => Finset.sum_congr rfl fun k₃ hk₃ => ?_
    have h₁ := mem_range.1 hk₁
    have h₂ := mem_range.1 hk₂
    have h₃ := mem_range.1 hk₃
    rw [fkron_rm ha hy h₁ (rm_lt h₂ h₃), fid_lt h₁,
      fkron_eq (i₁ := k₁ * sz ℓ + k₂) (i₂ := k₃) (j₁ := 0) (j₂ := j) (by ring) (by ring) (rm_lt h₁ h₂) h₃
        Nat.one_pos hj, hCv k₁ h₁ k₂ h₂, fid_lt hj]
  rw [hMK]
  exact K

end NClass

end SymPlGH.Decision.Even.Exist
