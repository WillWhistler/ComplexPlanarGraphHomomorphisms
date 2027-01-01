module

public import SymPlGH.Paper.Section14PlusWrapChooseCode

/-!
# Lemma 14.36 at the table of `D⁺`: the directions of the codes of the fold

The directions of the expansion extended by the zero row at the last index (the convention of `dirCodeSucc`,
`Fin (r + 1)`), and the directions of the codes of the fold laid out by `plusCodeDir`: every direction of the list is
the direction of a code (`plusCodeDir_range_succ`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

section Layout

variable {nP r' : ℕ} {V : Type} [Zero V]

/-- **A list of directions extended by the zero row** at the last index. -/
def plusDirsSucc {n : ℕ} (dirs : Fin n → V) (i : Fin (n + 1)) : V :=
  if h : i.val < n then dirs ⟨i.val, h⟩ else 0

/-- The extended list at an index of the list. -/
theorem plusDirsSucc_castSucc {n : ℕ} (dirs : Fin n → V) (i : Fin n) : plusDirsSucc dirs i.castSucc = dirs i := by
  simp [plusDirsSucc]

/-- **Every direction of the list is the direction of a code of the fold**: at the layout `plusCodeDir` of the codes by
the directions extended by the zero row. -/
theorem plusCodeDir_range_succ {n : ℕ} (dirs : Fin n → V) (hD : (n + 1) * nP ≤ r') (hP : 0 < nP) :
    Set.range dirs ⊆ Set.range (plusCodeDir (r' := r') hP (Nat.succ_pos n) (plusDirsSucc dirs)) := by
  rintro _ ⟨i, rfl⟩
  refine ⟨Fin.castLE hD (finProdFinEquiv (i.castSucc, (⟨0, hP⟩ : Fin nP))), ?_⟩
  have hv : (Fin.castLE hD (finProdFinEquiv (i.castSucc, (⟨0, hP⟩ : Fin nP)))).val = nP * i.val := by
    simp only [Fin.val_castLE, finProdFinEquiv_apply_val, Fin.val_castSucc, Nat.zero_add]
  have hlt : nP * i.val < (n + 1) * nP := by
    rw [Nat.mul_comm (n + 1)]; exact Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_of_lt i.isLt) hP
  unfold plusCodeDir
  rw [← plusDirsSucc_castSucc dirs i]
  congr 1
  ext
  simp only [hv, Nat.mod_eq_of_lt hlt, Nat.mul_div_cancel_left _ hP, Fin.val_castSucc]

end Layout

end SymPlGH.Paper.Section14Record
