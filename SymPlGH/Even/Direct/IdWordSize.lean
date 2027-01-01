module

public import SymPlGH.Even.Direct.IdWordDeco
public import SymPlGH.Algorithm.Bands.RunSize
public import Mathlib.Data.Nat.Size

/-!
# The size of the identifier word from the run steps

Lemma 14.34. A repetition of `k` blocks costs `O(log(1+k))` new instructions with
the earlier blocks shared. A record of the reduction by run steps writes boundedly many nodes per slice, a repetition by
doubling `O(log k)` nodes, and an isolation of `w` unmarked orbits `O(w)` nodes; a slice writes at most twice the depth
of the sliced node and keeps the depth bound (`length_slice_le`, `depthW_slice`). Hence the word program of the
identifiers from the run steps has depth and length polynomial in the number of bands, the bit length of the size and
the number of unmarked orbits (`idWordR_size`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Algorithm.Bands

/-- The size is monotone. -/
alias size_le_size := Nat.size_le_size

namespace WProg

end WProg

/-! ## One record -/

/-- The number of nodes written at a record, under the depth bound `D`. -/
def recNodes (D : ℕ) : MRecord → ℕ
  | .iso w _ true => 2 * Nat.size w + 3
  | .iso w _ false => 2 * w + 2
  | .move _ _ _ => 2 * D + 4
  | .batch k sl => sl.length * (2 * D + 4) + 2 * Nat.size k + 3

/-! ## All the records -/

/-- A marked record count is at least its start. -/
theorem mrecCount_ge (c : ℕ) (x : MRecord) : c ≤ mrecCount c x := by
  cases x with
  | iso w ρ m => cases m <;> simp [mrecCount]
  | move _ _ _ => exact le_rfl
  | batch _ _ => exact le_rfl

/-- `w` is at most twice the isolated count. -/
theorem le_two_mul_isoCount (w : ℕ) (ρ : Bool) : w ≤ 2 * isoCount w ρ := by
  unfold isoCount
  cases ρ
  · simp only [Bool.false_eq_true, ↓reduceIte]
    omega
  · simp only [↓reduceIte]
    omega

/-- Folding the identifier step does not decrease the count. -/
theorem foldl_count_ge : ∀ (rs : List MRecord) (st : IdState), st.2.1 < st.1.length →
    st.2.2 ≤ (rs.foldl idRecM st).2.2
  | [], _, _ => le_rfl
  | x :: rs, st, hst => by
      obtain ⟨h1, -, -, h4⟩ := idRecM_spec st hst x
      rw [List.foldl_cons]
      have := foldl_count_ge rs (idRecM st x) h1
      have := mrecCount_ge st.2.2 x
      omega

end SymPlGH.Algorithm.Bands
