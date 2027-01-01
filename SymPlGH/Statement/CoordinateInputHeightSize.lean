module

public import SymPlGH.Statement.CoordinateVariableProductSize

/-!
# Input coordinate height versus exact field-word size

The coordinate height is a convenient arithmetic bound. Its binary size
must be paid for by the encoded field value when the value comes from a
problem instance.
-/

@[expose] public section

namespace SymPlGH.Statement

open SymPlGH.Complexity.Structured
open scoped Classical

/-- The binary size of a finite supremum is at most the common bound on the sizes. -/
theorem size_finset_sup_le {ι : Type*} (s : Finset ι)
    (f : ι → ℕ) (bound : ℕ)
    (hbound : ∀ i ∈ s, Nat.size (f i) ≤ bound) :
    Nat.size (s.sup f) ≤ bound := by
  classical
  apply Nat.size_le.mpr
  have hsub : 2 ^ bound - 1 < 2 ^ bound :=
    Nat.sub_lt (pow_pos (by decide : 0 < 2) _) (by decide)
  apply lt_of_le_of_lt (Finset.sup_le ?_) hsub
  intro i hi
  have hsize := Nat.lt_size_self (f i)
  have hpower := Nat.pow_le_pow_right
    (by omega : 0 < 2) (hbound i hi)
  omega

/-- The binary size of a maximum is the maximum of the binary sizes. -/
theorem size_max (left right : ℕ) :
    Nat.size (max left right) = max (Nat.size left) (Nat.size right) := by
  rcases le_total left right with h | h
  · rw [max_eq_right h, max_eq_right (Nat.size_le_size h)]
  · rw [max_eq_left h, max_eq_left (Nat.size_le_size h)]

/-- The binary size of the coordinate height of a value is at most its encoded size plus two. -/
theorem Presentation.coordinateHeight_size_le_fieldSize
    {d : ℕ} (P : Presentation d) (x : P.K) :
    Nat.size (P.coordinateHeight (P.coordinates x)) ≤
      P.bitEncoding.size x + 2 := by
  let S := P.bitEncoding.size x
  have hentry (q : ℚ) (hq : q ∈ P.coordinateValues x) :
      Nat.size (ratHeight q) ≤ S := by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hq
    exact (heightSize_le_rationalSize _).trans
      (P.coordinate_size_le_fieldSize x i)
  have hsup := size_sup_ratHeight_le
    (P.coordinateValues x) S hentry
  have hsum := natBitEncoding_size_add_le 1
    ((Finset.univ : Finset (Fin P.dimension)).sup
      (fun i => ratHeight (P.coordinates x i)))
  simp only [natBitEncoding_size_eq_natSize] at hsum
  have heq :
      (P.coordinateValues x).sup ratHeight =
      (Finset.univ : Finset (Fin P.dimension)).sup
        (fun i => ratHeight (P.coordinates x i)) := by
    simp only [Presentation.coordinateValues, Finset.sup_image,
      Function.comp_def]
  rw [heq] at hsup
  change Nat.size (1 +
    (Finset.univ : Finset (Fin P.dimension)).sup
      (fun i => ratHeight (P.coordinates x i))) ≤ _
  have hsize1 : Nat.size 1 = 1 := by decide
  rw [hsize1] at hsum
  dsimp [S] at *
  omega

end SymPlGH.Statement
