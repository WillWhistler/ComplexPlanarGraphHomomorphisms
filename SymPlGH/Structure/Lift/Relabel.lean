module

public import SymPlGH.Structure.Lift.Tests

/-!
# Renumbering the colours of a lifted table

Lemmas 20.5 and 45.3: the lift is defined up to the order
of the copies. `liftedTable_relabel`: renumbering the rows and the columns
of a table keeps `LiftedTable`. `exists_relabel_of_card`: two copy maps with
the same fibre sizes differ by a renumbering of the copies.
-/

@[expose] public section

namespace SymPlGH.Structure

open scoped BigOperators

variable {l r l' r' : ℕ}

/-- Two maps with the same kernel have images of the same size. -/
theorem card_image_eq_of_kernel {α β γ : Type*} [Fintype α] [DecidableEq β] [DecidableEq γ]
    (f : α → β) (g : α → γ) (h : ∀ x y, f x = f y ↔ g x = g y) :
    (Finset.univ.image f).card = (Finset.univ.image g).card := by
  classical
  refine Finset.card_bij (fun b hb => g (Classical.choose (Finset.mem_image.1 hb)))
    (fun b hb => Finset.mem_image_of_mem _ (Finset.mem_univ _)) ?_ ?_
  · intro b hb b' hb' he
    have e1 := (Classical.choose_spec (Finset.mem_image.1 hb)).2
    have e2 := (Classical.choose_spec (Finset.mem_image.1 hb')).2
    rw [← e1, ← e2]
    exact (h _ _).2 he
  · intro c hc
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hc
    refine ⟨f x, Finset.mem_image_of_mem _ (Finset.mem_univ _), ?_⟩
    have e1 := (Classical.choose_spec (Finset.mem_image.1 (Finset.mem_image_of_mem f (Finset.mem_univ x)))).2
    exact (h _ _).1 e1

variable (A : Fin l → Fin r → ℂ) (σ : Fin l ≃ Fin l') (τ : Fin r ≃ Fin r')

/-- The renumbered table. -/
def relabelTable : Fin l' → Fin r' → ℂ := fun i j => A (σ.symm i) (τ.symm j)

/-- Relabelling commutes with transposition. -/
theorem transpose_relabelTable :
    transposeTable (relabelTable A σ τ) = relabelTable (transposeTable A) τ σ := rfl

/-- Relabelling preserves row proportionality. -/
theorem rowsProportional_relabel (i i' : Fin l') :
    RowsProportional (relabelTable A σ τ) i i' ↔ RowsProportional A (σ.symm i) (σ.symm i') := by
  constructor
  · rintro ⟨c, hc, h⟩
    exact ⟨c, hc, fun y => by simpa [relabelTable] using h (τ y)⟩
  · rintro ⟨c, hc, h⟩
    exact ⟨c, hc, fun j => h _⟩

/-- Relabelling preserves row class sizes. -/
theorem rowClassSize_relabel (i : Fin l') :
    rowClassSize (relabelTable A σ τ) i = rowClassSize A (σ.symm i) := by
  classical
  unfold rowClassSize
  rw [← Finset.card_map σ.symm.toEmbedding]
  congr 1
  ext x
  simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
    Equiv.toEmbedding_apply, rowsProportional_relabel]
  constructor
  · rintro ⟨i', h, rfl⟩; exact h
  · intro h; exact ⟨σ x, by simpa using h, by simp⟩

/-- Relabelling preserves the number of row classes. -/
theorem rowClassCount_relabel : rowClassCount (relabelTable A σ τ) = rowClassCount A := by
  classical
  unfold rowClassCount
  have h1 : (Finset.univ.image (rowRep A)).card =
      (Finset.univ.image (fun i : Fin l' => rowRep A (σ.symm i))).card := by
    congr 1
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨fun ⟨y, hy⟩ => ⟨σ y, by simpa using hy⟩, fun ⟨i, hi⟩ => ⟨_, hi⟩⟩
  rw [h1]
  refine card_image_eq_of_kernel _ _ fun i i' => ?_
  rw [← rowsProportional_iff_rowRep_eq, ← rowsProportional_iff_rowRep_eq, rowsProportional_relabel]

/-- Relabelling preserves torsion of twin ratios. -/
theorem twins_relabel (h : RowTwinRatiosTorsion A) : RowTwinRatiosTorsion (relabelTable A σ τ) := by
  intro i i' c hrow
  exact h (σ.symm i) (σ.symm i') c fun y => by simpa [relabelTable] using hrow (τ y)

/-- **Renumbering keeps the lifted property.** -/
theorem liftedTable_relabel (h : LiftedTable A) : LiftedTable (relabelTable A σ τ) := by
  obtain ⟨hl, hr, hz, hrow, hcol, ⟨hcount, hrank⟩, htw, htwT, c, hc, hph⟩ := h
  have hl' : 0 < l' := by rw [← Fintype.card_fin l', ← Fintype.card_congr σ]; simpa using hl
  have hr' : 0 < r' := by rw [← Fintype.card_fin r', ← Fintype.card_congr τ]; simpa using hr
  refine ⟨hl', hr', fun i j => hz _ _, fun i i' => ?_, fun j j' => ?_, ⟨?_, ?_⟩,
    twins_relabel A σ τ htw, ?_, c, hc, fun i j => hph _ _⟩
  · rw [rowClassSize_relabel, rowClassSize_relabel]; exact hrow _ _
  · rw [transpose_relabelTable, rowClassSize_relabel, rowClassSize_relabel]; exact hcol _ _
  · rw [rowClassCount_relabel, transpose_relabelTable, rowClassCount_relabel]; exact hcount
  · have : Matrix.of (relabelTable A σ τ) = (Matrix.of A).submatrix σ.symm τ.symm := rfl
    rw [this, Matrix.rank_submatrix, rowClassCount_relabel]
    exact hrank
  · rw [transpose_relabelTable]; exact twins_relabel _ τ σ htwT

/-- **Copy maps with the same fibre sizes differ by a renumbering.** -/
theorem exists_relabel_of_card {N N' : ℕ} (e : Fin N → Fin l) (e' : Fin N' → Fin l)
    (h : ∀ x, Fintype.card {i // e i = x} = Fintype.card {i // e' i = x}) :
    ∃ π : Fin N ≃ Fin N', ∀ i, e' (π i) = e i :=
  ⟨Equiv.ofFiberEquiv fun x => Fintype.equivOfCardEq (h x), Equiv.ofFiberEquiv_map _⟩

end SymPlGH.Structure
