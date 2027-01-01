module

public import SymPlGH.Problem.Marked.MarkedRectangularOperator
public import SymPlGH.Core.ProjectiveFrame

/-!
# Reading an exact two-shore cut

When two placed operators are glued, assignments outside the
intermediate shore word contribute zero. Compressing through
a complete typed numbering therefore commutes with the contraction.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open SymPlGH
open scoped BigOperators Classical Matrix

variable {l r a b c : ℕ} {P : Presentation l r} {R : ResiduePalette P}

namespace MarkedRectangularOperator

variable {u : Fin a → Bool} {v : Fin b → Bool} {w : Fin c → Bool}
  {p : Fin a → R.PortCurrent} {q : Fin b → R.PortCurrent} {s : Fin c → R.PortCurrent}
  (G : MarkedRectangularOperator R u v p q)

/-- The table vanishes at an output on the wrong shore. -/
theorem table_eq_zero_of_wrong_output (x : Fin a → Fin l ⊕ Fin r)
    (y : Fin b → Fin l ⊕ Fin r) (wrong : ¬ ∀ j, shoreSide (y j) = v j) :
    G.table y x = 0 := by
  unfold table ResidueBoundaryGadget.tensor
  rw [Matrix.of_apply, ite_eq_right]
  intro fits
  apply wrong
  intro j
  simpa only [operatorContour,Fin.append_right] using fits (Fin.natAdd a j)

/-- The typed read of a serial seam sums only the valid intermediate
assignments. There is no factor for the unused combined-domain states. -/
theorem table_series_submatrix {X I Y : Type*} [Fintype I]
    (H : MarkedRectangularOperator R v w q s)
    (input : X → Fin a → Fin l ⊕ Fin r) (middle : I ↪ (Fin b → Fin l ⊕ Fin r))
    (output : Y → Fin c → Fin l ⊕ Fin r)
    (complete : ∀ pins, (∀ j, shoreSide (pins j) = v j) → pins ∈ Set.range middle) :
    (G.series H).table.submatrix output input =
      H.table.submatrix output middle * G.table.submatrix middle input := by
  rw [table_series]
  ext y x
  let term (j : Fin b → Fin l ⊕ Fin r) := H.table (output y) j * G.table j (input x)
  let valid := (Finset.univ : Finset I).map middle
  have restrict : (∑ j ∈ valid, term j) = ∑ j, term j := by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro j _ outside
    have wrong : ¬ ∀ i, shoreSide (j i) = v i := by
      intro fits
      obtain ⟨k, rfl⟩ := complete j fits
      exact outside (Finset.mem_map.mpr ⟨k,Finset.mem_univ _,rfl⟩)
    change H.table (output y) j * G.table j (input x) = 0
    rw [G.table_eq_zero_of_wrong_output _ j wrong, mul_zero]
  change (∑ j, term j) = ∑ k, term (middle k)
  rw [← restrict,Finset.sum_map]

end MarkedRectangularOperator

namespace ResidueBoundaryGadget

/-- Restricting a family of actual fixed-word tensors to a code
preserves finite projective type. The zero ray is kept if a read vanishes. -/
theorem finite_linearRead_rays {n : ℕ} {word : Fin n → Bool}
    {I A : Type*} [AddCommGroup A] [Module P.field.K A]
    (G : I → ResidueBoundaryGadget R word)
    (read : ((Fin n → Fin l ⊕ Fin r) → P.field.K) →ₗ[P.field.K] A)
    (finite : (rays R word).Finite) :
    (projectiveRay P.field.K '' Set.range (fun i => read (G i).tensor)).Finite := by
  let tensors := Set.range (fun i => (G i).tensor)
  have finiteTensors : (projectiveRay P.field.K '' tensors).Finite := by
    apply (finite.insert ⊥).subset
    rintro _ ⟨f,⟨i,rfl⟩,rfl⟩
    change projectiveRay P.field.K (G i).tensor ∈ insert ⊥ (rays R word)
    by_cases live : (G i).tensor ≠ 0
    · exact Set.mem_insert_of_mem _ ⟨G i,live,rfl⟩
    · rw [not_ne_iff.mp live,projectiveRay_zero]
      exact Set.mem_insert _ _
  apply (finite_projectiveRay_image P.field.K read tensors finiteTensors).subset
  rintro _ ⟨x,⟨i,rfl⟩,rfl⟩
  exact ⟨_,⟨_,⟨i,rfl⟩,rfl⟩,rfl⟩

end ResidueBoundaryGadget
end SymPlGH.TwoSorted
