module

public import SymPlGH.Problem.Native.NativeChoiChannelPlacement

/-!
# The full physical chart of a native channel cut

The complete colour numbering gives a coordinate inclusion.
Wrong-shore assignments vanish on either side of the placed
operator, so the square read determines its full table.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open SymPlGH
open scoped Matrix Classical

variable {I B : Type}

/-- Include the numbered physical colours into the full label
space of a cut. -/
def physicalPinChart [DecidableEq B] (f : I ↪ B) : Matrix B I ℂ :=
  Matrix.of fun x i => if x = f i then 1 else 0

variable [DecidableEq B] [DecidableEq I] (f : I ↪ B)

/-- The physical pin chart restricted to the pins is the identity. -/
theorem physicalPinChart_read : (physicalPinChart f).submatrix f id = 1 := by
  ext i j
  simp only [physicalPinChart,Matrix.submatrix_apply,Matrix.of_apply,id_eq,Matrix.one_apply,f.injective.eq_iff]

/-- The physical pin chart is an isometry. -/
theorem physicalPinChart_isometry [Fintype B] : (physicalPinChart f)ᴴ * physicalPinChart f = 1 := by
  ext i j
  have term (x : B) : star (physicalPinChart f x i) * physicalPinChart f x j =
      if x = f i then physicalPinChart f (f i) j else 0 := by
    by_cases same : x = f i
    · subst x
      simp [physicalPinChart]
    · simp [physicalPinChart,same]
  simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,term,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  simp only [physicalPinChart,Matrix.of_apply,Matrix.one_apply,f.injective.eq_iff]

omit [DecidableEq I] in
private theorem physicalPinChart_row_zero (x : B) (outside : x ∉ Set.range f) (i : I) :
    physicalPinChart f x i = 0 := by
  simp [physicalPinChart,show x ≠ f i from fun eq => outside ⟨i,eq.symm⟩]

variable [Fintype I]

omit [DecidableEq I] in
private theorem chartSandwich_read {J D : Type} [Fintype J] [DecidableEq D]
    (g : J ↪ D) (T : Matrix J I ℂ) (j : J) (i : I) :
    (physicalPinChart g * T * (physicalPinChart f)ᴴ) (g j) (f i) = T j i := by
  have first (k : I) : (physicalPinChart g * T) (g j) k = T j k := by
    simp only [Matrix.mul_apply,physicalPinChart,Matrix.of_apply,g.injective.eq_iff,
      ite_mul,one_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,ite_true]
  rw [Matrix.mul_apply]
  simp_rw [first]
  simp only [Matrix.conjTranspose_apply,physicalPinChart,Matrix.of_apply,
    f.injective.eq_iff,apply_ite,star_one,star_zero,mul_one,mul_zero,
    Finset.sum_ite_eq,Finset.mem_univ,ite_true]

namespace MarkedRectangularOperator

variable {l r a b : ℕ} {P : Presentation l r} {R : ResiduePalette P}

/-- A mistyped assignment on the input interval also gives zero. -/
theorem table_eq_zero_of_wrong_input {u : Fin a → Bool} {v : Fin b → Bool}
    {p : Fin a → R.PortCurrent} {q : Fin b → R.PortCurrent}
    (G : MarkedRectangularOperator R u v p q)
    (x : Fin a → Fin l ⊕ Fin r) (y : Fin b → Fin l ⊕ Fin r)
    (wrong : ¬ ∀ j, shoreSide (x j) = u j) : G.table y x = 0 := by
  unfold table ResidueBoundaryGadget.tensor
  rw [Matrix.of_apply,ite_eq_right]
  intro fits
  apply wrong
  intro j
  simpa only [operatorContour,Fin.append_left,Function.comp_apply,Fin.rev_rev]
    using fits (Fin.castAdd b j.rev)

/-- Complete typed cut numberings recover the full rectangular table.
Assignments outside the two numberings have the wrong shore. -/
theorem table_map_numberedSupport
    {J K : Type} [Fintype J] [Fintype K]
    {u : Fin a → Bool} {v : Fin b → Bool} {p : Fin a → R.PortCurrent} {q : Fin b → R.PortCurrent}
    (G : MarkedRectangularOperator R u v p q)
    (input : J ↪ (Fin a → Fin l ⊕ Fin r)) (output : K ↪ (Fin b → Fin l ⊕ Fin r))
    (completeIn : ∀ x, (∀ j, shoreSide (x j) = u j) → x ∈ Set.range input)
    (completeOut : ∀ y, (∀ j, shoreSide (y j) = v j) → y ∈ Set.range output)
    (embed : P.field.K →+* ℂ) (T : Matrix K J ℂ) (s : P.field.K)
    (read : (G.table.submatrix output input).map embed = embed s • T) :
    G.table.map embed = embed s • (physicalPinChart output * T * (physicalPinChart input)ᴴ) := by
  ext y x
  by_cases out : y ∈ Set.range output
  · obtain ⟨i,rfl⟩ := out
    by_cases inp : x ∈ Set.range input
    · obtain ⟨j,rfl⟩ := inp
      have h := congrFun (congrFun read i) j
      change embed (G.table (output i) (input j)) = embed s * T i j at h
      change embed (G.table (output i) (input j)) =
        embed s * (physicalPinChart output * T * (physicalPinChart input)ᴴ) (output i) (input j)
      rwa [chartSandwich_read]
    · have zero : (physicalPinChart output * T * (physicalPinChart input)ᴴ) (output i) x = 0 := by
        simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,physicalPinChart_row_zero input x inp,
          star_zero,mul_zero,Finset.sum_const_zero]
      simp only [Matrix.map_apply,G.table_eq_zero_of_wrong_input x _ (fun typed => inp (completeIn x typed)),
        map_zero,Matrix.smul_apply,zero,smul_zero]
  · have zero : (physicalPinChart output * T * (physicalPinChart input)ᴴ) y x = 0 := by
      simp only [Matrix.mul_apply,physicalPinChart_row_zero output y out,zero_mul,Finset.sum_const_zero]
    simp only [Matrix.map_apply,G.table_eq_zero_of_wrong_output _ y (fun typed => out (completeOut y typed)),
      map_zero,Matrix.smul_apply,zero,smul_zero]

end MarkedRectangularOperator

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {side : Bool} (colour : I ↪ (Fin l ⊕ Fin r)) (embed : P.field.K →+* ℂ)

local notation "pins" => physicalChannelNumbering colour
local notation "K" => physicalPinChart pins
local notation "hostWord" => MarkedRectangularOperator.neutralChannelWord side

omit [DecidableEq I] in
/-- A complete native numbering gives the full supported read
from the original square read at the physical host. -/
theorem nativeChannelTable_support
    (complete : ∀ x, shoreSide x = side → x ∈ Set.range colour)
    (G : MarkedRectangularOperator R hostWord hostWord (fun _ => 0) (fun _ => 0))
    (T : Matrix (I×I) (I×I) ℂ) (s : P.field.K)
    (read : (G.table.submatrix pins pins).map embed = embed s • T) :
    G.table.map embed = embed s • (K*T*Kᴴ) := by
  exact G.table_map_numberedSupport pins pins
    (physicalChannelNumbering_complete colour complete) (physicalChannelNumbering_complete colour complete)
    embed T s read

end SymPlGH.TwoSorted
