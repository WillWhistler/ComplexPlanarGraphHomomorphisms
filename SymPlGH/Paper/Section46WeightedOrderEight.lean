module

public import SymPlGH.Paper.Section46WeightedTensor
public import SymPlGH.Paper.Section46WeightedRaw

/-!
# The colour sum on the concentric graphs for the order-eight matrix
-/

@[expose] public section
noncomputable section
namespace SymPlGH.Paper.MatchgateCycles.Weighted

open Matrix
open scoped Classical

variable {k : ℕ}

/-- Four parallel radial edges impose no restriction in the order-eight model. -/
theorem c8_fourth_entry (x y : Fin 8) : (c8Complex x y)^4 = 1 := by
  have h : ∀ a b, c8Mat a b ^ 4 = 1 := by decide +kernel
  change GaussianInt.toComplex (c8Mat x y) ^ 4 = 1
  rw [← map_pow, h, map_one]

/-- Each sector has one distinguished row with an additional edge. -/
def c8Sector (i : Fin (k+1)) :=
  spinSector (k := k) c8Complex (fun j => if j.val = i.val then 9 else 8)

theorem c8Sector_eq (i : Fin (k+1)) :
    c8Sector i = rowTensor (fun j : Fin (k+1) => c8Complex ^ (if j.val = i.val then 9 else 8 : ℕ)) := by
  have he : radial (k := k) c8Complex = fun _ => (1 : ℂ) := by
    funext x
    simp [radial, c8_fourth_entry]
  rw [c8Sector, spinSector, he, Matrix.diagonal_one, Matrix.one_mul]

theorem product_c8Sector (w : List (Fin (k+1))) :
    (w.map c8Sector).prod = rowTensor (fun a => c8Complex ^ (8 * w.length + w.count a)) := by
  induction w with
  | nil => simp only [List.map_nil, List.prod_nil, List.length_nil, mul_zero, List.count_nil,
      add_zero, pow_zero, rowTensor_one]
  | cons i w ih =>
    rw [List.map_cons, List.prod_cons, ih, c8Sector_eq, rowTensor_mul]
    congr 1
    funext a
    rw [← pow_add, List.length_cons, List.count_cons]
    congr 1
    by_cases hi : a = i
    · subst a
      simp
      omega
    · simp only [Fin.val_inj, hi, ↓reduceIte, beq_iff_eq, Ne.symm hi]
      omega

/-- Direct computation of the cyclic colour sum with the four radial edges at
each link included in the transfer. -/
theorem trace_spin_c8 (w : List (Fin (k+1))) :
    (w.map c8Sector).prod.trace = rawRowTarget w := by
  rw [product_c8Sector, rowTensor_trace, rawRowTarget]

end SymPlGH.Paper.MatchgateCycles.Weighted

