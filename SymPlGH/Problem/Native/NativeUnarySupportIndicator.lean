module

public import SymPlGH.Problem.Placed.PlacedUnaryPalette

/-!
# Neutral indicators of actual unary supports
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.TwoSorted.SelectedUnary

open SymPlGH.TwoSorted.UnmarkedUnary (Colour)
open scoped Classical

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} {side : Bool}
  (U : SelectedUnary R side)

/-- Identify a fixed number of copies of the original unary. Its
common root order gives the exact support indicator, and a multiple
of the shore order cancels its original compensated current. -/
theorem exists_neutralSupportIndicator
    (finite : (ResidueBoundaryGadget.rays R (fun _ : Fin 1 => side)).Finite) :
    Nonempty (PlacedUnaryField R side 0
      (fun x => if U.gadget.tensor (fun _ => x.val) = 0 then 0 else 1)) := by
  obtain ⟨period,positive,roots⟩ := U.exists_normalizedRoots finite
  let count := period * R.shoreOrder side
  let word := List.replicate count ()
  let grade := fun _ : Unit => U.grade
  let table := fun _ : Unit => U.normalized
  have neutral : (word.map grade).sum = 0 := by
    change (List.replicate count () |>.map grade).sum = 0
    rw [List.map_replicate,List.sum_replicate,nsmul_eq_mul]
    simp only [count,Nat.cast_mul,ZMod.natCast_self,mul_zero,zero_mul]
  have indicator (x : Colour l r side) : (word.map (fun i => table i x)).prod =
      if U.gadget.tensor (fun _ => x.val) = 0 then 0 else 1 := by
    simp only [word,List.map_replicate,List.prod_replicate,table]
    obtain ⟨zero,root | root⟩ := roots x
    · rw [ite_eq_left (zero.mp root),root,zero_pow (Nat.mul_pos positive (R.shoreOrder_pos side)).ne']
    · have live : U.gadget.tensor (fun _ => x.val) ≠ 0 := by
        intro killed
        have normalizedZero := zero.mpr killed
        rw [normalizedZero,zero_pow positive.ne'] at root
        exact zero_ne_one root
      dsimp only [count]
      rw [ite_eq_right live,pow_mul,root,one_pow]
  let original := PlacedUnaryField.ofWordFamily grade table (fun _ => U.placement) word
  exact ⟨neutral ▸ (funext indicator) ▸ original⟩

end SymPlGH.TwoSorted.SelectedUnary
