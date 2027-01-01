module

public import SymPlGH.Even.Direct.TrackCarriedOwner
public import SymPlGH.Even.Direct.Cut.CutKeySegsC2

/-!
# The positions carried by a recipe and their members, leaf by leaf

See Lemmas 14.34 and 14.36. The member reads of the carried positions of a recipe are
those of its leaves, in order (`passCarriedReads_leaves`); the positions carried by a recipe are those of its leaves,
every leaf from the number of variables of the expressions of the leaves before it (`withOffs`,
`passCarriedS_leaves`), the number of variables of the expression of a recipe being the sum over its leaves
(`nVars_recipeC_leaves`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

local notation "Recipe" => SymPlGH.Record.Direct.Expr

namespace CutGraph

section Leaves

variable {L : ExactFieldPresentation} {R : RecordDatum L} (NT : NodeTables R.signature) (ws : WordProgram)
  (ra : ℕ → ℕ) (cutsAt : ℕ → List (ℕ × ℕ × ℕ × ℕ)) (segs : ℕ → List (ℕ × Bool × Bool × ℕ))

/-- **The number of variables of the expression of a recipe is the sum over its leaves.** -/
theorem nVars_recipeC_leaves : ∀ r : Recipe,
    nVars (recipeC NT ws ra cutsAt r) = ((leavesOf r).map fun e => nVars (recipeC NT ws ra cutsAt e)).sum
  | .comp f g => by
      rw [nVars_recipeC_comp, show leavesOf (.comp f g) = leavesOf f ++ leavesOf g from rfl, List.map_append,
        List.sum_append, ← nVars_recipeC_leaves f, ← nVars_recipeC_leaves g]
  | .tensor f g => by
      rw [nVars_recipeC_tensor, show leavesOf (.tensor f g) = leavesOf f ++ leavesOf g from rfl, List.map_append,
        List.sum_append, ← nVars_recipeC_leaves f, ← nVars_recipeC_leaves g]
  | .coupon _ _ _ => by simp [leavesOf]
  | .identity _ => by simp [leavesOf]
  | .cup _ => by simp [leavesOf]
  | .cap _ => by simp [leavesOf]

/-- **The positions carried by a recipe are those of its leaves**, every leaf from the number of variables of the
expressions of the leaves before it. -/
theorem passCarriedS_leaves : ∀ (r : Recipe) (o : ℕ),
    passCarriedS NT ws ra cutsAt segs r o =
      (withOffs (fun e => nVars (recipeC NT ws ra cutsAt e)) (leavesOf r) o).flatMap fun eo =>
        passCarriedS NT ws ra cutsAt segs eo.1 eo.2
  | .comp f g, o => by
      rw [show leavesOf (.comp f g) = leavesOf f ++ leavesOf g from rfl, withOffs_append, List.flatMap_append,
        ← passCarriedS_leaves f o, ← nVars_recipeC_leaves, ← passCarriedS_leaves g]
      rfl
  | .tensor f g, o => by
      rw [show leavesOf (.tensor f g) = leavesOf f ++ leavesOf g from rfl, withOffs_append, List.flatMap_append,
        ← passCarriedS_leaves f o, ← nVars_recipeC_leaves, ← passCarriedS_leaves g]
      rfl
  | .coupon _ _ _, o => by simp [leavesOf, withOffs]
  | .identity _, o => by simp [leavesOf, withOffs]
  | .cup _, o => by simp [leavesOf, withOffs]
  | .cap _, o => by simp [leavesOf, withOffs]

end Leaves

section Reads

variable {L : ExactFieldPresentation} {R : RecordDatum L} (NT : NodeTables R.signature) (Dd : ReplayDeco)
  (p : MacroState)

/-- **The member reads of the carried positions of a recipe are those of its leaves.** -/
theorem passCarriedReads_leaves : ∀ r : Recipe,
    passCarriedReads NT Dd p r = (leavesOf r).flatMap (passCarriedReads NT Dd p)
  | .comp f g => by
      rw [show leavesOf (.comp f g) = leavesOf f ++ leavesOf g from rfl, List.flatMap_append,
        ← passCarriedReads_leaves f, ← passCarriedReads_leaves g]
      rfl
  | .tensor f g => by
      rw [show leavesOf (.tensor f g) = leavesOf f ++ leavesOf g from rfl, List.flatMap_append,
        ← passCarriedReads_leaves f, ← passCarriedReads_leaves g]
      rfl
  | .coupon _ _ _ => by simp [leavesOf]
  | .identity _ => by simp [leavesOf]
  | .cup _ => by simp [leavesOf]
  | .cap _ => by simp [leavesOf]

end Reads

end CutGraph

end SymPlGH.Record.Direct
