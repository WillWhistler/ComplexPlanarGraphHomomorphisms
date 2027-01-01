module

public import SymPlGH.Paper.Section14OpenUnmarkedStrip
public import SymPlGH.Decision.Even.Open.StateM2Regions
public import SymPlGH.Decision.Even.Open.StateWBSplit
public import SymPlGH.Decision.Even.Open.Names

/-!
# The value with the map of an inner white face changed off its valid index lists (Lemma 14.11)

The value of a state sums the legs over their ranges, and the legs read in an inner white face are legs of the state;
so the map of an inner white face is read only at valid index lists of the word of its legs, and changing it off them
keeps the value (`value_withDisk_of_valid`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Open
open SymPlGH.Paper.Section14OpenUnmarked

variable {D : Type} [Fintype D] [DecidableEq D]

/-- An index list in the ranges of the letters of its names is valid. -/
theorem valid_map_of_lt {dim : ℕ → ℕ} {ltr : ℕ → Letter} {ℓ : ℕ → ℕ} :
    ∀ L : List ℕ, (∀ n ∈ L, ℓ n < dim (ltr n).1) → Valid dim (L.map ltr) (L.map ℓ)
  | [], _ => List.Forall₂.nil
  | n :: L, h => List.Forall₂.cons (h n List.mem_cons_self)
      (valid_map_of_lt L fun m hm => h m (List.mem_cons_of_mem _ hm))

variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ}

/-- **The value with the map of an inner white face changed off its valid index lists** is the value. -/
theorem value_withDisk_of_valid {s : OState D} (inv : StateInv Kt letters decs PM s) {ds : List D}
    {R' : List ℕ → ℂ}
    (hR : ∀ w ∈ s.whites, w.ds = ds → ∀ l, Valid Kt.dim ((itemLegs (s.deco.reading ds)).map s.ltr) l →
      R' l = w.R l) (m₁ m₂ : ℕ) :
    (s.withDisk ds R').value Kt m₁ m₂ = s.value Kt m₁ m₂ := by
  unfold OState.value Frame.value
  refine sumVars_congr _ _ _ _ _ fun κ => ?_
  refine sumVars_congr_on _ _ _ _ _ fun ℓ hv => ?_
  have hreg : (s.withDisk ds R').frame.regionProd ℓ = s.frame.regionProd ℓ := by
    unfold Frame.regionProd
    show ((s.whites.map fun w => if w.ds = ds then (⟨ds, R'⟩ : WRec D) else w).map
      fun w => w.R ((itemLegs (s.deco.reading w.ds)).map ℓ)).prod = _
    rw [List.map_map]
    refine congrArg List.prod (List.map_congr_left fun w hw => ?_)
    simp only [Function.comp_apply]
    by_cases hd : w.ds = ds
    · rw [if_pos hd]
      subst hd
      refine hR w hw rfl _ (valid_map_of_lt _ fun n hn => hv.1 n ?_)
      exact inv.reading_legs (List.mem_append_left _ (List.mem_map.mpr ⟨w, hw, rfl⟩)) n hn
    · rw [if_neg hd]; rfl
  unfold Frame.integrand
  rw [hreg]
  rfl

end SymPlGH.Paper.Section14Record
