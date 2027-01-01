module

public import SymPlGH.Even.Direct.TD.TDStripProg
public import SymPlGH.Even.Direct.Route.RouteIslandLabels

/-!
# The labels of the local maps of the island cores as a program

Lemma 14.37, at the lifts of the letters (Section 14): the probe walk at the lifts tests the blocks of a core on
their labels, the closure and the local labels reading their local maps. These labels are a fixed
finite table over the labels of the core list (`routeLocLP`,
`routeLocLP_run`), as the strip labels are (`routeStripLP`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Record.Direct.CompileProg (NB BB)

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K) (lab : IslandShape → ℕ)

/-- **The closure and local labels of the route as a program**: the table of the closure and the local labels of the
core kinds over the labels of the core list. -/
def routeLocLP : Program ℕ Bool NB BB :=
  stripLP ((coreList T lab).map Prod.fst)
    (fun l => coreCloseL (routeCoreOf T lab) l || coreLocalL (routeCoreOf T lab) l)

/-- **The program reads the closure and the local labels** (the hypothesis `hlocL` of the island hook). -/
theorem routeLocLP_run (l : ℕ) :
    (routeLocLP T lab).run l = (coreCloseL (routeCoreOf T lab) l || coreLocalL (routeCoreOf T lab) l) := by
  refine stripLP_run _ _ (fun l' hl' => ?_) l
  cases hk : routeCoreOf T lab l' with
  | none => simp [coreCloseL, coreLocalL, hk] at hl'
  | some k => exact List.mem_map.mpr ⟨(l', k), coreKindAt_mem hk, rfl⟩

end SymPlGH.Record.Direct
