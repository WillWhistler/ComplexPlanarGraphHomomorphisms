module

public import SymPlGH.Even.Direct.CarriedNodes
public import SymPlGH.Even.Direct.Route.RouteTyped

/-!
# The typing of carried nodes

See Section 14. A node written at the listed types stays so when a later
move carries it: the same kind, the same port words, the word program extended (`nodeTypedAt_carried`). So the nodes
hypothesis of `routeTyped_of_nodes` composes along the steps of a writer (`carriedTyped_trans`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- **A node written at the listed types stays so when it is carried** (Lemma 14.34). -/
theorem nodeTypedAt_carried (R : RouteTyping) (d d' : Macro) (more : WordProgram) (ext : d'.1 = d.1 ++ more)
    (v v' : MacroVertex) (h : NodeTypedAt T R d v) (kind : v'.1 = v.1) (ports : portWords d' v' = portWords d v)
    (inside : ∀ recipe, v.1 = .inr recipe → recipe.Within d.1.length) : NodeTypedAt T R d' v' := by
  obtain ⟨h₁,h₂⟩ := h
  refine ⟨fun l hl hlo => ?_,fun recipe hr => ?_⟩
  · have := h₁ l (kind ▸ hl) hlo
    show (([] : Word),portWords d' v') ∈ R.types l ∧ _
    rw [ports]; exact this
  · have hr' : v.1 = .inr recipe := kind.symm.trans hr
    obtain ⟨⟨tp,src,tgt⟩,tri⟩ := h₂ recipe hr'
    have w := Expr.words_append d.1 more recipe (inside recipe hr')
    have carried : ∀ a ∈ recipe.addresses, d'.1.word a = d.1.word a := fun a ha => by
      rw [ext]; exact WordProgram.word_append _ _ (addresses_lt _ recipe (inside recipe hr') a ha)
    refine ⟨?_,fun c hc => ?_⟩
    · show RecipeTyped d'.1 recipe (portWords d' v')
      rw [ports,ext]
      exact ⟨typed_append d.1 more recipe (inside recipe hr') tp,w.1.trans src,w.2.trans tgt⟩
    · have a := recipeTriples_addresses recipe c hc
      obtain ⟨t1,t2,t3,t4,t5,t6,t7⟩ := tri c hc
      rw [carried _ a.1,carried _ a.2]
      exact ⟨t1,t2,t3,t4,t5,fun h => by rw [ext]; exact (t6 h).append more,t7⟩



end SymPlGH.Record.Direct
