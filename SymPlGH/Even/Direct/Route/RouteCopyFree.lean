module

public import SymPlGH.Even.Direct.Route.RouteIslandLeafShapes
public import SymPlGH.Even.Direct.Route.RouteTyped
public import SymPlGH.Even.Direct.RetireOwner

/-!
# The owner recipes of the route hold no COPY coupon

See Section 14 (the COPY of the rails) and Lemmas 14.20, 14.22, 14.23 and 14.37.

COPY is a coupon of list `1` of the physical drawing; no owner recipe of a shape of the route holds it at list `1`
(`routeRecipeShape_copyFree`): the completed owners of the entrance hold occurrences, of list `0`; the owner of a
retired island holds its vacuum, of list `0`, the coupons of the island shapes and the decoders of its grafts, none of
them physical (`ReplayTable.islandLabel_apart`, `decodersApart`); a junction holds none; an unglued owner adds an old
current cup; and the owner the fusion writes holds the coupons of its nodes, the transport, the adjoint products and
the vacua of currents, none of them COPY. The fused case runs through the normal form of the fusion with the leaf test
of COPY and no decoder test (`leafPatternOf_fusedOwner`): an expression whose leaves follow decoder steps of no decoder
label has no leaf (`triples_of_leafPatternOf_none`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner

/-- **With no decoder label, an expression whose leaves follow decoder steps has no leaf.** -/
theorem triples_of_leafPatternOf_none {leafL : ℕ → Bool} :
    ∀ r : Expr, LeafPatternOf (fun _ => false) leafL r → ∀ c ∈ recipeTriples r, leafL c.1 = false
  | .coupon l s t, h, c, hc => by
      rw [recipeTriples, List.mem_singleton] at hc
      rw [hc]
      exact h
  | .identity _, _, c, hc => absurd hc List.not_mem_nil
  | .cup _, _, c, hc => absurd hc List.not_mem_nil
  | .cap _, _, c, hc => absurd hc List.not_mem_nil
  | .comp f g, h, c, hc => by
      rcases h with ⟨hf, hg⟩ | ⟨_, _, _, _, _, _, _, _, _, hd, -⟩
      · rcases List.mem_append.mp hc with hc | hc
        · exact triples_of_leafPatternOf_none f hf c hc
        · exact triples_of_leafPatternOf_none g hg c hc
      · exact absurd hd Bool.false_ne_true
  | .tensor f g, h, c, hc => by
      rcases List.mem_append.mp hc with hc | hc
      · exact triples_of_leafPatternOf_none f h.1 c hc
      · exact triples_of_leafPatternOf_none g h.2 c hc

/-- The coupons of a recipe of occurrences are of list `0`. -/
theorem occTreeShape_listOne {listOne decoder : ℕ → Bool} :
    ∀ e : Expr, e.OccTreeShape listOne decoder → ∀ c ∈ recipeTriples e, listOne c.1 = false
  | .coupon _ _ _, he, c, hc => by
      rw [recipeTriples, List.mem_singleton] at hc
      rw [hc]
      exact he.1
  | .identity _, _, c, hc => absurd hc List.not_mem_nil
  | .cup _, he, _, _ => he.elim
  | .cap _, _, c, hc => absurd hc List.not_mem_nil
  | .comp f g, he, c, hc => by
      rcases List.mem_append.mp hc with hc | hc
      · exact occTreeShape_listOne f he.1 c hc
      · exact occTreeShape_listOne g he.2 c hc
  | .tensor f g, he, c, hc => by
      rcases List.mem_append.mp hc with hc | hc
      · exact occTreeShape_listOne f he.1 c hc
      · exact occTreeShape_listOne g he.2 c hc

section Shapes

variable {K : Type} [Field K] [StarRing K] {T : ReplayTable K} {X : T.FoldedExtraction} {listOne decoder : ℕ → Bool}

/-- **No owner recipe of a shape of the route holds a COPY coupon of list `1`**
(Lemmas 14.22, 14.23 and 14.37 and Section
14): when no transport, adjoint product or vacuum of a current is COPY. -/
theorem routeRecipeShape_copyFree (htl : T.transportLabel ≠ T.L.copy) (hpa : ∀ L R, X.productAdjoint L R ≠ T.L.copy)
    (hvo : ∀ N, X.vacuumOf N ≠ T.L.copy) {r : Expr} (h : RouteRecipeShape T X listOne decoder r) :
    ∀ c ∈ recipeTriples r, listOne c.1 = true → c.1 ≠ T.L.copy := by
  have hne : ∀ l, l ≠ T.L.copy → (listOne l && decide (l = T.L.copy)) = false := fun l hl => by
    simp [hl]
  have hzero : ∀ l, listOne l = false → (listOne l && decide (l = T.L.copy)) = false := fun l hl => by
    simp [hl]
  have key : LeafPatternOf (fun _ => false) (fun l => listOne l && decide (l = T.L.copy)) r := by
    induction h with
    | occTree hocc =>
        rename_i r'
        exact leafPatternOf_of_free r' fun c hc => hzero _ (occTreeShape_listOne r' hocc c hc)
    | island s e ω src tgt ta ea ws ad N chartL gs hω hgs =>
        refine leafPatternOf_comp (leafPatternOf_islandVacua s (hzero _ hω))
          (leafPatternOf_of_free _ fun c hc => hne _ ?_)
        have hl : c.1 ∈ (islandJE ta ea ws T.islandLabel (T.L.strand s) ad N chartL gs).labels := by
          rw [← recipeTriples_fst]
          exact List.mem_map_of_mem hc
        rcases islandJE_labels ta ea ws T.islandLabel (T.L.strand s) ad N chartL gs c.1 hl with
          h | h | h | ⟨_, h⟩ | ⟨_, h⟩ | ⟨g, hg, h⟩
        · rw [h]; exact (T.islandLabel_apart _).2.1
        · rw [h]; exact (T.islandLabel_apart _).2.1
        · rw [h]; exact (T.islandLabel_apart _).2.1
        · rw [h]; exact (T.islandLabel_apart _).2.1
        · rw [h]; exact (T.islandLabel_apart _).2.1
        · intro he
          exact (T.decodersApart s _ (he ▸ h ▸ hgs g hg)).2.1 rfl
    | junction e₀ w => exact leafPatternOf_comp (leafPatternOf_tensor trivial trivial) trivial
    | unglueLast _ hκ ih =>
        rcases ih with ⟨⟨hb, -⟩, hJ⟩ | ⟨_, _, _, _, _, _, _, _, _, hd, -⟩
        · exact leafPatternOf_comp (leafPatternOf_tensor hb trivial)
            (leafPatternOf_tensor hJ (leafPatternOf_cupSnake (hne _ fun he => T.physicalLabels.1 (he ▸ hκ))))
        · exact absurd hd Bool.false_ne_true
    | unglueFirst _ hκ ih =>
        rcases ih with ⟨⟨-, ha⟩, hJ⟩ | ⟨_, _, _, _, _, _, _, _, _, hd, -⟩
        · exact leafPatternOf_comp (leafPatternOf_tensor trivial ha)
            (leafPatternOf_tensor (leafPatternOf_cupSnake (hne _ fun he => T.physicalLabels.1 (he ▸ hκ))) hJ)
        · exact absurd hd Bool.false_ne_true
    | fused m O IO Bd hcoup _ _ _ _ ih =>
        exact ReplayTable.FoldedExtraction.leafPatternOf_fusedOwner (hne _ htl) (fun L R => hne _ (hpa L R))
          (fun N => hne _ (hvo N)) m O IO Bd (fun v hv l hl => hzero _ (hcoup v hv l hl)) ih
  intro c hc hL he
  have := triples_of_leafPatternOf_none r key c hc
  rw [hL, he] at this
  exact absurd this (by simp)

end Shapes

end SymPlGH.Record.Direct
