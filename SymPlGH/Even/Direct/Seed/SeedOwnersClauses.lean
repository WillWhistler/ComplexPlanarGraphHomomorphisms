module

public import SymPlGH.Even.Direct.Seed.SeedOwners
public import SymPlGH.Even.Direct.NodeClauses

/-!
# The clauses of the old nodes of the seed on their blocks

Theorem 14.10 and Lemma 14.23. The old nodes of the seed state with
every owner on its own block are the vertex states, junctions and edge coupons of the entrance with their words moved
(`SeedPlan.mem_ownerOld`, `SeedPlan.ownerOld_recipe`). They read old coupons only and have no cup factor, so they
satisfy the node clauses the fusion reads (`SeedPlan.ownerOld_nodeClauses`) and avoid every label no owner writer
reads (`SeedPlan.ownerOld_nodesAvoid`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner

/-- A moved recipe has no cup factor when the recipe has none. -/
theorem noCupFactors_shiftWords {r : Expr} (o : ℕ) (h : NoCupFactors r) : NoCupFactors (r.shiftWords o) := by
  intro vb va J₀ e
  cases r with
  | comp f J =>
      cases f with
      | tensor vb₀ va₀ =>
          simp only [Expr.shiftWords, Expr.comp.injEq, Expr.tensor.injEq] at e
          obtain ⟨⟨rfl, rfl⟩, rfl⟩ := e
          obtain ⟨hb, ha⟩ := h vb₀ va₀ J rfl
          refine ⟨fun w hw => ?_, fun w hw => ?_⟩
          · cases vb₀ <;> simp only [Expr.shiftWords, reduceCtorEq] at hw
            exact hb _ rfl
          · cases va₀ <;> simp only [Expr.shiftWords, reduceCtorEq] at hw
            exact ha _ rfl
      | _ => simp [Expr.shiftWords] at e
  | _ => simp [Expr.shiftWords] at e

variable {K' : Type} [Field K'] [StarRing K'] {T : ReplayTable K'}
  {Fld : Type} [Field Fld] {ι : Fld →+* K'} {block : ℕ → ℕ → Fld} {field : Bool → ℕ → ℕ → Fld}
  {E : EntranceCoupons T ι block field} {nm : ℕ → ℕ → ℕ}

/-- **The old nodes of the seed state** are the owners of the seed drawing, each with its recipe moved to its block. -/
theorem SeedPlan.mem_ownerOld {S : SeedPlan} {v : MacroVertex} (hv : v ∈ S.ownerOld T E nm) :
    ∃ (k : ℕ) (hk : k < (S.nodes T E nm).length) (r : Expr), (S.nodes T E nm)[k].1 = .inr r ∧
      v = (.inr (r.shiftWords (copyBase (seedProgram T E).length E.fixedWords.length k)), (S.nodes T E nm)[k].2) := by
  obtain ⟨hv, hright⟩ := List.mem_filter.mp hv
  obtain ⟨k, hk, rfl⟩ := mem_mapIdx_ownerAt hv
  refine ⟨k, hk, ?_⟩
  rcases hu : (S.nodes T E nm)[k] with ⟨l | r, ps⟩
  · have : (S.state T E nm).1.2.2[k] = (S.nodes T E nm)[k] := rfl
    rw [ownerAt_isRight, this, hu] at hright
    cases hright
  · exact ⟨r, rfl, by
      have : (S.state T E nm).1.2.2[k] = (S.nodes T E nm)[k] := rfl
      rw [this, hu]
      rfl⟩

/-- **The recipes of the old nodes of the seed state** are the fixed recipes of the entrance, moved. -/
theorem SeedPlan.ownerOld_recipe {S : SeedPlan} {v : MacroVertex} (hv : v ∈ S.ownerOld T E nm) :
    ∃ (r : Expr) (o : ℕ), v.1 = .inr (r.shiftWords o) ∧
      ((∃ s n, r = E.vnode s n) ∨ (∃ s j, r = E.jn s j) ∨ r = E.edge) := by
  obtain ⟨k, hk, r, hr, rfl⟩ := SeedPlan.mem_ownerOld hv
  exact ⟨r, _, rfl, S.nodes_recipe _ (List.getElem_mem hk) r hr⟩

/-- **The old nodes of the seed state read old coupons only.** -/
theorem SeedPlan.ownerOld_old (S : SeedPlan) : ∀ v ∈ S.ownerOld T E nm, ∀ recipe, v.1 = .inr recipe →
    ∀ l ∈ recipe.labels, l ∈ T.oldLabels := by
  intro v hv recipe hrec l hl
  obtain ⟨r, o, hr, kind⟩ := SeedPlan.ownerOld_recipe hv
  rw [hr, Sum.inr.injEq] at hrec
  subst hrec
  rw [Expr.labels_shiftWords] at hl
  rcases kind with ⟨s, n, rfl⟩ | ⟨s, j, rfl⟩ | rfl
  · exact E.vnodeLabels s n l hl
  · exact E.jnLabels s j l hl
  · exact E.edgeLabels l hl

/-- **The old nodes of the seed state avoid a label read by no owner writer.** -/
theorem SeedPlan.ownerOld_nodesAvoid {l₀ : ℕ} (free : T.OwnerFree l₀) (S : SeedPlan) :
    NodesAvoid l₀ (S.ownerOld T E nm) :=
  NodesAvoid.of_old S.ownerOld_old free.old

/-- **The clauses of the old nodes of the seed state** (for Lemma 14.13): owners on old coupons without cup factors. -/
theorem SeedPlan.ownerOld_nodeClauses (S : SeedPlan) (ws : WordProgram) : T.NodeClauses ws (S.ownerOld T E nm) := by
  refine ⟨fun l₀ free => S.ownerOld_nodesAvoid free, fun v hv hvac => ?_, fun v hv vb va J₀ hr => ?_⟩
  · obtain ⟨r, o, hr, -⟩ := SeedPlan.ownerOld_recipe hv
    obtain ⟨s, l, -, hl⟩ := hvac
    rw [hr] at hl
    cases hl
  · obtain ⟨r, o, hr', kind⟩ := SeedPlan.ownerOld_recipe hv
    rw [hr', Sum.inr.injEq] at hr
    have nocup : NoCupFactors r := by
      rcases kind with ⟨s, n, rfl⟩ | ⟨s, j, rfl⟩ | rfl
      · exact noCupFactors_of_normal (E.vnodeNormal s n)
      · exact noCupFactors_of_normal (E.jnNormal s j)
      · exact noCupFactors_of_normal E.edgeNormal
    obtain ⟨hb, ha⟩ := noCupFactors_shiftWords o nocup vb va J₀ hr
    exact ⟨fun w hw => absurd hw (hb w), fun w hw => absurd hw (ha w)⟩

end SymPlGH.Record.Direct
