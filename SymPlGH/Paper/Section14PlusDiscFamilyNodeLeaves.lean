module

public import SymPlGH.Paper.Section14PlusDiscLetterMap
public import SymPlGH.Paper.Section14RecordPlusRunsChainSeedWalk
public import SymPlGH.Paper.Section14RecordPlusRunsStarts
public import SymPlGH.Paper.Section14RecordPlusEntryPrivIslandPos

/-!
# Excluding leaf steps in a subexpression (Lemma 14.36)

A crossing or reader step starts at a leaf of its own kind. A position
containing no such leaf can therefore meet only steps along bands.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

/-- A leaf of the root in the interval of a subexpression is a leaf of that subexpression. -/
theorem PosAt.leaf_of_range {n : ℕ} {S : CouponSignature n} {c t : CExpr S} {o i vb : ℕ}
    (hp : PosAt c t o i vb) {e : ℕ × CExpr S} (he : e ∈ leavesFrom c 0)
    (hlo : o ≤ e.1) (hhi : e.1 < o + leafCount t) : e ∈ leavesFrom t o := by
  have h : e.1 ∈ (leavesFrom t o).map Prod.fst := by
    rw [leavesFrom_fst, List.mem_range'_1]
    exact ⟨hlo, hhi⟩
  obtain ⟨e', he', hf⟩ := List.mem_map.mp h
  exact leavesFrom_eq_of_fst (leavesFrom_posAt hp e' he') he hf ▸ he'

/-- A step inside a region with no crossing, reader or singleton selection must be a band. -/
theorem noLeafStepAt {L : ExactFieldPresentation} {R₀ : RecordDatum L}
    {ws : WordProgram} {passes : ℕ → ℕ × Bool → ℕ × Bool → ℕ → Prop}
    {c t : CExpr R₀.signature} {o i vb : ℕ} {st : FlowStep} {x z : ℕ × ℕ}
    (hp : PosAt c t o i vb)
    (hleaves : ∀ e ∈ leavesFrom t o, (∀ l s u, e.2 ≠ .table l s u) ∧
      (∀ a, e.2 ≠ .read a) ∧ (∀ a, e.2 ≠ .select [a]))
    (hs : StepJoins ws passes c st x z) (hnb : ∀ k j, st ≠ .band k j)
    (hlo : o ≤ x.1) (hhi : x.1 < o + leafCount t) : False := by
  cases st with
  | band k j => exact hnb k j rfl
  | cross b j =>
      obtain ⟨l, s, u, h, -, -, rfl, -⟩ := hs
      exact (hleaves _ (hp.leaf_of_range h hlo hhi)).1 l s u rfl
  | read b =>
      obtain ⟨⟨a, h⟩, rfl, -⟩ := hs
      rcases h with h | h
      · exact (hleaves _ (hp.leaf_of_range h hlo hhi)).2.1 a rfl
      · exact (hleaves _ (hp.leaf_of_range (freeSelects_sub c 0 _ h) hlo hhi)).2.2 a rfl


end SymPlGH.Paper.Section14Record
