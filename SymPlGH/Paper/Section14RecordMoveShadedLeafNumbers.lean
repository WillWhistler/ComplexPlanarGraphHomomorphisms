module

public import SymPlGH.Paper.Section14RecordMoveShadedLeafBudget
public import SymPlGH.Paper.Section14RecordMoveShadedLeafClose
public import SymPlGH.Paper.Section14RecordMoveShadedLeafHubCount
public import SymPlGH.Paper.Section14RecordMoveWBPieces

/-!
# The numbers of the record after the shaded doubled leaf (proof of Lemma 14.23)

The record after the shaded doubled leaf has the exponent `q - 1`, four darts fewer, at most `75|G| + 29` more
program nodes and `228|G| + 74` more expression nodes, no more tree leaves and readout leaves, and corner leaves
and vertices together half its darts (`shadedLeafOp_numbers`; in the final digon no dart and no tree is left).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH SymPlGH.NativeOwner SymPlGH.Source
open SymPlGH.Decision.Even.Open hiding stackOn StripStack
open SymPlGH.Paper.Section14OpenUnmarked

variable {Kt : OpenKit} {K : RecordKit} {letters : List ℕ} {decs : Bool → List ℕ}
  {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ} {Dt : Type} [Fintype Dt] [DecidableEq Dt]
  {K₀ : RecordKit} {Kt₀ : OpenKit} {letters₀ : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}

theorem Record.trees_nil {r : Record} (hv : r.vertexTrees = []) (hs : r.stretches = []) : r.trees = [] := by
  simp [Record.trees, hv, hs]

/-- **The numbers of the record after the shaded doubled leaf.** -/
theorem shadedLeafOp_numbers (ops : KitFormOps K₀ Kt₀ letters₀ bank Gen)
    (test : Bool × RTree × WordProgram → Option ℕ) (scale : ℕ → ℕ) {r r' : Record} {nm : Naming}
    {e : Dt ≃ Fin r.graph.count} {st : OState Dt} (hd : DenotesE Kt K r nm e st) (hu : UInv Kt letters decs PM st)
    (hrun : RunInv K r) {d : ℕ} (ha : Applies r .shadedLeaf d) (hop : shadedLeafOpAt ops test scale r d = some r')
    {v w : ℕ} (hq : r.graph.count ≤ 4 * r.q) (hc : 2 * (r.treeCorners + r.vertexTrees.length) = r.graph.count)
    (hce : r.graph.count ≤ 2 * w) (hr : 4 * r.treeReadouts + r.graph.count ≤ 4 * v + 2 * w)
    (hfin : r.graph.slFinal d = true → r'.graph.count = 0) :
    r'.q + 1 = r.q ∧ r'.graph.count + 4 = r.graph.count ∧
      r'.programNodes ≤ r.programNodes + 75 * (v + w) + 29 ∧
      r'.exprNodes ≤ r.exprNodes + 228 * (v + w) + 74 ∧
      r'.treeReadouts ≤ r.treeReadouts ∧ r'.treeLeaves ≤ r.treeLeaves ∧
      2 * (r'.treeCorners + r'.vertexTrees.length) = r'.graph.count := by
  have h := slShape_of_denotes hd hu hrun ha
  obtain ⟨-, hg, hq', -, hcase⟩ := shadedLeafOp_some ops test scale hop
  have hcnt : r'.graph.count + 4 = r.graph.count := by rw [hg]; exact slCode_count hd ha
  obtain ⟨hcx, hcy⟩ := sl_hub_counts hd hu ha
  obtain ⟨y, hy, -, hyd⟩ := leafAt_of_applies hd ha
  obtain ⟨-, ⟨hL, hR, -⟩, -⟩ := hd
  have eL : ∀ z, (e (st.S.left z)).val = r.graph.L (e z) := hL
  have eR : ∀ z, (e (st.S.right z)).val = r.graph.R (e z) := hR
  have hLR : r.graph.L (r.graph.R d) = r.graph.R (r.graph.L d) := ha.2.2.2.1
  have hne : d ≠ r.graph.R (r.graph.L d) := by
    intro h'
    obtain ⟨-, -, d₃, -⟩ := leaf_darts_distinct (st := st) hy.1
    apply d₃
    apply e.injective
    apply Fin.ext
    rw [eR, eL, hyd]
    exact h'
  have hlg := Record.treeLeaves_le_gsize hc hce hr
  obtain ⟨hp, hx⟩ := shadedLeafOp_budget ops test scale hop h hrun.normal hrun.keyed hLR hne hcx hcy hlg
  have hle := Record.treeLeaves_eq' r
  have hle' := Record.treeLeaves_eq' r'
  refine ⟨by rw [hq']; omega, hcnt, hp, hx, ?_⟩
  rcases hcase with ⟨hf, -, hv, hs, -⟩ | ⟨hf, hv, hs⟩
  · have ht := Record.trees_nil hv hs
    have h0 := hfin hf
    have hR' : r'.treeReadouts = 0 := by unfold Record.treeReadouts; rw [ht]; rfl
    have hC' : r'.treeCorners = 0 := by unfold Record.treeCorners; rw [ht]; rfl
    refine ⟨by omega, by omega, ?_⟩
    rw [hC', hv, h0]; rfl
  · have hc' : if r.graph.slSide d then
        (r.sbParts d).vx.1.2.cornerNames.count (r.graph.sbCname (r.graph.sbP d)) = 1
      else (r.sbParts d).vy.1.2.cornerNames.count (r.graph.sbCname (r.graph.sbQ d)) = 1 := by
      cases hsd : r.graph.slSide d
      · simp only [Bool.false_eq_true, ↓reduceIte]
        exact hcy (by unfold DartCode.slClosedY; simp [hsd, hf])
      · simp only [↓reduceIte]
        exact hcx (by unfold DartCode.slClosedX; simp [hsd, hf])
    obtain ⟨t₁, t₂, t₃⟩ := sl_tallies h hf hc' hv hs
    refine ⟨t₂, by omega, by omega⟩

end SymPlGH.Paper.Section14Record
