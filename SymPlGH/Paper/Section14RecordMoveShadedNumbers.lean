module

public import SymPlGH.Paper.Section14RecordMoveShadedCornersCases

/-!
# The numbers of the record after the shaded bigon (Lemma 14.9(a), Lemma 14.23)

The shaded bigon on records with its forms (`Record.sbF`) removes the four darts of the bigon and one shaded face, two
corner leaves and no readout leaf, and writes at most `40|G| + 13` program nodes and `78|G| + 26` expression nodes
(`sbF_numbers`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Source SymPlGH.Source.Permutation
open SymPlGH.Decision.Even.Open hiding stackOn StripStack
open SymPlGH.Paper.Section14OpenUnmarked

variable {Kt : OpenKit} {K : RecordKit} {letters : List ℕ} {decs : Bool → List ℕ}
  {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ}

/-- **The shaded bigon removes four darts.** -/
theorem sb_count {r : Record} {nm : Naming} {Dt : Type} [Fintype Dt] [DecidableEq Dt] {e : Dt ≃ Fin r.graph.count}
    {st : OState Dt} (hd : DenotesE Kt K r nm e st) (hu : UInv Kt letters decs PM st) {d : ℕ}
    (ha : Applies r .shadedBigon d) : (ubCode r.graph d).count + 4 = r.graph.count := by
  obtain ⟨x₀, hbig, -, -, he₁⟩ := bbAt_of_applies hd hu ha
  obtain ⟨-, ⟨hL, hR, -⟩, -⟩ := hd
  have hF : ∀ z, (e (SymPlGH.Decision.Even.Open.facePerm st.S z)).val = r.graph.F (e z) := sb_enum_face hL hR
  have hFF : r.graph.F (r.graph.F d) = d := ha.2.1
  refine ubCode_count hbig r.graph e hL hR (C := st.C) ?_
  unfold DartCode.sbE₁ at he₁
  split at he₁
  · right; rw [hF, he₁, hFF]
  · left; exact he₁

/-- **The numbers of the record after the shaded bigon with its forms**: one shaded face fewer, four darts fewer, at
most `40|G| + 13` more program nodes and `78|G| + 26` more expression nodes (here `|G| = v + w`), no more readout
leaves and no more leaves, and corner leaves and vertices together half its darts. -/
theorem sbF_numbers {bank : Bool → ℕ → Prop} {Gen : NVal → Prop} {Kt₀ : OpenKit} {letters₀ : List ℕ}
    (ops : KitFormOps K Kt₀ letters₀ bank Gen) {r : Record} {nm : Naming} {Dt : Type} [Fintype Dt] [DecidableEq Dt]
    {e : Dt ≃ Fin r.graph.count} {st : OState Dt} (hd : DenotesE Kt K r nm e st) (hu : UInv Kt letters decs PM st)
    (hrun : RunInv K r) {d : ℕ} (ha : Applies r .shadedBigon d) {v w : ℕ} (hq : r.graph.count ≤ 4 * r.q)
    (hc : 2 * (r.treeCorners + r.vertexTrees.length) = r.graph.count) (hce : r.graph.count ≤ 2 * w)
    (hr : 4 * r.treeReadouts + r.graph.count ≤ 4 * v + 2 * w) :
    (r.sbF d ops).q + 1 = r.q ∧ (r.sbF d ops).graph.count + 4 = r.graph.count ∧
      (r.sbF d ops).programNodes ≤ r.programNodes + 40 * (v + w) + 13 ∧
      (r.sbF d ops).exprNodes ≤ r.exprNodes + 78 * (v + w) + 26 ∧
      (r.sbF d ops).treeReadouts ≤ r.treeReadouts ∧ (r.sbF d ops).treeLeaves ≤ r.treeLeaves ∧
      2 * ((r.sbF d ops).treeCorners + (r.sbF d ops).vertexTrees.length) = (r.sbF d ops).graph.count := by
  have hS := sbShape_of_denotes hd hu hrun ha
  have hcnt : (r.sbF d ops).graph.count + 4 = r.graph.count := sb_count hd hu ha
  have hcr := Record.treeCrossings_le hrun.normal
  have hlg := Record.treeLeaves_le_gsize hc hce hr
  have hp := Record.sbF_program_le ops hS hcr hrun.keyed
  have hx := Record.sbF_exprs_le ops hS hcr hrun.keyed
  have hC : (r.sbF d ops).treeCorners + 2 = r.treeCorners := Record.sb_treeCorners hS
  have hR : (r.sbF d ops).treeReadouts = r.treeReadouts := Record.sb_treeReadouts hS
  have hLv : (r.sbF d ops).treeLeaves + 2 = r.treeLeaves := Record.sb_treeLeaves hS
  have hV : (r.sbF d ops).vertexTrees.length = r.vertexTrees.length := Record.sb_vertexTrees_length r d
  have hq' : (r.sbF d ops).q = r.q - 1 := Record.sb_q r d
  refine ⟨by omega, hcnt, by omega, by omega, by omega, by omega, by omega⟩

end SymPlGH.Paper.Section14Record
