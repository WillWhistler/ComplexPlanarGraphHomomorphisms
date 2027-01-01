module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafRunsTangleBlocksPairsApply
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedBareCover

/-!
# The chains through a box from the occurrences of its expansion (Lemma 14.40, (R3); Lemma 14.22)

For a tree put into a box (`Record.TreeBox`) whose box reads its target port by port (`Record.BoxPorts`), the chains
through the box (`Record.TreeBoxBlocks`) follow from three facts about the expansion of the box, its target read as the
ports of its items: for a node below `n₀` with letters, every occurrence is chained to one standing at the target; the target is read
by runs of leaves; and two occurrences of such a node standing with their first letters at places of the target paired
by the map of the tree are chained (`Record.TreeBox.treeBoxBlocks_of_box`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit}
variable {r r' : Record} {t : RTree} {kf : ℕ → ℕ} {π : TPt → TPt}

namespace Record.TreeBox

variable (H : Record.TreeBox Cat K r r' t kf π)
include H

/-- **The chains through a box from the occurrences of its expansion** (see the head of the file). -/
theorem treeBoxBlocks_of_box {wp : ℕ → ℕ × Bool} {n₀ : ℕ} (hP : Record.BoxPorts Cat r t wp n₀)
    (hn₀ : n₀ ≤ r.program.length)
    (hsdF : ∀ i, i < t.ritems.length →
      (Record.crossingInvs r').lookup (kf i) = some (!Record.sideDual r (tItem t i).key (tItem t i).sideCode))
    (hnd : ∀ i, i < t.ritems.length → (tItem t i).node < r.program.length)
    {x : CExpr P.R.signature} {ta : List Item}
    (hx : Record.ExpAt Cat K r' (Record.faceContent r' r.faces.length) x ta)
    (hW : boxPortList t wp = Cat.ports r.program ta)
    (hF : ∀ q, q < n₀ → 0 < Record.itemLen Cat r q → FreshRepX Cat r.program x (Cat.ports r.program ta) (Cat.flatAddr r.program q))
    (hR : TgtRunsAt Cat r.program x (Cat.ports r.program ta))
    (hPair : ∀ q, q < n₀ → 0 < Record.itemLen Cat r q → ∀ TB TB', OccAtO Cat r.program x 0 (Cat.flatAddr r.program q) TB →
      OccAtO Cat r.program x 0 (Cat.flatAddr r.program q) TB' → ∀ j j', j < mapTreeLen Cat r.program t →
      mapTreePart Cat r.program t j = some j' →
      (tgtL (Cat.plusProgram r.program) x 0)[j]? =
        some (blockLetter (Cat.plusProgram r.program) (Cat.flatAddr r.program q) TB 0) →
      (tgtL (Cat.plusProgram r.program) x 0)[j']? =
        some (blockLetter (Cat.plusProgram r.program) (Cat.flatAddr r.program q) TB' 0) →
      ChainX Cat r.program x 0 (Cat.flatAddr r.program q) TB TB')
    (hN : ∀ q, n₀ ≤ q → q < r'.program.length → ∀ B B', Record.WBlockAt Cat K r' q B → Record.WBlockAt Cat K r' q B' →
      Record.WChainLinked Cat K r' q B B') :
    Record.TreeBoxBlocks Cat K r r' t kf n₀ := by
  have hbox : tbBox Cat K r r' = x := nodeTagged_of_expAt hx
  refine H.treeBoxBlocks hP hn₀ hsdF hnd (fun q hq hn => by rw [hbox, hW]; exact hF q hq hn)
    (fun q hq j hj kd hk => ?_) (fun q hq hn TB TB' hB hB' hpos => ?_) hN
  · have hj' : j < (Cat.ports r.program ta).length := by
      rw [← hW]; simpa [boxPortList] using hj
    have hk' : kd ∈ portOccs (Cat.plusProgram r.program) (Cat.flatAddr r.program q)
        ((Cat.ports r.program ta)[j]'hj') := by
      have e : (boxPortList t wp)[j]'(by simp [boxPortList]; exact hj) = (Cat.ports r.program ta)[j]'hj' := by
        simp only [hW]
      rw [← e]; exact hk
    obtain ⟨TB, hTB⟩ := tgtBlock_of_tgtRuns hR j hj' hk'
    refine ⟨TB, ?_⟩
    rw [hbox]
    have e1 : (boxPortList t wp).take j = (Cat.ports r.program ta).take j := by rw [hW]
    have e2 : (boxPortList t wp).drop (j + 1) = (Cat.ports r.program ta).drop (j + 1) := by rw [hW]
    have e3 : (boxPortList t wp)[j]'(by simp [boxPortList]; exact hj) = (Cat.ports r.program ta)[j]'hj' := by
      simp only [hW]
    rw [e1, e2, e3, hW]
    exact hTB
  · obtain ⟨j, j', hj, hj', hx1, hx2, hpart⟩ := hpos 0 hn
    rw [hbox] at hB hB' hx1 hx2 ⊢
    exact (hPair q hq hn TB TB' hB hB' j j' hj hpart hx1 hx2).chainLinked

end Record.TreeBox

end SymPlGH.Paper.Section14Record
