module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafRunsTangleBlocksBoxInputs
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafRunsFinalHubRow

/-!
# The two boxes of the shaded doubled leaf, regrouped along their contours (proof of Lemma 14.23, Lemma 14.22)

The box of the leaf regrouped along the contour of its closed tree, with its cups (`Record.slCoarse`), and the box of
the hub (`Record.slBoxH`, with no output list) are boxes of closed trees regrouped along their contours, with their
cups (`coarseBox`), when their trees in normal form are not the empty equality tensor (`slCoarse_eq`, `slBoxH_eq`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
  (ops : KitFormOps K Kt letters bank Gen) (scale : ℕ → ℕ) (r R : Record) (d N N' : ℕ)

theorem slCoarse_eq (h : (r.slLeafTree d).isEmptyEquality = false) :
    r.slCoarse ops scale d N = coarseBox ops scale (r.graph.slSide d) (r.slLeafTree d) (r.slTu₀ d) N (r.slStubs d)
      (r.slRf₂ ops d).1 := by
  unfold Record.slCoarse coarseBox slBoxOf
  rw [if_neg (by simp [h])]

theorem slBoxH_eq (h : (r.slHubTree d).isEmptyEquality = false) :
    r.slBoxH ops scale d N N' = coarseBox ops scale (!r.graph.slSide d) (r.slHubTree d) (r.slTh₀ d) N' (r.slStubs d)
      (r.slRf₃ ops scale d N).1 := by
  unfold Record.slBoxH slRetBox coarseBox slBoxOf
  rw [if_neg (by simp [h])]
  rfl

end SymPlGH.Paper.Section14Record
