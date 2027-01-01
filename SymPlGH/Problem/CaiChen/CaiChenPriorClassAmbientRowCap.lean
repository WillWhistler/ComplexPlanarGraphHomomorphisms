module

public import SymPlGH.Problem.CaiChen.CaiChenHigherClassStatesRayTableSource
public import SymPlGH.Problem.CaiChenSplit.CaiChenSplitLocalPriorStatesPackets

/-!
# Row count of the ambient frame printed from prior class states

The current constructor retains the prior class rows and tries one
extension per anchor, coordinate, and colour. Its actual row count
is controlled by the total rows in the supplied prior states, not
by the one-class frame bound alone.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Statement
open SymPlGH.Complexity.Structured

/-- A source-relative row allowance for the raw union expansion when
at most `d` prior class states each hold at most `n*d+n*d*d` rows. -/
def expandedAmbientFrameRowBudget (d n : ℕ) : ℕ :=
  let anchors := d * (n * d + n * d * d)
  anchors + n * anchors * d

private theorem priorClassStates_flatRows_length_le
    (d : ℕ)
    (states : List (SplitLocalClassState d))
    (rowBound : ℕ)
    (hrows : ∀ state ∈ states,
      state.2.length ≤ rowBound) :
    (states.flatMap (·.2)).length ≤
      states.length * rowBound := by
  induction states with
  | nil => simp
  | cons state rest induction =>
      have hstate : state.2.length ≤ rowBound :=
        hrows state (by simp)
      have hrest : ∀ other ∈ rest,
          other.2.length ≤ rowBound := by
        intro other hmem
        exact hrows other (by simp [hmem])
      have htail := induction hrest
      simp only [List.flatMap_cons,
        List.length_append, List.length_cons,
        Nat.succ_mul]
      omega

/-- The raw union frame has the stated polynomial row count under
physical prior-state count and row-count bounds. -/
theorem unionExpandedFrameRows_length_le_priorShape
    (d : ℕ) (fallback : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (n : ℕ) (markers : List Unit)
    (states : List (SplitLocalClassState d))
    (hmarkers : markers.length = n)
    (hstateCount : states.length ≤ d)
    (hstateRows : ∀ state ∈ states,
      state.2.length ≤ n * d + n * d * d) :
    (unionExpandedFrameRows d fallback operation
      markers states).length ≤
      expandedAmbientFrameRowBudget d n := by
  let anchors := (states.flatMap (·.2)).length
  let bound := d * (n * d + n * d * d)
  have hflat : anchors ≤ bound := by
    have hsum := priorClassStates_flatRows_length_le
      d states (n * d + n * d * d) hstateRows
    exact hsum.trans (Nat.mul_le_mul_right
      (n * d + n * d * d) hstateCount)
  have hunion := unionExpandedFrameRows_length_le
    d fallback operation markers states
  change
    (unionExpandedFrameRows d fallback operation
      markers states).length ≤
      bound + n * bound * d
  calc
    (unionExpandedFrameRows d fallback operation
        markers states).length ≤
      anchors + n * anchors * d := by
        simpa only [anchors, hmarkers] using hunion
    _ ≤ bound + n * bound * d := by gcongr

end SymPlGH.Problem.CaiChen
