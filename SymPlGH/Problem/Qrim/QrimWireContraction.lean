module

public import SymPlGH.Problem.Qrim.QrimCarrierContraction
public import SymPlGH.Problem.Qrim.QrimWireTape

/-!
# Contraction on the counted physical Q-rim

The width correction uses the cap tips retained by the actual
numbered wire. The row stems are the two original normalised
paid attachments around the crossed return.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open scoped Classical BigOperators Matrix

/-- Convolve precisely the vertices strictly between consecutive old
column visits. A cap tip contributes a width even in an interval with
no crossed return. -/
theorem numberedQrimColumnInterval_pow {Y K : Type} [Fintype Y] [dec : DecidableEq Y] [Field K]
    (mask : Matrix Y Y K) (width : K)
    (path : ∀ privateSites : ℕ, mask^(privateSites+1) = width^privateSites • mask)
    (start finish : QrimContact) (between : List QrimContact)
    (left : start.2.1 = true) (right : finish.2.1 = true)
    (returns : ∀ p ∈ between, p.2.1 = false) :
    let interval := numberedQrimColumnIntervalSites start finish between
    mask^(interval.length-1) = width^(2 + 4*between.length) • mask := by
  dsimp only
  have count := (numberedQrimColumnIntervalSites_counts start finish between left right returns).2
  rw [count, show 4 + 4*between.length - 1 = (2 + 4*between.length) + 1 by omega]
  exact path (2 + 4*between.length)

section Row

variable {X Y K : Type} [Fintype X] [Field K]

/-- The two original P stems of a clipped return use the same carrier
as the crossing mask. Its absorption laws leave the original R entry
and the two paid Q entries, with only the two crossing charges. -/
theorem qrimReturn_withPaidStems (transfer R : Matrix X X K)
    (column : Matrix Y Y K) (W : X → X → Y → Y → K) (price width : K)
    (left : transfer * R = R) (right : R * transfer = R)
    (read : ∀ a b i j, W a b i j = price * ((width • transfer) a b) * column i j)
    (a b : X) (i j k l : Y) :
    (∑ p : X, ∑ s : X, transfer a p *
      (∑ u : X, ∑ v : X, W p u i j * R u v * W v s k l) * transfer s b) =
      (price * width)^2 * R a b * column i j * column k l := by
  let factor := (price * width)^2 * column i j * column k l
  have contract :
      (∑ p : X, ∑ s : X, transfer a p * R p s * transfer s b) =
        (transfer * (R * transfer)) a b := by
    simp only [Matrix.mul_apply,Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun s _ => ?_
    exact mul_assoc _ _ _
  calc
    _ = factor * (∑ p : X, ∑ s : X, transfer a p * R p s * transfer s b) := by
      simp only [qrimReturn_withTwoCrossings transfer R column W price width left right read,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun s _ => ?_
      dsimp only [factor]
      ring
    _ = _ := by rw [contract,right,left]; dsimp only [factor]; ring

end Row

end SymPlGH.TwoSorted
