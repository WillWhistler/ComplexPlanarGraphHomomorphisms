module

public import SymPlGH.Problem.Marked.MarkedOperatorState

/-!
# Ordered checkerboard site recursion

A two-port work state carries the remaining negative charge on its
first port and the original neutral colour on its second port. The
local split puts one pair on the left and leaves the shorter work
state on the right. Applying the same local leaf reader to each emitted
pair gives exactly the original order of the signed arms and leaf legs.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.MarkedRectangularOperator

open Matrix
open scoped BigOperators

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}

local notation "one[" b "]" => (fun _ : Fin 1 => b)
local notation "Colour" => Fin l ⊕ Fin r

/-- The first work port is a class vector on the original shore.
The second port is the original neutral colour. -/
def checkerboardTailShore (site : Bool) : Fin 2 → Bool :=
  Fin.append one[site] one[site]

/-- The remaining class port carries one copy of the arm current
for each pending arm. -/
def checkerboardWorkCurrent (grade : R.PortCurrent) : ℕ → R.PortCurrent
  | 0 => grade
  | n+1 => checkerboardWorkCurrent grade n + grade

/-- The work current of a site with `n + 1` arms is `(n + 1)` times the grade. -/
theorem checkerboardWorkCurrent_eq (grade : R.PortCurrent) (n : ℕ) :
    checkerboardWorkCurrent grade n = (n+1) • grade := by
  induction n with
  | zero => simp [checkerboardWorkCurrent]
  | succ n ih =>
    rw [checkerboardWorkCurrent,ih]
    exact ((add_nsmul grade (n+1) 1).trans (by rw [one_nsmul])).symm

/-- The class port carries the remaining charge and the fine
colour port stays neutral. -/
def checkerboardTailCurrent (grade : R.PortCurrent) (n : ℕ) : Fin 2 → R.PortCurrent :=
  Fin.append one[checkerboardWorkCurrent grade n] one[0]

/-- If `period` copies of the grade vanish, the checkerboard tail current is periodic with that
    period. -/
theorem checkerboardTailCurrent_period (grade : R.PortCurrent) (n period : ℕ)
    (neutral : period • grade = 0) :
    checkerboardTailCurrent grade (n+period) = checkerboardTailCurrent grade n := by
  have total : (n+period+1) • grade = (n+1) • grade := by
    rw [show n+period+1 = n+1+period by omega,add_nsmul,neutral,add_zero]
  unfold checkerboardTailCurrent
  rw [checkerboardWorkCurrent_eq,checkerboardWorkCurrent_eq,total]

/-- One native operation splits a work pair into a finished pair
and the shorter work pair. The shared shores and currents are literal. -/
abbrev CheckerboardSiteSplit (site : Bool) (grade : R.PortCurrent) (n : ℕ) :=
  MarkedRectangularOperator R (checkerboardTailShore site)
    (Fin.append (checkerboardTailShore site) (checkerboardTailShore site))
    (checkerboardTailCurrent grade (n+1))
    (Fin.append (checkerboardTailCurrent grade 0) (checkerboardTailCurrent grade n))

/-- The physical output adds one signed port and two separately
charged ports of its host leaf. -/
def checkerboardAtomShore (site target : Bool) : Fin 3 → Bool :=
  Fin.append one[site] (Fin.append one[target] one[target])

/-- The currents of an atom: the grade and two leaves. -/
def checkerboardAtomCurrent (grade leaf : R.PortCurrent) : Fin 3 → R.PortCurrent :=
  Fin.append one[grade] (Fin.append one[leaf] one[-leaf])

/-- The head boundary gadgets. -/
abbrev CheckerboardSiteHead (site target : Bool) (grade leaf : R.PortCurrent) :=
  MarkedRectangularOperator R (checkerboardTailShore site) (checkerboardAtomShore site target)
    (checkerboardTailCurrent grade 0) (checkerboardAtomCurrent grade leaf)

/-- The arity of a site body: `3 (n + 1)`. -/
def checkerboardSiteArity : ℕ → ℕ
  | 0 => 3
  | n+1 => 3 + checkerboardSiteArity n

/-- A checkerboard site with `n + 1` arms has arity `3(n + 1)`. -/
theorem checkerboardSiteArity_eq (n : ℕ) : checkerboardSiteArity n = 3*(n+1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [checkerboardSiteArity,ih]
    omega

/-- The shores of the ports of a site body. -/
def checkerboardSiteShore (site target : Bool) : (n : ℕ) → Fin (checkerboardSiteArity n) → Bool
  | 0 => checkerboardAtomShore site target
  | n+1 => Fin.append (checkerboardAtomShore site target) (checkerboardSiteShore site target n)

/-- The currents of the ports of a site body. -/
def checkerboardSiteCurrent (grade leaf : R.PortCurrent) :
    (n : ℕ) → Fin (checkerboardSiteArity n) → R.PortCurrent
  | 0 => checkerboardAtomCurrent grade leaf
  | n+1 => Fin.append (checkerboardAtomCurrent grade leaf) (checkerboardSiteCurrent grade leaf n)

/-- One marked network for every positive even degree. The next
split is sewn on a contiguous two-port interval before placing the
first head beside the recursive diagram on the remaining interval. -/
def nativeCheckerboardSiteBody {site target : Bool} {grade leaf : R.PortCurrent}
    (steps : ∀ n, CheckerboardSiteSplit site grade n)
    (head : CheckerboardSiteHead site target grade leaf) :
    (n : ℕ) → MarkedRectangularOperator R (checkerboardTailShore site)
      (checkerboardSiteShore site target n) (checkerboardTailCurrent grade n)
      (checkerboardSiteCurrent grade leaf n)
  | 0 => head
  | n+1 => (steps n).series (head.parallel (nativeCheckerboardSiteBody steps head n))

/-- Encode an ordered list of local signed-arm and leaf triples. -/
def checkerboardSitePins {C : Type} : (n : ℕ) →
    (Fin (n+1) → Fin 3 → C) → Fin (checkerboardSiteArity n) → C
  | 0, pins => pins 0
  | n+1, pins => Fin.append (pins 0) (checkerboardSitePins n (pins ∘ Fin.succ))

/-- Retain the scale of each actual split on the supported work state. -/
def checkerboardSiteSplitScale {K : Type} [Monoid K] (splitScale : ℕ → K) : ℕ → K
  | 0 => 1
  | n+1 => splitScale n * checkerboardSiteSplitScale splitScale n

variable {site target : Bool} {grade leaf : R.PortCurrent}
variable (steps : ∀ n, CheckerboardSiteSplit site grade n)
variable (head : CheckerboardSiteHead site target grade leaf)
variable (tail : ℕ → PortState P 2) (splitScale : ℕ → P.field.K)

/-- The exact native entry is the product of the local signed-arm
and leaf reads at all original occurrences, with the split scales.
The hypotheses are actions on whole physical work states. -/
theorem act_nativeCheckerboardSiteBody
    (splitRead : ∀ n, (steps n).act (tail (n+1)) =
      splitScale n • appendState (tail 0) (tail n))
    (n : ℕ) (pins : Fin (n+1) → Fin 3 → Colour) :
    (nativeCheckerboardSiteBody steps head n).act (tail n) (checkerboardSitePins n pins) =
      checkerboardSiteSplitScale splitScale n * ∏ i, head.act (tail 0) (pins i) := by
  induction n with
  | zero =>
    change head.act (tail 0) (pins 0) = 1 * ∏ i : Fin 1, head.act (tail 0) (pins i)
    rw [Fin.prod_univ_one,one_mul]
  | succ n ih =>
    change ((steps n).series (head.parallel (nativeCheckerboardSiteBody steps head n))).act (tail (n+1))
      (Fin.append (pins 0) (checkerboardSitePins n (pins ∘ Fin.succ))) = _
    rw [act_series,splitRead,act_smul,act_parallel]
    change splitScale n * appendState (head.act (tail 0))
      ((nativeCheckerboardSiteBody steps head n).act (tail n))
      (Fin.append (pins 0) (checkerboardSitePins n (pins ∘ Fin.succ))) = _
    have product : (∏ i : Fin (n+1+1), head.act (tail 0) (pins i)) =
        head.act (tail 0) (pins 0) *
          ∏ i : Fin (n+1), head.act (tail 0) (pins i.succ) :=
      Fin.prod_univ_succ _
    rw [appendState_at,ih,checkerboardSiteSplitScale,product]
    simp only [Function.comp_apply]
    ring

end SymPlGH.TwoSorted.MarkedRectangularOperator
