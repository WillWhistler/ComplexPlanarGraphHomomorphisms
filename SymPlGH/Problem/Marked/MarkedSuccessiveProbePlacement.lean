module

public import SymPlGH.Problem.Marked.MarkedProbeChoiRead
public import SymPlGH.Problem.Marked.MarkedOperatorAssociator
public import SymPlGH.Problem.Marked.MarkedOperatorCup

/-!
# Place the two successive probe passages

Both host sites keep their fixed order. The first passage acts
beside the untouched second site. The turned passage then acts
beside the untouched first site. Only the middle probe is summed.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.MarkedRectangularOperator

open scoped Matrix Classical

variable {l r a b c d : ℕ} {P : Presentation l r} {R : ResiduePalette P}

local notation "Colour" => Fin l ⊕ Fin r

/-- Recast an operator between neutral cuts along equalities of the cuts. -/
def recastNeutralCuts {u : Fin a → Bool} {v : Fin b → Bool}
    {w : Fin c → Bool} {z : Fin d → Bool}
    {p : Fin a → R.PortCurrent} {q : Fin b → R.PortCurrent}
    (G : MarkedRectangularOperator R u v p q) (aEq : c = a) (bEq : d = b)
    (t₁ : u ∘ Fin.cast aEq = w) (t₂ : v ∘ Fin.cast bEq = z)
    (pZero : p = 0) (qZero : q = 0) : MarkedRectangularOperator R w z 0 0 := by
  subst c d p q
  have uEq : u = w := t₁
  have vEq : v = z := t₂
  subst w z
  exact G

/-- Recasting a marked rectangular operator with neutral port currents along equalities of arities
    and shore words leaves its table unchanged, up to the corresponding reindexing of outputs and
    inputs. -/
theorem table_recastNeutralCuts {u : Fin a → Bool} {v : Fin b → Bool}
    {w : Fin c → Bool} {z : Fin d → Bool}
    {p : Fin a → R.PortCurrent} {q : Fin b → R.PortCurrent}
    (G : MarkedRectangularOperator R u v p q) (aEq : c = a) (bEq : d = b)
    (t₁ : u ∘ Fin.cast aEq = w) (t₂ : v ∘ Fin.cast bEq = z)
    (pZero : p = 0) (qZero : q = 0) (out : Fin d → Colour) (input : Fin c → Colour) :
    (recastNeutralCuts G aEq bEq t₁ t₂ pZero qZero).table out input =
      G.table (out ∘ Fin.cast bEq.symm) (input ∘ Fin.cast aEq.symm) := by
  subst c d p q
  have uEq : u = w := t₁
  have vEq : v = z := t₂
  subst w z
  rfl

theorem MarkedSuccessiveProbePlacement.zero_append (n m : ℕ) :
    Fin.append (0 : Fin n → R.PortCurrent) (0 : Fin m → R.PortCurrent) = 0 := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · exact Fin.append_left _ _ j
  · exact Fin.append_right _ _ j
open MarkedSuccessiveProbePlacement

theorem append_assoc_right {X : Type} (x : Fin a → X) (y : Fin b → X) (z : Fin c → X) :
    Fin.append (Fin.append x y) z ∘ Fin.cast (Nat.add_assoc a b c).symm = Fin.append x (Fin.append y z) := by
  rw [Fin.append_assoc]
  rfl

variable {side : Bool} {probe : Fin b → Bool}

local notation "site" => (fun _ : Fin 1 => side)
local notation "host" => Fin.append site site

def firstPlaced
    (wire : MarkedRectangularOperator R site site 0 0)
    (A : MarkedRectangularOperator R (Fin.append probe site) (Fin.append site probe) 0 0) :
    MarkedRectangularOperator R (Fin.append probe host) (Fin.append site (Fin.append probe site)) 0 0 :=
  recastNeutralCuts (A.parallel wire) (Nat.add_assoc b 1 1).symm (Nat.add_assoc 1 b 1).symm
    (append_assoc_right probe site site) (append_assoc_right site probe site) (zero_append _ _) (zero_append _ _)

def secondPlaced
    (wire : MarkedRectangularOperator R site site 0 0)
    (B : MarkedRectangularOperator R (Fin.append probe site) (Fin.append site probe) 0 0) :
    MarkedRectangularOperator R (Fin.append site (Fin.append probe site)) (Fin.append host probe) 0 0 :=
  recastNeutralCuts (wire.parallel B) rfl (Nat.add_assoc 1 1 b) rfl
    (Fin.append_assoc site site probe).symm (zero_append _ _) (zero_append _ _)

private theorem firstPlaced_table
    (wire : MarkedRectangularOperator R site site 0 0)
    (A : MarkedRectangularOperator R (Fin.append probe site) (Fin.append site probe) 0 0)
    (x y u v : Fin 1 → Colour) (p q : Fin b → Colour) :
    (firstPlaced wire A).table (Fin.append u (Fin.append q v)) (Fin.append p (Fin.append x y)) =
      A.table (Fin.append u q) (Fin.append p x) * wire.table v y := by
  rw [firstPlaced,table_recastNeutralCuts,← Fin.append_assoc,← Fin.append_assoc,table_parallel]

private theorem secondPlaced_table
    (wire : MarkedRectangularOperator R site site 0 0)
    (B : MarkedRectangularOperator R (Fin.append probe site) (Fin.append site probe) 0 0)
    (x y u v : Fin 1 → Colour) (p q : Fin b → Colour) :
    (secondPlaced wire B).table (Fin.append (Fin.append u v) q) (Fin.append x (Fin.append p y)) =
      wire.table u x * B.table (Fin.append v q) (Fin.append p y) := by
  rw [secondPlaced,table_recastNeutralCuts,append_assoc_right]
  exact table_parallel _ _ x (Fin.append p y) u (Fin.append v q)

/-- Place both probe passages on the original ordered pairs of
ports, preserving every probe site and both physical host sites. -/
def placedSuccessiveProbe
    (wire : MarkedRectangularOperator R site site 0 0)
    (A B : MarkedRectangularOperator R (Fin.append probe site) (Fin.append site probe) 0 0) :
    MarkedRectangularOperator R (Fin.append probe host) (Fin.append host probe) 0 0 :=
  (firstPlaced wire A).series (secondPlaced wire B)

private def middleAssignments : ((Fin 1 → Colour) × ((Fin b → Colour) × (Fin 1 → Colour))) ≃
    (Fin (1+(b+1)) → Colour) :=
  ((Equiv.refl (Fin 1 → Colour)).prodCongr (Fin.appendEquiv b 1)).trans (Fin.appendEquiv 1 (b+1))

/-- The entire physical interior is the one literal probe and
the two equality seams. There are no other intermediate ports. -/
theorem placedSuccessiveProbe_table
    (wire : MarkedRectangularOperator R site site 0 0)
    (A B : MarkedRectangularOperator R (Fin.append probe site) (Fin.append site probe) 0 0)
    (x y u v : Fin 1 → Colour) (p q : Fin b → Colour) :
    (placedSuccessiveProbe wire A B).table (Fin.append (Fin.append u v) q) (Fin.append p (Fin.append x y)) =
      ∑ i : Fin 1 → Colour, ∑ k : Fin b → Colour, ∑ j : Fin 1 → Colour,
        (wire.table u i * B.table (Fin.append v q) (Fin.append k j)) *
          (A.table (Fin.append i k) (Fin.append p x) * wire.table j y) := by
  rw [placedSuccessiveProbe,table_series,Matrix.mul_apply,← Equiv.sum_comp (middleAssignments (l := l) (r := r) (b := b)),
    Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro j _
  change (secondPlaced wire B).table (Fin.append (Fin.append u v) q) (Fin.append i (Fin.append k j)) *
    (firstPlaced wire A).table (Fin.append i (Fin.append k j)) (Fin.append p (Fin.append x y)) = _
  rw [firstPlaced_table,secondPlaced_table]

private theorem reverse_adjacent_cuts {X : Type} (u : Fin a → X) (v : Fin b → X) :
    ((Fin.append u v) ∘ Fin.rev) ∘ Fin.cast (Nat.add_comm b a) =
      Fin.append (v ∘ Fin.rev) (u ∘ Fin.rev) := by
  rw [Fin.append_comp_rev]
  funext i
  simp only [Function.comp_apply,Fin.cast_cast,Fin.cast_eq_self]

private theorem reverseTwice {n : ℕ} {X : Type} (x : Fin n → X) : (x ∘ Fin.rev) ∘ Fin.rev = x := by
  funext i
  simp only [Function.comp_apply,Fin.rev_rev]

private theorem reverseOne {X : Type} (x : Fin 1 → X) : x ∘ Fin.rev = x := by
  funext i
  fin_cases i
  rfl

/-- The literal dual uses the reversed probe word on the
original passage. Turning it moves the probe to the middle
seam without reversing either of the two host sites. -/
theorem exists_oppositeProbePlacement
    (B : MarkedRectangularOperator R (Fin.append (probe ∘ Fin.rev) site)
      (Fin.append site (probe ∘ Fin.rev)) 0 0) :
    ∃ D : MarkedRectangularOperator R (Fin.append probe site) (Fin.append site probe) 0 0,
      ∀ (x u : Fin 1 → Colour) (p q : Fin b → Colour),
        D.table (Fin.append u q) (Fin.append p x) =
          B.table (Fin.append x (p ∘ Fin.rev)) (Fin.append (q ∘ Fin.rev) u) := by
  let aEq : b+1 = 1+b := Nat.add_comm b 1
  let bEq : 1+b = b+1 := Nat.add_comm 1 b
  have left : ((Fin.append site (probe ∘ Fin.rev)) ∘ Fin.rev) ∘ Fin.cast aEq = Fin.append probe site := by
    rw [reverse_adjacent_cuts,reverseTwice,reverseOne]
  have right : ((Fin.append (probe ∘ Fin.rev) site) ∘ Fin.rev) ∘ Fin.cast bEq = Fin.append site probe := by
    rw [reverse_adjacent_cuts,reverseTwice,reverseOne]
  let dual := B.dualTranspose
  have zeroIn : (fun i : Fin (1+b) => -(0 : Fin (1+b) → R.PortCurrent) i.rev) = 0 :=
    funext fun _ => neg_zero
  have zeroOut : (fun i : Fin (b+1) => -(0 : Fin (b+1) → R.PortCurrent) i.rev) = 0 :=
    funext fun _ => neg_zero
  refine ⟨recastNeutralCuts dual aEq bEq left right zeroIn zeroOut,?_⟩
  intro x u p q
  rw [table_recastNeutralCuts]
  have out : Fin.append u q ∘ Fin.cast bEq.symm = (Fin.append (q ∘ Fin.rev) u) ∘ Fin.rev := by
    rw [Fin.append_comp_rev,reverseTwice,reverseOne]
  have input : Fin.append p x ∘ Fin.cast aEq.symm = (Fin.append x (p ∘ Fin.rev)) ∘ Fin.rev := by
    rw [Fin.append_comp_rev,reverseTwice,reverseOne]
  rw [out,input]
  exact B.table_dualTranspose (Fin.append (q ∘ Fin.rev) u) (Fin.append x (p ∘ Fin.rev))

end SymPlGH.TwoSorted.MarkedRectangularOperator
