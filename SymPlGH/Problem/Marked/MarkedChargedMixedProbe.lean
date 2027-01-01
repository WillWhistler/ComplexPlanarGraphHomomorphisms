module

public import SymPlGH.Problem.Marked.MarkedOldCarrierCable
public import SymPlGH.Problem.Marked.MarkedConjugateMixedProbe

/-!
# The two-rail cable of a charged old word

The probe word of a one-site passage may carry port currents `e`, the
same at input and output. The turned rail is the dual transpose of the
passage on the reversed word, with the reversed negated currents;
turning it once more for the second rail restores `e`. The two rails
are sewn along the probe, whose currents match, and the whole cable
carries `e` on the probe at input and output. The mirror of the cable
carries `-e` (Section 14, the cable `C_X`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.MarkedRectangularOperator

open SymPlGH SymPlGH.CopyPartition
open scoped Matrix Classical Kronecker

variable {l r a b c d : ℕ} {P : Presentation l r} {R : ResiduePalette P}

local notation "Colour" => Fin l ⊕ Fin r

/-- Reindex the same physical cuts by equal lengths, shore words and
current words. -/
def recastChargedCuts {u : Fin a → Bool} {v : Fin b → Bool}
    {w : Fin c → Bool} {z : Fin d → Bool}
    {p : Fin a → R.PortCurrent} {q : Fin b → R.PortCurrent}
    {p' : Fin c → R.PortCurrent} {q' : Fin d → R.PortCurrent}
    (G : MarkedRectangularOperator R u v p q) (aEq : c = a) (bEq : d = b)
    (t₁ : u ∘ Fin.cast aEq = w) (t₂ : v ∘ Fin.cast bEq = z)
    (s₁ : p ∘ Fin.cast aEq = p') (s₂ : q ∘ Fin.cast bEq = q') :
    MarkedRectangularOperator R w z p' q' := by
  subst c d
  have uEq : u = w := t₁
  have vEq : v = z := t₂
  have pEq : p = p' := s₁
  have qEq : q = q' := s₂
  subst w z p' q'
  exact G

/-- Recasting the charged cuts recasts the table. -/
theorem table_recastChargedCuts {u : Fin a → Bool} {v : Fin b → Bool}
    {w : Fin c → Bool} {z : Fin d → Bool}
    {p : Fin a → R.PortCurrent} {q : Fin b → R.PortCurrent}
    {p' : Fin c → R.PortCurrent} {q' : Fin d → R.PortCurrent}
    (G : MarkedRectangularOperator R u v p q) (aEq : c = a) (bEq : d = b)
    (t₁ : u ∘ Fin.cast aEq = w) (t₂ : v ∘ Fin.cast bEq = z)
    (s₁ : p ∘ Fin.cast aEq = p') (s₂ : q ∘ Fin.cast bEq = q')
    (out : Fin d → Colour) (input : Fin c → Colour) :
    (recastChargedCuts G aEq bEq t₁ t₂ s₁ s₂).table out input =
      G.table (out ∘ Fin.cast bEq.symm) (input ∘ Fin.cast aEq.symm) := by
  subst c d
  have uEq : u = w := t₁
  have vEq : v = z := t₂
  have pEq : p = p' := s₁
  have qEq : q = q' := s₂
  subst w z p' q'
  rfl

theorem zero_append_charged (n m : ℕ) :
    Fin.append (0 : Fin n → R.PortCurrent) (0 : Fin m → R.PortCurrent) = 0 := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · exact Fin.append_left _ _ j
  · exact Fin.append_right _ _ j

/-- Negation of a concatenated current word acts on each block. -/
theorem neg_append_currents {n m : ℕ} (x : Fin n → R.PortCurrent) (y : Fin m → R.PortCurrent) :
    -(Fin.append x y) = Fin.append (-x) (-y) := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp only [Pi.neg_apply,Fin.append_left]
  · simp only [Pi.neg_apply,Fin.append_right]

/-- Reversing and negating a concatenated current word reverses and
negates each block and exchanges them. -/
theorem negRev_append_currents {n m : ℕ} (x : Fin n → R.PortCurrent) (y : Fin m → R.PortCurrent) :
    (fun i : Fin (n+m) => -(Fin.append x y) i.rev) ∘ Fin.cast (Nat.add_comm m n) =
      Fin.append (fun i => -(y i.rev)) (fun i => -(x i.rev)) := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · have pos : (Fin.cast (Nat.add_comm m n) (Fin.castAdd n j)).rev = Fin.natAdd n j.rev :=
      Fin.ext (by simp; omega)
    simp only [Function.comp_apply,pos,Fin.append_right,Fin.append_left]
  · have pos : (Fin.cast (Nat.add_comm m n) (Fin.natAdd m j)).rev = Fin.castAdd m j.rev :=
      Fin.ext (by simp; omega)
    simp only [Function.comp_apply,pos,Fin.append_right,Fin.append_left]

theorem append_assoc_right_charged {X : Type} (x : Fin a → X) (y : Fin b → X) (z : Fin c → X) :
    Fin.append (Fin.append x y) z ∘ Fin.cast (Nat.add_assoc a b c).symm = Fin.append x (Fin.append y z) := by
  rw [Fin.append_assoc]
  rfl

private theorem reverse_adjacent_cuts_charged {X : Type} (u : Fin a → X) (v : Fin b → X) :
    ((Fin.append u v) ∘ Fin.rev) ∘ Fin.cast (Nat.add_comm b a) =
      Fin.append (v ∘ Fin.rev) (u ∘ Fin.rev) := by
  rw [Fin.append_comp_rev]
  funext i
  simp only [Function.comp_apply,Fin.cast_cast,Fin.cast_eq_self]

private theorem reverse_twice_charged {n : ℕ} {X : Type} (x : Fin n → X) : (x ∘ Fin.rev) ∘ Fin.rev = x := by
  funext i
  simp only [Function.comp_apply,Fin.rev_rev]

private theorem reverse_one_charged {X : Type} (x : Fin 1 → X) : x ∘ Fin.rev = x := by
  funext i
  fin_cases i
  rfl

variable {side : Bool} {probe : Fin b → Bool}

local notation "site" => (fun _ : Fin 1 => side)
local notation "host" => Fin.append site site

private theorem neg_rev_zero_one : (fun i : Fin 1 => -((0 : Fin 1 → R.PortCurrent) i.rev)) = 0 := by
  funext i
  simp

/-- The dual of a one-site passage on the reversed word, turned so
that the probe word is in its original order. Its probe currents are
the reversed negated currents of the dual. -/
theorem exists_chargedOppositeProbePlacement (e : Fin b → R.PortCurrent)
    (B : MarkedRectangularOperator R (Fin.append (probe ∘ Fin.rev) site)
      (Fin.append site (probe ∘ Fin.rev)) (Fin.append e 0) (Fin.append 0 e)) :
    ∃ D : MarkedRectangularOperator R (Fin.append probe site) (Fin.append site probe)
        (Fin.append (fun i => -(e i.rev)) 0) (Fin.append 0 (fun i => -(e i.rev))),
      ∀ (x u : Fin 1 → Colour) (p q : Fin b → Colour),
        D.table (Fin.append u q) (Fin.append p x) =
          B.table (Fin.append x (p ∘ Fin.rev)) (Fin.append (q ∘ Fin.rev) u) := by
  let aEq : b+1 = 1+b := Nat.add_comm b 1
  let bEq : 1+b = b+1 := Nat.add_comm 1 b
  have left : ((Fin.append site (probe ∘ Fin.rev)) ∘ Fin.rev) ∘ Fin.cast aEq = Fin.append probe site := by
    rw [reverse_adjacent_cuts_charged,reverse_twice_charged,reverse_one_charged]
  have right : ((Fin.append (probe ∘ Fin.rev) site) ∘ Fin.rev) ∘ Fin.cast bEq = Fin.append site probe := by
    rw [reverse_adjacent_cuts_charged,reverse_twice_charged,reverse_one_charged]
  let dual := B.dualTranspose
  have inCur : (fun i : Fin (1+b) => -(Fin.append (0 : Fin 1 → R.PortCurrent) e) i.rev) ∘ Fin.cast aEq =
      Fin.append (fun i => -(e i.rev)) 0 := by
    rw [negRev_append_currents,neg_rev_zero_one]
  have outCur : (fun i : Fin (b+1) => -(Fin.append e (0 : Fin 1 → R.PortCurrent)) i.rev) ∘ Fin.cast bEq =
      Fin.append 0 (fun i => -(e i.rev)) := by
    rw [negRev_append_currents,neg_rev_zero_one]
  refine ⟨recastChargedCuts dual aEq bEq left right inCur outCur,?_⟩
  intro x u p q
  rw [table_recastChargedCuts]
  have out : Fin.append u q ∘ Fin.cast bEq.symm = (Fin.append (q ∘ Fin.rev) u) ∘ Fin.rev := by
    rw [Fin.append_comp_rev,reverse_twice_charged,reverse_one_charged]
  have input : Fin.append p x ∘ Fin.cast aEq.symm = (Fin.append x (p ∘ Fin.rev)) ∘ Fin.rev := by
    rw [Fin.append_comp_rev,reverse_twice_charged,reverse_one_charged]
  rw [out,input]
  exact B.table_dualTranspose (Fin.append (q ∘ Fin.rev) u) (Fin.append x (p ∘ Fin.rev))

def firstPlacedCharged (e : Fin b → R.PortCurrent)
    (wire : MarkedRectangularOperator R site site 0 0)
    (A : MarkedRectangularOperator R (Fin.append probe site) (Fin.append site probe)
      (Fin.append e 0) (Fin.append 0 e)) :
    MarkedRectangularOperator R (Fin.append probe host) (Fin.append site (Fin.append probe site))
      (Fin.append e 0) (Fin.append 0 (Fin.append e 0)) :=
  recastChargedCuts (A.parallel wire) (Nat.add_assoc b 1 1).symm (Nat.add_assoc 1 b 1).symm
    (append_assoc_right_charged probe site site) (append_assoc_right_charged site probe site)
    (by rw [append_assoc_right_charged,zero_append_charged]) (append_assoc_right_charged _ _ _)

def secondPlacedCharged (e : Fin b → R.PortCurrent)
    (wire : MarkedRectangularOperator R site site 0 0)
    (B : MarkedRectangularOperator R (Fin.append probe site) (Fin.append site probe)
      (Fin.append e 0) (Fin.append 0 e)) :
    MarkedRectangularOperator R (Fin.append site (Fin.append probe site)) (Fin.append host probe)
      (Fin.append 0 (Fin.append e 0)) (Fin.append 0 e) :=
  recastChargedCuts (wire.parallel B) rfl (Nat.add_assoc 1 1 b) rfl
    (Fin.append_assoc site site probe).symm rfl
    ((Fin.append_assoc (0 : Fin 1 → R.PortCurrent) 0 e).symm.trans (by rw [zero_append_charged]))

private theorem firstPlacedCharged_table (e : Fin b → R.PortCurrent)
    (wire : MarkedRectangularOperator R site site 0 0)
    (A : MarkedRectangularOperator R (Fin.append probe site) (Fin.append site probe)
      (Fin.append e 0) (Fin.append 0 e))
    (x y u v : Fin 1 → Colour) (p q : Fin b → Colour) :
    (firstPlacedCharged e wire A).table (Fin.append u (Fin.append q v)) (Fin.append p (Fin.append x y)) =
      A.table (Fin.append u q) (Fin.append p x) * wire.table v y := by
  rw [firstPlacedCharged,table_recastChargedCuts,← Fin.append_assoc,← Fin.append_assoc,table_parallel]

private theorem secondPlacedCharged_table (e : Fin b → R.PortCurrent)
    (wire : MarkedRectangularOperator R site site 0 0)
    (B : MarkedRectangularOperator R (Fin.append probe site) (Fin.append site probe)
      (Fin.append e 0) (Fin.append 0 e))
    (x y u v : Fin 1 → Colour) (p q : Fin b → Colour) :
    (secondPlacedCharged e wire B).table (Fin.append (Fin.append u v) q) (Fin.append x (Fin.append p y)) =
      wire.table u x * B.table (Fin.append v q) (Fin.append p y) := by
  rw [secondPlacedCharged,table_recastChargedCuts,append_assoc_right_charged]
  exact table_parallel _ _ x (Fin.append p y) u (Fin.append v q)

/-- Place both probe passages of a charged probe word on the original
ordered pairs of ports. The probe carries `e` at input and output. -/
def placedChargedSuccessiveProbe (e : Fin b → R.PortCurrent)
    (wire : MarkedRectangularOperator R site site 0 0)
    (A B : MarkedRectangularOperator R (Fin.append probe site) (Fin.append site probe)
      (Fin.append e 0) (Fin.append 0 e)) :
    MarkedRectangularOperator R (Fin.append probe host) (Fin.append host probe)
      (Fin.append e 0) (Fin.append 0 e) :=
  (firstPlacedCharged e wire A).series (secondPlacedCharged e wire B)

private def middleAssignmentsCharged : ((Fin 1 → Colour) × ((Fin b → Colour) × (Fin 1 → Colour))) ≃
    (Fin (1+(b+1)) → Colour) :=
  ((Equiv.refl (Fin 1 → Colour)).prodCongr (Fin.appendEquiv b 1)).trans (Fin.appendEquiv 1 (b+1))

/-- The physical interior of the charged successive placement is the
probe and the two equality seams. -/
theorem placedChargedSuccessiveProbe_table (e : Fin b → R.PortCurrent)
    (wire : MarkedRectangularOperator R site site 0 0)
    (A B : MarkedRectangularOperator R (Fin.append probe site) (Fin.append site probe)
      (Fin.append e 0) (Fin.append 0 e))
    (x y u v : Fin 1 → Colour) (p q : Fin b → Colour) :
    (placedChargedSuccessiveProbe e wire A B).table (Fin.append (Fin.append u v) q)
        (Fin.append p (Fin.append x y)) =
      ∑ i : Fin 1 → Colour, ∑ k : Fin b → Colour, ∑ j : Fin 1 → Colour,
        (wire.table u i * B.table (Fin.append v q) (Fin.append k j)) *
          (A.table (Fin.append i k) (Fin.append p x) * wire.table j y) := by
  rw [placedChargedSuccessiveProbe,table_series,Matrix.mul_apply,
    ← Equiv.sum_comp (middleAssignmentsCharged (l := l) (r := r) (b := b)),Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro j _
  change (secondPlacedCharged e wire B).table (Fin.append (Fin.append u v) q) (Fin.append i (Fin.append k j)) *
    (firstPlacedCharged e wire A).table (Fin.append i (Fin.append k j)) (Fin.append p (Fin.append x y)) = _
  rw [firstPlacedCharged_table,secondPlacedCharged_table]

end SymPlGH.TwoSorted.MarkedRectangularOperator
