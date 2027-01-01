module

public import SymPlGH.Problem.Marked.MarkedAnchorInterchange
public import SymPlGH.Problem.Marked.MarkedUniformOperators

/-!
# Ordered words of typed marked anchors

The letters name the physical anchor chart of each label sort.
A word groups consecutive marked intervals. A route maps its
whole input anchor state to the specified output anchor state
with one scalar in the original field.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open SymPlGH.TwoSorted.MarkedRectangularOperator
open scoped Classical BigOperators Matrix

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}

/-- Ordered words of typed anchors. -/
inductive AnchorWord (LabelSort : Type) where
  | empty
  | atom (sort : LabelSort)
  | pair (left right : AnchorWord LabelSort)

namespace AnchorWord

variable {LabelSort : Type} (Label : LabelSort → Type)

/-- The labels of an anchor word. -/
def Labels : AnchorWord LabelSort → Type
  | .empty => Unit
  | .atom s => Label s
  | .pair a b => Labels a × Labels b

end AnchorWord

/-- An original typed anchor word, including each port current
and the coefficient state of every label. -/
structure MarkedAnchorChart (R : ResiduePalette P) (Label : Type) where
  width : ℕ
  side : Fin width → Bool
  current : Fin width → R.PortCurrent
  state : Label → PortState P width

namespace MarkedAnchorChart

variable {A B : Type}

/-- The empty anchor chart. -/
abbrev empty : MarkedAnchorChart R Unit where
  width := 0
  side := Fin.elim0
  current := Fin.elim0
  state _ := 1

/-- The pair of two anchor charts. -/
abbrev pair (a : MarkedAnchorChart R A) (b : MarkedAnchorChart R B) : MarkedAnchorChart R (A × B) where
  width := a.width+b.width
  side := Fin.append a.side b.side
  current := Fin.append a.current b.current
  state x := appendState (a.state x.1) (b.state x.2)

variable {LabelSort : Type} {Label : LabelSort → Type} (atom : ∀ s, MarkedAnchorChart R (Label s))

/-- The anchor chart of a word. -/
def word : (w : AnchorWord LabelSort) → MarkedAnchorChart R (w.Labels Label)
  | .empty => empty
  | .atom s => atom s
  | .pair a b => pair (word a) (word b)

end MarkedAnchorChart

local notation "K" => P.field.K

/-- The operator is placed at the two actual marked charts. The
exact scale does not depend on which labels are read. -/
structure MarkedAnchorRoute {A B : Type} (source : MarkedAnchorChart R A) (target : MarkedAnchorChart R B)
    (route : A → B) where
  placed : MarkedRectangularOperator R source.side target.side source.current target.current
  scale : Kˣ
  read : ∀ x, placed.act (source.state x) = (scale : K) • target.state (route x)

namespace MarkedAnchorRoute

variable {A B C D : Type}
variable {a : MarkedAnchorChart R A} {b : MarkedAnchorChart R B}
  {c : MarkedAnchorChart R C} {d : MarkedAnchorChart R D}
variable {f : A → B} {g : B → C} {h : C → D}

/-- The series composition of routes. -/
def series (F : MarkedAnchorRoute a b f) (G : MarkedAnchorRoute b c g) : MarkedAnchorRoute a c (g ∘ f) where
  placed := F.placed.series G.placed
  scale := F.scale*G.scale
  read x := by rw [act_series,F.read,act_smul,G.read,smul_smul,Units.val_mul]; rfl

/-- The parallel composition of routes. -/
def parallel (F : MarkedAnchorRoute a b f) (G : MarkedAnchorRoute c d h) :
    MarkedAnchorRoute (a.pair c) (b.pair d) (fun x => (f x.1,h x.2)) where
  placed := F.placed.parallel G.placed
  scale := F.scale*G.scale
  read x := by
    change (F.placed.parallel G.placed).act (appendState (a.state x.1) (c.state x.2)) =
      ((F.scale*G.scale : Kˣ) : K) • appendState (b.state (f x.1)) (d.state (h x.2))
    rw [act_parallel,F.read,G.read,appendState_scaled,Units.val_mul]

/-- The empty route. -/
def empty : MarkedAnchorRoute (MarkedAnchorChart.empty (R := R)) MarkedAnchorChart.empty id where
  placed := (UniformNeutralMarkedOperator.empty R false).castWordsAndCurrents
    (Subsingleton.elim _ _) (Subsingleton.elim _ _) (Subsingleton.elim _ _) (Subsingleton.elim _ _)
  scale := 1
  read x := by
    funext pins
    change _ = ((1 : K) • (1 : PortState P 0)) pins
    simp only [one_smul,Pi.one_apply]
    unfold act
    rw [table_castWordsAndCurrents]
    have one : ((UniformNeutralMarkedOperator.empty R false).table *ᵥ (1 : PortState P 0)) pins = 1 := by
      change (∑ ins : Fin 0 → Fin l ⊕ Fin r, (UniformNeutralMarkedOperator.empty R false).table pins ins * 1) = 1
      simp only [UniformNeutralMarkedOperator.table_empty,mul_one]
      let : Unique (Fin 0 → Fin l ⊕ Fin r) := ⟨⟨Fin.elim0⟩,fun _ => funext fun i => i.elim0⟩
      simp
    exact one

/-- A state-preserving change of the source's grouping keeps the
same route in the recast marked operator. -/
def recastSource {a' : MarkedAnchorChart R B} {b' : MarkedAnchorChart R D}
    {readA : B → A} {f : A → D} (F : MarkedAnchorRoute a b' f)
    (h : a'.width = a.width) (side : a.side ∘ Fin.cast h = a'.side)
    (current : a.current ∘ Fin.cast h = a'.current)
    (state : ∀ x, (fun pins => a'.state x (pins ∘ Fin.cast h)) = a.state (readA x)) :
    MarkedAnchorRoute a' b' (f ∘ readA) where
  placed := F.placed.recastArityWords h rfl side rfl current rfl
  scale := F.scale
  read x := by
    funext pins
    rw [act_recastArityWords,state,F.read]
    rfl

theorem appendState_assocRead {a₁ a₂ a₃ : ℕ} (u : PortState P a₁) (v : PortState P a₂)
    (w : PortState P a₃) :
    (fun pins => appendState u (appendState v w) (pins ∘ Fin.cast (Nat.add_assoc a₁ a₂ a₃).symm)) =
      appendState (appendState u v) w := by
  funext pins
  obtain ⟨⟨left,endPins⟩,rfl⟩ := (Fin.appendEquiv (a₁+a₂) a₃).surjective pins
  obtain ⟨⟨first,middle⟩,rfl⟩ := (Fin.appendEquiv a₁ a₂).surjective left
  change appendState u (appendState v w)
    (Fin.append (Fin.append first middle) endPins ∘ Fin.cast (Nat.add_assoc a₁ a₂ a₃).symm) =
      appendState (appendState u v) w (Fin.append (Fin.append first middle) endPins)
  have same : Fin.append (Fin.append first middle) endPins ∘ Fin.cast (Nat.add_assoc a₁ a₂ a₃).symm =
      Fin.append first (Fin.append middle endPins) := by
    rw [Fin.append_assoc]
    rfl
  rw [same]
  simp only [appendState_at]
  exact (mul_assoc (u first) (v middle) (w endPins)).symm

/-- Realize the change from the left grouping to the right
grouping with the three original identity placements. -/
def associateRight (F : MarkedAnchorRoute a a id) (G : MarkedAnchorRoute b b id)
    (H : MarkedAnchorRoute c c id) : MarkedAnchorRoute ((a.pair b).pair c)
      (a.pair (b.pair c)) (fun x => (x.1.1,x.1.2,x.2)) :=
  (F.parallel (G.parallel H)).recastSource (a' := (a.pair b).pair c)
    (readA := fun x => (x.1.1,x.1.2,x.2)) (Nat.add_assoc _ _ _)
    (Fin.append_assoc _ _ _).symm (Fin.append_assoc _ _ _).symm (by
      intro x
      funext pins
      have read := congrFun (appendState_assocRead (a.state x.1.1) (b.state x.1.2) (c.state x.2))
        (pins ∘ Fin.cast (Nat.add_assoc a.width b.width c.width))
      exact read.symm)

/-- Realize the opposite grouping on the same marked intervals. -/
def associateLeft (F : MarkedAnchorRoute a a id) (G : MarkedAnchorRoute b b id)
    (H : MarkedAnchorRoute c c id) : MarkedAnchorRoute (a.pair (b.pair c))
      ((a.pair b).pair c) (fun x => ((x.1,x.2.1),x.2.2)) :=
  ((F.parallel G).parallel H).recastSource (a' := a.pair (b.pair c))
    (readA := fun x => ((x.1,x.2.1),x.2.2)) (Nat.add_assoc _ _ _).symm
    (by
      change Fin.append (Fin.append a.side b.side) c.side ∘ Fin.cast (Nat.add_assoc _ _ _).symm =
        Fin.append a.side (Fin.append b.side c.side)
      rw [Fin.append_assoc]
      rfl)
    (by
      change Fin.append (Fin.append a.current b.current) c.current ∘ Fin.cast (Nat.add_assoc _ _ _).symm =
        Fin.append a.current (Fin.append b.current c.current)
      rw [Fin.append_assoc]
      rfl)
    (fun x => appendState_assocRead (a.state x.1) (b.state x.2.1) (c.state x.2.2))

/-- The actual COPY of two consecutive occupied charts uses the
single crossing of their own original placed anchor words. -/
def pairCopy (A : MarkedAnchorRoute a a id) (B : MarkedAnchorRoute b b id)
    (pass : MarkedAnchorRoute (a.pair b) (b.pair a) Prod.swap)
    (copyA : MarkedAnchorRoute a (a.pair a) (fun x => (x,x)))
    (copyB : MarkedAnchorRoute b (b.pair b) (fun x => (x,x))) :
    MarkedAnchorRoute (a.pair b) ((a.pair b).pair (a.pair b)) (fun x => (x,x)) where
  placed := pairedAnchorCopy A.placed B.placed pass.placed copyA.placed copyB.placed
  scale := (copyA.scale*copyB.scale)*(A.scale*pass.scale*B.scale)
  read x := by
    change (pairedAnchorCopy A.placed B.placed pass.placed copyA.placed copyB.placed).act
      (appendState (a.state x.1) (b.state x.2)) =
        (((copyA.scale*copyB.scale)*(A.scale*pass.scale*B.scale) : Kˣ) : K) •
          appendState (appendState (a.state x.1) (b.state x.2)) (appendState (a.state x.1) (b.state x.2))
    simpa only [Units.val_mul] using
      pairedAnchorCopy_read A.placed B.placed pass.placed copyA.placed copyB.placed
        (a.state x.1) (b.state x.2) A.scale B.scale pass.scale copyA.scale copyB.scale
        (A.read x.1) (B.read x.2) (pass.read x) (copyA.read x.1) (copyB.read x.2)

end MarkedAnchorRoute
end SymPlGH.TwoSorted
