module

public import SymPlGH.Problem.AnnularFanDrawing

/-!
# Separating the two routed spins on each coordinate

The selected spoke reaches the outer rail, which connects it to
the first terminal. Every other leg joins the inner rail cut at
the selected spoke. That rail reaches the second terminal up its
own spoke.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.IsingProbes.AnnularFan

open PlanarHom.FinitePermutationCycles
open scoped Classical

variable {n d : ℕ}

def LeftLive (selected : Fin n) (v : Site n d) : Prop :=
  v.2 = legColumn selected ∨ (v.1.val = d ∧ v.2 ≠ rightColumn n)

def RightLive (level : Fin d) (v : Site n d) : Prop :=
  v.1.val = level.val ∨
    (v.2 = rightColumn n ∧ level.val ≤ v.1.val) ∨
    ((0 < v.2.val ∧ v.2.val < n+1) ∧ v.1.val ≤ level.val)

/-- The component of an auxiliary site at one coordinate. A
spectator site carries an unconstrained Boolean spin there. -/
def route (selected : Fin n) (level : Fin d) (v : Site n d) : Option Bool :=
  if LeftLive selected v then some false
  else if RightLive level v then some true else none

/-- The source site of an edge, if it has one. -/
def sourceSite : Edge n d → Option (Site n d)
  | .arm _ => none
  | .spoke r j => some (r.castSucc, j)
  | .rail r j _ => some (r, j)

/-- The target site of an edge. -/
def targetSite : Edge n d → Site n d
  | .arm j => (0, legColumn j)
  | .spoke r j => (r.succ, j)
  | .rail r j _ => (r, finRotate (n+2) j)

/-- A route equality is used only when both ends of an auxiliary
edge belong to the same terminal component. -/
def WireOn (selected : Fin n) (level : Fin d) (e : Edge n d) : Prop :=
  ∃ u b, sourceSite e = some u ∧
    route selected level u = some b ∧ route selected level (targetSite e) = some b

/-- The port-side leg edges remain weighted. This condition
describes the equality edges between the auxiliary sites. -/
def RespectsWires (selected : Fin n) (level : Fin d) (x : Site n d → Bool) : Prop :=
  ∀ e u b, sourceSite e = some u →
    route selected level u = some b → route selected level (targetSite e) = some b →
      x u = x (targetSite e)

/-- The left column has index zero. -/
@[simp] theorem leftColumn_val (n : ℕ) : (leftColumn n).val = 0 := rfl
/-- The right column has index `n + 1`. -/
@[simp] theorem rightColumn_val (n : ℕ) : (rightColumn n).val = n+1 := rfl
/-- The column of leg `j` has index `j + 1`. -/
@[simp] theorem legColumn_val (j : Fin n) : (legColumn j).val = j.val+1 := rfl

end SymPlGH.IsingProbes.AnnularFan
