module

public import SymPlGH.Problem.Marked.MarkedRectangularParallel

/-!
# An ordered bundle of charged one-site maps

Parallel copies retain their individual ports and the exact
input and output charges. The same physical one-site table
appears in each factor, including at a zero charge.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.MarkedRectangularOperator

open scoped Classical BigOperators

variable {l r a b : ℕ} {P : Presentation l r} {R : ResiduePalette P} {inputSide outputSide : Bool}
variable {inputGrade outputGrade : R.PortCurrent}

local notation "inputSites[" m "]" => (fun _ : Fin m => inputSide)
local notation "outputSites[" m "]" => (fun _ : Fin m => outputSide)
local notation "inputTags[" m "]" => (fun _ : Fin m => inputGrade)
local notation "outputTags[" m "]" => (fun _ : Fin m => outputGrade)
local notation "Colour" => Fin l ⊕ Fin r

theorem MarkedChargedLineBundle.appendConst {X : Type} (x : X) :
    Fin.append (fun _ : Fin a => x) (fun _ : Fin b => x) = fun _ => x := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · rw [Fin.append_left]
  · rw [Fin.append_right]
open MarkedChargedLineBundle

def changeHomogeneousCuts {u v : Fin a → Bool} {p q : Fin a → R.PortCurrent}
    (G : MarkedRectangularOperator R u v p q)
    (inShore : u = inputSites[a]) (outShore : v = outputSites[a])
    (inCurrent : p = inputTags[a]) (outCurrent : q = outputTags[a]) :
    MarkedRectangularOperator R inputSites[a] outputSites[a] inputTags[a] outputTags[a] := by
  subst u v p q
  exact G

private theorem table_changeHomogeneousCuts {u v : Fin a → Bool} {p q : Fin a → R.PortCurrent}
    (G : MarkedRectangularOperator R u v p q)
    (inShore : u = inputSites[a]) (outShore : v = outputSites[a])
    (inCurrent : p = inputTags[a]) (outCurrent : q = outputTags[a]) :
    (changeHomogeneousCuts G inShore outShore inCurrent outCurrent).table = G.table := by
  subst u v p q
  rfl

def appendChargedCuts
    (G : MarkedRectangularOperator R inputSites[a] outputSites[a] inputTags[a] outputTags[a])
    (H : MarkedRectangularOperator R inputSites[b] outputSites[b] inputTags[b] outputTags[b]) :
    MarkedRectangularOperator R inputSites[a+b] outputSites[a+b] inputTags[a+b] outputTags[a+b] :=
  changeHomogeneousCuts (G.parallel H) (appendConst inputSide) (appendConst outputSide)
    (appendConst inputGrade) (appendConst outputGrade)

private theorem table_appendChargedCuts
    (G : MarkedRectangularOperator R inputSites[a] outputSites[a] inputTags[a] outputTags[a])
    (H : MarkedRectangularOperator R inputSites[b] outputSites[b] inputTags[b] outputTags[b])
    (y₁ x₁ : Fin a → Colour) (y₂ x₂ : Fin b → Colour) :
    (appendChargedCuts G H).table (Fin.append y₁ y₂) (Fin.append x₁ x₂) = G.table y₁ x₁ * H.table y₂ x₂ := by
  rw [appendChargedCuts,table_changeHomogeneousCuts,table_parallel]

/-- Each of the positive number of charged copies remains a
separate ordered arm. -/
def chargedRectangularLineBundle (G : MarkedRectangularOperator R inputSites[1] outputSites[1] inputTags[1] outputTags[1]) :
    (n : ℕ) → MarkedRectangularOperator R inputSites[n+1] outputSites[n+1] inputTags[n+1] outputTags[n+1]
  | 0 => G
  | n+1 => appendChargedCuts (chargedRectangularLineBundle G n) G

/-- The value is the product of the independent ordered arms. -/
theorem table_chargedRectangularLineBundle
    (G : MarkedRectangularOperator R inputSites[1] outputSites[1] inputTags[1] outputTags[1])
    (n : ℕ) (out input : Fin (n+1) → Colour) :
    (chargedRectangularLineBundle G n).table out input = ∏ i, G.table (fun _ => out i) (fun _ => input i) := by
  induction n with
  | zero =>
    have a (pins : Fin 1 → Colour) : (fun _ : Fin 1 => pins 0) = pins :=
      funext fun i => congrArg pins (Fin.eq_zero i).symm
    rw [chargedRectangularLineBundle,Fin.prod_univ_one,a out,a input]
  | succ n ih =>
    obtain ⟨⟨y₁,y₂⟩,rfl⟩ := (Fin.appendEquiv (n+1) 1).surjective out
    obtain ⟨⟨x₁,x₂⟩,rfl⟩ := (Fin.appendEquiv (n+1) 1).surjective input
    change (chargedRectangularLineBundle G (n+1)).table (Fin.append y₁ y₂) (Fin.append x₁ x₂) =
      ∏ i, G.table (fun _ => Fin.append y₁ y₂ i) (fun _ => Fin.append x₁ x₂ i)
    rw [chargedRectangularLineBundle,table_appendChargedCuts,ih]
    conv_rhs => rw [Fin.prod_univ_add,Fin.prod_univ_one]
    have a (pins : Fin 1 → Colour) : (fun _ : Fin 1 => pins 0) = pins :=
      funext fun i => congrArg pins (Fin.eq_zero i).symm
    simp only [Fin.append_left,Fin.append_right,a y₂,a x₂]

variable {side : Bool} {g : R.PortCurrent}

local notation "site[" m "]" => (fun _ : Fin m => side)
local notation "tag[" m "]" => (fun _ : Fin m => g)

/-- The ordered bundle of a one-shore return at its original
charge. -/
def chargedLineBundle (G : MarkedRectangularOperator R site[1] site[1] tag[1] tag[1])
    (n : ℕ) : MarkedRectangularOperator R site[n+1] site[n+1] tag[n+1] tag[n+1] :=
  chargedRectangularLineBundle G n

/-- The same-shore bundle has the product read of its original
independent copies. -/
theorem table_chargedLineBundle
    (G : MarkedRectangularOperator R site[1] site[1] tag[1] tag[1])
    (n : ℕ) (out input : Fin (n+1) → Colour) :
    (chargedLineBundle G n).table out input = ∏ i, G.table (fun _ => out i) (fun _ => input i) :=
  table_chargedRectangularLineBundle G n out input

end SymPlGH.TwoSorted.MarkedRectangularOperator
