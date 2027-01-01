module

public import SymPlGH.Problem.Spectator.SpectatorWalshQuotient

/-!
# Values under the Walsh quotient

Each free physical copy contributes the same factor after summing
the two edge phases. Odd degree forces a diagonal mask at the
vertex. At a pinned vertex, the chosen copy has phase one.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false

namespace SymPlGH.TwoSorted.Spectator

open SymPlGH
open scoped Classical BigOperators
open SymPlGH.TwoSorted.CyclicBoundaryGadget (weightedBaseValue_uniformEdges)

variable {l r period : ℕ} {P : Presentation l r} {R : ResiduePalette P} (positive : 0 < period)

local notation "Expanded" => expandedResidue R period positive
local notation "Physical" => expandedPresentation R period
local notation "Quotient" => walshResidue (R := R) positive
local notation "Walsh" => walshPresentation R period
local notation "K" => P.field.K


def SpectatorWalshQuotientValue.copyOf (d : ℕ) (i : Fin (d*8)) : Fin 2 :=
  ((physicalColourNumber d).symm i).2.2
open SpectatorWalshQuotientValue

def colourWithCopy (d : ℕ) : Fin (d*4) × Fin 2 ≃ Fin (d*8) :=
  (Equiv.prodCongr (walshColourNumber d).symm (Equiv.refl _)).trans
    ((Equiv.prodAssoc _ _ _).trans (physicalColourNumber d))

@[simp] theorem forgetCopy_colourWithCopy (d : ℕ) (x : Fin (d*4) × Fin 2) :
    forgetCopy d (colourWithCopy d x) = x.1 := by
  simp [forgetCopy,colourWithCopy]

@[simp] theorem copyOf_colourWithCopy (d : ℕ) (x : Fin (d*4) × Fin 2) :
    copyOf d (colourWithCopy d x) = x.2 := by
  simp [copyOf,colourWithCopy]

private def pinScale {F : Type} [Field F] {A : Type} (pin : Option A) : F :=
  if pin.isSome then 1 else 2

variable {n : ℕ} {word : Fin n → Bool}

/-- The zero-copy section keeps the two colour shores disjoint. -/
def zeroCopyBoundary (a : Fin n → Fin (l*4) ⊕ Fin (r*4)) :
    Fin n → Fin (l*8) ⊕ Fin (r*8) :=
  Sum.map (zeroCopy l) (zeroCopy r) ∘ a

/-- The zero-copy boundary keeps shores. -/
@[simp] theorem zeroCopyBoundary_shore (a : Fin n → Fin (l*4) ⊕ Fin (r*4)) (i : Fin n) :
    shoreSide (zeroCopyBoundary a i) = shoreSide (a i) := by
  cases read : a i <;> simp [zeroCopyBoundary,read,shoreSide]

end SymPlGH.TwoSorted.Spectator
