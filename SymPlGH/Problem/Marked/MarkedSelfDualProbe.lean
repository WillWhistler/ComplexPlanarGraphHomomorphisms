module

public import SymPlGH.Problem.Marked.MarkedConjugateMixedProbe

/-!
# The self-dual charts of the elementary probe carriers

A real one-site chart and a Hermitian matrix-host chart agree
with their genuine dual charts. On a constant shore word the
same actual passage can therefore supply the dual placement.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.MarkedRectangularOperator

open scoped Matrix Classical

variable {l r a b : ℕ} {P : Presentation l r} {R : ResiduePalette P} {I D : Type}

local notation "Colour" => Fin l ⊕ Fin r

/-- A real one-site probe has the original basis on its dual cut. -/
theorem reverseDualProbeChart_oneSite
    (J : Matrix (Fin 1 → Colour) D ℂ) (real : ∀ p i, star (J p i) = J p i) :
    reverseDualProbeChart J = J := by
  ext p i
  change star (J (p ∘ Fin.rev) i) = J p i
  have same : p ∘ Fin.rev = p := by
    funext k
    fin_cases k
    rfl
  rw [same,real]

variable {probe : Fin b → Bool} {side : Bool} [Fintype I] [Fintype D]
  (colour : I ↪ (Fin l ⊕ Fin r))
  (J : Matrix (Fin b → Fin l ⊕ Fin r) D ℂ)

local notation "site" => (fun _ : Fin 1 => side)
local notation "S" => physicalPinChart (singleHostNumbering colour)

/-- If the word and chart are self-dual, the original physical
passage supplies the genuine dual chart required by the mixed
reader without a new gadget or a new scalar. -/
theorem exists_dualProbe_of_selfDualChart
    (word : probe ∘ Fin.rev = probe) (chart : reverseDualProbeChart J = J)
    (B : Matrix (I×D) (D×I) ℂ)
    (G : MarkedRectangularOperator R (Fin.append probe site) (Fin.append site probe) 0 0)
    (embed : P.field.K →+* ℂ) (s : P.field.K)
    (read : G.table.map embed = embed s • (orderedProductChart S J * B * (orderedProductChart J S)ᴴ)) :
    ∃ H : MarkedRectangularOperator R (Fin.append (probe ∘ Fin.rev) site)
        (Fin.append site (probe ∘ Fin.rev)) 0 0,
      H.table.map embed = embed s • (orderedProductChart S (reverseDualProbeChart J) * B *
        (orderedProductChart (reverseDualProbeChart J) S)ᴴ) := by
  rw [word,chart]
  exact ⟨G,read⟩

end SymPlGH.TwoSorted.MarkedRectangularOperator
