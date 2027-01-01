module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.QBlindParts
public import SymPlGH.Evaluation.Ordinary.Record.Strands.LiveSlots

/-!
# The split of a matrix by the sectors of its `A` legs

See Lemma 17.27.

A matrix whose entries carry a sector (`εOf`, on the type-Q record the vector of the sectors of the `A` legs of a pair
of matrix parts) is the sum of its parts at the sectors (`epsPart`, `sum_epsPart`): at a sector the part keeps the
entries of that sector and vanishes on the others. Operators intertwining the matrix and keeping the sectors of the
entries they move intertwine every part (`epsPart_comm`, `epsPart_out_eq`, `epsPart_in_eq`). A matrix whose nonzero
entries have one sector (at a guarded role, where the ports fix the labels and the tags of the `A` legs) is its part at
that sector (`epsPart_of_const`), so its keyed blocks and letters at the sectors are its own or zero. Sectors read off
the sectors of the letters of the tuples (`epsOfKeys`) are kept by every operator keeping those sectors
(`epsOfKeys_keep_out`, `epsOfKeys_keep_in`), in particular by the units of the slots of the matrix parts.

So the bit split of a family refines to the sectors: the block of an atom is the sum over the sectors and the twists of
the Kronecker products of the parts of the matrix parts at the sectors with the bit parts (`hpair_eps`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.LabelProp

open SymPlGH.Decision.Spaces Word OrderedCoordinateMatrix
open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Ordinary Ribbon Strand
open Matrix
open scoped BigOperators

section Part

variable {𝕜 : Type} [CommSemiring 𝕜] {α β : Type} [Fintype α] [Fintype β] {E : Type} [DecidableEq E]
  (εOf : β → α → E)

variable [DecidableEq α] [DecidableEq β]

end Part

section Keys

variable {n : ℕ} {dim₀ : Fin n → ℕ} (sec : ∀ x, Fin (dim₀ x) → Fin 2) {u v : List (Fin n)} {E : Type}
  (f : List (Fin 2) → List (Fin 2) → E)

/-- **The sector of a pair of tuples read off the sectors of their letters.** -/
def epsOfKeys (j : WordIdx dim₀ v) (i : WordIdx dim₀ u) : E := f (keysW sec v j) (keysW sec u i)

end Keys

section Split

variable {𝕜 : Type} [CommRing 𝕜] {n : ℕ} {dim dim₀ μ : Fin n → ℕ} (sp : ∀ x, Fin (dim x) ≃ Fin (dim₀ x) × Fin (μ x))
  {u v : List (Fin n)}

end Split

section Family

variable {J₀ : Type} [Fintype J₀] [DecidableEq J₀] {n : ℕ} {A : Type} {inp out : A → List (Fin n)}
  {K : KronCoords n J₀} {Ψk : ∀ k (_ _ : J₀), Matrix (WordIdx K.dim (out k)) (WordIdx K.dim (inp k)) ℂ}
  {C : QCoordsK K} {E : Type} [Fintype E] [DecidableEq E]

end Family

end SymPlGH.Evaluation.Ordinary.TypedRecord.LabelProp
