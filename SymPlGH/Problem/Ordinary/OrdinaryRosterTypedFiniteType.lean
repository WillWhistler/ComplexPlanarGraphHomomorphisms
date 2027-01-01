module

public import SymPlGH.Problem.Marked.MarkedMixedChannelFamily
public import SymPlGH.Problem.Ordinary.OrdinaryRosterMarkedFiniteType

/-!
# Whole-word finiteness for a typed ordinary roster

Each supported exact Gram is read in the chart of its own
ordered word. Finitely many sorts give finitely many such sets.
The fixed-roster theorem then applies to the reflected pairings
at every longer ordered word.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.FramedProductData

open Matrix SymPlGH SymPlGH.CopyPartition
open scoped Classical NumberField

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  (D : FramedProductData P R) {S : Type} {Code : S → Type} [∀ s, Fintype (Code s)]
  (shore : S → Bool) (chart : ∀ s, Matrix (Fin 1 → Fin l ⊕ Fin r) (Code s) ℂ)

local notation "site[" q "]" => (fun _ : Fin 1 => q)
local notation "double[" q "]" => MarkedRectangularOperator.neutralChannelWord q
local notation "ordered_pair[" q "," p "]" => MarkedRectangularOperator.mixedChannelWord q p
local notation "pairChart[" J "]" => bentCupInclusion J

/-- The mixed joint cut and both single-port cuts describe the
same trace-one reduced Gram on its ordered code word. -/
def normalizedNeutralMixedAdjacentGrams (s t : S) : Set (Matrix (Code s × Code t) (Code s × Code t) ℂ) :=
  {G | G.trace = 1 ∧ ∃ (Z : Type) (_ : Fintype Z) (U : Matrix (Code s × Code t) Z ℂ),
    G = U * Uᴴ ∧
    G ∈ D.neutralCodeMapBank ordered_pair[shore s,shore t] ordered_pair[shore s,shore t]
      (adjacentCodeInclusion (chart s) (chart t)) (adjacentCodeInclusion (chart s) (chart t)) ∧
    (adjacentLeftFactor U * (adjacentLeftFactor U)ᴴ) ∈
      D.neutralCodeMapBank site[shore s] site[shore s] (chart s) (chart s) ∧
    (adjacentRightFactor U * (adjacentRightFactor U)ᴴ) ∈
      D.neutralCodeMapBank site[shore t] site[shore t] (chart t) (chart t)}

variable {C K : Type} [Field K] (embed : K →+* ℂ) (coordinates : ∀ s, Code s → C)
def exactSupportedGrams {X Y : Type}
    (index : Y → X) (complex : Set (Matrix Y Y ℂ)) : Set (Matrix X X K) :=
  {G | (∀ i j, i ∉ Set.range index ∨ j ∉ Set.range index → G i j = 0) ∧
    ordinaryGramRead embed index G ∈ insert 0 complex}

/-- The exact site Grams, zero off the chosen site's coordinates. -/
def ordinaryTypedSiteGrams : Set (Matrix (Fin 1 → C) (Fin 1 → C) K) :=
  ⋃ s : S, exactSupportedGrams embed (fun x : Code s => fun _ : Fin 1 => coordinates s x)
    (D.normalizedNeutralSiteGrams (shore s) (chart s))

/-- The exact adjacent Grams, with support in their original
ordered words. Both orientations of a pair may be used. -/
def ordinaryTypedAdjacentGrams : Set (Matrix (Fin 2 → C) (Fin 2 → C) K) :=
  ⋃ p : S × S, exactSupportedGrams embed
    (fun x : Code p.1 × Code p.2 => ![coordinates p.1 x.1,coordinates p.2 x.2])
    (D.normalizedNeutralMixedAdjacentGrams shore chart p.1 p.2)


variable [Fintype C] [Finite S] [NumberField K]

end SymPlGH.TwoSorted.FramedProductData
