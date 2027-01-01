module

public import SymPlGH.Paper.WireSystemRealisableBoxes

/-!
# The wires of the wire system at the matrix of the datum are ranges of realisable projections

At the wire system that finite type provides at the matrix of the datum (Lemma 14.13, the replay table of the route),
every wire is the range of a realisable orthogonal projection on colour wires: its coordinates are orthonormal
vectors on its physical word, and the projection onto their span is a nonzero multiple of the value of a plane
gadget (`wire_rangeProjection`). The same holds for every string of wires, whose range projection is placed on the
ranges (`string_rangeProjection`). Each side has finitely many displacement wires, the currents of the vacua of its
bank (`displacementWires_finite`).

Lemma 14.13.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.WireSystemRoute

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.CopyPartition SymPlGH.TwoSorted
  FieldReaderCycle

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q}
  {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q)
      D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T}
    {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)]
    [DecidableEq (ClassVariant D DL DR C)]

/-- The replay table of the route at its typing. -/
local notation "𝕋" => routeTable X (routeTyping X)

/-- **Every wire is the range of a realisable projection** (Lemma 14.13): the coordinates of a wire are orthonormal
vectors on its physical word of colour wires, and the orthogonal projection onto their span is a nonzero multiple of
the value of a plane gadget. -/
theorem wire_rangeProjection (n : ℕ) (hn : n ∈ (𝕋).oldLetters) :
    (∀ a b, a < (𝕋).alphabet.dim n → b < (𝕋).alphabet.dim n →
      ∑ c : Fin (tableRailFine (𝕋).L (routeLetters X).fine n).length → (Fin q ⊕ Fin q),
        star (tableRailEmbed (𝕋).L (routeLetters X).embed n a (List.ofFn c)) *
          tableRailEmbed (𝕋).L (routeLetters X).embed n b (List.ofFn c) = if a = b then 1 else 0) ∧
    LetterProjection (R := D.residuePalette) (routeLetters X).ι (tableRailFine (𝕋).L (routeLetters X).fine)
      (tableRailEmbed (𝕋).L (routeLetters X).embed)
      (tableRailCurrent D.residuePalette (𝕋).L (routeLetters X).current) (𝕋).alphabet.dim n :=
  ⟨(routeRailCoords X).iso n (List.mem_append_left _ hn),
    (routeRailCoords X).projection n (List.mem_append_left _ hn)⟩

/-- **Every string of wires is the range of a realisable projection** (Lemma 14.13): the identity of the coordinates
of a string of wires is placed on the ranges, that is, the projection of the colour wires onto the range of the
string is a nonzero multiple of the value of a plane gadget. -/
theorem string_rangeProjection (Y : Word) (hY : ∀ a ∈ Y, a.1 ∈ (𝕋).oldLetters) :
    RangeMap D.residuePalette (routeLetters X).ι (tableRailFine (𝕋).L (routeLetters X).fine)
      (tableRailEmbed (𝕋).L (routeLetters X).embed)
      (tableRailCurrent D.residuePalette (𝕋).L (routeLetters X).current) (𝕋).alphabet.dim Y Y
      (fun o i => if o = i then 1 else 0) :=
  RangeMap.projector (routeRailCoords X).empty (routeRailCoords X).currentLength (routeRailCoords X).projection Y
    (mem_railLetters hY)

/-- **Each side has finitely many displacement wires** (Lemma 14.13): the currents of the vacua of its bank. -/
theorem displacementWires_finite (s : Bool) :
    {N : ℕ | ∃ ω ∈ (𝕋).vacua s, N = (routeExtraction X).vacLetter ω}.Finite :=
  (List.finite_toSet (((𝕋).vacua s).map (routeExtraction X).vacLetter)).subset fun _ ⟨_, hω, e⟩ =>
    e ▸ List.mem_map_of_mem hω

end SymPlGH.Paper.WireSystemRoute
