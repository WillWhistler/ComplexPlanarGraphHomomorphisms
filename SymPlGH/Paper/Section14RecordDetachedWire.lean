module

public import SymPlGH.Paper.Section14RecordDetachedGram
public import SymPlGH.Paper.WireSystemRealisableBoxes
public import SymPlGH.Even.Direct.Even.EvenIslandCandidates

/-!
# The displacement wire of a detached tree at the matrix of the datum (Lemma 14.22)

At the wire system that finite type provides at the matrix of the datum (the replay table of the route), a realisable
vector `ψ` on a string of wires that does not vanish has the matrices `G_μ` in a displacement wire of each side: the
projection of the current of some base vector of the side fixes the matrix `A_ψ` (the part `The left colour` of the
proof of Lemma 14.34). This is `exists_wire_of_realisable`. With the transparency of `ψ` to the colour of the other
side, the map `φ_ψ` sends the base vector to `ψ` and commutes with the passages of both colours
(`wire_baseVectorForm`).

Lemmas 14.34 and 14.22.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.CopyPartition SymPlGH.TwoSorted
  FieldReaderCycle SymPlGH.Paper.WireSystemRoute
open scoped BigOperators

section Route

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
  {X : RouteEntrance D DL DR C} [Fintype (ClassVariant D DL DR C)]
    [DecidableEq (ClassVariant D DL DR C)]

/-- The replay table of the route at its typing. -/
local notation "𝕋" => routeTable X (routeTyping X)

/-- **A nonzero realisable vector has its range in the current of a base vector of each side** (Lemma 14.34, `The
left colour`, at the matrix of the datum). -/
theorem exists_wire_of_realisable (s : Bool) {Y : Word} (hY : ∀ a ∈ Y, a.1 ∈ (𝕋).oldLetters)
    {ψ : List ℕ → (routeLetters X).K.K} (h : IsRealisable X Y ψ)
    (nz : ∃ y, Valid (𝕋).old.dim Y y ∧ ψ y ≠ 0) :
    ∃ ω ∈ (𝕋).vacua s, IslandRangeConj (𝕋) (routeExtraction X) s (routeIslands X s).chart ω Y ψ := by
  obtain ⟨y, vy, hy⟩ := nz
  rcases h with h | h
  · obtain ⟨u, hu⟩ := exists_wordAssign_of_valid (dim := (routeLetters X).dim) (W := Y) vy
    obtain ⟨M, hM⟩ := (routeTableInputs X).exists_bank_of_state (route_fd X) (routeTyping X) (routeRailCoords X) s Y
      (fun a ha => ⟨mem_railLetters hY a ha, hY a ha⟩) h ⟨u, by rw [hu]; exact hy⟩
    exact ⟨_, (routeTableInputs X).vacuum_mem_vacua (route_fd X) (routeTyping X) s M,
      (routeTableInputs X).rangeConj_of_occupied (route_fd X) (routeTyping X) (routeExtraction X)
        (routeExtraction_vacLetter X) (routeLetters X).star_emb s M Y ψ hM⟩
  · exact absurd (h y [] ((𝕋).valid_alphabet_of_old hY vy) List.Forall₂.nil) hy

end Route

end SymPlGH.Paper.Section14Record
