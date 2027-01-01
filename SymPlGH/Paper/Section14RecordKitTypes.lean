module

public import SymPlGH.Paper.Section14RecordKitRoute

/-!
# The listed readouts of the kit at the matrix of the datum are typed

Every listed readout of the kit at the matrix of the datum (`routeBlocks`) is a decoder of the table listed at the
type `([], Z ++ [A_s])`, `Z` the string of its wire type and `A_s` the colour wire of its side: the readouts `k_f` of
the weights at the strings `Z_f` (Lemma 14.21), the readouts of (B2) at the currents of the vacua (Lemma 14.13).

Lemmas 14.13 and 14.21, proof of Lemma 14.23.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14RecordKit

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.CopyPartition SymPlGH.TwoSorted
  FieldReaderCycle SymPlGH.Paper.WireSystemRoute SymPlGH.Decision.Even.Exist SymPlGH.Decision.Even.Open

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
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)]
    [DecidableEq (ClassVariant D DL DR C)]

/-- The replay table of the route at its typing. -/
local notation "𝕋" => routeTable X (routeTyping X)

/-- **The readout of (B2) at a vacuum is listed at its type**: `([], [N^∨, A_s])`. -/
theorem vacDecoder_typed {s : Bool} {ω : ℕ} (hω : ω ∈ (𝕋).vacua s) :
    (([] : Word), [((routeExtraction X).vacLetter ω, true), ((𝕋).L.strand s, false)]) ∈
      (routeTableInputs X).decoderTypes ((routeExtraction X).vacDecoder ω) := by
  obtain ⟨M, rfl⟩ := EvenTableInputs.exists_vacuum_of_mem_vacua (route_fd X) (routeTyping X) hω
  have hd : (routeExtraction X).vacDecoder (EvenTableInputs.labelNumber
      (.vacuum s M : TableLabel (TableBank DL DR) (NormalState D period) (SeedCat D period))) =
      EvenTableInputs.labelNumber
        (.vacuumDecoder s M : TableLabel (TableBank DL DR) (NormalState D period) (SeedCat D period)) := by
    show (routeTableInputs X).foldVacDecoder _ = _
    simp only [EvenTableInputs.foldVacDecoder, EvenTableInputs.tableLabelAt_number]
  rw [hd, routeExtraction_vacLetter X s M]
  simp only [EvenTableInputs.decoderTypes, EvenTableInputs.tableLabelAt_number, List.mem_singleton]
  rfl

/-- **Every listed readout of the kit is listed at its type** `([], Z ++ [A_s])`. -/
theorem routeBlocks_labelTyped (s : Bool) {d : ℕ} (hd : d ∈ (routeBlocks X).decs s) :
    (([] : Word), (routeBlocks X).wl ((routeBlocks X).block s d) ++ [((𝕋).L.strand s, false)]) ∈
      (routeTableInputs X).decoderTypes ((routeBlocks X).label s d) := by
  rcases mem_routeDecs X hd with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · have hb : (routeBlocks X).block s d = zBlock s (d / 2) := by
      show (if d % 2 = 0 then _ else _) = _; rw [if_pos h₁]
    have hl : (routeBlocks X).label s d = (routeEnt X).dec s (d / 2) := by
      show (if d % 2 = 0 then _ else _) = _; rw [if_pos h₁]
    rw [hb, hl]
    show (([] : Word), routeWl X (zBlock s (d / 2)) ++ _) ∈ _
    rw [routeWl_z h₂]
    exact (routeEnt_spec X).2.2.2.2.2.2 s (d / 2) h₂
  · have hb : (routeBlocks X).block s d = bankBlock s (d / 2) := by
      show (if d % 2 = 0 then _ else _) = _; rw [if_neg (by omega)]
    have hl : (routeBlocks X).label s d = (routeExtraction X).vacDecoder (d / 2) := by
      show (if d % 2 = 0 then _ else _) = _; rw [if_neg (by omega)]
    rw [hb, hl]
    show (([] : Word), routeWl X (bankBlock s (d / 2)) ++ _) ∈ _
    rw [routeWl_bank h₂]
    exact vacDecoder_typed X h₂

end Route

end SymPlGH.Paper.Section14RecordKit
