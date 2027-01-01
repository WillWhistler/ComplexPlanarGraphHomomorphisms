module

public import SymPlGH.Paper.Section14RecordKitCatalogueCovers
public import SymPlGH.Paper.Section14RecordPlusRunsMoveM2Covered
public import SymPlGH.Paper.Section14RecordPlusRotLettersKit

/-!
# The catalogue of the expansion covers the transports of the rotations at the matrix of the datum (proof of Lemma 14.23)

The rotation of a base-vector form across the string `Q` of a node of the program carries a bank wire `b` by the
inverse map `β` from the carried wire `rotWire s Q b` followed by `Q` to `Q` followed by `b`. At the matrix of the
datum the catalogue of the expansion has this transport (`concreteCat_rotCovered`): the current of the carried wire is
the current of `b` transported across the spelled string of `Q`, and the transport across its dual brings it back.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Open
open SymPlGH.Decision.Even.Exist
open SymPlGH.Paper.Section14OpenUnmarked
open SymPlGH.Paper.Section14RecordKit SymPlGH.Paper.WireSystemRoute

section Route

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  (r : ℕ) (e : routeBank X = fun s b => (recordKit X r).bank s ((recordKit X r).wire b))

/-- The replay table of the route at its typing. -/
local notation "𝕋" => routeTable X (routeTyping X)

/-! ## The transports of the rotations -/

/-- **The catalogue covers the transports of the rotations** at the matrix of the datum. -/
theorem concreteCat_rotCovered : (plusCatalogue X (routeBlocks X) (routeBanks X)).RotCovered (recordKit X r) (e ▸ routeFormOps X r) := by
  refine ⟨⟨plusCatalogue_bankClosed X _ _, plusCatalogue_wiresOld X _ _⟩, ?_⟩
  intro ws p s b hp hbk _
  have hb : b ∈ (routeBanks X).banks s := recordKit_bank_iff.mp hbk
  have hinv : (e ▸ routeFormOps X r).rotInv = true := routeFormOps_cast_rotInv X r e
  rw [routeFormOps_cast_rotWire, hinv]
  set Q := ws.word p
  set w := rotWire X s Q b
  obtain ⟨hω, -⟩ := bankWire_digits hb
  obtain ⟨-, hl, hwb, hv, -⟩ := rotWire_facts hb Q
  set ω := (routeBanks X).vacOf b
  set E := routeExtraction X
  have hflat : (plusCatalogue X (routeBlocks X) (routeBanks X)).flatW Q = expandW (routeBlocks X).wl Q := flatWord_eq_expandW _ Q
  have hwl : (plusCatalogue X (routeBlocks X) (routeBanks X)).wl ((recordKit X r).wire w) =
      [(E.transported (expandW (routeBlocks X).wl Q) (E.vacLetter ω), true)] := by
    show (routeBlocks X).wl w = _
    rw [(routeBanks X).bankWord s w hwb, hv, hl]
  have hnn : (plusCatalogue X (routeBlocks X) (routeBanks X)).wl ((recordKit X r).wire b) = [(E.vacLetter ω, true)] :=
    (routeBanks X).bankWord s b hb
  have hold : ∀ a ∈ expandW (routeBlocks X).wl Q, a.1 ∈ (𝕋).oldLetters := expandW_old (routeBlocks X) Q
  have hold' : ∀ a ∈ WordNode.dualWord (expandW (routeBlocks X).wl Q), a.1 ∈ (𝕋).oldLetters := by
    intro a ha
    simp only [WordNode.dualWord, List.mem_map, List.mem_reverse] at ha
    obtain ⟨a', ha', rfl⟩ := ha
    exact hold a' ha'
  have hbank := vacLetter_bankLetter hω
  have hback : E.transported (WordNode.dualWord (expandW (routeBlocks X).wl Q))
      (E.transported (expandW (routeBlocks X).wl Q) (E.vacLetter ω)) = E.vacLetter ω :=
    E.transportedDual s _ hω _ hold (expandW_based (routeBlocks X) Q)
  have tr₁ := routeTrW X (routeTyping X) (expandW (routeBlocks X).wl Q) hold (E.vacLetter ω) hbank
  have hN : E.transported (expandW (routeBlocks X).wl Q) (E.vacLetter ω) ∈ (routeLetters X).bankLetterList := tr₁.2
  have tr₂ := routeTrW X (routeTyping X) (WordNode.dualWord (expandW (routeBlocks X).wl Q)) hold' _ hN
  have hdual : (plusCatalogue X (routeBlocks X) (routeBanks X)).trW (WordNode.dualWord ((plusCatalogue X (routeBlocks X) (routeBanks X)).flatW Q))
      (E.transported (expandW (routeBlocks X).wl Q) (E.vacLetter ω)) = E.vacLetter ω := by
    rw [hflat]
    show trW (routeTr (routeKeyData X (routeTyping X))) _ _ = _
    rw [tr₂.1]
    exact hback
  have hfwd : (plusCatalogue X (routeBlocks X) (routeBanks X)).trW ((plusCatalogue X (routeBlocks X) (routeBanks X)).flatW Q) (E.vacLetter ω) =
      E.transported (expandW (routeBlocks X).wl Q) (E.vacLetter ω) := by
    rw [hflat]
    exact tr₁.1
  show _ ∧ _
  refine ⟨hp, ?_⟩
  right
  refine ⟨E.transported (expandW (routeBlocks X).wl Q) (E.vacLetter ω), (recordKit X r).wire b, rfl,
    plusCatalogue_inclusion_side_isSome X (routeBlocks X) (routeBanks X) (mem_bankWires hwb), hwl, ?_, ?_,
    rotWire_src r hb Q, rotWire_tgt r hb Q, ?_⟩
  · rw [hdual]; exact hbank
  · rw [hdual, hfwd]
  · rw [hdual]; exact hnn

end Route

end SymPlGH.Paper.Section14Record
