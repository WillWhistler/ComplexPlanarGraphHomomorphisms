module

public import SymPlGH.Paper.Section14PlusRunTextReads
public import SymPlGH.Paper.Section14CompositeRotationDiscSeamRel
public import SymPlGH.Paper.Section14CompositeRotationDiscSeamCands

/-!
# The seams exist at every transport past ports (Lemma 14.36)

At the catalogue of the route the transport of a current past a list of ports (`PlusCatalogue.trF`) is its transport
past the string of the ports (`trF_eq_trW`). So from a wire spelled as the dual of a current with the adjoint of its
inclusion into the colour wires of a side, the seam of that side exists at the current transported past every list
of ports, among the candidate wires of the banks (`plusSeamWiresExist`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Composite SymPlGH.Evaluation.Odd.Record
open SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle
  SymPlGH.Paper.MovingNames SymPlGH.Paper.Section14RecordKit SymPlGH.Paper.WireSystemRoute SymPlGH.Paper.Decorations

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]

/-- **The transport past a list of ports is the transport past the string of the ports.** -/
theorem trF_eq_trW (ws : WordProgram) : ∀ (Ls : List (ℕ × Bool)) (M : ℕ), ∃ Y : Word,
    (concreteCat X).trF ws Ls M = trW (routeTr (routeKeyData X (routeTyping X))) Y M
  | [], M => ⟨[], rfl⟩
  | a :: Ls, M => by
      obtain ⟨Y, hY⟩ := trF_eq_trW ws Ls M
      refine ⟨portWordAt ((concreteCat X).plusProgram ws) a ++ Y, ?_⟩
      show (concreteCat X).trW _ ((concreteCat X).trF ws Ls M) = _
      rw [hY, trW_append]
      rfl

/-- **The seams exist at every transport past ports** at the catalogue of the route, among the candidate wires of the
banks (`SeamWiresExist`). -/
theorem plusSeamWiresExist (ws : WordProgram) : SeamWiresExist (concreteCat X) ws (plusSeamCands X) := by
  intro s b M Ls hw hadj
  obtain ⟨Y, hY⟩ := trF_eq_trW X ws Ls M
  rw [hY]
  apply seamWire_plusSeamCands_isSome
  obtain ⟨c, h1, h2, h3⟩ := seamWire_trW_of_wl (X := X) hw hadj Y
  exact ⟨c, h1, h2, h3⟩

end SymPlGH.Paper.Section14Record
