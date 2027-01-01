module

public import SymPlGH.Paper.Section14CompositeRotationDiscSeam
public import SymPlGH.Paper.Section14RecordAssemblyConcrete

@[expose] public section

/-!
# The candidate wires of the seams at the matrix of the datum (Section 14.10, Lemma 14.43; Lemma 14.36)

The catalogue of the expansion at the matrix of the datum has an inclusion into the colour wires of the side `s`, and
its adjoint, only at the bank wire types of that side, in either orientation. So the wires of the seams of the side
`s` are found among those letters (`plusSeamCands`, `seamWire_mem_plusSeamCands`).
-/

set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Composite
open SymPlGH.Paper.Section14RecordKit SymPlGH.TwoSorted

section Route

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]

/-- **The candidate wires of the seams of the side `s`**: the bank wire types of the side, in both orientations. -/
noncomputable def plusSeamCands (s : Bool) : List Letter :=
  ((routeBanks X).banks s).flatMap fun b => [(b, false), (b, true)]

/-- **Every wire of a seam is a candidate**: the inclusion of the catalogue into the colour wires of the side `s` is
defined only at the bank wire types of that side. -/
theorem seamWire_mem_plusSeamCands {s : Bool} {M : ℕ} {c : Letter} (h : SeamWire (concreteCat X) s M c) :
    c ∈ plusSeamCands X s := by
  obtain ⟨-, hi, -⟩ := h
  have hb : c.1 ∈ (routeBanks X).banks s := by
    by_contra hb
    simp [concreteCat, plusCatalogue, hb] at hi
  obtain ⟨b, o⟩ := c
  refine List.mem_flatMap.mpr ⟨b, hb, ?_⟩
  cases o <;> simp

/-- **A wire of a seam is found among the candidates wherever there is one.** -/
theorem seamWire_plusSeamCands_isSome {s : Bool} {M : ℕ} (h : ∃ c, SeamWire (concreteCat X) s M c) :
    (seamWire (concreteCat X) (plusSeamCands X) s M).isSome := by
  obtain ⟨c, hc⟩ := h
  exact seamWire_isSome_of (concreteCat X) ⟨c, seamWire_mem_plusSeamCands X hc, hc⟩

end Route

end SymPlGH.Paper.Section14Record
