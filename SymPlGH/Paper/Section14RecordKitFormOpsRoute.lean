module

public import SymPlGH.Paper.Section14RecordKitValues
public import SymPlGH.Paper.Section14RecordKitFormOps

/-!
# The operations on base-vector forms at the matrix of the datum (proof of Lemma 14.23, `Boxes`)

At the kit of the matrix of the datum, the bank wires of a side are the wire types of the vacua of its bank
(`routeBank`). They are listed wire types, their letters are banks of the kit of the record, and the generated maps
are the maps of the system read at the kit (`genMap`).

Proof of Lemma 14.23.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14RecordKit

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.CopyPartition SymPlGH.TwoSorted
  FieldReaderCycle SymPlGH.Paper.WireSystemRoute SymPlGH.Decision.Even.Exist SymPlGH.Decision.Even.Open
  SymPlGH.Paper.Section14Record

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

/-- **The bank wires of a side at the matrix of the datum**: the wire types of the vacua of its bank. -/
def routeBank (s : Bool) (b : ℕ) : Prop := b ∈ (routeBanks X).banks s

/-- **The generated maps at the matrix of the datum**: the maps of the system read at the kit. -/
def routeGen (A : NVal) : Prop := genMap (routeBlocks X) A.src A.tgt A.f

variable {X}

theorem routeBank_kit (r : ℕ) {s : Bool} {b : ℕ} (h : routeBank X s b) :
    (recordKit X r).bank s ((recordKit X r).wire b) := ⟨rfl, h⟩

theorem routeGen_kit (r : ℕ) {A : NVal} (h : routeGen X A) : (recordKit X r).gen A.src A.tgt A.f := h

theorem routeBank_mem {s : Bool} {b : ℕ} (h : routeBank X s b) :
    b ∈ (routeBanks X).banks false ++ (routeBanks X).banks true := by
  cases s
  · exact List.mem_append_left _ h
  · exact List.mem_append_right _ h

theorem routeBank_letters {s : Bool} {b : ℕ} (h : routeBank X s b) : b ∈ (routeBlocks X).letters := by
  obtain ⟨ω, hω, rfl⟩ := List.mem_map.1 h
  refine (routeBlocks X).mem_letters.2 ⟨?_, ?_⟩
  · have hs := Bool.toNat_le s
    have h₁ := le_sum_of_mem hω
    have h₂ : ((routeTable X (routeTyping X)).vacua s).sum ≤ routeBound X := by
      cases s <;> simp [routeBound] <;> omega
    show 4 * (2 * ω + s.toNat) + 2 < 8 * routeBound X + 8
    omega
  · show routeWl X (bankBlock s ω) ≠ []
    rw [routeWl_bank (X := X) hω]
    simp

end Route

end SymPlGH.Paper.Section14RecordKit
