module

public import SymPlGH.Paper.Section14RecordPlusDatumCatalogue

/-!
# The forced coupons of the kit (Section 14.10; Lemma 14.37)

The coupons of `D⁺` at the kit whose labels are forced to `1` at every lift (`kitForced`): the inclusions of the bank
wires of both sides in their own orientation, and the equality tensors of one, three and two legs of the colours of
both sides (`kitForced_inclusion`, `kitForced_eqOne`, `kitForced_eqDup`, `kitForced_eqTwo`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record
  SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner SymPlGH.Paper.Section14RecordKit

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  (B : KitBlocks X) (V : KitBanks B)

/-- **The list of the forced coupons of the kit**: on each side the inclusions of its bank wires and the equality
tensors of one, three and two legs of its colour. -/
def kitForcedList : List (Fin (plusRD X (routeTyping X) (kitExtra X B V)).signature.coupons) :=
  [false, true].flatMap fun s =>
    (V.banks s).filterMap (fun b => (plusCatalogue X B V).inclusion s (b, false)) ++
      [(plusCatalogue X B V).eqOne s, (plusCatalogue X B V).eqDup s, (plusCatalogue X B V).eqTwo s].filterMap id

/-- **The forced coupons of the kit.** -/
def kitForced (k : Fin (plusRD X (routeTyping X) (kitExtra X B V)).signature.coupons) : Bool :=
  decide (k ∈ kitForcedList X B V)

theorem mem_kitForcedList_side (s : Bool) {k : Fin (plusRD X (routeTyping X) (kitExtra X B V)).signature.coupons}
    (h : k ∈ (V.banks s).filterMap (fun b => (plusCatalogue X B V).inclusion s (b, false)) ++
      [(plusCatalogue X B V).eqOne s, (plusCatalogue X B V).eqDup s, (plusCatalogue X B V).eqTwo s].filterMap id) :
    k ∈ kitForcedList X B V :=
  List.mem_flatMap.mpr ⟨s, by cases s <;> simp, h⟩

/-- **The inclusion of a bank wire in its own orientation is forced.** -/
theorem kitForced_inclusion (s : Bool) (b : ℕ)
    {k : Fin (plusRD X (routeTyping X) (kitExtra X B V)).signature.coupons}
    (h : (plusCatalogue X B V).inclusion s (b, false) = some k) : kitForced X B V k = true := by
  have hb : b ∈ V.banks s := by
    by_contra hb
    have h0 : (if b ∈ V.banks s then keyAt X (routeTyping X) (kitExtra X B V) (closureKey X B V s b false)
        (flatLetter B.wl (b, false)) [colourAt X (routeTyping X) s true, kitColour X s] else none) = some k := h
    rw [if_neg hb] at h0
    cases h0
  unfold kitForced
  refine decide_eq_true (mem_kitForcedList_side X B V s (List.mem_append_left _ ?_))
  exact List.mem_filterMap.mpr ⟨b, hb, h⟩

theorem kitForced_eqOne (s : Bool) {k : Fin (plusRD X (routeTyping X) (kitExtra X B V)).signature.coupons}
    (h : (plusCatalogue X B V).eqOne s = some k) : kitForced X B V k = true :=
  decide_eq_true (mem_kitForcedList_side X B V s (List.mem_append_right _
    (List.mem_filterMap.mpr ⟨_, List.mem_cons_self, h⟩)))

theorem kitForced_eqDup (s : Bool) {k : Fin (plusRD X (routeTyping X) (kitExtra X B V)).signature.coupons}
    (h : (plusCatalogue X B V).eqDup s = some k) : kitForced X B V k = true :=
  decide_eq_true (mem_kitForcedList_side X B V s (List.mem_append_right _
    (List.mem_filterMap.mpr ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, h⟩)))

theorem kitForced_eqTwo (s : Bool) {k : Fin (plusRD X (routeTyping X) (kitExtra X B V)).signature.coupons}
    (h : (plusCatalogue X B V).eqTwo s = some k) : kitForced X B V k = true :=
  decide_eq_true (mem_kitForcedList_side X B V s (List.mem_append_right _
    (List.mem_filterMap.mpr ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self), h⟩)))

end SymPlGH.Paper.Section14Record
