module

public import SymPlGH.Paper.Section14RecordPlusEntryPrivWalkRootStrands
public import SymPlGH.Even.Direct.Typed.TypedWordKeeps

/-!
# The typed island entries of `D⁺` keep the selected parts off the colours (Section 14.10)

The typed images of the entries of the island table of `D⁺` at the kit keep the selected parts off the summed letters
of `D⁺`, its colours (the hypothesis `hXK` of `privLiftedStrandInputs`):

* a typed image whose entry has only colours as output letters keeps them (`plusKeeps_typedImage_summed`): the
  closures of the bank wires, the unit and the split of the enlarged COPY;
* the typed image of a read gate on a port of colours keeps them, whatever its gates
  (`plusKeeps_typedImage_readFold`): its readers absorb the selections of their outputs and its inner port is summed;
  these are the strips.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record
  SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  (R : RouteTyping) (ex : List PlusKey)

set_option hygiene false in
local notation "𝐕" => ClassVariant D DL DR C
set_option hygiene false in
local notation "𝐓𝐋𝐔" => routeLiftedU (plusTD X R ex) (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K)
  (routePerm X) (plusCore X R ex)

/-- **A typed image whose entry outputs only colours keeps the selected parts off the colours**: its
output letters are typed colours, summed. -/
theorem plusKeeps_typedImage_summed {us vs : List (Fin (plusRD X R ex).letters)}
    (e₀ : OExpr (plusRD X R ex).signature us vs) (ρ : Equiv.Perm 𝐕) (h : Expr.Untwisted (𝐓𝐋𝐔).σ e₀)
    (hs : ∀ a ∈ vs, plusSm X R ex a = true) :
    KeepsSelS (plusTD_laws X R ex) (plusSmT X R ex) (plusCouponOutS X R ex)
      (LiftedLetters.typedImage (plusTypedImage X R ex) ρ e₀ h) :=
  keepsSelS_of_summed (fun b hb => by
    obtain ⟨a, ha, l', rfl⟩ := mem_liftedWord _ hb
    rw [plusSmT_lo]
    exact hs a ha) _

/-- **The typed image of a read gate on a port of colours keeps the selected parts off the colours, whatever its
gates**: its readers are the readers of the typed far and dual words, and its inner port is
the typed port, of typed colours. -/
theorem plusKeeps_typedImage_readFold {far dualL : Fin (plusRD X R ex).letters → Fin (plusRD X R ex).letters}
    {nextPort : Fin (plusRD X R ex).letters → List (Fin (plusRD X R ex).letters) → List (Fin (plusRD X R ex).letters)}
    {gate : ∀ (a : Fin (plusRD X R ex).letters) (Q : List (Fin (plusRD X R ex).letters)),
      OExpr (plusRD X R ex).signature Q ([far a] ++ (nextPort a Q ++ [dualL a]))}
    (W Q : List (Fin (plusRD X R ex).letters)) (ρ : Equiv.Perm 𝐕)
    (h : Expr.Untwisted (𝐓𝐋𝐔).σ (readFold far dualL nextPort gate W Q))
    (hs : ∀ a ∈ innerPort nextPort W Q, plusSm X R ex a = true) :
    KeepsSelS (plusTD_laws X R ex) (plusSmT X R ex) (plusCouponOutS X R ex)
      (LiftedLetters.typedImage (plusTypedImage X R ex) ρ (readFold far dualL nextPort gate W Q) h) := by
  refine keepsSelS_comp_castGateReads (plusCouponOutS_letters X R ex) _ _ _ _ _ ?_ ?_ ?_
  · exact (congrArg Expr.IsReads (typedImage_readsOn (plusTypedImage X R ex) _ _ _)).mpr (isReads_readsOn _)
  · exact (congrArg Expr.IsReads (typedImage_readsOn (plusTypedImage X R ex) _ _ _)).mpr (isReads_readsOn _)
  · intro b hb
    obtain ⟨a, ha, l', rfl⟩ := mem_liftedWord _ hb
    rw [plusSmT_lo]
    exact hs a ha

end SymPlGH.Paper.Section14Record
