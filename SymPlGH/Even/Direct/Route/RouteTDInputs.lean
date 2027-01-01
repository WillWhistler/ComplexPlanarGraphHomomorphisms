module

public import SymPlGH.Even.Direct.Route.RouteWordTabs
public import SymPlGH.Even.Direct.TD.TDCarriedTyping
public import SymPlGH.Even.Direct.RouteCore.Notation

/-!
# The facts of the typed datum at the route

Lemmas 14.34, 14.36 and 14.37, read at the typed datum of the route (Lemma 14.24). At the typed
datum of the route (`routeTD`), its lifted letters on the letters of the untyped datum
(`routeLiftedU`), the typed letters `routeTypedLetter` and the untyped letters `routeUntyped`, the facts of the typed
datum hold (`routeTDInputs`): the readers are positive (`routeReaders_pos`), the typed letters are lifted letters and
their untyped letters are the letters (`routeWord_hlo`, `routeUntyped_lo`), the permutations and typed letters of
dual letters are the inverses and the duals (`routeWord_hmate`, `routeWord_hdual`), dual letters have one sort
(`routeWord_hsd`), and the twists `decoKappa` type every node that some twist types (`decoKappa_types`); the starts of
a reading of dual letters agree when the reading gives them.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record SymPlGH.CopyPartition SymPlGH.Even.Record
  SymPlGH.TwoSorted FieldReaderCycle SymPlGH.Evaluation.Frames
open PlanarCounting.Statement (ExactFieldPresentation)

section Route

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]

open scoped Notation.𝔗 Notation.𝔘

variable {A : Equiv.Perm (ClassVariant D DL DR C) → Matrix (routeTDatum X).Reg (routeTDatum X).Reg (routeLetters X).K.K}
  {act : Equiv.Perm (ClassVariant D DL DR C) → (routeTDatum X).Perms → (routeTDatum X).Perms}
  {hreaders : ∀ l a, (routeTDatum X).readerCount ((𝔗).lo l a) = (𝔘).readerCount a}
  {τ : Equiv.Perm (ClassVariant D DL DR C) → Equiv.Perm (Σ s, Fin ((routeTDatum X).slots s))}
  (hτ : SlotTwist 𝔗 A act (𝔘).readerCount hreaders τ)
  (pv : ℕ → (routeTDatum X).Perms ⋊[actHom hτ.act hτ.mul] Equiv.Perm (ClassVariant D DL DR C))
  (D₀ : DecoReading 𝔘) (P : DecoProgram)
  (st : ℕ × ℕ → Equiv.Perm (ClassVariant D DL DR C) × Fin (𝔘).letters)

/-- **The facts of the typed datum hold at the route** (Lemmas 14.24 and 14.37), with the twists
`decoKappa` of the nodes, when the starts of the reading `D₀` of dual letters agree. -/
theorem routeTDInputs (hstartDual : ∀ lab x, (D₀.start lab ((routeDatumAt X (routeTyping X)).lo (dualLetter x))).val =
      (D₀.start lab ((routeDatumAt X (routeTyping X)).lo x)).val) :
    TDInputs 𝔗 (routeDatumAt X (routeTyping X)).lo
      (routeTypedLetter (routeKeyData X (routeTyping X)).names (routePerm X)) (routeTD X (routeTyping X)).lo hτ pv D₀
      (routeUntyped X (routeTyping X)) P
      (decoKappa 𝔗 (routeDatumAt X (routeTyping X)).lo st (fun h => (pv h).right) P) st where
  pos a := by
    obtain ⟨ML, -⟩ := routeTD_exists_multLines X (routeTyping X)
    exact routeReaders_pos X ML a
  lo_tl := routeWord_hlo X
  mate := routeWord_hmate X
  dual := routeWord_hdual X
  sortDual := routeWord_hsd X
  untyped_lo l a := routeUntyped_lo X (routeTyping X) _ _ (routePerm X) l a
  typed i u h := decoKappa_types 𝔗 (routeDatumAt X (routeTyping X)).lo st (fun h => (pv h).right) P i u h
  startDual := hstartDual

end Route

end SymPlGH.Record.Direct
