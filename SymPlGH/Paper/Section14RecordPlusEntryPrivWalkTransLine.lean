module

public import SymPlGH.Paper.Section14RecordPlusEntryPrivWalkSGateLaws
public import SymPlGH.Even.Direct.Route.RouteTransportLines
public import SymPlGH.Even.Direct.Route.RouteTransports

/-!
# The transports of bank currents of `D⁺` are on line letters (Section 14.10)

The old letters of the route are lines of `D⁺` at every lift (`plusML_isLine_old`). An entry of the table of `D⁺` at
the transport label on the source `Y M` of a word `Y` of old letters and a bank current `M` is no crossing (the source
ends in no colour), so it is the transport read of `Y` from `M`, whose letters, the bank currents and their transports
being old letters, are lines at every lift (`plusTableT_bank_lineL`).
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
local notation "𝐓𝐋𝐔" => routeLiftedU (plusTD X R ex) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X R ex)

/-- **The old letters of the route are lines of `D⁺` at every lift.** -/
theorem plusML_isLine_old (x : Letter) (hx : x.1 ∈ (routeTable X R).oldLetters)
    (l : Equiv.Perm (ClassVariant D DL DR C)) : (plusML X R ex).isLine ((𝐓𝐋𝐔).lo l (plusLo X R ex x)) :=
  (lineTest_eq_true.mp (plusML_lineOld X R ex l (plusLo X R ex x) (by
    show (untypedLetter ((routeDatumAt X R).lo x)).1 ∈ (routeTable X R).oldLetters
    rw [untypedLetter_lo (routeDatumAt X R) (routeNames_old X R _ hx)]
    exact hx))).1

/-- **An entry of the table of `D⁺` at the transport label on a word of old letters and a bank current has line
letters at every lift**: it is the transport read of the word from the current. -/
theorem plusTableT_bank_lineL (Y : Word) (hY : ∀ y ∈ Y, y.1 ∈ (routeTable X R).oldLetters) (M : ℕ)
    (hM : M ∈ (routeLetters X).bankLetterList) (v : Word)
    {e : OExpr (plusRD X R ex).signature ((Y ++ [(M, false)]).map (plusLo X R ex)) (v.map (plusLo X R ex))}
    (he : plusTableT X R ex (plusTrLabel X R) (Y ++ [(M, false)]) v = some e) :
    LineL (plusML X R ex) 𝐓𝐋𝐔 e := by
  obtain ⟨-, hc | ⟨-, ht⟩⟩ := plusTableT_cases X R ex he
  · rw [crossTable_transport X R ex Y M hM v] at hc
    cases hc
  unfold transTable at ht
  obtain ⟨Y', N, hu, hv, hee⟩ := transportTableAt_shape _ _ _ _ _ _ _ ht
  obtain ⟨rfl, hN⟩ := List.append_inj' hu rfl
  obtain rfl : M = N := congrArg Prod.fst (List.singleton_inj.mp hN)
  refine (lineL_of_heq ?_ ?_ hee).mpr
    (lineL_transportRead (fun N => N ∈ (routeLetters X).bankLetterList)
      (fun N hN l => plusML_isLine_old X R ex (N, false) (routeBankLetter_old X R hN) l)
      (fun x N hN => routeCur_closed X R N hN x) M hM Y (fun y hy l => plusML_isLine_old X R ex y (hY y hy) l))
  · rw [hu]; exact List.map_append
  · rw [hv]; rfl

end SymPlGH.Paper.Section14Record
