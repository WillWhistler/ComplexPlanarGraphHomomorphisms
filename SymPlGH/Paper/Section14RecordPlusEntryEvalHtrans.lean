module

public import SymPlGH.Paper.Section14RecordPlusEntryEvalStateTr
public import SymPlGH.Paper.Section14RecordPlusEntryEvalLift
public import SymPlGH.Even.Direct.Route.RouteTransports
public import SymPlGH.Even.Direct.Route.RouteTDTransportFamily
public import SymPlGH.Even.Direct.Route.RouteTransportNodes

/-!
# The transport entries of `D⁺` are transport nodes at the typed datum (Section 14.10, Lemma 14.37)

The transports of `D⁺` are the transports of the route inside the datum of `D⁺` (`plusTIdx`): every transport entry
of the table of `D⁺` is the transport read of a bank current through a word of old letters (`transTable_trGuard`).
With the transports of the states on typed letters (`stateLoT`, `stateCl`, `stateTrT`, `plusStateTpT`; currents the
bank letters), the transports of the states at typed letters of old letters are natural (`plusStateTpT_natural`).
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
local notation "𝐍" => (routeKeyData X R).names
set_option hygiene false in
local notation "𝐬" => tablePerm D DL DR C X.fixed X.finite
set_option hygiene false in
local notation "𝐟" => rangeSection (routeLetters X).K
set_option hygiene false in
local notation "𝐜" => starRingEnd (routeLetters X).K.K

/-- **The transport coupons of `D⁺`**: the transports of the route at the canonical pair, inside the datum of `D⁺`. -/
def plusTIdx (x : Letter) (M : ℕ) : Fin (plusCore X R ex).coupons :=
  plusOldIdxD X R ex ((routeCouponsAt X R).transIdx x M)

theorem plusTIdx_words (x : Letter) (M : ℕ) :
    (plusCore X R ex).couponWords (plusTIdx X R ex x M) =
      ([canonLetter 𝐍 x, (canonName 𝐍 M, false)], [(routeTr (routeKeyData X R) x M, false), canonLetter 𝐍 x]) :=
  plusTrCoupon_words X R ex x M

theorem plusTIdx_canon (x : Letter) (M : ℕ) : plusTIdx X R ex (canonLetter 𝐍 x) M = plusTIdx X R ex x M := by
  simp only [plusTIdx, RouteCoupons.transIdx, canonLetter_idem (routeNames_pos X R)]

/-- **The letter transport at a state of a typed letter of `D⁺`.** -/
abbrev plusStateTpT : Letter → ℕ → Fin (plusTDatum X R ex).signature.coupons :=
  stateTpTI (plusTD X R ex) (plusTIdx X R ex) 𝐬 (plusTypedCouponsOf X R ex) 𝐟 𝐜 (cur := RouteCurTD X)
    (m₀ := routeM₀ X)

theorem plusStateTpT_input (y : Letter) (N : ℕ) :
    (plusTDatum X R ex).signature.input (plusStateTpT X R ex y N) =
      [stateLoT (plusTD X R ex) 𝐬 N y, stateCl (plusTD X R ex) 𝐬 (RouteCurTD X) (routeM₀ X) N] :=
  stateTpTI_input (plusTD X R ex) (plusTIdx X R ex) (plusTIdx_words X R ex) 𝐬 (plusTypedCouponsOf X R ex) 𝐟 𝐜
    (routeCur_perm X R) (routeM₀_mem X) y N

theorem plusStateTpT_output (y : Letter) (N : ℕ) :
    (plusTDatum X R ex).signature.output (plusStateTpT X R ex y N) =
      [stateCl (plusTD X R ex) 𝐬 (RouteCurTD X) (routeM₀ X) (stateTrT (routeKeyData X R) 𝐬 (RouteCurTD X) (routeM₀ X)
        y N), stateLoT (plusTD X R ex) 𝐬 N y] :=
  stateTpTI_output (plusTD X R ex) (plusTIdx X R ex) (plusTIdx_words X R ex) 𝐬 (plusTypedCouponsOf X R ex) 𝐟 𝐜
    (routeCur_perm X R) (routeCur_tr X R) (routeM₀_mem X) y N

/-- The bank letters are their own canonical names. -/
theorem routeCur_canon (m : ℕ) (hm : RouteCurTD X m) : canonName 𝐍 m = m :=
  canonName_of_mem (routeNames_old X R _ (routeBankLetter_old X R hm))

/-! ## The transport entries of the table -/

/-- **The transport entries of the table are guarded transport reads.** -/
theorem transTable_trGuard {u v : Word}
    {e : OExpr (plusRD X R ex).signature (u.map (plusLo X R ex)) (v.map (plusLo X R ex))}
    (he : transTable X R ex u v = some e) :
    ∃ (Y : Word) (N : ℕ), u = Y ++ [(N, false)] ∧ v = (trW (routeTr (routeKeyData X R)) Y N, false) :: Y ∧
      (∀ y ∈ Y, y.1 ∈ (routeTable X R).oldLetters) ∧ N ∈ (routeLetters X).bankLetterList ∧
      HEq e (trReadI (plusTIdx X R ex) (plusTIdx_words X R ex) 𝐟 𝐜 Y N) := by
  unfold transTable at he
  obtain ⟨Y, N, hu, hv, hg, hq⟩ := transportTableAt_guard _ _ _ _ _ _ _ he
  have hN := RouteKeyData.isCurrent_of_transportRail (hg.2 Y [] (List.append_nil Y).symm)
  exact ⟨Y, N, hu, hv, hg.1, of_decide_eq_true hN, hq⟩

/-- **The transports of the states at typed letters of old letters are natural**:
the field `natural` of the facts of the walk. -/
theorem plusStateTpT_natural :
    ∀ y, (∃ x : Letter, x.1 ∈ (routeTable X R).oldLetters ∧ untypeL y = canonLetter 𝐍 x) → ∀ N,
      (plusTDatum X R ex).NaturalCoupon (plusTD_laws X R ex) (plusStateTpT X R ex y N) :=
  natural_stateTpTI (plusTD X R ex) (plusTIdx X R ex) 𝐬 (plusTypedCouponsOf X R ex) 𝐟 𝐜 (plusTIdx_canon X R ex)
    (Q := fun x => x.1 ∈ (routeTable X R).oldLetters) fun x hx M =>
      (plusTD X R ex).naturalCoupon_tableCoupon (plusTD_rangeSection X R ex) (plusTD_laws X R ex) _
        (plusTD_codeNatural_transport X R ex x hx _ (cur_stateCur (routeM₀_mem X) M) _)

end SymPlGH.Paper.Section14Record
