module

public import SymPlGH.Even.Direct.Route.RouteTableStripL
public import SymPlGH.Even.Direct.Route.RouteOwnerStartOne
public import SymPlGH.Even.Direct.Route.RouteShapesFinal
public import SymPlGH.Even.Direct.Route.RouteOwnersCopyFree
public import SymPlGH.Even.Direct.TerminalRespell
public import SymPlGH.Even.Direct.Replay.ReplayRespell
public import SymPlGH.Even.Direct.FreshPieces
public import SymPlGH.Even.Direct.TerminalCoupons
public import SymPlGH.Even.Direct.RouteCore.RouteCoreReps
public import SymPlGH.Even.Direct.Route.Notation

/-!
# The tables of list `1` of the owners of the route flow at their lifts, by kind

Lemmas 14.34 and 14.37, read at the typed datum of the route (Lemma 14.24).

The tables of list `1` of an owner of the respelled terminal state flow at their lifts when its transports and the
strips and leaves of its island cores do (`routeOwner_tableFlowL_of_kinds`), under an invariant passed to the arms.
Here the invariant is: the members threaded to the atoms are the members of their segments in the group of the members
(`DecoThreadInG`, at the route `routeDeco_threadInG`), the target segments of every coupon are typed under the members
from the left lifts of the targets (`CouponSidesL`), and the creators are those of the recipe (`CreatorsAt`). At a
transport these give the members of its source and the typing of its new current (`routeTransport_flowL`); at a strip
the members of its dual segments mirror those of its far segments (`mirror_of_tablesSrc`, the table sources of the
strips sending every far output segment to its mirror) and its target is typed (`routeStrip_flowL`). No owner reads COPY
(`routeNoCopy_terminal`). So the tables of list `1` of an owner flow at its lifts when its leaves do
(`routeOwner_tableFlowL_route`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record SymPlGH.CopyPartition SymPlGH.Even.Record
  SymPlGH.TwoSorted FieldReaderCycle
open PlanarCounting.Statement (ExactFieldPresentation)

local notation "Recipe" => SymPlGH.Record.Direct.Expr

/-! ## The targets of the coupons typed -/

section Sides

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  (T : LiftedLetters RT R₀.letters H) (lo : Letter → Fin R₀.letters) (st : ℕ × ℕ → H × Fin R₀.letters)
  (tw : ℕ → H) (P : DecoProgram) (outP : CExpr R₀.signature → H) (NT : NodeTables R₀.signature) (ws : WordProgram)
  (ra : ℕ → ℕ) (cutsAt : ℕ → List (ℕ × ℕ × ℕ × ℕ)) (segs : ℕ → List (ℕ × Bool × Bool × ℕ)) (cw cv : ℕ → List AccTerm)
  (twm : AccTerm → H)

/-- **The targets of the coupons of a recipe typed** at the right lift `ρ` (Lemma 14.37): the segments of the
target word of every coupon typed from the left lift of the word under the members its creators give it, the first arm
of a tensor product at the right lift moved by the output permutation of the second. -/
def CouponSidesL : H → Recipe → ℕ → ℕ → List AccTerm → Prop
  | ρ, .coupon l s t, offW, offV, _ =>
      ∀ i < (segs (ra t)).length,
        i < (if NT.listOne l then cw (offW + inWords NT ws l (ra s) (ra t)) else cv offV).length →
        SegTyped T lo st tw P (segPairs (segs (ra t))) (leftLift T.σ ((ws.word (ra t)).map lo) ρ) i
          (twm ((if NT.listOne l then cw (offW + inWords NT ws l (ra s) (ra t)) else cv offV).getD i .one))
  | _, .identity _, _, _, _ => True
  | _, .cup _, _, _, _ => True
  | _, .cap _, _, _, _ => True
  | ρ, .comp f g, offW, offV, ms =>
      CouponSidesL ρ f offW offV ms ∧
        CouponSidesL ρ g (offW + wordCount (recipeC NT ws ra cutsAt f)) (offV + nVars (recipeC NT ws ra cutsAt f))
          (memOut NT ws ra cutsAt segs cw cv f offW offV ms)
  | ρ, .tensor f g, offW, offV, ms =>
      CouponSidesL (permLift (outP (recipeC NT ws ra cutsAt g)) ρ) f offW offV
          (armIn NT ws ra cutsAt segs f g offV ms) ∧
        CouponSidesL ρ g (offW + wordCount (recipeC NT ws ra cutsAt f)) (offV + nVars (recipeC NT ws ra cutsAt f))
          (ms.drop (f.segSrc segs ra).length)

end Sides

section Route

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  (I : (routeTL X).CouponImage (routeMat (routeDatumAt X (routeTyping X)) (rangeSection (routeLetters X).K)
    (starRingEnd (routeLetters X).K.K)))
  (hI : I.coupon = routeTypedCoupon (f := rangeSection (routeLetters X).K) (conj := starRingEnd (routeLetters X).K.K)
    (routeTypedCouponsOf X (routeTyping X)))
  {hreaders : ∀ l a, (routeTDatum X).readerCount ((routeTL X).lo l a) = (routeRd X).readerCount a}
  (tl : Letter → Equiv.Perm (ClassVariant D DL DR C) → Letter) (loT : Letter → Fin (routeTDatum X).letters)
  {A : Equiv.Perm (ClassVariant D DL DR C) → Matrix (routeTDatum X).Reg (routeTDatum X).Reg (routeLetters X).K.K}
  {act : Equiv.Perm (ClassVariant D DL DR C) → (routeTDatum X).Perms → (routeTDatum X).Perms}
  {τ : Equiv.Perm (ClassVariant D DL DR C) → Equiv.Perm (Σ s, Fin ((routeTDatum X).slots s))}
  (hτ : SlotTwist (routeTL X) A act (routeRd X).readerCount hreaders τ)
  (pv : ℕ → (routeTDatum X).Perms ⋊[actHom hτ.act hτ.mul] Equiv.Perm (ClassVariant D DL DR C))
  (D₀ : DecoReading (routeRd X)) (untyped : Fin (routeTDatum X).letters → Fin (routeRd X).letters)
  (hcount : ∀ a, (routeRd X).readerCount (untyped a) = (routeTDatum X).readerCount a)
  (κ : ℕ → Equiv.Perm (ClassVariant D DL DR C)) (st : ℕ × ℕ → Equiv.Perm (ClassVariant D DL DR C) × Fin (routeRd
      X).letters)
  {d : ℕ} (code : (routeTDatum X).Perms ↪ Fin d) (hr : ∀ a, (routeTDatum X).readerCount a ≤ d)
  (inProgram outP : CExpr (routeRd X).signature → Equiv.Perm (ClassVariant D DL DR C))
  (wp : CExpr (routeRd X).signature → List ℕ)
  (letterCup : ∀ a : Letter, OExpr (routeRd X).signature [] [(routeEx X).letterOf a,
    (routeEx X).letterOf (dualLetter a)])
  (couponOutL : Equiv.Perm (ClassVariant D DL DR C) → Fin (routeRd X).signature.coupons → (routeTDatum X).Perms →
    TSel (routeRd X).readerCount → TSel (routeRd X).readerCount)
  (carries : Fin (routeRd X).signature.coupons → Bool) (sm : Fin (routeRd X).letters → Bool)
  (ev : AccTerm → (routeTDatum X).Perms ⋊[actHom hτ.act hτ.mul] Equiv.Perm (ClassVariant D DL DR C))
  (hpos : ∀ a, 0 < (routeRd X).readerCount a) (hposT : ∀ a, 0 < (routeTDatum X).readerCount a)

open scoped Notation.𝒲 Notation.calP Notation.𝓡𝓐 Notation.𝓢 Notation.𝓒 Notation.𝓜_𝓡_etc Notation.𝒸𝓌 Notation.𝒸𝓋 Notation.𝓣𝓥
  Notation.𝔩𝔦𝔫𝔢_𝔩₀_etc Notation.𝓷_𝔚_etc Notation.𝔪_𝔩𝔬


/-- **The members threaded to the atoms of every owner of the route are the members of their segments in every group**
(Lemma 14.34): `threadInG_terminal` at the respelled terminal state. -/
theorem routeDeco_threadInG {p : MacroState} (hT : TerminalState (routeTable X (routeTyping X)) p)
    (hprobes : ∀ q ∈ p.probes, q.Within p.1.1.length)
    (typed : p.RouteTyped (routeTable X (routeTyping X)) (routeTyping X))
    (hlabels : OwnerLabels (routeTableSide X).NT.listOne (letterSrcAt (routeTable X (routeTyping X)).transportLabel
      (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) p)
    (G : Type) [Group G] :
    ∀ v ∈ (respellState p).1.2.2, ∀ r, v.1 = .inr r →
      DecoThreadInG G (routeTableSide X).NT 𝒲 𝓡𝓐 𝓒 𝓢 ((routeDeco X p).memOf (respellState p) v) (𝒸𝓌 v) (𝒸𝓋 v)
        (routeRail X) r 0 0 [] := by
  set Tb := routeTable X (routeTyping X)
  set H := routeCouponsAt X (routeTyping X)
  set f := rangeSection (routeLetters X).K
  set conj := starRingEnd (routeLetters X).K.K
  obtain ⟨typedNT, labelsNT⟩ := H.routeCoreTyped_of_routeTyped f conj hT.oldNodes typed rfl rfl
    (fun _ h => routeTyping_listOne X h) (routeKeyData_decoders X)
  have hC : CouponFacts (routeTableSide X).NT.listOne
      ((routeDatumAt X (routeTyping X)).routeExpansion f conj (routeRail X) (routeTableSide X).table)
      (routeTableSide X).NT (H.routeCarries f conj) Tb.transportLabel (routeCoreOf Tb Tb.islandLabel)
      (routeChartL Tb) p :=
    { listOneEq := rfl
      fresh := H.routeCoreNodeTables_freshFlags f conj _ _
      inFlagsEq := H.routeCoreNodeTables_inFlags f conj _ _
      occ := occ_of_typed _ _ _ _ (fun l => l ∈ Tb.oldLabels ∨ l ∈ (routeKeyData X (routeTyping X)).extraLabels)
        typedNT labelsNT (H.routeCarries_occOf f conj (routeDatum_rangeSection X (routeTyping X)) Tb.transportLabel
          (routeCoreOf Tb Tb.islandLabel) (routeRail X) (routeTableSide X).table)
      heads := FreshPiecesAt.heads (freshPiecesAt_of_shaped _ typed.2.2.2) _
      lasts := lastPieces_of_shaped typed.2.2.2 }
  have wf := hT.wellFormed
  have hF := segFacts_respell (routeTableSide X).NT.listOne _ Tb hT hprobes hlabels typed.2.2.1
    (tablesContinue_of_shaped Tb (routeTypes Tb (routeKeyData X (routeTyping X)).couponType
      (routeKeyData X (routeTyping X)).extraTypes) (routeTableSide X).NT.listOne typed.2.2.2
      (routeCoreNodup X (routeTyping X)))
  have hOnce := tablesOnce_of_shaped Tb (routeTypes Tb (routeKeyData X (routeTyping X)).couponType
    (routeKeyData X (routeTyping X)).extraTypes) (routeTableSide X).NT.listOne typed.2.2.2
    (routeCoreNodup X (routeTyping X))
  exact threadInG_terminal hF (rail := routeRail X) (NT := (routeTableSide X).NT) G
    ((routeDatumAt X (routeTyping X)).routeExpansion f conj (routeRail X) (routeTableSide X).table)
    (H.routeCarries f conj) (couponFacts_respell _ _ _ _ wf.recipes hC)
    (respellState_tablesOnce _ _ p wf.recipes hOnce)

include hI in
/-- **The tables of list `1` of an owner of the route flow at their lifts when its leaves do**
(Lemmas 14.24, 14.34 and 14.37): at the respelled terminal state of a replay with the anchor
and the shapes of the route, under the laws of the typed gate family of the strips, the members read at leaves and
frames of the group of the members, with the targets of the coupons of the owner typed from the right lift, the tables
of list `1` of the owner flow at the atoms when the leaves of its island cores flow there under the members of their
sources and with typed targets. -/
theorem routeOwner_tableFlowL_route {p : MacroState} (hT : TerminalState (routeTable X (routeTyping X)) p)
    (hprobes : ∀ q ∈ p.probes, q.Within p.1.1.length)
    (typed : p.RouteTyped (routeTable X (routeTyping X)) (routeTyping X))
    (hlabels : OwnerLabels (routeTableSide X).NT.listOne (letterSrcAt (routeTable X (routeTyping X)).transportLabel
      (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) p)
    (hLC : LabelComponents (routeTable X (routeTyping X)) (routeTableSide X).NT.listOne
      (letterSrcAt (routeTable X (routeTyping X)).transportLabel
        (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) p)
    (hshp : routeShapes X p) (hA : RouteAnchor X p)
    (ITD : TDInputs (routeTL X) (routeEx X).letterOf tl loT hτ pv D₀ untyped 𝒫 κ st) (hDL : (𝓡).DualLaw)
    (hU : ∀ l u w (e : OExpr (routeRd X).signature (u.map (routeEx X).letterOf) (w.map (routeEx X).letterOf)),
      (routeEx X).table l u w = some e → Expr.Untwisted (routeTL X).σ e)
    (hco : ∀ ρ k g (tu : TSel (routeRd X).readerCount), TSel.letters tu = (routeRd X).signature.input k →
      𝓣𝓒 (I.coupon ρ k) g ((routeTL X).selWord (routeRd X).readerCount hreaders tu
        (leftLift (routeTL X).σ ((routeRd X).signature.input k) ρ)) =
      (routeTL X).selWord (routeRd X).readerCount hreaders (couponOutL ρ k g tu)
        (leftLift (routeTL X).σ ((routeRd X).signature.output k) ρ))
    (couponLettersL : ∀ ρ k g (tu : TSel (routeRd X).readerCount), TSel.letters tu = (routeRd X).signature.input k →
      TSel.letters (couponOutL ρ k g tu) = (routeRd X).signature.output k)
    (hout : ∀ c, outP c = wordPerm (routeTL X).σ (outLettersC (routeEx X) 𝒲 c))
    (hwp : ∀ l (s t : ℕ × Bool) (e : OExpr (routeRd X).signature ((portWordAt 𝒲 s).map (routeEx X).letterOf)
      ((portWordAt 𝒲 t).map (routeEx X).letterOf)), (routeEx X).table l (portWordAt 𝒲 s) (portWordAt 𝒲 t) = some e →
      wp (.table l s t) = readSlots e)
    {lineT : Fin (routeTDatum X).letters → Bool}
    (gl : TypedGateLaws (R₀ := routeRd X) (routeTL X) (fun P => P ∈ 𝔩𝔢𝔤𝔰) (coreGood (routeTable X (routeTyping X)))
      lineT 𝔣 𝔡 (portNext (routeRd X) 𝔩𝔦𝔫𝔢 𝔩₀ 𝔩𝔢𝔤𝔰) 𝔤𝔞𝔱𝔢)
    (hrs : ∀ x, routeRail X x = true → sm ((routeEx X).letterOf x) = true)
    {carries₀ : Fin (routeRd X).signature.coupons → Bool} (hcar : ∀ ρ k, 𝓣𝓚 (I.coupon ρ k) = carries₀ k)
    (hwv : ∀ (ρ : Equiv.Perm (ClassVariant D DL DR C)) l (s t : ℕ × Bool) (σ : DecoSel (routeRd X) (𝓡).M),
      ((𝓦) ρ (.table l s t) σ).length = (decoSelLetters (routeEx X).letterOf 𝒫 σ).length)
    (hden : ∀ (ρ : Equiv.Perm (ClassVariant D DL DR C)) (qs : List (ℕ × Bool)) (ms : List AccTerm),
      (qs.flatMap (portSegsAt 𝓢 id)).length = ms.length →
      (sideDenL 𝓡 𝒫 outP (fun (lam : Equiv.Perm (ClassVariant D DL DR C)) q =>
        (permLift (outP (.identity q)) lam : Equiv.Perm (ClassVariant D DL DR C))) 𝓢 ρ qs ms ev).length =
        (segDecoWord 𝒫 (qs.flatMap (portSegsAt 𝓢 id))).length)
    (leaf fr : ℕ → (𝓡).M) (hev : ∀ a, ev a = a.eval leaf fr)
    {v : MacroVertex} (hv : v ∈ (respellState p).1.2.2) {recipe : Recipe} (hrc : v.1 = .inr recipe)
    (hdl : ∀ (ρ : Equiv.Perm (ClassVariant D DL DR C)) (l s t offW offV : ℕ) (ms : List AccTerm) (b : Bool),
      routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel l = some (.dl b) →
      (l, s, t) ∈ recipeTriples recipe → (routeTableSide X).NT.listOne l = true →
      CreatorsAt (routeTableSide X).NT 𝒲 𝓡𝓐 𝓒 𝓢 𝓜 (𝒸𝓌 v) (𝒸𝓋 v) (.coupon l s t) offW offV →
      ms.map ev = ((𝓢 (𝓡𝓐 s)).map 𝓜).map ev →
      (∀ i < (𝓢 (𝓡𝓐 t)).length, SegTyped (routeTL X) (routeEx X).letterOf st (fun h => (pv h).right) 𝒫
        (segPairs (𝓢 (𝓡𝓐 t))) (leftLift (routeTL X).σ (((𝒲).word (𝓡𝓐 t)).map (routeEx X).letterOf) ρ) i
        (ev (((𝓢 (𝓡𝓐 t)).map 𝓜).getD i .one)).right) →
      (𝓕 v) ρ (.coupon l s t) offW offV ms)
    (ρ : Equiv.Perm (ClassVariant D DL DR C))
    (hside : CouponSidesL (routeTL X) (routeEx X).letterOf st (fun h => (pv h).right) 𝒫 outP (routeTableSide X).NT 𝒲
      𝓡𝓐 𝓒 𝓢 (𝒸𝓌 v) (𝒸𝓋 v) (fun m => (ev m).right) ρ recipe 0 0 []) :
    AtAtomsL outP (routeTableSide X).NT 𝒲 𝓡𝓐 𝓒 𝓢 (𝒸𝓌 v) (𝒸𝓋 v) (𝓕 v) ρ recipe 0 0 [] := by
  have hcoreTr : routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel
      (routeTable X (routeTyping X)).transportLabel = none :=
    routeCoreOf_islandLabel_none (routeTable X (routeTyping X)).transportLabel_not_mem_islandLabels
  have laws' := routeDeco_laws X hT hprobes typed hlabels hLC
  have hth := routeDeco_threadInG X hT hprobes typed hlabels (𝓡).M v hv recipe hrc
  have hcw : (𝒸𝓌 v) = cwAt (routeTableSide X).NT 𝒲 𝓡𝓐 𝓒 𝓢 𝓜 recipe 0 := by simp only [cwDecoOf, hrc]
  have hcv : (𝒸𝓋 v) = cvAt (routeTableSide X).NT 𝒲 𝓡𝓐 𝓒 𝓢 𝓜 recipe 0 := by simp only [cvDecoOf, hrc]
  have hC0 := creatorsAt_self (routeTableSide X).NT 𝒲 𝓡𝓐 𝓒 𝓢 𝓜 recipe
  have hevf : ∀ l : List AccTerm, l.map ev = l.map (AccTerm.eval leaf fr) :=
    fun l => List.map_congr_left fun a _ => hev a
  refine routeOwner_tableFlowL_of_kinds X (TL := routeTL X) (I := I) (laws := routeTD_laws X (routeTyping X))
    (hreaders := hreaders) (code := code) (hr := hr) (act := act) (inProgram := inProgram) (outP := outP) (letterCup := letterCup)
    (couponOutT := 𝓣𝓒) (carriesT := 𝓣𝓚) (couponOutL := couponOutL) (carries := carries) (sm := sm) (mr := 𝓡)
    (pl := fun (lam : Equiv.Perm (ClassVariant D DL DR C)) q =>
      (permLift (outP (.identity q)) lam : Equiv.Perm (ClassVariant D DL DR C))) (wv := 𝓦) (ev := ev) (hpos := hpos)
    hT hprobes typed hlabels hLC (routeNoCopy_terminal X hT hA) hrs hU couponLettersL hposT hcar hwv hden hv hrc
    (fun ρ r offW offV ms =>
      DecoThreadInG (𝓡).M (routeTableSide X).NT 𝒲 𝓡𝓐 𝓒 𝓢 𝓜 (𝒸𝓌 v) (𝒸𝓋 v) (routeRail X) r offW offV ms ∧
        CouponSidesL (routeTL X) (routeEx X).letterOf st (fun h => (pv h).right) 𝒫 outP (routeTableSide X).NT 𝒲
          𝓡𝓐 𝓒 𝓢 (𝒸𝓌 v) (𝒸𝓋 v) (fun m => (ev m).right) ρ r offW offV ms ∧
        CreatorsAt (routeTableSide X).NT 𝒲 𝓡𝓐 𝓒 𝓢 𝓜 (𝒸𝓌 v) (𝒸𝓋 v) r offW offV)
    (fun ρ f g offW offV ms h =>
      ⟨⟨h.1.1, h.2.1.1, ((creatorsAt_arms 𝒲 (routeTableSide X).NT 𝓡𝓐 𝓒 𝓢 _ _ _).1 h.2.2).1⟩,
        ⟨h.1.2, h.2.1.2, ((creatorsAt_arms 𝒲 (routeTableSide X).NT 𝓡𝓐 𝓒 𝓢 _ _ _).1 h.2.2).2⟩⟩)
    (fun ρ f g offW offV ms h =>
      ⟨⟨h.1.1, h.2.1.1, ((creatorsAt_arms 𝒲 (routeTableSide X).NT 𝓡𝓐 𝓒 𝓢 _ _ _).2 h.2.2).1⟩,
        ⟨h.1.2, h.2.1.2, ((creatorsAt_arms 𝒲 (routeTableSide X).NT 𝓡𝓐 𝓒 𝓢 _ _ _).2 h.2.2).2⟩⟩)
    ?_ ρ ⟨hth, hside, by rw [hcw, hcv]; exact hC0⟩
  rintro ρ l s t offW offV ms ⟨hthc, hsd, hC⟩ hmem hL hkd
  have hms : ms.map ev = ((𝓢 (𝓡𝓐 s)).map 𝓜).map ev := by
    rw [hevf, hevf]
    exact hthc hL leaf fr
  have hmo : (𝒸𝓌 v) (offW + inWords (routeTableSide X).NT 𝒲 l (𝓡𝓐 s) (𝓡𝓐 t)) = (𝓢 (𝓡𝓐 t)).map 𝓜 :=
    cw_coupon_of_creatorsAt 𝒲 (routeTableSide X).NT 𝓡𝓐 𝓒 𝓢 _ _ _ hL hC
  have hty : ∀ i < (𝓢 (𝓡𝓐 t)).length, SegTyped (routeTL X) (routeEx X).letterOf st (fun h => (pv h).right) 𝒫
      (segPairs (𝓢 (𝓡𝓐 t))) (leftLift (routeTL X).σ (((𝒲).word (𝓡𝓐 t)).map (routeEx X).letterOf) ρ) i
      (ev (((𝓢 (𝓡𝓐 t)).map 𝓜).getD i .one)).right := by
    intro i hi
    simp only [CouponSidesL, hL, ite_true] at hsd
    erw [hmo] at hsd
    exact hsd i hi (by rw [List.length_map]; exact hi)
  rcases hkd with htr | ⟨b, hk⟩ | ⟨b, hk⟩
  · -- a transport
    obtain ⟨Xs, μ, ν, -, hsb⟩ := laws'.transports v hv recipe hrc _ hmem htr
    have hsb' : 𝓢 (𝓡𝓐 t) = ν :: Xs := hsb
    have e0 : ((𝓢 (𝓡𝓐 t)).map 𝓜).headD .one = ((𝓢 (𝓡𝓐 t)).map 𝓜).getD 0 .one := by rw [hsb']; rfl
    refine routeTransport_flowL X I hI (tl := tl) (loT := loT) (hτ := hτ) (pv := pv) (D₀ := D₀) (untyped := untyped)
      (hcount := hcount) (κ := κ) (st := st) (code := code) (hr := hr) (inProgram := inProgram) (outP := outP) (wp := wp)
      (letterCup := letterCup) (couponOutL := couponOutL) (carries := carries) (sm := sm) (ev := ev) (hpos := hpos)
      (hposT := hposT) hT hprobes typed hlabels hLC ITD hU hco couponLettersL hout hwp
      (fun l' u w e he hl' => (routeTable_lifts X he).1 (by rw [hl']; simp [leafOfCore, hcoreTr])) hv hrc ρ l s t
      offW offV ms htr hmem hL (routeTransportsLong_terminal X hT hshp v hv recipe hrc) hC hms ?_
    rw [e0]
    exact hty 0 (by rw [hsb']; simp)
  · -- a strip
    have htl : l ≠ (routeTable X (routeTyping X)).transportLabel := fun h => by rw [h, hcoreTr] at hk; cases hk
    have hS : routeStripL X l = true := decide_eq_true ⟨b, hk⟩
    obtain ⟨σs, hσs₀⟩ := laws'.strips v hv recipe hrc _ hmem hS
    have hσs : 𝓢 (𝓡𝓐 t) = σs ++ (𝓢 (𝓡𝓐 s) ++ dualSegs σs) := hσs₀
    have hlt : (𝓢 (𝓡𝓐 t)).length = σs.length + ((𝓢 (𝓡𝓐 s)).length + σs.length) := by
      rw [hσs]; simp [dualSegs]
    have hn : 𝓷 = σs.length := by omega
    have hsrc := routeDeco_src X hT hprobes typed hlabels v hv recipe hrc _ hmem hS
    have hmir := mirror_of_tablesSrc (tablesSrc_coupon recipe (laws'.table v hv recipe hrc) _ hmem) hL hσs
      (fun j hj => hsrc j (by show j < ((𝓢 (𝓡𝓐 t)).length - (𝓢 (𝓡𝓐 s)).length) / 2; omega)) leaf fr
    refine routeStrip_flowL X I (tl := tl) (loT := loT) (hτ := hτ) (pv := pv) (D₀ := D₀) (untyped := untyped)
      (hcount := hcount) (κ := κ) (st := st) (code := code) (hr := hr) (inProgram := inProgram) (outP := outP) (wp := wp)
      (letterCup := letterCup) (couponOutL := couponOutL) (carries := carries) (sm := sm) (ev := ev) (hpos := hpos)
      (hposT := hposT) hT hprobes typed hlabels hLC ITD hDL hU hco couponLettersL hout hwp gl hrs hv hrc ρ l s t
      offW offV ms htl hk hmem hL hC (fun j hj => ?_) hty
    rw [hn] at hj ⊢
    have hm : (𝔪).length = σs.length + ((𝓢 (𝓡𝓐 s)).length + σs.length) := by rw [List.length_map, hlt]
    rw [hev, hev, List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)]
    have i1 : σs.length - 1 - j < (((𝔪).drop (σs.length + (𝓢 (𝓡𝓐 s)).length)).map (AccTerm.eval leaf fr)).length := by
      simp only [List.length_map, List.length_drop]; omega
    have h1 := List.getElem_of_eq hmir i1
    simp only [List.getElem_map, List.getElem_drop, List.getElem_reverse, List.getElem_take] at h1 ⊢
    have e : (((𝔪).take σs.length).map (AccTerm.eval leaf fr)).length - 1 - (σs.length - 1 - j) = j := by
      simp only [List.length_map, List.length_take]; omega
    simp only [e] at h1
    exact h1
  · -- a leaf
    exact hdl ρ l s t offW offV ms b hk hmem hL hC hms hty

end Route

end SymPlGH.Record.Direct
