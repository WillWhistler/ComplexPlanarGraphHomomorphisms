module

public import SymPlGH.Even.Direct.Lifted.LiftedTableSummed
public import SymPlGH.Even.Direct.Lifted.LiftedTableFitLetters
public import SymPlGH.Even.Direct.Lifted.LiftedRecipeFlowsRoute
public import SymPlGH.Even.Direct.Route.RouteOwnerTables
public import SymPlGH.Even.Direct.Route.RouteOwnerEntries
public import SymPlGH.Even.Direct.NodesLiveRoute
public import SymPlGH.Even.Direct.LetterFitRoute
public import SymPlGH.Even.Direct.Route.Notation

/-!
# The tables of list `1` of the owners of the route flow at their lifts

Theorem 14.1 and Lemmas 14.34 and 14.37, read at the lifts (Lemma 14.24).

At the respelled terminal state of the route a table of list `1` of an owner is a transport, COPY or a coupon of an
island core (`listOne_owner_cases`); no owner reads COPY. The unit and the split of the enlarged COPY and the closures
of the charts read no slot, have no read block and no occurrence read at their output
(`RouteCoupons.coreAt_cu_noReads`, `RouteCoupons.coreAt_dp_noReads`, `RouteCoupons.clAtOf_noReads`) and write rails,
which are summed (`target_rail_of_shaped`); their value has no letter, so they carry their input at every lift with
the empty turn tuple (`flowAtL_liftTab_noReads`). So the tables of list `1` of an owner flow at their lifts when its
transports and the strips and leaves of its island cores do (`routeOwner_tableFlowL_of_kinds`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record SymPlGH.CopyPartition SymPlGH.Even.Record
  SymPlGH.TwoSorted FieldReaderCycle
open PlanarCounting.Statement (ExactFieldPresentation)

local notation "Recipe" => SymPlGH.Record.Direct.Expr

section Route

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  {RT : RecordDatum (routeLetters X).K} {H : Type} [Group H]
  (TL : LiftedLetters RT (routeRd X).letters H)
  {mat : ∀ k, Matrix (WordIdx TL.dim ((routeRd X).signature.output k))
    (WordIdx TL.dim ((routeRd X).signature.input k)) (routeLetters X).K.K}
  (I : TL.CouponImage mat) (laws : RT.Laws) (hreaders : ∀ l a, RT.readerCount (TL.lo l a) = (routeRd X).readerCount a)
  {d : ℕ} (code : RT.Perms ↪ Fin d) (hr : ∀ a, RT.readerCount a ≤ d) (act : H → RT.Perms → RT.Perms)
  (inProgram outP : CExpr (routeRd X).signature → H)
  (letterCup : ∀ a : Letter, OExpr (routeRd X).signature [] [(routeEx X).letterOf a,
    (routeEx X).letterOf (dualLetter a)])
  (couponOutT : Fin RT.signature.coupons → RT.Perms → SelWord RT → SelWord RT)
  (carriesT : Fin RT.signature.coupons → Bool)
  (couponOutL : H → Fin (routeRd X).signature.coupons → RT.Perms → TSel (routeRd X).readerCount →
    TSel (routeRd X).readerCount)
  (carries : Fin (routeRd X).signature.coupons → Bool) (sm : Fin (routeRd X).letters → Bool)
  (mr : MemberReading (routeRd X) RT) (pl : H → ℕ × Bool → mr.Lift)
  (wv : H → CExpr (routeRd X).signature → DecoSel (routeRd X) mr.M → SelWord RT) (ev : AccTerm → mr.M)
  (hpos : ∀ a, 0 < (routeRd X).readerCount a)

open scoped Notation.𝒲 Notation.calP Notation.𝓡𝓐 Notation.𝓢 Notation.𝓒 Notation.𝒸𝓌 Notation.𝒸𝓋 Notation.𝓣𝓥
set_option hygiene false in
local notation "𝓕" v:max => TableFlowAtL TL hreaders code hr act inProgram outP (routeEx X) 𝒲 letterCup couponOutL carries
  (TL.liftTabC I laws hreaders (routeEx X) 𝒲 (fun _ => false) couponOutT carriesT)
  (TL.liftTabF I laws hreaders (routeEx X) 𝒲 couponOutL) sm (routeTableSide X).NT 𝓡𝓐 𝓒 𝓢 (𝒸𝓌 v) (𝒸𝓋 v)
  (𝓣𝓥 v) mr 𝒫 pl wv ev

variable {carries₀ : Fin (routeRd X).signature.coupons → Bool}

/-- **The tables of list `1` of an owner of the route flow at their lifts from the transports, the strips and the
leaves** (Lemmas 14.24, 14.34 and 14.37): at the respelled terminal state of the route, no
owner reading COPY, the rails summed, with untwisted entries whose typed coupons carry as their coupons, a reader
reading one letter per letter of a value and side readings of one letter per decorated letter, the tables of list `1`
of an owner flow at every lift where an invariant passed to the arms as `AtAtomsL` passes its arguments holds, when the
transports and the strips and leaves of its island cores flow where it holds. -/
theorem routeOwner_tableFlowL_of_kinds {p : MacroState} (hT : TerminalState (routeTable X (routeTyping X)) p)
    (hprobes : ∀ q ∈ p.probes, q.Within p.1.1.length)
    (typed : p.RouteTyped (routeTable X (routeTyping X)) (routeTyping X))
    (hlabels : OwnerLabels (routeTableSide X).NT.listOne (letterSrcAt (routeTable X (routeTyping X)).transportLabel
      (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) p)
    (hLC : LabelComponents (routeTable X (routeTyping X)) (routeTableSide X).NT.listOne
      (letterSrcAt (routeTable X (routeTyping X)).transportLabel
        (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) p)
    (hnocopy : ∀ v ∈ (respellState p).1.2.2, ∀ r, v.1 = .inr r → ∀ c ∈ recipeTriples r,
      c.1 ≠ (routeTable X (routeTyping X)).L.copy)
    (hrs : ∀ x, routeRail X x = true → sm ((routeEx X).letterOf x) = true)
    (hU : ∀ l u w (e : OExpr (routeRd X).signature (u.map (routeEx X).letterOf) (w.map (routeEx X).letterOf)),
      (routeEx X).table l u w = some e → Expr.Untwisted TL.σ e)
    (couponLettersL : ∀ ρ k g (tu : TSel (routeRd X).readerCount), TSel.letters tu = (routeRd X).signature.input k →
      TSel.letters (couponOutL ρ k g tu) = (routeRd X).signature.output k)
    (hposT : ∀ a, 0 < RT.readerCount a) (hcar : ∀ ρ k, carriesT (I.coupon ρ k) = carries₀ k)
    (hwv : ∀ (ρ : H) l (s t : ℕ × Bool) (σ : DecoSel (routeRd X) mr.M),
      (wv ρ (.table l s t) σ).length = (decoSelLetters (routeEx X).letterOf 𝒫 σ).length)
    (hden : ∀ (ρ : H) (qs : List (ℕ × Bool)) (ms : List AccTerm),
      (qs.flatMap (portSegsAt 𝓢 id)).length = ms.length →
      (sideDenL mr 𝒫 outP pl 𝓢 ρ qs ms ev).length = (segDecoWord 𝒫 (qs.flatMap (portSegsAt 𝓢 id))).length)
    {v : MacroVertex} (hv : v ∈ (respellState p).1.2.2) {recipe : Recipe} (hrc : v.1 = .inr recipe)
    (J : H → Recipe → ℕ → ℕ → List AccTerm → Prop)
    (hJc : ∀ ρ f g offW offV ms, J ρ (.comp f g) offW offV ms →
      J ρ f offW offV ms ∧
        J ρ g (offW + wordCount (recipeC (routeTableSide X).NT 𝒲 𝓡𝓐 𝓒 f))
          (offV + nVars (recipeC (routeTableSide X).NT 𝒲 𝓡𝓐 𝓒 f))
          (memOut (routeTableSide X).NT 𝒲 𝓡𝓐 𝓒 𝓢 (𝒸𝓌 v) (𝒸𝓋 v) f offW offV ms))
    (hJt : ∀ ρ f g offW offV ms, J ρ (.tensor f g) offW offV ms →
      J (permLift (outP (recipeC (routeTableSide X).NT 𝒲 𝓡𝓐 𝓒 g)) ρ) f offW offV
          (armIn (routeTableSide X).NT 𝒲 𝓡𝓐 𝓒 𝓢 f g offV ms) ∧
        J ρ g (offW + wordCount (recipeC (routeTableSide X).NT 𝒲 𝓡𝓐 𝓒 f))
          (offV + nVars (recipeC (routeTableSide X).NT 𝒲 𝓡𝓐 𝓒 f)) (ms.drop (f.segSrc 𝓢 𝓡𝓐).length))
    (hkind : ∀ ρ l s t offW offV ms, J ρ (.coupon l s t) offW offV ms → (l, s, t) ∈ recipeTriples recipe →
      (routeTableSide X).NT.listOne l = true →
      (l = (routeTable X (routeTyping X)).transportLabel ∨
        (∃ b, routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel l =
          some (.sl b)) ∨
        ∃ b, routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel l = some (.dl b)) →
      (𝓕 v) ρ (.coupon l s t) offW offV ms)
    (ρ : H) (hJ : J ρ recipe 0 0 []) :
    AtAtomsL outP (routeTableSide X).NT 𝒲 𝓡𝓐 𝓒 𝓢 (𝒸𝓌 v) (𝒸𝓋 v) (𝓕 v) ρ recipe 0 0 [] := by
  have laws' := routeDeco_laws X hT hprobes typed hlabels hLC
  obtain ⟨hW, -, -⟩ := laws'.owners v hv recipe hrc
  have hws : ∀ a, ((𝒫).word a).map Prod.fst = (𝒲).word a := fun a => word_eraseDecorated _ a
  have typed' := MacroState.routeTyped_respell (routeTable X (routeTyping X)) (routeTyping X) hT.wellFormed typed
  have hcw : (𝒸𝓌 v) = cwAt (routeTableSide X).NT 𝒲 𝓡𝓐 𝓒 𝓢 ((routeDeco X p).memOf (respellState p) v) recipe 0 := by
    simp only [cwDecoOf, hrc]
  have hcv : (𝒸𝓋 v) = cvAt (routeTableSide X).NT 𝒲 𝓡𝓐 𝓒 𝓢 ((routeDeco X p).memOf (respellState p) v) recipe 0 := by
    simp only [cvDecoOf, hrc]
  have hC := creatorsAt_self (routeTableSide X).NT 𝒲 𝓡𝓐 𝓒 𝓢 ((routeDeco X p).memOf (respellState p) v) recipe
  refine atAtomsL_of_inv outP (routeTableSide X).NT 𝒲 𝓡𝓐 𝓒 𝓢 (𝒸𝓌 v) (𝒸𝓋 v) _
    (fun ρ r offW offV ms => J ρ r offW offV ms ∧
      CreatorsAt (routeTableSide X).NT 𝒲 𝓡𝓐 𝓒 𝓢 ((routeDeco X p).memOf (respellState p) v) (𝒸𝓌 v) (𝒸𝓋 v) r offW
        offV ∧ (∀ c ∈ recipeTriples r, c ∈ recipeTriples recipe) ∧
      WordsOK (routeTableSide X).NT 𝒲 𝓡𝓐 𝓒 𝓢 𝒫 (routeEx X) (routeCarry X) r)
    (fun ρ f g offW offV ms h => ?_) (fun ρ f g offW offV ms h => ?_) ?_ ρ recipe 0 0 []
    ⟨hJ, by rw [hcw, hcv]; exact hC, fun c hc => hc, ?_⟩
  · obtain ⟨hC1, hC2⟩ := (creatorsAt_arms 𝒲 (routeTableSide X).NT 𝓡𝓐 𝓒 𝓢 _ _ _).1 h.2.1
    obtain ⟨hJ1, hJ2⟩ := hJc ρ f g offW offV ms h.1
    exact ⟨⟨hJ1, hC1, fun c hc => h.2.2.1 c (by simp [recipeTriples, hc]), h.2.2.2.1⟩,
      ⟨hJ2, hC2, fun c hc => h.2.2.1 c (by simp [recipeTriples, hc]), h.2.2.2.2.1⟩⟩
  · obtain ⟨hC1, hC2⟩ := (creatorsAt_arms 𝒲 (routeTableSide X).NT 𝓡𝓐 𝓒 𝓢 _ _ _).2 h.2.1
    obtain ⟨hJ1, hJ2⟩ := hJt ρ f g offW offV ms h.1
    exact ⟨⟨hJ1, hC1, fun c hc => h.2.2.1 c (by simp [recipeTriples, hc]), h.2.2.2.1⟩,
      ⟨hJ2, hC2, fun c hc => h.2.2.1 c (by simp [recipeTriples, hc]), h.2.2.2.2⟩⟩
  · rintro ρ r offW offV ms - - ⟨hJr, hCr, hsub, hWr⟩ l s t rfl hL
    have hmem := hsub (l, s, t) (by simp [recipeTriples])
    have hcases := listOne_owner_cases (routeTable X (routeTyping X))
      (routeTypes (routeTable X (routeTyping X)) (routeKeyData X (routeTyping X)).couponType
        (routeKeyData X (routeTyping X)).extraTypes) typed'.2.2.2 (fun _ _ _ h => h)
      (routeCoreNodup X (routeTyping X)) hv hrc hmem (of_decide_eq_true hL)
    rcases hcases with htr | ⟨hcp, -⟩ | ⟨k, hk, -⟩
    · exact hkind ρ l s t offW offV ms hJr hmem hL (Or.inl htr) l s t rfl hL
    · exact absurd hcp (hnocopy v hv recipe hrc _ hmem)
    · by_cases htl : l = (routeTable X (routeTyping X)).transportLabel
      · exact hkind ρ l s t offW offV ms hJr hmem hL (Or.inl htl) l s t rfl hL
      obtain ⟨hs, ht⟩ := recipeTriples_addresses recipe _ hmem
      have h1 : portWordAt 𝒲 (𝓡𝓐 s, false) = (respellState p).1.1.word s := routeDeco_word X hv hrc hs
      have h2 : portWordAt 𝒲 (𝓡𝓐 t, false) = (respellState p).1.1.word t := routeDeco_word X hv hrc ht
      have hex : ∃ e, (routeEx X).table l (portWordAt 𝒲 (𝓡𝓐 s, false)) (portWordAt 𝒲 (𝓡𝓐 t, false)) = some e := by
        rw [h1, h2]
        exact routeTableSide_entries_respell X hT hprobes typed v hv recipe hrc _ hmem hL
      obtain ⟨e, he⟩ := hex
      -- a table with no reader onto the rails
      have key : (readSlots e = [] ∧ Expr.NoReadBlocks e ∧ Expr.NoOccReads carries₀ e) →
          (∀ b, routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel l ≠
            some (.sl b)) →
          (∀ b, routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel l ≠
            some (.dl b)) →
          (𝓕 v) ρ (.coupon l s t) offW offV ms := by
        intro hno hsl hdl l' s' t' heq _
        injection heq with e1 e2 e3
        subst e1 e2 e3
        have hval : (𝓣𝓥 v) l (𝓡𝓐 s) (𝓡𝓐 t) ms ((𝒸𝓌 v) (offW + inWords (routeTableSide X).NT 𝒲 l (𝓡𝓐 s) (𝓡𝓐 t))) =
            some (.lit (zeroSel hpos (Expr.readLetters e))) :=
          routeTabVOf_summed (R := routeRd X) hpos (routeEx X) _ _ _ _ _ _ (respellState p) v htl hsl hdl _ _ _ _ he
        have hrl : Expr.readLetters e = [] := by
          have := length_readLetters e
          rw [hno.1] at this
          exact List.eq_nil_of_length_eq_zero this
        have h0 : selTurns hr (tableValL 𝒲 (routeTableSide X).NT 𝓡𝓐 (𝒸𝓌 v) (𝓣𝓥 v) mr wv ev ρ l s t offW ms) = [] := by
          apply List.eq_nil_of_length_eq_zero
          rw [length_selTurns]
          unfold tableValL
          refine (hwv ρ l _ _ _).trans ?_
          erw [hval]
          simp only [zeroSel, hrl, List.map_nil]
          rfl
        have hsum : ∀ a ∈ (portWordAt 𝒲 (𝓡𝓐 t, false)).map (routeEx X).letterOf, sm a = true := by
          intro a ha
          rw [h2] at ha
          obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha
          obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
          have hrail := target_rail_of_shaped (routeTable X (routeTyping X))
            (routeTypes (routeTable X (routeTyping X)) (routeKeyData X (routeTyping X)).couponType
              (routeKeyData X (routeTyping X)).extraTypes) typed'.2.2.2 (fun _ _ _ h => h)
            (routeCoreNodup X (routeTyping X)) (routeRail_strandLetter X) hv hrc hmem (of_decide_eq_true hL) htl hsl
            hdl j hj
          refine hrs _ ?_
          simp only [Expr.letterOf, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
            at hrail
          exact hrail
        have hmo : memOut (routeTableSide X).NT 𝒲 𝓡𝓐 𝓒 𝓢 (𝒸𝓌 v) (𝒸𝓋 v) (.coupon l s t) offW offV ms =
            (𝓢 (𝓡𝓐 t)).map ((routeDeco X p).memOf (respellState p) v) := by
          simp only [memOut, hL, ite_true]
          exact cw_coupon_of_creatorsAt 𝒲 (routeTableSide X).NT 𝓡𝓐 𝓒 𝓢 _ _ _ hL hCr
        have hBl : (sideDenL mr 𝒫 outP pl 𝓢 ρ (tgtPorts 𝓡𝓐 (.coupon l s t))
            (memOut (routeTableSide X).NT 𝒲 𝓡𝓐 𝓒 𝓢 (𝒸𝓌 v) (𝒸𝓋 v) (.coupon l s t) offW offV ms) ev).length =
            (portWordAt 𝒲 (𝓡𝓐 t, false)).length := by
          rw [hden ρ _ _ (by rw [hmo]; simp [tgtPorts, portSegsAt])]
          simp only [tgtPorts, List.flatMap_cons, List.flatMap_nil, List.append_nil, portSegsAt, id,
            Bool.false_eq_true, ↓reduceIte]
          rw [hWr.2.1, ← List.length_map Prod.fst, hws]
          rfl
        erw [h0]
        have hsrc : sideLetters (routeEx X) 𝒲 (srcPorts 𝓡𝓐 (.coupon l s t)) =
            (portWordAt 𝒲 (𝓡𝓐 s, false)).map (routeEx X).letterOf := by
          simp [sideLetters, srcPorts]
        have htgt : sideLetters (routeEx X) 𝒲 (tgtPorts 𝓡𝓐 (.coupon l s t)) =
            (portWordAt 𝒲 (𝓡𝓐 t, false)).map (routeEx X).letterOf := by
          simp [sideLetters, tgtPorts]
        rw [hsrc, htgt]
        exact flowAtL_liftTab_noReads TL I laws hreaders act code (routeEx X) 𝒲 (fun _ => false) couponOutT
          carriesT couponOutL letterCup carries inProgram outP sm couponLettersL hposT hcar l (𝓡𝓐 s, false) (𝓡𝓐 t, false)
          rfl he (hU _ _ _ e he) ρ [] _ _ hno hsum hBl
      have hte : (routeTableSide X).table l (portWordAt 𝒲 (𝓡𝓐 s, false)) (portWordAt 𝒲 (𝓡𝓐 t, false)) = some e :=
        he
      rw [routeTableSide_table, RouteCoupons.routeCoreTable_of_some _ _ _ _ _ _ _ _ _ _ _ _ hk] at hte
      cases k with
      | sl b => exact hkind ρ l s t offW offV ms hJr hmem hL (Or.inr (Or.inl ⟨b, hk⟩)) l s t rfl hL
      | dl b => exact hkind ρ l s t offW offV ms hJr hmem hL (Or.inr (Or.inr ⟨b, hk⟩)) l s t rfl hL
      | cu b =>
          exact key (RouteCoupons.coreAt_cu_noReads _ carries₀ hte) (fun _ h => by rw [hk] at h; cases h)
            (fun _ h => by rw [hk] at h; cases h) l s t rfl hL
      | dp b =>
          exact key (RouteCoupons.coreAt_dp_noReads _ carries₀ hte) (fun _ h => by rw [hk] at h; cases h)
            (fun _ h => by rw [hk] at h; cases h) l s t rfl hL
      | cl b ch =>
          exact key (RouteCoupons.clAtOf_noReads _ carries₀ hte) (fun _ h => by rw [hk] at h; cases h)
            (fun _ h => by rw [hk] at h; cases h) l s t rfl hL
  · exact hW

end Route

end SymPlGH.Record.Direct
