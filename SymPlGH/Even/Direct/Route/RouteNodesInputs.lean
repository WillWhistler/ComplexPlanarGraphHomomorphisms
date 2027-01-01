module

public import SymPlGH.Even.Direct.Route.RouteOwnerFlow
public import SymPlGH.Even.Direct.RecipeFlowInputs
public import SymPlGH.Even.Direct.Lifted.LiftedElimInputs
public import SymPlGH.Even.Direct.CouponNodeNoTransport
public import SymPlGH.Util.WithoutInfoTrees
public import SymPlGH.Even.Direct.Route.Notation

/-!
# The nodes of the route are in order for the inputs of the transports at their lifts

Section 14 (the decorated input words of the transports; the forward replay keeps the origin and the transported
position of every surviving old letter), read in the labelled frame of Section 13. The run of a node
on the inputs of its transports has the
expression, the members and the carried positions of its run on the oracle; at an owner its keys are those of the
transports of its recipe (`keysOK_owner`). At an owner of the respelled terminal state of the route, the recipe flows
off its cut pairs from an empty source (`routeOwner_flowS`), the readers of the read inputs of its tables read the
positions of their sources (`atAtomsL_tableReadsL`), and the input of each transport is its source
(`TransportValueL`, Lemmas 14.36 and 14.37: a transport reads old letters and a bank current); so
the carried position at the
input of every transport is its input (`routeOwner_inputsOK`). A coupon node has no transport (`routeCoupon_trFree`),
so every node of the route is in order for the inputs (`routeNodes_inputsOK`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted
  FieldReaderCycle SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record.EvenProg
open PlanarCounting.Statement (ExactFieldPresentation)

without_info_trees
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
  {RT : RecordDatum (routeLetters X).K} {H : Type} [Group H] [Fintype H]
  (TL : LiftedLetters RT (routeRd X).letters H) (tl : Letter → H → Letter) (loT : Letter → Fin RT.letters)
  {A : H → Matrix RT.Reg RT.Reg (routeLetters X).K.K} {act : H → RT.Perms → RT.Perms}
  {hreaders : ∀ l a, RT.readerCount (TL.lo l a) = (routeRd X).readerCount a}
  {τ : H → Equiv.Perm (Σ s, Fin (RT.slots s))} (hτ : SlotTwist TL A act (routeRd X).readerCount hreaders τ)
  (pv : ℕ → RT.Perms ⋊[actHom hτ.act hτ.mul] H) (D₀ : DecoReading (routeRd X))
  (untyped : Fin RT.letters → Fin (routeRd X).letters)
  (hcount : ∀ a, (routeRd X).readerCount (untyped a) = RT.readerCount a) (κ : ℕ → H)
  {d : ℕ} (code : RT.Perms ↪ Fin d) (hr : ∀ a, RT.readerCount a ≤ d) (inProgram outP : CExpr (routeRd X).signature → H)
  (wp : CExpr (routeRd X).signature → List ℕ)
  (letterCup : ∀ a : Letter, OExpr (routeRd X).signature [] [(routeEx X).letterOf a,
    (routeEx X).letterOf (dualLetter a)])
  (couponOutL : H → Fin (routeRd X).signature.coupons → RT.Perms → TSel (routeRd X).readerCount →
    TSel (routeRd X).readerCount)
  (tabC : ℕ → (ℕ × Bool) → (ℕ × Bool) → H → List (Fin d) → TSel (routeRd X).readerCount → Prop)
  (tabF : ℕ → (ℕ × Bool) → (ℕ × Bool) → H → List (Fin d) → TSel (routeRd X).readerCount →
    TSel (routeRd X).readerCount)
  (sm : Fin (routeRd X).letters → Bool)

without_info_trees
open scoped Notation.𝔭
without_info_trees
open scoped Notation.𝔇
without_info_trees
open scoped Notation.𝓷𝓽
without_info_trees
open scoped Notation.𝒲
without_info_trees
open scoped Notation.calP
without_info_trees
open scoped Notation.𝓢
without_info_trees
open scoped Notation.𝓐
without_info_trees
open scoped Notation.𝓡𝓐
without_info_trees
open scoped Notation.𝓒
without_info_trees
open scoped Notation.𝓔₀
without_info_trees
open scoped Notation.𝓁
without_info_trees
open scoped Notation.«𝑒»
without_info_trees
open scoped Notation.«𝑠»
without_info_trees
open scoped Notation.𝒦
without_info_trees
open scoped Notation.𝓈𝓉_2
without_info_trees
open scoped Notation.𝓡_2
without_info_trees
open scoped Notation.𝓦
without_info_trees
open scoped Notation.𝒜_2
without_info_trees
open scoped Notation.𝒱
without_info_trees
open scoped Notation.𝒞
without_info_trees
open scoped Notation.𝓅𝓁
without_info_trees
open scoped Notation.𝒯𝒱
without_info_trees
open scoped Notation.𝒸𝓌
without_info_trees
open scoped Notation.𝒸𝓋
without_info_trees
open scoped Notation.𝔑_2
without_info_trees
open scoped Notation.𝔩_3
without_info_trees
open scoped Notation.ℛ𝒟
without_info_trees
open scoped Notation.ℭ
without_info_trees
open scoped Notation.𝒫ℛ


without_info_trees
set_option maxRecDepth 4000 in
set_option hygiene false in
local notation "𝒩" v:max => nodeW (routeEx X) (routeTableSide X).NT (routeTable X (routeTyping X))
  (routeDeco X p).progOf (routeDeco X p).addrOf (routeDeco X p).raOf (decoCapOf (routeTableSide X).NT (routeDeco X p))
  (decoNodePorts (routeTableSide X).NT (routeDeco X p))
  (decoNodeTurns (routeTableSide X).NT (routeDeco X p) 𝒯𝒱 (routeRail X))
  (decoNodeCarried (routeEx X) (routeTableSide X).NT (routeTable X (routeTyping X)) (routeDeco X p)) (respellState p) v
without_info_trees
open scoped Notation.𝒩𝓘
without_info_trees
open scoped Notation.𝓉𝓇

/-- **The owners of the route are in order for the inputs of the transports at their lifts** (Sections 13 and 14; the
owner part of the premise `hnodesI` of `inputsFlow_ZL`): the run on the inputs differs from the run on the oracle only
at the keys, which are the distinct word nodes of the transports of the recipe; at every admissible value of the
leaves and the frames, reading of the variables and value of the frames at which the carried positions hold, the
recipe flows off its cut pairs from its empty source (`routeOwner_flowS`), the readers of the read inputs of its
tables read the positions of the sources (`atAtomsL_tableReadsL`) and the input of every transport is its source
(`htrV`), so the carried positions at the input of every transport are its inputs (`flowInputsL_owner`). -/
theorem routeOwner_inputsOK [RT.PrincipalReaders] {p : MacroState}
    (hT : TerminalState (routeTable X (routeTyping X)) p)
    (hprobes : ∀ q ∈ p.probes, q.Within p.1.1.length)
    (typed : p.RouteTyped (routeTable X (routeTyping X)) (routeTyping X))
    (hlabels : OwnerLabels (routeTableSide X).NT.listOne (letterSrcAt (routeTable X (routeTyping X)).transportLabel
      (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) p)
    (hLC : LabelComponents (routeTable X (routeTyping X)) (routeTableSide X).NT.listOne
      (letterSrcAt (routeTable X (routeTyping X)).transportLabel
        (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) p)
    (hshp : routeShapes X p) (hcups : CupsOffAt (routeRail X) p) (hpos : ∀ a, 0 < (routeRd X).readerCount a)
    (a₀ : ℕ × ℕ → Fin (routeRd X).letters)
    (hmate : ∀ x : Letter, TL.σ ((routeEx X).letterOf (dualLetter x)) = (TL.σ ((routeEx X).letterOf x))⁻¹)
    (hdual : ∀ x : Letter,
      RT.letterSort (TL.lo (TL.σ ((routeEx X).letterOf x)) ((routeEx X).letterOf (dualLetter x))) =
        RT.letterSort (TL.lo 1 ((routeEx X).letterOf x)))
    (hσ : ∀ j : Fin (routeRd X).letters, RouteCoupons.IsRail (κ := routeKeyData X (routeTyping X)) j → TL.σ j = 1)
    (hstrand : ∀ s b, TL.σ ((routeEx X).letterOf ((routeTable X (routeTyping X)).L.strand s, b)) = 1)
    (hcur : ∀ M, (routeTyping X).cur M → TL.σ ((routeEx X).letterOf (M, false)) = 1)
    (I : TDInputs TL (routeEx X).letterOf tl loT hτ pv D₀ untyped ((routeDeco X p).prog (respellState p)) κ 𝓈𝓉)
    (hin : ∀ c, inProgram c = wordPerm TL.σ (inLettersC (routeEx X) ((routeDeco X p).words (respellState p)) c))
    (hout : ∀ c, outP c = wordPerm TL.σ (outLettersC (routeEx X) ((routeDeco X p).words (respellState p)) c))
    (hletters : RunLettersL TL (routeEx X) 𝒲 𝒫 𝓡 outP 𝓅𝓁 ((routeDeco X p).segsOf 𝔭) 𝓐)
    (hsmR : ∀ a, RouteCoupons.routeSm (routeKeyData X (routeTyping X)) a = false → sm a = false)
    (hact1 : ∀ t, act t 1 = 1) (hlt : ∀ x l, loT (tl x l) = TL.lo l ((routeEx X).letterOf x))
    (hunlo : ∀ l a, untyped (TL.lo l a) = a) (hrl : ∀ a, (𝓷𝓽).readLetter a = (routeEx X).letterOf a)
    (hD : (𝓡).DualLaw) (hS : (𝓡).StepDual) (hw0 : ∀ lam J, 𝓦 lam J (.lit []) = [])
    (hwcup : ∀ lam q σ, 𝓦 lam (.cup q) σ = (𝓡).den 𝒫 (cupCapLift outP lam (.cup q) : H) σ)
    (hwcap : ∀ lam q σ, 𝓦 lam (.cap q) σ = (𝓡).den 𝒫 (cupCapLift outP lam (.cap q) : H) σ)
    (couponLettersL : ∀ (ρ : H) k (g : RT.Perms) (tu : TSel (routeRd X).readerCount),
      tu.letters = (routeRd X).signature.input k → (couponOutL ρ k g tu).letters = (routeRd X).signature.output k)
    (TableOK : ℕ → ℕ → ℕ → List AccTerm → List AccTerm → Option (DecoSel (routeRd X) AccTerm) → Prop)
    (howner : ∀ v ∈ (𝔭).1.2.2, ∀ recipe, v.1 = .inr recipe →
      WordsOK 𝓷𝓽 𝒲 (𝓡𝓐) (𝓒) (𝓢) 𝒫 (routeEx X) 𝒦 recipe ∧
      AtomsOK 𝓷𝓽 𝒲 (𝓡𝓐) (𝓒) (𝓢) ((𝒸𝓌 v)) ((𝒸𝓋 v)) (𝒯𝒱 𝔭 v) (routeRail X) TableOK recipe 0 0 [] ∧
      recipe.segSrc (𝓢) (𝓡𝓐) = [] ∧
      (recipe.segTgt (𝓢) (𝓡𝓐)).map segKey = (v.2.flatMap (portSegsAt (𝓢) (𝓐))).map segKey)
    (hcapR : ∀ v ∈ (respellState p).1.2.2, ∀ r, v.1 = .inr r →
      RecipeCapsRead ((routeDeco X p).words (respellState p)) ((routeDeco X p).raOf (respellState p)) (routeRail X)
        (routeEx X) letterCup r)
    (hperm : ∀ v ∈ (respellState p).1.2.2, PermsL inProgram outP (nodeExprReadsC (routeEx X) (routeTableSide X).NT
      (routeTable X (routeTyping X)) (routeDeco X p).progOf (routeDeco X p).addrOf (routeDeco X p).raOf
      (decoCapOf (routeTableSide X).NT (routeDeco X p)) (respellState p) v))
    (hsideH : ∀ b : ℕ, ∀ v ∈ (𝔭).1.2.2, NodeBase (decoNodePorts (routeTableSide X).NT (routeDeco X p)) 𝔭 v b → ∀
      recipe, v.1 = .inr recipe → ∀ (leaf fr : ℕ → (𝓡).M),
      AdmShift 𝓡 𝒜 b (𝔩 v.2) (𝔑 v).1 leaf fr →
      SidesTypedH TL (routeEx X).letterOf 𝓈𝓉 (fun h => (pv h).right) 𝒫 (routeEx X) 𝓷𝓽 𝒲 𝓡𝓐 𝓒 𝓢 (𝒸𝓌 v) (𝒸𝓋 v)
        (fun m => m.eval (fun i => (leaf i).right) (fun j => (fr j).right)) (𝔩 v.2) recipe 0 0 [])
    (hdec : ∀ v ∈ (𝔭).1.2.2, ∀ recipe, v.1 = .inr recipe → ∀ c ∈ recipeTriples recipe, ∀ k r',
      (𝓷𝓽).occOf c.1 ((𝒲).word (𝓡𝓐 c.2.1)) ((𝒲).word (𝓡𝓐 c.2.2)) = some k →
      decoderLeg 𝓷𝓽 𝒲 c.1 (𝓡𝓐 c.2.2) k = some r' →
        ∀ a ∈ ((routeRd X).signature.output k).drop ((routeRd X).signature.output k).dropLast.length, sm a = true)
    (htabFlow : ∀ b : ℕ, ∀ v ∈ (𝔭).1.2.2, NodeBase (decoNodePorts (routeTableSide X).NT (routeDeco X p)) 𝔭 v b → ∀
      recipe, v.1 = .inr recipe → ∀ (leaf fr : ℕ → (𝓡).M), AdmShift 𝓡 𝒜 b (𝔩 v.2) (𝔑 v).1 leaf fr →
      AtAtomsL outP 𝓷𝓽 𝒲 𝓡𝓐 𝓒 𝓢 (𝒸𝓌 v) (𝒸𝓋 v)
        (TableFlowAtL TL hreaders code hr act inProgram outP (routeEx X) 𝒲 letterCup couponOutL 𝒦 tabC tabF sm 𝓷𝓽 𝓡𝓐 𝓒 𝓢
          (𝒸𝓌 v) (𝒸𝓋 v) (𝒯𝒱 𝔭 v) 𝓡 𝒫 (addrLiftR outP) 𝓦 (AccTerm.eval leaf fr)) (𝔩 v.2) recipe 0 0 [])
    (hRU : ∀ v ∈ (𝔭).1.2.2, ∀ recipe, v.1 = .inr recipe → CExpr.ReadsUnsummed (routeEx X) 𝒲 sm (ℭ recipe))
    (iv : H → CExpr (routeRd X).signature → DecoSel (routeRd X) (𝓡).M → SelWord RT)
    (U : SelWord RT → TSel (routeRd X).readerCount)
    (htrV : ∀ b : ℕ, ∀ v ∈ (𝔭).1.2.2, NodeBase (decoNodePorts (routeTableSide X).NT (routeDeco X p)) 𝔭 v b → ∀
      recipe, v.1 = .inr recipe → ∀ (leaf fr : ℕ → (𝓡).M), AdmShift 𝓡 𝒜 b (𝔩 v.2) (𝔑 v).1 leaf fr →
      AtAtomsL outP 𝓷𝓽 𝒲 𝓡𝓐 𝓒 𝓢 (𝒸𝓌 v) (𝒸𝓋 v)
        (TransportValueL outP (routeEx X) 𝒲 sm 𝓷𝓽 𝓡𝓐 𝓢 𝓡 𝒫 (addrLiftR outP) (AccTerm.eval leaf fr) 𝓉𝓇 iv U)
        (𝔩 v.2) recipe 0 0 []) :
    ∀ b : ℕ, ∀ v ∈ (𝔭).1.2.2, NodeBase (decoNodePorts (routeTableSide X).NT (routeDeco X p)) 𝔭 v b → ∀
      recipe, v.1 = .inr recipe →
      ElimInputsOKL TL hreaders code hr act inProgram outP (routeEx X) 𝒲 letterCup couponOutL 𝒦 tabF 𝓉𝓇 𝓡 (AdmShift 𝓡 𝒜 b) 𝓦
        iv U 𝒱 𝒞 (𝔩 v.2) (𝒩 v) (𝒩𝓘 v) := by
  intro b v hv hNB recipe hrc
  have hFS := routeOwner_flowS (X := X) (TL := TL) (tl := tl) (loT := loT) (hτ := hτ) (pv := pv) (D₀ := D₀)
    (untyped := untyped) (hcount := hcount) (κ := κ) (code := code) (hr := hr) (inProgram := inProgram) (outP := outP) (wp := wp)
    (letterCup := letterCup) (couponOutL := couponOutL) (tabC := tabC) (tabF := tabF) (sm := sm) hT hprobes typed
    hlabels hLC hshp hcups hpos a₀ hmate hdual hσ hstrand hcur I hin hout hletters hsmR hact1 hlt hunlo hrl hD hS hw0
    hwcup hwcap couponLettersL TableOK howner hcapR hperm hsideH hdec htabFlow hRU b v hv hNB recipe hrc
  obtain ⟨hfits, -, hflowY⟩ := hFS
  obtain ⟨hW, hA, hsrc, -⟩ := howner v hv recipe hrc
  have hcr := hcapR v hv recipe hrc
  have hws : ∀ a, ((𝒫).word a).map Prod.fst = (𝒲).word a := fun a => word_eraseDecorated _ a
  have hx : (𝔑 v).1 = withReads 𝓁 𝑒 𝓔₀ 𝓐 v.2 𝑠 (ℭ recipe) :=
    congrArg (withReads 𝓁 𝑒 𝓔₀ 𝓐 v.2 𝑠) (nodeExprC_owner 𝓷𝓽 (routeTable X (routeTyping X)) (𝔇).progOf (𝔇).addrOf
      (𝔇).raOf (𝔇).cutsAt 𝔭 v recipe hrc)
  have hx2 : (𝔑 v).2.2.1 = passTurns 𝓷𝓽 𝒲 𝓡𝓐 𝓒 𝓢 (𝒸𝓌 v) (𝒸𝓋 v) (𝒯𝒱 𝔭 v) (routeRail X) recipe 0 0 [] := by
    obtain ⟨kind, row⟩ := v
    obtain rfl : kind = .inr recipe := hrc
    rfl
  have hxI : (𝒩𝓘 v).2.2.1 = CutGraph.passInputs 𝓷𝓽 𝒲 𝓡𝓐 𝓒 𝓢 (𝒸𝓌 v) (𝒸𝓋 v) 𝓉𝓇 recipe 0 0 [] := by
    obtain ⟨kind, row⟩ := v
    obtain rfl : kind = .inr recipe := hrc
    rfl
  have hcar : (𝒩 v).2.2.2 = passCarried 𝓷𝓽 𝒲 𝓡𝓐 𝓒 𝓢 (𝒸𝓌 v) (𝒸𝓋 v) 𝒫 recipe 0 0 [] ++ ℛ𝒟 v :=
    decoNodeCarried_owner (routeEx X) 𝓷𝓽 (routeTable X (routeTyping X)) 𝔇 𝔭 v recipe hrc
  have hone := (routeRecipeDatum_laws X hT hprobes typed hlabels hLC).recipes.oneLetter
  have h1 : ∀ c ∈ recipeTriples recipe,
      (∀ σ ∈ 𝓢 (𝓡𝓐 c.2.1), (𝒫).len σ.1 = 1) ∧ ∀ σ ∈ 𝓢 (𝓡𝓐 c.2.2), (𝒫).len σ.1 = 1 := by
    intro c hc
    obtain ⟨hs, ht⟩ := recipeTriples_addresses recipe c hc
    refine ⟨fun σ hσ => ?_, fun σ hσ => ?_⟩
    · obtain ⟨u, hu⟩ := hone v hv recipe hrc _ hs σ hσ
      exact (congrArg List.length (word_of_node_letter hu)).trans rfl
    · obtain ⟨u, hu⟩ := hone v hv recipe hrc _ ht σ hσ
      exact (congrArg List.length (word_of_node_letter hu)).trans rfl
  have htabFit := fun (ev : AccTerm → (𝓡).M) (ρ : H) => routeOwner_tableFitL (X := X) (TL := TL) (tl := tl)
    (loT := loT) (hτ := hτ) (pv := pv) (D₀ := D₀) (untyped := untyped) (hcount := hcount) (κ := κ) (outP := outP)
    (wp := wp) (letterCup := letterCup) hT hprobes typed hlabels hLC hpos hv hrc ev ρ
  refine ⟨⟨rfl, rfl, rfl⟩, keysOK_owner (ws := 𝒲) (NT := 𝓷𝓽) (ra := 𝓡𝓐) (cutsAt := 𝓒) (segs := 𝓢) (cw := 𝒸𝓌 v)
    (cv := 𝒸𝓋 v) (trLabel := 𝓉𝓇) (letter := 𝓁) (endOf := 𝑒) (e0 := 𝓔₀) (addr := 𝓐) (row := v.2) (pieces := 𝑠)
    recipe (𝒩𝓘 v) hx hxI, fun leaf fr y hA' hR hC => ?_⟩
  -- the carried positions of the recipe and the reads are carried positions of the node
  have hC' : ∀ e ∈ 𝒫ℛ v recipe ++ ℛ𝒟 v, 𝒞 (𝔩 v.2) (𝔑 v).1 y e.2.1 e.2.2 (e.1.eval leaf fr) := by
    intro e he
    refine hC e ?_
    erw [hcar]
    rcases List.mem_append.mp he with h | h
    · exact List.mem_append_left _ (passCarriedR_sub 𝓷𝓽 𝒲 𝓡𝓐 𝓒 𝓢 (𝒸𝓌 v) (𝒸𝓋 v) 𝒫 recipe 0 0 [] e h)
    · exact List.mem_append_right _ h
  obtain ⟨hflows, -, hsl, hsd, -⟩ := hflowY (𝔩 v.2) leaf fr y rfl hA' hR hC'
  -- the readers of the read inputs of the tables read the positions of their sources
  have hRy : y.length = nVars (withReads 𝓁 𝑒 𝓔₀ 𝓐 v.2 𝑠 (ℭ recipe)) := by
    rw [← hx]
    exact hR.1
  have hN := recipeNodeOKL_ownerTD
    (T := TL) (lo := (routeEx X).letterOf) (tl := tl) (loT := loT) (hτ := hτ) (pv := pv) (D₀ := D₀)
    (untyped := untyped) (hcount := hcount) (P := 𝒫) (κ := κ)
    (inProgram := inProgram) (outP := outP) (X := routeEx X) (ws := 𝒲) (letterCup := letterCup) (NT := 𝓷𝓽) (ra := 𝓡𝓐)
    (cutsAt := 𝓒) (segs := 𝓢) (cw := 𝒸𝓌 v) (cv := 𝒸𝓋 v) (tabV := 𝒯𝒱 𝔭 v) (rail := routeRail X) (carries := 𝒦)
    (TableOK := TableOK) (wv := 𝓦) hlt rfl hws hin hout hw0 hwcup hwcap 𝓁 𝑒 𝓔₀ 𝓐 v.2 𝑠 recipe (𝔑 v) hx hx2 hsrc
    hW hA hcr (𝔩 v.2) leaf fr (htabFit _ _)
  have hside := sidesTypedLL_at
    (T := TL) (lo := (routeEx X).letterOf) (tl := tl) (loT := loT) (hτ := hτ) (pv := pv) (D₀ := D₀)
    (untyped := untyped) (hcount := hcount) (P := 𝒫) (κ := κ)
    (st := 𝓈𝓉) (X := routeEx X) (NT := 𝓷𝓽) (ws := 𝒲) (ra := 𝓡𝓐) (cutsAt := 𝓒) (segs := 𝓢) (cw := 𝒸𝓌 v)
    (cv := 𝒸𝓋 v) (outP := outP) rfl hout leaf fr recipe (𝔩 v.2) 0 0 []
    (hsideH b v hv hNB recipe hrc leaf fr hA')
  have hCS := carriedSlotsYL_of_carried
    (T := TL) (lo := (routeEx X).letterOf) (tl := tl) (loT := loT) (hτ := hτ) (pv := pv) (D₀ := D₀)
    (untyped := untyped) (hcount := hcount) (P := 𝒫) (κ := κ)
    (st := 𝓈𝓉) (NT := 𝓷𝓽) (ws := 𝒲) (ra := 𝓡𝓐) (cutsAt := 𝓒) (segs := 𝓢) (cw := 𝒸𝓌 v) (cv := 𝒸𝓋 v)
    (outP := outP) (pl := capLiftR outP) (tabV := 𝒯𝒱 𝔭 v) (rail := routeRail X) (X := routeEx X) (carries := 𝒦)
    (TableOK := TableOK) I (fun _ _ => rfl) (AccTerm.eval leaf fr) y (𝔩 v.2) (𝔑 v).1 recipe hW hA
    (by rw [hsrc]; rfl) hside (fun e he => hC' e (List.mem_append_left _ he))
  have hlen := nVars_recipe_le (NT := 𝓷𝓽) (ws := 𝒲) (ra := 𝓡𝓐) (cutsAt := 𝓒) 𝓁 𝑒 𝓔₀ 𝓐 v.2 𝑠 recipe y hRy
  have hTR := atAtomsL_tableReadsL (T := TL) (lo := (routeEx X).letterOf) (tl := tl) (loT := loT) (hτ := hτ)
    (pv := pv) (D₀ := D₀) (untyped := untyped) (hcount := hcount) (P := 𝒫) (κ := κ) (NT := 𝓷𝓽) (ws := 𝒲)
    (ra := 𝓡𝓐) (cutsAt := 𝓒) (segs := 𝓢) (cw := 𝒸𝓌 v) (cv := 𝒸𝓋 v) (outP := outP) (X := routeEx X) (sm := sm) hrl y
    (AccTerm.eval leaf fr) letterCup 𝒦 (nodeOL 𝓡 outP 𝓦 (𝔩 v.2) leaf fr (𝔑 v))
    (TurnLettersL TL inProgram outP (routeEx X) 𝒲 letterCup) (𝒯𝒱 𝔭 v) (routeRail X) TableOK recipe h1 (𝔩 v.2) recipe
    0 0 [] (fun _ hc => hc) hN hCS hlen (hRU v hv recipe hrc)
  -- the facts of the transports
  have hfacts := atAtomsL_mono outP 𝓷𝓽 𝒲 𝓡𝓐 𝓒 𝓢 (𝒸𝓌 v) (𝒸𝓋 v) _
    (TransportFactsL outP (routeEx X) 𝒲 sm 𝓷𝓽 𝓡𝓐 𝓒 𝓢 𝓡 𝒫 (addrLiftR outP) (AccTerm.eval leaf fr) y 𝓉𝓇 iv U)
    (fun _ _ _ _ _ _ _ h l s t hr hL hl => by
      obtain ⟨yi, yf, hy, hri, -⟩ := h.1 l s t hr hL
      exact ⟨⟨yi, yf, hy, hri⟩, h.2 l s t hr hL hl⟩)
    (𝔩 v.2) recipe 0 0 []
    (atAtomsL_and outP 𝓷𝓽 𝒲 𝓡𝓐 𝓒 𝓢 (𝒸𝓌 v) (𝒸𝓋 v) _ _ (𝔩 v.2) recipe 0 0 [] hTR
      (htrV b v hv hNB recipe hrc leaf fr hA'))
  exact flowInputsL_owner (T := TL) (hreaders := hreaders) (code := code) (hr := hr) (act := act) (inProgram := inProgram)
    (outP := outP) (X := routeEx X) (ws := 𝒲) (letterCup := letterCup) (couponOutL := couponOutL) (carries := 𝒦)
    (tabC := tabC) (tabF := tabF) (sm := sm) (free := (routeCutPairs X letterCup p v).map Prod.snd) (NT := 𝓷𝓽)
    (ra := 𝓡𝓐) (cutsAt := 𝓒) (segs := 𝓢) (cw := 𝒸𝓌 v) (cv := 𝒸𝓋 v) (mr := 𝓡) (P := 𝒫) (pl := addrLiftR outP)
    (trLabel := 𝓉𝓇) (iv := iv) (U := U) (letter := 𝓁) (endOf := 𝑒) (e0 := 𝓔₀) (addr := 𝓐) (row := v.2)
    (pieces := 𝑠) hact1 𝓦 recipe (𝒩 v) (𝒩𝓘 v) hx rfl hxI (𝔩 v.2) leaf fr y hR.1 (hfits _ leaf fr rfl hA') hflows
    hsl hsd hfacts

/-- **Every node of the route is in order for the inputs of the transports at its lift** (Section 14; the premise
`hnodesI` of `inputsFlow_ZL`): an owner by `routeOwner_inputsOK`; a coupon node has no transport and no input
(`routeCoupon_trFree`). -/
theorem routeNodes_inputsOK {p : MacroState} (hT : TerminalState (routeTable X (routeTyping X)) p)
    (hpos : ∀ a, 0 < (routeRd X).readerCount a) (a₀ : ℕ × ℕ → Fin (routeRd X).letters)
    (iv : H → CExpr (routeRd X).signature → DecoSel (routeRd X) (𝓡).M → SelWord RT)
    (U : SelWord RT → TSel (routeRd X).readerCount)
    (hown : ∀ b : ℕ, ∀ v ∈ (𝔭).1.2.2, NodeBase (decoNodePorts (routeTableSide X).NT (routeDeco X p)) 𝔭 v b → ∀
      recipe, v.1 = .inr recipe →
      ElimInputsOKL TL hreaders code hr act inProgram outP (routeEx X) 𝒲 letterCup couponOutL 𝒦 tabF 𝓉𝓇 𝓡 (AdmShift 𝓡 𝒜 b) 𝓦
        iv U 𝒱 𝒞 (𝔩 v.2) (𝒩 v) (𝒩𝓘 v)) :
    ∀ v ∈ (𝔭).1.2.2, ∀ b : ℕ, NodeBase (decoNodePorts (routeTableSide X).NT (routeDeco X p)) 𝔭 v b →
      ElimInputsOKL TL hreaders code hr act inProgram outP (routeEx X) 𝒲 letterCup couponOutL 𝒦 tabF 𝓉𝓇 𝓡 (AdmShift 𝓡 𝒜 b) 𝓦
        iv U 𝒱 𝒞 (𝔩 v.2) (𝒩 v) (𝒩𝓘 v) := by
  intro v hv b hNB
  obtain ⟨kind, row⟩ := v
  cases kind with
  | inr recipe => exact hown b _ hv hNB recipe rfl
  | inl l =>
      refine ⟨⟨rfl, rfl, rfl⟩, ⟨List.nodup_nil, fun _ h => absurd h List.not_mem_nil⟩, fun leaf fr y _ _ _ => ?_⟩
      exact flowInputsL_of_trOffsets_nil TL hreaders code act inProgram outP (routeEx X) 𝒲 letterCup couponOutL 𝒦 tabF 𝓉𝓇
        _ _ _ _ _ 0 [] (routeCoupon_trFree X hT 𝓉𝓇 (𝔇).progOf (𝔇).addrOf (𝔇).raOf (decoCapOf 𝓷𝓽 𝔇) hv rfl 0)

end Route

end SymPlGH.Record.Direct
