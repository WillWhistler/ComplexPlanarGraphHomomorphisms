module

public import SymPlGH.Even.Direct.Route.RouteFamSidesH
public import SymPlGH.Even.Direct.Replay.ReplayTypedRefs
public import SymPlGH.Even.Direct.Route.RouteTDInputs
public import SymPlGH.Even.Direct.Lifted.LiftedLeafData
public import SymPlGH.Even.Direct.Route.RouteStepHyps
public import SymPlGH.Even.Direct.Route.RouteCompatAssembly
public import SymPlGH.Even.Direct.Route.RouteStartsAgree
public import SymPlGH.Even.Direct.Route.RouteCupCapKeys
public import SymPlGH.Even.Direct.Route.RouteOwnerFlow
public import SymPlGH.Even.Direct.Route.RouteDecoderSummed
public import SymPlGH.Even.Direct.TD.TDReadingStarts
public import SymPlGH.Even.Direct.Route.RouteSumBlind
public import SymPlGH.Util.WithoutInfoTrees
public import SymPlGH.Even.Direct.Route.Notation

/-!
# The typed oracle of the replay of the route reads a compatible turn tuple, at the data of the route

Lemmas 14.34, 14.36 and 14.37, at the typed datum of Lemma 14.24.

`compatZ_routeCZ` at the lifted letters of the route (`routeTL`), the letters and the typed letters of the route, the
start readers of the compiled state of the decorated replay at the default letters of the compressed program of an
entry, the twists of the decorations `decoKappa` at them, the twists of the frames of the elimination
(`routeDecoTwist`), the permutations, the cups and the turn coordinates of the words of the decorated replay, the
tables at `routeTabVOf`, and the coded oracle table at the leaves at the lifts of the replay and the frames at the
twists of the elimination: the facts of the typed datum (`routeTDInputs`), the typed sides of the owners
(`routeFam_hsideH`), the typing of the coded table at the lifts of the replay (`routeReplay_typedRefs`), the hypotheses
of the steps (`routeStepHypsL`, `route_live_hyps_l`) and the permutation laws of `routeTL` are discharged
(`compatZ_routeAt`). The other premises are the fields of `RouteCompatOpen`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record SymPlGH.CopyPartition SymPlGH.Even.Record
  SymPlGH.TwoSorted FieldReaderCycle SymPlGH.Evaluation.Odd.Record.EvenProg SymPlGH.Record.Direct.KeyRuns SymPlGH.Record.Direct.CutGraph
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

without_info_trees
open scoped Notation.𝒦
without_info_trees
open scoped Notation.𝔇
without_info_trees
open scoped Notation.𝔭
without_info_trees
open scoped Notation.𝓷𝓽
without_info_trees
open scoped Notation.𝒯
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
open scoped Notation.𝒸𝓌ₒ
without_info_trees
open scoped Notation.𝒸𝓋ₒ
without_info_trees
open scoped Notation.𝒸𝓌
without_info_trees
open scoped Notation.𝒸𝓋
without_info_trees
open scoped Notation.𝓡_3
without_info_trees
open scoped Notation.𝓦_2
without_info_trees
open scoped Notation.𝒜
without_info_trees
open scoped Notation.𝒱
without_info_trees
open scoped Notation.𝒞_2
without_info_trees
open scoped Notation.𝒸𝓁_2
without_info_trees
open scoped Notation.𝔑
without_info_trees
open scoped Notation.𝒩
without_info_trees
open scoped Notation.𝒮𝒩
without_info_trees
open scoped Notation.𝔩_2

without_info_trees
open scoped Notation.𝒞𝓡
without_info_trees
open scoped Notation.𝒻𝒲
without_info_trees
open scoped Notation.𝒩𝓘_2
without_info_trees
open scoped Notation.𝒻𝒲𝓘_2
without_info_trees
open scoped Notation.𝒻𝓜
without_info_trees
open scoped Notation.𝔐

without_info_trees
open scoped Notation.ℭ
without_info_trees
open scoped Notation.𝒫𝒞
without_info_trees
open scoped Notation.𝒫ℛ
without_info_trees
open scoped Notation.ℛ𝒟
without_info_trees
open scoped Notation.𝒪
without_info_trees
open scoped Notation.𝒮


without_info_trees
open scoped Notation.«𝐬𝐭𝐑»
without_info_trees
open scoped Notation.«𝐓𝐦𝐑»
without_info_trees
open scoped Notation.«𝐥𝐟𝐑»
without_info_trees
open scoped Notation.«𝐟𝐫𝐑»
without_info_trees
open scoped Notation.«𝐩𝐯𝐎»

/-- **The premises of the flows of the owners of the respelled terminal state of the route not discharged at the
route**: the flows of the tables of its owners at their atoms. -/
structure RouteOwnerOpen (tabVOf : MacroState → MacroVertex → ℕ → ℕ → ℕ → List AccTerm → List AccTerm →
      Option (DecoSel (routeRd X) AccTerm))
    (lo : Letter → Fin (routeRd X).letters) (tl : Letter → Equiv.Perm (ClassVariant D DL DR C) → Letter)
    (loT : Letter → Fin (routeTDatum X).letters)
    {A : Equiv.Perm (ClassVariant D DL DR C) → Matrix (routeTDatum X).Reg (routeTDatum X).Reg (routeLetters X).K.K}
    {act : Equiv.Perm (ClassVariant D DL DR C) → (routeTDatum X).Perms → (routeTDatum X).Perms}
    {hreaders : ∀ l a, (routeTDatum X).readerCount ((routeTL X).lo l a) = (routeRd X).readerCount a}
    {τ : Equiv.Perm (ClassVariant D DL DR C) → Equiv.Perm (Σ s, Fin ((routeTDatum X).slots s))}
    (hτ : SlotTwist (routeTL X) A act (routeRd X).readerCount hreaders τ)
    (pv : ℕ → (routeTDatum X).Perms ⋊[actHom hτ.act hτ.mul] Equiv.Perm (ClassVariant D DL DR C))
    (D₀ : DecoReading (routeRd X)) (untyped : Fin (routeTDatum X).letters → Fin (routeRd X).letters)
    (hcount : ∀ a, (routeRd X).readerCount (untyped a) = (routeTDatum X).readerCount a)
    (κ : ℕ → Equiv.Perm (ClassVariant D DL DR C))
    (st : ℕ × ℕ → Equiv.Perm (ClassVariant D DL DR C) × Fin (routeRd X).letters)
    {d : ℕ} (code : (routeTDatum X).Perms ↪ Fin d) (hr : ∀ a, (routeTDatum X).readerCount a ≤ d)
    (inProgram outP : CExpr (routeRd X).signature → Equiv.Perm (ClassVariant D DL DR C))
    (wp : CExpr (routeRd X).signature → List ℕ)
    (letterCup : ∀ a : Letter, OExpr (routeRd X).signature [] [(routeEx X).letterOf a,
      (routeEx X).letterOf (dualLetter a)])
    (couponOutL : Equiv.Perm (ClassVariant D DL DR C) → Fin (routeRd X).signature.coupons → (routeTDatum X).Perms →
      TSel (routeRd X).readerCount → TSel (routeRd X).readerCount)
    (tabC : ℕ → (ℕ × Bool) → (ℕ × Bool) → Equiv.Perm (ClassVariant D DL DR C) → List (Fin d) →
      TSel (routeRd X).readerCount → Prop)
    (tabF : ℕ → (ℕ × Bool) → (ℕ × Bool) → Equiv.Perm (ClassVariant D DL DR C) → List (Fin d) →
      TSel (routeRd X).readerCount → TSel (routeRd X).readerCount)
    (ν : ℕ → Equiv.Perm (ClassVariant D DL DR C))
    (pl : Equiv.Perm (ClassVariant D DL DR C) → ℕ × Bool → Equiv.Perm (ClassVariant D DL DR C))
    (p : MacroState) (Xf : (routeTable X (routeTyping X)).FoldedExtraction) (sm : Fin (routeRd X).letters → Bool)
    (y : List (Fin d)) : Prop where
  htabFlow : ∀ b : ℕ, ∀ v ∈ (𝔭).1.2.2, NodeBase (decoNodePorts (routeTableSide X).NT (routeDeco X p)) 𝔭 v b → ∀
    recipe, v.1 = .inr recipe → ∀ (leaf fr : ℕ → (𝓡).M), AdmShift 𝓡 𝒜 b (𝔩 v.2) (𝔑 v).1 leaf fr →
    AtAtomsL outP 𝓷𝓽 𝒲 𝓡𝓐 𝓒 𝓢 (𝒸𝓌 v) (𝒸𝓋 v)
      (TableFlowAtL (routeTL X) hreaders code hr act inProgram outP (routeEx X) 𝒲 letterCup couponOutL 𝒦 tabC tabF sm 𝓷𝓽
        𝓡𝓐 𝓒 𝓢 (𝒸𝓌 v) (𝒸𝓋 v) (tabVOf 𝔭 v) 𝓡 𝒫 (addrLiftR outP) 𝓦 (AccTerm.eval leaf fr)) (𝔩 v.2) recipe 0 0 []

/-- **The premises of `compatZ_routeAt` at the route not discharged there**: the shapes, the read caps of the recipes,
the inputs of the tables, the letters of the coupon outputs and the tables of the owners of the respelled terminal
state, and the premises of the flows of its owners (`RouteOwnerOpen`). -/
structure RouteCompatOpen (tabVOf : MacroState → MacroVertex → ℕ → ℕ → ℕ → List AccTerm → List AccTerm →
      Option (DecoSel (routeRd X) AccTerm))
    (lo : Letter → Fin (routeRd X).letters) (tl : Letter → Equiv.Perm (ClassVariant D DL DR C) → Letter)
    (loT : Letter → Fin (routeTDatum X).letters)
    {A : Equiv.Perm (ClassVariant D DL DR C) → Matrix (routeTDatum X).Reg (routeTDatum X).Reg (routeLetters X).K.K}
    {act : Equiv.Perm (ClassVariant D DL DR C) → (routeTDatum X).Perms → (routeTDatum X).Perms}
    {hreaders : ∀ l a, (routeTDatum X).readerCount ((routeTL X).lo l a) = (routeRd X).readerCount a}
    {τ : Equiv.Perm (ClassVariant D DL DR C) → Equiv.Perm (Σ s, Fin ((routeTDatum X).slots s))}
    (hτ : SlotTwist (routeTL X) A act (routeRd X).readerCount hreaders τ)
    (pv : ℕ → (routeTDatum X).Perms ⋊[actHom hτ.act hτ.mul] Equiv.Perm (ClassVariant D DL DR C))
    (D₀ : DecoReading (routeRd X)) (untyped : Fin (routeTDatum X).letters → Fin (routeRd X).letters)
    (hcount : ∀ a, (routeRd X).readerCount (untyped a) = (routeTDatum X).readerCount a)
    (κ : ℕ → Equiv.Perm (ClassVariant D DL DR C))
    (st : ℕ × ℕ → Equiv.Perm (ClassVariant D DL DR C) × Fin (routeRd X).letters)
    {d : ℕ} (code : (routeTDatum X).Perms ↪ Fin d) (hr : ∀ a, (routeTDatum X).readerCount a ≤ d)
    (inProgram outP : CExpr (routeRd X).signature → Equiv.Perm (ClassVariant D DL DR C))
    (wp : CExpr (routeRd X).signature → List ℕ)
    (letterCup : ∀ a : Letter, OExpr (routeRd X).signature [] [(routeEx X).letterOf a,
      (routeEx X).letterOf (dualLetter a)])
    (couponOutL : Equiv.Perm (ClassVariant D DL DR C) → Fin (routeRd X).signature.coupons → (routeTDatum X).Perms →
      TSel (routeRd X).readerCount → TSel (routeRd X).readerCount)
    (tabC : ℕ → (ℕ × Bool) → (ℕ × Bool) → Equiv.Perm (ClassVariant D DL DR C) → List (Fin d) →
      TSel (routeRd X).readerCount → Prop)
    (tabF : ℕ → (ℕ × Bool) → (ℕ × Bool) → Equiv.Perm (ClassVariant D DL DR C) → List (Fin d) →
      TSel (routeRd X).readerCount → TSel (routeRd X).readerCount)
    (ν : ℕ → Equiv.Perm (ClassVariant D DL DR C))
    (pl : Equiv.Perm (ClassVariant D DL DR C) → ℕ × Bool → Equiv.Perm (ClassVariant D DL DR C))
    (p : MacroState) (Xf : (routeTable X (routeTyping X)).FoldedExtraction) (sm : Fin (routeRd X).letters → Bool)
    (y : List (Fin d)) : Prop where
  hshapes : RouteOwnerShapes (routeTable X (routeTyping X)) Xf (routeTableSide X).NT.listOne
    (routeTableSide X).NT.decoder (letterSrcAt (routeTable X (routeTyping X)).transportLabel
      (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel))
    (routeRail X) (routeTable X (routeTyping X)).transportLabel p
  hcapR : ∀ v ∈ (respellState p).1.2.2, ∀ r, v.1 = .inr r →
    RecipeCapsRead ((routeDeco X p).words (respellState p)) ((routeDeco X p).raOf (respellState p)) (routeRail X)
      (routeEx X) letterCup r
  hTin : ∀ v ∈ (respellState p).1.2.2, ∀ r, v.1 = .inr r → ∀ c ∈ recipeTriples r,
    (routeTableSide X).NT.listOne c.1 = true → ∀ j s,
    ((routeDeco X p).segsAt (respellState p) ((routeDeco X p).raOf (respellState p) c.2.1))[j]? = some s →
    segInFresh (routeTableSide X).NT ((routeDeco X p).segsAt (respellState p)) c.1
      ((routeDeco X p).raOf (respellState p) c.2.1) ((routeDeco X p).raOf (respellState p) c.2.2) j = true →
    s.2.2.1 = false → ∀ leaf fr : ℕ → (routeRd X).Perms,
      ((routeDeco X p).memOf (respellState p) v s).eval leaf fr = 1
  couponLettersL : ∀ (ρ : (Equiv.Perm (ClassVariant D DL DR C))) k (g : (routeTDatum X).Perms) (tu : TSel
    (routeRd X).readerCount),
    tu.letters = (routeRd X).signature.input k → (couponOutL ρ k g tu).letters = (routeRd X).signature.output k
  htabs : ∀ v ∈ (𝔭).1.2.2, ∀ recipe, v.1 = .inr recipe →
    LiftedLetters.TablesOKL (routeEx X) 𝒲 letterCup tabC tabF 𝒪 𝒮 (ℭ recipe)
  own : RouteOwnerOpen X tabVOf lo tl loT hτ pv D₀ untyped hcount κ st code hr inProgram outP wp letterCup couponOutL
    tabC tabF ν pl p Xf sm y

section Data

variable (tabVOf : MacroState → MacroVertex → ℕ → ℕ → ℕ → List AccTerm → List AccTerm →
    Option (DecoSel (routeRd X) AccTerm))
  (lo : Letter → Fin (routeRd X).letters) (tl : Letter → Equiv.Perm (ClassVariant D DL DR C) → Letter)
  (loT : Letter → Fin (routeTDatum X).letters)
  {A : Equiv.Perm (ClassVariant D DL DR C) → Matrix (routeTDatum X).Reg (routeTDatum X).Reg (routeLetters X).K.K}
  {act : Equiv.Perm (ClassVariant D DL DR C) → (routeTDatum X).Perms → (routeTDatum X).Perms}
  {hreaders : ∀ l a, (routeTDatum X).readerCount ((routeTL X).lo l a) = (routeRd X).readerCount a}
  {τ : Equiv.Perm (ClassVariant D DL DR C) → Equiv.Perm (Σ s, Fin ((routeTDatum X).slots s))}
  (hτ : SlotTwist (routeTL X) A act (routeRd X).readerCount hreaders τ)
  (pv : ℕ → (routeTDatum X).Perms ⋊[actHom hτ.act hτ.mul] Equiv.Perm (ClassVariant D DL DR C))
  (D₀ : DecoReading (routeRd X)) (untyped : Fin (routeTDatum X).letters → Fin (routeRd X).letters)
  (hcount : ∀ a, (routeRd X).readerCount (untyped a) = (routeTDatum X).readerCount a)
  (κ : ℕ → Equiv.Perm (ClassVariant D DL DR C))
  (st : ℕ × ℕ → Equiv.Perm (ClassVariant D DL DR C) × Fin (routeRd X).letters)
  {d : ℕ} (code : (routeTDatum X).Perms ↪ Fin d) (hr : ∀ a, (routeTDatum X).readerCount a ≤ d)
  (inProgram outP : CExpr (routeRd X).signature → Equiv.Perm (ClassVariant D DL DR C))
  (wp : CExpr (routeRd X).signature → List ℕ)
  (letterCup : ∀ a : Letter, OExpr (routeRd X).signature [] [(routeEx X).letterOf a,
    (routeEx X).letterOf (dualLetter a)])
  (couponOutL : Equiv.Perm (ClassVariant D DL DR C) → Fin (routeRd X).signature.coupons → (routeTDatum X).Perms →
    TSel (routeRd X).readerCount → TSel (routeRd X).readerCount)
  (tabC : ℕ → (ℕ × Bool) → (ℕ × Bool) → Equiv.Perm (ClassVariant D DL DR C) → List (Fin d) →
    TSel (routeRd X).readerCount → Prop)
  (tabF : ℕ → (ℕ × Bool) → (ℕ × Bool) → Equiv.Perm (ClassVariant D DL DR C) → List (Fin d) →
    TSel (routeRd X).readerCount → TSel (routeRd X).readerCount)
  (ν : ℕ → Equiv.Perm (ClassVariant D DL DR C))
  (pl : Equiv.Perm (ClassVariant D DL DR C) → ℕ × Bool → Equiv.Perm (ClassVariant D DL DR C))

without_info_trees
/-- **The typed oracle of the replay of the route reads a compatible turn tuple from the carried positions, at the
data of the route**: as `compatZ_routeAt`, from `compatZ_routeCZ_ofCarried`, at the leaves `tdLeaf` and the frames
`tdFrames` at which the carried positions of the compiled state hold (`hC`). -/
theorem compatZ_routeAt_ofCarried {p : MacroState}
    (hT : TerminalState (routeTable X (routeTyping X)) p)
    (hprobes : ∀ q ∈ p.probes, q.Within p.1.1.length)
    (typed : p.RouteTyped (routeTable X (routeTyping X)) (routeTyping X))
    (hlabels : OwnerLabels (routeTableSide X).NT.listOne (letterSrcAt (routeTable X (routeTyping X)).transportLabel
      (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) p)
    (hLC : LabelComponents (routeTable X (routeTyping X)) (routeTableSide X).NT.listOne
      (letterSrcAt (routeTable X (routeTyping X)).transportLabel
        (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) p)
    {Xf : (routeTable X (routeTyping X)).FoldedExtraction}
    (hpos : ∀ a, 0 < (routeRd X).readerCount a)
    (hshp : routeShapes X p) (hcups : CupsOffAt (routeRail X) p)
    {S : KeySLP} (hS : KeySLPOK (respellState p) (termKey (routeTableSide X).NT.listOne
      (letterSrcAt (routeTable X (routeTyping X)).transportLabel
        (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) (respellState p)) S)
    (Sh : SharedPositions (routeRd X))
    (hlo : lo = (routeEx X).letterOf)
    (htl : tl = routeTypedLetter (routeKeyData X (routeTyping X)).names (routePerm X))
    (hloT : loT = (routeTD X (routeTyping X)).lo) (hun : untyped = routeUntyped X (routeTyping X))
    (hst : st = 𝐬𝐭𝐑) (hκ : κ = decoKappa (routeTL X) (routeEx X).letterOf st (fun h => (pv h).right) 𝒫)
    (hν : ν = routeDecoTwist X (routeTL X) hpos p) (houtP : outP = EvenProg.outPC (routeTL X) (routeEx X) 𝒲)
    (hinP : inProgram = EvenProg.inPC (routeTL X) (routeEx X) 𝒲)
    (hcup : letterCup = routeLetterCup X) (hwp : wp = routeTurnCoords X p)
    (htabV : tabVOf = routeTabVOf hpos (routeEx X) (routeDeco X p).progOf (routeDeco X p).addrOf
      (routeDeco X p).segsAt (routeTable X (routeTyping X)).transportLabel
      (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)
      (stripLetterVal (routeDeco X p).segsAt))
    (hpl : pl = fun (lam : Equiv.Perm (ClassVariant D DL DR C)) (q : ℕ × Bool) =>
      (permLift (portPermL outP 𝓐 q) lam : Equiv.Perm (ClassVariant D DL DR C)))
    (y : List (Fin d))
    (hD₀s : D₀ = startsReading (routeEx X) 𝒲 letterCup hpos (𝒻𝓜).2 (𝒞𝓡) y [] (routeFamVals X))
    (hact1 : ∀ t, act t 1 = 1)
    (O : RouteCompatOpen X tabVOf lo tl loT hτ pv D₀ untyped hcount κ st code hr inProgram outP wp letterCup couponOutL
      tabC tabF ν pl p Xf (RouteCoupons.routeSm (routeKeyData X (routeTyping X))) y)
    (hylen : y.length = nVars (𝒞𝓡))
    (hydec : ∀ (j : ℕ) (k : Option (Fin (routeRd X).letters)) (t : Fin d), (CExpr.varKinds (𝒞𝓡))[j]? = some k →
      y[j]? = some t → LabelDecodesL (routeRd X).readerCount code k t)
    (hC : ∀ e ∈ (𝒻𝒲).2.2.2, 𝒞 1 (𝒞𝓡) y e.2.1 e.2.2 (e.1.eval 𝐥𝐟𝐑 𝐟𝐫𝐑)) :
    (routeTL X).StrandCompatibleCL hreaders code act inProgram outP (routeEx X) 𝒲 letterCup couponOutL 𝒦 tabC tabF 1
      (𝒞𝓡) y
      (oracleTurns hr (decoAlg (typedDecoProgram (routeTL X) lo tl 𝒫)
          (tdReading D₀ loT untyped hcount (fun h => (pv h).left) 𝒫 act κ))
        (tdOracleL (routeTL X) lo hreaders 𝒫 (tableOracle 𝐓𝐦𝐑 (fun m => (𝐩𝐯𝐎 m).left))
          (slotLiftsC (routeTL X) (routeEx X) 𝒲 wp outP 1 (𝒞𝓡)))
        (𝒞𝓡) 0) [] ∧
    ∀ (iv : Equiv.Perm (ClassVariant D DL DR C) → CExpr (routeRd X).signature → DecoSel (routeRd X) (𝓡).M →
        SelWord (routeTDatum X))
      (U : SelWord (routeTDatum X) → TSel (routeRd X).readerCount),
    (∀ v ∈ (𝔭).1.2.2, ∀ b : ℕ, NodeBase (decoNodePorts (routeTableSide X).NT (routeDeco X p)) 𝔭 v b →
      ElimInputsOKL (routeTL X) hreaders code hr act inProgram outP (routeEx X) 𝒲 letterCup couponOutL 𝒦 tabF
        (routeTable X (routeTyping X)).transportLabel 𝓡 (AdmShift 𝓡 𝒜 b) 𝓦 iv U 𝒱 𝒞 (𝔩 v.2) (𝒩 v) (𝒩𝓘 v)) →
    (routeTL X).FlowInputsL hreaders code act inProgram outP (routeEx X) 𝒲 letterCup couponOutL 𝒦 tabF
      (routeTable X (routeTyping X)).transportLabel
      (fun j => U (nodeOL 𝓡 outP iv 1 𝐥𝐟𝐑 𝐟𝐫𝐑 (inputsW (routeEx X) (routeTableSide X).NT (routeTable X (routeTyping X))
        (routeDeco X p) (routeTable X (routeTyping X)).transportLabel (respellState p)) j)) 1 (𝒞𝓡) y
      (oracleTurns hr (decoAlg (typedDecoProgram (routeTL X) lo tl 𝒫)
          (tdReading D₀ loT untyped hcount (fun h => (pv h).left) 𝒫 act κ))
        (tdOracleL (routeTL X) lo hreaders 𝒫 (tableOracle 𝐓𝐦𝐑 (fun m => (𝐩𝐯𝐎 m).left))
          (slotLiftsC (routeTL X) (routeEx X) 𝒲 wp outP 1 (𝒞𝓡)))
        (𝒞𝓡) 0) 0 [] := by
  have hstartDual := startsReading_dual_route X 𝒲 letterCup hpos (𝒻𝓜).2 (𝒞𝓡) y [] (routeFamVals X)
  have hD₀ : (startsReading (routeEx X) 𝒲 letterCup hpos (𝒻𝓜).2 (𝒞𝓡) y [] (routeFamVals X)).lo =
      (routeEx X).letterOf := rfl
  subst hD₀s
  have hI := routeTDInputs X hτ pv _ 𝒫 st hstartDual
  have hTm : ∀ k, ((𝐓𝐦𝐑.lookup k).getD (.lit [])).map 𝐩𝐯𝐎 = nodeO 𝐥𝐟𝐑 𝐟𝐫𝐑 (𝒻𝒲) k := fun k =>
    codedTable_spec _ _ _ k
  have hlt : ∀ j, (𝐥𝐟𝐑 j).right = liftLeafTwist (routeTL X) outP (𝒞𝓡) j := fun j =>
    liftLeaf_snd (routeTL X) code outP (𝒞𝓡) y j
  subst hlo htl hloT hun hst hκ hν hpl houtP hinP hcup hwp htabV
  have hyp := routeStepHypsL X (hτ := hτ) (tl := routeTypedLetter (routeKeyData X (routeTyping X)).names (routePerm X))
    (pv := pv) (D₀ := _) (hcount := hcount) (κ := decoKappa (routeTL X) (routeEx X).letterOf 𝐬𝐭𝐑
      (fun h => (pv h).right) 𝒫) (st := 𝐬𝐭𝐑) (code := code) (wp := routeTurnCoords X p)
    (ν := routeDecoTwist X (routeTL X) hpos p) hT hprobes typed hlabels hLC hI hD₀
  have hTyped := routeReplay_typedRefs X hT hprobes typed hlabels hLC hshp hcups hpos hτ pv _
    (labelDefault (routeEx X) (compactProg Sh (compactDecoW (respellState p) (slpChains (respellState p) S)
      (routeRecipeDatum X p).cuts))) _ _ _ hTm hlt
  exact compatZ_routeCZ_ofCarried (X := X) (tabVOf := _) (TL := routeTL X) (lo := _) (tl := _) (loT := _) (hτ := hτ)
    (pv := pv) (pvO := _) (D₀ := _) (untyped := _) (hcount := hcount) (κ := _) (st := _) (code := code) (hr := hr)
    (inProgram := _) (outP := _) (wp := _) (letterCup := _) (couponOutL := couponOutL) (tabC := tabC) (tabF := tabF) (ν := _)
    (pl := _) hT hprobes typed hlabels hLC O.hcapR O.couponLettersL hpos rfl O.htabs
    (RouteCoupons.routeSm (routeKeyData X (routeTyping X))) (fun _ _ _ _ _ _ => True)
    (routeFam_hsideH X _ _ _ hτ pv _ _ hcount _ hT hprobes typed hlabels hLC hshp hcups hpos hS Sh)
    (routeOwner_flowS X (routeTL X) _ _ hτ pv _ _ hcount _ code hr _ _ _ _ couponOutL tabC tabF _ hT hprobes typed
      hlabels hLC hshp hcups hpos _ (routeTL_mate X) (routeTL_dual X) (routeTL_rail X) (fun s b => routeTL_strand X s b)
      (fun M hM => routeLifted_σ_bankLetter X (routeTyping X) _ _ hM false) hI (fun _ => rfl) (fun _ => rfl)
      hyp.letters (fun _ h => h) hact1 hI.lo_tl hI.untyped_lo (fun _ => rfl)
      (dualLaw_tdMemberReading _ _ _ _ _ _ _ _ hI.dual hI.sortDual
        (tdReading_start_dual (routeTL X) _ hτ pv _ _ hcount _ _
          (fun lab a b h => startsReading_start_congr _ _ _ hpos _ _ _ _ _ lab h) hI.sortDual))
      (stepDual_tdMemberReading _ _ _ _ _ _ _ _ (routeTL_mate X))
      (tdWordReader_lit _ _ _ _ hτ pv _ _ hcount _ _ _ _ _ _)
      (tdWordReader_cup _ _ _ _ hτ pv _ _ hcount _ _ _ _ _ _) (tdWordReader_cap _ _ _ _ hτ pv _ _ hcount _ _ _ _ _ _)
      O.couponLettersL (fun _ _ _ _ _ _ => True) (routeOwners_ok X _ hT hprobes typed hlabels hLC) O.hcapR
      (routeNodes_permsL X (routeTL X) hT hprobes typed hlabels hLC (fun _ => rfl) (fun _ => rfl)
        (fun v hv l hl => by
          obtain ⟨h1, k, hk, -, ho, -⟩ := routeDeco_couponNodes X hT hprobes typed v hv l hl
          exact ⟨h1, k, hk, ho⟩)
        (fun v hv r hr => leavesUntwisted_recipeC (routeTL X) (routeEx X) (routeDecoWords X p) (routeTableSide X).NT
          ((routeDeco X p).raOf (respellState p)) ((routeDeco X p).cutsAt (respellState p)) (routeTL_mate X) r
          (routeOwner_tablesUntwisted X hT typed (routeTL X) (routeTL_mate X)
            (fun M hM => routeLifted_σ_bankLetter X (routeTyping X) _ _ hM false) (fun s b => routeTL_strand X s b)
            hv hr)))
      (routeFam_hsideH X _ _ _ hτ pv _ _ hcount _ hT hprobes typed hlabels hLC hshp hcups hpos hS Sh)
      (routeOwner_decoderSummed X hT typed) O.own.htabFlow (routeRecipe_readsUnsummed X hT hprobes typed hshp))
    hyp (routeCapsRead_ports X hT hprobes) _ _ _ hTyped
    (routeCupCapFollows X hT hprobes typed hlabels hLC hpos (routeTL X) _) y hC hshp hcups
    (labelDefault (routeEx X) (compactProg Sh (compactDecoW (respellState p) (slpChains (respellState p) S)
      (routeRecipeDatum X p).cuts)))
    (routeTL_mate X) (routeTL_dual X) (routeTL_rail X) (fun s b => routeTL_strand X s b)
    (fun M hM => routeLifted_σ_bankLetter X (routeTyping X) _ _ hM false) rfl rfl rfl rfl (fun _ => rfl)
    (fun _ => rfl) hI rfl rfl rfl rfl rfl rfl hylen hydec

without_info_trees
/-- **The typed oracle of the replay of the route reads a compatible turn tuple on `Z_*`, at the data of the route**
(Lemmas 14.24, 14.34, 14.36 and 14.37): `compatZ_routeCZ` at the lifted
letters `routeTL` of the route, the start readers `st` of the compiled state of the decorated replay at the default
letters of the compressed program of the cut graph `Sh`, the twists `κ` of the decorations typing the nodes at them, the
twists `ν` of the frames of the elimination, the permutations, the cups and the turn coordinates of the words of the
decorated replay, the lifts `pl` along the ports and the tables at `routeTabVOf`; the oracle table is the coded table of
the instrumented compiled expression at the leaves at the lifts of the replay at the tuple `y` and the frames at `ν`.
The facts of the typed datum (`routeTDInputs`), the typed sides of the owners (`routeFam_hsideH`), the typing of the
coded table at the lifts of the replay (`routeReplay_typedRefs`), the hypotheses of the steps (`routeStepHypsL`,
`route_live_hyps_l`), the permutation laws of `routeTL`, the read caps at the ports (`routeCapsRead_ports`), the read cups
and read caps of the coded table (`routeCupCapFollows`) and the flows of the owners (`routeOwner_flowS`, with the
decoder legs summed, `routeOwner_decoderSummed`) are discharged; the reading `D₀` of the decorations is the reading of
the typing starts of the compiled state at the tuple, which reads every typing start at its slot at every turn tuple
(`routeStartPrem`). The other premises are the fields of `RouteCompatOpen`. Moreover, at every reader `iv` and untyping
`U` at which every pair of runs of a node, the oracle values and the inputs of its transports (`decoInputsOf`), is in
order for the inputs at its lift, at that turn tuple the carried positions at the input of every transport are the words
of the run on the inputs (`inputsW`, `CutGraph.inputsW_eq_finalW`) read by `iv` and `U` (Lemma 14.34). The carried
positions of the compiled state hold there as well (the last conjunct); from them the compatibility and the inputs
follow (`compatZ_routeAt_ofCarried`). -/
theorem compatZ_routeAt {p : MacroState}
    (hT : TerminalState (routeTable X (routeTyping X)) p)
    (hprobes : ∀ q ∈ p.probes, q.Within p.1.1.length)
    (typed : p.RouteTyped (routeTable X (routeTyping X)) (routeTyping X))
    (hlabels : OwnerLabels (routeTableSide X).NT.listOne (letterSrcAt (routeTable X (routeTyping X)).transportLabel
      (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) p)
    (hLC : LabelComponents (routeTable X (routeTyping X)) (routeTableSide X).NT.listOne
      (letterSrcAt (routeTable X (routeTyping X)).transportLabel
        (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) p)
    {Xf : (routeTable X (routeTyping X)).FoldedExtraction}
    (hpos : ∀ a, 0 < (routeRd X).readerCount a)
    (hshp : routeShapes X p) (hcups : CupsOffAt (routeRail X) p)
    {S : KeySLP} (hS : KeySLPOK (respellState p) (termKey (routeTableSide X).NT.listOne
      (letterSrcAt (routeTable X (routeTyping X)).transportLabel
        (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) (respellState p)) S)
    (Sh : SharedPositions (routeRd X))
    (hlo : lo = (routeEx X).letterOf)
    (htl : tl = routeTypedLetter (routeKeyData X (routeTyping X)).names (routePerm X))
    (hloT : loT = (routeTD X (routeTyping X)).lo) (hun : untyped = routeUntyped X (routeTyping X))
    (hst : st = 𝐬𝐭𝐑) (hκ : κ = decoKappa (routeTL X) (routeEx X).letterOf st (fun h => (pv h).right) 𝒫)
    (hν : ν = routeDecoTwist X (routeTL X) hpos p) (houtP : outP = EvenProg.outPC (routeTL X) (routeEx X) 𝒲)
    (hinP : inProgram = EvenProg.inPC (routeTL X) (routeEx X) 𝒲)
    (hcup : letterCup = routeLetterCup X) (hwp : wp = routeTurnCoords X p)
    (htabV : tabVOf = routeTabVOf hpos (routeEx X) (routeDeco X p).progOf (routeDeco X p).addrOf
      (routeDeco X p).segsAt (routeTable X (routeTyping X)).transportLabel
      (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)
      (stripLetterVal (routeDeco X p).segsAt))
    (hpl : pl = fun (lam : Equiv.Perm (ClassVariant D DL DR C)) (q : ℕ × Bool) =>
      (permLift (portPermL outP 𝓐 q) lam : Equiv.Perm (ClassVariant D DL DR C)))
    (y : List (Fin d))
    (hD₀s : D₀ = startsReading (routeEx X) 𝒲 letterCup hpos (𝒻𝓜).2 (𝒞𝓡) y [] (routeFamVals X))
    (hact1 : ∀ t, act t 1 = 1)
    (O : RouteCompatOpen X tabVOf lo tl loT hτ pv D₀ untyped hcount κ st code hr inProgram outP wp letterCup couponOutL
      tabC tabF ν pl p Xf (RouteCoupons.routeSm (routeKeyData X (routeTyping X))) y)
    (hylen : y.length = nVars (𝒞𝓡))
    (hydec : ∀ (j : ℕ) (k : Option (Fin (routeRd X).letters)) (t : Fin d), (CExpr.varKinds (𝒞𝓡))[j]? = some k →
      y[j]? = some t → LabelDecodesL (routeRd X).readerCount code k t)
    (t' : List (Fin d))
    (ht' : t'.length = nTurns (routeEx X) 𝒲 letterCup (𝒞𝓡))
    (hc' : (routeTL X).StrandCompatibleCL hreaders code act inProgram outP (routeEx X) 𝒲 letterCup couponOutL 𝒦 tabC tabF 1
      (𝒞𝓡) y t' []) :
    (routeTL X).StrandCompatibleCL hreaders code act inProgram outP (routeEx X) 𝒲 letterCup couponOutL 𝒦 tabC tabF 1
      (𝒞𝓡) y
      (oracleTurns hr (decoAlg (typedDecoProgram (routeTL X) lo tl 𝒫)
          (tdReading D₀ loT untyped hcount (fun h => (pv h).left) 𝒫 act κ))
        (tdOracleL (routeTL X) lo hreaders 𝒫 (tableOracle 𝐓𝐦𝐑 (fun m => (𝐩𝐯𝐎 m).left))
          (slotLiftsC (routeTL X) (routeEx X) 𝒲 wp outP 1 (𝒞𝓡)))
        (𝒞𝓡) 0) [] ∧
    (∀ (iv : Equiv.Perm (ClassVariant D DL DR C) → CExpr (routeRd X).signature → DecoSel (routeRd X) (𝓡).M →
        SelWord (routeTDatum X))
      (U : SelWord (routeTDatum X) → TSel (routeRd X).readerCount),
    (∀ v ∈ (𝔭).1.2.2, ∀ b : ℕ, NodeBase (decoNodePorts (routeTableSide X).NT (routeDeco X p)) 𝔭 v b →
      ElimInputsOKL (routeTL X) hreaders code hr act inProgram outP (routeEx X) 𝒲 letterCup couponOutL 𝒦 tabF
        (routeTable X (routeTyping X)).transportLabel 𝓡 (AdmShift 𝓡 𝒜 b) 𝓦 iv U 𝒱 𝒞 (𝔩 v.2) (𝒩 v) (𝒩𝓘 v)) →
    (routeTL X).FlowInputsL hreaders code act inProgram outP (routeEx X) 𝒲 letterCup couponOutL 𝒦 tabF
      (routeTable X (routeTyping X)).transportLabel
      (fun j => U (nodeOL 𝓡 outP iv 1 𝐥𝐟𝐑 𝐟𝐫𝐑 (inputsW (routeEx X) (routeTableSide X).NT (routeTable X (routeTyping X))
        (routeDeco X p) (routeTable X (routeTyping X)).transportLabel (respellState p)) j)) 1 (𝒞𝓡) y
      (oracleTurns hr (decoAlg (typedDecoProgram (routeTL X) lo tl 𝒫)
          (tdReading D₀ loT untyped hcount (fun h => (pv h).left) 𝒫 act κ))
        (tdOracleL (routeTL X) lo hreaders 𝒫 (tableOracle 𝐓𝐦𝐑 (fun m => (𝐩𝐯𝐎 m).left))
          (slotLiftsC (routeTL X) (routeEx X) 𝒲 wp outP 1 (𝒞𝓡)))
        (𝒞𝓡) 0) 0 []) ∧
    ∀ e ∈ (𝒻𝒲).2.2.2, 𝒞 1 (𝒞𝓡) y e.2.1 e.2.2 (e.1.eval 𝐥𝐟𝐑 𝐟𝐫𝐑) := by
  have hSP := routeStartPrem X hT hprobes typed hlabels hLC hshp (decoNodePorts (routeTableSide X).NT (routeDeco X p))
    (decoNodeTurns (routeTableSide X).NT (routeDeco X p) tabVOf (routeRail X))
    (decoNodeCarried (routeEx X) (routeTableSide X).NT (routeTable X (routeTyping X)) (routeDeco X p)) 𝒲 𝒲 letterCup
    letterCup hpos (𝒞𝓡) (𝒞𝓡) y t' [] (routeFamVals X)
  have hstartDual := startsReading_dual_route X 𝒲 letterCup hpos (𝒻𝓜).2 (𝒞𝓡) y [] (routeFamVals X)
  have hD₀ : (startsReading (routeEx X) 𝒲 letterCup hpos (𝒻𝓜).2 (𝒞𝓡) y [] (routeFamVals X)).lo =
      (routeEx X).letterOf := rfl
  subst hD₀s
  have hI := routeTDInputs X hτ pv _ 𝒫 st hstartDual
  have hTm : ∀ k, ((𝐓𝐦𝐑.lookup k).getD (.lit [])).map 𝐩𝐯𝐎 = nodeO 𝐥𝐟𝐑 𝐟𝐫𝐑 (𝒻𝒲) k := fun k =>
    codedTable_spec _ _ _ k
  have hlt : ∀ j, (𝐥𝐟𝐑 j).right = liftLeafTwist (routeTL X) outP (𝒞𝓡) j := fun j =>
    liftLeaf_snd (routeTL X) code outP (𝒞𝓡) y j
  subst hlo htl hloT hun hst hκ hν hpl houtP hinP hcup hwp htabV
  have hyp := routeStepHypsL X (hτ := hτ) (tl := routeTypedLetter (routeKeyData X (routeTyping X)).names (routePerm X))
    (pv := pv) (D₀ := _) (hcount := hcount) (κ := decoKappa (routeTL X) (routeEx X).letterOf 𝐬𝐭𝐑
      (fun h => (pv h).right) 𝒫) (st := 𝐬𝐭𝐑) (code := code) (wp := routeTurnCoords X p)
    (ν := routeDecoTwist X (routeTL X) hpos p) hT hprobes typed hlabels hLC hI hD₀
  have hypL := route_live_hyps_l X (hτ := hτ)
    (tl := routeTypedLetter (routeKeyData X (routeTyping X)).names (routePerm X)) (pv := pv) (D₀ := _)
    (hcount := hcount) (κ := decoKappa (routeTL X) (routeEx X).letterOf 𝐬𝐭𝐑 (fun h => (pv h).right) 𝒫)
    (st := 𝐬𝐭𝐑) (code := code) (ν := routeDecoTwist X (routeTL X) hpos p) hT hprobes typed hlabels hLC hI hD₀
  have hTyped := routeReplay_typedRefs X hT hprobes typed hlabels hLC hshp hcups hpos hτ pv _
    (labelDefault (routeEx X) (compactProg Sh (compactDecoW (respellState p) (slpChains (respellState p) S)
      (routeRecipeDatum X p).cuts))) _ _ _ hTm hlt
  exact compatZ_routeCZ (X := X) (tabVOf := _) (TL := routeTL X) (lo := _) (tl := _) (loT := _) (hτ := hτ) (pv := pv)
    (pvO := _) (D₀ := _) (untyped := _) (hcount := hcount) (κ := _) (st := _) (code := code) (hr := hr) (inProgram := _)
    (outP := _) (wp := _) (letterCup := _) (couponOutL := couponOutL) (tabC := tabC) (tabF := tabF) (ν := _)
    (pl := _) hT hprobes typed hlabels hLC O.hshapes O.hcapR O.hTin O.couponLettersL hpos rfl O.htabs
    (RouteCoupons.routeSm (routeKeyData X (routeTyping X))) (fun _ _ _ _ _ _ => True)
    (routeFam_hsideH X _ _ _ hτ pv _ _ hcount _ hT hprobes typed hlabels hLC hshp hcups hpos hS Sh)
    (routeOwner_flowS X (routeTL X) _ _ hτ pv _ _ hcount _ code hr _ _ _ _ couponOutL tabC tabF _ hT hprobes typed
      hlabels hLC hshp hcups hpos _ (routeTL_mate X) (routeTL_dual X) (routeTL_rail X) (fun s b => routeTL_strand X s b)
      (fun M hM => routeLifted_σ_bankLetter X (routeTyping X) _ _ hM false) hI (fun _ => rfl) (fun _ => rfl)
      hyp.letters (fun _ h => h) hact1 hI.lo_tl hI.untyped_lo (fun _ => rfl)
      (dualLaw_tdMemberReading _ _ _ _ _ _ _ _ hI.dual hI.sortDual
        (tdReading_start_dual (routeTL X) _ hτ pv _ _ hcount _ _
          (fun lab a b h => startsReading_start_congr _ _ _ hpos _ _ _ _ _ lab h) hI.sortDual))
      (stepDual_tdMemberReading _ _ _ _ _ _ _ _ (routeTL_mate X))
      (tdWordReader_lit _ _ _ _ hτ pv _ _ hcount _ _ _ _ _ _)
      (tdWordReader_cup _ _ _ _ hτ pv _ _ hcount _ _ _ _ _ _) (tdWordReader_cap _ _ _ _ hτ pv _ _ hcount _ _ _ _ _ _)
      O.couponLettersL (fun _ _ _ _ _ _ => True) (routeOwners_ok X _ hT hprobes typed hlabels hLC) O.hcapR
      (routeNodes_permsL X (routeTL X) hT hprobes typed hlabels hLC (fun _ => rfl) (fun _ => rfl)
        (fun v hv l hl => by
          obtain ⟨h1, k, hk, -, ho, -⟩ := routeDeco_couponNodes X hT hprobes typed v hv l hl
          exact ⟨h1, k, hk, ho⟩)
        (fun v hv r hr => leavesUntwisted_recipeC (routeTL X) (routeEx X) (routeDecoWords X p) (routeTableSide X).NT
          ((routeDeco X p).raOf (respellState p)) ((routeDeco X p).cutsAt (respellState p)) (routeTL_mate X) r
          (routeOwner_tablesUntwisted X hT typed (routeTL X) (routeTL_mate X)
            (fun M hM => routeLifted_σ_bankLetter X (routeTyping X) _ _ hM false) (fun s b => routeTL_strand X s b)
            hv hr)))
      (routeFam_hsideH X _ _ _ hτ pv _ _ hcount _ hT hprobes typed hlabels hLC hshp hcups hpos hS Sh)
      (routeOwner_decoderSummed X hT typed) O.own.htabFlow (routeRecipe_readsUnsummed X hT hprobes typed hshp))
    hyp hypL (routeCapsRead_ports X hT hprobes) _ _ _ hTyped
    (routeCupCapFollows X hT hprobes typed hlabels hLC hpos (routeTL X) _) y t' hSP ht' hshp hcups
    (labelDefault (routeEx X) (compactProg Sh (compactDecoW (respellState p) (slpChains (respellState p) S)
      (routeRecipeDatum X p).cuts)))
    (routeTL_mate X) (routeTL_dual X) (routeTL_rail X) (fun s b => routeTL_strand X s b)
    (fun M hM => routeLifted_σ_bankLetter X (routeTyping X) _ _ hM false) rfl rfl rfl rfl (fun _ => rfl)
    (fun _ => rfl) hI rfl rfl rfl rfl rfl rfl hylen hydec hc'

end Data

end Route

end SymPlGH.Record.Direct
