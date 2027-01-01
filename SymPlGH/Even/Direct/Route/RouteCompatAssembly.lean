module

public import SymPlGH.Even.Direct.Route.RouteStartEntries
public import SymPlGH.Even.Direct.Route.RouteCouponFlowSeg
public import SymPlGH.Even.Direct.Route.RouteAgreeL
public import SymPlGH.Even.Direct.Route.RouteOwnerAtoms
public import SymPlGH.Even.Direct.Route.RouteNodesNodup
public import SymPlGH.Even.Direct.Route.RoutePermsL
public import SymPlGH.Even.Direct.Lifted.LiftedLeafData
public import SymPlGH.Even.Direct.Route.RouteCompatPorts
public import SymPlGH.Even.Direct.Elim.ElimOwnerUntw
public import SymPlGH.Util.WithoutInfoTrees
public import SymPlGH.Even.Direct.Route.Notation
public import SymPlGH.Even.Direct.Lifted.Notation

/-!
# The strands of the compiled state of the route are compatible at the typed datum

Lemmas 14.34 and 14.36, read at the typed datum at the lifts (Lemma 14.24).

At the route, `compatZ_routeS` holds with its premises on the nodes, the caps, the coded table and the leaves at the
lifts discharged (`compatZ_routeCZ`): the ports of the nodes are distinct (`stateNodesW_ports_nodup`), the permutations
of their words compose (`routeNodes_permsL`), the segments of the ports are typed (`routePorts_typed`), the coupon nodes
read the slots of their rows at their lifts (`routeCoupon_flow`, `routeCoupon_unsummed`), the owners are typed by
segments with the counts of their atoms (`routeOwners_ok`), the paired runs agree and the read entries hold at the caps
(`agreeLiveL_route`), the coded table is the oracle of the compiled state (`codedTable_spec`), and the leaves at the
lifts with the frames at the twists of the route are admissible and read the tuple (`admTD_tdLeaf`, `varReadsL_tdLeaf`).
The data are those of the route: the tables `routeTabVOf`, the start readers `routeStart`, the twists of the frames
`routeDecoTwist`, the lifts of the ports, the rail letters `routeSm` as the summed letters, the trivial table relation,
the coded table and its values.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted
  FieldReaderCycle SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record.EvenProg
open PlanarCounting.Statement (ExactFieldPresentation)


section RouteNodes

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  {RT : RecordDatum (routeLetters X).K} {H : Type} [Group H] [Fintype H]
  (tabVOf : MacroState → MacroVertex → ℕ → ℕ → ℕ → List AccTerm → List AccTerm →
    Option (DecoSel (routeRd X) AccTerm))
  (TL : LiftedLetters RT (routeRd X).letters H) (lo : Letter → Fin (routeRd X).letters) (tl : Letter → H → Letter)
  (loT : Letter → Fin RT.letters) {A : H → Matrix RT.Reg RT.Reg (routeLetters X).K.K}
  {act : H → RT.Perms → RT.Perms}
  {hreaders : ∀ l a, RT.readerCount (TL.lo l a) = (routeRd X).readerCount a}
  {τ : H → Equiv.Perm (Σ s, Fin (RT.slots s))} (hτ : SlotTwist TL A act (routeRd X).readerCount hreaders τ)
  (pv pvO : ℕ → RT.Perms ⋊[actHom hτ.act hτ.mul] H) (D₀ : DecoReading (routeRd X))
  (untyped : Fin RT.letters → Fin (routeRd X).letters)
  (hcount : ∀ a, (routeRd X).readerCount (untyped a) = RT.readerCount a)
  (κ : ℕ → H) (st : ℕ × ℕ → H × Fin (routeRd X).letters)
  {d : ℕ} (code : RT.Perms ↪ Fin d) (hr : ∀ a, RT.readerCount a ≤ d) (inProgram outP : CExpr (routeRd X).signature → H)
  (wp : CExpr (routeRd X).signature → List ℕ)
  (letterCup : ∀ a : Letter, OExpr (routeRd X).signature [] [(routeEx X).letterOf a,
    (routeEx X).letterOf (dualLetter a)])
  (couponOutL : H → Fin (routeRd X).signature.coupons → RT.Perms → TSel (routeRd X).readerCount →
    TSel (routeRd X).readerCount)
  (tabC : ℕ → (ℕ × Bool) → (ℕ × Bool) → H → List (Fin d) → TSel (routeRd X).readerCount → Prop)
  (tabF : ℕ → (ℕ × Bool) → (ℕ × Bool) → H → List (Fin d) → TSel (routeRd X).readerCount →
    TSel (routeRd X).readerCount)
  (Ds : DecoReading (routeRd X)) (ν : ℕ → H) (pl : H → ℕ × Bool → H)
variable [RT.PrincipalReaders]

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
open scoped Notation.𝓡
without_info_trees
open scoped Notation.𝓦_lifted
without_info_trees
open scoped Notation.𝒜
without_info_trees
open scoped Notation.𝒱
without_info_trees
open scoped Notation.𝒞_lifted
without_info_trees
open scoped Notation.𝒸𝓁
without_info_trees
open scoped Notation.𝔑
without_info_trees
open scoped Notation.𝒩
without_info_trees
open scoped Notation.𝒮𝒩
without_info_trees
open scoped Notation.𝔩

without_info_trees
open scoped Notation.𝒞𝓡
without_info_trees
open scoped Notation.𝒻𝒲
without_info_trees
open scoped Notation.𝒩𝓘
without_info_trees
open scoped Notation.𝒻𝒲𝓘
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

include D₀ in

/-- **The strands of the compiled state of the route are compatible at the typed datum, from the carried positions**:
as `compatZ_routeCZ`, from `compatZ_routeS_ofCarried`, at the leaves at the lifts and the frames at the twists of the
route at which the carried positions of the compiled state hold (`hC`). -/
theorem compatZ_routeCZ_ofCarried {p : MacroState} (hT : TerminalState (routeTable X (routeTyping X)) p)
    (hprobes : ∀ q ∈ p.probes, q.Within p.1.1.length)
    (typed : p.RouteTyped (routeTable X (routeTyping X)) (routeTyping X))
    (hlabels : OwnerLabels (routeTableSide X).NT.listOne (letterSrcAt (routeTable X (routeTyping X)).transportLabel
      (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) p)
    (hLC : LabelComponents (routeTable X (routeTyping X)) (routeTableSide X).NT.listOne
      (letterSrcAt (routeTable X (routeTyping X)).transportLabel
        (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) p)
    (hcapR : ∀ v ∈ (respellState p).1.2.2, ∀ r, v.1 = .inr r →
      RecipeCapsRead ((routeDeco X p).words (respellState p)) ((routeDeco X p).raOf (respellState p)) (routeRail X)
        (routeEx X) letterCup r)
    (couponLettersL : ∀ (ρ : H) k (g : RT.Perms) (tu : TSel (routeRd X).readerCount),
      tu.letters = (routeRd X).signature.input k → (couponOutL ρ k g tu).letters = (routeRd X).signature.output k)
    (hpos : ∀ a, 0 < (routeRd X).readerCount a)
    (hlo : lo = (routeEx X).letterOf)
    (htabs : ∀ v ∈ (𝔭).1.2.2, ∀ recipe, v.1 = .inr recipe →
      LiftedLetters.TablesOKL (routeEx X) 𝒲 letterCup tabC tabF 𝒪 𝒮 (ℭ recipe))
    (sm : Fin (routeRd X).letters → Bool)
    (TableOK : ℕ → ℕ → ℕ → List AccTerm → List AccTerm → Option (DecoSel (routeRd X) AccTerm) → Prop)
    (hsideH : ∀ b : ℕ, ∀ v ∈ (𝔭).1.2.2, NodeBase (decoNodePorts (routeTableSide X).NT (routeDeco X p)) 𝔭 v b → ∀
      recipe, v.1 = .inr recipe → ∀ (leaf fr : ℕ → (𝓡).M),
      AdmShift 𝓡 𝒜 b (𝔩 v.2) (𝔑 v).1 leaf fr →
      SidesTypedH TL lo st (fun h => (pv h).right) 𝒫 (routeEx X) 𝓷𝓽 𝒲 𝓡𝓐 𝓒 𝓢 (𝒸𝓌 v) (𝒸𝓋 v)
        (fun m => m.eval (fun i => (leaf i).right) (fun j => (fr j).right)) (𝔩 v.2) recipe 0 0 [])
    (hownerS : ∀ b : ℕ, ∀ v ∈ (𝔭).1.2.2, NodeBase (decoNodePorts (routeTableSide X).NT (routeDeco X p)) 𝔭 v b → ∀
      recipe, v.1 = .inr recipe →
      (∀ (ρ : H) (leaf fr : ℕ → (𝓡).M), ρ = 𝔩 v.2 → (AdmShift 𝓡 𝒜 b) ρ (𝔑 v).1 leaf fr →
        OracleFitsL outP (turnCoords (routeEx X) letterCup 𝒲) (SelAlg.explicit RT) (nodeOL 𝓡 outP 𝓦 ρ leaf fr (𝔑 v))
          (TurnLettersL TL inProgram outP (routeEx X) 𝒲 letterCup) ρ (𝔑 v).1 0) ∧
      (∀ a ∈ sideLetters (routeEx X) 𝒲 (tgtPorts (𝓡𝓐) recipe), sm a = false) ∧
      (∀ (ρ : H) (leaf fr : ℕ → (𝓡).M) (y : List (Fin d)), ρ = 𝔩 v.2 → (AdmShift 𝓡 𝒜 b) ρ (𝔑 v).1 leaf fr →
        𝒱 ρ leaf (𝔑 v).1 y →
        (∀ e ∈ 𝒫ℛ v recipe ++ ℛ𝒟 v, 𝒞 ρ (𝔑 v).1 y e.2.1 e.2.2 (e.1.eval leaf fr)) →
        RecipeFlowsFL TL hreaders code hr act inProgram outP (routeEx X) 𝒲 letterCup couponOutL 𝒦 tabC tabF sm
            ((routeCutPairs X letterCup p v).map Prod.snd) 𝓷𝓽
            (𝓡𝓐) (𝓒) (𝓢) ((𝒸𝓌 v)) ((𝒸𝓋 v)) 𝓡 𝒫 (addrLiftR outP) (AccTerm.eval leaf fr) y
            (nodeOL 𝓡 outP 𝓦 ρ leaf fr (𝔑 v)) ρ recipe 0 0 0 [] ∧
          nVars (recipeC 𝓷𝓽 𝒲 (𝓡𝓐) (𝓒) recipe) ≤ y.length ∧
          sideLetters (routeEx X) 𝒲 (srcPorts (𝓡𝓐) recipe) = [] ∧
          sideDenL 𝓡 𝒫 outP (addrLiftR outP) (𝓢) ρ (srcPorts (𝓡𝓐) recipe) [] (AccTerm.eval leaf fr) = [] ∧
          sideDenL 𝓡 𝒫 outP (addrLiftR outP) (𝓢) ρ (tgtPorts (𝓡𝓐) recipe)
              (memOut 𝓷𝓽 𝒲 (𝓡𝓐) (𝓒) (𝓢) ((𝒸𝓌 v)) ((𝒸𝓋 v)) recipe 0 0 [])
              (AccTerm.eval leaf fr) =
            rowDenL 𝓡 𝒫 outP (𝓐) pl (fun e => segPairs (𝓢 (𝓐 e))) ρ v.2 (𝔑 v).2.1
              (AccTerm.eval leaf fr) ∧
          ∃ Y : StrandStart × (ℕ × ℕ × ℕ) → List (Fin d),
            (∀ st ∈ 𝑠, readPort 𝑒 st ∈ v.2 →
              (Y st).length =
                nVars (readLayer (S := (routeRd X).signature) 𝓔₀ (𝓐) (readPort 𝑒 st)
                  (readPieceOf 𝓁 𝑒 st) v.2) ∧
              ReadsAtL 𝒲 sm (readLayer (S := (routeRd X).signature) 𝓔₀ (𝓐) (readPort 𝑒 st)
                  (readPieceOf 𝓁 𝑒 st) v.2)
                (Y st) (sideLetters (routeEx X) 𝒲 (tgtPorts (𝓡𝓐) recipe))
                (rowDenL 𝓡 𝒫 outP (𝓐) pl (fun e => segPairs (𝓢 (𝓐 e))) ρ v.2 (𝔑 v).2.1
                  (AccTerm.eval leaf fr))) ∧
            y = y.take (nVars (recipeC 𝓷𝓽 𝒲 (𝓡𝓐) (𝓒) recipe)) ++
              (𝑠.filter fun st => decide (readPort 𝑒 st ∈ v.2)).flatMap Y))
    (hyp : StepHypsL TL code act inProgram outP (routeEx X) 𝒲 𝒫 𝓡 𝒜 𝓦 pl ((routeDeco X p).segsOf 𝔭) 𝓔₀
      𝓐 𝒸𝓁 𝒱 𝒞)
    (capN : CapsRead (routeEx X) 𝒲 letterCup 𝓐 ((𝔭).1.2.2.flatMap (·.2)))
    (Tm : List (ℕ × DecoSel (routeRd X) ℕ)) (leaf fr : ℕ → RT.Perms ⋊[actHom hτ.act hτ.mul] H)
    (hTyped : TypedRefsLM TL lo hτ pv pvO 𝒫 st Tm
      (slotLiftsC TL (routeEx X) 𝒲 wp outP 1 (𝒞𝓡))
      (𝒞𝓡))
    (hcc : ∀ k < nWord (𝒞𝓡),
      CupCapFollows TL lo 𝒫 (routeEx X) 𝒲 wp outP
        (keyNodeL outP 1 (𝒞𝓡) k).1
        (keyNodeL outP 1 (𝒞𝓡) k).2 ((Tm.lookup k).getD (.lit [])))
    (y : List (Fin d))
    (hC : ∀ e ∈ (𝒻𝒲).2.2.2, 𝒞 1 (𝒞𝓡) y e.2.1 e.2.2 (e.1.eval leaf fr))
    (hshp : routeShapes X p) (hcups : CupsOffAt (routeRail X) p) (a₀ : ℕ × ℕ → Fin (routeRd X).letters)
    (hmate : ∀ x : Letter, TL.σ ((routeEx X).letterOf (dualLetter x)) = (TL.σ ((routeEx X).letterOf x))⁻¹)
    (hdual : ∀ x : Letter,
      RT.letterSort (TL.lo (TL.σ ((routeEx X).letterOf x)) ((routeEx X).letterOf (dualLetter x))) =
        RT.letterSort (TL.lo 1 ((routeEx X).letterOf x)))
    (hσ : ∀ j : Fin (routeRd X).letters, RouteCoupons.IsRail (κ := routeKeyData X (routeTyping X)) j → TL.σ j = 1)
    (hstrand : ∀ s b, TL.σ ((routeEx X).letterOf ((routeTable X (routeTyping X)).L.strand s, b)) = 1)
    (hcur : ∀ M, (routeTyping X).cur M → TL.σ ((routeEx X).letterOf (M, false)) = 1)
    (hTV : tabVOf = routeTabVOf hpos (routeEx X) (routeDeco X p).progOf (routeDeco X p).addrOf
      (routeDeco X p).segsAt (routeTable X (routeTyping X)).transportLabel
      (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)
      (stripLetterVal (routeDeco X p).segsAt))
    (hst : st = routeStart TL (routeEx X) (routeDecoWords X p) (routeDecoFinal X hpos p).1.1
      (routeDecoFinal X hpos p).2 a₀)
    (hν : ν = routeDecoTwist X TL hpos p)
    (hpl : pl = fun lam q => permLift (portPermL outP ((routeDeco X p).addrOf (respellState p)) q) lam)
    (hin : ∀ c, inProgram c = wordPerm TL.σ (inLettersC (routeEx X) 𝒲 c))
    (hout : ∀ c, outP c = wordPerm TL.σ (outLettersC (routeEx X) 𝒲 c))
    (I : TDInputs TL lo tl loT hτ pv D₀ untyped ((routeDeco X p).prog (respellState p)) κ st)
    (hsm : sm = RouteCoupons.routeSm (routeKeyData X (routeTyping X)))
    (hTO : TableOK = fun _ _ _ _ _ _ => True)
    (hTmd : Tm = codedTable (𝒻𝒲).2.2.1)
    (hpvO : pvO = codedValue (𝒻𝒲).2.2.1 leaf fr)
    (hleaf : leaf = tdLeaf TL hτ code outP (𝒞𝓡) y) (hfr : fr = tdFrames TL hτ ν)
    (hylen : y.length = nVars (𝒞𝓡))
    (hydec : ∀ (j : ℕ) (k : Option (Fin (routeRd X).letters)) (t : Fin d), (CExpr.varKinds (𝒞𝓡))[j]? = some k →
      y[j]? = some t → LabelDecodesL (routeRd X).readerCount code k t) :
    TL.StrandCompatibleCL hreaders code act inProgram outP (routeEx X) 𝒲 letterCup couponOutL 𝒦 tabC tabF 1
      (𝒞𝓡) y
      (oracleTurns hr (decoAlg (typedDecoProgram TL lo tl 𝒫)
          (tdReading D₀ loT untyped hcount (fun h => (pv h).left) 𝒫 act κ))
        (tdOracleL TL lo hreaders 𝒫 (tableOracle Tm (fun m => (pvO m).left))
          (slotLiftsC TL (routeEx X) 𝒲 wp outP 1 (𝒞𝓡)))
        (𝒞𝓡) 0) [] ∧
    ∀ (iv : H → CExpr (routeRd X).signature → DecoSel (routeRd X) (𝓡).M → SelWord RT)
      (U : SelWord RT → TSel (routeRd X).readerCount),
    (∀ v ∈ (𝔭).1.2.2, ∀ b : ℕ, NodeBase (decoNodePorts (routeTableSide X).NT (routeDeco X p)) 𝔭 v b →
      ElimInputsOKL TL hreaders code hr act inProgram outP (routeEx X) 𝒲 letterCup couponOutL 𝒦 tabF
        (routeTable X (routeTyping X)).transportLabel 𝓡 (AdmShift 𝓡 𝒜 b) 𝓦 iv U 𝒱 𝒞 (𝔩 v.2) (𝒩 v) (𝒩𝓘 v)) →
    TL.FlowInputsL hreaders code act inProgram outP (routeEx X) 𝒲 letterCup couponOutL 𝒦 tabF
      (routeTable X (routeTyping X)).transportLabel
      (fun j => U (nodeOL 𝓡 outP iv 1 leaf fr (𝒻𝒲𝓘) j)) 1 (𝒞𝓡) y
      (oracleTurns hr (decoAlg (typedDecoProgram TL lo tl 𝒫)
          (tdReading D₀ loT untyped hcount (fun h => (pv h).left) 𝒫 act κ))
        (tdOracleL TL lo hreaders 𝒫 (tableOracle Tm (fun m => (pvO m).left))
          (slotLiftsC TL (routeEx X) 𝒲 wp outP 1 (𝒞𝓡)))
        (𝒞𝓡) 0) 0 [] := by
  have hT' := respellState_terminal (routeTable X (routeTyping X)) p hT hprobes
  refine compatZ_routeS_ofCarried (X := X) (tabVOf := tabVOf) (TL := TL) (lo := lo) (tl := tl) (loT := loT) (hτ := hτ)
    (pv := pv) (pvO := pvO) (D₀ := D₀) (untyped := untyped) (hcount := hcount) (κ := κ) (st := st) (code := code)
    (hr := hr) (inProgram := inProgram) (outP := outP) (wp := wp) (letterCup := letterCup) (couponOutL := couponOutL) (tabC := tabC)
    (tabF := tabF) (ν := ν) (pl := pl) hT hprobes typed hlabels hLC hcapR couponLettersL ?_ ?_ hlo htabs I sm TableOK
    hsideH ?_ ?_ hownerS hyp capN ?_ Tm leaf fr ?_ hTyped hcc y ?_ ?_ hC
  · -- the ports of the nodes are distinct
    apply stateNodesW_ports_nodup
    exact hT'
  · -- the permutations of the words of the nodes compose
    exact routeNodes_permsL X TL hT hprobes typed hlabels hLC hin hout
      (fun v hv l hl => by
        obtain ⟨h1, k, hk, -, ho, -⟩ := routeDeco_couponNodes X hT hprobes typed v hv l hl
        exact ⟨h1, k, hk, ho⟩)
      (fun v hv r hr => leavesUntwisted_recipeC TL (routeEx X) (routeDecoWords X p) (routeTableSide X).NT
        ((routeDeco X p).raOf (respellState p)) ((routeDeco X p).cutsAt (respellState p)) hmate r
        (routeOwner_tablesUntwisted X hT typed TL hmate hcur hstrand hv hr))
  · -- the coupon nodes read the slots of their rows
    subst hlo hTV hst hν hpl hsm
    exact routeCoupon_flow X TL tl loT hτ pv D₀ untyped hcount κ code hr outP couponOutL _ hT hprobes typed hlabels
      hLC hshp hcups hpos a₀ hmate hdual hσ hstrand hcur I hout hyp.letters couponLettersL
      (routeCoupon_unsummed X hT hprobes typed)
  · -- the owners are typed by segments, with the counts of their atoms
    subst hTO
    exact routeOwners_ok X tabVOf hT hprobes typed hlabels hLC
  · -- the paired runs agree at the caps
    subst hlo hTV hst hν hpl
    exact (agreeLiveL_route X TL tl loT hτ pv D₀ untyped hcount κ outP hT hprobes typed hlabels hLC hshp hcups hpos
      a₀ hmate hdual hσ hstrand hcur I hyp.dual d hout hyp.ports).1
  · -- the coded table is the oracle of the compiled state
    subst hTmd hpvO
    exact fun k => codedTable_spec _ _ _ k
  · -- the leaves at the lifts and the frames are admissible at the root
    subst hleaf hfr
    exact admTD_tdLeaf TL hτ code outP ν _ y
  · -- the leaves read the tuple
    subst hleaf
    exact varReadsL_tdLeaf TL hτ code outP _ y hylen hydec

include D₀ in

/-- **The strands of the compiled state of the route are compatible at the typed datum**
(Lemmas 14.24, 14.34 and 14.36): `compatZ_routeS` at the data of the route, its premises on the nodes, the caps, the
coded table and the leaves discharged; the inputs of the transports pass through as in `compatZ_route`. The carried
positions of the compiled state hold there as well (the last conjunct); from them the compatibility and the inputs
follow (`compatZ_routeCZ_ofCarried`). -/
theorem compatZ_routeCZ {p : MacroState} (hT : TerminalState (routeTable X (routeTyping X)) p)
    (hprobes : ∀ q ∈ p.probes, q.Within p.1.1.length)
    (typed : p.RouteTyped (routeTable X (routeTyping X)) (routeTyping X))
    (hlabels : OwnerLabels (routeTableSide X).NT.listOne (letterSrcAt (routeTable X (routeTyping X)).transportLabel
      (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) p)
    (hLC : LabelComponents (routeTable X (routeTyping X)) (routeTableSide X).NT.listOne
      (letterSrcAt (routeTable X (routeTyping X)).transportLabel
        (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) p)
    {Xf : (routeTable X (routeTyping X)).FoldedExtraction}
    (hshapes : RouteOwnerShapes (routeTable X (routeTyping X)) Xf (routeTableSide X).NT.listOne
      (routeTableSide X).NT.decoder (letterSrcAt (routeTable X (routeTyping X)).transportLabel
        (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel))
      (routeRail X) (routeTable X (routeTyping X)).transportLabel p)
    (hcapR : ∀ v ∈ (respellState p).1.2.2, ∀ r, v.1 = .inr r →
      RecipeCapsRead ((routeDeco X p).words (respellState p)) ((routeDeco X p).raOf (respellState p)) (routeRail X)
        (routeEx X) letterCup r)
    (hTin : ∀ v ∈ (respellState p).1.2.2, ∀ r, v.1 = .inr r → ∀ c ∈ recipeTriples r,
      (routeTableSide X).NT.listOne c.1 = true → ∀ j s,
      ((routeDeco X p).segsAt (respellState p) ((routeDeco X p).raOf (respellState p) c.2.1))[j]? = some s →
      segInFresh (routeTableSide X).NT ((routeDeco X p).segsAt (respellState p)) c.1
        ((routeDeco X p).raOf (respellState p) c.2.1) ((routeDeco X p).raOf (respellState p) c.2.2) j = true →
      s.2.2.1 = false → ∀ leaf fr : ℕ → (routeRd X).Perms,
        ((routeDeco X p).memOf (respellState p) v s).eval leaf fr = 1)
    (couponLettersL : ∀ (ρ : H) k (g : RT.Perms) (tu : TSel (routeRd X).readerCount),
      tu.letters = (routeRd X).signature.input k → (couponOutL ρ k g tu).letters = (routeRd X).signature.output k)
    (hpos : ∀ a, 0 < (routeRd X).readerCount a)
    (hlo : lo = (routeEx X).letterOf)
    (htabs : ∀ v ∈ (𝔭).1.2.2, ∀ recipe, v.1 = .inr recipe →
      LiftedLetters.TablesOKL (routeEx X) 𝒲 letterCup tabC tabF 𝒪 𝒮 (ℭ recipe))
    (sm : Fin (routeRd X).letters → Bool)
    (TableOK : ℕ → ℕ → ℕ → List AccTerm → List AccTerm → Option (DecoSel (routeRd X) AccTerm) → Prop)
    (hsideH : ∀ b : ℕ, ∀ v ∈ (𝔭).1.2.2, NodeBase (decoNodePorts (routeTableSide X).NT (routeDeco X p)) 𝔭 v b → ∀
      recipe, v.1 = .inr recipe → ∀ (leaf fr : ℕ → (𝓡).M),
      AdmShift 𝓡 𝒜 b (𝔩 v.2) (𝔑 v).1 leaf fr →
      SidesTypedH TL lo st (fun h => (pv h).right) 𝒫 (routeEx X) 𝓷𝓽 𝒲 𝓡𝓐 𝓒 𝓢 (𝒸𝓌 v) (𝒸𝓋 v)
        (fun m => m.eval (fun i => (leaf i).right) (fun j => (fr j).right)) (𝔩 v.2) recipe 0 0 [])
    (hownerS : ∀ b : ℕ, ∀ v ∈ (𝔭).1.2.2, NodeBase (decoNodePorts (routeTableSide X).NT (routeDeco X p)) 𝔭 v b → ∀
      recipe, v.1 = .inr recipe →
      (∀ (ρ : H) (leaf fr : ℕ → (𝓡).M), ρ = 𝔩 v.2 → (AdmShift 𝓡 𝒜 b) ρ (𝔑 v).1 leaf fr →
        OracleFitsL outP (turnCoords (routeEx X) letterCup 𝒲) (SelAlg.explicit RT) (nodeOL 𝓡 outP 𝓦 ρ leaf fr (𝔑 v))
          (TurnLettersL TL inProgram outP (routeEx X) 𝒲 letterCup) ρ (𝔑 v).1 0) ∧
      (∀ a ∈ sideLetters (routeEx X) 𝒲 (tgtPorts (𝓡𝓐) recipe), sm a = false) ∧
      (∀ (ρ : H) (leaf fr : ℕ → (𝓡).M) (y : List (Fin d)), ρ = 𝔩 v.2 → (AdmShift 𝓡 𝒜 b) ρ (𝔑 v).1 leaf fr →
        𝒱 ρ leaf (𝔑 v).1 y →
        (∀ e ∈ 𝒫ℛ v recipe ++ ℛ𝒟 v, 𝒞 ρ (𝔑 v).1 y e.2.1 e.2.2 (e.1.eval leaf fr)) →
        RecipeFlowsFL TL hreaders code hr act inProgram outP (routeEx X) 𝒲 letterCup couponOutL 𝒦 tabC tabF sm
            ((routeCutPairs X letterCup p v).map Prod.snd) 𝓷𝓽
            (𝓡𝓐) (𝓒) (𝓢) ((𝒸𝓌 v)) ((𝒸𝓋 v)) 𝓡 𝒫 (addrLiftR outP) (AccTerm.eval leaf fr) y
            (nodeOL 𝓡 outP 𝓦 ρ leaf fr (𝔑 v)) ρ recipe 0 0 0 [] ∧
          nVars (recipeC 𝓷𝓽 𝒲 (𝓡𝓐) (𝓒) recipe) ≤ y.length ∧
          sideLetters (routeEx X) 𝒲 (srcPorts (𝓡𝓐) recipe) = [] ∧
          sideDenL 𝓡 𝒫 outP (addrLiftR outP) (𝓢) ρ (srcPorts (𝓡𝓐) recipe) [] (AccTerm.eval leaf fr) = [] ∧
          sideDenL 𝓡 𝒫 outP (addrLiftR outP) (𝓢) ρ (tgtPorts (𝓡𝓐) recipe)
              (memOut 𝓷𝓽 𝒲 (𝓡𝓐) (𝓒) (𝓢) ((𝒸𝓌 v)) ((𝒸𝓋 v)) recipe 0 0 [])
              (AccTerm.eval leaf fr) =
            rowDenL 𝓡 𝒫 outP (𝓐) pl (fun e => segPairs (𝓢 (𝓐 e))) ρ v.2 (𝔑 v).2.1
              (AccTerm.eval leaf fr) ∧
          ∃ Y : StrandStart × (ℕ × ℕ × ℕ) → List (Fin d),
            (∀ st ∈ 𝑠, readPort 𝑒 st ∈ v.2 →
              (Y st).length =
                nVars (readLayer (S := (routeRd X).signature) 𝓔₀ (𝓐) (readPort 𝑒 st)
                  (readPieceOf 𝓁 𝑒 st) v.2) ∧
              ReadsAtL 𝒲 sm (readLayer (S := (routeRd X).signature) 𝓔₀ (𝓐) (readPort 𝑒 st)
                  (readPieceOf 𝓁 𝑒 st) v.2)
                (Y st) (sideLetters (routeEx X) 𝒲 (tgtPorts (𝓡𝓐) recipe))
                (rowDenL 𝓡 𝒫 outP (𝓐) pl (fun e => segPairs (𝓢 (𝓐 e))) ρ v.2 (𝔑 v).2.1
                  (AccTerm.eval leaf fr))) ∧
            y = y.take (nVars (recipeC 𝓷𝓽 𝒲 (𝓡𝓐) (𝓒) recipe)) ++
              (𝑠.filter fun st => decide (readPort 𝑒 st ∈ v.2)).flatMap Y))
    (hyp : StepHypsL TL code act inProgram outP (routeEx X) 𝒲 𝒫 𝓡 𝒜 𝓦 pl ((routeDeco X p).segsOf 𝔭) 𝓔₀
      𝓐 𝒸𝓁 𝒱 𝒞)
    (hypL : LiveHypsL TL code act inProgram outP (routeEx X) 𝒲 𝒫 𝓡 𝒜 pl ((routeDeco X p).segsOf 𝔭) 𝓔₀ 𝓐
      ((routeDeco X p).entOf 𝔭) ((routeDeco X p).rrOf 𝔭) 𝒱 𝒞)
    (capN : CapsRead (routeEx X) 𝒲 letterCup 𝓐 ((𝔭).1.2.2.flatMap (·.2)))
    (Tm : List (ℕ × DecoSel (routeRd X) ℕ)) (leaf fr : ℕ → RT.Perms ⋊[actHom hτ.act hτ.mul] H)
    (hTyped : TypedRefsLM TL lo hτ pv pvO 𝒫 st Tm
      (slotLiftsC TL (routeEx X) 𝒲 wp outP 1 (𝒞𝓡))
      (𝒞𝓡))
    (hcc : ∀ k < nWord (𝒞𝓡),
      CupCapFollows TL lo 𝒫 (routeEx X) 𝒲 wp outP
        (keyNodeL outP 1 (𝒞𝓡) k).1
        (keyNodeL outP 1 (𝒞𝓡) k).2 ((Tm.lookup k).getD (.lit [])))
    (y t' : List (Fin d))
    (hS : StartPrem (routeEx X) 𝒲 letterCup D₀
      (𝒻𝓜).2
      (𝒞𝓡) y t')
    (ht' : t'.length = nTurns (routeEx X) 𝒲 letterCup (𝒞𝓡))
    (hshp : routeShapes X p) (hcups : CupsOffAt (routeRail X) p) (a₀ : ℕ × ℕ → Fin (routeRd X).letters)
    (hmate : ∀ x : Letter, TL.σ ((routeEx X).letterOf (dualLetter x)) = (TL.σ ((routeEx X).letterOf x))⁻¹)
    (hdual : ∀ x : Letter,
      RT.letterSort (TL.lo (TL.σ ((routeEx X).letterOf x)) ((routeEx X).letterOf (dualLetter x))) =
        RT.letterSort (TL.lo 1 ((routeEx X).letterOf x)))
    (hσ : ∀ j : Fin (routeRd X).letters, RouteCoupons.IsRail (κ := routeKeyData X (routeTyping X)) j → TL.σ j = 1)
    (hstrand : ∀ s b, TL.σ ((routeEx X).letterOf ((routeTable X (routeTyping X)).L.strand s, b)) = 1)
    (hcur : ∀ M, (routeTyping X).cur M → TL.σ ((routeEx X).letterOf (M, false)) = 1)
    (hTV : tabVOf = routeTabVOf hpos (routeEx X) (routeDeco X p).progOf (routeDeco X p).addrOf
      (routeDeco X p).segsAt (routeTable X (routeTyping X)).transportLabel
      (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)
      (stripLetterVal (routeDeco X p).segsAt))
    (hst : st = routeStart TL (routeEx X) (routeDecoWords X p) (routeDecoFinal X hpos p).1.1
      (routeDecoFinal X hpos p).2 a₀)
    (hν : ν = routeDecoTwist X TL hpos p)
    (hpl : pl = fun lam q => permLift (portPermL outP ((routeDeco X p).addrOf (respellState p)) q) lam)
    (hin : ∀ c, inProgram c = wordPerm TL.σ (inLettersC (routeEx X) 𝒲 c))
    (hout : ∀ c, outP c = wordPerm TL.σ (outLettersC (routeEx X) 𝒲 c))
    (I : TDInputs TL lo tl loT hτ pv D₀ untyped ((routeDeco X p).prog (respellState p)) κ st)
    (hsm : sm = RouteCoupons.routeSm (routeKeyData X (routeTyping X)))
    (hTO : TableOK = fun _ _ _ _ _ _ => True)
    (hTmd : Tm = codedTable (𝒻𝒲).2.2.1)
    (hpvO : pvO = codedValue (𝒻𝒲).2.2.1 leaf fr)
    (hleaf : leaf = tdLeaf TL hτ code outP (𝒞𝓡) y) (hfr : fr = tdFrames TL hτ ν)
    (hylen : y.length = nVars (𝒞𝓡))
    (hydec : ∀ (j : ℕ) (k : Option (Fin (routeRd X).letters)) (t : Fin d), (CExpr.varKinds (𝒞𝓡))[j]? = some k →
      y[j]? = some t → LabelDecodesL (routeRd X).readerCount code k t)
    (hc' : TL.StrandCompatibleCL hreaders code act inProgram outP (routeEx X) 𝒲 letterCup couponOutL 𝒦 tabC tabF 1
      (𝒞𝓡) y t' []) :
    TL.StrandCompatibleCL hreaders code act inProgram outP (routeEx X) 𝒲 letterCup couponOutL 𝒦 tabC tabF 1
      (𝒞𝓡) y
      (oracleTurns hr (decoAlg (typedDecoProgram TL lo tl 𝒫)
          (tdReading D₀ loT untyped hcount (fun h => (pv h).left) 𝒫 act κ))
        (tdOracleL TL lo hreaders 𝒫 (tableOracle Tm (fun m => (pvO m).left))
          (slotLiftsC TL (routeEx X) 𝒲 wp outP 1 (𝒞𝓡)))
        (𝒞𝓡) 0) [] ∧
    (∀ (iv : H → CExpr (routeRd X).signature → DecoSel (routeRd X) (𝓡).M → SelWord RT)
      (U : SelWord RT → TSel (routeRd X).readerCount),
    (∀ v ∈ (𝔭).1.2.2, ∀ b : ℕ, NodeBase (decoNodePorts (routeTableSide X).NT (routeDeco X p)) 𝔭 v b →
      ElimInputsOKL TL hreaders code hr act inProgram outP (routeEx X) 𝒲 letterCup couponOutL 𝒦 tabF
        (routeTable X (routeTyping X)).transportLabel 𝓡 (AdmShift 𝓡 𝒜 b) 𝓦 iv U 𝒱 𝒞 (𝔩 v.2) (𝒩 v) (𝒩𝓘 v)) →
    TL.FlowInputsL hreaders code act inProgram outP (routeEx X) 𝒲 letterCup couponOutL 𝒦 tabF
      (routeTable X (routeTyping X)).transportLabel
      (fun j => U (nodeOL 𝓡 outP iv 1 leaf fr (𝒻𝒲𝓘) j)) 1 (𝒞𝓡) y
      (oracleTurns hr (decoAlg (typedDecoProgram TL lo tl 𝒫)
          (tdReading D₀ loT untyped hcount (fun h => (pv h).left) 𝒫 act κ))
        (tdOracleL TL lo hreaders 𝒫 (tableOracle Tm (fun m => (pvO m).left))
          (slotLiftsC TL (routeEx X) 𝒲 wp outP 1 (𝒞𝓡)))
        (𝒞𝓡) 0) 0 []) ∧
    ∀ e ∈ (𝒻𝒲).2.2.2, 𝒞 1 (𝒞𝓡) y e.2.1 e.2.2 (e.1.eval leaf fr) := by
  have hT' := respellState_terminal (routeTable X (routeTyping X)) p hT hprobes
  refine compatZ_routeS (X := X) (tabVOf := tabVOf) (TL := TL) (lo := lo) (tl := tl) (loT := loT) (hτ := hτ) (pv := pv)
    (pvO := pvO) (D₀ := D₀) (untyped := untyped) (hcount := hcount) (κ := κ) (st := st) (code := code) (hr := hr)
    (inProgram := inProgram) (outP := outP) (wp := wp) (letterCup := letterCup) (couponOutL := couponOutL) (tabC := tabC)
    (tabF := tabF) (ν := ν) (pl := pl) hT hprobes typed hlabels hLC hshapes hcapR hTin couponLettersL ?_ ?_ hpos hlo
    ?_ htabs I sm TableOK hsideH ?_ ?_ hownerS hyp hypL capN ?_ ?_ Tm leaf fr ?_ hTyped hcc y t' ?_ ?_ hS ht' hc'
  · -- the ports of the nodes are distinct
    apply stateNodesW_ports_nodup
    exact hT'
  · -- the permutations of the words of the nodes compose
    exact routeNodes_permsL X TL hT hprobes typed hlabels hLC hin hout
      (fun v hv l hl => by
        obtain ⟨h1, k, hk, -, ho, -⟩ := routeDeco_couponNodes X hT hprobes typed v hv l hl
        exact ⟨h1, k, hk, ho⟩)
      (fun v hv r hr => leavesUntwisted_recipeC TL (routeEx X) (routeDecoWords X p) (routeTableSide X).NT
        ((routeDeco X p).raOf (respellState p)) ((routeDeco X p).cutsAt (respellState p)) hmate r
        (routeOwner_tablesUntwisted X hT typed TL hmate hcur hstrand hv hr))
  · -- the segments of the ports are typed
    subst hlo hst
    exact routePorts_typed X hT hprobes typed hlabels hLC hshp hpos TL (routeTurnCoords X p) (fun h => (pv h).right)
      a₀ hmate hdual (routeDeco_slotsAt X hT hprobes TL)
      (routeTypingMarks_fst_nodup X hT hprobes typed hlabels hLC hshp _ _ _)
      (elimInv_routeOwners X hT hprobes typed hlabels hLC hshp hcups hpos TL _ (fun h => (pv h).right) hmate hdual
        hσ hstrand hcur)
  · -- the coupon nodes read the slots of their rows
    subst hlo hTV hst hν hpl hsm
    exact routeCoupon_flow X TL tl loT hτ pv D₀ untyped hcount κ code hr outP couponOutL _ hT hprobes typed hlabels
      hLC hshp hcups hpos a₀ hmate hdual hσ hstrand hcur I hout hyp.letters couponLettersL
      (routeCoupon_unsummed X hT hprobes typed)
  · -- the owners are typed by segments, with the counts of their atoms
    subst hTO
    exact routeOwners_ok X tabVOf hT hprobes typed hlabels hLC
  · -- the paired runs agree at the caps
    subst hlo hTV hst hν hpl
    exact (agreeLiveL_route X TL tl loT hτ pv D₀ untyped hcount κ outP hT hprobes typed hlabels hLC hshp hcups hpos
      a₀ hmate hdual hσ hstrand hcur I hyp.dual d hout hyp.ports).1
  · -- the read entries hold at the caps
    subst hlo hTV hst hν hpl
    exact (agreeLiveL_route X TL tl loT hτ pv D₀ untyped hcount κ outP hT hprobes typed hlabels hLC hshp hcups hpos
      a₀ hmate hdual hσ hstrand hcur I hyp.dual d hout hyp.ports).2
  · -- the coded table is the oracle of the compiled state
    subst hTmd hpvO
    exact fun k => codedTable_spec _ _ _ k
  · -- the leaves at the lifts and the frames are admissible at the root
    subst hleaf hfr
    exact admTD_tdLeaf TL hτ code outP ν _ y
  · -- the leaves read the tuple
    subst hleaf
    exact varReadsL_tdLeaf TL hτ code outP _ y hylen hydec

end RouteNodes

end SymPlGH.Record.Direct
