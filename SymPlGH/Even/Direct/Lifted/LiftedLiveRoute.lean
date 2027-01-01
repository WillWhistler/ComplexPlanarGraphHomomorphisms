module

public import SymPlGH.Even.Direct.Lifted.LiftedLiveRouteFacts
public import SymPlGH.Even.Direct.Route.RouteNodeLetters
public import SymPlGH.Even.Direct.Route.RouteMarksKinds
public import SymPlGH.Even.Direct.Lifted.Notation
public import SymPlGH.Even.Direct.Route.Notation

/-!
# The live vertices of the route at the typed datum

Lemma 14.34, read at the typed datum (Lemmas 14.34 and 14.37). At the respelled terminal state of
the route, in the decorated replay of the route, a coupon vertex is an
occurrence of empty input on the word of its row (`routeDeco_couponNodes`), the empty word sits past the program
(`portWordAt_empty`), and the start pieces cut the words of their ribbons (`routeDeco_readCuts`), so it is live at the
typed datum (`routeLive_couponTD`). An owner has its recipe typed by segments from the empty source and its cuts linked
to their returns (`ownerLiveFacts_route`), so it is live there (`routeLive_ownerTD`). Together, every vertex is live at
its lift in the elimination (`routeLive_vertices`), the premise `hlive` of `compatZ_routeTD` at the route.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record SymPlGH.CopyPartition SymPlGH.Even.Record
  SymPlGH.TwoSorted FieldReaderCycle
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
  {RT : RecordDatum (routeLetters X).K} {H : Type} [Group H] [Fintype H]
  (tabVOf : MacroState → MacroVertex → ℕ → ℕ → ℕ → List AccTerm → List AccTerm →
    Option (DecoSel (routeRd X) AccTerm))
  (TL : LiftedLetters RT (routeRd X).letters H) (lo : Letter → Fin (routeRd X).letters) (tl : Letter → H → Letter)
  (loT : Letter → Fin RT.letters) {A : H → Matrix RT.Reg RT.Reg (routeLetters X).K.K}
  {act : H → RT.Perms → RT.Perms}
  {hreaders : ∀ l a, RT.readerCount (TL.lo l a) = (routeRd X).readerCount a}
  {τ : H → Equiv.Perm (Σ s, Fin (RT.slots s))} (hτ : SlotTwist TL A act (routeRd X).readerCount hreaders τ)
  (pv : ℕ → RT.Perms ⋊[actHom hτ.act hτ.mul] H) (D₀ : DecoReading (routeRd X))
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

open scoped Notation.𝒦 Notation.𝔇 Notation.𝔭 Notation.𝓡 Notation.𝓦_lifted Notation.𝒜 Notation.𝒱
set_option hygiene false in
local notation "𝒞" => VarCarriedL outP (SlotAtTD TL lo hτ pv D₀ ((routeDeco X p).prog (respellState p)) st d)
open scoped Notation.𝒩 Notation.𝔐

/-- **A coupon vertex of the respelled terminal state of the route is live at the typed datum** (Lemma 14.34): with the
facts of `liveOK_couponTD` but those of the route (its occurrence, the empty word, the cuts of the start pieces), and
its entering reset runs read by typing starts. -/
theorem routeLive_couponTD {p : MacroState} (hT : TerminalState (routeTable X (routeTyping X)) p)
    (hprobes : ∀ q ∈ p.probes, q.Within p.1.1.length)
    (typed : p.RouteTyped (routeTable X (routeTyping X)) (routeTyping X))
    (couponLettersL : ∀ (ρ : H) k (g : RT.Perms) (tu : TSel (routeRd X).readerCount),
      tu.letters = (routeRd X).signature.input k → (couponOutL ρ k g tu).letters = (routeRd X).signature.output k)
    (hletters : RunLettersL TL (routeEx X) ((routeDeco X p).words 𝔭) ((routeDeco X p).prog 𝔭) 𝓡 outP pl ((routeDeco X
        p).segsOf 𝔭) ((routeDeco X p).addrOf 𝔭))
    (v : MacroVertex) (hv : v ∈ 𝔭.1.2.2) (l : ℕ) (hl : v.1 = .inl l) (hnd : v.2.Nodup) (b : ℕ) (ρ : H)
    (hE : ElimStateOKL TL hreaders code hr act inProgram outP (routeEx X) ((routeDeco X p).words 𝔭) letterCup couponOutL 𝒦
        tabC
      tabF ((routeDeco X p).prog 𝔭) 𝓡 (AdmShift 𝓡 𝒜 b) 𝓦 pl ((routeDeco X p).segsOf 𝔭) ((routeDeco X p).addrOf 𝔭) 𝒱 𝒞 ρ
          v.2 (𝒩 v))
    (hmk : MarksOK (routeEx X) ((routeDeco X p).words 𝔭) letterCup (𝒩 v).1 (𝔐 v))
    (hrank : NodeRankAbsR ((routeDeco X p).entOf 𝔭) ((routeDeco X p).rrOf 𝔭) ((routeDeco X p).segsOf 𝔭) (decoRd
        (routeTableSide X).NT 𝔇 𝔭) v.2 (𝒩 v).2.1)
    (hsl : ∀ leaf fr, AdmShift 𝓡 𝒜 b ρ (𝒩 v).1 leaf fr → ∀ e ∈ (𝒩 v).2.2.2, ∃ w : Fin d,
      ∀ k' l', (CExpr.varKinds (𝒩 v).1)[e.2.2]? = some k' → (varLiftsL outP ρ (𝒩 v).1)[e.2.2]? = some l' →
        VarReadTD hτ code l' k' (leaf e.2.2) w ∧ ∀ e' ∈ (𝒩 v).2.2.2, e'.2.2 = e.2.2 →
          SlotAtTD TL lo hτ pv D₀ ((routeDeco X p).prog 𝔭) st d l' k' w.val e'.2.1 (e'.1.eval leaf fr))
    (hstartC : ∀ leaf fr (y₀ : List (Fin d)), AdmShift 𝓡 𝒜 b ρ (𝒩 v).1 leaf fr →
      (∀ e ∈ (𝒩 v).2.2.2, 𝒞 ρ (𝒩 v).1 y₀ e.2.1 e.2.2 (e.1.eval leaf fr)) →
      ∀ s ∈ (𝔐 v).1, s.2 ∈ (𝒩 v).2.2.2.map (fun e => e.2.2) →
        ∃ a, (CExpr.varKinds (𝒩 v).1)[s.2]? = some (some a) ∧ slotVal y₀ s.2 = (Ds.start s.1 a : ℕ))
    (hcar : ∀ e ∈ (𝒩 v).2.2.2, 1 ≤ e.2.2)
    (hcm : ∀ m ∈ couponMarks ((routeDeco X p).prog 𝔭) 1 (v.2.flatMap (portSegsAt ((routeDeco X p).segsAt 𝔭) ((routeDeco
        X p).addrOf 𝔭))),
      m.2 ∈ (𝔐 v).1.map Prod.snd)
    (hW : ∀ q, portLenW ((routeDeco X p).prog 𝔭) ((routeDeco X p).segsOf 𝔭) q = (portWordAt ((routeDeco X p).words 𝔭)
        (portAt ((routeDeco X p).addrOf 𝔭) q)).length)
    (hrd : ∀ q ∈ v.2, ∀ i < ((routeDeco X p).segsOf 𝔭 q.1).length, ((routeDeco X p).entOf 𝔭 q).getD i false = true →
      (decoRd (routeTableSide X).NT 𝔇 𝔭 q).getD i false = true →
      ∃ st ∈ startPieces (routeDeco X p).progOf (routeDeco X p).addrOf 𝔭, readPort (readEnd ((routeDeco X p).prog 𝔭)) st
          = q ∧
        (portWordAt ((routeDeco X p).words 𝔭) (readPorts st.2 (readEnd ((routeDeco X p).prog 𝔭) st.2.2.1)).1).length =
          (((portSegsW ((routeDeco X p).segsOf 𝔭) q).take i).map fun s => ((routeDeco X p).prog 𝔭).len s.1).sum ∧
        ((routeDeco X p).prog 𝔭).len ((portSegsW ((routeDeco X p).segsOf 𝔭) q).getD i (0, false)).1 = 1 ∧
        ∀ w, (((((routeDeco X p).prog 𝔭).word st.2.2.1).headD ((0, false), (0, 0), [])).2.1, w) ∈
          readsMarks ((routeDeco X p).prog 𝔭) (readEnd ((routeDeco X p).prog 𝔭)) v.2 (nodeReadsBaseF (routeTableSide
              X).NT
            (routeTable X (routeTyping X)) (routeDeco X p).progOf (routeDeco X p).addrOf (routeDeco X p).raOf (routeDeco
                X p).cutsAt 𝔭 v)
            (startPieces (routeDeco X p).progOf (routeDeco X p).addrOf 𝔭) → w ∈ (𝔐 v).1.map Prod.snd) :
    inLen ((routeDeco X p).words 𝔭) (nodeExprReadsC (routeEx X) (routeTableSide X).NT (routeTable X (routeTyping X))
        (routeDeco X p).progOf
        (routeDeco X p).addrOf (routeDeco X p).raOf (decoCapOf (routeTableSide X).NT 𝔇) 𝔭 v) = 0 ∧
      LiveStateOKL TL hreaders code act inProgram outP (routeEx X) ((routeDeco X p).words 𝔭) letterCup couponOutL 𝒦 tabC tabF
        ((routeDeco X p).prog 𝔭) Ds 𝓡 (AdmShift 𝓡 𝒜 b) pl ((routeDeco X p).segsOf 𝔭) ((routeDeco X p).addrOf 𝔭)
            ((routeDeco X p).entOf 𝔭)
        (decoRd (routeTableSide X).NT 𝔇 𝔭) ((routeDeco X p).rrOf 𝔭) 𝒱 𝒞 ρ v.2 (𝒩 v) (𝔐 v) := by
  obtain ⟨hL1, k, hk, hin, hout, -⟩ := routeDeco_couponNodes X hT hprobes typed v hv l hl
  have hbase : nodeReadsBaseF (routeTableSide X).NT (routeTable X (routeTyping X)) (routeDeco X p).progOf (routeDeco X
      p).addrOf (routeDeco X p).raOf
      (routeDeco X p).cutsAt 𝔭 v = nVars (occExpr (S := (routeRd X).signature) k) := by
    have h := nodeExprC_coupon (routeTableSide X).NT (routeTable X (routeTyping X)) (routeDeco X p).progOf (routeDeco X
        p).addrOf (routeDeco X p).raOf 𝔭 v l
      k hl hL1 hk (decoCapOf (routeTableSide X).NT 𝔇 𝔭)
    simp only [nodeExprC, hl] at h
    simp only [nodeReadsBaseF, hl]
    exact congrArg nVars h
  refine liveOK_couponTD (routeEx X) (routeTableSide X).NT (routeTable X (routeTyping X)) 𝔇 tabVOf (routeRail X) TL
    lo tl loT hτ pv D₀ untyped hcount κ st code hr inProgram outP wp letterCup couponOutL 𝒦 tabC tabF Ds ν pl 𝔭
    couponLettersL hletters v l hl hL1 k hk hin hout hnd
    (portWordAt_empty (routeDeco X p).progOf (routeDeco X p).addrOf 𝔭 fun s _ =>
      wrapperAddr_lt_derivedProg (fun _ => routeRecipeDatum X p) 𝔭 s.1)
    (fun st hst _ => routeDeco_readCuts X hT hprobes st hst) b ρ hE hmk hrank hsl hstartC hcar hcm hW ?_
  rw [← hbase]
  exact hrd

open scoped Notation.𝒲 Notation.ℭ
set_option hygiene false in
local notation "𝒫" v:max r:max => passCuts (routeTableSide X).NT ((routeDeco X p).words (respellState p))
  ((routeDeco X p).raOf (respellState p)) ((routeDeco X p).cutsAt (respellState p))
  ((routeDeco X p).segsAt (respellState p))
  (cwDecoOf (routeTableSide X).NT (routeDeco X p).progOf (routeDeco X p).addrOf (routeDeco X p).raOf
    (routeDeco X p).cutsAt (routeDeco X p).segsAt (routeDeco X p).memOf (respellState p) v)
  (cvDecoOf (routeTableSide X).NT (routeDeco X p).progOf (routeDeco X p).addrOf (routeDeco X p).raOf
    (routeDeco X p).cutsAt (routeDeco X p).segsAt (routeDeco X p).memOf (respellState p) v) (routeEx X) letterCup r
  0 0 0 []
open scoped Notation.𝒫ℛ Notation.ℛ𝒟 Notation.𝒪 Notation.𝒮

/-- **An owner of the respelled terminal state of the route is live at the typed datum** (Lemmas 14.34 and 14.37): with
the facts of `liveOK_ownerTD` but those of the route. The route gives the words of its
recipe typed by segments from the empty source (`ReplayDecoLaws.owners`), so it reads no input, writes the words of
its row and is typed by letters (`letters_recipeC_cuts`); its compiled caps read, its cuts off the rails and linked
to their returns (`ownerLiveFacts_route`), the empty word past the program and the start pieces cutting the words of
their ribbons. Every carried variable of its recipe is linked off the pairs of its cuts to an output letter or to a
start variable of its recipe (`OwnerStartFacts.vars`), and the start variables of its recipe are typing starts. Every
leaving letter of its row lies off the rails (`OwnerLiveFacts.railTgt`), the entering flag of its run being the end of
its letter in the labelling of the owner (`rowTags_fst_one`, `segTgt_eq_map`, `OwnerLiveFacts.segDir`), so it is
linked to an entering letter or a start variable (`OwnerStartFacts.leaving`). -/
theorem routeLive_ownerTD {p : MacroState} (hT : TerminalState (routeTable X (routeTyping X)) p)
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
    (hact1 : ∀ t, act t 1 = 1)
    (couponLettersL : ∀ (ρ : H) k (g : RT.Perms) (tu : TSel (routeRd X).readerCount),
      tu.letters = (routeRd X).signature.input k → (couponOutL ρ k g tu).letters = (routeRd X).signature.output k)
    (hletters : RunLettersL TL (routeEx X) 𝒲 ((routeDeco X p).prog 𝔭) 𝓡 outP pl ((routeDeco X p).segsOf 𝔭) ((routeDeco X
        p).addrOf 𝔭))
    (v : MacroVertex) (hv : v ∈ 𝔭.1.2.2) (recipe : SymPlGH.Record.Direct.Expr) (hrec : v.1 = .inr recipe)
    (hnd : v.2.Nodup) (b : ℕ) (ρ : H)
    (hE : ElimStateOKFL TL hreaders code hr act inProgram outP (routeEx X) 𝒲 letterCup couponOutL 𝒦 tabC tabF
      ((routeDeco X p).prog 𝔭) 𝓡 (AdmShift 𝓡 𝒜 b) 𝓦 pl ((routeDeco X p).segsOf 𝔭) ((routeDeco X p).addrOf 𝔭) 𝒱 𝒞 ρ ((𝒫 v
          recipe).map Prod.snd)
      ((𝒫ℛ v recipe) ++ ℛ𝒟 v) v.2 (𝒩 v))
    (hmk : MarksOK (routeEx X) 𝒲 letterCup (𝒩 v).1 (𝔐 v))
    (htabs : LiftedLetters.TablesOKL (routeEx X) 𝒲 letterCup tabC tabF 𝒪 𝒮 (ℭ recipe))
    (hrank : NodeRankAbsR ((routeDeco X p).entOf 𝔭) ((routeDeco X p).rrOf 𝔭) ((routeDeco X p).segsOf 𝔭) (decoRd
        (routeTableSide X).NT 𝔇 𝔭) v.2 (𝒩 v).2.1)
    (hsl : ∀ leaf fr, AdmShift 𝓡 𝒜 b ρ (𝒩 v).1 leaf fr → ∀ e ∈ (𝒫ℛ v recipe) ++ ℛ𝒟 v,
      ∃ w : Fin d, ∀ k' l', (CExpr.varKinds (𝒩 v).1)[e.2.2]? = some k' →
        (varLiftsL outP ρ (𝒩 v).1)[e.2.2]? = some l' → VarReadTD hτ code l' k' (leaf e.2.2) w ∧
          ∀ e' ∈ (𝒫ℛ v recipe) ++ ℛ𝒟 v, e'.2.2 = e.2.2 →
            SlotAtTD TL lo hτ pv D₀ ((routeDeco X p).prog 𝔭) st d l' k' w.val e'.2.1 (e'.1.eval leaf fr))
    (hstartC : ∀ leaf fr (y₀ : List (Fin d)), AdmShift 𝓡 𝒜 b ρ (𝒩 v).1 leaf fr →
      (∀ e ∈ (𝒫ℛ v recipe) ++ ℛ𝒟 v, 𝒞 ρ (𝒩 v).1 y₀ e.2.1 e.2.2 (e.1.eval leaf fr)) →
      ∀ s ∈ (𝔐 v).1, s.2 ∈ ((𝒫ℛ v recipe) ++ ℛ𝒟 v).map (fun e => e.2.2) →
        ∃ a, (CExpr.varKinds (𝒩 v).1)[s.2]? = some (some a) ∧ slotVal y₀ s.2 = (Ds.start s.1 a : ℕ))
    (hW' : ∀ q, portLenW ((routeDeco X p).prog 𝔭) ((routeDeco X p).segsOf 𝔭) q = (portWordAt 𝒲 (portAt ((routeDeco X
        p).addrOf 𝔭) q)).length)
    (hrd : ∀ q ∈ v.2, ∀ i < ((routeDeco X p).segsOf 𝔭 q.1).length, ((routeDeco X p).entOf 𝔭 q).getD i false = true →
      (decoRd (routeTableSide X).NT 𝔇 𝔭 q).getD i false = true →
      ∃ st ∈ startPieces (routeDeco X p).progOf (routeDeco X p).addrOf 𝔭, readPort (readEnd ((routeDeco X p).prog 𝔭)) st
          = q ∧
        (portWordAt 𝒲 (readPorts st.2 (readEnd ((routeDeco X p).prog 𝔭) st.2.2.1)).1).length =
          (((portSegsW ((routeDeco X p).segsOf 𝔭) q).take i).map fun s => ((routeDeco X p).prog 𝔭).len s.1).sum ∧
        ((routeDeco X p).prog 𝔭).len ((portSegsW ((routeDeco X p).segsOf 𝔭) q).getD i (0, false)).1 = 1 ∧
        ∀ w, (((((routeDeco X p).prog 𝔭).word st.2.2.1).headD ((0, false), (0, 0), [])).2.1, w) ∈
          readsMarks ((routeDeco X p).prog 𝔭) (readEnd ((routeDeco X p).prog 𝔭)) v.2 (nodeReadsBaseF (routeTableSide
              X).NT
            (routeTable X (routeTyping X)) (routeDeco X p).progOf (routeDeco X p).addrOf (routeDeco X p).raOf (routeDeco
                X p).cutsAt 𝔭 v)
            (startPieces (routeDeco X p).progOf (routeDeco X p).addrOf 𝔭) → w ∈ (𝔐 v).1.map Prod.snd)
    (hretO : ∀ q ∈ 𝒫 v recipe, ∀ (leaf fr : ℕ → RT.Perms ⋊[actHom hτ.act hτ.mul] H)
      (y : List (Fin d)), AdmShift 𝓡 𝒜 b ρ (𝒩 v).1 leaf fr →
      slotVal y q.1.2.2 = slotVal (oracleTurns hr (SelAlg.explicit RT)
        (nodeOL 𝓡 outP 𝓦 ρ leaf fr (𝒩 v)) (𝒩 v).1 0) q.2 →
        𝒞 ρ (𝒩 v).1 y q.1.2.1 q.1.2.2 (q.1.1.eval leaf fr)) :
    inLen 𝒲 (nodeExprReadsC (routeEx X) (routeTableSide X).NT (routeTable X (routeTyping X)) (routeDeco X p).progOf
        (routeDeco X p).addrOf (routeDeco X p).raOf (decoCapOf (routeTableSide X).NT 𝔇) 𝔭 v) = 0 ∧
      LiveStateOKL TL hreaders code act inProgram outP (routeEx X) 𝒲 letterCup couponOutL 𝒦 tabC tabF
        ((routeDeco X p).prog 𝔭) Ds 𝓡 (AdmShift 𝓡 𝒜 b) pl ((routeDeco X p).segsOf 𝔭) ((routeDeco X p).addrOf 𝔭)
            ((routeDeco X p).entOf 𝔭)
        (decoRd (routeTableSide X).NT 𝔇 𝔭) ((routeDeco X p).rrOf 𝔭) 𝒱 𝒞 ρ v.2 (𝒩 v) (𝔐 v) := by
  have hL := routeDeco_laws X hT hprobes typed hlabels hLC
  obtain ⟨hW, hsrc, htgt⟩ := hL.owners v hv recipe hrec
  have hws : ∀ a, ((((routeDeco X p).prog 𝔭).word a).map Prod.fst = ((routeDeco X p).words 𝔭).word a) := fun a =>
      word_eraseDecorated _ a
  have hF := ownerLiveFacts_route X hT hprobes typed hlabels hLC hshapes letterCup (fun _ _ _ _ _ _ => none)
    (fun _ => rfl) hcapR (routeOccTarget_offRail X hT hprobes typed hlabels hshapes) hTin v hv recipe hrec
  have hlet := letters_recipeC_cuts (routeTableSide X).NT 𝒲 ((routeDeco X p).raOf 𝔭) ((routeDeco X p).cutsAt 𝔭)
    ((routeDeco X p).segsAt 𝔭) ((routeDeco X p).prog 𝔭) (routeEx X) _ hws (fun _ => rfl) recipe hW
  have hout : outLettersC (routeEx X) 𝒲 (ℭ recipe) =
      (rowWord 𝒲 ((routeDeco X p).addrOf 𝔭) v.2).map (routeEx X).letterOf := by
    refine hlet.2.1.trans ?_
    rw [segDecoWord_congr_key _ htgt]
    exact segDecoWord_ports (routeEx X) _ _ _ _ hws v.2 (fun q hq => hL.ribbons v hv q hq)
  have hin : inLen 𝒲 (ℭ recipe) = 0 := by
    rw [inLen_recipeC (routeTableSide X).NT 𝒲 ((routeDeco X p).raOf 𝔭) ((routeDeco X p).cutsAt 𝔭) ((routeDeco X
        p).segsAt 𝔭) ((routeDeco X p).prog 𝔭) (routeEx X) 𝒦
      hws recipe hW, hsrc]
    rfl
  have hS := hF.start
  have hstartT : ∀ e' ∈ 𝒫ℛ v recipe, recipeStartF (routeTableSide X).NT 𝒲 ((routeDeco X p).raOf 𝔭)
      ((routeDeco X p).cutsAt 𝔭) ((routeDeco X p).segsAt 𝔭) recipe 0 e'.2.2 = true →
      e'.2.2 ∈ (𝔐 v).1.map Prod.snd := by
    intro e' he'' hs
    have hown : ∀ m ∈ nodeStartMarksF (routeTableSide X).NT (routeDeco X p).progOf (routeDeco X p).addrOf (routeDeco X
        p).raOf (routeDeco X p).cutsAt (routeDeco X p).segsAt (routeDeco X p).memOf 𝔭
        v, m.2 < nodeReadsBaseF (routeTableSide X).NT (routeTable X (routeTyping X)) (routeDeco X p).progOf (routeDeco
            X p).addrOf (routeDeco X p).raOf
          (routeDeco X p).cutsAt 𝔭 v := fun m hm => by
      simp only [nodeStartMarksF, hrec] at hm
      obtain ⟨f, hf, -, rfl⟩ := (mem_startMarks _).mp hm
      simp only [nodeReadsBaseF, hrec]
      have h0 := (passCarried_vars _ _ _ _ _ _ _ _ _ _ _ _ _ hws recipe 0 0 [] hS.words hS.atoms
        (by rw [hS.src]; rfl) f (passCarriedR_sub _ _ _ _ _ _ _ _ recipe 0 0 [] f hf)).2
      rw [Nat.zero_add] at h0
      exact h0
    unfold decoTypingNodeMarks
    rw [typingMarks_eq_own_reads (routeTableSide X).NT (routeTable X (routeTyping X)) 𝔇 _ 𝔭 v hown, List.map_append]
    refine List.mem_append_left _ ?_
    simp only [nodeStartMarksF, hrec]
    exact startMarks_vars _ _ _ e' he'' hs
  have hvars : ∀ e ∈ (𝒩 v).2.2.2, e.2.2 < nVars (ℭ recipe) →
      ∃ a, ((∃ m, m < (rowTags ((routeDeco X p).prog 𝔭) ((routeDeco X p).segsOf 𝔭) ((routeDeco X p).entOf 𝔭)
          ((routeDeco X p).rrOf 𝔭) v.2).length ∧ a = .inr m) ∨
        ∃ w ∈ (𝔐 v).1.map Prod.snd, a = .inl (.var w)) ∧
      Relation.EqvGen (StrandLinkF (routeEx X) 𝒲 letterCup 𝒦 𝒪 𝒮 ((𝒫 v recipe).map Prod.snd)
        (ℭ recipe)) (.inl (.var e.2.2)) a := by
    intro e he hlt
    have he' : e ∈ passCarried (routeTableSide X).NT 𝒲 ((routeDeco X p).raOf 𝔭) ((routeDeco X p).cutsAt 𝔭)
        ((routeDeco X p).segsAt 𝔭)
        (cwDecoOf (routeTableSide X).NT (routeDeco X p).progOf (routeDeco X p).addrOf (routeDeco X p).raOf
          (routeDeco X p).cutsAt (routeDeco X p).segsAt (routeDeco X p).memOf 𝔭 v)
        (cvDecoOf (routeTableSide X).NT (routeDeco X p).progOf (routeDeco X p).addrOf (routeDeco X p).raOf
          (routeDeco X p).cutsAt (routeDeco X p).segsAt (routeDeco X p).memOf 𝔭 v)
        ((routeDeco X p).prog 𝔭) recipe 0 0 [] := by
      exact mem_passCarried_of_lt (routeEx X) (routeTableSide X).NT (routeTable X (routeTyping X)) 𝔇 tabVOf
        (routeRail X) 𝔭 v recipe hrec he hlt
    obtain ⟨a, ha, hrel⟩ := OwnerStartFacts.vars _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hws hS e he'
    refine ⟨a, ?_, hrel⟩
    rcases ha with ⟨K, hK, rfl⟩ | ⟨e', he'', hs, rfl⟩
    · refine Or.inl ⟨K, ?_, rfl⟩
      rw [length_rowTags_word _ _ _ _ _ _ hW' v.2 (𝒩 v).2.1 hE.1]
      have h2 := hS.outLetters
      rw [hout, List.length_map] at h2
      omega
    · exact Or.inr ⟨e'.2.2, hstartT e' he'' hs, rfl⟩
  have hdir : (rowTags ((routeDeco X p).prog 𝔭) ((routeDeco X p).segsOf 𝔭) ((routeDeco X p).entOf 𝔭)
      ((routeDeco X p).rrOf 𝔭) v.2).map Prod.fst =
      (Expr.tgtPos 𝔭.1.1 recipe).map fun xb => !Expr.endOut (ownerLab (routeTableSide X).NT.listOne
        (letterSrcAt (routeTable X (routeTyping X)).transportLabel
          (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) 𝔭 v)
        (xb.1, !xb.2) := by
    refine (rowTags_fst_one ((routeDeco X p).prog 𝔭) ((routeDeco X p).segsAt 𝔭) ((routeDeco X p).addrOf 𝔭)
      ((routeDeco X p).rrOf 𝔭) v.2 (fun q _ s hs => CutGraph.len_portSegs_derived (routeTableSide X).NT
        (fun _ => routeRecipeDatum X p) 𝔭 q s hs)).trans ?_
    have e1 : ((v.2.flatMap (portSegsAt ((routeDeco X p).segsAt 𝔭) ((routeDeco X p).addrOf 𝔭))).map
        fun s => !s.2.2.1) = ((v.2.flatMap ((routeDeco X p).portSegs 𝔭)).map segKey).map fun k => !k.2.2 := by
      rw [List.map_map]; rfl
    rw [e1, ← htgt, segTgt_eq_map _ _ _ _ recipe hF.segs, List.map_map, List.map_map]
    refine List.map_congr_left fun xb _ => ?_
    have hd := hF.segDir xb.1
    rcases xb with ⟨x, b⟩
    cases b <;> simp [segKey, dualSeg, Expr.endOut, hd]
  have hlenT : (rowTags ((routeDeco X p).prog 𝔭) ((routeDeco X p).segsOf 𝔭) ((routeDeco X p).entOf 𝔭)
      ((routeDeco X p).rrOf 𝔭) v.2).length = (Expr.tgtPos 𝔭.1.1 recipe).length := by
    simpa using congrArg List.length hdir
  have htagAt : ∀ k (hk : k < (rowTags ((routeDeco X p).prog 𝔭) ((routeDeco X p).segsOf 𝔭) ((routeDeco X p).entOf 𝔭)
      ((routeDeco X p).rrOf 𝔭) v.2).length) (xb : (ℕ × ℕ) × Bool), (Expr.tgtPos 𝔭.1.1 recipe)[k]? = some xb →
      ((rowTags ((routeDeco X p).prog 𝔭) ((routeDeco X p).segsOf 𝔭) ((routeDeco X p).entOf 𝔭)
        ((routeDeco X p).rrOf 𝔭) v.2)[k]'hk).1 = !Expr.endOut (ownerLab (routeTableSide X).NT.listOne
          (letterSrcAt (routeTable X (routeTyping X)).transportLabel
            (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) 𝔭 v)
          (xb.1, !xb.2) := by
    intro k hk xb hxb
    have e := congrArg (fun L => L[k]?) hdir
    simp only [List.getElem?_map, List.getElem?_eq_getElem hk, hxb, Option.map_some, Option.some.injEq] at e
    exact e
  have hconn : ConnAnchoredF (routeEx X) 𝒲 letterCup 𝒦 𝒪 𝒮 ((𝒫 v recipe).map Prod.snd)
      (ℭ recipe) (rowTags ((routeDeco X p).prog 𝔭) ((routeDeco X p).segsOf 𝔭) ((routeDeco X p).entOf 𝔭)
        ((routeDeco X p).rrOf 𝔭) v.2) ((𝔐 v).1.map Prod.snd) := by
    intro k hk htag
    refine Or.inr ?_
    have hk' : k < (Expr.tgtPos 𝔭.1.1 recipe).length := hlenT ▸ hk
    have hK : (Expr.tgtPos 𝔭.1.1 recipe)[k]? = some ((Expr.tgtPos 𝔭.1.1 recipe)[k].1,
        (Expr.tgtPos 𝔭.1.1 recipe)[k].2) := List.getElem?_eq_getElem hk'
    have hleave := htagAt k hk _ hK
    rw [htag] at hleave
    have hleave' := (Bool.not_eq_false' _).mp hleave.symm
    obtain ⟨a, ha, hrel⟩ := OwnerStartFacts.leaving _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hws hS hK
      (hF.railTgt k _ _ hK) hleave'
    refine ⟨a, ?_, hrel⟩
    rcases ha with ⟨K', x', b', hK', hout', rfl⟩ | ⟨e', he', hs, rfl⟩
    · have hK'lt : K' < (rowTags ((routeDeco X p).prog 𝔭) ((routeDeco X p).segsOf 𝔭) ((routeDeco X p).entOf 𝔭)
          ((routeDeco X p).rrOf 𝔭) v.2).length := by
        rw [hlenT]; exact (List.getElem?_eq_some_iff.mp hK').1
      refine Or.inl ⟨K', hK'lt, rfl, ?_⟩
      rw [htagAt K' hK'lt _ hK', hout']
      rfl
    · exact Or.inr ⟨e'.2.2, hstartT e' he' hs, rfl⟩
  refine liveOK_ownerTD (routeEx X) (routeTableSide X).NT (routeTable X (routeTyping X)) 𝔇 tabVOf (routeRail X) TL
    lo tl loT hτ pv D₀ untyped hcount κ st code hr inProgram outP wp letterCup couponOutL 𝒦 tabC tabF 𝒪 𝒮 Ds ν pl 𝔭
    hact1 couponLettersL hletters (fun _ => rfl) hF.cutRail v recipe hrec (ℛ𝒟 v)
    (decoNodeCarried_owner _ _ _ _ 𝔭 v recipe hrec)
    hnd (portWordAt_empty (routeDeco X p).progOf (routeDeco X p).addrOf 𝔭 fun s _ =>
      wrapperAddr_lt_derivedProg (fun _ => routeRecipeDatum X p) 𝔭 s.1)
    (fun st hst _ => routeDeco_readCuts X hT hprobes st hst) hout b ρ hE (hcapR v hv recipe hrec) hW hin hmk hlet.2.2
    htabs hrank hsl hstartC hconn hvars hW' ?_ hretO hF.links
  have h' := hrd
  simp only [nodeReadsBaseF, hrec] at h'
  exact h'

set_option hygiene false in
local notation "𝔩" v:max => elimLift TL (routeEx X) ((routeDeco X p).words (respellState p))
  ((routeDeco X p).segsOf (respellState p)) ((routeDeco X p).progOf (respellState p)).length
  ((routeDeco X p).addrOf (respellState p)) ((routeDeco X p).entOf (respellState p))
  (respellState p).1.ribbonNames.length
  (stateNodesW (routeEx X) (routeTableSide X).NT (routeTable X (routeTyping X)) (routeDeco X p).progOf
    (routeDeco X p).addrOf (routeDeco X p).raOf (decoCapOf (routeTableSide X).NT (routeDeco X p))
    (decoNodePorts (routeTableSide X).NT (routeDeco X p))
    (decoNodeTurns (routeTableSide X).NT (routeDeco X p) tabVOf (routeRail X))
    (decoNodeCarried (routeEx X) (routeTableSide X).NT (routeTable X (routeTyping X)) (routeDeco X p))
    (respellState p)) v.2

/-- **The vertices of the respelled terminal state of the route are live at their lifts in the elimination at the
typed datum** (Lemmas 14.34 and 14.37): the premise `hlive` of `compatZ_routeTD`
at the decorated replay of the route, its node data (`decoNodePorts`, `decoNodeTurns`, `decoNodeCarried`,
`decoTypingNodeMarks`, the reset runs `decoRd`), the carried positions `SlotAtTD` and the carries of the route. A
coupon vertex is live by `routeLive_couponTD`, an owner by `routeLive_ownerTD`, at the lift `elimLift` of its row, in
order there (`hEc`, `hEo`), with the further facts of the two. The route gives the distinct rows of the vertices
(`rows_nodup_of_stateNodesW`), the letters of the runs of every port (`portLenW_derived`), the ranks
(`nodes_rank_deco`), the marks (`routeNodeMarks_kinds`), the read runs read by typing starts
(`decoRd_readRuns_derived` at one-letter segments, `CutGraph.len_portSegs_derived`, `length_words_derived`), and at a
coupon the carried variables past its occurrence variable (`couponCarried_pos`) and its own starts among its typing
starts (`couponMarks_typing`). -/
theorem routeLive_vertices {p : MacroState} (hT : TerminalState (routeTable X (routeTyping X)) p)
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
    (hact1 : ∀ t, act t 1 = 1)
    (couponLettersL : ∀ (ρ : H) k (g : RT.Perms) (tu : TSel (routeRd X).readerCount),
      tu.letters = (routeRd X).signature.input k → (couponOutL ρ k g tu).letters = (routeRd X).signature.output k)
    (hletters : RunLettersL TL (routeEx X) 𝒲 ((routeDeco X p).prog 𝔭) 𝓡 outP pl ((routeDeco X p).segsOf 𝔭) ((routeDeco X
        p).addrOf 𝔭))
    (hnd : ((stateNodesW (routeEx X) (routeTableSide X).NT (routeTable X (routeTyping X)) (routeDeco X p).progOf
      (routeDeco X p).addrOf (routeDeco X p).raOf (decoCapOf (routeTableSide X).NT (routeDeco X p))
      (decoNodePorts (routeTableSide X).NT (routeDeco X p))
      (decoNodeTurns (routeTableSide X).NT (routeDeco X p) tabVOf (routeRail X))
      (decoNodeCarried (routeEx X) (routeTableSide X).NT (routeTable X (routeTyping X)) (routeDeco X p))
      (respellState p)).flatMap Prod.fst).Nodup)
    (hpos : ∀ a, 0 < (routeRd X).readerCount a)
    (hEc : ∀ v ∈ 𝔭.1.2.2, ∀ l, v.1 = .inl l → ∀ b : ℕ, NodeBase (decoNodePorts (routeTableSide X).NT (routeDeco X p))
      𝔭 v b →
      ElimStateOKL TL hreaders code hr act inProgram outP (routeEx X) 𝒲 letterCup couponOutL 𝒦 tabC tabF ((routeDeco X p).prog
          𝔭) 𝓡
        (AdmShift 𝓡 𝒜 b) 𝓦 pl ((routeDeco X p).segsOf 𝔭) ((routeDeco X p).addrOf 𝔭) 𝒱 𝒞 (𝔩 v) v.2 (𝒩 v))
    (hslc : ∀ v ∈ 𝔭.1.2.2, ∀ l, v.1 = .inl l → ∀ b : ℕ, NodeBase (decoNodePorts (routeTableSide X).NT (routeDeco X p))
      𝔭 v b → ∀ leaf fr, AdmShift 𝓡 𝒜 b (𝔩 v) (𝒩 v).1 leaf fr →
      ∀ e ∈ (𝒩 v).2.2.2, ∃ w : Fin d,
      ∀ k' l', (CExpr.varKinds (𝒩 v).1)[e.2.2]? = some k' → (varLiftsL outP (𝔩 v) (𝒩 v).1)[e.2.2]? = some l' →
        VarReadTD hτ code l' k' (leaf e.2.2) w ∧ ∀ e' ∈ (𝒩 v).2.2.2, e'.2.2 = e.2.2 →
          SlotAtTD TL lo hτ pv D₀ ((routeDeco X p).prog 𝔭) st d l' k' w.val e'.2.1 (e'.1.eval leaf fr))
    (hstartCc : ∀ v ∈ 𝔭.1.2.2, ∀ l, v.1 = .inl l → ∀ b : ℕ, NodeBase (decoNodePorts (routeTableSide X).NT (routeDeco X
      p)) 𝔭 v b → ∀ leaf fr (y₀ : List (Fin d)),
      AdmShift 𝓡 𝒜 b (𝔩 v) (𝒩 v).1 leaf fr →
      (∀ e ∈ (𝒩 v).2.2.2, 𝒞 (𝔩 v) (𝒩 v).1 y₀ e.2.1 e.2.2 (e.1.eval leaf fr)) →
      ∀ s ∈ (𝔐 v).1, s.2 ∈ (𝒩 v).2.2.2.map (fun e => e.2.2) →
        ∃ a, (CExpr.varKinds (𝒩 v).1)[s.2]? = some (some a) ∧ slotVal y₀ s.2 = (Ds.start s.1 a : ℕ))
    (hEo : ∀ v ∈ 𝔭.1.2.2, ∀ recipe, v.1 = .inr recipe → ∀ b : ℕ, NodeBase (decoNodePorts (routeTableSide X).NT
      (routeDeco X p)) 𝔭 v b →
      ElimStateOKFL TL hreaders code hr act inProgram outP (routeEx X) 𝒲 letterCup couponOutL 𝒦 tabC tabF
        ((routeDeco X p).prog 𝔭) 𝓡 (AdmShift 𝓡 𝒜 b) 𝓦 pl ((routeDeco X p).segsOf 𝔭) ((routeDeco X p).addrOf 𝔭) 𝒱 𝒞 (𝔩 v)
            ((𝒫 v recipe).map Prod.snd)
        ((𝒫ℛ v recipe) ++ ℛ𝒟 v) v.2 (𝒩 v))
    (htabs : ∀ v ∈ 𝔭.1.2.2, ∀ recipe, v.1 = .inr recipe →
      LiftedLetters.TablesOKL (routeEx X) 𝒲 letterCup tabC tabF 𝒪 𝒮 (ℭ recipe))
    (hslo : ∀ v ∈ 𝔭.1.2.2, ∀ recipe, v.1 = .inr recipe → ∀ b : ℕ, NodeBase (decoNodePorts (routeTableSide X).NT
      (routeDeco X p)) 𝔭 v b → ∀ leaf fr,
      AdmShift 𝓡 𝒜 b (𝔩 v) (𝒩 v).1 leaf fr → ∀ e ∈ (𝒫ℛ v recipe) ++ ℛ𝒟 v,
      ∃ w : Fin d, ∀ k' l', (CExpr.varKinds (𝒩 v).1)[e.2.2]? = some k' →
        (varLiftsL outP (𝔩 v) (𝒩 v).1)[e.2.2]? = some l' → VarReadTD hτ code l' k' (leaf e.2.2) w ∧
          ∀ e' ∈ (𝒫ℛ v recipe) ++ ℛ𝒟 v, e'.2.2 = e.2.2 →
            SlotAtTD TL lo hτ pv D₀ ((routeDeco X p).prog 𝔭) st d l' k' w.val e'.2.1 (e'.1.eval leaf fr))
    (hstartCo : ∀ v ∈ 𝔭.1.2.2, ∀ recipe, v.1 = .inr recipe → ∀ b : ℕ, NodeBase (decoNodePorts (routeTableSide X).NT
      (routeDeco X p)) 𝔭 v b → ∀ leaf fr (y₀ : List (Fin d)),
      AdmShift 𝓡 𝒜 b (𝔩 v) (𝒩 v).1 leaf fr →
      (∀ e ∈ (𝒫ℛ v recipe) ++ ℛ𝒟 v, 𝒞 (𝔩 v) (𝒩 v).1 y₀ e.2.1 e.2.2 (e.1.eval leaf fr)) →
      ∀ s ∈ (𝔐 v).1, s.2 ∈ ((𝒫ℛ v recipe) ++ ℛ𝒟 v).map (fun e => e.2.2) →
        ∃ a, (CExpr.varKinds (𝒩 v).1)[s.2]? = some (some a) ∧ slotVal y₀ s.2 = (Ds.start s.1 a : ℕ))
    (hretO : ∀ v ∈ 𝔭.1.2.2, ∀ recipe, v.1 = .inr recipe → ∀ b : ℕ, NodeBase (decoNodePorts (routeTableSide X).NT
      (routeDeco X p)) 𝔭 v b → ∀ q ∈ 𝒫 v recipe, ∀
      (leaf fr : ℕ → RT.Perms ⋊[actHom hτ.act hτ.mul] H) (y : List (Fin d)), AdmShift 𝓡 𝒜 b (𝔩 v) (𝒩 v).1 leaf fr →
      slotVal y q.1.2.2 = slotVal (oracleTurns hr (SelAlg.explicit RT)
        (nodeOL 𝓡 outP 𝓦 (𝔩 v) leaf fr (𝒩 v)) (𝒩 v).1 0) q.2 →
        𝒞 (𝔩 v) (𝒩 v).1 y q.1.2.1 q.1.2.2 (q.1.1.eval leaf fr)) :
    ∀ v ∈ 𝔭.1.2.2, ∀ b : ℕ, NodeBase (decoNodePorts (routeTableSide X).NT (routeDeco X p)) 𝔭 v b → inLen 𝒲
      (nodeExprReadsC (routeEx X) (routeTableSide X).NT
        (routeTable X (routeTyping X)) (routeDeco X p).progOf (routeDeco X p).addrOf (routeDeco X p).raOf (decoCapOf
            (routeTableSide X).NT 𝔇) 𝔭 v) = 0 ∧
      LiveStateOKL TL hreaders code act inProgram outP (routeEx X) 𝒲 letterCup couponOutL 𝒦 tabC tabF
        ((routeDeco X p).prog 𝔭) Ds 𝓡 (AdmShift 𝓡 𝒜 b) pl ((routeDeco X p).segsOf 𝔭) ((routeDeco X p).addrOf 𝔭)
            ((routeDeco X p).entOf 𝔭)
        (decoRd (routeTableSide X).NT 𝔇 𝔭) ((routeDeco X p).rrOf 𝔭) 𝒱 𝒞 (𝔩 v) v.2 (𝒩 v) (𝔐 v) := by
  have hL := routeDeco_laws X hT hprobes typed hlabels hLC
  have hrank : ∀ v ∈ 𝔭.1.2.2,
      NodeRankAbsR ((routeDeco X p).entOf 𝔭) ((routeDeco X p).rrOf 𝔭) ((routeDeco X p).segsOf 𝔭) (decoRd (routeTableSide
          X).NT 𝔇 𝔭) v.2 (𝒩 v).2.1 :=
    nodes_rank_deco (addrOf := (routeDeco X p).addrOf) (segsAt := (routeDeco X p).segsAt) (memOf := (routeDeco X
        p).memOf)
      (rdOf := decoRd (routeTableSide X).NT 𝔇) (segsOf := (routeDeco X p).segsOf) (entOf := (routeDeco X p).entOf) (rr
          := (routeDeco X p).rrOf) 𝔭
      (fun _ => rfl) (fun _ => rfl) hL.passage
  have hmk : ∀ v ∈ 𝔭.1.2.2, MarksOK (routeEx X) 𝒲 letterCup (𝒩 v).1 (𝔐 v) := fun v hv => by
    refine ⟨fun s hs => ?_, fun s hs => ?_⟩
    · obtain ⟨a, ha⟩ := (routeNodeMarks_kinds X hT hprobes typed hlabels hLC hpos v hv).1 s
        ((typingMarks_sublist _ _ _).subset hs)
      exact (List.getElem?_eq_some_iff.mp ha).1
    · rw [show (𝔐 v).2 = [] from nodeMarksOfF_turns (routeTableSide X).NT (routeTable X (routeTyping X)) (routeDeco X
        p).progOf
        (routeDeco X p).addrOf (routeDeco X p).raOf (routeDeco X p).cutsAt (routeDeco X p).segsAt (routeDeco X p).memOf
            𝔭 v] at hs
      exact absurd hs List.not_mem_nil
  have hnd' := rows_nodup_of_stateNodesW (routeEx X) (routeTableSide X).NT (routeTable X (routeTyping X))
    (routeDeco X p).progOf (routeDeco X p).addrOf (routeDeco X p).raOf (decoCapOf (routeTableSide X).NT (routeDeco X p))
    (decoNodePorts (routeTableSide X).NT (routeDeco X p))
    (decoNodeTurns (routeTableSide X).NT (routeDeco X p) tabVOf (routeRail X))
    (decoNodeCarried (routeEx X) (routeTableSide X).NT (routeTable X (routeTyping X)) (routeDeco X p)) 𝔭 hnd
  have hW : ∀ q, portLenW ((routeDeco X p).prog 𝔭) ((routeDeco X p).segsOf 𝔭) q =
      (portWordAt 𝒲 (portAt ((routeDeco X p).addrOf 𝔭) q)).length :=
    portLenW_derived (routeTableSide X).NT (fun _ => routeRecipeDatum X p) 𝔭
  have hT' := respellState_terminal (routeTable X (routeTyping X)) p hT hprobes
  have starts : ∀ s ∈ labelStarts 𝔭, (routeDeco X p).addrOf 𝔭 s.1 < ((routeDeco X p).progOf 𝔭).length :=
    fun s _ => wrapperAddr_lt_derivedProg (fun _ => routeRecipeDatum X p) 𝔭 s.1
  have inWord : ∀ s ∈ labelStarts 𝔭,
      s.2 < ((eraseDecorated ((routeDeco X p).progOf 𝔭)).word ((routeDeco X p).addrOf 𝔭 s.1)).length := by
    intro s hs
    obtain ⟨he, hlt⟩ := mem_drawingStarts.mp (labelStarts_mem hs)
    rw [← compressWords_word _ _ _ starts (starts s hs), routeDeco_ribbonWord X p hT'.history he]
    exact hlt
  have hrd := fun v hv => decoRd_readRuns_derived (routeTableSide X).NT (routeTable X (routeTyping X))
    (fun _ => routeRecipeDatum X p) 𝔭 starts inWord v hv
    (fun q _ => CutGraph.len_portSegs_derived (routeTableSide X).NT (fun _ => routeRecipeDatum X p) 𝔭 q)
    (fun q _ => length_words_derived (routeTableSide X).NT (fun _ => routeRecipeDatum X p) 𝔭 q.1)
  intro v hv b hB
  rcases hk : v.1 with l | recipe
  · obtain ⟨hL1, k, hk', -, hout, -⟩ := routeDeco_couponNodes X hT hprobes typed v hv l hk
    exact routeLive_couponTD X tabVOf TL lo tl loT hτ pv D₀ untyped hcount κ st code hr inProgram outP wp letterCup
      couponOutL tabC tabF Ds ν pl hT hprobes typed couponLettersL hletters v hv l hk (hnd' v hv) b _
      (hEc v hv l hk b hB) (hmk v hv) (hrank v hv) (hslc v hv l hk b hB) (hstartCc v hv l hk b hB)
      (couponCarried_pos (routeEx X) (routeTableSide X).NT (routeTable X (routeTyping X)) 𝔇 tabVOf (routeRail X) 𝔭
        v l k hk hL1 hk')
      (couponMarks_typing (routeEx X) (routeTableSide X).NT (routeTable X (routeTyping X)) 𝔇 𝔭 v l k hk hL1 hk' hout
        (hL.ribbons v hv)) hW (hrd v hv)
  · exact routeLive_ownerTD X tabVOf TL lo tl loT hτ pv D₀ untyped hcount κ st code hr inProgram outP wp letterCup
      couponOutL tabC tabF Ds ν pl hT hprobes typed hlabels hLC hshapes hcapR hTin hact1 couponLettersL hletters v hv
      recipe hk (hnd' v hv) b _ (hEo v hv recipe hk b hB) (hmk v hv) (htabs v hv recipe hk)
      (hrank v hv) (hslo v hv recipe hk b hB) (hstartCo v hv recipe hk b hB)
      hW (hrd v hv) (hretO v hv recipe hk b hB)

end Route

end SymPlGH.Record.Direct
