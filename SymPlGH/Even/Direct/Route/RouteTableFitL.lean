module

public import SymPlGH.Even.Direct.Lifted.LiftedTableFitLetters
public import SymPlGH.Even.Direct.LetterFitRoute
public import SymPlGH.Even.Direct.NodesLiveRoute
public import SymPlGH.Even.Direct.Route.RouteOwnerEntries

/-!
# The tables of list `1` of the owners of the route fit at every lift

Lemmas 14.34 and 14.37, at the typed datum (Lemma 14.24).

At the respelled terminal state of the route every table of list `1` of an owner has an entry
(`routeTableSide_entries_respell`), and its value (`routeTabVOf`) under the members of its target segments carries the
letters read by the entry (`lettersRead_routeTabVOf`). The reader of the word nodes at the typed datum reads one letter
per letter of a value (`length_tdWordReader_table`), and the creators of an owner are read off the decorations of its
target segments (`creatorsAt_self`). So the tables of list `1` of every owner fit at every lift
(`routeOwner_tableFitL`, the premise `htabFit` of the owner nodes of the route).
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
  {RT : RecordDatum (routeLetters X).K} {H : Type} [Group H] [Fintype H]
  (TL : LiftedLetters RT (routeRd X).letters H) (tl : Letter → H → Letter)
  (loT : Letter → Fin RT.letters) {A : H → Matrix RT.Reg RT.Reg (routeLetters X).K.K}
  {act : H → RT.Perms → RT.Perms}
  {hreaders : ∀ l a, RT.readerCount (TL.lo l a) = (routeRd X).readerCount a}
  {τ : H → Equiv.Perm (Σ s, Fin (RT.slots s))} (hτ : SlotTwist TL A act (routeRd X).readerCount hreaders τ)
  (pv : ℕ → RT.Perms ⋊[actHom hτ.act hτ.mul] H) (D₀ : DecoReading (routeRd X))
  (untyped : Fin RT.letters → Fin (routeRd X).letters)
  (hcount : ∀ a, (routeRd X).readerCount (untyped a) = RT.readerCount a)
  (κ : ℕ → H) (outP : CExpr (routeRd X).signature → H) (wp : CExpr (routeRd X).signature → List ℕ)
  (letterCup : ∀ a : Letter, OExpr (routeRd X).signature [] [(routeEx X).letterOf a,
    (routeEx X).letterOf (dualLetter a)])

/-- **The tables of list `1` of an owner of the route fit at every lift** (Lemmas 14.24 and 14.37): at the
respelled terminal state of the route, under the hypotheses of `routeDeco_laws`, the value of every table of list `1` of
an owner (`routeTabVOf`), read by the reader of the word nodes at the typed datum, has as many letters as the table
has turn slots, at every lift and under any members. -/
theorem routeOwner_tableFitL {p : MacroState} (hT : TerminalState (routeTable X (routeTyping X)) p)
    (hprobes : ∀ q ∈ p.probes, q.Within p.1.1.length)
    (typed : p.RouteTyped (routeTable X (routeTyping X)) (routeTyping X))
    (hlabels : OwnerLabels (routeTableSide X).NT.listOne (letterSrcAt (routeTable X (routeTyping X)).transportLabel
      (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) p)
    (hLC : LabelComponents (routeTable X (routeTyping X)) (routeTableSide X).NT.listOne
      (letterSrcAt (routeTable X (routeTyping X)).transportLabel
        (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) p)
    (hpos : ∀ a, 0 < (routeRd X).readerCount a) {v : MacroVertex} (hv : v ∈ (respellState p).1.2.2)
    {recipe : Recipe} (hr : v.1 = .inr recipe) (ev : AccTerm → RT.Perms ⋊[actHom hτ.act hτ.mul] H) (ρ : H) :
    AtAtomsL outP (routeTableSide X).NT ((routeDeco X p).words (respellState p))
      ((routeDeco X p).raOf (respellState p)) ((routeDeco X p).cutsAt (respellState p))
      ((routeDeco X p).segsAt (respellState p))
      (cwDecoOf (routeTableSide X).NT (routeDeco X p).progOf (routeDeco X p).addrOf (routeDeco X p).raOf
        (routeDeco X p).cutsAt (routeDeco X p).segsAt (routeDeco X p).memOf (respellState p) v)
      (cvDecoOf (routeTableSide X).NT (routeDeco X p).progOf (routeDeco X p).addrOf (routeDeco X p).raOf
        (routeDeco X p).cutsAt (routeDeco X p).segsAt (routeDeco X p).memOf (respellState p) v)
      (TableFitL (X := routeEx X) (ws := (routeDeco X p).words (respellState p)) (letterCup := letterCup)
        (NT := (routeTableSide X).NT) (ra := (routeDeco X p).raOf (respellState p))
        (cw := cwDecoOf (routeTableSide X).NT (routeDeco X p).progOf (routeDeco X p).addrOf (routeDeco X p).raOf
          (routeDeco X p).cutsAt (routeDeco X p).segsAt (routeDeco X p).memOf (respellState p) v)
        (tabV := routeTabVOf hpos (routeEx X) (routeDeco X p).progOf (routeDeco X p).addrOf (routeDeco X p).segsAt
          (routeTable X (routeTyping X)).transportLabel
          (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)
          (stripLetterVal (routeDeco X p).segsAt) (respellState p) v)
        (mr := rdTD TL (routeEx X).letterOf tl loT hτ pv D₀ untyped hcount ((routeDeco X p).prog (respellState p)) κ)
        (wv := tdWordReader TL (routeEx X).letterOf tl loT hτ pv D₀ untyped hcount
          ((routeDeco X p).prog (respellState p)) κ (routeEx X) ((routeDeco X p).words (respellState p)) wp outP)
        (ev := ev)) ρ recipe 0 0 [] := by
  have laws := routeDeco_laws X hT hprobes typed hlabels hLC
  have hone := (routeRecipeDatum_laws X hT hprobes typed hlabels hLC).recipes.oneLetter
  have hws : ∀ a, (((routeDeco X p).prog (respellState p)).word a).map Prod.fst =
      ((routeDeco X p).words (respellState p)).word a := fun a => word_eraseDecorated _ a
  have hsl : ∀ l sh us vs e,
      routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel l = some (.sl sh) →
      (routeTableSide X).table l us vs = some e →
        ∃ F : Word, vs = F ++ (us ++ WordNode.dualWord F) ∧
          Expr.readLetters e = (F ++ WordNode.dualWord F).map (routeDatumAt X (routeTyping X)).lo := by
    intro l sh us vs e hk he
    rw [routeTableSide_table, RouteCoupons.routeCoreTable_of_some _ _ _ _ _ _ _ _ _ _ _ _ hk] at he
    exact coreAt_sl_letters (L := (routeLetters X).K) _ he
  have hdl : ∀ l sh us vs e,
      routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel l = some (.dl sh) →
      (routeTableSide X).table l us vs = some e →
        Expr.readLetters e = vs.flatMap fun y => [(routeDatumAt X (routeTyping X)).lo y,
          (routeDatumAt X (routeTyping X)).lo (dualLetter y), (routeDatumAt X (routeTyping X)).lo (dualLetter y),
          (routeDatumAt X (routeTyping X)).lo y] := by
    intro l sh us vs e hk he
    rw [routeTableSide_table, RouteCoupons.routeCoreTable_of_some _ _ _ _ _ _ _ _ _ _ _ _ hk] at he
    exact coreAt_dl_letters (L := (routeLetters X).K) _ he
  obtain ⟨hW, -, -⟩ := laws.owners v hv recipe hr
  have hC := creatorsAt_self (routeTableSide X).NT ((routeDeco X p).words (respellState p))
    ((routeDeco X p).raOf (respellState p)) ((routeDeco X p).cutsAt (respellState p))
    ((routeDeco X p).segsAt (respellState p)) ((routeDeco X p).memOf (respellState p) v) recipe
  have hcw : cwDecoOf (routeTableSide X).NT (routeDeco X p).progOf (routeDeco X p).addrOf (routeDeco X p).raOf
      (routeDeco X p).cutsAt (routeDeco X p).segsAt (routeDeco X p).memOf (respellState p) v =
      cwAt (routeTableSide X).NT ((routeDeco X p).words (respellState p)) ((routeDeco X p).raOf (respellState p))
        ((routeDeco X p).cutsAt (respellState p)) ((routeDeco X p).segsAt (respellState p))
        ((routeDeco X p).memOf (respellState p) v) recipe 0 := by
    simp only [cwDecoOf, hr]
  have hcv : cvDecoOf (routeTableSide X).NT (routeDeco X p).progOf (routeDeco X p).addrOf (routeDeco X p).raOf
      (routeDeco X p).cutsAt (routeDeco X p).segsAt (routeDeco X p).memOf (respellState p) v =
      cvAt (routeTableSide X).NT ((routeDeco X p).words (respellState p)) ((routeDeco X p).raOf (respellState p))
        ((routeDeco X p).cutsAt (respellState p)) ((routeDeco X p).segsAt (respellState p))
        ((routeDeco X p).memOf (respellState p) v) recipe 0 := by
    simp only [cvDecoOf, hr]
  rw [hcw, hcv]
  refine atAtomsL_tableFitL_of_lettersRead outP (routeEx X) ((routeDeco X p).words (respellState p)) letterCup
    (routeTableSide X).NT ((routeDeco X p).raOf (respellState p)) ((routeDeco X p).cutsAt (respellState p))
    ((routeDeco X p).segsAt (respellState p)) ((routeDeco X p).memOf (respellState p) v) _ _ _
    ((routeDeco X p).prog (respellState p))
    (rdTD TL (routeEx X).letterOf tl loT hτ pv D₀ untyped hcount ((routeDeco X p).prog (respellState p)) κ)
    (tdWordReader TL (routeEx X).letterOf tl loT hτ pv D₀ untyped hcount ((routeDeco X p).prog (respellState p)) κ
      (routeEx X) ((routeDeco X p).words (respellState p)) wp outP) ev
    (fun ρ l s t σ => length_tdWordReader_table TL (routeEx X).letterOf tl loT hτ pv D₀ untyped hcount
      ((routeDeco X p).prog (respellState p)) κ (routeEx X) ((routeDeco X p).words (respellState p)) wp outP ρ l s t σ)
    recipe (fun c hc hL => ?_) (fun c hc _ msIn => ?_) ρ 0 0 [] hC
  · obtain ⟨hs, ht⟩ := recipeTriples_addresses recipe c hc
    have h1 : portWordAt ((routeDeco X p).words (respellState p)) ((routeDeco X p).raOf (respellState p) c.2.1,
        false) = (respellState p).1.1.word c.2.1 := routeDeco_word X hv hr hs
    have h2 : portWordAt ((routeDeco X p).words (respellState p)) ((routeDeco X p).raOf (respellState p) c.2.2,
        false) = (respellState p).1.1.word c.2.2 := routeDeco_word X hv hr ht
    rw [h1, h2]
    exact routeTableSide_entries_respell X hT hprobes typed v hv recipe hr c hc hL
  · obtain ⟨hs, ht⟩ := recipeTriples_addresses recipe c hc
    exact lettersRead_routeTabVOf hpos _ _ _ _ _ _ (respellState p) v hws (routeTableSide X).transportTableShape
      (fun _ => rfl) hsl hdl (wordsOK_atom recipe hW c.2.1 hs) (wordsOK_atom recipe hW c.2.2 ht)
      (hone v hv recipe hr c.2.2 ht)
      (fun htl => by
        obtain ⟨Xs, μ, ν, -, hb⟩ := laws.transports v hv recipe hr c hc htl
        rw [hb]
        exact List.cons_ne_nil _ _)
      (fun sh hk => laws.strips v hv recipe hr c hc (by simp only [routeStripL, decide_eq_true_eq]; exact ⟨sh, hk⟩))
      msIn _ (by simp)

end Route

end SymPlGH.Record.Direct
