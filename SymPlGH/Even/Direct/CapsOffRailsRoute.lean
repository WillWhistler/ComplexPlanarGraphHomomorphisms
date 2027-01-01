module

public import SymPlGH.Even.Direct.CapsOffRailsC
public import SymPlGH.Even.Direct.NodesLiveRoute
public import SymPlGH.Even.Direct.Route.RouteShapesFinal
public import SymPlGH.Even.Direct.CompletedOwnerSegs
public import SymPlGH.Even.Direct.Route.RouteCutReps
public import SymPlGH.Even.Direct.NodeTurnsState

/-!
# The caps of the compressed expression of the route close words off the rails

See Section 14 (the old names lie below the two strands).

At the respelled terminal state of the route, in the decorated replay of the route, the compressed expression has its
caps outside the island cores off the rails (`routeCompress_capsOffRailsC`): the owners of the respelled state have
their caps outside the cores off the rails (`RouteOwnerShapes.capsOff_respell`), the compiled word of a cap of an owner
is the word of the owner (`routeDeco_capWord`), the coupon nodes hold no cap, and the words of the ribbons of the rows
are old letters, off the rails (`routeDeco_ribOff`, `routeRail_old`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted
  FieldReaderCycle SymPlGH.NativeOwner
open PlanarCounting.Statement (ExactFieldPresentation)

section Close

variable {L : ExactFieldPresentation} [StarRing L.K] {T : ReplayTable L.K} {κ : RouteKeyData (K := L.K)}
  {dimOf : ℕ → ℕ} {C : EvenDatumCore L.K L.complexEmbedding κ.names dimOf} (H : RouteCoupons κ (T := T) C)
  (f : ℂ → L.K) (conj : L.K →+* L.K)

/-- **A closure coupon of the route is a table of list `1` with no reader** (Section 14: the outputs of the island
core coupons lie on the physical rails): a closure label is the label of an island core coupon, apart from the
transport label and the charts, so it has list `1` and no fresh output. -/
theorem couponExpr_routeClose {l : ℕ} (hl : T.coreClose l = true) (ws : WordProgram) (s t : ℕ) :
    couponExpr (H.routeCoreNodeTables f conj T.transportLabel T.islandLabel) ws l s t =
      .table l (s, false) (t, false) := by
  obtain ⟨sd, ch, hch, rfl⟩ := (T.coreClose_iff l).mp hl
  obtain ⟨-, -, -, -, htr, -, hst⟩ := T.islandLabel_apart (.cl (T.L.strand sd) 0 ch)
  refine couponExpr_of_none ?_ ?_
  · rw [RouteCoupons.routeCoreNodeTables_listOne]
    refine decide_eq_true (List.mem_append_right _ (List.mem_map.mpr ⟨(coreLabel T T.islandLabel (.cl sd ch),
      .cl sd ch), List.mem_map.mpr ⟨.cl sd ch, ?_, rfl⟩, rfl⟩))
    unfold coreKinds
    refine List.mem_flatMap.mpr ⟨sd, by cases sd <;> simp, List.mem_append_right _ (List.mem_map.mpr ⟨ch, hch, rfl⟩)⟩
  · unfold freshReadOf
    rw [ite_eq_right]
    intro hany
    obtain ⟨b, hb, hbt⟩ := List.any_eq_true.mp hany
    have hfalse := routeFreshFlags_apart T T.transportLabel (routeCoreOf T T.islandLabel) htr (fun s => (hst s).2.2)
      _ _ b hb
    rw [hfalse] at hbt
    cases hbt

end Close

section Route

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]

/-- **The words of the ribbons of the respelled terminal state are off the rails**, in both orientations (Section 14):
they are old letters in the decorated replay of the route. -/
theorem routeDeco_ribOff {p : MacroState} (hT : TerminalState (routeTable X (routeTyping X)) p)
    (hprobes : ∀ q ∈ p.probes, q.Within p.1.1.length) :
    ∀ v ∈ (respellState p).1.2.2, ∀ q ∈ v.2, ∀ b, ∀ a ∈ portWordAt ((routeDeco X p).words (respellState p))
      ((routeDeco X p).addrOf (respellState p) q.1, b), routeRail X a = false := by
  intro v hv q hq b a ha
  refine routeRail_old X a ?_
  have hT' := respellState_terminal (routeTable X (routeTyping X)) p hT hprobes
  have hrib := hT'.wellFormed.ports _ hv q hq
  unfold portWordAt at ha
  dsimp only at ha
  rw [routeDeco_ribbonWord X p hT'.history hrib] at ha
  split_ifs at ha
  · obtain ⟨b', hb', hbx⟩ := mem_dualWord_fst ha
    rw [← hbx]
    exact hT'.oldLetters q.1 hrib b' hb'
  · exact hT'.oldLetters q.1 hrib a ha

/-- **The compiled word of a cap of an owner of the respelled state is the word of the owner** (Lemma 14.34): a cap word
of an owner recipe is a recipe word, and the decorated replay carries the labelled recipe words. -/
theorem routeDeco_capWord {p : MacroState} {v : MacroVertex} (hv : v ∈ (respellState p).1.2.2)
    {r : SymPlGH.Record.Direct.Expr} (hr : v.1 = .inr r) {core : ℕ → Bool} {w : ℕ} (hw : w ∈ r.capsOut core) :
    portWordAt ((routeDeco X p).words (respellState p)) ((routeDeco X p).raOf (respellState p) w, false) =
      (respellState p).1.1.word w := by
  have hwa : w ∈ recipeAddrs (respellState p) := by
    unfold recipeAddrs
    rw [List.mem_dedup, List.mem_flatMap]
    refine ⟨v, hv, ?_⟩
    rw [hr]
    exact Expr.capAddrs_sub r w (Expr.capsOut_sub r w hw)
  show (eraseDecorated (compressDeco (derivedProg fun _ => routeRecipeDatum X p) wrapperAddr (respellState p))).word
      (derivedRa (fun _ => routeRecipeDatum X p) (respellState p) w) = _
  rw [← word_eraseDecorated, word_derivedRa (fun _ => routeRecipeDatum X p) (respellState p) hwa, List.map_map]
  exact map_fst_recipeLabelled _ _ _

/-- **The caps of the compressed expression of the respelled terminal state of the route outside its island cores close
words off the rails** (Section 14), in the decorated replay of the route, at an island test
passing every composite headed by a closure coupon of the route. -/
theorem routeCompress_capsOffRailsC {p : MacroState} (hT : TerminalState (routeTable X (routeTyping X)) p)
    (hprobes : ∀ q ∈ p.probes, q.Within p.1.1.length) (hs : routeShapes X p) (closeL : ℕ → Bool)
    (hclose : ∀ l, (routeTable X (routeTyping X)).coreClose l = true → closeL l = true) :
    CExpr.CapsOffRailsC (isIslandC closeL) ((routeDeco X p).words (respellState p)) (routeRail X)
      (compressReplayC (routeEx X) (routeTableSide X).NT (routeTable X (routeTyping X)) (routeDeco X p).progOf
        (routeDeco X p).addrOf (routeDeco X p).raOf
        (cutCapsOf (routeTableSide X).NT (routeDeco X p).progOf (routeDeco X p).addrOf (routeDeco X p).raOf
          (routeDeco X p).cutsAt) (respellState p)) := by
  have hcaps := hs.capsOff_respell hT.wellFormed.recipes
  refine capsOffRailsC_compressReplayC _ _ _ _ _ _ _ _ _ _ ?_ (routeDeco_ribOff X hT hprobes)
  intro v hv
  refine capsOffRailsC_withReads _ _ _ _ _ _ _ _ _ _ ?_
  obtain ⟨kind, row⟩ := v
  cases kind with
  | inl l =>
      show CExpr.CapsOffRailsC (isIslandC closeL) _ (routeRail X)
        (nodeExpr (routeTableSide X).NT (routeTable X (routeTyping X)) (respellState p).1.1
          ((routeDeco X p).words (respellState p)) ((routeDeco X p).addrOf (respellState p))
          ((routeDeco X p).raOf (respellState p)) (.inl l, row))
      unfold nodeExpr
      dsimp only
      split_ifs
      · rw [routeTableSide_listOneNode X]
        trivial
      · split
        · exact Or.inr ⟨trivial, Or.inr ⟨trivial, trivial⟩⟩
        · trivial
  | inr r =>
      exact capsOffRailsC_recipeC (isIslandC closeL) _ (routeRail X) (routeTable X (routeTyping X)).coreClose
        (respellState p).1.1 (routeTableSide X).NT _ _ (fun l _ _ g hl => by
          show isIslandC closeL (.comp (couponExpr ((routeCouponsAt X (routeTyping X)).routeCoreNodeTables
            (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K)
            (routeTable X (routeTyping X)).transportLabel (routeTable X (routeTyping X)).islandLabel) _ l _ _) g) = true
          rw [couponExpr_routeClose _ _ _ hl]
          exact hclose l hl) r
        (fun w hw a ha => by rw [routeDeco_capWord X hv rfl hw] at ha; exact ha)
        (hcaps _ hv r rfl)

end Route

end SymPlGH.Record.Direct
