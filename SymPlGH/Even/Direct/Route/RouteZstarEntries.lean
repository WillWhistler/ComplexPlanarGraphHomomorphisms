module

public import SymPlGH.Even.Direct.Route.RouteKindCover
public import SymPlGH.Even.Direct.Route.RouteFinalLetters
public import SymPlGH.Even.Direct.Route.RouteFinalLetterLabels
public import SymPlGH.Even.Direct.Route.RouteZstarGate
public import SymPlGH.Even.Direct.TD.TDReturnsDual
public import SymPlGH.Even.Direct.Route.Notation

/-!
# The letters of the carried positions of the route at the gate

Lemmas 14.34, 14.36 and 14.37. The premises of the gate of the carried positions
(`routeZstarGateP_run_iff`) on the letters at the carried entries of the compiled state of the route: every entry reads
a letter at a variable of that letter or its dual (`routeFinalW_letterKinds`, from `routeFinalW_kindIn`), the letter
carries the label of the node of the entry (`routeFinalW_labels`, from `labelAt_decoFinalW`), the word of the node has
at most one letter (`routeFinalW_labels`, from `oneLetter_decoFinalW`), the program is plain (`routeProg_plain`), and
the letters and their duals are typed alike at the typed datum (`sortsDualShift_of_inputs`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record SymPlGH.CopyPartition SymPlGH.Even.Record
  SymPlGH.TwoSorted FieldReaderCycle
open PlanarCounting.Statement (ExactFieldPresentation)

section Generic

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  (T : LiftedLetters RT R₀.letters H) (lo : Letter → Fin R₀.letters) (tl : Letter → H → Letter)
  (loT : Letter → Fin RT.letters) {A : H → Matrix RT.Reg RT.Reg L.K} {act : H → RT.Perms → RT.Perms}
  {hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a}
  {τ : H → Equiv.Perm (Σ s, Fin (RT.slots s))} (hτ : SlotTwist T A act R₀.readerCount hreaders τ)
  (pv : ℕ → RT.Perms ⋊[actHom hτ.act hτ.mul] H) (D₀ : DecoReading R₀)
  (untyped : Fin RT.letters → Fin R₀.letters) (P : DecoProgram) (κ : ℕ → H) (st : ℕ × ℕ → H × Fin R₀.letters)

/-- **Letters and their duals are typed alike at the typed datum** (Section 14): equal sorts stay equal under
a common twist (`letterSort_mul_right_congr`) and a dual letter read after the permutation of its letter has the sort
of the letter (`letterSort_dual_lift`). -/
theorem sortsDualShift_of_inputs (hpos : ∀ a, 0 < R₀.readerCount a)
    (I : TDInputs T lo tl loT hτ pv D₀ untyped P κ st) : SortsDualShift T lo :=
  sortsDualShift_of T lo (fun _ _ _ _ v h => letterSort_mul_right_congr hτ hpos v h)
    (fun x c => letterSort_dual_lift T lo tl loT hτ pv D₀ untyped P κ st I x c)

end Generic

section Route

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  (tabVOf : MacroState → MacroVertex → ℕ → ℕ → ℕ → List AccTerm → List AccTerm →
    Option (DecoSel (routeRd X) AccTerm))

open scoped Notation.𝔇 Notation.𝔭 Notation.𝓷𝓽 Notation.𝒯 Notation.𝒲 Notation.calP Notation.𝓢 Notation.𝓐 Notation.𝓡𝓐
  Notation.𝓒 Notation.𝒦 Notation.𝒸𝓌ₒ Notation.𝒸𝓋ₒ Notation.𝒩 Notation.𝒻𝒲 Notation.𝒞𝓡
set_option hygiene false in
local notation "𝒻𝒲ᵣ" => finalW (routeEx X) (routeTableSide X).NT (routeTable X (routeTyping X))
  (routeDeco X p).progOf (routeDeco X p).addrOf (routeDeco X p).raOf (decoCapOf (routeTableSide X).NT (routeDeco X p))
  (routeDeco X p).segsOf (routeDeco X p).entOf (decoNodePorts (routeTableSide X).NT (routeDeco X p))
  (decoNodeTurns (routeTableSide X).NT (routeDeco X p)
    (routeTabVOf hpos (routeEx X) (routeDeco X p).progOf (routeDeco X p).addrOf (routeDeco X p).segsAt
      (routeTable X (routeTyping X)).transportLabel
      (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)
      (stripLetterVal (routeDeco X p).segsAt)) (routeRail X))
  (decoNodeCarried (routeEx X) (routeTableSide X).NT (routeTable X (routeTyping X)) (routeDeco X p)) (respellState p)

/-- **The carried entries of the compiled state of the route read letters at variables of those letters or their
duals** (Section 12), at the compiled expression (`routeFinalW_kindIn`, `finalW_fst`). -/
theorem routeFinalW_letterKinds {p : MacroState} (hT : TerminalState (routeTable X (routeTyping X)) p)
    (hprobes : ∀ q ∈ p.probes, q.Within p.1.1.length)
    (typed : p.RouteTyped (routeTable X (routeTyping X)) (routeTyping X))
    (hlabels : OwnerLabels (routeTableSide X).NT.listOne (letterSrcAt (routeTable X (routeTyping X)).transportLabel
      (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) p)
    (hLC : LabelComponents (routeTable X (routeTyping X)) (routeTableSide X).NT.listOne
      (letterSrcAt (routeTable X (routeTyping X)).transportLabel
        (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) p)
    (hpos : ∀ a, 0 < (routeRd X).readerCount a) :
    ∀ e ∈ (𝒻𝒲).2.2.2, ∃ t', (decoWordAt 𝒫 e.2.1.1 e.2.1.2.2)[e.2.1.2.1]? = some t' ∧
      LetterKindIs (routeEx X).letterOf ((CExpr.varKinds 𝒞𝓡)[e.2.2]?) t' := by
  intro e he
  have h := routeFinalW_kindIn X tabVOf hT hprobes typed hlabels hLC hpos e he
  have hf := finalW_fst (routeEx X) (routeTableSide X).NT (routeTable X (routeTyping X)) (routeDeco X p).progOf
    (routeDeco X p).addrOf (routeDeco X p).raOf (decoCapOf (routeTableSide X).NT (routeDeco X p)) (routeDeco X p).segsOf
    (routeDeco X p).entOf (decoNodePorts (routeTableSide X).NT (routeDeco X p))
    (decoNodeTurns (routeTableSide X).NT (routeDeco X p) tabVOf (routeRail X))
    (decoNodeCarried (routeEx X) (routeTableSide X).NT (routeTable X (routeTyping X)) (routeDeco X p)) (respellState p)
  rw [← hf]
  exact h

/-- **The program of the decorated replay of the route is plain.** -/
theorem routeProg_plain (p : MacroState) : (𝒫).Plain :=
  plain_compressDeco (plain_derivedProg (fun _ => routeRecipeDatum X p) _)

/-- **A letter read at a position is the letter of the word of its node or its dual, with its label.** -/
theorem label_mem_decoWordAt {P : DecoProgram} {n i : ℕ} {b : Bool} {t' : DecoLetter}
    (ht' : (decoWordAt P n b)[i]? = some t') : ∃ t₀ ∈ P.word n, t'.2.1 = t₀.2.1 := by
  have hm := List.mem_of_getElem? ht'
  unfold decoWordAt at hm
  split_ifs at hm
  · exact ⟨t', hm, rfl⟩
  · obtain ⟨t₀, h0, rfl⟩ := List.mem_map.mp hm
    exact ⟨t₀, List.mem_reverse.mp h0, rfl⟩

/-- **The carried entries of the compiled state of the route read letters labelled by their nodes and words of at most
one letter** (Lemma 14.34): `labelAt_decoFinalW`, `oneLetter_decoFinalW`, the compiled state being that of
the oracle elimination at the reset flags and the oracle values `routeTabVOf`. -/
theorem routeFinalW_labels {p : MacroState} (hT : TerminalState (routeTable X (routeTyping X)) p)
    (hprobes : ∀ q ∈ p.probes, q.Within p.1.1.length)
    (typed : p.RouteTyped (routeTable X (routeTyping X)) (routeTyping X))
    (hlabels : OwnerLabels (routeTableSide X).NT.listOne (letterSrcAt (routeTable X (routeTyping X)).transportLabel
      (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) p)
    (hLC : LabelComponents (routeTable X (routeTyping X)) (routeTableSide X).NT.listOne
      (letterSrcAt (routeTable X (routeTyping X)).transportLabel
        (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) p)
    (hSeg : SegFacts (routeTableSide X).NT.listOne (letterSrcAt (routeTable X (routeTyping X)).transportLabel
      (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) (respellState p))
    (hF : CutGraph.PortFacts (routeTableSide X).NT.listOne (letterSrcAt (routeTable X (routeTyping X)).transportLabel
      (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) (respellState p))
    (hs : routeShapes X p) (hpos : ∀ a, 0 < (routeRd X).readerCount a) :
    (∀ e ∈ (𝒻𝒲ᵣ).2.2.2, ∀ t', (decoWordAt 𝒫 e.2.1.1 e.2.1.2.2)[e.2.1.2.1]? = some t' →
      t'.2.1 = nodeLabel (respellState p) e.2.1.1) ∧
    ∀ e ∈ (𝒻𝒲ᵣ).2.2.2, ((𝒫).word e.2.1.1).length ≤ 1 := by
  refine ⟨fun e he t' ht' => ?_, fun e he => ?_⟩
  · have hl := CutGraph.labelAt_decoFinalW (hT := hT) (hprobes := hprobes) (hSeg := hSeg) (hF := hF) (typed := typed)
      (hs := hs) hpos hlabels hLC e he
    obtain ⟨t₀, h0, h1⟩ := label_mem_decoWordAt ht'
    rw [h1]
    exact hl t₀ h0
  · exact CutGraph.oneLetter_decoFinalW (hT := hT) (hprobes := hprobes) (hSeg := hSeg) (hF := hF) (typed := typed)
      (hs := hs) hpos hlabels hLC e he

end Route

end SymPlGH.Record.Direct
