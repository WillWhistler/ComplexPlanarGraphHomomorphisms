module

public import SymPlGH.Even.Direct.Route.RouteNodeLinesP
public import SymPlGH.Even.Direct.Route.RouteNodeTurns
public import SymPlGH.Even.Direct.LetterFitStripPermsRoute
public import SymPlGH.Evaluation.Odd.Record.Even.EvenProbeEval

/-!
# The node of a word subdivision of the route is a line node

See Lemma 14.37 (every strip entry is the read gate of its far word, a
word of old letters, possibly empty), Lemma 13.23 (the lines of the route are the old letters), with the keys of the
typed tables at the line nodes (Lemma 14.37).

The test of the old letters reads a letter only through its datum letter, so a node whose letters have the datum
letters of a word of old letters is a line node (`tabNodeLines_of_letters_old`). A strip entry of the route exists only
on the enlarged leg and a far word of old letters (`routeStrip_table_old`); at a word subdivision whose source is
between its outer words of equal lengths, the left outer word is that far word (`routeStrip_outer_old`). So a node read
with the letters of the left outer word is a line node (`routeStrip_tabNodeLines`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Bridge SymPlGH.Core SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.TwoSorted
open SymPlGH.Record SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Summation
open SymPlGH.NativeOwner SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Even.Record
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

set_option hygiene false in
/-- The lifted letters of the route on the letters of its untyped datum. -/
local notation "𝔗" => routeLiftedU (routeTD X (routeTyping X)) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (routeDatumAt X (routeTyping X))

set_option hygiene false in
/-- The expansion of the texts of the route. -/
local notation "𝔛" => (routeDatumAt X (routeTyping X)).routeExpansion (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routeRail X) (routeTableSide X).table

variable (M : MoritaLines (routeTDatum X) (routeTD_laws X (routeTyping X)))
  (hML : M.isLine = EvenDatumCore.nameIsLine (typedNameCarriers
    (fun n => tablePerm D DL DR C X.fixed X.finite (n, false)) (routeNameSort X) (routeLabelledName X (routeTyping X))))

include hML in
/-- **A node whose letters have the datum letters of a word of old letters is a line node** (Lemma 13.23): the test of
the old letters reads a letter through its datum letter only, and a letter and its dual pass it together. -/
theorem tabNodeLines_of_letters_old (P : DecoProgram) {i : ℕ} {W : Word}
    (hW : ((P.word i).map Prod.fst).map (𝔛).letterOf = W.map (𝔛).letterOf)
    (hold : ∀ y ∈ W, y.1 ∈ (routeTable X (routeTyping X)).oldLetters) :
    TabNodeLines 𝔗 (𝔛).letterOf P (M := M) i := by
  intro y hy l
  have hm : (𝔛).letterOf y ∈ W.map (𝔛).letterOf := by
    rw [← hW]
    exact List.mem_map_of_mem hy
  obtain ⟨y', hy', he⟩ := List.mem_map.mp hm
  have g : routeOldGood X y = true := by
    have h1 := (routeOldGood_of_old X (hold y' hy')).1
    unfold routeOldGood at h1 ⊢
    rw [← he]
    exact h1
  have g' : routeOldGood X (dualLetter y) = true := by
    rw [routeOldGood_dual]
    exact g
  exact ⟨(routeLifted_isLine_iff X M hML l _).mpr (of_decide_eq_true g),
    (routeLifted_isLine_iff X M hML l _).mpr (of_decide_eq_true g')⟩

/-- **A strip entry of the route is on the enlarged leg and a far word of old letters** (Lemma 14.37): its
source is the enlarged leg of its strand, its target the far word, the leg and the dual of the far word. -/
theorem routeStrip_table_old {l : ℕ} (hsl : routeStripL X l = true) {u v : Word}
    {e : OExpr (routeRd X).signature (u.map (routeEx X).letterOf) (v.map (routeEx X).letterOf)}
    (he : (routeTableSide X).table l u v = some e) :
    ∃ (A : ℕ) (F : Word), u = enlargedLegWord A ∧ v = F ++ (u ++ WordNode.dualWord F) ∧
      ∀ y ∈ F, y.1 ∈ (routeTable X (routeTyping X)).oldLetters := by
  obtain ⟨s, hk⟩ := routeStripL_sl X l hsl
  rw [routeTableSide_table, RouteCoupons.routeCoreTable_of_some (h := hk)] at he
  simp only [RouteCoupons.coreAt] at he
  by_cases h : u = enlargedLegWord ((routeTable X (routeTyping X)).L.strand s) ∧
      v = RouteCoupons.farWordOf v ++ (enlargedLegWord ((routeTable X (routeTyping X)).L.strand s) ++
        WordNode.dualWord (RouteCoupons.farWordOf v))
  · rw [dite_eq_left h] at he
    obtain ⟨e', he', -⟩ := Option.map_eq_some_iff.mp he
    refine ⟨_, RouteCoupons.farWordOf v, h.1, ?_, slAtOf_old he'⟩
    rw [h.1]
    exact h.2
  · rw [dite_eq_right h] at he
    cases he

end Route

end SymPlGH.Record.Direct
