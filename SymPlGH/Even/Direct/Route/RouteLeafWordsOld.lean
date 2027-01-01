module

public import SymPlGH.Even.Direct.Route.RouteIslandLeaves
public import SymPlGH.Even.Direct.RouteCore.RouteCoreReps
public import SymPlGH.Even.Direct.Route.RouteTypingAt

/-!
# The leaves of the island cores of the route lie on words of old letters

Lemma 14.37 (the enlarged leaf `[Aᵛ] Z [A] → Z`, `Z` a word of old
letters, the input of a graft), Sections 13 and 14.

The listed types of the decoders end on the rail letter of their shore, so the prefixes of the output words of the
decoders (`routeLeafWords`) are not all words of old letters. The leaves the island cores read are: at a route-typed
state every coupon of an island label of an owner has the words of the shape of its kind (`MacroState.ListOneShaped`,
`coreShapeOf`), and the shape of a leaf `[Aᵛ] Z [A] → Z` has `Z` a word of old letters (`routeLeafWord_old`). So the
leaf nodes of the compiled respelled final states read words of old letters among the words of the decoders
(`routeOldLeafWords`, `routeOldLeafNodes_respell`), and the data of the island cores of the route at these states
(`routeIslandCReplayOld`) has its leaves on words of old letters (`routeOldLeafWords_old`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Evaluation.Odd.Record.EvenProg (SubAt)
open PlanarCounting.Statement (ExactFieldPresentation)

section Route

open SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]

set_option hygiene false in
/-- The typing of the route. -/
local notation "𝐑" => routeTyping X
set_option hygiene false in
/-- The leaf labels of the island cores of the route. -/
local notation "𝐋𝐞𝐚𝐟" => coreLeafL (routeCoreOf (routeTable X (routeTyping X))
  (routeTable X (routeTyping X)).islandLabel)

/-- **The words of the leaves of the route on old letters** (Lemma 14.37): the prefixes of the
output words of the listed
types of the decoders whose letters are old letters. -/
def routeOldLeafWords : List Word :=
  (routeLeafWords X).filter fun Z => Z.all fun y => decide (y.1 ∈ (routeTable X 𝐑).oldLetters)

/-- **The words of the leaves of the route on old letters are words of old letters.** -/
theorem routeOldLeafWords_old : ∀ Z ∈ routeOldLeafWords X, ∀ y ∈ Z, y.1 ∈ (routeTable X 𝐑).oldLetters := by
  intro Z hZ y hy
  have h := (List.mem_filter.mp hZ).2
  rw [List.all_eq_true] at h
  exact of_decide_eq_true (h y hy)

/-- **A leaf of an owner of a route-typed state reads a word of old letters** (Lemma 14.37): its label is the label
of the leaf kind of a shore, an island label, so its words have the shape of a kind of that label, which is the leaf
kind (the labels of the kinds are distinct), and the leaf shape `[Aᵛ] Z [A] → Z` has `Z` on old letters. -/
theorem routeLeafWord_old {m : MacroState} (typed : m.RouteTyped (routeTable X 𝐑) 𝐑) :
    ∀ v ∈ m.1.2.2, ∀ r, v.1 = .inr r → ∀ c ∈ recipeTriples r, 𝐋𝐞𝐚𝐟 c.1 = true →
      ∀ y ∈ m.1.1.word c.2.2, y.1 ∈ (routeTable X 𝐑).oldLetters := by
  intro v hv r hr c hc hl
  obtain ⟨sh, hs⟩ := exists_dl_of_coreLeafL _ hl
  obtain ⟨he, hk⟩ := routeCoreOf_mem hs
  obtain ⟨s', hmem⟩ := coreLabel_mem_islandLabels hk
  have h4 := (typed.2.2.2 v hv r hr c hc).2.2.2.1 s' (he ▸ hmem)
  change coreShapeOf (routeTable X 𝐑) 𝐑.types (routeTable X 𝐑).islandLabel c.1 _ at h4
  obtain ⟨k, hk', hkl, hsh⟩ := h4
  have hkk : some k = some (CoreKind.dl sh) := by
    rw [← routeCoreOf_coreLabel (routeCoreNodup X 𝐑) hk', hkl]
    exact hs
  obtain rfl := Option.some.inj hkk
  obtain ⟨Z, hZ, ht⟩ := hsh
  have h2 : m.1.1.word c.2.2 = Z := congrArg Prod.snd ht
  rw [h2]
  exact hZ

/-- **The leaves of the island cores of a respelled final state of the route read words of old letters among the
words of the decoders** (Lemma 14.37): `routeLeafNodes_respell` with the words of the leaves on
old letters (`routeLeafWord_old`), at a route-typed state whose owners read words of the program and have the shapes
of the route. -/
theorem routeOldLeafNodes_respell {p : MacroState} {decoder : ℕ → Bool} {tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ}
    {rail : Letter → Bool} {tl : ℕ} (hwf : ∀ v ∈ p.1.2.2, ∀ r, v.1 = .inr r → r.Within p.1.1.length)
    (typed : p.RouteTyped (routeTable X (routeTyping X)) (routeTyping X))
    (shapes : RouteOwnerShapes (routeTable X (routeTyping X))
      ((routeTableInputs X).tableFoldedExtraction X.fixed X.finite (route_fd X) (routeTyping X) rfl)
      (routeTableSide X).NT.listOne decoder tsrc rail tl p)
    {J : CExpr ((routeDatumAt X (routeTyping X)).datum (rangeSection (routeLetters X).K)
      (starRingEnd (routeLetters X).K.K)).signature} {q v : ℕ}
    (hJ : SubAt ((routeDatumAt X (routeTyping X)).routeC (rangeSection (routeLetters X).K)
      (starRingEnd (routeLetters X).K.K) (routeTable X (routeTyping X)) (routeRail X) (routeTableSide X).table
      (routeTableSide X).NT (respellState p)) 0 0 J q v) :
    LeafNodesAt 𝐋𝐞𝐚𝐟 (routeOldLeafWords X) (compressWords drawingProg drawingAddr (respellState p)) J := by
  refine leafNodesAt_routeC _ _ _ _ _ _ _ (respellState p) (fun _ _ _ _ => by exact trivial) ?_ hJ
  refine leafWords_respellState hwf ?_
  intro v hv r hr c hc hl
  have hw := leafWords_of_pattern (decL := fun l => decide (l ∈ (routeTable X (routeTyping X)).decoders false ++
    (routeTable X (routeTyping X)).decoders true)) typed.1 typed.2.2.1 (fun dec hdec => ⟨of_decide_eq_true hdec, ?_⟩)
    (fun v hv r hr => routeLeafPattern X (shapes v hv r hr).1) v hv r hr c hc hl
  · refine List.mem_filter.mpr ⟨hw, List.all_eq_true.mpr fun y hy => decide_eq_true ?_⟩
    exact routeLeafWord_old X typed v hv r hr c hc hl y hy
  · obtain ⟨s, hs⟩ : ∃ s, dec ∈ (routeTable X (routeTyping X)).decoders s := by
      rcases List.mem_append.mp (of_decide_eq_true hdec) with hd | hd
      · exact ⟨false, hd⟩
      · exact ⟨true, hd⟩
    exact routeTyping_listOne X (Or.inr (routeKeyData_decoders X s dec hs))

/-- **The data of the island cores of the route at the respelled final states of a replay, on the words of the leaves
on old letters** (Section 13 and Lemma 14.37):
`routeIslandC` at the words of the leaves on old letters (`routeOldLeafWords`), the leaves of the states read there
(`routeOldLeafNodes_respell`). -/
def routeIslandCReplayOld
    {laws : ((routeTD X (routeTyping X)).datum (rangeSection (routeLetters X).K)
      (starRingEnd (routeLetters X).K.K)).Laws}
    {B : Equiv.Perm (ClassVariant D DL DR C) →
      Matrix ((routeTD X (routeTyping X)).datum (rangeSection (routeLetters X).K)
        (starRingEnd (routeLetters X).K.K)).Reg ((routeTD X (routeTyping X)).datum (rangeSection (routeLetters X).K)
        (starRingEnd (routeLetters X).K.K)).Reg (routeLetters X).K.K}
    (hB1 : B 1 = 1)
    (M : MoritaLines ((routeTD X (routeTyping X)).datum (rangeSection (routeLetters X).K)
      (starRingEnd (routeLetters X).K.K)) laws)
    (hlineOld : ∀ l (a : Fin (2 * (routeKeyData X (routeTyping X)).names.length)),
      coreGood (routeTable X (routeTyping X)) a →
        lineTest M ((routeLifted (routeTD X (routeTyping X)) (rangeSection (routeLetters X).K)
          (starRingEnd (routeLetters X).K.K) (tablePerm D DL DR C X.fixed X.finite)).lo l a) = true)
    {ι : Type} (final : ι → MacroState) {decoder : ℕ → Bool} {tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ}
    {rail : Letter → Bool} {tl : ℕ}
    (hwf : ∀ x, ∀ v ∈ (final x).1.2.2, ∀ r, v.1 = .inr r → r.Within (final x).1.1.length)
    (typed : ∀ x, (final x).RouteTyped (routeTable X (routeTyping X)) (routeTyping X))
    (shapes : ∀ x, RouteOwnerShapes (routeTable X (routeTyping X))
      ((routeTableInputs X).tableFoldedExtraction X.fixed X.finite (route_fd X) (routeTyping X) rfl)
      (routeTableSide X).NT.listOne decoder tsrc rail tl (final x)) :
    RouteIslandC (routeDatumAt X (routeTyping X)) (routeTD X (routeTyping X)) (rangeSection (routeLetters X).K)
      (starRingEnd (routeLetters X).K.K) (tablePerm D DL DR C X.fixed X.finite) laws B M (routeRail X)
      (routeTableSide X).table (routeTable X (routeTyping X)) (routeTableSide X).NT
      {p | ∃ x, p = respellState (final x)} :=
  routeIslandC X hB1 M hlineOld {p | ∃ x, p = respellState (final x)} (routeOldLeafWords X) fun p hp _ _ _ hJ _ => by
    obtain ⟨x, rfl⟩ := hp
    exact routeOldLeafNodes_respell X (hwf x) (typed x) (shapes x) hJ

end Route

end SymPlGH.Record.Direct
