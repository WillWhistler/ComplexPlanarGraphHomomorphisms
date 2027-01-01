module

public import SymPlGH.Even.Direct.Route.RouteIslandLeafShapes
public import SymPlGH.Even.Direct.Route.RouteIslandAdapter
public import SymPlGH.Even.Direct.TerminalRespell

/-!
# The words of the leaves of the island cores of the route

Lemma 14.37 (the enlarged leaf `[Aᵛ] Z [A] → Z` after the decoder step at
the end of a chain), Lemma 14.34 (every owner occurrence reads its own copies of the words of
its recipe), Lemma 14.22 (fixed tables).

At a final state of the replay whose owners read words of the program, whose occurrences and owners are typed and whose
owner recipes have the shapes of the route, the leaf coupons of every island core of the compressed expression of the
respelled state read prefixes of the output words of the listed types of the decoders (`routeLeafWords`,
`routeLeafNodes_respell`):

* the leaves of the owner recipes follow decoder steps (`leafPatternOf_routeRecipeShape`) at the labels of the route:
  the leaf labels are of list `1` and lie above the host passage label (`routeLeafL_gt`), the island shapes of a leaf
  label are leaves (`routeIslandLabel_leaf`), and no decoder, old label or transport is a leaf label
  (`coreLeafL_apart`), nor an adjoint product (an old label) or the vacuum of a current (a number of the labels);
* so the output word of a leaf coupon of an owner is a prefix of the output word of a listed type of a decoder
  (`leafWords_of_pattern`);
* respelling keeps the labels of the coupons of the owners and copies their words (`leafWords_respellState`);
* the compilation reads the leaf coupons of the owners at their words (`leafNodesAt_routeC`).

At the respelled final states of a replay with these facts this gives the data of the island cores of the route
(`routeIslandCReplay`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Evaluation.Odd.Record.EvenProg (SubAt)
open PlanarCounting.Statement (ExactFieldPresentation)

/-! ## Respelling keeps the words of the leaves -/

/-- **Respelling keeps the words of the leaves of the owners** (Lemma 14.34): every coupon of an owner of the respelled
state is a coupon of an owner of the state with its label, on a copy of its words. -/
theorem leafWords_respellState {p : MacroState}
    (hwf : ∀ v ∈ p.1.2.2, ∀ r, v.1 = .inr r → r.Within p.1.1.length) {leafL : ℕ → Bool} {Zs : List Word}
    (h : ∀ v ∈ p.1.2.2, ∀ r, v.1 = .inr r → ∀ c ∈ recipeTriples r, leafL c.1 = true → p.1.1.word c.2.2 ∈ Zs) :
    ∀ v ∈ (respellState p).1.2.2, ∀ r, v.1 = .inr r → ∀ c ∈ recipeTriples r, leafL c.1 = true →
      (respellState p).1.1.word c.2.2 ∈ Zs := by
  intro v' hv' r' hr' c' hc' hl
  obtain ⟨v, hv, r, hr, c, hc, e1, -, e3, -, -⟩ := respell_triple hwf hv' hr' hc'
  rw [e3.word]
  exact h v hv r hr c hc (e1 ▸ hl)

/-! ## The leaf nodes of the compressed expression of a state -/

section Compile

variable {K' : Type} [Field K'] {e : K' →+* ℂ} {names : List ℕ} {dimOf : ℕ → ℕ}
  (C : EvenDatumCore K' e names dimOf) {L' : ExactFieldPresentation} [StarRing L'.K]
  (f : ℂ → L'.K) (conj : L'.K →+* L'.K) (T : ReplayTable L'.K) (rail : Letter → Bool)
  (table : ℕ → (u v : Word) → Option (OExpr (C.datum f conj).signature (u.map C.lo) (v.map C.lo)))
  (NT : NodeTables (C.datum f conj).signature)

/-- **The leaf nodes of every subexpression of the compressed expression of a state read the words of the leaf
coupons of its owners** (Lemma 14.37), when the node tables write no leaf node at a coupon node. -/
theorem leafNodesAt_routeC (p : MacroState) {leafL : ℕ → Bool} {Zs : List Word}
    (hNT : ∀ ws addr l row, (NT.listOneNode ws addr l row).TablesAll
      fun l _ t => leafL l = true → portWordAt (compressWords drawingProg drawingAddr p) t ∈ Zs)
    (h : ∀ v ∈ p.1.2.2, ∀ r, v.1 = .inr r → ∀ c ∈ recipeTriples r, leafL c.1 = true → p.1.1.word c.2.2 ∈ Zs)
    {J : CExpr (C.datum f conj).signature} {q v : ℕ} (hJ : SubAt (C.routeC f conj T rail table NT p) 0 0 J q v) :
    LeafNodesAt leafL Zs (compressWords drawingProg drawingAddr p) J :=
  (leafNodesAt_compressReplay (C.routeExpansion f conj rail table) NT T drawingProg drawingAddr drawingRa p leafL Zs
    hNT fun v hv r hr c hc _ hl => by
      rw [compressWords_drawingRa]
      exact h v hv r hr c hc hl).subAt hJ

end Compile

/-! ## The leaf labels of the island cores -/

/-- **A leaf label is an island label apart from the old labels, the transport and the decoders** (Lemma 14.37). -/
theorem coreLeafL_apart {K : Type} [Field K] [StarRing K] {T : ReplayTable K} {l : ℕ}
    (h : coreLeafL (routeCoreOf T T.islandLabel) l = true) :
    l ∉ T.oldLabels ∧ l ≠ T.transportLabel ∧ ∀ s, l ∉ T.decoders s := by
  obtain ⟨s, hs⟩ := exists_dl_of_coreLeafL _ h
  obtain ⟨rfl, -⟩ := routeCoreOf_mem hs
  obtain ⟨hold, -, -, -, htl, -, hst⟩ := T.islandLabel_apart (.dl (T.L.strand s) [])
  exact ⟨hold, htl, fun s' => (hst s').2.1⟩

/-! ## The leaves at the route -/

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

/-- **The words of the leaves of the route** (the fixed tables of Lemma 14.22; Lemma 14.37): the prefixes of the output
words of the listed types of the decoders of the two shores. -/
def routeLeafWords : List Word :=
  decoderLeafWords ((routeTable X (routeTyping X)).decoders false ++ (routeTable X (routeTyping X)).decoders true)
    (routeTyping X).types

/-- The shore bit of a letter is `0` or `1`. -/
theorem routeShoreBit_le (a : ℕ) : (routeTableInputs X).shoreBit a ≤ 1 := by
  unfold EvenTableInputs.shoreBit
  split <;> omega

/-- **A leaf label of the route lies above the host passage label** (Lemma 14.37): it is the island label of a leaf. -/
theorem routeLeafL_gt {l : ℕ}
    (h : coreLeafL (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel) l = true) :
    (routeTableInputs X).hostPassLabel < l := by
  obtain ⟨s, hs⟩ := exists_dl_of_coreLeafL _ h
  obtain ⟨rfl, -⟩ := routeCoreOf_mem hs
  rw [route_core_label X (routeTyping X)]
  simp only [EvenTableInputs.islandLabelAt]
  omega

/-- **The island shapes of a leaf label of the route are leaves** (Lemma 14.37): the island labels of the route are
numbered by the kind of the shape and the shore of its letter. -/
theorem routeIslandLabel_leaf (sh : IslandShape)
    (h : coreLeafL (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)
      ((routeTable X (routeTyping X)).islandLabel sh) = true) : ∃ a Z, sh = .dl a Z := by
  obtain ⟨s, hs⟩ := exists_dl_of_coreLeafL _ h
  have e := (routeCoreOf_mem hs).1.trans (route_core_label X (routeTyping X) (.dl s))
  have hs1 := Bool.toNat_le s
  cases sh with
  | cl a N ch =>
      have e' : (routeTableInputs X).islandLabelAt (8 + 2 * ch + (routeTableInputs X).shoreBit a) =
          (routeTableInputs X).islandLabelAt (6 + s.toNat) := e
      simp only [EvenTableInputs.islandLabelAt] at e'
      omega
  | cu a =>
      have e' : (routeTableInputs X).islandLabelAt ((routeTableInputs X).shoreBit a) =
          (routeTableInputs X).islandLabelAt (6 + s.toNat) := e
      simp only [EvenTableInputs.islandLabelAt] at e'
      have := routeShoreBit_le X a
      omega
  | dp a =>
      have e' : (routeTableInputs X).islandLabelAt (2 + (routeTableInputs X).shoreBit a) =
          (routeTableInputs X).islandLabelAt (6 + s.toNat) := e
      simp only [EvenTableInputs.islandLabelAt] at e'
      have := routeShoreBit_le X a
      omega
  | sl a Y =>
      have e' : (routeTableInputs X).islandLabelAt (4 + (routeTableInputs X).shoreBit a) =
          (routeTableInputs X).islandLabelAt (6 + s.toNat) := e
      simp only [EvenTableInputs.islandLabelAt] at e'
      have := routeShoreBit_le X a
      omega
  | dl a Z => exact ⟨a, Z, rfl⟩

/-- **The owner recipes of the shapes of the route have their leaves after decoder steps at the labels of the route**
(Lemma 14.37): the leaf labels of the island cores are of list `1` of the node tables of the route, and no decoder,
old label, transport, adjoint product or vacuum of a current is a leaf label. -/
theorem routeLeafPattern {decoder : ℕ → Bool} {r : SymPlGH.Record.Direct.Expr}
    (h : RouteRecipeShape (routeTable X (routeTyping X))
      ((routeTableInputs X).tableFoldedExtraction X.fixed X.finite (route_fd X) (routeTyping X) rfl)
      (routeTableSide X).NT.listOne decoder r) :
    LeafPatternOf (fun l => decide (l ∈ (routeTable X (routeTyping X)).decoders false ++
        (routeTable X (routeTyping X)).decoders true))
      (coreLeafL (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) r := by
  have hfalse : ∀ l, (coreLeafL (routeCoreOf (routeTable X (routeTyping X))
      (routeTable X (routeTyping X)).islandLabel) l = true → False) →
      coreLeafL (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel) l = false :=
    fun l hl => Bool.eq_false_iff.mpr hl
  have hlist : ∀ l, coreLeafL (routeCoreOf (routeTable X (routeTyping X))
      (routeTable X (routeTyping X)).islandLabel) l = true → (routeTableSide X).NT.listOne l = true := by
    intro l hl
    obtain ⟨s, hs⟩ := exists_dl_of_coreLeafL _ hl
    obtain ⟨rfl, hk⟩ := routeCoreOf_mem hs
    exact (routeCouponsAt X (routeTyping X)).routeCoreNodeTables_listOne_core (rangeSection (routeLetters X).K)
      (starRingEnd (routeLetters X).K.K) _ _ hk
  have hdecL : ∀ s, ∀ dec ∈ (routeTable X (routeTyping X)).decoders s,
      decide (dec ∈ (routeTable X (routeTyping X)).decoders false ++ (routeTable X (routeTyping X)).decoders true) =
        true := by
    intro s dec hd
    refine decide_eq_true ?_
    cases s
    · exact List.mem_append_left _ hd
    · exact List.mem_append_right _ hd
  have hdecLeaf : ∀ dec, decide (dec ∈ (routeTable X (routeTyping X)).decoders false ++
      (routeTable X (routeTyping X)).decoders true) = true →
      coreLeafL (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel) dec =
        false := by
    intro dec hdec
    refine hfalse dec fun hl => ?_
    rcases List.mem_append.mp (of_decide_eq_true hdec) with hd | hd
    · exact (coreLeafL_apart hl).2.2 false hd
    · exact (coreLeafL_apart hl).2.2 true hd
  have hvac : ∀ N, ((routeTableInputs X).tableFoldedExtraction X.fixed X.finite (route_fd X) (routeTyping X)
      rfl).vacuumOf N ≤ (routeTableInputs X).hostPassLabel := by
    intro N
    show (routeTableInputs X).foldVacuumOf N ≤ _
    unfold EvenTableInputs.foldVacuumOf
    split
    · exact ((routeTableInputs X).number_lt_hostPassLabel _).le
    · exact le_refl _
  exact leafPatternOf_routeRecipeShape hlist (routeIslandLabel_leaf X) hdecL hdecLeaf
    (fun l hl => hfalse l fun hl' => (coreLeafL_apart hl').1 hl)
    (hfalse _ fun hl => (coreLeafL_apart hl).2.1 rfl)
    (fun L R => hfalse _ fun hl => (coreLeafL_apart hl).1
      (((routeTableInputs X).tableFoldedExtraction X.fixed X.finite (route_fd X) (routeTyping X)
        rfl).productAdjointOld L R).1)
    (fun N => hfalse _ fun hl => absurd (hvac N) (Nat.not_le.mpr (routeLeafL_gt X hl))) h

/-- **The leaves of the island cores of a respelled final state of the route read words of the decoders**
(Lemmas 14.22, 14.34 and 14.37): at a state whose owners read words of the program, which is route-typed and whose
owner recipes have the shapes of the route, the leaf nodes of every subexpression of the compressed expression of the
respelled state read prefixes of the output words of listed types of the decoders. -/
theorem routeLeafNodes_respell {p : MacroState} {decoder : ℕ → Bool} {tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ}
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
    LeafNodesAt (coreLeafL (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel))
      (routeLeafWords X) (compressWords drawingProg drawingAddr (respellState p)) J := by
  refine leafNodesAt_routeC _ _ _ _ _ _ _ (respellState p) (fun _ _ _ _ => by exact trivial) ?_ hJ
  refine leafWords_respellState hwf ?_
  refine leafWords_of_pattern (decL := fun l => decide (l ∈ (routeTable X (routeTyping X)).decoders false ++
    (routeTable X (routeTyping X)).decoders true)) typed.1 typed.2.2.1 (fun dec hdec => ⟨of_decide_eq_true hdec, ?_⟩)
    (fun v hv r hr => routeLeafPattern X (shapes v hv r hr).1)
  obtain ⟨s, hs⟩ : ∃ s, dec ∈ (routeTable X (routeTyping X)).decoders s := by
    rcases List.mem_append.mp (of_decide_eq_true hdec) with hd | hd
    · exact ⟨false, hd⟩
    · exact ⟨true, hd⟩
  exact routeTyping_listOne X (Or.inr (routeKeyData_decoders X s dec hs))

/-- **The data of the island cores of the route at the respelled final states of a replay**
(Lemmas 14.24, 14.34 and 14.37): the data of the table with the island cores of the table
side of the route, the leaves on the words of the decoders, given the lines of the typed old letters, at final states
whose owners read words of the program, which are route-typed and whose owner recipes have the shapes of the route. -/
def routeIslandCReplay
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
  routeIslandC X hB1 M hlineOld {p | ∃ x, p = respellState (final x)} (routeLeafWords X) fun p hp _ _ _ hJ _ => by
    obtain ⟨x, rfl⟩ := hp
    exact routeLeafNodes_respell X (hwf x) (typed x) (shapes x) hJ

end Route

end SymPlGH.Record.Direct
