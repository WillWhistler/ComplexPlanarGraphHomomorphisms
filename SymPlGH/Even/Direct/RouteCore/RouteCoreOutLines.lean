module

public import SymPlGH.Even.Direct.RouteCore.RouteCoreTensorLines

/-!
# The output words of the visits of the walk of an island core

Lemma 14.37 (the enlarged recursion: local maps, tensor products, word subdivisions between their
outer words, leaf coupons and enlarged leaves), Lemma 14.36 (a change of column at a tensor product, a bend or a
strip runs through an old word).

Every visit of the walk of an island core reached from its enlarged root meets a node of the enlarged form, a tensor
product around the child of a word subdivision, an outer identity of a word subdivision, or a table entry off the leaf
labels, the first arm of a local composite or of a word subdivision (`CoreOutAtL`, `coreOutAtL_reached`). The output
letters of the first three satisfy a condition when the words of the leaf coupons and the outer words of the word
subdivisions do (`coreOutAtL_outLetters`). So at every reached visit whose kind is not that of a first arm, the output
letters satisfy the condition (`coreReached_outLetters`), and at the route they are lines at every lift
(`routeCoreReached_lines`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Evaluation.Odd.Record SymPlGH.NativeOwner
open PlanarCounting.Statement (ExactFieldPresentation)

section Walk

variable {n : ℕ} {S : CouponSignature n} (X : CompressedExpansion S) (ws : WordProgram) (P : Fin n → Prop)
  (closeL localL stripL leafL : ℕ → Bool) (Zs : List Word)

/-- **The nodes met by the walk of an island core with the letters of their outer words** (Lemma 14.37): a node of
the enlarged form whose leaves read words of `Zs` with the outer words of its word subdivisions, the tensor product
of the outer identities around the child of a word subdivision or of the child and the right outer identity, an
outer identity, the letters of these identities satisfying the condition, or a table entry off the leaf labels; each
with an expansion. -/
def CoreOutAtL (c : CExpr S) : Prop :=
  (∃ E ps, CExpr.expandVars X ws c = some (E, ps)) ∧
    ((EnlargedC localL stripL leafL c ∧ LeafNodesAt leafL Zs ws c ∧
        ProbeWords ws (isLocalC closeL localL) (isStripC stripL) c) ∨
      (∃ w₁ C w₂, c = .tensor (.identity w₁) (.tensor C (.identity w₂)) ∧ EnlargedC localL stripL leafL C ∧
        LeafNodesAt leafL Zs ws C ∧ ProbeWords ws (isLocalC closeL localL) (isStripC stripL) C ∧
        (∀ y ∈ portWordAt ws w₁, P (X.letterOf y)) ∧ ∀ y ∈ portWordAt ws w₂, P (X.letterOf y)) ∨
      (∃ C w₂, c = .tensor C (.identity w₂) ∧ EnlargedC localL stripL leafL C ∧ LeafNodesAt leafL Zs ws C ∧
        ProbeWords ws (isLocalC closeL localL) (isStripC stripL) C ∧ ∀ y ∈ portWordAt ws w₂, P (X.letterOf y)) ∨
      (∃ w, c = .identity w ∧ ∀ y ∈ portWordAt ws w, P (X.letterOf y)) ∨
      ∃ l s t, c = .table l s t ∧ leafL l = false)

variable {X ws P closeL localL stripL leafL Zs}

theorem coreOutAtL_compL (hdisjL : ∀ l, leafL l = true → localL l = false ∧ stripL l = false) {f g : CExpr S}
    (hi : isLeafC leafL (.comp f g) = false) (h : CoreOutAtL X ws P closeL localL stripL leafL Zs (.comp f g)) :
    CoreOutAtL X ws P closeL localL stripL leafL Zs f := by
  obtain ⟨hE, h⟩ := h
  have hEf := (expands_comp_arms hE).1
  rcases h with ⟨hc, -, -⟩ | ⟨_, _, _, he, -⟩ | ⟨_, _, he, -⟩ | ⟨_, he, -⟩ | ⟨_, _, _, he, -⟩
  · cases hc with
    | @node l s t _ hl _ =>
        refine ⟨hEf, Or.inr (Or.inr (Or.inr (Or.inr ⟨l, s, t, rfl, ?_⟩)))⟩
        cases hL : leafL l
        · rfl
        · rw [(hdisjL l hL).1] at hl
          exact absurd hl Bool.false_ne_true
    | @strip l s t _ _ _ hl _ =>
        refine ⟨hEf, Or.inr (Or.inr (Or.inr (Or.inr ⟨l, s, t, rfl, ?_⟩)))⟩
        cases hL : leafL l
        · rfl
        · rw [(hdisjL l hL).2] at hl
          exact absurd hl Bool.false_ne_true
    | decLeaf hl => simp [isLeafC, decoderExpr, hl] at hi
  all_goals cases he

theorem coreOutAtL_compR (hdisj : ∀ l, stripL l = true → closeL l = false ∧ localL l = false)
    (hstrip : StripOuterLetters X ws P stripL) {f g : CExpr S} (hi : isLeafC leafL (.comp f g) = false)
    (h : CoreOutAtL X ws P closeL localL stripL leafL Zs (.comp f g)) :
    CoreOutAtL X ws P closeL localL stripL leafL Zs g := by
  obtain ⟨hE, h⟩ := h
  have hEg := (expands_comp_arms hE).2
  rcases h with ⟨hc, hL, hp⟩ | ⟨_, _, _, he, -⟩ | ⟨_, _, he, -⟩ | ⟨_, he, -⟩ | ⟨_, _, _, he, -⟩
  · cases hc with
    | @node l a b g hl hg =>
        rw [ProbeWords.eq_def] at hp
        simp only [isLocalC, hl, Bool.or_true, ↓reduceIte] at hp
        exact ⟨hEg, Or.inl ⟨hg, hL.2, hp⟩⟩
    | @strip l a b w₁ w₂ C hl hC =>
        have hloc : isLocalC closeL localL (.table l a b : CExpr S) = false := by
          simp [isLocalC, (hdisj l hl).1, (hdisj l hl).2]
        have hst : isStripC stripL (.comp (.table l a b) (.tensor (.identity w₁) (.tensor C (.identity w₂))) :
            CExpr S) = true := hl
        rw [ProbeWords] at hp
        simp only [hloc, hst, Bool.false_eq_true, ↓reduceIte] at hp
        obtain ⟨E, ps, hE'⟩ := (expands_comp_arms hE).1
        obtain ⟨h₁, h₂⟩ := hstrip l a b w₁ w₂ C hl hp.1 hE'
        exact ⟨hEg, Or.inr (Or.inl ⟨w₁, C, w₂, rfl, hC, hL.2.2.1, hp.2, h₁, h₂⟩)⟩
    | decLeaf hl => simp [isLeafC, decoderExpr, hl] at hi
  all_goals cases he

theorem coreOutAtL_tensorL {f g : CExpr S} (h : CoreOutAtL X ws P closeL localL stripL leafL Zs (.tensor f g)) :
    CoreOutAtL X ws P closeL localL stripL leafL Zs f := by
  obtain ⟨hE, h⟩ := h
  have hEf := (expands_tensor_arms hE).1
  rcases h with ⟨hc, hL, hp⟩ | ⟨w₁, C, w₂, he, -, -, -, h₁, -⟩ | ⟨C, w₂, he, hC, hLC, hpC, -⟩ | ⟨_, he, -⟩ |
    ⟨_, _, _, he, -⟩
  · cases hc with
    | tensor hf _ => exact ⟨hEf, Or.inl ⟨hf, hL.1, hp.1⟩⟩
  · cases he
    exact ⟨hEf, Or.inr (Or.inr (Or.inr (Or.inl ⟨w₁, rfl, h₁⟩)))⟩
  · cases he
    exact ⟨hEf, Or.inl ⟨hC, hLC, hpC⟩⟩
  all_goals cases he

theorem coreOutAtL_tensorR {f g : CExpr S} (h : CoreOutAtL X ws P closeL localL stripL leafL Zs (.tensor f g)) :
    CoreOutAtL X ws P closeL localL stripL leafL Zs g := by
  obtain ⟨hE, h⟩ := h
  have hEg := (expands_tensor_arms hE).2
  rcases h with ⟨hc, hL, hp⟩ | ⟨w₁, C, w₂, he, hC, hLC, hpC, -, h₂⟩ | ⟨C, w₂, he, -, -, -, h₂⟩ | ⟨_, he, -⟩ |
    ⟨_, _, _, he, -⟩
  · cases hc with
    | tensor _ hg => exact ⟨hEg, Or.inl ⟨hg, hL.2, hp.2⟩⟩
  · cases he
    exact ⟨hEg, Or.inr (Or.inr (Or.inl ⟨C, w₂, rfl, hC, hLC, hpC, h₂⟩))⟩
  · cases he
    exact ⟨hEg, Or.inr (Or.inr (Or.inr (Or.inl ⟨w₂, rfl, h₂⟩)))⟩
  all_goals cases he

/-- **The output letters of a node met by the walk of a core off the first arms satisfy the condition**
(Lemma 14.37): of a node of the enlarged form by `enlargedC_outLetters`, of the tensor products around the child of
a word subdivision from those of the child and of the outer identities, of an outer identity directly. -/
theorem coreOutAtL_outLetters (hdisj : ∀ l, stripL l = true → closeL l = false ∧ localL l = false)
    (hZ : ∀ Z ∈ Zs, ∀ y ∈ Z, P (X.letterOf y)) (hstrip : StripOuterLetters X ws P stripL) {c : CExpr S}
    (h : CoreOutAtL X ws P closeL localL stripL leafL Zs c) (hc : ∀ l s t, c = .table l s t → leafL l = true) :
    OutLettersC X ws P c := by
  rcases h.2 with ⟨hc', hL, hp⟩ | ⟨w₁, C, w₂, he, hC, hLC, hpC, h₁, h₂⟩ | ⟨C, w₂, he, hC, hLC, hpC, h₂⟩ |
    ⟨w, he, h₁⟩ | ⟨l, s, t, he, hl⟩
  · exact enlargedC_outLetters hdisj hZ hstrip hc' hL hp
  · rw [he]
    exact outLettersC_tensor (outLettersC_identity h₁)
      (outLettersC_tensor (enlargedC_outLetters hdisj hZ hstrip hC hLC hpC) (outLettersC_identity h₂))
  · rw [he]
    exact outLettersC_tensor (enlargedC_outLetters hdisj hZ hstrip hC hLC hpC) (outLettersC_identity h₂)
  · rw [he]
    exact outLettersC_identity h₁
  · rw [hc l s t he] at hl
    exact absurd hl (by decide)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {H : Type} [Group H] {readers : Fin n → ℕ} {d : ℕ}
  {mv : R.Perms → H → List (Σ a : Fin n, Fin (readers a)) → List (Σ a : Fin n, Fin (readers a))} {N q : ℕ}
  {Wk : CoreWalk R S H d mv (Fin N → Fin q)} {carries : Fin S.coupons → Bool}

/-- **Every visit of the walk of an island core meets a node with the letters of its outer words** (Lemma 14.37),
from the enlarged root with an expansion, whose leaves read words of `Zs` and which has the outer words of its word
subdivisions. -/
theorem coreOutAtL_reached (hdisj : ∀ l, stripL l = true → closeL l = false ∧ localL l = false)
    (hdisjL : ∀ l, leafL l = true → localL l = false ∧ stripL l = false)
    (hstrip : StripOuterLetters X Wk.ws P stripL) {v : CoreVisit.Of Wk} {cl U : CExpr S}
    (hU : EnlargedC localL stripL leafL U) (hUE : ∃ E ps, CExpr.expandVars X Wk.ws U = some (E, ps))
    (hL : LeafNodesAt leafL Zs Wk.ws U) (hp : ProbeWords Wk.ws (isLocalC closeL localL) (isStripC stripL) U)
    {w : CoreVisit.Of Wk} (h : CoreReached Wk leafL carries (CoreVisit.armCR Wk v cl U) w) :
    CoreOutAtL X Wk.ws P closeL localL stripL leafL Zs w.row.node := by
  induction h with
  | root => exact ⟨hUE, Or.inl ⟨hU, hL, hp⟩⟩
  | @compL p f g _ hc hni ih =>
      show CoreOutAtL X Wk.ws P closeL localL stripL leafL Zs f
      exact coreOutAtL_compL hdisjL (Bool.or_eq_false_iff.mp hni).1 (hc ▸ ih)
  | @compR p f g _ hc hni ih =>
      show CoreOutAtL X Wk.ws P closeL localL stripL leafL Zs g
      exact coreOutAtL_compR hdisj hstrip (Bool.or_eq_false_iff.mp hni).1 (hc ▸ ih)
  | @tensorL p f g _ hc ih =>
      show CoreOutAtL X Wk.ws P closeL localL stripL leafL Zs f
      exact coreOutAtL_tensorL (hc ▸ ih)
  | @tensorR p f g _ hc ih =>
      show CoreOutAtL X Wk.ws P closeL localL stripL leafL Zs g
      exact coreOutAtL_tensorR (hc ▸ ih)

/-- **The output letters of every visit of the walk of an island core off the first arms satisfy a condition**
(Lemmas 14.36 and 14.37) when the leaves of the core read words of `Zs` whose letters satisfy it and the outer words
of its word subdivisions do: the visits whose kind, read at any local and strip labels, is not that of a first arm. -/
theorem coreReached_outLetters (hdisj : ∀ l, stripL l = true → closeL l = false ∧ localL l = false)
    (hdisjL : ∀ l, leafL l = true → localL l = false ∧ stripL l = false)
    (hZ : ∀ Z ∈ Zs, ∀ y ∈ Z, P (X.letterOf y)) (hstrip : StripOuterLetters X Wk.ws P stripL) {v : CoreVisit.Of Wk}
    {cl U : CExpr S} (hU : EnlargedC localL stripL leafL U)
    (hUE : ∃ E ps, CExpr.expandVars X Wk.ws U = some (E, ps)) (hL : LeafNodesAt leafL Zs Wk.ws U)
    (hp : ProbeWords Wk.ws (isLocalC closeL localL) (isStripC stripL) U) {localK stripK : ℕ → Bool}
    {w : CoreVisit.Of Wk} (h : CoreReached Wk leafL carries (CoreVisit.armCR Wk v cl U) w)
    (hk : coreKind localK stripK leafL w.row.node ≠ .none) : OutLettersC X Wk.ws P w.row.node := by
  refine coreOutAtL_outLetters hdisj hZ hstrip (coreOutAtL_reached hdisj hdisjL hstrip hU hUE hL hp h) ?_
  intro l s t he
  rw [he] at hk
  cases hl : leafL l
  · simp [coreKind, hl] at hk
  · rfl

end Walk

/-! ## The route -/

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
  {laws : (routeTDatum X).Laws} (ML : MoritaLines (routeTDatum X) laws)
  (hML : ML.isLine = EvenDatumCore.nameIsLine (typedNameCarriers
    (fun n => tablePerm D DL DR C X.fixed X.finite (n, false)) (routeNameSort X) (routeLabelledName X (routeTyping X))))
  {H : Type} [Group H] {readers : Fin (routeRd X).letters → ℕ} {d : ℕ}
  {mv : (routeTDatum X).Perms → H → List (Σ a : Fin (routeRd X).letters, Fin (readers a)) →
    List (Σ a : Fin (routeRd X).letters, Fin (readers a))} {N q' : ℕ}
  {Wk : CoreWalk (routeTDatum X) (routeRd X).signature H d mv (Fin N → Fin q')}
  {carries : Fin (routeRd X).signature.coupons → Bool}

include hML in
/-- **The output letters of every visit of the walk of an island core of the route off the first arms are lines at
every lift** (Lemmas 14.36 and 14.37; the premise `hlines` of `RouteWalkAt.closedO_lines` at the rows of the core):
the walk of the core from its enlarged root `U` with an expansion, whose leaves read words of old letters (`Zs`) and
which has the outer words of its word subdivisions; the outer words are lines (`routeStripOuter_lines`), and so are
the old letters of the words of the leaves (`routeGood_old`). -/
theorem routeCoreReached_lines {closeL localL leafL : ℕ → Bool} {Zs : List Word}
    (hdisj : ∀ l, routeStripL X l = true → closeL l = false ∧ localL l = false)
    (hdisjL : ∀ l, leafL l = true → localL l = false ∧ routeStripL X l = false)
    (hZ : ∀ Z ∈ Zs, ∀ y ∈ Z, y.1 ∈ (routeTable X (routeTyping X)).oldLetters) {v : CoreVisit.Of Wk}
    {cl U : CExpr (routeRd X).signature} (hU : EnlargedC localL (routeStripL X) leafL U)
    (hUE : ∃ E ps, CExpr.expandVars (routeEx X) Wk.ws U = some (E, ps)) (hL : LeafNodesAt leafL Zs Wk.ws U)
    (hp : ProbeWords Wk.ws (isLocalC closeL localL) (isStripC (routeStripL X)) U) {localK stripK : ℕ → Bool}
    {w : CoreVisit.Of Wk} (h : CoreReached Wk leafL carries (CoreVisit.armCR Wk v cl U) w)
    (hk : coreKind localK stripK leafL w.row.node ≠ .none) {E : Σ u v, OExpr (routeRd X).signature u v}
    {ps : List ℕ} (hE : CExpr.expandVars (routeEx X) Wk.ws w.row.node = some (E, ps)) :
    ∀ a ∈ E.2.1, ∀ l, ML.isLine ((routeTL X).lo l a) :=
  coreReached_outLetters hdisj hdisjL
    (fun Z hZs y hy => (routeGood_old X (routeTyping X) ML hML (routePerm X) y (hZ Z hZs y hy)).1)
    (routeStripOuter_lines X ML hML Wk.ws) hU hUE hL hp h hk hE

end Route

end SymPlGH.Record.Direct
