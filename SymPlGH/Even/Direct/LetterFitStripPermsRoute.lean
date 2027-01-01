module

public import SymPlGH.Even.Direct.LetterFitStripPerms
public import SymPlGH.Even.Direct.LetterFitRoute
public import SymPlGH.Even.Direct.Route.RouteCutRails
public import SymPlGH.Even.Direct.Route.RouteDecoClosed
public import SymPlGH.Even.Direct.Typed.TypedWordProgram
public import SymPlGH.Even.Direct.Typed.TypedTableLinks

/-!
# The permutations of the letters of the strip values at the route

Lemma 14.37 (at a strip, the two runs of the far word), with
Lemma 14.37.

A strip entry of the island cores reads the far word and its dual (`coreAt_sl_letters`) on the enlarged leg of its
strand (`coreAt_sl_leg`): its target is the far word, the leg and the dual of the far word. The letters of the strands
have the trivial permutation and a dual letter the inverse permutation, so the letters read by a strip and its output
word both have the trivial permutation (`routeStrip_wordPerm`). With the letter fit of the compact oracle at the route
(`routeLetterFit`) and the closed expansion of the decorated replay (`routeDeco_compileC_closed`), the letters of the
oracle value at every strip have the permutation of its output word (`routeLetterFit_stripPerm`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted
  FieldReaderCycle SymPlGH.NativeOwner
open PlanarCounting.Statement (ExactFieldPresentation)

/-- **The expansion of a table node is its entry.** -/
theorem table_of_expandVars {n : ℕ} {S : CouponSignature n} {X : CompressedExpansion S} {ws : WordProgram} {l : ℕ}
    {s t : ℕ × Bool} {E : Σ u v, OExpr S u v} {ps : List ℕ}
    (h : CExpr.expandVars X ws (.table l s t) = some (E, ps)) :
    ∃ e, X.table l (portWordAt ws s) (portWordAt ws t) = some e ∧ E = ⟨_, _, e⟩ := by
  simp only [CExpr.expandVars, Option.map_eq_some_iff, Prod.mk.injEq] at h
  obtain ⟨e, he, hE, -⟩ := h
  exact ⟨e, he, hE.symm⟩

/-! ## The strip entries of the island cores -/

section Cores

variable {L : ExactFieldPresentation} [StarRing L.K] {κ : RouteKeyData (K := L.K)} {dimOf : ℕ → ℕ}
  {C : EvenDatumCore L.K L.complexEmbedding κ.names dimOf} {f : ℂ → L.K} {conj : L.K →+* L.K}
  {nodup : κ.names.Nodup} {T : ReplayTable L.K} {rotIdx : Bool → Letter → Fin C.coupons}
  {rotIn : ∀ s z, (C.couponWords (rotIdx s z)).1.map C.lo = [C.lo z, C.lo (T.L.strand s, true)]}
  {rotOut : ∀ s z, (C.couponWords (rotIdx s z)).2.map C.lo = [C.lo (T.L.strand s, true), C.lo z]}
  {line : Fin (C.datum f conj).letters → Bool} {ℓ₀ : Fin (C.datum f conj).letters} (H : RouteCoupons κ (T := T) C)

/-- **A strip entry of the island cores reads on the enlarged leg of its strand** (Lemma 14.37). -/
theorem coreAt_sl_leg
    {dlAt : ∀ (s : Bool) (Z : Word), Option (OExpr (C.datum f conj).signature
      (([(T.L.strand s, true)] ++ (Z ++ [(T.L.strand s, false)])).map C.lo) (Z.map C.lo))}
    {clAt : Bool → ℕ → (u v : Word) → Option (OExpr (C.datum f conj).signature (u.map C.lo) (v.map C.lo))}
    {sh : Bool} {us vs : Word} {e : OExpr (C.datum f conj).signature (us.map C.lo) (vs.map C.lo)}
    (he : H.coreAt f conj nodup (slAtOf C f conj nodup T rotIdx rotIn rotOut line ℓ₀) dlAt clAt (.sl sh) us vs =
      some e) :
    us = enlargedLegWord (T.L.strand sh) := by
  simp only [RouteCoupons.coreAt] at he
  by_cases h : us = enlargedLegWord (T.L.strand sh) ∧ vs = RouteCoupons.farWordOf vs ++
      (enlargedLegWord (T.L.strand sh) ++ WordNode.dualWord (RouteCoupons.farWordOf vs))
  · exact h.1
  · rw [dite_eq_right h] at he
    cases he

end Cores

/-! ## The route -/

section Route

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]

/-- **The letters read by a strip of the route and its output word have the trivial permutation** (Lemma 14.37): the
strip reads the far word and its dual on the enlarged leg of its strand, whose letters have the trivial permutation, a
dual letter having the inverse permutation. -/
theorem routeStrip_wordPerm {H : Type} [Group H] {RT : RecordDatum (routeLetters X).K}
    (TL : LiftedLetters RT ((routeDatumAt X (routeTyping X)).datum (rangeSection (routeLetters X).K)
      (starRingEnd (routeLetters X).K.K)).letters H)
    (hmate : ∀ y, TL.σ (loD (routeDatumAt X (routeTyping X)) (rangeSection (routeLetters X).K)
      (starRingEnd (routeLetters X).K.K) (dualLetter y)) = (TL.σ (loD (routeDatumAt X (routeTyping X))
        (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K) y))⁻¹)
    (hA : ∀ s, TL.σ (loD (routeDatumAt X (routeTyping X)) (rangeSection (routeLetters X).K)
      (starRingEnd (routeLetters X).K.K) ((routeTable X (routeTyping X)).L.strand s, true)) = 1)
    (hA' : ∀ s, TL.σ (loD (routeDatumAt X (routeTyping X)) (rangeSection (routeLetters X).K)
      (starRingEnd (routeLetters X).K.K) ((routeTable X (routeTyping X)).L.strand s, false)) = 1)
    (ws : WordProgram) {l : ℕ} {a b : ℕ × Bool}
    {E : Σ u v, OExpr ((routeDatumAt X (routeTyping X)).datum (rangeSection (routeLetters X).K)
      (starRingEnd (routeLetters X).K.K)).signature u v} {ps : List ℕ} (hst : routeStripL X l = true)
    (hE : CExpr.expandVars ((routeDatumAt X (routeTyping X)).routeExpansion (rangeSection (routeLetters X).K)
      (starRingEnd (routeLetters X).K.K) (routeRail X) (routeTableSide X).table) ws (.table l a b) = some (E, ps)) :
    wordPerm TL.σ (Expr.readLetters E.2.2) =
      EvenProg.outPC TL ((routeDatumAt X (routeTyping X)).routeExpansion (rangeSection (routeLetters X).K)
        (starRingEnd (routeLetters X).K.K) (routeRail X) (routeTableSide X).table) ws (.table l a b) := by
  obtain ⟨sh, hk⟩ := routeStripL_sl X l hst
  obtain ⟨e, he, rfl⟩ := table_of_expandVars hE
  have he' : (routeTableSide X).table l (portWordAt ws a) (portWordAt ws b) = some e := he
  rw [routeTableSide_table, RouteCoupons.routeCoreTable_of_some _ _ _ _ _ _ _ _ _ _ _ _ hk] at he'
  obtain ⟨F, hv, hr⟩ := coreAt_sl_letters (L := (routeLetters X).K) _ he'
  have hu := coreAt_sl_leg (L := (routeLetters X).K) _ he'
  have hr' : Expr.readLetters e = (F ++ WordNode.dualWord F).map (loD (routeDatumAt X (routeTyping X))
      (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K)) := hr
  have hdual := wordPerm_dualWord (T := TL) (lo := loD (routeDatumAt X (routeTyping X))
    (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K)) hmate F
  have hleg : wordPerm TL.σ ((portWordAt ws a).map (loD (routeDatumAt X (routeTyping X))
      (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K))) = 1 := by
    rw [hu]
    show wordPerm TL.σ [loD (routeDatumAt X (routeTyping X)) (rangeSection (routeLetters X).K)
        (starRingEnd (routeLetters X).K.K) ((routeTable X (routeTyping X)).L.strand sh, true),
      loD (routeDatumAt X (routeTyping X)) (rangeSection (routeLetters X).K)
        (starRingEnd (routeLetters X).K.K) ((routeTable X (routeTyping X)).L.strand sh, true),
      loD (routeDatumAt X (routeTyping X)) (rangeSection (routeLetters X).K)
        (starRingEnd (routeLetters X).K.K) ((routeTable X (routeTyping X)).L.strand sh, false)] = 1
    rw [wordPerm_cons, wordPerm_cons, wordPerm_cons, wordPerm_nil, hA sh, hA' sh]
    simp only [one_mul]
  show wordPerm TL.σ (Expr.readLetters e) =
    wordPerm TL.σ ((portWordAt ws b).map (loD (routeDatumAt X (routeTyping X)) (rangeSection (routeLetters X).K)
      (starRingEnd (routeLetters X).K.K)))
  rw [hr', hv, List.map_append, List.map_append, List.map_append, wordPerm_append, wordPerm_append, wordPerm_append,
    hdual, hleg, mul_one, inv_mul_cancel]

end Route

end SymPlGH.Record.Direct
