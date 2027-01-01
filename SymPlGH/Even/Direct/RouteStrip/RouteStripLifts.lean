module

public import SymPlGH.Even.Direct.RouteStrip.RouteStripKeysOne
public import SymPlGH.Even.Direct.LetterFitStripPermsRoute
public import SymPlGH.Even.Direct.RouteWalk.RouteWalkPairs

/-!
# The lifts and the lengths of the strip values of the route

See Lemmas 14.36 and 14.37, at the lifts of the letters
(Lemma 14.37).

The entry of a strip of the route is the read gate of a far word `F` on the enlarged leg of its strand, so its target
is `F`, the leg and the dual of `F`, its letters are those of `F` and its dual, and its output word has the trivial
permutation. With the letter fit and the lifts of the route at the word nodes, the lifts of the turn coordinates of a
strip run from its right lift and the letters of its value fill the target around the source (`routeStrips_pre`):
the premise `hpre` of `CutGraph.routeStrips_stripPairW`, from the letter fit and the lifts of the route walk.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted
  FieldReaderCycle SymPlGH.NativeOwner SymPlGH.Algorithm.Bands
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

set_option quotPrecheck false in
local notation "XE" => (routeDatumAt X (routeTyping X)).routeExpansion (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routeRail X) (routeTableSide X).table

set_option quotPrecheck false in
local notation "LOD" => loD (routeDatumAt X (routeTyping X)) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K)

/-- **The values of the strips of the route run their lifts from the right lift and fill the targets around the
sources** (Lemma 14.37; the premise `hpre` of `wordNodesFit_stripPairW`): at
every strip table of an expression of the route with an expansion, the entry is the read gate of a far word `F` on
the enlarged leg of its strand, so its target is `F`, the leg and the dual of `F`; when the turn coordinates are the
reader slots of the entries at the strips (`hwp`), carry the readers of the letters of the values (`hfit`) and have
the lifts of the route (`hnl`), the strips being no leaves (`hleaf`), the letters of the value are those of `F` and
its dual, the output word has the trivial permutation, so the lifts run from the right lift, and the letters of the
value fill the target around the source. -/
theorem routeStrips_pre {H : Type} [Group H] {RT : RecordDatum (routeLetters X).K}
    (TL : LiftedLetters RT ((routeDatumAt X (routeTyping X)).datum (rangeSection (routeLetters X).K)
      (starRingEnd (routeLetters X).K.K)).letters H)
    (hmate : ∀ y, TL.σ (LOD (dualLetter y)) = (TL.σ (LOD y))⁻¹)
    (hA : ∀ s, TL.σ (LOD ((routeTable X (routeTyping X)).L.strand s, true)) = 1)
    (hA' : ∀ s, TL.σ (LOD ((routeTable X (routeTyping X)).L.strand s, false)) = 1)
    (ws : WordProgram)
    (wp : CExpr ((routeDatumAt X (routeTyping X)).datum (rangeSection (routeLetters X).K)
      (starRingEnd (routeLetters X).K.K)).signature → List ℕ) (P : DecoProgram)
    (Tm : List (ℕ × DecoSel ((routeDatumAt X (routeTyping X)).datum (rangeSection (routeLetters X).K)
      (starRingEnd (routeLetters X).K.K)) ℕ)) (val : ℕ → RT.Perms) (isLeaf : ℕ → Bool)
    (hleaf : ∀ l, routeStripL X l = true → isLeaf l = false)
    (c : CExpr ((routeDatumAt X (routeTyping X)).datum (rangeSection (routeLetters X).K)
      (starRingEnd (routeLetters X).K.K)).signature)
    {E₀ : Σ u v, OExpr ((routeDatumAt X (routeTyping X)).datum (rangeSection (routeLetters X).K)
      (starRingEnd (routeLetters X).K.K)).signature u v} {ps₀ : List ℕ}
    (hE₀ : CExpr.expandVars XE ws c = some (E₀, ps₀))
    (hwp : ∀ l a b (E : Σ u v, OExpr ((routeDatumAt X (routeTyping X)).datum (rangeSection (routeLetters X).K)
      (starRingEnd (routeLetters X).K.K)).signature u v) ps, CExpr.expandVars XE ws (.table l a b) = some (E, ps) →
        routeStripL X l = true → wp (.table l a b) = readSlots E.2.2)
    (hfit : WordNodesFit TL XE ws (fun _ J off => NodeLetterFit XE ws wp Tm P J off) 1 c 0)
    (hnl : WordNodesFit TL XE ws (RouteNodeLifts TL XE ws wp P Tm val isLeaf) 1 c 0) :
    WordNodesFit TL XE ws (fun ρ J off => ∀ l a b, J = .table l a b → routeStripL X l = true →
      ((slotLiftsC TL XE ws wp (EvenProg.outPC TL XE ws) 1 c).getD off []).take
          (decoSelLetters (XE).letterOf P ((Tm.lookup off).getD (.lit []))).length =
        runLifts ρ ((decoSelLetters (XE).letterOf P ((Tm.lookup off).getD (.lit []))).map TL.σ) ∧
      (decoSelLetters (XE).letterOf P ((Tm.lookup off).getD (.lit []))).length + (portWordAt ws a).length =
        (portWordAt ws b).length) 1 c 0 := by
  have hbr := wordNodesFit_nodeSlotLifts (T := TL) XE ws wp (slotLiftsC TL XE ws wp (EvenProg.outPC TL XE ws) 1 c)
    (nWord c) c 1 0 (fun k _ => by rw [Nat.zero_add]) (by rw [Nat.zero_add])
  refine WordNodesFit.mono (fun ρ J off h => ?_) 1 c 0
    (WordNodesFit.and 1 c 0 (WordNodesFit.and 1 c 0 (WordNodesFit.and 1 c 0
      (wordNodesFit_expands TL XE ws c 1 0 hE₀) hfit) hnl) hbr)
  obtain ⟨⟨⟨⟨E, ps, hE⟩, hf⟩, hn⟩, hb, -⟩ := h
  intro l a b hJ hsl
  subst hJ
  obtain ⟨sh, hk⟩ := routeStripL_sl X l hsl
  obtain ⟨e, he, rfl⟩ := table_of_expandVars hE
  have he' : (routeTableSide X).table l (portWordAt ws a) (portWordAt ws b) = some e := he
  rw [routeTableSide_table, RouteCoupons.routeCoreTable_of_some _ _ _ _ _ _ _ _ _ _ _ _ hk] at he'
  obtain ⟨F, hv, hr⟩ := coreAt_sl_letters (L := (routeLetters X).K) _ he'
  have hu := coreAt_sl_leg (L := (routeLetters X).K) _ he'
  have hlet : decoSelLetters (XE).letterOf P ((Tm.lookup off).getD (.lit [])) = (F ++ WordNode.dualWord F).map LOD :=
    (decoSelLetters_of_nodeLetterFit XE ws wp Tm P hf hE (hwp l a b _ ps hE hsl)).trans hr
  have hout : wordPerm TL.σ (outLettersC XE ws (.table l a b)) = 1 := by
    show wordPerm TL.σ ((portWordAt ws b).map LOD) = 1
    have hdual := wordPerm_dualWord (T := TL) (lo := LOD) hmate F
    rw [hv, hu, List.map_append, List.map_append, wordPerm_append, wordPerm_append, hdual]
    show (wordPerm TL.σ (F.map LOD))⁻¹ * wordPerm TL.σ [LOD ((routeTable X (routeTyping X)).L.strand sh, true),
      LOD ((routeTable X (routeTyping X)).L.strand sh, true),
      LOD ((routeTable X (routeTyping X)).L.strand sh, false)] * wordPerm TL.σ (F.map LOD) = 1
    rw [wordPerm_cons, wordPerm_cons, wordPerm_cons, wordPerm_nil, hA sh, hA' sh]
    simp only [mul_one, inv_mul_cancel]
  refine ⟨?_, ?_⟩
  · have hnl' := hn.2 (by simp only [leafFlagOf]; exact hleaf l hsl)
    have hρ : leftLift TL.σ (outLettersC XE ws (.table l a b)) ρ = ρ := by
      unfold leftLift
      rw [hout, inv_one, one_mul]
    rw [hρ] at hnl'
    rw [hb]
    exact hnl'
  · rw [hlet, hv, hu]
    simp only [List.map_append, List.length_append, List.length_map, length_dualWord]
    omega

end Route

end SymPlGH.Record.Direct
