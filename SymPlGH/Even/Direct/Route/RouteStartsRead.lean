module

public import SymPlGH.Even.Direct.Compile.CompileReadsIn
public import SymPlGH.Even.Direct.Route.RouteKindsCut

/-!
# The readers of the text of the route

Lemma 14.34 (every strand has a start with a variable of the text, a position
of the code of its reader; the physical rails have no starts of their own) and Lemma 14.37 (a start reader is applied
after the stored state, directly on the indicated letter; a decoder is read at its output, with
variables at the positions of `Z` only).

At a terminal state typed at the typing of the route, every reader of the compressed expression with the readers at the
cuts reads a letter of an old name (`routeCC_readsIn`):
* a strand start reads the letter of its ribbon at the start, an old letter (`routeStarts_readL`);
* a coupon node is an old coupon read on the words of its ribbons (`routeNodes_readsIn`);
* a table of an owner reads a fresh output only at the transport, whose new current is a bank letter, and an occurrence
  of an owner reads the words of its type: an old type, or the word `Z` of a decoder before the strand of its leg
  (`routeCoupons_readsIn`);
* a compiled cap reads the letters of its cuts, letters of old names (`routeCaps_readsIn`).
So every variable of the text of a kind `a.succ` reads a letter `a` of an old name (`routeStartsRead`), the hypothesis
`StartsRead` of the support witness.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record SymPlGH.TwoSorted FieldReaderCycle
open SymPlGH.Decision.Even.Exist

section Route

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]

/-! ## The letters of the old names -/

/-- **The letters read by the text of the route**: the letters of the old names. -/
def RouteReadL (a : Fin (2 * (routeKeyData X (routeTyping X)).names.length)) : Prop :=
  (untypedLetter a).1 ∈ (routeTable X (routeTyping X)).oldLetters

/-- The datum letter of an old letter is read by the route. -/
theorem routeReadL_lo {x : Letter} (hx : x.1 ∈ (routeTable X (routeTyping X)).oldLetters) :
    RouteReadL X ((routeDatumAt X (routeTyping X)).lo x) := by
  unfold RouteReadL
  rw [untypedLetter_lo _ (routeNames_old X (routeTyping X) _ hx)]
  exact hx

/-! ## The words of the program with the cuts -/

/-- The nodes of the program with the cuts below the length of the word program of the state are its nodes. -/
theorem routeWordsC_getD (cutsOf : MacroState → List (ℕ × ℕ)) (p : MacroState) {i : ℕ} (hi : i < p.1.1.length) :
    (EvenDatumCore.routeWordsC cutsOf p).getD i .empty = p.1.1.getD i .empty := by
  obtain ⟨⟨m₁, e₁⟩, ⟨m₂, e₂⟩⟩ := EvenDatumCore.routeWords_cut_extends cutsOf p
  have hE : i < (eraseDecorated (drawingProg p)).length := by
    unfold eraseDecorated
    rw [List.length_mapIdx, length_drawingProg]
    omega
  rw [e₂, List.getD_append _ _ _ _ hE, ← List.getD_append _ m₁ _ _ hE, ← e₁]
  exact RouteCoupons.getD_compressWords_drawing p hi

/-- An address of the word program is an address of the route words with cuts. -/
theorem lt_length_routeWordsC (cutsOf : MacroState → List (ℕ × ℕ)) (p : MacroState) {i : ℕ}
    (hi : i < p.1.1.length) : i < (EvenDatumCore.routeWordsC cutsOf p).length := by
  obtain ⟨-, ⟨m₂, e₂⟩⟩ := EvenDatumCore.routeWords_cut_extends cutsOf p
  rw [e₂, List.length_append]
  unfold eraseDecorated
  rw [List.length_mapIdx, length_drawingProg]
  omega

/-! ## The occurrences of the route -/

/-- **An occurrence of the node tables of the route is the datum coupon of a key of the catalogue**: its words are the
datum words of its own words, its label is old or a further label, and its words are a listed type of its label. -/
theorem routeNT_occOf {l : ℕ} {u v : Word} {k : Fin ((routeDatumAt X (routeTyping X)).datum
      (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K)).signature.coupons}
    (h : (routeTableSide X).NT.occOf l u v = some k) :
    ((routeDatumAt X (routeTyping X)).datum (rangeSection (routeLetters X).K)
        (starRingEnd (routeLetters X).K.K)).signature.input k = u.map (routeDatumAt X (routeTyping X)).lo ∧
      ((routeDatumAt X (routeTyping X)).datum (rangeSection (routeLetters X).K)
        (starRingEnd (routeLetters X).K.K)).signature.output k = v.map (routeDatumAt X (routeTyping X)).lo ∧
      (l ∈ (routeTable X (routeTyping X)).oldLabels ∨ l ∈ (routeKeyData X (routeTyping X)).extraLabels) ∧
      (u, v) ∈ routeTypes (routeTable X (routeTyping X)) (routeKeyData X (routeTyping X)).couponType
        (routeKeyData X (routeTyping X)).extraTypes l := by
  have h' : ((routeCatalogue (routeKeyData X (routeTyping X)) (T := routeTable X (routeTyping X))).occOf l u v).map
      ((routeDatumAt X (routeTyping X)).catIdx (f := rangeSection (routeLetters X).K)
        (conj := starRingEnd (routeLetters X).K.K)
        (routeCatalogue (routeKeyData X (routeTyping X)) (T := routeTable X (routeTyping X)))
        (routeCouponsAt X (routeTyping X)).coupons) = some k := h
  by_cases hm : CouponKey.occ l u v ∈ (routeKeyData X (routeTyping X)).keys (T := routeTable X (routeTyping X))
  · obtain ⟨hl, ht⟩ := (mem_keys_occ _).mp hm
    obtain ⟨k', hk', hin, hout, -⟩ := (routeCouponsAt X (routeTyping X)).occ_rep (rangeSection (routeLetters X).K)
      (starRingEnd (routeLetters X).K.K) (routeDatum_rangeSection X (routeTyping X))
      (routeTable X (routeTyping X)).transportLabel
      (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel) hl ht
    have e : k' = k := Option.some.inj (hk'.symm.trans h)
    subst e
    exact ⟨hin, hout, hl, ht⟩
  · have hm' : CouponKey.occ l u v ∉
        (routeCatalogue (routeKeyData X (routeTyping X)) (T := routeTable X (routeTyping X))).keys := hm
    unfold Catalogue.occOf at h'
    rw [dite_eq_right hm'] at h'
    cases h'

/-- **The type of an old label is a word of old letters on the empty source** (Theorem 14.1). -/
theorem routeOldType {l : ℕ} (hl : l ∈ (routeTable X (routeTyping X)).oldLabels) {u v : Word}
    (ht : (u, v) ∈ routeTypes (routeTable X (routeTyping X)) (routeKeyData X (routeTyping X)).couponType
      (routeKeyData X (routeTyping X)).extraTypes l) :
    u = [] ∧ ∀ y ∈ v, y.1 ∈ (routeTable X (routeTyping X)).oldLetters := by
  unfold routeTypes at ht
  rw [ite_eq_left hl, List.mem_singleton] at ht
  obtain ⟨x, hx, rfl⟩ := (TableLabel.mem_numbersWhere _ l).mp hl
  have hex : ∃ x' : TableLabel (TableBank DL DR) (NormalState D period) (SeedCat D period),
      TableLabel.number x' = TableLabel.number x ∧ x'.IsOld = true := ⟨x, rfl, hx⟩
  change (u, v) = oldType _ _ _ _ at ht
  unfold oldType at ht
  rw [dite_eq_left hex] at ht
  simp only [Prod.mk.injEq] at ht
  obtain ⟨rfl, rfl⟩ := ht
  exact ⟨rfl, fun y hy => (routeTableInputs X).catalogue.letters _ hex.choose_spec.2 y hy⟩

/-- **The type of a decoder is a word before the strand, of old letters, on the empty source** (Section 14). -/
theorem routeDecoderType {s : Bool} {l : ℕ} (hl : l ∈ (routeTable X (routeTyping X)).decoders s) {u v : Word}
    (ht : (u, v) ∈ routeTypes (routeTable X (routeTyping X)) (routeKeyData X (routeTyping X)).couponType
      (routeKeyData X (routeTyping X)).extraTypes l) :
    u = [] ∧ ∀ y ∈ v.dropLast, y.1 ∈ (routeTable X (routeTyping X)).oldLetters := by
  have hold : l ∉ (routeTable X (routeTyping X)).oldLabels :=
    ((routeTable X (routeTyping X)).decodersApart s l hl).1
  unfold routeTypes at ht
  rw [ite_eq_right hold] at ht
  change (u, v) ∈ ([] ++ decoderTypesAt (routeTable X (routeTyping₀ X)) (routeTableInputs X).decoderTypes l) ++
    closureTypes (routeTable X (routeTyping₀ X)) (routeTable X (routeTyping₀ X)).islandLabel
      (routeChartTypes X (routeTyping₀ X)) l at ht
  rcases List.mem_append.mp ht with ht | ht
  · rw [List.nil_append, decoderTypesAt_of_mem (T := routeTable X (routeTyping₀ X)) hl] at ht
    unfold EvenTableInputs.decoderTypes at ht
    split at ht
    · rename_i s' m _
      rw [List.mem_singleton, Prod.mk.injEq] at ht
      obtain ⟨rfl, rfl⟩ := ht
      refine ⟨rfl, fun y hy => ?_⟩
      rw [List.dropLast_concat] at hy
      obtain ⟨b, hb, hby⟩ := mem_dualWord_fst hy
      rw [← hby]
      exact (routeDD X s' m).old b hb
    · rename_i s' M _
      rw [List.mem_singleton, Prod.mk.injEq] at ht
      obtain ⟨rfl, rfl⟩ := ht
      refine ⟨rfl, fun y hy => ?_⟩
      simp only [List.dropLast_cons_cons, List.dropLast_singleton, List.mem_singleton] at hy
      rw [hy]
      exact (routeLetters X).bankKey_mem s' M
    · rename_i s' _
      rw [List.mem_singleton, Prod.mk.injEq] at ht
      obtain ⟨rfl, rfl⟩ := ht
      exact ⟨rfl, fun y hy => by simp at hy⟩
    · exact absurd ht List.not_mem_nil
  · exfalso
    unfold closureTypes at ht
    obtain ⟨s', -, ht⟩ := List.mem_flatMap.mp ht
    obtain ⟨ch, -, ht⟩ := List.mem_flatMap.mp ht
    split_ifs at ht with he
    · have hd : (routeTable X (routeTyping X)).islandLabel (.cl ((routeTable X (routeTyping X)).L.strand s') 0 ch) ∈
          (routeTable X (routeTyping X)).decoders s := he ▸ hl
      exact (((routeTable X (routeTyping X)).islandLabel_apart _).2.2.2.2.2.2 s).2.1 hd
    · exact List.not_mem_nil ht

/-! ## The readers of the compressed expression at a terminal state -/

/-- **A further label of the route not of list `1` in the node tables is a decoder**: the closures of the charts are
island core labels, of list `1`. -/
theorem routeExtra_decoder {l : ℕ} (hl : l ∈ (routeKeyData X (routeTyping X)).extraLabels)
    (h1 : (routeTableSide X).NT.listOne l = false) : ∃ s, l ∈ (routeTable X (routeTyping X)).decoders s := by
  change l ∈ ([] ++ decoderLabels (routeTable X (routeTyping₀ X))) ++
    closureLabels (routeTable X (routeTyping₀ X)) (routeTable X (routeTyping₀ X)).islandLabel at hl
  rcases List.mem_append.mp hl with hl | hl
  · rw [List.nil_append] at hl
    rcases List.mem_append.mp hl with hl | hl
    · exact ⟨false, hl⟩
    · exact ⟨true, hl⟩
  · exfalso
    unfold closureLabels at hl
    obtain ⟨s, -, hs⟩ := List.mem_flatMap.mp hl
    obtain ⟨ch, hch, rfl⟩ := List.mem_map.mp hs
    have h : (routeTableSide X).NT.listOne ((routeTable X (routeTyping₀ X)).islandLabel
        (.cl ((routeTable X (routeTyping₀ X)).L.strand s) 0 ch)) = true :=
      (routeCouponsAt X (routeTyping X)).routeCoreNodeTables_listOne_core (rangeSection (routeLetters X).K)
        (starRingEnd (routeLetters X).K.K) (routeTable X (routeTyping X)).transportLabel
        (routeTable X (routeTyping X)).islandLabel (k := .cl s ch) (mem_coreKinds (Or.inr ⟨ch, hch, rfl⟩))
    rw [h] at h1
    cases h1

/-- **The expansion of the compile of the route** (Lemmas 14.34 and 14.37). -/
abbrev routeCompileX : CompressedExpansion ((routeDatumAt X (routeTyping X)).datum (rangeSection (routeLetters X).K)
    (starRingEnd (routeLetters X).K.K)).signature :=
  (routeDatumAt X (routeTyping X)).routeExpansion (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K)
    (routeRail X) (routeTableSide X).table

/-- **The compressed expressions of the compile of the route with the readers at the cuts** (Lemma 14.34). -/
abbrev routeCompileC (cutsOf : MacroState → List (ℕ × ℕ)) :
    MacroState → CExpr ((routeDatumAt X (routeTyping X)).datum (rangeSection (routeLetters X).K)
      (starRingEnd (routeLetters X).K.K)).signature :=
  (routeDatumAt X (routeTyping X)).routeCC (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K)
    (routeTable X (routeTyping X)) (routeRail X) (routeTableSide X).table (routeTableSide X).NT cutsOf

end Route

end SymPlGH.Record.Direct
