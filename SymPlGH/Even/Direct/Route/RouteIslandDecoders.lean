module

public import SymPlGH.Even.Direct.RouteCore.RouteCoreTable
public import SymPlGH.Even.Direct.IslandDecWords
public import SymPlGH.Even.Direct.IslandLabels

/-!
# The decoders of the island programs at the route

Lemma 14.37 (the decoder ending a branch of an island tree, read at its output beside the strand on
its leg), Lemma 14.34 (the labels of list `1`), Lemma 14.13 (the decoders of the two shores).

The decoder of a graft of a good root tree is a decoder label of the shore of the tree (`RootTree.Good.decoders`). It
is not of list `1` over the node tables with the island cores: the strips, COPY, the charts and the island labels are
no decoders, nor is the transport label (`routeCoreNodeTables_listOne_decoder`). An occurrence whose key is listed in
the route catalogue is the datum coupon of that key, with the output word of the key
(`routeCoreNodeTables_occOf_of_key`). At the enlarged island program the decoder word is written as the input word
followed by the strand word (`islandProgramE_decWord_cat`), so a decoder whose key is listed at the empty word and the
decoder word is a decoder at its words (`islandDecOK_islandProgramE`), and it compiles to its read form beside the
identity of its leg (`RouteCoupons.islandDec_routeCore`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

/-- **The labels of the island core coupons at the island labels of the table are island labels.** -/
theorem mem_coreList_islandLabel {K : Type} [Field K] [StarRing K] {T : ReplayTable K} {l : ℕ}
    (hl : l ∈ (coreList T T.islandLabel).map Prod.fst) : ∃ sh, l = T.islandLabel sh := by
  simp only [coreList, List.map_map, Function.comp_def, List.mem_map] at hl
  obtain ⟨k, -, rfl⟩ := hl
  cases k with
  | cu s => exact ⟨.cu (T.L.strand s), rfl⟩
  | dp s => exact ⟨.dp (T.L.strand s), rfl⟩
  | sl s => exact ⟨.sl (T.L.strand s) [], rfl⟩
  | dl s => exact ⟨.dl (T.L.strand s) [], rfl⟩
  | cl s ch => exact ⟨.cl (T.L.strand s) 0 ch, rfl⟩

variable {L : ExactFieldPresentation} [StarRing L.K] {T : ReplayTable L.K} {κ : RouteKeyData (K := L.K)}
  {dimOf : ℕ → ℕ}

namespace RouteCoupons

variable {C : EvenDatumCore L.K L.complexEmbedding κ.names dimOf} (H : RouteCoupons κ (T := T) C)
  (f : ℂ → L.K) (conj : L.K →+* L.K)

/-- **A decoder is not of list `1`** over the node tables with the island cores (Lemmas 14.13 and 14.34): the strips,
COPY, the charts and the island labels are no decoders, nor is the transport label. -/
theorem routeCoreNodeTables_listOne_decoder (transportLabel : ℕ) (htr : ∀ s, transportLabel ∉ T.decoders s)
    {d : ℕ} {s : Bool} (hd : d ∈ T.decoders s) :
    (H.routeCoreNodeTables f conj transportLabel T.islandLabel).listOne d = false := by
  rw [routeCoreNodeTables_listOne, decide_eq_false_iff_not]
  intro hm
  obtain ⟨-, hcopy, -, -, hs0, hs1⟩ := T.decodersApart s d hd
  rcases List.mem_append.mp hm with hm | hm
  · unfold routeListOne at hm
    rcases List.mem_append.mp hm with hm | hm
    · rcases List.mem_append.mp hm with hm | hm
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with h | h | h | h
        · exact hs0 h
        · exact hs1 h
        · exact hcopy h
        · exact htr s (h ▸ hd)
      · exact ((T.chartsApart false d hm).2.2.2.2.1 s).2 hd
    · exact ((T.chartsApart true d hm).2.2.2.2.1 s).2 hd
  · obtain ⟨sh, rfl⟩ := mem_coreList_islandLabel hm
    exact ((T.islandLabel_apart sh).2.2.2.2.2.2 s).2.1 hd

/-- **An occurrence listed in the route catalogue** (Lemma 14.34) is, over the node tables with the island cores, the
datum coupon of its key, whose output is the output word of the key. -/
theorem routeCoreNodeTables_occOf_of_key (transportLabel : ℕ) (lab : IslandShape → ℕ) {l : ℕ} {u v : Word}
    (hkey : CouponKey.occ l u v ∈ κ.keys (T := T)) :
    ∃ k, (H.routeCoreNodeTables f conj transportLabel lab).occOf l u v = some k ∧
      (C.datum f conj).signature.output k = v.map C.lo := by
  have hm : CouponKey.occ l u v ∈ (routeCatalogue κ (T := T)).keys := hkey
  have ho := (routeCatalogue κ (T := T)).occOf_of_mem hm
  refine ⟨C.catIdx (f := f) (conj := conj) (routeCatalogue κ (T := T)) H.coupons
    ((routeCatalogue κ (T := T)).index _ hm), ?_, ?_⟩
  · change ((routeCatalogue κ (T := T)).occOf l u v).map _ = _
    rw [ho]
    rfl
  · rw [EvenDatumCore.catIdx, C.tableCoupon_output, H.words, Catalogue.couponWords_index]
    rfl

/-- **The nodes of the drawing keep their addresses** in the word program of the compilation of the route (Lemma 14.23):
the compilation writes the program of the drawing first. -/
theorem getD_compressWords_drawing (p : MacroState) {i : ℕ} (hi : i < p.1.1.length) :
    (compressWords drawingProg drawingAddr p).getD i .empty = p.1.1.getD i .empty := by
  obtain ⟨extra, he⟩ := (compressDeco_spec drawingProg drawingAddr p fun s _ => (drawingProg_spec p s.1).1).1
  have hl : (eraseDecorated (drawingProg p)).length = p.1.1.length + 1 := by
    simp [eraseDecorated, drawingProg, liftWords]
  unfold compressWords
  rw [he, eraseDecorated_append, eraseDecorated_append,
    List.getD_append _ _ _ _ (by simp only [List.length_append, hl, List.length_mapIdx, List.length_singleton]; omega),
    List.getD_append _ _ _ _ (by rw [hl]; omega), drawingProg, eraseDecorated_liftWords, List.getD_append _ _ _ _ hi]

end RouteCoupons

end SymPlGH.Record.Direct
