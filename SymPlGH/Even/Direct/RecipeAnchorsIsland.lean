module

public import SymPlGH.Even.Direct.RecipeAnchorsBase
public import SymPlGH.Even.Direct.RecipeAnchorsBridge
public import SymPlGH.Even.Direct.IslandEnlarged
public import SymPlGH.Even.Direct.Table.TableIsland

/-!
# The anchored island owner

Lemma 14.37 (the enlarged island recipe, the strand and its dual on the two
rails), Lemma 14.22 (the island is replaced by the owner `J_M` fed by the vacuum `ω_N`) and
Lemma 14.34 (the physical rails are auxiliary letters; their own data do not create reader
variables).

The owner of a retired island (`islandVacua s e ω ∘ islandJE …`) is anchored (`Expr.anchoredRecipe_island`): off the
rails its strands are the input words of the decoders, carried through the leaves to the contour ports (each decoder an
occurrence starting them), and the far words of the strips, whose two contour ports the bends of the enlarged strip
join. The closure, the unit and the splits of the enlarged COPY write letters of the rails only. The proof follows the
recipe: the vacua and the decoder steps are fed, a leaf continues the input word of its decoder, an enlarged strip
passes its far words between its contour ports around the rest of its chain, whose source lies on the rails.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner

namespace Expr

variable {ws : WordProgram} {listOne : ℕ → Bool} {tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ} {rail : Letter → Bool} {tl : ℕ}

/-! ## The strands from the source of a recipe on the rails -/

/-- **A recipe whose source lies on the rails passes the strands from its source**, its occurrences reading the empty
word, the rails closed under duals. -/
theorem srcOKRecipe_of_rails {r : SymPlGH.Record.Direct.Expr} (hocc : OccEmpty ws listOne r)
    (hrail : ∀ a ∈ r.src ws, rail a = true) (hdual : ∀ a, rail (dualLetter a) = rail a) :
    SrcOKRecipe ws listOne tsrc rail tl r := by
  intro ws' r' hr _ _ _ _
  refine srcOK_of_rails (hocc.of_wordsRel hr) fun s hs => ?_
  have hmem : letterFlip s.2 (letterOf ws' s.1) ∈ r'.src ws' := by
    rw [src_eq ws' r']
    exact List.mem_map.mpr ⟨s, hs, rfl⟩
  rw [(wordsRel_src_tgt hr).1] at hmem
  rw [← rail_letterFlip hdual s.2]
  exact hrail _ hmem

/-! ## The pieces of the island owner -/

/-- **A table writing letters on the rails is fed, as is an occurrence**, whichever its list. -/
theorem fedRecipe_coupon_railOrOcc {l s t : ℕ} (hrail : ∀ a ∈ ws.word t, rail a = true) :
    FedRecipe ws listOne tsrc rail tl (.coupon l s t) := by
  cases hl : listOne l
  · exact fedRecipe_coupon_occ hl
  · exact fedRecipe_coupon_rail hl hrail

/-- **The decoder step is fed** (Lemma 14.22): the decoder, an occurrence, starts the strands of its input word; its leg
is closed against the dual strand by a cap. -/
theorem fedRecipe_decoderStep (ta : TreeAddrs) {dec j : ℕ} (hdec : listOne dec = false) :
    FedRecipe ws listOne tsrc rail tl (ta.decoderStep dec j) :=
  fedRecipe_comp (fedRecipe_tensor (fedRecipe_coupon_occ hdec) (fedRecipe_identity _))
    (fedRecipe_tensor (fedRecipe_identity _) (fedRecipe_tensor (fedRecipe_cap _) (fedRecipe_identity _)))

/-- The words of the vacuum factors of an island owner. -/
theorem fedRecipe_islandVacua (s : Bool) {e ω src tgt : ℕ} (hω : listOne ω = false) :
    FedRecipe ws listOne tsrc rail tl (islandVacua s e (.coupon ω src tgt)) := by
  cases s
  · exact fedRecipe_tensor (fedRecipe_identity e) (fedRecipe_coupon_occ hω)
  · exact fedRecipe_tensor (fedRecipe_coupon_occ hω) (fedRecipe_identity e)

section Island

variable (ta : TreeAddrs) (ea : EnlargedAddrs) (lab : IslandShape → ℕ) (A : ℕ)

/-- **The facts of an island owner its anchoring reads**: the words of the strand, of the enlarged ports and of the
chains of the grafts, the sources of the tables of the island cores, the leaves and the strips of list `1`, the
decoders occurrences, and the strand letter on the rails. -/
structure IslandAnchorFacts (word : ℕ → Word) (N chartL : ℕ) (gs : List GraftedDecoder) : Prop where
  strand : ta.StrandFits ws A
  enlarged : ea.Fits ta ws A gs
  chains : ta.GraftsFit ws A word 0 gs
  tables : IslandTables lab A N chartL tsrc
  sl : ∀ Y, listOne (lab (.sl A Y)) = true
  dl : ∀ Z, listOne (lab (.dl A Z)) = true
  decoders : ∀ g ∈ gs, listOne g.decoder = false
  rails : rail (A, true) = true ∧ rail (A, false) = true
  dual : ∀ a, rail (dualLetter a) = rail a

variable {ta ea lab A}

/-- The enlarged leg word consists of rail letters when the strand letter is on the rails. -/
theorem rail_enlargedLegWord {A : ℕ} (h : rail (A, true) = true ∧ rail (A, false) = true) :
    ∀ a ∈ enlargedLegWord A, rail a = true := by
  intro a ha
  simp only [enlargedLegWord, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl
  · exact h.1
  · exact h.1
  · exact h.2

/-- **The enlarged leaf is fed** (Lemma 14.37): the decoder step between the two rails, then the leaf, which continues
the input word of the decoder. -/
theorem fedRecipe_enlargedLeaf {word : ℕ → Word} {N chartL : ℕ} {gs : List GraftedDecoder}
    (F : IslandAnchorFacts ta ea lab A (ws := ws) (listOne := listOne) (tsrc := tsrc) (rail := rail) word N chartL gs)
    {dec j : ℕ} (hdec : listOne dec = false)
    (efits : ea.ChainFits ta ws A j 0 []) :
    FedRecipe ws listOne tsrc rail tl (ta.enlargedLeaf ea ws lab A dec j) := by
  refine fedRecipe_comp (fedRecipe_tensor (fedRecipe_identity _) (fedRecipe_tensor (fedRecipe_decoderStep ta hdec)
    (fedRecipe_identity _))) (fedRecipe_coupon_inputs (F.dl _) fun j' hj' => ⟨j' + 1, ?_, ?_⟩)
  · have h := efits
    simp only [EnlargedAddrs.ChainFits] at h
    rw [h]
    simp only [List.length_append, List.length_cons, List.length_nil]
    omega
  · have h := efits
    simp only [EnlargedAddrs.ChainFits] at h
    have hlen : ([(A, true)] ++ (ws.word (ta.input j) ++ [(A, false)])).length = (ws.word (ta.input j)).length + 2 := by
      simp only [List.length_append, List.length_cons, List.length_nil]
      omega
    rw [h, hlen]
    exact F.tables.dl _ j'

/-- The source of an enlarged branch is the enlarged leg, on the rails. -/
theorem enlargedBranch_src {word : ℕ → Word} {N chartL : ℕ} {gs : List GraftedDecoder}
    (F : IslandAnchorFacts ta ea lab A (ws := ws) (listOne := listOne) (tsrc := tsrc) (rail := rail) word N chartL gs)
    {dec j : ℕ} : ∀ (k : ℕ) (links : List StripLink),
      (ta.enlargedBranch ea ws lab A dec j k links).src ws = enlargedLegWord A
  | k, [] => by
      simp [TreeAddrs.enlargedBranch, TreeAddrs.enlargedLeaf, TreeAddrs.decoderStep, Expr.src, F.strand.dualStrand,
        F.strand.strand, F.strand.empty, enlargedLegWord]
  | k, _ :: _ => by
      simp only [TreeAddrs.enlargedBranch, Expr.src]
      exact F.enlarged.leg

/-- The occurrences of an enlarged branch, its decoder, read the empty word. -/
theorem occEmpty_enlargedBranch {word : ℕ → Word} {N chartL : ℕ} {gs : List GraftedDecoder}
    (F : IslandAnchorFacts ta ea lab A (ws := ws) (listOne := listOne) (tsrc := tsrc) (rail := rail) word N chartL gs)
    {dec j : ℕ} : ∀ (k : ℕ) (links : List StripLink), OccEmpty ws listOne (ta.enlargedBranch ea ws lab A dec j k links)
  | k, [] => by
      intro c hc hl
      simp only [TreeAddrs.enlargedBranch, TreeAddrs.enlargedLeaf, TreeAddrs.decoderStep, recipeTriples,
        List.nil_append, List.append_nil, List.cons_append, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl
      · exact F.strand.empty
      · rw [F.dl] at hl
        exact absurd hl (by decide)
  | k, l :: rest => by
      intro c hc hl
      simp only [TreeAddrs.enlargedBranch, recipeTriples, List.nil_append, List.append_nil, List.cons_append,
        List.mem_cons] at hc
      rcases hc with rfl | hc
      · rw [F.sl] at hl
        exact absurd hl (by decide)
      · exact occEmpty_enlargedBranch F (k + 1) rest c hc hl

/-- **An enlarged branch is anchored** (Lemma 14.37): the strip coupon of each strip joins the two contour ports of its
far word around the enlarged rest of the chain, the leaf carries the input word of the decoder. -/
theorem anchoredRecipe_enlargedBranch {word : ℕ → Word} {N chartL : ℕ} {gs : List GraftedDecoder}
    (F : IslandAnchorFacts ta ea lab A (ws := ws) (listOne := listOne) (tsrc := tsrc) (rail := rail) word N chartL gs)
    {dec j input : ℕ} (hdec : listOne dec = false) :
    ∀ (k : ℕ) (links : List StripLink), ta.ChainFits ws A word j k links input → ea.ChainFits ta ws A j k links →
      AnchoredRecipe ws listOne tsrc rail tl (ta.enlargedBranch ea ws lab A dec j k links)
  | k, [], _, efits => by
      have efits0 : ea.ChainFits ta ws A j 0 [] := efits
      exact (fedRecipe_enlargedLeaf F hdec efits0).anchored_recipe
  | k, l :: rest, fits, efits => by
      obtain ⟨-, -, hyF, hyL, frest⟩ := fits
      obtain ⟨hout, erest⟩ := efits
      have ih := anchoredRecipe_enlargedBranch F hdec (k + 1) rest frest erest
      have hp : (ws.word (ea.stripOut j k)).length = 2 * (ws.word (ta.yFirst j k)).length + 3 := by
        rw [hout, hyL, hyF]
        simp [enlargedLegWord, WordNode.dualWord]
        omega
      refine anchoredRecipe_comp_src (anchoredRecipe_sl (F.sl _) (by rw [F.enlarged.leg]; rfl) hp
        (F.tables.sl _)) (anchoredRecipe_tensor (fedRecipe_identity _).anchored_recipe
          (anchoredRecipe_tensor ih (fedRecipe_identity _).anchored_recipe))
        (srcOKRecipe_tensor (srcOKRecipe_identity _) (srcOKRecipe_tensor ?_ (srcOKRecipe_identity _)))
      exact srcOKRecipe_of_rails (occEmpty_enlargedBranch F (k + 1) rest)
        (by rw [enlargedBranch_src F (k + 1) rest]; exact rail_enlargedLegWord F.rails) F.dual

/-- **The enlarged COPY of the strand on the legs of the grafts is anchored** (Lemma 14.37). -/
theorem anchoredRecipe_enlargedComb {word : ℕ → Word} {N chartL : ℕ} {gs₀ : List GraftedDecoder}
    (F : IslandAnchorFacts ta ea lab A (ws := ws) (listOne := listOne) (tsrc := tsrc) (rail := rail) word N chartL
      gs₀) :
    ∀ (j : ℕ) (gs : List GraftedDecoder), (∀ g ∈ gs, listOne g.decoder = false) → ta.GraftsFit ws A word j gs →
      ea.GraftsFit ta ws A j gs → AnchoredRecipe ws listOne tsrc rail tl (ta.enlargedComb ea ws lab A j gs)
  | _, [], _, _, _ => (fedRecipe_identity _).anchored_recipe
  | j, [g], hd, fits, efits =>
      anchoredRecipe_enlargedBranch F (hd g List.mem_cons_self) 0 g.links fits.1 efits.1
  | j, g :: g' :: gs, hd, fits, efits => by
      have hleg2 : ∀ a ∈ ws.word ea.leg2, rail a = true := by
        rw [F.enlarged.leg2]
        intro a ha
        rcases List.mem_append.mp ha with ha | ha
        · exact rail_enlargedLegWord F.rails a ha
        · exact rail_enlargedLegWord F.rails a ha
      exact anchoredRecipe_comp (fedRecipe_coupon_railOrOcc hleg2)
        (anchoredRecipe_tensor (anchoredRecipe_enlargedBranch F (hd g List.mem_cons_self) 0 g.links fits.1 efits.1)
          (anchoredRecipe_enlargedComb F (j + 1) (g' :: gs) (fun g'' hg'' => hd g'' (List.mem_cons_of_mem _ hg''))
            fits.2 efits.2))

/-- **The enlarged recipe of an island owner is anchored** (Lemma 14.37): the closure of the chart and the unit of the
enlarged COPY write letters of the rails, then the enlarged COPY. -/
theorem anchoredRecipe_islandJE {word : ℕ → Word} {N chartL : ℕ} {gs : List GraftedDecoder} (ad : IslandAddrs)
    (F : IslandAnchorFacts ta ea lab A (ws := ws) (listOne := listOne) (tsrc := tsrc) (rail := rail) word N chartL gs) :
    AnchoredRecipe ws listOne tsrc rail tl (islandJE ta ea ws lab A ad N chartL gs) := by
  have hroot : ∀ a ∈ ws.word ea.root, rail a = true := by
    rw [F.enlarged.root]
    intro a ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl
    · exact F.rails.1
    · exact F.rails.2
  exact anchoredRecipe_comp (fedRecipe_coupon_railOrOcc hroot)
    (anchoredRecipe_comp (fedRecipe_coupon_railOrOcc (by rw [F.enlarged.leg]; exact rail_enlargedLegWord F.rails))
      (anchoredRecipe_enlargedComb F 0 gs F.decoders F.chains F.enlarged.grafts))

/-- **The owner of a retired island is anchored** (Lemmas 14.22 and 14.37): its vacuum, an occurrence, feeds the
closure of the chart. -/
theorem anchoredRecipe_island (s : Bool) {e ω src tgt : ℕ} (hω : listOne ω = false) {word : ℕ → Word}
    {N chartL : ℕ} {gs : List GraftedDecoder} (ad : IslandAddrs)
    (F : IslandAnchorFacts ta ea lab A (ws := ws) (listOne := listOne) (tsrc := tsrc) (rail := rail) word N chartL gs) :
    AnchoredRecipe ws listOne tsrc rail tl
      (.comp (islandVacua s e (.coupon ω src tgt)) (islandJE ta ea ws lab A ad N chartL gs)) :=
  anchoredRecipe_comp (fedRecipe_islandVacua s hω) (anchoredRecipe_islandJE ad F)

end Island

end Expr

end SymPlGH.Record.Direct
