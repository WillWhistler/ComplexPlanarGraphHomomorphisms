module

public import SymPlGH.Even.Direct.IslandShape
public import SymPlGH.Even.Direct.IslandTree

/-!
# The enlarged recipe of an island owner

Lemma 14.37: at a node `t = (t_1 ... t_k) Λ` of kind F the enlarged map applies `Λ` inside the two rails, with one
coevaluation `1 → A_i A_iᵛ` inserted between successive child ports, followed by the enlarged
children in order. At a word subdivision ttilde is (18.9.b) with t replaced by ttilde ... At the root of the
tree the enlarged map is `u`, and the completed island coefficient is `Ĵ_M = d_Q^(-1/2) u Λ_N` (Lemma 14.22).

The plain recipe of an island owner (`islandJ`, with the island tree `TreeAddrs.treeExpr`) caps the chart to `Λ_N`,
inserts the island tree between the two strand ports and passes the strand through the port word by one strip. The
enlarged recipe of Lemma 14.37 is written from the same data (the addresses `ta` of the tree, its grafts `gs` and
their chains of strips), on the words of the enlarged ports (`EnlargedAddrs`, `EnlargedAddrs.Fits`):

* the closure coupon of the chart (`IslandShape.cl`), `[Nᵛ] → [Aᵛ, A]`, then the enlarged tree (`islandJE`);
* the enlarged tree: the unit of the COPY of the strand inside the two rails (`IslandShape.cu`),
  `[Aᵛ, A] → [Aᵛ, Aᵛ, A]`, then the enlarged COPY of the legs (`TreeAddrs.enlargedComb`): the enlarged branch of the
  last graft on its enlarged leg, and before each other graft the split of the enlarged leg (`IslandShape.dp`),
  `[Aᵛ, Aᵛ, A] → [Aᵛ, Aᵛ, A] [Aᵛ, Aᵛ, A]`, the duplication of the strand with one coevaluation between the two legs,
  followed by the enlarged branch of the graft beside the rest (`TreeAddrs.enlargedTree`); every node of the enlarged
  COPY has two child ports (Lemmas 14.34 and 14.37);
* an enlarged branch: a strip on the word `Y'` around the rest of the chain becomes the strip coupon of `Y'` on the
  enlarged port, `[Aᵛ, Aᵛ, A] → Y' [Aᵛ, Aᵛ, A] Y'ᵛ` (`IslandShape.sl`), around the enlarged rest; the decoder step at
  the end of the chain, between the two rails, is followed by the leaf coupon `[Aᵛ] Z [A] → Z` carrying the passage
  of the rail and the evaluation (`IslandShape.dl`) (`TreeAddrs.enlargedBranch`, `TreeAddrs.enlargedLeaf`).

The labels of the five kinds of coupon are read off a label function on the shapes (`lab`); the shapes of a recipe are
listed by `islandShapes`. The enlarged recipe is typed, from the input `[Nᵛ]` to the contour word of the grafts, as the
plain recipe (`typed_islandJE`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner

/-! ## The words of the enlarged ports -/

/-- **The addresses of the words of the enlarged ports** of an island tree: the root `[Aᵛ, A]`, the enlarged leg
`[Aᵛ, Aᵛ, A]`, the two enlarged legs `[Aᵛ, Aᵛ, A] [Aᵛ, Aᵛ, A]` of a split of the COPY, the target `Y' [Aᵛ, Aᵛ, A] Y'ᵛ`
of the strip coupon of the strip `k` of the graft `j`, and the source `[Aᵛ] Z [A]` of the leaf coupon of the graft
`j`. -/
structure EnlargedAddrs where
  root : ℕ
  leg : ℕ
  leg2 : ℕ
  stripOut : ℕ → ℕ → ℕ
  leafIn : ℕ → ℕ

namespace EnlargedAddrs

variable (ea : EnlargedAddrs) (ta : TreeAddrs) (ws : WordProgram) (A : ℕ)

/-- **The words of the enlarged ports of a chain** (graft `j`, strips from `k` on). -/
def ChainFits (j : ℕ) : ℕ → List StripLink → Prop
  | _, [] => ws.word (ea.leafIn j) = [(A, true)] ++ (ws.word (ta.input j) ++ [(A, false)])
  | k, _ :: rest =>
      ws.word (ea.stripOut j k) = ws.word (ta.yFirst j k) ++ (enlargedLegWord A ++ ws.word (ta.yLast j k)) ∧
        ChainFits j (k + 1) rest

/-- The words of the enlarged ports of the chains of the grafts, from the graft `j` on. -/
def GraftsFit : ℕ → List GraftedDecoder → Prop
  | _, [] => True
  | j, g :: gs => ea.ChainFits ta ws A j 0 g.links ∧ GraftsFit (j + 1) gs

/-- **The words of the enlarged ports of an island tree** with the grafts `gs`. -/
structure Fits (gs : List GraftedDecoder) : Prop where
  root : ws.word ea.root = [(A, true), (A, false)]
  leg : ws.word ea.leg = enlargedLegWord A
  leg2 : ws.word ea.leg2 = enlargedLegWord A ++ enlargedLegWord A
  grafts : ea.GraftsFit ta ws A 0 gs

end EnlargedAddrs

/-! ## The enlarged recipe -/

namespace TreeAddrs

variable (ta : TreeAddrs) (ea : EnlargedAddrs) (ws : WordProgram) (lab : IslandShape → ℕ) (A : ℕ)

/-- **The enlarged leaf of a graft** (Lemma 14.37): the decoder step between the two rails, then the leaf coupon
`[Aᵛ] Z [A] → Z` carrying the passage of the rail and the evaluation. -/
def enlargedLeaf (dec j : ℕ) : Expr :=
  .comp (.tensor (.identity ta.dualStrand) (.tensor (ta.decoderStep dec j) (.identity ta.strand)))
    (.coupon (lab (.dl A (ws.word (ta.input j)))) (ea.leafIn j) (ta.input j))

/-- **The enlarged branch of a graft** (graft `j`, strips from `k` on, Lemma 14.37): the strip coupon of each strip on
the enlarged port around the enlarged rest of the chain, the enlarged leaf at its end. -/
def enlargedBranch (dec j : ℕ) : ℕ → List StripLink → Expr
  | _, [] => ta.enlargedLeaf ea ws lab A dec j
  | k, _ :: rest => .comp (.coupon (lab (.sl A (ws.word (ta.yFirst j k)))) ea.leg (ea.stripOut j k))
      (.tensor (.identity (ta.yFirst j k)) (.tensor (enlargedBranch dec j (k + 1) rest) (.identity (ta.yLast j k))))

/-- **The enlarged branches side by side**, the graft `j` on the enlarged leg `j`. -/
def enlargedBranches : ℕ → List GraftedDecoder → Expr
  | _, [] => .identity ta.empty
  | j, [g] => ta.enlargedBranch ea ws lab A g.decoder j 0 g.links
  | j, g :: g' :: gs => .tensor (ta.enlargedBranch ea ws lab A g.decoder j 0 g.links) (enlargedBranches (j + 1) (g' :: gs))

/-- **The enlarged COPY of the strand on the legs of the grafts** from the graft `j` on (Lemma 14.37, at a node with two
child ports): the enlarged branch of the last graft on its enlarged leg; before each other graft the split of the
enlarged leg, then the enlarged branch of the graft beside the enlarged COPY of the rest. -/
def enlargedComb : ℕ → List GraftedDecoder → Expr
  | _, [] => .identity ta.empty
  | j, [g] => ta.enlargedBranch ea ws lab A g.decoder j 0 g.links
  | j, g :: g' :: gs => .comp (.coupon (lab (.dp A)) ea.leg ea.leg2)
      (.tensor (ta.enlargedBranch ea ws lab A g.decoder j 0 g.links) (enlargedComb (j + 1) (g' :: gs)))

/-- **The enlarged island tree** (Lemma 14.37, the root): the unit of the COPY of the strand inside the two rails, then
the enlarged COPY of the legs with the enlarged branches. -/
def enlargedTree (gs : List GraftedDecoder) : Expr :=
  .comp (.coupon (lab (.cu A)) ea.root ea.leg) (ta.enlargedComb ea ws lab A 0 gs)

end TreeAddrs

/-- **The enlarged recipe of an island owner** (Lemma 14.37): the closure coupon of the chart `[Nᵛ] → [Aᵛ, A]`, then
the enlarged island tree. -/
def islandJE (ta : TreeAddrs) (ea : EnlargedAddrs) (ws : WordProgram) (lab : IslandShape → ℕ) (A : ℕ) (ad : IslandAddrs)
    (N chartL : ℕ) (gs : List GraftedDecoder) : Expr :=
  .comp (.coupon (lab (.cl A N chartL)) ad.input ea.root) (ta.enlargedTree ea ws lab A gs)

/-! ## The typing of the enlarged recipe -/

section Typing

variable (ta : TreeAddrs) (ea : EnlargedAddrs) (ws : WordProgram) (lab : IslandShape → ℕ) {A : ℕ}

/-- **The decoder step is typed**, from the dual strand to the input word of the decoder. -/
theorem typed_decoderStep {word : ℕ → Word} {dec j k input : ℕ} (sf : ta.StrandFits ws A)
    (fits : ta.ChainFits ws A word j k [] input) : (ta.decoderStep dec j).Typed ws := by
  obtain ⟨fd, fi⟩ := fits
  refine ⟨⟨trivial, trivial⟩, ⟨trivial, trivial, trivial⟩, ?_⟩
  simp [Expr.tgt, Expr.src, fd, fi, sf.dualStrand, sf.empty, WordNode.dualWord]

/-- **An enlarged branch is typed**, from the enlarged leg `[Aᵛ, Aᵛ, A]` to the contour word of its chain. -/
theorem typed_enlargedBranch {word : ℕ → Word} {dec j input : ℕ} (sf : ta.StrandFits ws A)
    (hleg : ws.word ea.leg = enlargedLegWord A) :
    ∀ (k : ℕ) (links : List StripLink), ta.ChainFits ws A word j k links input → ea.ChainFits ta ws A j k links →
      (∀ l ∈ links, word l.2.1 = word l.1) →
      (ta.enlargedBranch ea ws lab A dec j k links).Typed ws ∧
        (ta.enlargedBranch ea ws lab A dec j k links).src ws = enlargedLegWord A ∧
        (ta.enlargedBranch ea ws lab A dec j k links).tgt ws = graftWord word links input
  | k, [], fits, efits, _ => by
      have hsrc := ta.branch_src ws 0 dec j sf k []
      have htgt := ta.branch_tgt ws 0 dec j input word sf k [] fits (by simp)
      simp only [TreeAddrs.branch] at hsrc htgt
      have hT := typed_decoderStep ta ws (dec := dec) sf fits
      have hin : ws.word (ta.input j) = graftWord word [] input := by
        rw [fits.2]
        simp [graftWord, graftPorts, portWord]
      refine ⟨⟨⟨trivial, hT, trivial⟩, trivial, ?_⟩, ?_, ?_⟩
      · show ws.word ta.dualStrand ++ ((ta.decoderStep dec j).tgt ws ++ ws.word ta.strand) = ws.word (ea.leafIn j)
        rw [htgt, efits, sf.dualStrand, sf.strand, hin]
      · show ws.word ta.dualStrand ++ ((ta.decoderStep dec j).src ws ++ ws.word ta.strand) = enlargedLegWord A
        rw [hsrc, sf.dualStrand, sf.strand]
        rfl
      · exact hin
  | k, l :: rest, fits, efits, same => by
      obtain ⟨-, -, hf, hl, frest⟩ := fits
      obtain ⟨hout, erest⟩ := efits
      obtain ⟨hT, hS, hG⟩ := typed_enlargedBranch sf hleg (k + 1) rest frest erest
        fun l' hl' => same l' (List.mem_cons_of_mem _ hl')
      refine ⟨⟨trivial, ⟨trivial, hT, trivial⟩, ?_⟩, hleg, ?_⟩
      · show ws.word (ea.stripOut j k) = ws.word (ta.yFirst j k) ++
          ((ta.enlargedBranch ea ws lab A dec j (k + 1) rest).src ws ++ ws.word (ta.yLast j k))
        rw [hout, hS]
      · show ws.word (ta.yFirst j k) ++
          ((ta.enlargedBranch ea ws lab A dec j (k + 1) rest).tgt ws ++ ws.word (ta.yLast j k)) =
          graftWord word (l :: rest) input
        rw [hG, hf, hl, graftWord_cons word l rest input (same l List.mem_cons_self)]

/-- **The enlarged COPY of the legs is typed**, from the enlarged leg to the contour word of the grafts. -/
theorem typed_enlargedComb {word : ℕ → Word} (sf : ta.StrandFits ws A) (hleg : ws.word ea.leg = enlargedLegWord A)
    (hleg2 : ws.word ea.leg2 = enlargedLegWord A ++ enlargedLegWord A) :
    ∀ (j : ℕ) (gs : List GraftedDecoder), gs ≠ [] → ta.GraftsFit ws A word j gs → ea.GraftsFit ta ws A j gs →
      (∀ g ∈ gs, ∀ l ∈ g.links, word l.2.1 = word l.1) →
      (ta.enlargedComb ea ws lab A j gs).Typed ws ∧
        (ta.enlargedComb ea ws lab A j gs).src ws = enlargedLegWord A ∧
        (ta.enlargedComb ea ws lab A j gs).tgt ws = graftsWord word gs
  | _, [], h, _, _, _ => absurd rfl h
  | j, [g], _, fits, efits, same => by
      obtain ⟨hT, hS, hG⟩ := typed_enlargedBranch ta ea ws lab (dec := g.decoder) (j := j) sf hleg 0 g.links fits.1
        efits.1 (same g List.mem_cons_self)
      refine ⟨hT, hS, ?_⟩
      show (ta.enlargedBranch ea ws lab A g.decoder j 0 g.links).tgt ws = graftsWord word [g]
      rw [hG]
      simp [graftsWord]
  | j, g :: g' :: gs, _, fits, efits, same => by
      obtain ⟨hT, hS, hG⟩ := typed_enlargedBranch ta ea ws lab (dec := g.decoder) (j := j) sf hleg 0 g.links fits.1
        efits.1 (same g List.mem_cons_self)
      obtain ⟨hT', hS', hG'⟩ := typed_enlargedComb sf hleg hleg2 (j + 1) (g' :: gs) (List.cons_ne_nil _ _) fits.2
        efits.2 fun g'' h => same g'' (List.mem_cons_of_mem _ h)
      refine ⟨⟨trivial, ⟨hT, hT'⟩, ?_⟩, hleg, ?_⟩
      · show ws.word ea.leg2 = (ta.enlargedBranch ea ws lab A g.decoder j 0 g.links).src ws ++
          (ta.enlargedComb ea ws lab A (j + 1) (g' :: gs)).src ws
        rw [hleg2, hS, hS']
      · show (ta.enlargedBranch ea ws lab A g.decoder j 0 g.links).tgt ws ++
          (ta.enlargedComb ea ws lab A (j + 1) (g' :: gs)).tgt ws = graftsWord word (g :: g' :: gs)
        rw [hG, hG']
        simp [graftsWord]

/-- **The enlarged island tree is typed**, from the root `[Aᵛ, A]` to the contour word of the grafts. -/
theorem typed_enlargedTree {word : ℕ → Word} {gs : List GraftedDecoder} (sf : ta.StrandFits ws A)
    (ef : ea.Fits ta ws A gs) (fits : ta.GraftsFit ws A word 0 gs)
    (same : ∀ g ∈ gs, ∀ l ∈ g.links, word l.2.1 = word l.1) (hgs : gs ≠ []) :
    (ta.enlargedTree ea ws lab A gs).Typed ws ∧ (ta.enlargedTree ea ws lab A gs).src ws = [(A, true), (A, false)] ∧
      (ta.enlargedTree ea ws lab A gs).tgt ws = graftsWord word gs := by
  obtain ⟨hT, hS, hG⟩ := typed_enlargedComb ta ea ws lab sf ef.leg ef.leg2 0 gs hgs fits ef.grafts same
  refine ⟨⟨trivial, hT, ?_⟩, ef.root, hG⟩
  show ws.word ea.leg = (ta.enlargedComb ea ws lab A 0 gs).src ws
  rw [ef.leg, hS]

/-- **The enlarged recipe of an island owner is typed** (Section 14), from the input `[Nᵛ]` to the contour word of the
grafts. -/
theorem typed_islandJE {word : ℕ → Word} {gs : List GraftedDecoder} (ad : IslandAddrs) {N : ℕ} (chartL : ℕ)
    (hin : ws.word ad.input = [(N, true)]) (sf : ta.StrandFits ws A) (ef : ea.Fits ta ws A gs)
    (fits : ta.GraftsFit ws A word 0 gs) (same : ∀ g ∈ gs, ∀ l ∈ g.links, word l.2.1 = word l.1) (hgs : gs ≠ []) :
    (islandJE ta ea ws lab A ad N chartL gs).Typed ws ∧ (islandJE ta ea ws lab A ad N chartL gs).src ws = [(N, true)] ∧
      (islandJE ta ea ws lab A ad N chartL gs).tgt ws = graftsWord word gs := by
  obtain ⟨hT, hS, hG⟩ := typed_enlargedTree ta ea ws lab sf ef fits same hgs
  refine ⟨⟨trivial, hT, ?_⟩, hin, hG⟩
  show ws.word ea.root = (ta.enlargedTree ea ws lab A gs).src ws
  rw [ef.root, hS]

end Typing

end SymPlGH.Record.Direct
