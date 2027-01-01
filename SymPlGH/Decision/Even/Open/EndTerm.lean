module

public import SymPlGH.Decision.Even.PlaneMaps
public import SymPlGH.Decision.Even.Sound

/-!
# The end terms of the open reduction in replay coordinates

Theorem 42.1: at the end only one or two marked trees remain, joined to old content. Each tree is thickened
out to its marks and all old wires are cut at its contour, twice for a returning edge; a tree joining two
boundary arcs leaves two regions, one on each interval, and two trees reaching one boundary arc each leave a
single region with the two intervals. Every region then gives an allowed map from the ordered contour word to
the unit by planar composition.

The marked trees at the end of the reduction are trees of the strand `A_L` (`StrandTree`): COPY
vertices of the strand, strips (the passage of the strand through an old word), decoders and marks.
Hosts never survive to the end: a black face with two corners is closed by the trace identity
`Tr(P_x Q_y j_R(f) j_L(g)) = q^{-1} f_y g_x` of Lemma 14.9, so the components left are root trees with
grafted decoders and strips, each of one strand. A tree is read in its contour order from its root leg:
a strip through the word `W` meets the dual word `W^∨` before its child and `W` after it, so that the
passage of a strand along the contour enters `W^∨` first (the curried replay of Lemma 14.7 on
`X^∨ Z X`).

* `StrandKit`: the strand data the end trees read (colours, letter dimensions, the passage blocks of
  the strand, the decoders with their input words).
* `StrandTree.val`: the tensor of a tree at the colour of its root leg, the colour of its marks and the
  assignment of its contour word.
* `EndTerm`: one tree with the second mark inside and its two intervals closed by allowed maps, or two
  one-mark trees joined by one allowed map (either contour order); allowed maps are the members of a
  family `S` of plane maps (`PlaneMaps`).
* `OpenReduction`: every neutral table of a cyclic datum is a nonzero multiple of a table with values in
  `ℚ(ζ_N)`, `N` the tag period, a nonzero multiple of whose mixed replica is a finite sum of end terms, read on
  the replica colours of the marks.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Decision.Even.Open

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Replica SymPlGH.TwoSorted
open SymPlGH.Decision.Arithmetic

/-- **The strand data of the end trees** (for Theorem 42.1: the pieces of one strand): the
number `q` of colours of the strand, the dimensions of the old letters, the blocks of the passage of
the strand through the old letters (`pass x j i a' a`: input colour `i`, output colour `j`), and the
decoders, each with its input word and its entries `entry d x z` at the colour `x` and the input
assignment `z`. -/
structure StrandKit where
  q : ℕ
  dim : ℕ → ℕ
  pass : Blocks ℂ
  decWord : ℕ → Word
  decEntry : ℕ → ℕ → List ℕ → ℂ

mutual
/-- **A tree of one strand** (for Theorem 42.1): a COPY vertex with its children in cyclic order
after the root leg, a strip through an old word on the root leg, a decoder, or a mark. -/
inductive StrandTree
  | copy (cs : StrandForest)
  | strip (W : Word) (c : StrandTree)
  | decoder (d : ℕ)
  | mark

/-- The children of a COPY vertex, in cyclic order after its root leg. -/
inductive StrandForest
  | nil
  | cons (t : StrandTree) (rest : StrandForest)
end

variable (K : StrandKit)

mutual
/-- The contour word of a tree: the old letters met in contour order from the root leg. -/
def StrandTree.word : StrandTree → Word
  | .copy cs => cs.word
  | .strip W c => WordNode.dualWord W ++ (c.word ++ W)
  | .decoder d => K.decWord d
  | .mark => []

/-- The contour word of a forest. -/
def StrandForest.word : StrandForest → Word
  | .nil => []
  | .cons t rest => t.word ++ rest.word
end

mutual
/-- The number of marks of a tree. -/
def StrandTree.marks : StrandTree → ℕ
  | .copy cs => cs.marks
  | .strip _ c => c.marks
  | .decoder _ => 0
  | .mark => 1

/-- The number of marks of a forest. -/
def StrandForest.marks : StrandForest → ℕ
  | .nil => 0
  | .cons t rest => t.marks + rest.marks
end

mutual
/-- The contour word before the first mark (the whole word when there is no mark). -/
def StrandTree.wordB : StrandTree → Word
  | .copy cs => cs.wordB
  | .strip W c => if c.marks = 0 then WordNode.dualWord W ++ (c.word K ++ W) else WordNode.dualWord W ++ c.wordB
  | .decoder d => K.decWord d
  | .mark => []

/-- The contour word of a forest before its first mark. -/
def StrandForest.wordB : StrandForest → Word
  | .nil => []
  | .cons t rest => if t.marks = 0 then t.word K ++ rest.wordB else t.wordB
end

mutual
/-- The contour word after the first mark (empty when there is no mark). -/
def StrandTree.wordA : StrandTree → Word
  | .copy cs => cs.wordA
  | .strip W c => if c.marks = 0 then [] else c.wordA ++ W
  | .decoder _ => []
  | .mark => []

/-- The contour word of a forest after its first mark. -/
def StrandForest.wordA : StrandForest → Word
  | .nil => []
  | .cons t rest => if t.marks = 0 then rest.wordA else t.wordA ++ rest.word K
end

mutual
/-- **The tensor of a tree** at the colour `p` of its root leg, the colour `m` of its marks and the
assignment `o` of its contour word. -/
def StrandTree.val : StrandTree → ℕ → ℕ → List ℕ → ℂ
  | .copy cs, p, m, o => cs.val p m o
  | .strip W c, p, m, o =>
      ∑ i : Fin K.q, wordBlock K.q K.pass W p i.val (o.take W.length).reverse (o.drop (W.length + (c.word K).length)) *
        c.val i.val m ((o.drop W.length).take (c.word K).length)
  | .decoder d, p, _, o => K.decEntry d p o
  | .mark, p, m, _ => if p = m then 1 else 0

/-- The product of the tensors of the children at one colour. -/
def StrandForest.val : StrandForest → ℕ → ℕ → List ℕ → ℂ
  | .nil, _, _, _ => 1
  | .cons t rest, p, m, o =>
      t.val p m (o.take (t.word K).length) * rest.val p m (o.drop (t.word K).length)
end

/-- **An end term of the open reduction** (for Theorem 42.1), with allowed maps in the family `S`: one tree
with both marks (its root leg the first, one mark inside) and its two intervals closed by allowed
maps, or two trees with one mark each (their root legs) joined by one allowed map on the two
intervals, in either contour order. -/
inductive EndTerm (S : PlaneMaps K.dim ℂ)
  | oneTree (t : StrandTree) (g₁ g₂ : List ℕ → ℂ) (hmarks : t.marks = 1)
      (h₁ : S.mem (t.wordB K) g₁) (h₂ : S.mem (t.wordA K) g₂)
  | twoTrees (t₁ t₂ : StrandTree) (g : List ℕ → ℂ) (swap : Bool) (hm₁ : t₁.marks = 0) (hm₂ : t₂.marks = 0)
      (h : S.mem (if swap then t₂.word K ++ t₁.word K else t₁.word K ++ t₂.word K) g)

/-- **The value of an end term** at the colours `m₁` (first mark) and `m₂` (second mark). -/
def EndTerm.value {S : PlaneMaps K.dim ℂ} : EndTerm K S → ℕ → ℕ → ℂ
  | .oneTree t g₁ g₂ _ _ _, m₁, m₂ =>
      sumOver K.dim (t.wordB K) fun yb => sumOver K.dim (t.wordA K) fun ya =>
        g₁ yb * t.val K m₁ m₂ (yb ++ ya) * g₂ ya
  | .twoTrees t₁ t₂ g swap _ _ _, m₁, m₂ =>
      sumOver K.dim (t₁.word K) fun y₁ => sumOver K.dim (t₂.word K) fun y₂ =>
        t₁.val K m₁ 0 y₁ * (if swap then g (y₂ ++ y₁) else g (y₁ ++ y₂)) * t₂.val K m₂ 0 y₂

/-- **The open reduction of Theorem 42.1 at a cyclic datum** (the containment of Theorem 42.1 in replay
coordinates): for some embedding `e` of the field of the datum, the reading of every neutral table is a
nonzero multiple of a table `g` with values in `ℚ(ζ_N)`, `N` the tag period of the datum, and a nonzero
multiple of the mixed replica of `g` at the digit exponents `lam` is a finite sum of end terms, the replica
colours of the marks read as colours of the strand through `σ`. -/
def OpenReduction (S : PlaneMaps K.dim ℂ) {q entryPeriod : ℕ} {Pr : Presentation q q} {Rp : ResiduePalette Pr}
    {Dp : FramedProductData Pr Rp} (Cy : FramedCyclicPresentation Dp entryPeriod) {d : ℕ} (lam : Fin d → ℕ)
    (σ : (Fin d → Fin q) ≃ Fin K.q) : Prop :=
  ∃ e : Cy.field.K →+* ℂ, ∀ f ∈ Cy.leftNeutralTables,
    ∃ (g : Fin q × Fin q → cycField Cy.tagPeriod) (κ : ℂ), κ ≠ 0 ∧ (∀ z, e (f z) = κ * (g z : ℂ)) ∧
      ∃ c : ℂ, c ≠ 0 ∧ ∃ terms : List (EndTerm K S),
        zipL d (Matrix.of fun x y => (terms.map fun t => t.value K (σ x).val (σ y).val).sum) =
          c • mixedReplica Cy.tagPeriod lam g

end SymPlGH.Decision.Even.Open
