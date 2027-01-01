module

public import SymPlGH.Even.Direct.IslandGramRays
public import SymPlGH.Even.Direct.IslandTransparent
public import SymPlGH.Even.Direct.IslandRangeTest
public import SymPlGH.Even.Direct.HostPassage
public import SymPlGH.Even.Direct.Table.TableDualChain
public import SymPlGH.Even.Direct.PassageAlgebra

/-!
# A detached tree in the coordinates of the wires, its Gram matrix and its line (Lemma 14.22)

The proof of Lemma 14.22 reads a closed tree of one side on the string of the auxiliary wires that cross the boundary of
its disc. In the coordinates of the wires a tree is built from four nodes (`GTree`): the empty product (an equality
tensor with no further leg), the product of two trees at the colour of their common leg (an equality tensor), a
crossing of the leg by a string `Y`, read from the root, and a listed readout on a string `Z`. A tree has a vector on
its contour string at each colour of its open leg (`GTree.state`), and the vector of the closed tree sums that colour
(`GTree.psi`).

* For a subtree with an open leg the proof keeps the Gram matrix with one index for the colour of the open leg
  (`GTree.msg`): an equality tensor, a crossing by a string and a readout act on these matrices by fixed maps, and the
  Gram matrix computed on the tree is the Gram matrix of the vector (`GTree.gram`).
* Both conditions of the proof depend on the line of the Gram matrix only (`GTree.ray`, `GTree.rayOf_msg`): the line is
  computed on the tree from the lines of its parts.
* The matrices of the trees of a side lie in a family with finitely many lines (`GTree.msg_mem`, `GTree.ray_mem`).
* The vector is transparent to the colour of the other side (`GTree.oppositeLeg`, `GTree.psi_natural`).
* Closing the last leg: the matrix `A_ψ` with the rows `(z, x)` and the entries of `P_{zx}[Y] ψ` has the Gram matrix
  computed on the tree (`GTree.counit_msg`), so `ψ = 0` exactly when the line of `A_ψ A_ψ^*` is zero
  (`GTree.psi_zero_iff`), and the range condition of a displacement wire is a test on that line
  (`GTree.range_iff_ray`).

Lemma 14.22.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open scoped BigOperators Matrix

/-- **A closed tree of one side in the coordinates of the wires** (proof of Lemma 14.22): the empty product, the
product of two trees at the colour of their common leg, the crossing of the leg by a string read from the root, and a
listed readout on a string. -/
inductive GTree
  | unit
  | prod (a b : GTree)
  | strip (Y : Word) (c : GTree)
  | dec (l : ℕ) (Z : Word)

namespace GTree

/-- The contour string of a tree. -/
def word : GTree → Word
  | unit => []
  | prod a b => a.word ++ b.word
  | strip Y c => Y ++ (c.word ++ WordNode.dualWord Y)
  | dec _ Z => Z

section Values

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K) (s : Bool)

/-- **The vector of a tree** on its contour string, at the colour of its open leg. -/
def state : GTree → List ℕ → ℕ → K
  | unit => fun _ _ => 1
  | prod a b => fun u x => state a (u.take a.word.length) x * state b (u.drop a.word.length) x
  | strip Y c => T.stripLeg s Y (state c)
  | dec l Z => fun z x => T.old.coupon l [] (Z ++ [(T.L.strand s, false)]) (z ++ [x]) []

/-- **The vector of the closed tree**: the colour of the last leg summed. -/
def psi (g : GTree) (u : List ℕ) : K := ∑ x : Fin T.q, g.state T s u x.val

/-- **The Gram matrix of a tree with an open leg**, computed on the tree: the empty product, the contraction at an
equality tensor, the map of a crossing by a string, and the matrix of a readout. -/
def msg : GTree → GramMsg T.q K
  | unit => fun r r' => (if r.2.1 = r.2.2 then 1 else 0) * (if r'.2.1 = r'.2.2 then 1 else 0)
  | prod a b => gramCopy (msg a) (msg b)
  | strip Y c => T.stripGram s Y (msg c)
  | dec l Z => T.decoderGram s l Z

/-- **The Gram matrix computed on the tree is the Gram matrix of its vector.** -/
theorem gram : ∀ g : GTree, gramOn T.old.dim g.word (T.gramArray s g.word (g.state T s)) = g.msg T s
  | unit => T.gramOn_nil s
  | prod a b => by
      show gramOn T.old.dim (a.word ++ b.word) (T.gramArray s (a.word ++ b.word)
        (fun w i => a.state T s (w.take a.word.length) i * b.state T s (w.drop a.word.length) i)) = _
      rw [T.gramOn_append, gram a, gram b]
      rfl
  | strip Y c => by
      show gramOn T.old.dim (Y ++ (c.word ++ WordNode.dualWord Y))
        (T.gramArray s (Y ++ (c.word ++ WordNode.dualWord Y)) (T.stripLeg s Y (c.state T s))) = _
      rw [T.gramOn_strip, gram c]
      rfl
  | dec _ _ => rfl

/-- The readouts of a tree are listed readouts of the side, its strings are strings of wires, and the strings of its
crossings are based at the source one. -/
def Good : GTree → Prop
  | unit => True
  | prod a b => Good a ∧ Good b
  | strip Y c => (∀ x ∈ Y, x.1 ∈ T.oldLetters) ∧ PathChain T.letterPath 1 Y ∧ Good c
  | dec l Z => l ∈ T.decoders s ∧ ∀ x ∈ Z, x.1 ∈ T.oldLetters

theorem good_word : ∀ g : GTree, g.Good T s → ∀ x ∈ g.word, x.1 ∈ T.oldLetters
  | unit, _, x, hx => absurd hx List.not_mem_nil
  | prod a b, ⟨ha, hb⟩, x, hx => by
      rcases List.mem_append.1 hx with h | h
      · exact good_word a ha x h
      · exact good_word b hb x h
  | strip Y c, ⟨hY, _, hc⟩, x, hx => by
      rcases List.mem_append.1 hx with h | h
      · exact hY x h
      · rcases List.mem_append.1 h with h | h
        · exact good_word c hc x h
        · exact forall_dualWord_fst hY x h
  | dec _ _, ⟨_, hZ⟩, x, hx => hZ x hx

/-- **The vector of a tree is transparent to the colour of the other side**, at every colour of its open leg: a
readout lets it slide, it passes an equality tensor, and a crossing by a string by the source cube. -/
theorem oppositeLeg (cubes : T.OldWordCubes) : ∀ g : GTree, g.Good T s → T.OppositeLeg s g.word (g.state T s)
  | unit, _ => T.oppositeLeg_nil s
  | prod a b, ⟨ha, hb⟩ => T.oppositeLeg_append (oppositeLeg cubes a ha) (oppositeLeg cubes b hb)
  | strip Y c, ⟨hY, based, hc⟩ => T.oppositeLeg_strip (cubes Y hY based) hY (oppositeLeg cubes c hc)
  | dec _ Z, ⟨hl, hZ⟩ => T.oppositeLeg_decoder hl Z hZ

/-- **The vector of a closed tree commutes with the passages of the colour of the other side.** -/
theorem psi_natural (cubes : T.OldWordCubes) (g : GTree) (good : g.Good T s) :
    IsNaturalState T.old.dim T.q (T.pass (!s)) g.word (g.psi T s) :=
  T.natural_of_oppositeLeg (g.oppositeLeg T s cubes good)

/-- The counit of the Gram matrix of the tree, entry by entry. -/
theorem counit_eq (g : GTree) :
    gramCounit (g.msg T s) = fun r r' => sumOver T.old.dim g.word (fun y =>
      sumOver T.old.dim g.word (fun u => wordBlock T.q (T.pass s) g.word r.1.val r.2.val y u * g.psi T s u) *
        star (sumOver T.old.dim g.word (fun u =>
          wordBlock T.q (T.pass s) g.word r'.1.val r'.2.val y u * g.psi T s u))) := by
  rw [← g.gram T s]
  funext r r'
  unfold gramCounit gramOn ReplayTable.gramArray psi
  simp only [Finset.mul_sum]
  simp only [sumOver_finset_sum]
  simp only [star_sum, Finset.sum_mul_sum]
  simp only [sumOver_finset_sum]

/-- **Closing the last leg**: the counit of the Gram matrix of the tree is `A_ψ A_ψ^*`, for the matrix `A_ψ` with the
rows `(z, x)` and the entries of `P_{zx}[Y] ψ`. -/
theorem counit_msg (g : GTree) :
    gramCounit (g.msg T s) = IslandGram.reader T s g.word (g.psi T s) *
      (IslandGram.reader T s g.word (g.psi T s))ᴴ := by
  rw [counit_eq]
  ext r r'
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, IslandGram.reader]
  rw [sumOver_eq_sum_wordAssign]

end Values

section Rays

variable {K : Type} [Field K] [StarRing K] [DecidableEq K] (T : ReplayTable K) (s : Bool)

/-- **The line of the Gram matrix of a tree**, computed on the tree from the lines of its parts. -/
def ray : GTree → Option (GramMsg T.q K)
  | unit => rayOf (msg T s unit)
  | prod a b => copyRay (ray a) (ray b)
  | strip Y c => T.wrapWordRay s Y (ray c)
  | dec l Z => T.decoderRay s l Z

/-- **The line computed on the tree is the line of its Gram matrix.** -/
theorem rayOf_msg : ∀ g : GTree, rayOf (g.msg T s) = g.ray T s
  | unit => rfl
  | prod a b => by
      show rayOf (gramCopy (a.msg T s) (b.msg T s)) = _
      rw [rayOf_gramCopy, rayOf_msg a, rayOf_msg b]
      rfl
  | strip Y c => by
      show rayOf (T.stripGram s Y (c.msg T s)) = _
      rw [T.rayOf_stripGram, rayOf_msg c]
      rfl
  | dec _ _ => rfl

variable {T s} {Act : Set (GramMsg T.q K)}

theorem stripGram_mem (F : T.RayFamily s Act) :
    ∀ Y : Word, (∀ x ∈ Y, x.1 ∈ T.oldLetters) → ∀ G ∈ Act, T.stripGram s Y G ∈ Act
  | [], _, G, hG => by rw [T.stripGram_nil]; exact hG
  | a :: Y, hY, G, hG => by
      rw [show a :: Y = [a] ++ Y from rfl, T.stripGram_append]
      exact F.wrap a (hY a List.mem_cons_self) _
        (stripGram_mem F Y (fun x hx => hY x (List.mem_cons_of_mem _ hx)) G hG)

/-- **The Gram matrices of the trees of a side lie in the family of the side.** -/
theorem msg_mem (F : T.RayFamily s Act) : ∀ g : GTree, g.Good T s → g.msg T s ∈ Act
  | unit, _ => F.empty
  | prod a b, ⟨ha, hb⟩ => F.copy _ (msg_mem F a ha) _ (msg_mem F b hb)
  | strip Y c, ⟨hY, _, hc⟩ => stripGram_mem F Y hY _ (msg_mem F c hc)
  | dec _ Z, ⟨hl, hZ⟩ => F.leaf _ hl Z hZ

/-- **The line of a tree of a side is one of the finitely many lines of the table of the side.** -/
theorem ray_mem (F : T.RayFamily s Act) (g : GTree) (good : g.Good T s) : g.ray T s ∈ F.table := by
  rw [← g.rayOf_msg T s]
  exact F.mem_table.mpr ⟨_, msg_mem F g good, rfl⟩

variable (T s)

/-- The line of the matrix `A_ψ A_ψ^*` of the closed tree. -/
def rootRay (g : GTree) : Option (GramRoot T.q K) := counitRay (g.ray T s)

theorem rootRay_eq (g : GTree) : g.rootRay T s = rayOf (gramCounit (g.msg T s)) := by
  rw [rootRay, ← g.rayOf_msg T s, rayOf_gramCounit]

omit [StarRing K] in
theorem rayOf_eq_none {ι : Type} [Fintype ι] {G : Matrix ι ι K} : rayOf G = none ↔ G = 0 := by
  refine ⟨fun h => ?_, fun h => h ▸ rayOf_zero⟩
  obtain ⟨c, hc, e⟩ := rayRep_rayOf G
  rw [h] at e
  have e' : c • G = 0 := e.symm
  rcases smul_eq_zero.1 e' with h | h
  · exact absurd h hc
  · exact h

/-- **`ψ = 0` exactly when the line of `A_ψ A_ψ^*` is zero**, in a field with a star-compatible embedding into `ℂ`:
the rows of `A_ψ` at one colour `z` sum to `ψ`, since every row of the passage of a string is a resolution of the
identity. -/
theorem psi_zero_iff (ι : K →+* ℂ) (hι : ∀ a, ι (star a) = star (ι a)) (g : GTree)
    (old : ∀ a ∈ g.word, a.1 ∈ T.oldLetters) :
    g.rootRay T s = none ↔ ∀ y, Valid T.old.dim g.word y → g.psi T s y = 0 := by
  rw [rootRay_eq, rayOf_eq_none, counit_msg]
  have key := IslandGram.fixes_gram_iff ι hι (0 : Matrix (Fin T.q × Fin T.q) (Fin T.q × Fin T.q) K)
    (IslandGram.reader T s g.word (g.psi T s))
  simp only [Matrix.zero_mul] at key
  rw [eq_comm, key, eq_comm]
  constructor
  · intro h y vy
    have hq : 0 < T.q := by
      rcases Nat.eq_zero_or_pos T.q with h0 | h0
      · exact absurd (by rw [h0, Nat.cast_zero]) T.q_nonzero
      · exact h0
    obtain ⟨t, ht⟩ := exists_wordAssign_of_valid (dim := T.old.dim) vy
    have row : ∀ x : Fin T.q, sumOver T.old.dim g.word (fun u =>
        wordBlock T.q (T.pass s) g.word 0 x.val y u * g.psi T s u) = 0 := by
      intro x
      have e := congrFun (congrFun h (⟨0, hq⟩, x)) t
      simp only [IslandGram.reader, Matrix.zero_apply, ht] at e
      exact e
    have sum0 := Finset.sum_eq_zero (s := (Finset.univ : Finset (Fin T.q))) fun x _ => row x
    rw [← sumOver_finset_sum] at sum0
    simp only [← Finset.sum_mul] at sum0
    rw [sumOver_congr T.old.dim g.word (fun u vu => by
      rw [wordBlock_rowSum (T.magic s) g.word old 0 hq y u vy vu])] at sum0
    rwa [MagicBlocks.sumOver_delta T.old.dim g.word y vy] at sum0
  · intro h
    ext r t
    simp only [IslandGram.reader, Matrix.zero_apply]
    rw [sumOver_congr T.old.dim g.word (fun u vu => by rw [h u vu, mul_zero])]
    exact sumOver_zero_gen T.old.dim g.word


variable {X : T.FoldedExtraction}

/-- **The displacement wire of a closed tree** (proof of Lemma 14.22): none when the line of `A_ψ A_ψ^*` is zero, and
otherwise the first base vector of the side whose projection fixes that line. -/
def chooseWire (I : T.IslandCompletion X s) (g : GTree) : Option ℕ :=
  match g.rootRay T s with
  | none => none
  | some G => (T.vacua s).find? fun ω => rangeRay (IslandGram.readChart T X s I.chart ω) (some G)

/-- The range test of a base vector on the line of the closed tree is the range condition. -/
theorem range_iff_ray (ι : K →+* ℂ) (hι : ∀ a, ι (star a) = star (ι a)) (I : T.IslandCompletion X s)
    (g : GTree) (ω : ℕ) :
    rangeRay (IslandGram.readChart T X s I.chart ω) (g.rootRay T s) = true ↔
      IslandRangeConj T X s I.chart ω g.word (g.psi T s) := by
  obtain ⟨c, hc, e⟩ := rayRep_rayOf (gramCounit (g.msg T s))
  rw [IslandGram.range_iff_ray T X s I.chart ω g.word (g.psi T s) ι hι (rayRep (g.rootRay T s))
    ⟨c, hc, by rw [rootRay_eq, e, counit_msg]⟩]
  simp [rangeRay]

/-- **A wire that is found passes the range condition**, and the tree does not vanish. -/
theorem chooseWire_spec (ι : K →+* ℂ) (hι : ∀ a, ι (star a) = star (ι a)) (I : T.IslandCompletion X s)
    (g : GTree) {ω : ℕ} (h : chooseWire T s I g = some ω) :
    ω ∈ T.vacua s ∧ IslandRangeConj T X s I.chart ω g.word (g.psi T s) ∧ g.rootRay T s ≠ none := by
  unfold chooseWire at h
  split at h
  · exact absurd h (by simp)
  · rename_i G hG
    refine ⟨List.mem_of_find?_eq_some h, ?_, by rw [hG]; simp⟩
    rw [← range_iff_ray T s ι hι I g ω, hG]
    exact List.find?_some (p := fun ω => rangeRay (IslandGram.readChart T X s I.chart ω) (some G)) h

/-- **No wire is found exactly when the tree vanishes**, when every nonzero closed tree has some base vector of the
side passing the range condition. -/
theorem chooseWire_eq_none (ι : K →+* ℂ) (hι : ∀ a, ι (star a) = star (ι a)) (I : T.IslandCompletion X s)
    (g : GTree) (old : ∀ a ∈ g.word, a.1 ∈ T.oldLetters)
    (exists_wire : (∃ y, Valid T.old.dim g.word y ∧ g.psi T s y ≠ 0) →
      ∃ ω ∈ T.vacua s, IslandRangeConj T X s I.chart ω g.word (g.psi T s)) :
    chooseWire T s I g = none ↔ ∀ y, Valid T.old.dim g.word y → g.psi T s y = 0 := by
  rw [← psi_zero_iff T s ι hι g old]
  constructor
  · intro h
    by_contra hne
    have nz : ∃ y, Valid T.old.dim g.word y ∧ g.psi T s y ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hne ((psi_zero_iff T s ι hι g old).2 hall)
    obtain ⟨ω, hω, range⟩ := exists_wire nz
    obtain ⟨G, hG⟩ := Option.ne_none_iff_exists'.mp hne
    unfold chooseWire at h
    rw [hG] at h
    simp only at h
    rw [List.find?_eq_none] at h
    have := h ω hω
    rw [← hG, range_iff_ray T s ι hι I g ω] at this
    exact this range
  · intro h
    unfold chooseWire
    rw [h]

end Rays

end GTree

end SymPlGH.Paper.Section14Record
