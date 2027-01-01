module

public import SymPlGH.Paper.CellAtZeroBipartite
public import SymPlGH.Paper.Classification.B3LiftOrdinary
public import SymPlGH.Paper.Classification.B3LiftSortedConverse
public import SymPlGH.Paper.Classification.B3ForwardCell

/-!
# The chain of the proof of Theorem B as reductions in both directions

The proof of Theorem B passes from a block `A` to the cell at zero `D₀` of the
block without magnitudes through a purification (Lemma 18.4), the block
without magnitudes (Lemmas 20.4 and 20.5) and the cell `(0, 0)`
(Theorem 25.5). Given the class tests of the purification and a presentation
of the block without magnitudes, which a normal form of `A` supplies, each
link is a reduction in both directions with no hypothesis on complexity, so
the problems of `A` and of `D₀` reduce to each other; `D₀` is a Hadamard part
of the normal form of the run. For a bipartite block the links are those of
the bipartite problems, and the problems are those of the bipartite doubles
(Theorem 2.3).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper

open PlanarCounting.Statement SymPlGH.GHStatement SymPlGH.Structure SymPlGH.Structure.Grid
open SymPlGH.Assembly SymPlGH.Paper.Formula SymPlGH.Paper.Choices SymPlGH.Problem
open scoped BigOperators

/-- A finite-query reduction between equal problems. -/
def publicFiniteQuery_congr {a b c d : Σ n, Presentation n} (h₁ : a = b) (h₂ : c = d)
    (R : PublicFiniteQuery a.2 c.2) : PublicFiniteQuery b.2 d.2 := by
  subst h₁
  subst h₂
  exact R

/-- **The chain of Theorem B (3) in both directions, from the lift and its
grid**, nonbipartite blocks. Given the prime purification `P'` of a zero-free
symmetric block, the class tests for `P'`, a lift power and an ordinary
presentation of the lift, the block has a normal form `F` and the cell at zero
is the matrix of a presentation `D`, a twinned Hadamard matrix and a Hadamard
part of `F`, such that the problems of the block and of `D` reduce to each
other. No hypothesis on complexity enters. -/
theorem cellAtZero_queries_of_grid {q : ℕ} (P : Presentation q) (hq : 0 < q)
    (zeroFree : ∀ i j, P.interaction.table i j ≠ 0) (pure : P.field.K → ℂ)
    (hpure : IsPrimeGroupPurification (purificationPresentation P)
      (presentationComplexEmbedding (purificationPresentation P))
      (fun _ : Unit => 1) (binaryFamily P.interaction) pure)
    (pass : (EdgeProblem.ordinary (primePurifiedExactPresentation P pure)).M1Pass) (k : ℕ)
    (power : LiftPower (EdgeProblem.ordinary (primePurifiedExactPresentation P pure)).entry k)
    (G0 : GridPresentation (EdgeProblem.ordinary (OrdinaryLift.Input.lift
      ⟨primePurifiedExactPresentation P pure, hq,
        (isPurification_primePurifiedExact P pure hpure zeroFree).1,
        (isPurification_primePurifiedExact P pure hpure zeroFree).2.1, pass.2, k, power⟩)).entry)
    (mode : G0.IsOrdinary) :
    ∃ F : NormalForm P.denotation.table, ∃ (m : ℕ) (D : Presentation m),
      SymPlGH.Paper.IsTwinnedHadamard D ∧ F.IsHadamardPartOf (Matrix.of D.denotation.table) ∧
      Nonempty (PublicFiniteQuery P D) ∧ Nonempty (PublicFiniteQuery D P) := by
  let queries := primePurificationPublicQueries P pure hpure
  have hP := isPurification_primePurifiedExact P pure hpure zeroFree
  let P' := primePurifiedExactPresentation P pure
  have hpur : IsPurification (EdgeProblem.ordinary P).entry (EdgeProblem.ordinary P').entry := hP
  let I : OrdinaryLift.Input q := ⟨P', hq, hP.1, hP.2.1, pass.2, k, power⟩
  let R : OrdinaryRun (EdgeProblem.ordinary P).entry :=
    ⟨(EdgeProblem.ordinary P').entry, hpur, Choices.OrdinaryLift.liftData I⟩
  obtain ⟨G, ord, red⟩ := exists_ordinary_reduced_of_eq (Choices.OrdinaryLift.liftData_table I).symm
    G0.absorb (G0.absorb_isOrdinary mode) G0.absorb_reduced
  have hA : ∀ x y, SymPlGH.Bridge.qbarComplexEmbedding (P.denotation.table x y) ≠ 0 := fun x y =>
    (map_ne_zero _).mpr ((map_ne_zero _).mpr (zeroFree x y))
  -- the normal form of the run, and its cell at zero
  let F := ordinaryRunForm (A := P.denotation.table) hA R pass.2 hq G ord red
  have hHP := ordinaryZeroSheet_isHadamardPart (A := P.denotation.table) hA R pass hq G ord red
  obtain ⟨G', ord', red', hHP'⟩ :=
    exists_ordinary_reduced_hadamardPart_of_eq (Choices.OrdinaryLift.liftData_table I) G ord red hHP
  have sheet := EdgeProblem.zeroSheet_isSheet (.ordinary I.lift) G' (I.lifted pass.1) ord'
  -- the queries of the lift and of the cell at zero
  obtain ⟨liftToBlock⟩ := I.liftQuery
  obtain ⟨toSheet⟩ := nonempty_zeroSheetQuery (.ordinary I.lift) G' (I.lifted pass.1) ord'
  obtain ⟨fromSheet⟩ := cellQuery (.ordinary I.lift) G' (I.lifted pass.1) ord' red'
  refine ⟨F, _, Formula.ordinaryZeroSheet I.lift G',
    (SymPlGH.Paper.isTwinnedHadamard_iff_isSheet _).2 sheet, ?_,
    ⟨toSheet.comp (I.blockFromLiftQuery.comp queries.1)⟩,
    ⟨queries.2.comp (liftToBlock.comp fromSheet)⟩⟩
  -- the cell at zero over the algebraic numbers
  let e : Fin (EdgeProblem.zeroRowCount (S := .ordinary I.lift) G') ≃
      {x : Fin (EdgeProblem.ordinary I.lift).rows // G'.leftWord x = fun _ => false} :=
    Equiv.ofBijective (fun i => ⟨EdgeProblem.zeroRow (S := .ordinary I.lift) G' i,
      EdgeProblem.zeroRow_word (S := .ordinary I.lift) G' i⟩)
      ⟨fun i j h => EdgeProblem.zeroRow_injective (S := .ordinary I.lift) G' (congrArg Subtype.val h),
        fun x => by
          obtain ⟨i, hi⟩ := EdgeProblem.zeroRow_onto (S := .ordinary I.lift) G' x.1 x.2
          exact ⟨i, Subtype.ext hi⟩⟩
  have hrel := hHP'.relabel e
  exact IsHadamardPart.of_map SymPlGH.Bridge.qbarComplexEmbedding.injective
    (exists_preimage_of_isOfFinOrder _) (NormalForm.hadamard_ne_zero F) hrel

/-- **The chain of Theorem B (3) in both directions, from the lift and its
grid**, bipartite blocks. Given the prime purification `B'` of a zero-free
rectangular block on two nonempty sides, the class tests for `B'`, a lift
power and a presentation of the lift, the block has a bipartite normal form
`Fb`, and the cell at zero is a twinned Hadamard block `B₀`, a Hadamard part
of `Fb`, such that the problems of the bipartite doubles of the block and of
`B₀` reduce to each other. No hypothesis on complexity enters. -/
theorem cellAtZero_queries_of_grid_bipartite {l r : ℕ} (F : ExactFieldPresentation)
    (B : Fin l → Fin r → F.K) (hl : 0 < l) (hr : 0 < r) (zeroFree : ∀ i j, B i j ≠ 0)
    (pure : (SymPlGH.TwoSorted.unmarkedPresentation F B).symmetricBlockPresentation.field.K → ℂ)
    (hpure : IsPrimeGroupPurification
      (purificationPresentation (SymPlGH.TwoSorted.unmarkedPresentation F B).symmetricBlockPresentation)
      (presentationComplexEmbedding (purificationPresentation
        (SymPlGH.TwoSorted.unmarkedPresentation F B).symmetricBlockPresentation))
      (fun _ : Unit => 1)
      (binaryFamily (SymPlGH.TwoSorted.unmarkedPresentation F B).symmetricBlockPresentation.interaction)
      pure)
    (pass : (EdgeProblem.sorted F (primePurifiedCrossPresentation
      (SymPlGH.TwoSorted.unmarkedPresentation F B) pure).block).M1Pass) (k : ℕ)
    (power : LiftPower (EdgeProblem.sorted F (primePurifiedCrossPresentation
      (SymPlGH.TwoSorted.unmarkedPresentation F B) pure).block).entry k)
    (G0 : GridPresentation (SortedLift.Input.lift
      ⟨F, (primePurifiedCrossPresentation (SymPlGH.TwoSorted.unmarkedPresentation F B) pure).block,
        hl, hr, (isPurification_primePurifiedCross F B zeroFree pure hpure).1,
        (isPurification_primePurifiedCross F B zeroFree pure hpure).2.1, pass.2⟩ k).entry) :
    ∃ Fb : BipartiteNormalForm (fun x y => F.intoQbar (B x y)),
      ∃ (l₀ r₀ : ℕ) (B₀ : Fin l₀ → Fin r₀ → F.K), SymPlGH.Paper.IsTwinnedHadamardBlock F B₀ ∧
      Fb.IsHadamardPartOf (Matrix.of fun i j => F.intoQbar (B₀ i j)) ∧
      Nonempty (PublicFiniteQuery (SymPlGH.Paper.bipartiteDouble F B)
        (SymPlGH.Paper.bipartiteDouble F B₀)) ∧
      Nonempty (PublicFiniteQuery (SymPlGH.Paper.bipartiteDouble F B₀)
        (SymPlGH.Paper.bipartiteDouble F B)) := by
  let P0 := SymPlGH.TwoSorted.unmarkedPresentation F B
  let A := P0.symmetricBlockPresentation
  let C := primePurifiedCrossPresentation P0 pure
  have same : C.symmetricBlockPresentation = primePurifiedExactPresentation A pure :=
    primePurifiedCross_symmetricBlock_eq P0 pure hpure
  let queries := primePurificationPublicQueries A pure hpure
  have forward : PublicFiniteQuery A C.symmetricBlockPresentation := by
    rw [same]
    exact queries.1
  have reverse : PublicFiniteQuery C.symmetricBlockPresentation A := by
    rw [same]
    exact queries.2
  have hP := isPurification_primePurifiedCross F B zeroFree pure hpure
  let B' := C.block
  have hpur : IsPurification (EdgeProblem.sorted F B).entry (EdgeProblem.sorted F B').entry := hP
  let I : SortedLift.Input l r := ⟨F, B', hl, hr, hP.1, hP.2.1, pass.2⟩
  obtain ⟨lifted, -, -⟩ := sortedLift_atPower I k power pass.1
  let R : Run (EdgeProblem.sorted F B).entry :=
    ⟨(EdgeProblem.sorted F B').entry, hpur, Choices.SortedLift.liftData I k power⟩
  obtain ⟨G, red⟩ := exists_reduced_of_eq (Choices.SortedLift.liftData_table I k power).symm
    G0.absorb G0.absorb_reduced
  have hA : ∀ x y, SymPlGH.Bridge.qbarComplexEmbedding (F.intoQbar (B x y)) ≠ 0 := fun x y =>
    (map_ne_zero _).mpr ((map_ne_zero _).mpr (zeroFree x y))
  -- the normal form of the run, and its cell at zero
  let Fb := sortedRunForm (A := fun x y => F.intoQbar (B x y)) hA R pass.2 hl hr G red
  have hHP := sortedZeroSheet_isBlockHadamardPart (A := fun x y => F.intoQbar (B x y)) hA R pass
    hl hr G red
  obtain ⟨G', red', hHP'⟩ :=
    exists_reduced_blockHadamardPart_of_eq (Choices.SortedLift.liftData_table I k power) G red hHP
  have sheet := EdgeProblem.zeroSheet_isSheet (I.lift k) G' lifted trivial
  -- the queries of the lift and of the cell at zero
  let toLiftQ := I.toLiftQuery k (I.powerOK_of_liftPower k power)
  obtain ⟨liftToBlock⟩ := I.liftQuery k
  obtain ⟨toSheet⟩ := nonempty_zeroSheetQuery (I.lift k) G' lifted trivial
  obtain ⟨fromSheet⟩ := cellQuery (I.lift k) G' lifted trivial red'
  let B₀ := fun i j => (I.liftPres k 0).block (EdgeProblem.zeroRow (S := I.lift k) G' i)
    (EdgeProblem.zeroCol (S := I.lift k) G' j)
  have down : PublicFiniteQuery (EdgeProblem.sorted F B).member.2
      (EdgeProblem.sorted F B₀).member.2 :=
    toSheet.comp (toLiftQ.comp forward)
  have up : PublicFiniteQuery (EdgeProblem.sorted F B₀).member.2
      (EdgeProblem.sorted F B).member.2 :=
    reverse.comp (liftToBlock.comp fromSheet)
  have down' : PublicFiniteQuery (SymPlGH.Paper.bipartiteDouble F B)
      (SymPlGH.Paper.bipartiteDouble F B₀) :=
    publicFiniteQuery_congr (a := (EdgeProblem.sorted F B).member)
      (b := ⟨l + r, SymPlGH.Paper.bipartiteDouble F B⟩)
      (c := (EdgeProblem.sorted F B₀).member) (d := ⟨_, SymPlGH.Paper.bipartiteDouble F B₀⟩)
      (SymPlGH.Paper.member_sorted F B) (SymPlGH.Paper.member_sorted F B₀) down
  have up' : PublicFiniteQuery (SymPlGH.Paper.bipartiteDouble F B₀)
      (SymPlGH.Paper.bipartiteDouble F B) :=
    publicFiniteQuery_congr (a := (EdgeProblem.sorted F B₀).member)
      (b := ⟨_, SymPlGH.Paper.bipartiteDouble F B₀⟩)
      (c := (EdgeProblem.sorted F B).member) (d := ⟨l + r, SymPlGH.Paper.bipartiteDouble F B⟩)
      (SymPlGH.Paper.member_sorted F B₀) (SymPlGH.Paper.member_sorted F B) up
  have tw : SymPlGH.Paper.IsTwinnedHadamardBlock F B₀ :=
    (SymPlGH.Paper.isTwinnedHadamardBlock_iff_isSheet F B₀).2 sheet
  refine ⟨Fb, _, _, B₀, tw, ?_, ⟨down'⟩, ⟨up'⟩⟩
  -- the cell at zero over the algebraic numbers
  let e : Fin (EdgeProblem.zeroRowCount (S := I.lift k) G') ≃
      {x : Fin (I.lift k).rows // G'.leftWord x = fun _ => false} :=
    Equiv.ofBijective (fun i => ⟨EdgeProblem.zeroRow (S := I.lift k) G' i,
      EdgeProblem.zeroRow_word (S := I.lift k) G' i⟩)
      ⟨fun i j h => EdgeProblem.zeroRow_injective (S := I.lift k) G' (congrArg Subtype.val h),
        fun x => by
          obtain ⟨i, hi⟩ := EdgeProblem.zeroRow_onto (S := I.lift k) G' x.1 x.2
          exact ⟨i, Subtype.ext hi⟩⟩
  let e' : Fin (EdgeProblem.zeroColCount (S := I.lift k) G') ≃
      {y : Fin (I.lift k).cols // G'.rightWord y = fun _ => false} :=
    Equiv.ofBijective (fun j => ⟨EdgeProblem.zeroCol (S := I.lift k) G' j,
      EdgeProblem.zeroCol_word (S := I.lift k) G' j⟩)
      ⟨fun i j h => EdgeProblem.zeroCol_injective (S := I.lift k) G' (congrArg Subtype.val h),
        fun y => by
          obtain ⟨j, hj⟩ := EdgeProblem.zeroCol_onto (S := I.lift k) G' y.1 y.2
          exact ⟨j, Subtype.ext hj⟩⟩
  have hrel := hHP'.relabel e e'
  exact IsBlockHadamardPart.of_map SymPlGH.Bridge.qbarComplexEmbedding.injective
    (exists_preimage_of_isOfFinOrder _) (BipartiteNormalForm.hadamard_ne_zero Fb) hrel


end SymPlGH.Paper
