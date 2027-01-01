module

public import SymPlGH.Paper.CellAtZeroBipartite

/-!
# Theorem B (3): the problem of the cell at zero is in FP if that of the block is

The proof of Theorem B (3) passes from a block that is not `#P`-hard to the
cell at zero `D₀` through three links: the purification (Lemma 18.4), the lift
(the block without magnitudes, Lemma 20.5) and the cell at zero (Theorem 25.5);
for a bipartite block the problem of the block is that of its bipartite double
(Theorem 2.3). Each link `S → T` gives FP for `S` from FP for `T` and
`#P`-hardness of `S` from that of `T` (`Transfers`). This file adds the third
consequence, FP for `T` from FP for `S` when `S` is not `#P`-hard
(`TransfersBoth`), and composes the links.

The purification carries it outright: the purified problem reduces to the
block by a public finite query (`exists_ordinaryPurification_both`,
`exists_sortedPurification_both`). The lift and the cell at zero carry it by
Lemma 20.5 and Theorem 25.5 read as reductions from the later problem to the
earlier one; these are the statements `OrdinaryLiftConverse`,
`SortedLiftConverse` and `ZeroSheetConverse`. Given them, the cell at zero of
Theorem B (3) transfers to the block in the three ways
(`blockForm_three_cellAtZero_both`, `blockForm_three_bipartite_cellAtZero_both`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper

open PlanarCounting.Statement SymPlGH.GHStatement SymPlGH.Structure SymPlGH.Structure.Grid
open SymPlGH.Assembly SymPlGH.Paper.Formula SymPlGH.Paper.Choices

/-! ### Transfers in the three ways -/

/-- The transfers of `S` and `T` together with FP for `T` from FP for `S`
whenever `S` is not `#P`-hard. -/
def TransfersBoth (S T : EdgeProblem) : Prop :=
  Transfers S T ∧
    (¬ IsTuringHard S.member.2 →
      HasPolynomialTimeAlgorithm S.member.2 → HasPolynomialTimeAlgorithm T.member.2)

namespace TransfersBoth

theorem refl (S : EdgeProblem) : TransfersBoth S S := ⟨Transfers.refl S, fun _ => id⟩

theorem trans {S T U : EdgeProblem} (first : TransfersBoth S T) (second : TransfersBoth T U) :
    TransfersBoth S U :=
  ⟨first.1.trans second.1, fun notHard fp =>
    second.2 (first.1.not_hard notHard) (first.2 notHard fp)⟩

/-- Costed public queries both ways give the transfers in the three ways. -/
theorem of_queries {S T : EdgeProblem}
    (forward : PublicFiniteQuery S.member.2 T.member.2)
    (reverse : PublicFiniteQuery T.member.2 S.member.2) : TransfersBoth S T :=
  ⟨Transfers.of_queries forward reverse, fun _ =>
    hasPolynomialTimeAlgorithm_of_publicFiniteQuery _ _ reverse⟩

end TransfersBoth

/-! ### The purification (Lemma 18.4) -/

/-- **Lemma 18.4, ordinary mode, in the three ways.** The purification of
`exists_ordinaryPurification`, with FP for the purified problem from FP for the
block. -/
theorem exists_ordinaryPurification_both {q : ℕ} (P : Presentation q)
    (zeroFree : ∀ i j, P.interaction.table i j ≠ 0) :
    ∃ P' : Presentation q, (EdgeProblem.ordinary P').ZeroFree ∧
      (EdgeProblem.ordinary P').Specialized ∧ TransfersBoth (.ordinary P) (.ordinary P') ∧
      IsPurification (EdgeProblem.ordinary P).entry (EdgeProblem.ordinary P').entry := by
  obtain ⟨pure, hpure, _, _⟩ := exists_primePurifiedExactPresentation P
  let queries := primePurificationPublicQueries P pure hpure
  have hP := isPurification_primePurifiedExact P pure hpure zeroFree
  exact ⟨primePurifiedExactPresentation P pure, hP.1, hP.2.1,
    TransfersBoth.of_queries (S := .ordinary P)
      (T := .ordinary (primePurifiedExactPresentation P pure)) queries.1 queries.2, hP⟩

/-- **Lemma 18.4, sorted mode, in the three ways.** The purification of
`exists_sortedPurification`, with FP for the purified problem from FP for the
block. -/
theorem exists_sortedPurification_both {l r : ℕ} (F : ExactFieldPresentation)
    (B : Fin l → Fin r → F.K) (zeroFree : ∀ i j, B i j ≠ 0) :
    ∃ B' : Fin l → Fin r → F.K, (EdgeProblem.sorted F B').ZeroFree ∧
      (EdgeProblem.sorted F B').Specialized ∧ TransfersBoth (.sorted F B) (.sorted F B') ∧
      IsPurification (EdgeProblem.sorted F B).entry (EdgeProblem.sorted F B').entry := by
  let P0 := SymPlGH.TwoSorted.unmarkedPresentation F B
  let A := P0.symmetricBlockPresentation
  obtain ⟨pure, hpure, _, _⟩ := exists_primePurifiedExactPresentation A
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
  exact ⟨C.block, hP.1, hP.2.1,
    TransfersBoth.of_queries (S := .sorted F B) (T := .sorted F C.block) forward reverse, hP⟩

/-! ### The lift (Lemma 20.5) and the cell at zero (Theorem 25.5), read backwards -/

/-- Lemma 20.5, ordinary mode, as a reduction from the lift to the block: the
problem of the lift is in FP if that of the purified block is and the block is
not `#P`-hard. -/
def OrdinaryLiftConverse : Prop :=
  ∀ {q : ℕ} (I : OrdinaryLift.Input q), ¬ IsTuringHard I.P →
    HasPolynomialTimeAlgorithm I.P → HasPolynomialTimeAlgorithm I.lift

/-- Lemma 20.5, sorted mode, as a reduction from the lift at an admissible power
to the block. -/
def SortedLiftConverse : Prop :=
  ∀ {l r : ℕ} (I : SortedLift.Input l r) (k : ℕ),
    LiftPower (EdgeProblem.sorted I.F I.B).entry k →
    ¬ IsTuringHard (EdgeProblem.sorted I.F I.B).member.2 →
    HasPolynomialTimeAlgorithm (EdgeProblem.sorted I.F I.B).member.2 →
    HasPolynomialTimeAlgorithm (I.lift k).member.2

/-- Theorem 25.5 as a reduction from the cell at zero of a reduced presentation
to the lifted problem, in either mode. -/
def ZeroSheetConverse : Prop :=
  ∀ (D : EdgeProblem) (G : GridPresentation D.entry), D.Lifted → D.InMode G → G.Reduced →
    ¬ IsTuringHard D.member.2 →
    HasPolynomialTimeAlgorithm D.member.2 → HasPolynomialTimeAlgorithm (D.zeroSheet G).member.2

/-! ### Theorem B (3) with the cell at zero, in the three ways -/

/-- **Theorem B (3), nonbipartite blocks, with the cell at zero, in the three
ways.** The normal form `F` and the cell at zero `D` of
`blockForm_three_cellAtZero`, where moreover the problem of `D` is in FP if
that of the block is. -/
theorem blockForm_three_cellAtZero_both (liftConverse : OrdinaryLiftConverse)
    (sheetConverse : ZeroSheetConverse) {q : ℕ} (P : Presentation q) (hq : 0 < q)
    (zeroFree : ∀ i j, P.interaction.table i j ≠ 0) (notHard : ¬ IsTuringHard P) :
    ∃ F : NormalForm P.denotation.table, ∃ (m : ℕ) (D : Presentation m),
      SymPlGH.Paper.IsTwinnedHadamard D ∧ F.IsHadamardPartOf (Matrix.of D.denotation.table) ∧
      (HasPolynomialTimeAlgorithm D → HasPolynomialTimeAlgorithm P) ∧
      (IsTuringHard D → IsTuringHard P) ∧
      (HasPolynomialTimeAlgorithm P → HasPolynomialTimeAlgorithm D) := by
  obtain ⟨P', zf, sp, toSpecial, hpur⟩ := exists_ordinaryPurification_both P zeroFree
  have notHard' : ¬ IsTuringHard (EdgeProblem.ordinary P').member.2 := toSpecial.1.not_hard notHard
  have pass := m1Pass_of_notHard rectangularRank SymPlGH.Structure.Rectangular.profileNecessity
    (.ordinary P') ⟨hq, hq⟩ zf sp notHard'
  obtain ⟨k, power⟩ := exists_liftPower (EdgeProblem.ordinary P').entry hq hq zf sp
  let I : OrdinaryLift.Input q := ⟨P', hq, zf, sp, pass.2, k, power⟩
  have toLift : TransfersBoth (.ordinary P') (.ordinary I.lift) :=
    ⟨⟨I.fp_of_lift, ordinaryLiftReverse I⟩, liftConverse I⟩
  obtain ⟨G0, mode⟩ := EdgeProblem.hasPresentation_of_hasGrid
    (gridStructure _ (I.lifted pass.1) (toLift.1.not_hard notHard'))
  let R : OrdinaryRun (EdgeProblem.ordinary P).entry :=
    ⟨(EdgeProblem.ordinary P').entry, hpur, Choices.OrdinaryLift.liftData I⟩
  obtain ⟨G, ord, red⟩ := exists_ordinary_reduced_of_eq (Choices.OrdinaryLift.liftData_table I).symm
    G0.absorb (G0.absorb_isOrdinary mode) G0.absorb_reduced
  have hA : ∀ x y, SymPlGH.Bridge.qbarComplexEmbedding (P.denotation.table x y) ≠ 0 := fun x y =>
    (map_ne_zero _).mpr ((map_ne_zero _).mpr (zeroFree x y))
  let F := ordinaryRunForm (A := P.denotation.table) hA R pass.2 hq G ord red
  have hHP := ordinaryZeroSheet_isHadamardPart (A := P.denotation.table) hA R pass hq G ord red
  obtain ⟨G', ord', red', hHP'⟩ :=
    exists_ordinary_reduced_hadamardPart_of_eq (Choices.OrdinaryLift.liftData_table I) G ord red hHP
  have sheet := EdgeProblem.zeroSheet_isSheet (.ordinary I.lift) G' (I.lifted pass.1) ord'
  have toSheet : TransfersBoth (.ordinary I.lift) (EdgeProblem.zeroSheet (.ordinary I.lift) G') :=
    ⟨⟨zeroSheetForward _ G' (I.lifted pass.1) ord' red', zeroSheetReverse _ G' (I.lifted pass.1) ord' red'⟩,
      sheetConverse _ G' (I.lifted pass.1) ord' red'⟩
  have tr := (toSpecial.trans toLift).trans toSheet
  refine ⟨F, _, Formula.ordinaryZeroSheet I.lift G',
    (SymPlGH.Paper.isTwinnedHadamard_iff_isSheet _).2 sheet, ?_, tr.1.1, tr.1.2, tr.2 notHard⟩
  let e : Fin (EdgeProblem.zeroRowCount (S := .ordinary I.lift) G') ≃
      {x : Fin (EdgeProblem.ordinary I.lift).rows // G'.leftWord x = fun _ => false} :=
    Equiv.ofBijective (fun i => ⟨EdgeProblem.zeroRow (S := .ordinary I.lift) G' i,
      EdgeProblem.zeroRow_word (S := .ordinary I.lift) G' i⟩)
      ⟨fun i j h => EdgeProblem.zeroRow_injective (S := .ordinary I.lift) G' (congrArg Subtype.val h),
        fun x => by
          obtain ⟨i, hi⟩ := EdgeProblem.zeroRow_onto (S := .ordinary I.lift) G' x.1 x.2
          exact ⟨i, Subtype.ext hi⟩⟩
  exact IsHadamardPart.of_map SymPlGH.Bridge.qbarComplexEmbedding.injective
    (exists_preimage_of_isOfFinOrder _) (NormalForm.hadamard_ne_zero F) (hHP'.relabel e)

/-- **Theorem B (3), bipartite blocks, with the cell at zero, in the three
ways.** The bipartite normal form and the cell at zero `B₀` of
`blockForm_three_bipartite_cellAtZero`, where moreover the problem of the
bipartite double of `B₀` is in FP if that of the bipartite double of the block
is (Theorem 2.3 at both ends). -/
theorem blockForm_three_bipartite_cellAtZero_both (liftConverse : SortedLiftConverse)
    (sheetConverse : ZeroSheetConverse) {l r : ℕ} (F : ExactFieldPresentation)
    (B : Fin l → Fin r → F.K) (hl : 0 < l) (hr : 0 < r) (zeroFree : ∀ i j, B i j ≠ 0)
    (notHard : ¬ IsTuringHard (SymPlGH.Paper.bipartiteDouble F B)) :
    ∃ Fb : BipartiteNormalForm (fun x y => F.intoQbar (B x y)),
      ∃ (l₀ r₀ : ℕ) (B₀ : Fin l₀ → Fin r₀ → F.K), SymPlGH.Paper.IsTwinnedHadamardBlock F B₀ ∧
      Fb.IsHadamardPartOf (Matrix.of fun i j => F.intoQbar (B₀ i j)) ∧
      (HasPolynomialTimeAlgorithm (SymPlGH.Paper.bipartiteDouble F B₀) →
        HasPolynomialTimeAlgorithm (SymPlGH.Paper.bipartiteDouble F B)) ∧
      (IsTuringHard (SymPlGH.Paper.bipartiteDouble F B₀) →
        IsTuringHard (SymPlGH.Paper.bipartiteDouble F B)) ∧
      (HasPolynomialTimeAlgorithm (SymPlGH.Paper.bipartiteDouble F B) →
        HasPolynomialTimeAlgorithm (SymPlGH.Paper.bipartiteDouble F B₀)) := by
  have notHard0 : ¬ IsTuringHard (EdgeProblem.sorted F B).member.2 := fun h =>
    notHard ((SymPlGH.Paper.isTuringHard_member_sorted F B).1 h)
  obtain ⟨B', zf, sp, toSpecial, hpur⟩ := exists_sortedPurification_both F B zeroFree
  have notHard' := toSpecial.1.not_hard notHard0
  have pass := m1Pass_of_notHard rectangularRank SymPlGH.Structure.Rectangular.profileNecessity
    (.sorted F B') ⟨hl, hr⟩ zf sp notHard'
  obtain ⟨k, power⟩ := exists_liftPower (EdgeProblem.sorted F B').entry hl hr zf sp
  let I : SortedLift.Input l r := ⟨F, B', hl, hr, zf, sp, pass.2⟩
  obtain ⟨lifted, toLift0, -⟩ := sortedLift_atPower I k power pass.1
  have toLift : TransfersBoth (.sorted F B') (I.lift k) := ⟨toLift0, liftConverse I k power⟩
  obtain ⟨G0, -⟩ := EdgeProblem.hasPresentation_of_hasGrid
    (gridStructure _ lifted (toLift0.not_hard notHard'))
  let R : Run (EdgeProblem.sorted F B).entry :=
    ⟨(EdgeProblem.sorted F B').entry, hpur, Choices.SortedLift.liftData I k power⟩
  obtain ⟨G, red⟩ := exists_reduced_of_eq (Choices.SortedLift.liftData_table I k power).symm
    G0.absorb G0.absorb_reduced
  have hA : ∀ x y, SymPlGH.Bridge.qbarComplexEmbedding (F.intoQbar (B x y)) ≠ 0 := fun x y =>
    (map_ne_zero _).mpr ((map_ne_zero _).mpr (zeroFree x y))
  let Fb := sortedRunForm (A := fun x y => F.intoQbar (B x y)) hA R pass.2 hl hr G red
  have hHP := sortedZeroSheet_isBlockHadamardPart (A := fun x y => F.intoQbar (B x y)) hA R pass
    hl hr G red
  obtain ⟨G', red', hHP'⟩ :=
    exists_reduced_blockHadamardPart_of_eq (Choices.SortedLift.liftData_table I k power) G red hHP
  have sheet := EdgeProblem.zeroSheet_isSheet (I.lift k) G' lifted trivial
  have toSheet : TransfersBoth (I.lift k) (EdgeProblem.zeroSheet (I.lift k) G') :=
    ⟨⟨zeroSheetForward _ G' lifted trivial red', zeroSheetReverse _ G' lifted trivial red'⟩,
      sheetConverse _ G' lifted trivial red'⟩
  have tr := (toSpecial.trans toLift).trans toSheet
  let B₀ := fun i j => (I.liftPres k 0).block (EdgeProblem.zeroRow (S := I.lift k) G' i)
    (EdgeProblem.zeroCol (S := I.lift k) G' j)
  refine ⟨Fb, _, _, B₀, (SymPlGH.Paper.isTwinnedHadamardBlock_iff_isSheet F B₀).2 sheet, ?_,
    fun h => (SymPlGH.Paper.hasPolynomialTimeAlgorithm_member_sorted F B).1
      (tr.1.1 ((SymPlGH.Paper.hasPolynomialTimeAlgorithm_member_sorted F B₀).2 h)),
    fun h => (SymPlGH.Paper.isTuringHard_member_sorted F B).1
      (tr.1.2 ((SymPlGH.Paper.isTuringHard_member_sorted F B₀).2 h)),
    fun h => (SymPlGH.Paper.hasPolynomialTimeAlgorithm_member_sorted F B₀).1
      (tr.2 notHard0 ((SymPlGH.Paper.hasPolynomialTimeAlgorithm_member_sorted F B).2 h))⟩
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
  exact IsBlockHadamardPart.of_map SymPlGH.Bridge.qbarComplexEmbedding.injective
    (exists_preimage_of_isOfFinOrder _) (BipartiteNormalForm.hadamard_ne_zero Fb)
    (hHP'.relabel e e')

end SymPlGH.Paper
