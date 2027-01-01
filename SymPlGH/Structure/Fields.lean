module

public import SymPlGH.Structure.Edge
public import SymPlGH.Structure.Sheet.ZeroSheet
public import SymPlGH.Structure.Sheet.Convert
public import SymPlGH.Problem.PrimePurificationPublicQueries
public import SymPlGH.Problem.PrimePurifiedBipartite
public import SymPlGH.Problem.PrimePurifiedPhase
public import SymPlGH.Problem.SymmetricToSortedDouble

/-!
# The two structural fields of `Frontier`

Theorem B, the structural reduction: Lemma 18.4 and Sections 20 and 40.

The structural reduction runs in three steps on a zero-free edge:

1. specialization of the free part of the entry group to primes
   (Lemma 18.4), with both public queries;
2. the integer lift of Section 20, at an edge passing the class tests
   `M1Pass`;
3. the single sheet of Section 40, at a lifted edge with a reduced
   presentation.

The tests are predicates on the complex table of an edge (`EdgeProblem.entry`).
Steps 2 and 3 need, at passing data, transfers in both directions; this is
`LiftReduction`, and for step 3 the zero sheet of a reduced presentation,
which is a sheet by `EdgeProblem.zeroSheet_isSheet`, with the transfers
`ZeroSheetForward` and `ZeroSheetReverse`. Nonhardness forces the tests to pass:
the rank test by Theorem 19.7 (`RectangularRank`), the profile law by Theorem 20.2 (`ProfileNecessity`) and a
presentation of the lift by Theorem 24.2 (`GridStructure`); the passage from a presentation to a reduced one is
Lemma 25.1, proved in `Sheet/Presentation`.

`ordinaryStructure_of` and `sortedStructure_of` have exactly the types of the
fields `Frontier.ordinaryStructure` and `Frontier.sortedStructure`.
-/

@[expose] public section

namespace SymPlGH.Assembly

open PlanarCounting.Statement SymPlGH.GHStatement SymPlGH.Structure SymPlGH.Problem

/-! ## Step 1: specialization (Lemma 18.4), from the queries -/

private theorem specialized_of_coordinates {q : ℕ} (P : Presentation q) (pure : P.field.K → ℂ)
    (hpure : IsPrimeGroupPurification (purificationPresentation P)
      (presentationComplexEmbedding (purificationPresentation P))
      (fun _ : Unit => 1) (binaryFamily P.interaction) pure)
    (i j : Fin q) (live : P.interaction.table i j ≠ 0) :
    ∃ (φ : ℂ) (c : ℚ), IsOfFinOrder φ ∧ 0 < c ∧
      P.field.complexEmbedding ((primePurifiedExactPresentation P pure).interaction.table i j) =
        φ * c := by
  obtain ⟨J, _, exponent, phase, period, positive, _, _, periodic, factor, shadow⟩ :=
    primePurifiedExact_phasePrimeCoordinates P pure hpure
  refine ⟨P.field.complexEmbedding (phase i j),
    ((SymPlGH.Core.finiteRationalPrimeCharacter J (exponent i j) : ℚˣ) : ℚ), ?_,
    SymPlGH.Core.finiteRationalPrimeCharacter_pos _ _, ?_⟩
  · refine isOfFinOrder_iff_pow_eq_one.mpr ⟨period, positive, ?_⟩
    rw [← map_pow, periodic, map_one]
  · change P.field.complexEmbedding ((primePurifiedExactInteraction P pure).table i j) = _
    rw [factor, shadow i j live, map_mul, map_ratCast]

/-- Lemma 18.4 mode: a specialized zero-free edge with transfers
both ways (`primePurificationPublicQueries`). -/
theorem exists_ordinarySpecialization {q : ℕ} (P : Presentation q)
    (zeroFree : ∀ i j, P.interaction.table i j ≠ 0) :
    ∃ P' : Presentation q, (EdgeProblem.ordinary P').ZeroFree ∧
      (EdgeProblem.ordinary P').Specialized ∧ Transfers (.ordinary P) (.ordinary P') := by
  obtain ⟨pure, hpure, _, _⟩ := exists_primePurifiedExactPresentation P
  let queries := primePurificationPublicQueries P pure hpure
  refine ⟨primePurifiedExactPresentation P pure, ?_, ?_,
    Transfers.of_queries (S := .ordinary P) (T := .ordinary (primePurifiedExactPresentation P pure))
      queries.1 queries.2⟩
  · intro i j
    exact (map_ne_zero _).mpr ((primePurifiedExact_zero_iff P pure hpure i j).not.mp (zeroFree i j))
  · intro i j
    exact specialized_of_coordinates P pure hpure i j (zeroFree i j)

/-- Lemma 18.4 mode: the specialization of the symmetric block
restricts to the rectangular block (`primePurifiedCrossPresentation`). -/
theorem exists_sortedSpecialization {l r : ℕ} (F : ExactFieldPresentation)
    (B : Fin l → Fin r → F.K) (zeroFree : ∀ i j, B i j ≠ 0) :
    ∃ B' : Fin l → Fin r → F.K, (EdgeProblem.sorted F B').ZeroFree ∧
      (EdgeProblem.sorted F B').Specialized ∧ Transfers (.sorted F B) (.sorted F B') := by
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
  have live : ∀ a b, A.interaction.table (Fin.castAdd r a) (Fin.natAdd l b) ≠ 0 := by
    intro a b
    change SymPlGH.TwoSorted.symmetricBlock B (Fin.castAdd r a) (Fin.natAdd l b) ≠ 0
    rw [SymPlGH.TwoSorted.symmetricBlock_left_right]
    exact zeroFree a b
  refine ⟨C.block, ?_, ?_,
    Transfers.of_queries (S := .sorted F B) (T := .sorted F C.block) forward reverse⟩
  · intro a b
    exact (map_ne_zero _).mpr
      ((primePurifiedExact_zero_iff A pure hpure _ _).not.mp (live a b))
  · intro a b
    exact specialized_of_coordinates A pure hpure _ _ (live a b)

/-! ## The remaining results, as propositions -/

/-- Lemma 20.5 and the value formulas of the lift: at a specialized zero-free edge
passing the class tests, a lifted edge of the same kind with transfers both
ways. -/
def LiftReduction : Prop :=
  ∀ S : EdgeProblem, S.Inhabited → S.ZeroFree → S.Specialized → S.M1Pass →
    ∃ D : EdgeProblem, D.Lifted ∧ Transfers S D

/-- Section 40: at a lifted edge with a reduced presentation in its
mode, a sheet with transfers both ways. -/
def SheetReduction : Prop :=
  ∀ D : EdgeProblem, D.Lifted → D.M2Pass → ∃ T : EdgeProblem, T.IsSheet ∧ Transfers D T

/-- Lemma 4.3, Corollary 4.6 and Theorem 25.5, forward direction: the edge evaluates through its
zero sheet and the planar Ising factors with character insertions. -/
def ZeroSheetForward : Prop :=
  ∀ (D : EdgeProblem) (G : GridPresentation D.entry), D.Lifted → D.InMode G → G.Reduced →
    HasPolynomialTimeAlgorithm (D.zeroSheet G).member.2 → HasPolynomialTimeAlgorithm D.member.2

/-- Corollary 4.6 and Theorem 25.5, reverse direction: the matched-word mask from the visible
table `N` and extraction of the zero block. -/
def ZeroSheetReverse : Prop :=
  ∀ (D : EdgeProblem) (G : GridPresentation D.entry), D.Lifted → D.InMode G → G.Reduced →
    IsTuringHard (D.zeroSheet G).member.2 → IsTuringHard D.member.2

/-- Corollary 4.6 and Theorem 25.5: the zero sheet of a reduced presentation is a
sheet with transfers both ways. -/
theorem sheetReduction_of (forward : ZeroSheetForward) (reverse : ZeroSheetReverse) :
    SheetReduction := by
  rintro D lifted ⟨G, mode, reduced⟩
  exact ⟨D.zeroSheet G, EdgeProblem.zeroSheet_isSheet D G lifted mode,
    forward D G lifted mode reduced, reverse D G lifted mode reduced⟩

/-- Theorem 19.7 as used in Theorem 20.2: at a nonhard zero-free rectangular edge
the numbers of row and column classes agree and equal the rank. -/
def RectangularRank : Prop :=
  ∀ {l r : ℕ} (F : ExactFieldPresentation) (B : Fin l → Fin r → F.K),
    0 < l → 0 < r → (∀ i j, B i j ≠ 0) →
    ¬ IsTuringHard (EdgeProblem.sorted F B).member.2 →
    RankTest (EdgeProblem.sorted F B).entry

/-- Theorem 20.2, on both shores of a nonhard specialized
zero-free rectangular edge. It uses Theorem 26.1. -/
def ProfileNecessity : Prop :=
  ∀ {l r : ℕ} (F : ExactFieldPresentation) (B : Fin l → Fin r → F.K),
    0 < l → 0 < r → (EdgeProblem.sorted F B).ZeroFree → (EdgeProblem.sorted F B).Specialized →
    ¬ IsTuringHard (EdgeProblem.sorted F B).member.2 →
    RowProfileLaw (EdgeProblem.sorted F B).entry ∧
      RowProfileLaw (transposeTable (EdgeProblem.sorted F B).entry)

/-- The conclusion of Theorems 22.8, 23.3 and 24.2 in the mode of the edge: a `SymmetricGrid` in ordinary mode
(Theorem 24.2), a `CrossGrid` with its two moment laws in sorted mode (Theorems 22.8 and 23.3). -/
def EdgeProblem.HasGrid : EdgeProblem → Prop
  | .ordinary P => Nonempty (SymmetricGrid (EdgeProblem.entry (.ordinary P)))
  | .sorted F B => ∃ (G : CrossGrid (EdgeProblem.entry (.sorted F B)))
      (left right : ℕ → Fin G.bits → Bool), G.MomentLaw left right

/-- A grid in the mode of the edge is a presentation in that mode. -/
theorem EdgeProblem.hasPresentation_of_hasGrid : ∀ {S : EdgeProblem}, S.HasGrid →
    S.HasPresentation
  | .ordinary _, ⟨G⟩ => ⟨G.toPresentation, G.toPresentation_isOrdinary⟩
  | .sorted _ _, ⟨_, _, _, law⟩ => ⟨CrossGrid.toPresentation _ law, trivial⟩

/-- Theorems 22.8, 23.3 and 24.2: a nonhard lifted edge has a grid in its
mode. -/
def GridStructure : Prop :=
  ∀ D : EdgeProblem, D.Lifted → ¬ IsTuringHard D.member.2 → D.HasGrid

/-! ## The two fields -/

/-- The class tests pass at a nonhard specialized edge (for Theorem 40.1). In
ordinary mode they are read on the sorted restriction (Section 18). -/
theorem m1Pass_of_notHard (rank : RectangularRank) (profile : ProfileNecessity) :
    ∀ S : EdgeProblem, S.Inhabited → S.ZeroFree → S.Specialized →
      ¬ IsTuringHard S.member.2 → S.M1Pass
  | .ordinary P, ⟨positive, _⟩, zeroFree, specialized, notHard => by
      have sortedNotHard :
          ¬ IsTuringHard (EdgeProblem.sorted P.field P.interaction.table).member.2 :=
        fun hard => notHard (isTuringHard_of_sortedDouble P hard)
      have live : ∀ i j, P.interaction.table i j ≠ 0 := fun i j h =>
        zeroFree i j (by simp [EdgeProblem.entry, h])
      exact ⟨rank P.field P.interaction.table positive positive live sortedNotHard,
        profile P.field P.interaction.table positive positive zeroFree specialized
          sortedNotHard⟩
  | .sorted F B, ⟨leftPositive, rightPositive⟩, zeroFree, specialized, notHard => by
      have live : ∀ i j, B i j ≠ 0 := fun i j h =>
        zeroFree i j (by simp [EdgeProblem.entry, h])
      exact ⟨rank F B leftPositive rightPositive live notHard,
        profile F B leftPositive rightPositive zeroFree specialized notHard⟩

/-- The structural alternative at a specialized edge: hardness or a sheet
with transfers both ways. -/
theorem hard_or_sheet_of_specialized (lift : LiftReduction) (sheet : SheetReduction)
    (rank : RectangularRank) (profile : ProfileNecessity) (grid : GridStructure)
    (S : EdgeProblem) (inhabited : S.Inhabited) (zeroFree : S.ZeroFree)
    (specialized : S.Specialized) :
    IsTuringHard S.member.2 ∨ ∃ T : EdgeProblem, T.IsSheet ∧ Transfers S T := by
  by_cases hard : IsTuringHard S.member.2
  · exact Or.inl hard
  right
  obtain ⟨D, lifted, toLift⟩ := lift S inhabited zeroFree specialized
    (m1Pass_of_notHard rank profile S inhabited zeroFree specialized hard)
  obtain ⟨T, isSheet, toSheet⟩ := sheet D lifted
    (EdgeProblem.m2Pass_of_hasPresentation
      (EdgeProblem.hasPresentation_of_hasGrid (grid D lifted (toLift.not_hard hard))))
  exact ⟨T, isSheet, toLift.trans toSheet⟩

/-- The field `Frontier.ordinaryStructure` from the remaining results. -/
theorem ordinaryStructure_of (lift : LiftReduction)
    (forward : ZeroSheetForward) (reverse : ZeroSheetReverse)
    (rank : RectangularRank) (profile : ProfileNecessity) (grid : GridStructure) :
    ∀ {q : ℕ} (P : Presentation q), Nonempty (Fin q) →
      (∀ i j, P.interaction.table i j ≠ 0) →
      IsTuringHard P ∨ ∃ S : EdgeProblem, S.IsSheet ∧
        (HasPolynomialTimeAlgorithm S.member.2 → HasPolynomialTimeAlgorithm P) ∧
        (IsTuringHard S.member.2 → IsTuringHard P) := by
  intro q P inhabited zeroFree
  obtain ⟨P', zeroFree', specialized, toSpecial⟩ := exists_ordinarySpecialization P zeroFree
  have positive : 0 < q := Fin.pos (Classical.choice inhabited)
  rcases hard_or_sheet_of_specialized lift (sheetReduction_of forward reverse) rank profile grid
      (.ordinary P')
      ⟨positive, positive⟩ zeroFree' specialized with hard | ⟨T, isSheet, toSheet⟩
  · exact Or.inl (toSpecial.2 hard)
  · exact Or.inr ⟨T, isSheet, (toSpecial.trans toSheet).1, (toSpecial.trans toSheet).2⟩

/-- The field `Frontier.sortedStructure` from the remaining results. -/
theorem sortedStructure_of (lift : LiftReduction)
    (forward : ZeroSheetForward) (reverse : ZeroSheetReverse)
    (rank : RectangularRank) (profile : ProfileNecessity) (grid : GridStructure) :
    ∀ {l r : ℕ} (F : ExactFieldPresentation) (B : Fin l → Fin r → F.K),
      0 < l → 0 < r → (∀ i j, B i j ≠ 0) →
      IsTuringHard (EdgeProblem.sorted F B).member.2 ∨ ∃ S : EdgeProblem, S.IsSheet ∧
        (HasPolynomialTimeAlgorithm S.member.2 →
          HasPolynomialTimeAlgorithm (EdgeProblem.sorted F B).member.2) ∧
        (IsTuringHard S.member.2 → IsTuringHard (EdgeProblem.sorted F B).member.2) := by
  intro l r F B leftPositive rightPositive zeroFree
  obtain ⟨B', zeroFree', specialized, toSpecial⟩ := exists_sortedSpecialization F B zeroFree
  rcases hard_or_sheet_of_specialized lift (sheetReduction_of forward reverse) rank profile grid
      (.sorted F B')
      ⟨leftPositive, rightPositive⟩ zeroFree' specialized with hard | ⟨T, isSheet, toSheet⟩
  · exact Or.inl (toSpecial.2 hard)
  · exact Or.inr ⟨T, isSheet, (toSpecial.trans toSheet).1, (toSpecial.trans toSheet).2⟩

end SymPlGH.Assembly
