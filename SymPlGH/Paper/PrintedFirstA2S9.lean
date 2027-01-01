module

public import SymPlGH.Hardness.Sorted.PumpOneBox
public import SymPlGH.Paper.SortedDiamond
public import SymPlGH.Paper.SortedDiamondNeutral
public import SymPlGH.Hardness.Ordinary.DiamondGadget
public import SymPlGH.Hardness.Ordinary.DiamondPump
public import SymPlGH.Paper.DiamondEntriesPartition
public import SymPlGH.Problem.UniversalStarUnitary
public import SymPlGH.Problem.Odd.OddCharacterTable
public import SymPlGH.Problem.Odd.OddStarHadamard
public import SymPlGH.Problem.SecondStarReadout
public import SymPlGH.Problem.StarIntertwiningCubes
public import SymPlGH.Problem.MinimalStarCube
public import SymPlGH.Problem.MinimalStarCubeCharts
public import SymPlGH.Problem.Odd.OddPrimePowerCharacterTable
public import SymPlGH.Problem.Odd.OddSpectrumChartGroup
public import SymPlGH.Paper.StarsPrinted

/-!
# Printed statements of Section 9, each as one theorem

* `lemma_9_7_printed`: Lemma 9.7 (the diamond).
* `lemma_9_10_printed`: Lemma 9.10 (reflection stars).
* `lemma_9_12_printed`: Lemma 9.12 (boxes).
* `lemma_9_13_printed`: Lemma 9.13 (the smallest box).
* `lemma_9_14_printed`: Lemma 9.14 (third differences).
* `lemma_9_15_printed`: Lemma 9.15 (translations of the spectrum).
-/

@[expose] public section

noncomputable section

universe u₁ u₂ u₃ u₄ u₅

namespace SymPlGH.Paper

open PlanarHom SymPlGH SymPlGH.FiniteType SymPlGH.Assembly SymPlGH.TwoSorted
open SymPlGH.Hardness.Sorted.PumpOne
open scoped BigOperators Classical ComplexConjugate Matrix

/-- **Lemma 9.7** (the diamond). (i) Bipartite kind: for a periodic lift `L` of `B` read through
`ι`, with a period `h`, the four-cycle around the value `X` of a gadget with two right
terminals is the value of a gadget with two left terminals, with the printed entries
`∑ X(y, y') ψ(x, y) ψ̄(x', y) ψ̄(x, y') ψ(x', y')` (the scalar `c` entering as `c^{2h}`); if
the two terminals are neutral, this value is `t'^2 c^{2h} ◇(Y)` on twin classes, `Y` being
`X` on twin classes. Nonbipartite kind: the same with the two sides equal, for the physical
diamond of an actual binary. (ii) `◇(Y)` is positive semidefinite if `Y` has nonnegative
entries, and has nonnegative entries if `Y` is positive semidefinite. (iii) Every diagonal
entry of `◇(Y)` is the sum of the entries of `Y`, and every row sum is `m trace Y`.
(iv) For `Y ≠ 0` with nonnegative entries, positive semidefinite, with equal nonzero
diagonal entries: `◇(Y)` has no zero row; if every entry of `◇(Y)` is `0` or the sum of the
entries of `Y`, then `Y` is a multiple of the indicator of a partition into classes of one
size of the set of `y` with `Y(y, y) ≠ 0`, and zero outside it; and this is so when `◇(Y)`
is a multiple of a projection, which forces `Y` to be one. The diamond of (ii)–(iv) is
`realDiam H`, taken with the Hadamard factor `H` read along its rows. -/
theorem lemma_9_7_printed_core :
    (∀ {K : Type} [Field K] {l r : ℕ} {B : Matrix (Fin l) (Fin r) K} {ι : K →+* ℂ}
        (L : PeriodicLift fun x y => ι (B x y)) {h : ℕ}, L.IsPeriod h →
      ∀ {X : (Fin 2 → Fin l ⊕ Fin r) → K}, X ∈ sortedMarkedTensors B ![1, 1] →
        box B 1 1 (h - 1) (h - 1) 1 X ∈ sortedMarkedTensors B ![0, 0] ∧
        ∀ x x' : Fin l, ι (box B 1 1 (h - 1) (h - 1) 1 X ![.inl x, .inl x']) =
          ∑ y, ∑ y', ι (X ![.inr y, .inr y']) * (L.scale ^ (2 * h) *
            (L.core (L.rowClass x) (L.colClass y) * star (L.core (L.rowClass x') (L.colClass y)) *
              star (L.core (L.rowClass x) (L.colClass y')) *
              L.core (L.rowClass x') (L.colClass y')))) ∧
    (∀ {K : Type} [Field K] {l r : ℕ} {B : Matrix (Fin l) (Fin r) K} {ι : K →+* ℂ}
        (L : PeriodicLift fun x y => ι (B x y)) {h : ℕ}, L.IsPeriod h →
      ∀ {V E : Type} [Fintype V] [Fintype E] (G : MultiGraph (Fin 2 ⊕ V) E),
        Nonempty (OrderedBoundaryDrawing G) → ∀ (sort : V → Fin 2),
        (∀ i, h ∣ G.degree (.inl i)) →
        let X := typedBoundaryGraphValue G (fun _ => doubleTable B) shoreOf
          (Sum.elim ![1, 1] sort)
        box B 1 1 (h - 1) (h - 1) 1 X ∈ sortedMarkedTensors B ![0, 0] ∧
        ∃ Y : Matrix (Fin L.order) (Fin L.order) ℂ,
          (∀ y y', ι (X ![.inr y, .inr y']) = Y (L.colClass y) (L.colClass y')) ∧
          ∀ x x', ι (box B 1 1 (h - 1) (h - 1) 1 X ![.inl x, .inl x']) =
            (L.colSize : ℂ) ^ 2 * L.scale ^ (2 * h) *
              coreDiamond L.core Y (L.rowClass x) (L.rowClass x')) ∧
    (∀ {q : ℕ} {P : GHStatement.Presentation q} (L : Hardness.Ordinary.OrdLift P)
        {T : Matrix (Fin q) (Fin q) P.field.K},
      Hardness.Ordinary.Actual P T →
        Hardness.Ordinary.Actual P (Hardness.Ordinary.physDiamond P L T) ∧
        ∀ x y, P.field.complexEmbedding (Hardness.Ordinary.physDiamond P L T x y) =
          ∑ a, ∑ b, P.field.complexEmbedding (T a b) * (L.scale ^ (2 * L.period) *
            (Hardness.Ordinary.diamW L.core (L.rowClass x) (L.rowClass y) (L.rowClass a) *
              conj (Hardness.Ordinary.diamW L.core (L.rowClass x) (L.rowClass y)
                (L.rowClass b))))) ∧
    (∀ {q : ℕ} {P : GHStatement.Presentation q} (L : Hardness.Ordinary.OrdLift P)
        {T : Matrix (Fin q) (Fin q) P.field.K},
      T ∈ Hardness.Ordinary.Lib P L 0 0 → ∀ i j : Fin L.order,
        P.field.complexEmbedding
            (Hardness.Ordinary.res P L (Hardness.Ordinary.physDiamond P L T) i j) =
          (L.rowSize : ℂ) ^ 2 * L.scale ^ (2 * L.period) *
            ∑ c, ∑ d, P.field.complexEmbedding (Hardness.Ordinary.res P L T c d) *
              (Hardness.Ordinary.diamW L.core i j c *
                conj (Hardness.Ordinary.diamW L.core i j d))) ∧
    (∀ {n : Type} [Fintype n] [DecidableEq n] (H : Matrix n n ℂ) {X : Matrix n n ℝ},
      (∀ a b, 0 ≤ X a b) → (Hardness.Ordinary.realDiam H X).PosSemidef) ∧
    (∀ {n : Type} [Fintype n] [DecidableEq n] (H : Matrix n n ℂ) {X : Matrix n n ℝ},
      X.PosSemidef → ∀ i j, 0 ≤ Hardness.Ordinary.realDiam H X i j) ∧
    (∀ {n : Type} [Fintype n] [DecidableEq n] {H : Matrix n n ℂ},
      Hardness.Ordinary.Unimodular H → ∀ (X : Matrix n n ℝ) (i : n),
        Hardness.Ordinary.realDiam H X i i = ∑ c, ∑ d, X c d) ∧
    (∀ {n : Type} [Fintype n] [DecidableEq n] {H : Matrix n n ℂ},
      Hardness.Ordinary.RowOrth H → Hardness.Ordinary.Unimodular H →
        ∀ (X : Matrix n n ℝ) (i : n),
          ∑ j, Hardness.Ordinary.realDiam H X i j = Fintype.card n * ∑ c, X c c) ∧
    (∀ {n : Type} [Fintype n] [DecidableEq n] {H : Matrix n n ℂ},
      Hardness.Ordinary.Unimodular H → Hardness.Ordinary.RowOrth H →
        Hardness.Ordinary.ColOrth H → ∀ {X : Matrix n n ℝ}, X.PosSemidef →
        (∀ a b, 0 ≤ X a b) → X ≠ 0 → (∀ a b, X a a ≠ 0 → X b b ≠ 0 → X a a = X b b) →
      (∀ i, ∃ j, Hardness.Ordinary.realDiam H X i j ≠ 0) ∧
      ((∀ i j, Hardness.Ordinary.realDiam H X i j = 0 ∨
          Hardness.Ordinary.realDiam H X i j = ∑ c, ∑ d, X c d) →
        ∃ c : ℝ, 0 < c ∧ ∃ (cls : n → Finset n) (k : ℕ),
          (∀ a b, X a b = if X a a ≠ 0 ∧ b ∈ cls a then c else 0) ∧
          ∀ a, X a a ≠ 0 → a ∈ cls a ∧ (cls a).card = k ∧
            ∀ b ∈ cls a, X b b ≠ 0 ∧ cls b = cls a) ∧
      (∀ lam : ℝ, Hardness.Ordinary.realDiam H X * Hardness.Ordinary.realDiam H X =
          lam • Hardness.Ordinary.realDiam H X →
        (∀ i j, Hardness.Ordinary.realDiam H X i j = 0 ∨
          Hardness.Ordinary.realDiam H X i j = ∑ c, ∑ d, X c d) ∧
          ∃ s : ℝ, X * X = s • X)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  rotate_left
  · intro K _ l r B ι L h hper V E _ _ G drawing sort neutral
    exact box_diamond_neutral L hper G drawing sort neutral
  · intro q P L T hT
    exact ⟨Hardness.Ordinary.actual_physDiamond hT,
      fun x y => Hardness.Ordinary.physDiamond_image T x y⟩
  · intro q P L T hT i j
    exact Hardness.Ordinary.res_physDiamond_image hT i j
  · intro n _ _ H X nn
    exact Hardness.Ordinary.diam_posSemidef nn
  · intro n _ _ H X hX i j
    exact Hardness.Ordinary.diam_nonneg hX i j
  · intro n _ _ H hu X i
    exact Hardness.Ordinary.diam_diag hu X i
  · intro n _ _ H hr hu X i
    exact Hardness.Ordinary.diam_rowSum hr hu X i
  · intro n _ _ H hu hr hcol X hX nn hne hdiag
    exact Hardness.Ordinary.diamondEntries_partition hu hr hcol hX nn hne hdiag
  intro K _ l r B ι L h hper X hX
  refine ⟨mem_box _ 1 1 (h - 1) (h - 1) 1 hX, fun x x' => ?_⟩
  rw [box_inl, map_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun y' _ => ?_
  rw [← fourCycle_entries L hper x x' y y']
  simp only [map_mul]
  ring

/-- **Lemma 9.10** (reflection stars). Let `H` be a dephased Hadamard matrix. Each reflection
star `refl_b` is unitary; and if the entries of `H` are roots of unity of odd order and every
row of every `refl_b` has an entry of absolute value one, then `H` is the character table of
the group of its rows. -/
theorem lemma_9_10_printed {q : ℕ} (H : Matrix (Fin q) (Fin q) ℂ) (hadamard : H.IsHadamard)
    (i₀ j₀ : Fin q) (firstRow : ∀ j, H i₀ j = 1) (firstColumn : ∀ i, H i j₀ = 1) :
    (∀ b, universalStarSlice H b * (universalStarSlice H b)ᴴ = 1) ∧
    (∀ period : ℕ, Odd period → (∀ i j, H i j ^ period = 1) →
      (∀ a b, ∃ c, ‖universalStar H a b c‖ = 1) →
      ∃ (G : Subgroup (Fin q → ℂˣ)) (row : Fin q ≃ G) (column : Fin q ≃ (G →* ℂˣ)),
        Odd q ∧ ∀ i j, H i j = (column j (row i) : ℂ)) :=
  ⟨fun b => universalStarSlice_mul_conjTranspose H hadamard b,
    fun period odd torsion stars => exists_oddCharacterTable_of_universalStars H hadamard
      period odd torsion i₀ j₀ firstRow firstColumn stars⟩

/-- **Lemma 9.12** (boxes). Let `H` be a Hadamard matrix whose entries are roots of unity of
odd order. If the matrix `Λ` of the wheel is diagonal, then every nonzero entry of a
reflection star of absolute value less than one lies in a box of size greater than one (the
star intertwining identities hold, and the boxes cover these entries). -/
theorem lemma_9_12_printed_core {q : ℕ} (H : Matrix (Fin q) (Fin q) ℂ) (hadamard : H.IsHadamard)
    (period : ℕ) (odd : Odd period) (torsion : ∀ i j, H i j ^ period = 1)
    (diagonal : ∀ c e, c ≠ e → secondStarReadout H c e = 0) :
    StarIntertwining H ∧ FlatStarCube.Covers H :=
  ⟨starIntertwining_of_diagonal_secondStarReadout H hadamard diagonal,
    (starIntertwining_of_diagonal_secondStarReadout H hadamard diagonal).covers_of_intertwining
      hadamard period odd torsion⟩

/-- **Lemma 9.13** (a smallest box). Let `H` be a dephased Hadamard matrix whose entries are
`N`th roots of unity, `N` odd, let the matrix `Λ` of the wheel be diagonal, and let some row
of some reflection star have no entry of absolute value one. Then among the boxes of size
greater than one there is one of smallest size, and each of its three sides is a coset of a
subgroup of the group of the rows (read in the group of vectors of `N`th roots of unity, in
which the rows are `rowEmbedding`). -/
theorem lemma_9_13_printed_core {q N : ℕ} [NeZero N] (H : Matrix (Fin q) (Fin q) ℂ)
    (hadamard : H.IsHadamard) (odd : Odd N) (torsion : ∀ i j, H i j ^ N = 1)
    (j₀ : Fin q) (dephased : ∀ i, H i j₀ = 1)
    (diagonal : ∀ c e, c ≠ e → secondStarReadout H c e = 0)
    (unsaturated : ∃ a b, ∀ c, ‖universalStar H a b c‖ ≠ 1) :
    ∃ Q : FlatStarCube H, (∀ D : FlatStarCube H, Q.first.card ≤ D.first.card) ∧
      Nonempty (FlatStarCube.SubgroupSide (TorsionRowGroup.rowEmbedding H hadamard torsion)
        Q.first) ∧
      Nonempty (FlatStarCube.SubgroupSide (TorsionRowGroup.rowEmbedding H hadamard torsion)
        Q.middle) ∧
      Nonempty (FlatStarCube.SubgroupSide (TorsionRowGroup.rowEmbedding H hadamard torsion)
        Q.last) := by
  have cover := (lemma_9_12_printed_core H hadamard N odd torsion diagonal).2
  obtain ⟨Q, least⟩ :=
    FlatStarCube.exists_least_of_unsaturated_row hadamard N odd.pos torsion cover unsaturated
  exact ⟨Q, least, Q.exists_subgroupSides (TorsionRowGroup.rowEmbedding H hadamard torsion)
    TorsionRowGroup.column (fun _ _ => rfl) TorsionRowGroup.separates hadamard N odd
    TorsionRowGroup.period torsion j₀ dephased cover least⟩

/-- The three anchor identities of the reflection stars at a row `x` (V4): `refl_x(x, z) =
[x = z]`, `refl_x(u, x) = [u = x]`, and `refl_v(x, x) = [v = x]` at an odd period. -/
private theorem anchors_9 {q : ℕ} {H : Matrix (Fin q) (Fin q) ℂ} (hadamard : H.IsHadamard)
    {N : ℕ} (odd : Odd N) (torsion : ∀ i j, H i j ^ N = 1) (x : Fin q) :
    (∀ z, universalStar H x x z = if z = x then 1 else 0) ∧
    (∀ u, universalStar H u x x = if u = x then 1 else 0) ∧
    (∀ v, universalStar H x v x = if v = x then 1 else 0) :=
  ⟨fun z => universalStar_same_first_middle H hadamard x z,
    fun u => by rw [universalStar_swap_outer]; exact universalStar_same_first_middle H hadamard x u,
    fun v => universalStar_same_outer H hadamard N odd torsion x v⟩

private theorem complexMatrix_torsion_9 {q N : ℕ} {H₀ : Fin q → Fin q → PlanarCounting.Statement.Qbar}
    (root : ∀ i j, H₀ i j ^ N = 1) (i j : Fin q) : complexMatrix H₀ i j ^ N = 1 := by
  show SymPlGH.Bridge.qbarComplexEmbedding (H₀ i j) ^ N = 1
  rw [← map_pow, root, map_one]

section Cube

open SymPlGH.TwoSorted.StarCube

variable {A : Type*} [AddCommGroup A] [Fintype A] {side₁ side₂ side₃ : AddSubgroup A}

/-- **Lemma 9.14** (the radial graph of a cube; third differences). Let `H₀` be a Hadamard
matrix (read in `ℂ`) whose entries are `N`th roots of unity, `N` odd, satisfying Condition F′
at the period `N`, and let `w` be the function of a box of its reflection stars whose sides
are the cosets `row₁, row₂, row₃` of the subgroups `side₁, side₂, side₃`. Then the third
differences of `w` along `side₁`, `side₂`, `side₃` are `1`: the mixed second difference along
`α ∈ side₁` and `β ∈ side₂` is invariant under translation by `side₃`. -/
theorem lemma_9_14_printed_core {q N : ℕ} (H₀ : Fin q → Fin q → PlanarCounting.Statement.Qbar) (odd : Odd N)
    (root : ∀ i j, H₀ i j ^ N = 1) (hadamard : (complexMatrix H₀).IsHadamard)
    (row₁ : side₁ ↪ Fin q) (row₂ : side₂ ↪ Fin q) (row₃ : side₃ ↪ Fin q)
    (support : CubeStarSupport (universalStar (complexMatrix H₀)) row₁ row₂ row₃) (w : A → ℂ)
    (scale : ℝ) (scaleSq : scale ^ 2 = (Fintype.card side₃ : ℝ)⁻¹)
    (values : ∀ a b c, universalStar (complexMatrix H₀) (row₁ a) (row₂ b) (row₃ c) =
      (scale : ℂ) * w (2 • b.val - a.val - c.val))
    (unit : ∀ u, ‖w u‖ = 1) (card₁ : Fintype.card side₁ = Fintype.card side₃)
    (card₂ : Fintype.card side₂ = Fintype.card side₃) (odd₂ : Odd (Nat.card side₂))
    (coverage : ∀ x : A, ∃ (a : side₁) (b : side₂) (c : side₃), x = 2 • b.val - a.val - c.val)
    (hF : ConditionFAt (Matrix.of H₀) N 0) :
    ∀ (α : side₁) (β : side₂) (x : A) (h : side₃),
      mixedDifference w α.val β.val (x + h.val) = mixedDifference w α.val β.val x := by
  obtain ⟨a₁, a₂, a₃⟩ := anchors_9 hadamard odd (complexMatrix_torsion_9 root) (row₁ 0)
  exact mixedPeriodic_of_conditionF' H₀ odd.pos root (row₁ 0) a₁ a₂ a₃ row₁ row₂ row₃ support w
    scale scaleSq values unit card₁ card₂ odd₂ coverage hF

/-- **Lemma 9.15** (translations of the spectrum). (a) Let `H₀` be a Hadamard matrix (read in
`ℂ`) whose entries are `N`th roots of unity, `N` odd, satisfying Condition F′ at the period
`N`: the spectrum of a box of its reflection stars whose sides are cosets of subgroups has the
closing property for the three pairs. (b) If a spectrum and three charts have the closing
property for the three pairs, and the ambient group is a `p`-group, then the translations
along the three charts generate a `p`-group of permutations of the spectrum. -/
theorem lemma_9_15_printed_core :
    (∀ {q N : ℕ} (H₀ : Fin q → Fin q → PlanarCounting.Statement.Qbar), Odd N → (∀ i j, H₀ i j ^ N = 1) →
      (complexMatrix H₀).IsHadamard →
      ∀ {I : Type*} [Fintype I] {spectrum : I ↪ AddChar A ℂ}
        (row₁ : side₁ ↪ Fin q) (row₂ : side₂ ↪ Fin q) (row₃ : side₃ ↪ Fin q),
        CubeStarSupport (universalStar (complexMatrix H₀)) row₁ row₂ row₃ →
        ∀ (phase : I → ℂ),
        (∀ a b c, universalStar (complexMatrix H₀) (row₁ a) (row₂ b) (row₃ c) =
          spectrumAverage spectrum phase (2 • b.val - a.val - c.val)) →
        (∀ t, ‖phase t‖ = 1) →
        (∀ x, ‖spectrumSum spectrum phase x‖ ^ 2 = (Fintype.card I : ℝ)) →
        ∀ (first : SpectrumChart spectrum (AddChar side₁ ℂ))
          (second : SpectrumChart spectrum (AddChar side₂ ℂ))
          (third : SpectrumChart spectrum (AddChar side₃ ℂ)),
        (∀ ψ, first.read ψ = ψ.compAddMonoidHom side₁.subtype) →
        (∀ ψ, second.read ψ = ψ.compAddMonoidHom side₂.subtype) →
        (∀ ψ, third.read ψ = ψ.compAddMonoidHom side₃.subtype) →
        Odd (Nat.card side₂) → side₁ ⊔ side₂ ⊔ side₃ = ⊤ →
        ConditionFAt (Matrix.of H₀) N 0 →
        first.ClosesWithPhase second third phase ∧ first.ClosesWithPhase third second phase ∧
          second.ClosesWithPhase third first phase) ∧
    (∀ {A' : Type u₁} {I C D F : Type u₂} [AddCommGroup A'] [AddCommGroup C] [AddCommGroup D]
        [AddCommGroup F] {spectrum : I ↪ A'} [Finite I] [Finite C] [Finite D] [Finite F]
        (p : ℕ), IsPGroup p (Multiplicative A') →
      ∀ (first : SpectrumChart spectrum C) (second : SpectrumChart spectrum D)
        (third : SpectrumChart spectrum F),
        first.ClosesWith second third → first.ClosesWith third second →
        second.ClosesWith third first →
        IsPGroup p ((first.translationGroup ⊔ second.translationGroup) ⊔
          third.translationGroup : Subgroup (Equiv.Perm I))) := by
  refine ⟨?_, ?_⟩
  swap
  · intro A' I C D F _ _ _ _ spectrum _ _ _ _ p ambient first second third c₁₂ c₁₃ c₂₃
    exact SpectrumChart.isPGroup_chartJoin p ambient first second third c₁₂ c₁₃ c₂₃
  intro q N H₀ odd root hadamard I _ spectrum row₁ row₂ row₃ support phase values phaseUnit
    bent first second third restrict₁ restrict₂ restrict₃ odd₂ span hF
  obtain ⟨a₁, a₂, a₃⟩ := anchors_9 hadamard odd (complexMatrix_torsion_9 root) (row₁ 0)
  exact closesWithPhase_of_conditionF' H₀ odd.pos root (row₁ 0) a₁ a₂ a₃ row₁ row₂ row₃ support
    phase values phaseUnit bent first second third restrict₁ restrict₂ restrict₃ odd₂ span hF

end Cube

end SymPlGH.Paper
