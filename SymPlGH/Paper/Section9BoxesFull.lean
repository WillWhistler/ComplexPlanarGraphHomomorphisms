module

public import SymPlGH.Paper.PrintedFirstA2S9
public import SymPlGH.Problem.SubgroupStarCubeExclusion

/-!
# Lemmas 9.12 to 9.15 in full

A **box** of the reflection stars `refl_b(x, z)` (Section 9) is a triple `(X₁, X₂, X₃)` of sets of
rows with the same number of elements, its size, such that
(a) `|refl_b(x, z)|² = 1/|X₁|` for all `x ∈ X₁`, `b ∈ X₂`, `z ∈ X₃`, and
(b) if `refl_b(x, z) ≠ 0` and two of the three relations `x ∈ X₁`, `b ∈ X₂`, `z ∈ X₃` hold, then so
does the third.
For a Hadamard matrix with entries of odd order, (b) follows from (a)
(`boxOfFlatStarCube`): each reflection star is unitary, and the entrywise square of the matrix is a
Hadamard matrix.

For a box whose sides are cosets `aᵢ + Lᵢ` of subgroups of the group of the rows, `L = L₁ + L₂ + L₃`,
the spectrum `Σ` of the box is the set of the restrictions of the columns to `L`, and the function
of the box is `ϑ(u) = |Σ|^{-1/2} ∑_{ψ ∈ Σ} η_ψ ψ(u)`, where `η_ψ = y(2b∘ - x∘ - z∘)` for a column
`y` that restricts to `ψ`.
-/

@[expose] public section

noncomputable section

universe u₁ u₂

namespace SymPlGH.Paper

open PlanarCounting.Statement SymPlGH SymPlGH.TwoSorted SymPlGH.TwoSorted.FlatStarCube
open SymPlGH.TwoSorted.StarCube
open scoped BigOperators Classical ComplexConjugate

variable {q : ℕ}

/-- A **box** of the reflection stars of `H`: three sets of rows of one size such that
(a) `|refl_b(x, z)|² = 1/|X₁|` on `X₁ × X₂ × X₃`, and (b) a nonzero entry `refl_b(x, z)` with two of
the relations `x ∈ X₁`, `b ∈ X₂`, `z ∈ X₃` satisfies the third. -/
structure ReflectionBox (H : Matrix (Fin q) (Fin q) ℂ) where
  first : Finset (Fin q)
  middle : Finset (Fin q)
  last : Finset (Fin q)
  middleCard : middle.card = first.card
  lastCard : last.card = first.card
  flat : ∀ a ∈ first, ∀ b ∈ middle, ∀ c ∈ last,
    ‖universalStar H a b c‖ ^ 2 = (first.card : ℝ)⁻¹
  closed : ∀ a b c, universalStar H a b c ≠ 0 →
    (a ∈ first → b ∈ middle → c ∈ last) ∧ (b ∈ middle → c ∈ last → a ∈ first) ∧
      (a ∈ first → c ∈ last → b ∈ middle)

namespace ReflectionBox

variable {H : Matrix (Fin q) (Fin q) ℂ}

/-- The size of a box. -/
def size (B : ReflectionBox H) : ℕ := B.first.card

/-- A box of size greater than one as a flat star cube. -/
def toFlatStarCube (B : ReflectionBox H) (large : 1 < B.size) : FlatStarCube H :=
  ⟨B.first, B.middle, B.last, B.middleCard, B.lastCard, large, B.flat⟩

end ReflectionBox

private theorem zero_off_side {I : Type*} [Fintype I] (side : Finset I) (f : I → ℂ)
    (total : ∑ i, ‖f i‖ ^ 2 = 1) (n : ℕ) (card : side.card = n) (live : (n : ℝ) ≠ 0)
    (each : ∀ i ∈ side, ‖f i‖ ^ 2 = (n : ℝ)⁻¹) (i : I) (outside : i ∉ side) : f i = 0 := by
  have full : ∑ i ∈ side, ‖f i‖ ^ 2 = 1 := by
    rw [Finset.sum_congr rfl each, Finset.sum_const, nsmul_eq_mul, card, mul_inv_cancel₀ live]
  have bound : (∑ j ∈ insert i side, ‖f j‖ ^ 2) ≤ ∑ j, ‖f j‖ ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun j _ _ => sq_nonneg ‖f j‖)
  rw [Finset.sum_insert outside, total, full] at bound
  exact norm_eq_zero.mp (by nlinarith [norm_nonneg (f i)])

/-- **Condition (b) of a box from condition (a).** Let `H` be a Hadamard matrix whose entries are
roots of unity of odd order. Every flat star cube (condition (a), sides of one size greater than one)
satisfies condition (b): if `refl_b(x, z) ≠ 0` and two of `x ∈ X₁`, `b ∈ X₂`, `z ∈ X₃` hold, so does
the third. -/
theorem flatStarCube_closed_of_flat {H : Matrix (Fin q) (Fin q) ℂ} (Q : FlatStarCube H)
    (hadamard : H.IsHadamard) (period : ℕ) (odd : Odd period)
    (torsion : ∀ i j, H i j ^ period = 1) (a b c : Fin q) (live : universalStar H a b c ≠ 0) :
    (a ∈ Q.first → b ∈ Q.middle → c ∈ Q.last) ∧ (b ∈ Q.middle → c ∈ Q.last → a ∈ Q.first) ∧
      (a ∈ Q.first → c ∈ Q.last → b ∈ Q.middle) := by
  have cardLive : (Q.first.card : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (zero_lt_one.trans Q.nontrivial).ne'
  refine ⟨fun aIn bIn => Q.last_supported hadamard period odd.pos torsion aIn bIn live, ?_, ?_⟩
  · intro bIn cIn
    by_contra outside
    apply live
    have total : ∑ u, ‖universalStar H u b c‖ ^ 2 = 1 := by
      simp only [fun u => universalStar_swap_outer H u b c]
      exact sum_norm_sq_universalStar_last H hadamard period odd.pos torsion c b
    exact zero_off_side Q.first (fun u => universalStar H u b c) total Q.first.card rfl cardLive
      (fun u uIn => Q.flat u uIn b bIn c cIn) a outside
  · intro aIn cIn
    by_contra outside
    apply live
    exact zero_off_side Q.middle (fun v => universalStar H a v c)
      (sum_norm_sq_universalStar_middle H hadamard period odd torsion a c) Q.first.card
      Q.middleCard cardLive (fun v vIn => Q.flat a aIn v vIn c cIn) b outside

/-- A flat star cube of a Hadamard matrix with entries of odd order is a box. -/
def boxOfFlatStarCube {H : Matrix (Fin q) (Fin q) ℂ} (Q : FlatStarCube H)
    (hadamard : H.IsHadamard) (period : ℕ) (odd : Odd period)
    (torsion : ∀ i j, H i j ^ period = 1) : ReflectionBox H :=
  ⟨Q.first, Q.middle, Q.last, Q.middleCard, Q.lastCard, Q.flat,
    flatStarCube_closed_of_flat Q hadamard period odd torsion⟩

/-- **Lemma 9.12** (boxes). Let `H` be a Hadamard matrix whose entries are roots of unity of odd
order. If the matrix `Λ` of the wheel is diagonal, then every nonzero entry `refl_b(x, z)` of a
reflection star whose absolute value is less than one lies in a box of size greater than one:
there is a box with `x ∈ X₁`, `b ∈ X₂` and `z ∈ X₃`. -/
theorem lemma_9_12_printed_full (H : Matrix (Fin q) (Fin q) ℂ) (hadamard : H.IsHadamard)
    (period : ℕ) (odd : Odd period) (torsion : ∀ i j, H i j ^ period = 1)
    (diagonal : ∀ c e, c ≠ e → secondStarReadout H c e = 0) :
    ∀ x b z, universalStar H x b z ≠ 0 → ‖universalStar H x b z‖ < 1 →
      ∃ B : ReflectionBox H, 1 < B.size ∧ x ∈ B.first ∧ b ∈ B.middle ∧ z ∈ B.last := by
  intro x b z live small
  obtain ⟨Q, xIn, bIn, zIn⟩ :=
    (lemma_9_12_printed_core H hadamard period odd torsion diagonal).2 x b z live small.ne
  exact ⟨boxOfFlatStarCube Q hadamard period odd torsion, Q.nontrivial, xIn, bIn, zIn⟩

/-- **Lemma 9.12 (boxes).** The printed statement: `lemma_9_12_printed_full`. -/
alias lemma_9_12_printed := lemma_9_12_printed_full

/-- **Lemma 9.13** (a smallest box). Let `H` be a dephased Hadamard matrix whose entries are `N`th
roots of unity, `N` odd, let the matrix `Λ` of the wheel be diagonal, and suppose that some row of
some reflection star has no entry of absolute value one. Then among the boxes of size greater than
one there is one of smallest size, and each of its three sides is a coset of a subgroup of the
group of the rows. -/
theorem lemma_9_13_printed_full {N : ℕ} [NeZero N] (H : Matrix (Fin q) (Fin q) ℂ)
    (hadamard : H.IsHadamard) (odd : Odd N) (torsion : ∀ i j, H i j ^ N = 1)
    (j₀ : Fin q) (dephased : ∀ i, H i j₀ = 1)
    (diagonal : ∀ c e, c ≠ e → secondStarReadout H c e = 0)
    (unsaturated : ∃ a b, ∀ c, ‖universalStar H a b c‖ ≠ 1) :
    ∃ B : ReflectionBox H, 1 < B.size ∧ (∀ D : ReflectionBox H, 1 < D.size → B.size ≤ D.size) ∧
      Nonempty (SubgroupSide (TorsionRowGroup.rowEmbedding H hadamard torsion) B.first) ∧
      Nonempty (SubgroupSide (TorsionRowGroup.rowEmbedding H hadamard torsion) B.middle) ∧
      Nonempty (SubgroupSide (TorsionRowGroup.rowEmbedding H hadamard torsion) B.last) := by
  obtain ⟨Q, least, s₁, s₂, s₃⟩ :=
    lemma_9_13_printed_core H hadamard odd torsion j₀ dephased diagonal unsaturated
  exact ⟨boxOfFlatStarCube Q hadamard N odd torsion, Q.nontrivial,
    fun D large => least (D.toFlatStarCube large), s₁, s₂, s₃⟩

/-- **Lemma 9.13 (a smallest box).** The printed statement: `lemma_9_13_printed_full`. -/
alias lemma_9_13_printed := lemma_9_13_printed_full

/-! ## The function and the spectrum of a box -/

section BoxFunction

variable {G : Type*} [AddCommGroup G] {coord : Fin q ↪ G}
variable {S₁ S₂ S₃ : Finset (Fin q)}
variable (column : Fin q → AddChar G ℂ)
variable (first : SubgroupSide coord S₁) (mid : SubgroupSide coord S₂) (last : SubgroupSide coord S₃)

/-- The group `L = L₁ + L₂ + L₃` of a box whose sides are cosets of the subgroups `Lᵢ`. -/
def boxGroup : AddSubgroup G := first.subgroup ⊔ mid.subgroup ⊔ last.subgroup

theorem first_le_boxGroup : first.subgroup ≤ boxGroup first mid last :=
  le_sup_left.trans le_sup_left

theorem mid_le_boxGroup : mid.subgroup ≤ boxGroup first mid last :=
  le_sup_right.trans le_sup_left

theorem last_le_boxGroup : last.subgroup ≤ boxGroup first mid last :=
  le_sup_right

/-- The restriction of a column to the group `L` of the box. -/
def boxRestriction (j : Fin q) : AddChar (boxGroup first mid last) ℂ :=
  (column j).compAddMonoidHom (boxGroup first mid last).subtype

/-- The **spectrum** of the box: the restrictions of the columns to `L`, a set of characters of
`L`. -/
abbrev BoxSpectrum : Type _ := Set.range (boxRestriction column first mid last)

/-- The spectrum of the box, in the group of the characters of `L`. -/
def boxSpectrum : BoxSpectrum column first mid last ↪ AddChar (boxGroup first mid last) ℂ :=
  Function.Embedding.subtype _

/-- The number `η_ψ = y(2b∘ - x∘ - z∘)` for a column `y` that restricts to `ψ`. -/
def boxPhase (ψ : BoxSpectrum column first mid last) : ℂ :=
  column (Classical.choose ψ.property) (2 • coord mid.base - coord first.base - coord last.base)

/-- The **function of the box**: `ϑ(u) = |Σ|^{-1/2} ∑_{ψ ∈ Σ} η_ψ ψ(u)` for `u ∈ L`. -/
def boxFunction (u : boxGroup first mid last) : ℂ :=
  (((Real.sqrt (Fintype.card (BoxSpectrum column first mid last)))⁻¹ : ℝ) : ℂ) *
    spectrumSum (boxSpectrum column first mid last) (boxPhase column first mid last) u

end BoxFunction

/-- The difference `∂_σ f(u) = f(u) · conj f(u + σ)` of a function on an abelian group. -/
def boxDifference {A : Type*} [AddCommGroup A] (f : A → ℂ) (σ : A) (u : A) : ℂ :=
  f u * conj (f (u + σ))

theorem boxDifference_comm {A : Type*} [AddCommGroup A] (f : A → ℂ) (σ τ : A) :
    boxDifference (boxDifference f σ) τ = boxDifference (boxDifference f τ) σ := by
  funext u
  simp only [boxDifference, map_mul, Complex.conj_conj]
  rw [add_right_comm u τ σ]
  ring


/-! ## The data of a box whose sides are cosets of subgroups -/

section BoxData

variable {G : Type*} [AddCommGroup G] [Finite G] {coord : Fin q ↪ G}
variable {H : Matrix (Fin q) (Fin q) ℂ} {B : ReflectionBox H}

omit [Finite G] in
theorem subgroupSide_mem_range_rowIn {S : Finset (Fin q)} (s : SubgroupSide coord S)
    {L : AddSubgroup G} (within : s.subgroup ≤ L) {i : Fin q} (mem : i ∈ S) :
    i ∈ Set.range (s.rowIn within) := by
  obtain ⟨v, hv⟩ := (s.covers i).mp mem
  refine ⟨(AddSubgroup.addSubgroupOfEquivOfLe within).symm v, ?_⟩
  change s.row (AddSubgroup.addSubgroupOfEquivOfLe within
    ((AddSubgroup.addSubgroupOfEquivOfLe within).symm v)) = i
  rw [AddEquiv.apply_symm_apply]
  exact hv

omit [Finite G] in
/-- The three subgroups of the sides span the group `L` of the box. -/
theorem boxGroup_span (first : SubgroupSide coord B.first) (mid : SubgroupSide coord B.middle)
    (last : SubgroupSide coord B.last) :
    first.subgroup.addSubgroupOf (boxGroup first mid last) ⊔
      mid.subgroup.addSubgroupOf (boxGroup first mid last) ⊔
      last.subgroup.addSubgroupOf (boxGroup first mid last) = ⊤ := by
  rw [← AddSubgroup.addSubgroupOf_sup (first_le_boxGroup first mid last)
      (mid_le_boxGroup first mid last),
    ← AddSubgroup.addSubgroupOf_sup
      (sup_le (first_le_boxGroup first mid last) (mid_le_boxGroup first mid last))
      (last_le_boxGroup first mid last)]
  exact AddSubgroup.addSubgroupOf_self _

omit [Finite G] in
private theorem side_zero_of_card_one {S : Finset (Fin q)} (s : SubgroupSide coord S)
    (one : S.card = 1) (u : s.subgroup) : (u : G) = 0 := by
  obtain ⟨a, ha⟩ := Finset.card_eq_one.mp one
  have h₁ : s.row u ∈ S := (s.covers _).mpr ⟨u, rfl⟩
  have h₂ := s.baseIn
  have e₁ : s.row u = a := Finset.mem_singleton.mp (ha ▸ h₁)
  have e₂ : s.base = a := Finset.mem_singleton.mp (ha ▸ h₂)
  have translated := s.translated u
  rw [e₁, ← e₂] at translated
  have h : (u : G) = coord s.base + u - coord s.base := by abel
  rw [h, ← translated, sub_self]

omit [Finite G] in
/-- A box of size one has the trivial group `L`. -/
theorem boxGroup_trivial (first : SubgroupSide coord B.first) (mid : SubgroupSide coord B.middle)
    (last : SubgroupSide coord B.last) (one : B.first.card = 1) (x : boxGroup first mid last) :
    x = 0 := by
  obtain ⟨v, c, eq⟩ := AddSubgroup.mem_sup'.mp x.property
  obtain ⟨a, b, pair⟩ := AddSubgroup.mem_sup'.mp v.property
  apply Subtype.ext
  rw [← eq, ← pair, side_zero_of_card_one first one a,
    side_zero_of_card_one mid (B.middleCard.trans one) b,
    side_zero_of_card_one last (B.lastCard.trans one) c]
  simp

/-- The spectrum of a box has a chart along each of the three sides: restriction of characters
of `L` to the subgroup of the side. -/
theorem box_charts (hadamard : H.IsHadamard) {N : ℕ} (odd : Odd N)
    (torsion : ∀ i j, H i j ^ N = 1) (column : Fin q → AddChar G ℂ)
    (rows : ∀ i j, H i j = column j (coord i)) (ambientPeriod : ∀ g : G, N • g = 0)
    (first : SubgroupSide coord B.first) (mid : SubgroupSide coord B.middle)
    (last : SubgroupSide coord B.last) :
    (∃ C : SpectrumChart (boxSpectrum column first mid last)
        (AddChar (first.subgroup.addSubgroupOf (boxGroup first mid last)) ℂ),
      ∀ ψ, C.read ψ = ψ.compAddMonoidHom
        (first.subgroup.addSubgroupOf (boxGroup first mid last)).subtype) ∧
    (∃ C : SpectrumChart (boxSpectrum column first mid last)
        (AddChar (mid.subgroup.addSubgroupOf (boxGroup first mid last)) ℂ),
      ∀ ψ, C.read ψ = ψ.compAddMonoidHom
        (mid.subgroup.addSubgroupOf (boxGroup first mid last)).subtype) ∧
    (∃ C : SpectrumChart (boxSpectrum column first mid last)
        (AddChar (last.subgroup.addSubgroupOf (boxGroup first mid last)) ℂ),
      ∀ ψ, C.read ψ = ψ.compAddMonoidHom
        (last.subgroup.addSubgroupOf (boxGroup first mid last)).subtype) := by
  let L := boxGroup first mid last
  let _ : Fintype L := Fintype.ofFinite L
  let restrict := boxRestriction column first mid last
  let label (j : Fin q) : BoxSpectrum column first mid last := ⟨restrict j, j, rfl⟩
  have onto : Function.Surjective label := by rintro ⟨_, j, rfl⟩; exact ⟨j, rfl⟩
  have chartEntry {S : Finset (Fin q)} (s : SubgroupSide coord S) (within : s.subgroup ≤ L) :
      ∀ a j, H (s.rowIn within a) j = column j (coord s.base + L.subtype a.val) := by
    intro a j
    rw [rows, s.rowIn_translated within a]
    rfl
  have makeChart {S : Finset (Fin q)} (s : SubgroupSide coord S) (within : s.subgroup ≤ L)
      (separate : ∀ j k, (∀ u : s.subgroup, (column j - column k) u.val = 1) →
        restrict j = restrict k) :
      ∃ C : SpectrumChart (boxSpectrum column first mid last)
          (AddChar (s.subgroup.addSubgroupOf L) ℂ),
        ∀ ψ, C.read ψ = ψ.compAddMonoidHom (s.subgroup.addSubgroupOf L).subtype := by
    apply exists_characterRestrictionChart H hadamard _ (s.rowIn within) (coord s.base)
      L.subtype column (chartEntry s within) (boxSpectrum column first mid last) label onto
      (fun _ => rfl)
    intro j k same
    apply Subtype.ext
    apply separate j k
    apply ratio_one_of_columnRestriction_eq column s.subgroup j k
    ext u
    exact DFunLike.congr_fun same ((AddSubgroup.addSubgroupOfEquivOfLe within).symm u)
  have extend (j k : Fin q) (a₁ : ∀ u : first.subgroup, (column j - column k) u.val = 1)
      (a₂ : ∀ u : mid.subgroup, (column j - column k) u.val = 1)
      (a₃ : ∀ u : last.subgroup, (column j - column k) u.val = 1) : restrict j = restrict k :=
    columnRestriction_eq_of_agree_on_subgroups column first.subgroup mid.subgroup last.subgroup
      j k a₁ a₂ a₃
  have separate (j k : Fin q)
      (agree : (∀ u : first.subgroup, (column j - column k) u.val = 1) ∨
        (∀ u : mid.subgroup, (column j - column k) u.val = 1) ∨
        (∀ u : last.subgroup, (column j - column k) u.val = 1)) : restrict j = restrict k := by
    rcases Nat.lt_or_ge 1 B.first.card with large | small
    · let Q := B.toFlatStarCube large
      have agreement := columnRatios_trivialOn_sides_iff (Q := Q) column rows hadamard N odd
        torsion first mid last ambientPeriod j k
      have onLast : ∀ u : last.subgroup, (column j - column k) u.val = 1 := by
        rcases agree with h | h | h
        · exact agreement.1.mp h
        · exact agreement.2.mp h
        · exact h
      exact extend j k (agreement.1.mpr onLast) (agreement.2.mpr onLast) onLast
    · have one : B.first.card = 1 :=
        le_antisymm small (Finset.card_pos.mpr ⟨_, first.baseIn⟩)
      ext x
      rw [boxGroup_trivial first mid last one x, AddChar.map_zero_eq_one, AddChar.map_zero_eq_one]
  exact ⟨makeChart first (first_le_boxGroup first mid last) (fun j k h => separate j k (.inl h)),
    makeChart mid (mid_le_boxGroup first mid last) (fun j k h => separate j k (.inr (.inl h))),
    makeChart last (last_le_boxGroup first mid last) (fun j k h => separate j k (.inr (.inr h)))⟩


/-- The spectrum of a box has as many elements as the box has rows on a side. -/
theorem box_card_spectrum (hadamard : H.IsHadamard) {N : ℕ} (odd : Odd N)
    (torsion : ∀ i j, H i j ^ N = 1) (column : Fin q → AddChar G ℂ)
    (rows : ∀ i j, H i j = column j (coord i)) (ambientPeriod : ∀ g : G, N • g = 0)
    (first : SubgroupSide coord B.first) (mid : SubgroupSide coord B.middle)
    (last : SubgroupSide coord B.last) :
    Fintype.card (BoxSpectrum column first mid last) = B.first.card := by
  let _ : Fintype (boxGroup first mid last) := Fintype.ofFinite _
  obtain ⟨⟨C₁, _⟩, _, _⟩ :=
    box_charts hadamard odd torsion column rows ambientPeriod first mid last
  rw [Fintype.card_congr C₁.coords, AddChar.card_eq, first.card_rowIn (first_le_boxGroup first mid last)]

/-- **Property (ϑ1)** of the function of a box, in the form of the spectrum: for `σ ∈ L₁`,
`τ ∈ L₂`, `υ ∈ L₃`, `refl_{b∘+τ}(x∘+σ, z∘+υ) = |Σ|⁻¹ ∑_{ψ ∈ Σ} η_ψ ψ(2τ - σ - υ)`. -/
theorem box_values (hadamard : H.IsHadamard) {N : ℕ} (odd : Odd N)
    (torsion : ∀ i j, H i j ^ N = 1) (column : Fin q → AddChar G ℂ)
    (rows : ∀ i j, H i j = column j (coord i)) (ambientPeriod : ∀ g : G, N • g = 0)
    (first : SubgroupSide coord B.first) (mid : SubgroupSide coord B.middle)
    (last : SubgroupSide coord B.last) :
    ∀ a b c, universalStar H (first.rowIn (first_le_boxGroup first mid last) a)
        (mid.rowIn (mid_le_boxGroup first mid last) b)
        (last.rowIn (last_le_boxGroup first mid last) c) =
      spectrumAverage (boxSpectrum column first mid last) (boxPhase column first mid last)
        (2 • b.val - a.val - c.val) := by
  let L := boxGroup first mid last
  let _ : Fintype L := Fintype.ofFinite L
  let restrict := boxRestriction column first mid last
  let label (j : Fin q) : BoxSpectrum column first mid last := ⟨restrict j, j, rfl⟩
  obtain ⟨_, _, ⟨C₃, read₃⟩⟩ :=
    box_charts hadamard odd torsion column rows ambientPeriod first mid last
  have chartEntry {S : Finset (Fin q)} (s : SubgroupSide coord S) (within : s.subgroup ≤ L) :
      ∀ a j, H (s.rowIn within a) j = column j (coord s.base + L.subtype a.val) := by
    intro a j
    rw [rows, s.rowIn_translated within a]
    rfl
  have cardLive : (B.first.card : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Finset.card_pos.mpr ⟨_, first.baseIn⟩).ne'
  have full : (∑ c, ‖universalStar H (first.rowIn (first_le_boxGroup first mid last) 0)
      (mid.rowIn (mid_le_boxGroup first mid last) 0)
      (last.rowIn (last_le_boxGroup first mid last) c)‖ ^ 2) = 1 := by
    rw [Finset.sum_congr rfl (fun c _ => B.flat _ (first.rowIn_mem _ 0) _ (mid.rowIn_mem _ 0) _
      (last.rowIn_mem _ c)), Finset.sum_const, Finset.card_univ,
      last.card_rowIn (last_le_boxGroup first mid last), B.lastCard, nsmul_eq_mul,
      mul_inv_cancel₀ cardLive]
  obtain ⟨phase, _, same, values⟩ := exists_spectrumAverage_of_star_slice H hadamard
    (first.rowIn (first_le_boxGroup first mid last)) (mid.rowIn (mid_le_boxGroup first mid last))
    (last.rowIn (last_le_boxGroup first mid last)) (coord first.base) (coord mid.base)
    (coord last.base) L.subtype column label (chartEntry first _) (chartEntry mid _)
    (chartEntry last _) (fun _ _ => rfl) C₃ read₃ full
  have phaseEq : boxPhase column first mid last = phase := by
    funext ψ
    unfold boxPhase
    rw [same]
    congr 1
    exact Subtype.ext (Classical.choose_spec ψ.property)
  rw [phaseEq]
  exact values

omit [Finite G] in
/-- The elements `2τ - σ - υ` (`σ ∈ L₁`, `τ ∈ L₂`, `υ ∈ L₃`) exhaust `L`. -/
theorem box_coverage {N : ℕ} (odd : Odd N) (ambientPeriod : ∀ g : G, N • g = 0)
    (first : SubgroupSide coord B.first) (mid : SubgroupSide coord B.middle)
    (last : SubgroupSide coord B.last) (u : boxGroup first mid last) :
    ∃ (a : first.subgroup.addSubgroupOf (boxGroup first mid last))
      (b : mid.subgroup.addSubgroupOf (boxGroup first mid last))
      (c : last.subgroup.addSubgroupOf (boxGroup first mid last)),
      2 • b.val - a.val - c.val = u := by
  have members : u ∈ first.subgroup.addSubgroupOf (boxGroup first mid last) ⊔
      mid.subgroup.addSubgroupOf (boxGroup first mid last) ⊔
      last.subgroup.addSubgroupOf (boxGroup first mid last) := by
    rw [boxGroup_span first mid last]; trivial
  obtain ⟨v, c, total⟩ := AddSubgroup.mem_sup'.mp members
  obtain ⟨a, d, sum⟩ := AddSubgroup.mem_sup'.mp v.property
  obtain ⟨k, hN⟩ := odd
  let b : mid.subgroup.addSubgroupOf (boxGroup first mid last) := -(k • d)
  have two : 2 • b.val = d.val := by
    have zero : N • d.val = 0 := Subtype.ext (ambientPeriod d.val.val)
    rw [hN, add_nsmul, one_nsmul] at zero
    change (2 : ℕ) • (-(k • d.val)) = d.val
    rw [smul_neg, ← mul_nsmul]
    apply neg_eq_of_add_eq_zero_left
    rwa [Nat.mul_comm k 2, add_comm d.val]
  refine ⟨-a, b, -c, ?_⟩
  rw [two, AddSubgroup.coe_neg, AddSubgroup.coe_neg, ← total, ← sum]
  abel

omit [Finite G] in
/-- Property (b) of the box, on the sides read through the subgroups. -/
theorem box_support (first : SubgroupSide coord B.first) (mid : SubgroupSide coord B.middle)
    (last : SubgroupSide coord B.last) :
    CubeStarSupport (universalStar H) (first.rowIn (first_le_boxGroup first mid last))
      (mid.rowIn (mid_le_boxGroup first mid last)) (last.rowIn (last_le_boxGroup first mid last)) where
  first u b c outside := by
    by_contra live
    exact outside (subgroupSide_mem_range_rowIn first _ ((B.closed _ _ _ live).2.1 (mid.rowIn_mem _ b)
      (last.rowIn_mem _ c)))
  second a v c outside := by
    by_contra live
    exact outside (subgroupSide_mem_range_rowIn mid _ ((B.closed _ _ _ live).2.2 (first.rowIn_mem _ a)
      (last.rowIn_mem _ c)))
  third a b z outside := by
    by_contra live
    exact outside (subgroupSide_mem_range_rowIn last _ ((B.closed _ _ _ live).1 (first.rowIn_mem _ a)
      (mid.rowIn_mem _ b)))

/-- A subgroup of a group killed by an odd number has odd order. -/
theorem odd_card_of_odd_period {N : ℕ} (odd : Odd N) {L : AddSubgroup G}
    (S : AddSubgroup L) (ambientPeriod : ∀ g : G, N • g = 0) : Odd (Nat.card S) := by
  let _ : Fintype S := Fintype.ofFinite S
  rw [Nat.card_eq_fintype_card]
  by_contra even
  rw [Nat.not_odd_iff_even] at even
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨x, hx⟩ := exists_prime_addOrderOf_dvd_card 2 (even_iff_two_dvd.mp even)
  have killed : N • x = 0 := Subtype.ext (Subtype.ext (ambientPeriod x.val.val))
  have divides := addOrderOf_dvd_of_nsmul_eq_zero killed
  rw [hx] at divides
  exact (Nat.not_even_iff_odd.mpr odd) (even_iff_two_dvd.mpr divides)

/-- **Property (ϑ2) in the form of the spectrum**: `|∑_{ψ ∈ Σ} η_ψ ψ(u)|² = |Σ|` on `L`. -/
theorem box_bent (hadamard : H.IsHadamard) {N : ℕ} (odd : Odd N)
    (torsion : ∀ i j, H i j ^ N = 1) (column : Fin q → AddChar G ℂ)
    (rows : ∀ i j, H i j = column j (coord i)) (ambientPeriod : ∀ g : G, N • g = 0)
    (first : SubgroupSide coord B.first) (mid : SubgroupSide coord B.middle)
    (last : SubgroupSide coord B.last) (u : boxGroup first mid last) :
    ‖spectrumSum (boxSpectrum column first mid last) (boxPhase column first mid last) u‖ ^ 2 =
      (Fintype.card (BoxSpectrum column first mid last) : ℝ) := by
  have count := box_card_spectrum hadamard odd torsion column rows ambientPeriod first mid last
  have countLive : (Fintype.card (BoxSpectrum column first mid last) : ℝ) ≠ 0 := by
    rw [count]; exact Nat.cast_ne_zero.mpr (Finset.card_pos.mpr ⟨_, first.baseIn⟩).ne'
  obtain ⟨a, b, c, offset⟩ := box_coverage odd ambientPeriod first mid last u
  have value := B.flat _ (first.rowIn_mem (first_le_boxGroup first mid last) a) _
    (mid.rowIn_mem (mid_le_boxGroup first mid last) b) _
    (last.rowIn_mem (last_le_boxGroup first mid last) c)
  rw [box_values hadamard odd torsion column rows ambientPeriod first mid last, offset,
    spectrumAverage, norm_div, Complex.norm_natCast, div_pow, ← count] at value
  rw [(div_eq_iff (pow_ne_zero 2 countLive)).mp value, pow_two, ← mul_assoc,
    inv_mul_cancel₀ countLive, one_mul]

/-- The numbers `η_ψ` have absolute value one. -/
theorem norm_boxPhase (column : Fin q → AddChar G ℂ)
    (first : SubgroupSide coord B.first) (mid : SubgroupSide coord B.middle)
    (last : SubgroupSide coord B.last) (ψ : BoxSpectrum column first mid last) :
    ‖boxPhase column first mid last ψ‖ = 1 :=
  (column _).norm_apply _

end BoxData

/-! ## Lemmas 9.14 and 9.15 at the function and the spectrum of a box -/

theorem complexMatrix_pow_eq_one {N : ℕ} {H₀ : Fin q → Fin q → Qbar}
    (root : ∀ i j, H₀ i j ^ N = 1) (i j : Fin q) : complexMatrix H₀ i j ^ N = 1 := by
  show SymPlGH.Bridge.qbarComplexEmbedding (H₀ i j) ^ N = 1
  rw [← map_pow, root, map_one]

/-- The rows of `H` in the group of vectors of `N`th roots of unity. -/
def rowCoord {N : ℕ} (H₀ : Fin q → Fin q → Qbar) (odd : Odd N) (root : ∀ i j, H₀ i j ^ N = 1)
    (hadamard : (complexMatrix H₀).IsHadamard) : Fin q ↪ TorsionRowGroup q N :=
  haveI : NeZero N := ⟨odd.pos.ne'⟩
  TorsionRowGroup.rowEmbedding (complexMatrix H₀) hadamard (complexMatrix_pow_eq_one root)

private theorem anchors {H : Matrix (Fin q) (Fin q) ℂ} (hadamard : H.IsHadamard)
    {N : ℕ} (odd : Odd N) (torsion : ∀ i j, H i j ^ N = 1) (x : Fin q) :
    (∀ z, universalStar H x x z = if z = x then 1 else 0) ∧
    (∀ u, universalStar H u x x = if u = x then 1 else 0) ∧
    (∀ v, universalStar H x v x = if v = x then 1 else 0) :=
  ⟨fun z => universalStar_same_first_middle H hadamard x z,
    fun u => by rw [universalStar_swap_outer]; exact universalStar_same_first_middle H hadamard x u,
    fun v => universalStar_same_outer H hadamard N odd torsion x v⟩

/-- **Lemma 9.14** (the radial graph of a cube; third differences). Let `H` (read in `ℂ`) be a
Hadamard matrix whose entries are `N`th roots of unity, `N` odd, let Condition F′ hold, and let `ϑ`
be the function of a box whose sides are cosets of the subgroups `L₁, L₂, L₃` of the group of the
rows. Then `∂_σ ∂_τ ∂_υ ϑ = 1` for all `σ ∈ L₁`, `τ ∈ L₂` and `υ ∈ L₃`. -/
theorem lemma_9_14_printed_full {N : ℕ} (H₀ : Fin q → Fin q → Qbar) (odd : Odd N)
    (root : ∀ i j, H₀ i j ^ N = 1) (hadamard : (complexMatrix H₀).IsHadamard)
    (hF : ConditionFAt (Matrix.of H₀) N 0) (B : ReflectionBox (complexMatrix H₀))
    (first : SubgroupSide (rowCoord H₀ odd root hadamard) B.first)
    (mid : SubgroupSide (rowCoord H₀ odd root hadamard) B.middle)
    (last : SubgroupSide (rowCoord H₀ odd root hadamard) B.last) :
    ∀ σ τ υ u : boxGroup first mid last, (σ : TorsionRowGroup q N) ∈ first.subgroup →
      (τ : TorsionRowGroup q N) ∈ mid.subgroup → (υ : TorsionRowGroup q N) ∈ last.subgroup →
      boxDifference (boxDifference (boxDifference
        (boxFunction TorsionRowGroup.column first mid last) υ) τ) σ u = 1 := by
  have : NeZero N := ⟨odd.pos.ne'⟩
  let _ : Fintype (boxGroup first mid last) := Fintype.ofFinite _
  have torsion := complexMatrix_pow_eq_one root
  have rows : ∀ i j, complexMatrix H₀ i j =
      TorsionRowGroup.column j (rowCoord H₀ odd root hadamard i) := fun _ _ => rfl
  have period : ∀ g : TorsionRowGroup q N, N • g = 0 := TorsionRowGroup.period
  let w := boxFunction TorsionRowGroup.column first mid last
  let n := Fintype.card (BoxSpectrum (TorsionRowGroup.column (q := q) (N := N)) first mid last)
  let scale : ℝ := (Real.sqrt n)⁻¹
  have count := box_card_spectrum hadamard odd torsion _ rows period first mid last
  have nPos : (0 : ℝ) < n := by
    change (0 : ℝ) < (Fintype.card _ : ℕ)
    rw [count]; exact Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨_, first.baseIn⟩)
  have sqrtPos : 0 < Real.sqrt n := Real.sqrt_pos.mpr nPos
  have card₃ : Fintype.card (last.subgroup.addSubgroupOf (boxGroup first mid last)) = n := by
    rw [last.card_rowIn (last_le_boxGroup first mid last), B.lastCard]; exact count.symm
  have scaleSq : scale ^ 2 =
      (Fintype.card (last.subgroup.addSubgroupOf (boxGroup first mid last)) : ℝ)⁻¹ := by
    rw [card₃, inv_pow, Real.sq_sqrt nPos.le]
  have values (a b c) : universalStar (complexMatrix H₀)
      (first.rowIn (first_le_boxGroup first mid last) a)
      (mid.rowIn (mid_le_boxGroup first mid last) b)
      (last.rowIn (last_le_boxGroup first mid last) c) =
        (scale : ℂ) * w (2 • b.val - a.val - c.val) := by
    rw [box_values hadamard odd torsion _ rows period first mid last, spectrumAverage]
    change _ = (scale : ℂ) * ((scale : ℂ) * _)
    rw [← mul_assoc, ← Complex.ofReal_mul, ← pow_two, show scale ^ 2 = (n : ℝ)⁻¹ by
      rw [inv_pow, Real.sq_sqrt nPos.le], Complex.ofReal_inv, Complex.ofReal_natCast,
      div_eq_inv_mul]
  have unit (u) : ‖w u‖ = 1 := by
    have bent := box_bent hadamard odd torsion _ rows period first mid last u
    change ‖((scale : ℝ) : ℂ) * _‖ = 1
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr sqrtPos),
      show ‖spectrumSum (boxSpectrum TorsionRowGroup.column first mid last)
        (boxPhase TorsionRowGroup.column first mid last) u‖ = Real.sqrt n by
          rw [← bent, Real.sqrt_sq (norm_nonneg _)],
      inv_mul_cancel₀ sqrtPos.ne']
  have card₁ : Fintype.card (first.subgroup.addSubgroupOf (boxGroup first mid last)) =
      Fintype.card (last.subgroup.addSubgroupOf (boxGroup first mid last)) := by
    rw [first.card_rowIn (first_le_boxGroup first mid last),
      last.card_rowIn (last_le_boxGroup first mid last), B.lastCard]
  have card₂ : Fintype.card (mid.subgroup.addSubgroupOf (boxGroup first mid last)) =
      Fintype.card (last.subgroup.addSubgroupOf (boxGroup first mid last)) := by
    rw [mid.card_rowIn (mid_le_boxGroup first mid last),
      last.card_rowIn (last_le_boxGroup first mid last), B.lastCard, B.middleCard]
  obtain ⟨a₁, a₂, a₃⟩ := anchors hadamard odd torsion
    (first.rowIn (first_le_boxGroup first mid last) 0)
  have periodic := mixedPeriodic_of_conditionF' H₀ odd.pos root _ a₁ a₂ a₃
    (first.rowIn (first_le_boxGroup first mid last)) (mid.rowIn (mid_le_boxGroup first mid last))
    (last.rowIn (last_le_boxGroup first mid last)) (box_support first mid last) w scale scaleSq
    values unit card₁ card₂ (odd_card_of_odd_period odd _ period)
    (fun x => by obtain ⟨a, b, c, h⟩ := box_coverage odd period first mid last x
                 exact ⟨a, b, c, h.symm⟩) hF
  intro σ τ υ u hσ hτ hυ
  rw [boxDifference_comm w υ τ, boxDifference_comm (boxDifference w τ) υ σ,
    boxDifference_comm w τ σ]
  have mixed : boxDifference (boxDifference w σ) τ = mixedDifference w σ τ := by
    funext x
    simp only [boxDifference, mixedDifference, map_mul, Complex.conj_conj]
    rw [add_right_comm x τ σ]
    ring
  rw [mixed]
  unfold boxDifference
  rw [periodic ⟨σ, AddSubgroup.mem_addSubgroupOf.mpr hσ⟩ ⟨τ, AddSubgroup.mem_addSubgroupOf.mpr hτ⟩
    u ⟨υ, AddSubgroup.mem_addSubgroupOf.mpr hυ⟩, Complex.mul_conj']
  simp [mixedDifference, unit]

/-- **Lemma 9.14 (the radial graph of a cube; third differences).** The printed statement: `lemma_9_14_printed_full`. -/
alias lemma_9_14_printed := lemma_9_14_printed_full

/-- **Lemma 9.15** (translations of the spectrum). (a) Let `H` (read in `ℂ`) be a Hadamard matrix
whose entries are `N`th roots of unity, `N` odd, and let Condition F′ hold. The spectrum `Σ` of a
box whose sides are cosets of subgroups `L₁, L₂, L₃` of the group of the rows, with the group `Ξ` of
the characters of `L = L₁ + L₂ + L₃` and the subgroups `𝒳ᵢ` of the characters trivial on `Lᵢ`, has
the closing property for the three pairs; the translations along `𝒳ᵢ` are read through the
restriction of characters to `Lᵢ`. (b) If a spectrum and three charts have the closing property for
the three pairs, and the ambient group is a `p`-group, then the translations along the three charts
generate a `p`-group of permutations of the spectrum. -/
theorem lemma_9_15_printed_full :
    (∀ {q N : ℕ} (H₀ : Fin q → Fin q → Qbar) (odd : Odd N) (root : ∀ i j, H₀ i j ^ N = 1)
      (hadamard : (complexMatrix H₀).IsHadamard), ConditionFAt (Matrix.of H₀) N 0 →
      ∀ (B : ReflectionBox (complexMatrix H₀))
        (first : SubgroupSide (rowCoord H₀ odd root hadamard) B.first)
        (mid : SubgroupSide (rowCoord H₀ odd root hadamard) B.middle)
        (last : SubgroupSide (rowCoord H₀ odd root hadamard) B.last),
      (∃ C : SpectrumChart (boxSpectrum TorsionRowGroup.column first mid last)
          (AddChar (first.subgroup.addSubgroupOf (boxGroup first mid last)) ℂ),
        ∀ ψ, C.read ψ = ψ.compAddMonoidHom
          (first.subgroup.addSubgroupOf (boxGroup first mid last)).subtype) ∧
      (∃ C : SpectrumChart (boxSpectrum TorsionRowGroup.column first mid last)
          (AddChar (mid.subgroup.addSubgroupOf (boxGroup first mid last)) ℂ),
        ∀ ψ, C.read ψ = ψ.compAddMonoidHom
          (mid.subgroup.addSubgroupOf (boxGroup first mid last)).subtype) ∧
      (∃ C : SpectrumChart (boxSpectrum TorsionRowGroup.column first mid last)
          (AddChar (last.subgroup.addSubgroupOf (boxGroup first mid last)) ℂ),
        ∀ ψ, C.read ψ = ψ.compAddMonoidHom
          (last.subgroup.addSubgroupOf (boxGroup first mid last)).subtype) ∧
      ∀ (C₁ : SpectrumChart (boxSpectrum TorsionRowGroup.column first mid last)
          (AddChar (first.subgroup.addSubgroupOf (boxGroup first mid last)) ℂ))
        (C₂ : SpectrumChart (boxSpectrum TorsionRowGroup.column first mid last)
          (AddChar (mid.subgroup.addSubgroupOf (boxGroup first mid last)) ℂ))
        (C₃ : SpectrumChart (boxSpectrum TorsionRowGroup.column first mid last)
          (AddChar (last.subgroup.addSubgroupOf (boxGroup first mid last)) ℂ)),
        (∀ ψ, C₁.read ψ = ψ.compAddMonoidHom
          (first.subgroup.addSubgroupOf (boxGroup first mid last)).subtype) →
        (∀ ψ, C₂.read ψ = ψ.compAddMonoidHom
          (mid.subgroup.addSubgroupOf (boxGroup first mid last)).subtype) →
        (∀ ψ, C₃.read ψ = ψ.compAddMonoidHom
          (last.subgroup.addSubgroupOf (boxGroup first mid last)).subtype) →
        C₁.ClosesWith C₂ C₃ ∧ C₁.ClosesWith C₃ C₂ ∧ C₂.ClosesWith C₃ C₁) ∧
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
  intro q N H₀ odd root hadamard hF B first mid last
  have : NeZero N := ⟨odd.pos.ne'⟩
  let _ : Fintype (boxGroup first mid last) := Fintype.ofFinite _
  have torsion := complexMatrix_pow_eq_one root
  have rows : ∀ i j, complexMatrix H₀ i j =
      TorsionRowGroup.column j (rowCoord H₀ odd root hadamard i) := fun _ _ => rfl
  have period : ∀ g : TorsionRowGroup q N, N • g = 0 := TorsionRowGroup.period
  obtain ⟨charts₁, charts₂, charts₃⟩ := box_charts hadamard odd torsion _ rows period first mid last
  refine ⟨charts₁, charts₂, charts₃, ?_⟩
  intro C₁ C₂ C₃ read₁ read₂ read₃
  obtain ⟨a₁, a₂, a₃⟩ := anchors hadamard odd torsion
    (first.rowIn (first_le_boxGroup first mid last) 0)
  obtain ⟨c₁₂, c₁₃, c₂₃⟩ := closesWithPhase_of_conditionF' H₀ odd.pos root _ a₁ a₂ a₃
    (first.rowIn (first_le_boxGroup first mid last)) (mid.rowIn (mid_le_boxGroup first mid last))
    (last.rowIn (last_le_boxGroup first mid last)) (box_support first mid last)
    (boxPhase TorsionRowGroup.column first mid last)
    (box_values hadamard odd torsion _ rows period first mid last)
    (norm_boxPhase _ first mid last)
    (box_bent hadamard odd torsion _ rows period first mid last) C₁ C₂ C₃ read₁ read₂ read₃
    (odd_card_of_odd_period odd _ period) (boxGroup_span first mid last) hF
  exact ⟨c₁₂.closes_with, c₁₃.closes_with, c₂₃.closes_with⟩

/-- **Lemma 9.15 (translations of the spectrum).** The printed statement: `lemma_9_15_printed_full`. -/
alias lemma_9_15_printed := lemma_9_15_printed_full

end SymPlGH.Paper
