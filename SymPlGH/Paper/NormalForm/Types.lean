module

public import SymPlGH.Paper.NormalForm.TypesCore

@[expose] public section

noncomputable section

/-!
# All Hadamard parts of one block have the same type

Fix the data of a normal form that the Hadamard part sees: the Hadamard
factor `H` on the indices, the multipliers `ε_b(d)` of the profile law, and
the degrees at which every twin class of the block vanishes. A *Hadamard part*
for these data is a twinned expansion of `H` (each row and column of `H`
repeated as a class of twins with phases) whose power sums are
`c(d) ε_b(d)`, with `c(d) ≠ 0` at every degree at which some class does not
vanish, and zero at the degrees at which every class vanishes. The phases at
bit vector `0` with the colour of magnitude `ρ` repeated `n_ρ` times are such
a matrix for every admissible choice of the `n_ρ`, and so is the cell at any
other bit vector, whose power sums differ by the sign of the sign law.

Any two Hadamard parts for the same data have finite type together
(`finiteType_iff_of_isHadamardPart`): their power sums are proportional degree
by degree with nonzero constants. The same holds for bipartite blocks, with
the data of each shore (`finiteTypeBlock_iff_of_isHadamardPart`). A twinned
Hadamard matrix is a twinned expansion of its core
(`TwinnedHadamard.toExpansion`, `TwinnedHadamardBlock.toExpansion`).
-/

namespace SymPlGH.Paper

open PlanarCounting.Statement SymPlGH.GHStatement SymPlGH.Paper

section Symmetric

variable {K C I : Type} [Field K] [Fintype C] [Fintype I] [DecidableEq I]

/-- **A Hadamard part** for the Hadamard factor `H`, the multipliers `ε` of
the profile law and the set `Z` of degrees at which every twin class of the
block vanishes: a twinned expansion of `H` whose power sums at degree `d` are
`c(d) ε_b(d)` for one constant `c(d)`, nonzero when `d ∉ Z`, and which vanish
at the degrees in `Z`. -/
def IsHadamardPart (H : Matrix I I K) (ε : I → ℕ → K) (Z : Set ℕ) (D : Matrix C C K) : Prop :=
  ∃ T : TwinnedExpansion H D, ∃ c : ℕ → K, (∀ d, d ∉ Z → c d ≠ 0) ∧
    (∀ d ∈ Z, ∀ b, T.powerSum b d = 0) ∧ ∀ b d, T.powerSum b d = c d * ε b d

omit [Fintype I] [DecidableEq I] in
/-- Two families of power sums of the form `c(d) ε_b(d)`, with the constants
nonzero off `Z` and the sums zero on `Z`, are proportional degree by degree with
nonzero constants. -/
theorem exists_proportional_of_moments {ε : I → ℕ → K} {Z : Set ℕ} {μ μ' : I → ℕ → K}
    {c c' : ℕ → K} (hc : ∀ d, d ∉ Z → c d ≠ 0) (hc' : ∀ d, d ∉ Z → c' d ≠ 0)
    (hZ : ∀ d ∈ Z, ∀ b, μ b d = 0) (hZ' : ∀ d ∈ Z, ∀ b, μ' b d = 0)
    (hμ : ∀ b d, μ b d = c d * ε b d) (hμ' : ∀ b d, μ' b d = c' d * ε b d) (d : ℕ) :
    ∃ κ : K, κ ≠ 0 ∧ ∀ b, μ' b d = κ * μ b d := by
  by_cases hd : d ∈ Z
  · exact ⟨1, one_ne_zero, fun b => by rw [hZ d hd b, hZ' d hd b, mul_zero]⟩
  · refine ⟨c' d / c d, div_ne_zero (hc' d hd) (hc d hd), fun b => ?_⟩
    rw [hμ b d, hμ' b d, ← mul_assoc, div_mul_cancel₀ _ (hc d hd)]

/-- **All Hadamard parts of one block have the same type.** Two Hadamard parts
`D`, `D'` for the same Hadamard factor, multipliers and vanishing degrees have
finite type together, whatever their numbers of twins, phases and scalars. -/
theorem finiteType_iff_of_isHadamardPart {C' : Type} [Fintype C'] {H : Matrix I I K}
    {ε : I → ℕ → K} {Z : Set ℕ} {D : Matrix C C K} {D' : Matrix C' C' K}
    (hD : IsHadamardPart H ε Z D) (hD' : IsHadamardPart H ε Z D') :
    FiniteType D ↔ FiniteType D' := by
  obtain ⟨T, c, hc, hZ, hμ⟩ := hD
  obtain ⟨T', c', hc', hZ', hμ'⟩ := hD'
  exact finiteType_iff_of_powerSum T T' (exists_proportional_of_moments hc hc' hZ hZ' hμ hμ')

end Symmetric

section Block

variable {K L R I J : Type} [Field K] [Fintype L] [Fintype R] [Fintype I] [Fintype J]
  [DecidableEq I] [DecidableEq J]

/-- **A Hadamard part of a bipartite block** for the Hadamard factor `H` and,
on each shore, the multipliers of the profile law and the set of degrees at
which every twin class of that shore vanishes: a twinned expansion of `H`
whose power sums on each shore have the form of `IsHadamardPart`. -/
def IsBlockHadamardPart (H : Matrix I J K) (ε : I → ℕ → K) (ε' : J → ℕ → K) (Z Z' : Set ℕ)
    (B : Matrix L R K) : Prop :=
  ∃ T : TwinnedBlockExpansion H B, ∃ c c' : ℕ → K,
    ((∀ d, d ∉ Z → c d ≠ 0) ∧ (∀ d ∈ Z, ∀ i, T.rowPowerSum i d = 0) ∧
      ∀ i d, T.rowPowerSum i d = c d * ε i d) ∧
    ((∀ d, d ∉ Z' → c' d ≠ 0) ∧ (∀ d ∈ Z', ∀ j, T.colPowerSum j d = 0) ∧
      ∀ j d, T.colPowerSum j d = c' d * ε' j d)

/-- **All Hadamard parts of one bipartite block have the same type.** -/
theorem finiteTypeBlock_iff_of_isHadamardPart {L' R' : Type} [Fintype L'] [Fintype R']
    {H : Matrix I J K} {ε : I → ℕ → K} {ε' : J → ℕ → K} {Z Z' : Set ℕ} {B : Matrix L R K}
    {B' : Matrix L' R' K} (hB : IsBlockHadamardPart H ε ε' Z Z' B)
    (hB' : IsBlockHadamardPart H ε ε' Z Z' B') :
    FiniteTypeBlock B ↔ FiniteTypeBlock B' := by
  obtain ⟨T, c, c', ⟨hc, hZ, hμ⟩, ⟨hd, hW, hν⟩⟩ := hB
  obtain ⟨T', e, e', ⟨he, hZ', hμ'⟩, ⟨hf, hW', hν'⟩⟩ := hB'
  exact finiteTypeBlock_iff_of_powerSum T T'
    (exists_proportional_of_moments hc he hZ hZ' hμ hμ')
    (exists_proportional_of_moments hd hf hW hW' hν hν')

end Block

/-! ### Twinned Hadamard matrices are twinned expansions of their cores -/

theorem surjective_of_card_fibre {X Y : Type} [Fintype X] [DecidableEq Y] (f : X → Y)
    (s : ℕ) (hs : 0 < s)
    (h : ∀ k, Fintype.card {x // f x = k} = s) : Function.Surjective f := by
  intro k
  have hk : 0 < Fintype.card {x // f x = k} := h k ▸ hs
  obtain ⟨⟨x, hx⟩⟩ := Fintype.card_pos_iff.1 hk
  exact ⟨x, hx⟩

/-- A twinned Hadamard matrix is a twinned expansion of its core. -/
def TwinnedHadamard.toExpansion {q : ℕ} {M : Fin q → Fin q → Qbar}
    (T : TwinnedHadamard M) :
    TwinnedExpansion T.core (Matrix.of M) where
  index := T.twinClass
  index_surjective := surjective_of_card_fibre _ _ T.twinSize_pos T.twinClass_card
  scale := T.scale
  scale_ne_zero := T.scale_ne_zero
  phase := T.phase
  phase_finOrder := fun x => (T.phase_root x).isOfFinOrder
  entry := T.entry

/-- A twinned Hadamard block is a twinned expansion of its core. -/
def TwinnedHadamardBlock.toExpansion {l r : ℕ} {B : Fin l → Fin r → Qbar}
    (T : TwinnedHadamardBlock B) : TwinnedBlockExpansion T.core (Matrix.of B) where
  rowIndex := T.rowClass
  colIndex := T.colClass
  rowIndex_surjective := surjective_of_card_fibre _ _ T.rowSize_pos T.rowClass_card
  colIndex_surjective := surjective_of_card_fibre _ _ T.colSize_pos T.colClass_card
  scale := T.scale
  scale_ne_zero := T.scale_ne_zero
  rowPhase := T.rowPhase
  colPhase := T.colPhase
  rowPhase_finOrder := fun x => (T.rowPhase_root x).isOfFinOrder
  colPhase_finOrder := fun y => (T.colPhase_root y).isOfFinOrder
  entry := T.entry

end SymPlGH.Paper
