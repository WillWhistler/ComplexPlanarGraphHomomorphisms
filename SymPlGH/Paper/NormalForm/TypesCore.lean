module

public import SymPlGH.Paper.Statement.Gadget
public import SymPlGH.Paper.Choices.OpenTensor

/-!
# Twinned expansions of one matrix with proportional power sums

A *twinned expansion* of a matrix `H` on an index set `I` is a matrix
`D x y = c θ_x θ_y H(a_x, a_y)`: every row and column of `H` is repeated as a
nonempty class of twins `a⁻¹(b)`, each twin carries a phase of finite
multiplicative order, and `c` is a nonzero scalar. The class sizes are free.
The *power sum* of the index `b` at degree `d` is `∑_{a_x = b} θ_x^d`.

Two twinned expansions of one matrix whose power sums are proportional degree
by degree, with nonzero constants independent of the index, have finite type
together. On a gadget the value of such a matrix is the scalar to the number
of edges, times the phases of the terminals to their degrees, times a tensor
in the indices of the terminals which has the power sums at the inner
vertices; proportional power sums make these tensors proportional, gadget by
gadget, and the phases of the terminals depend on their degrees only modulo a
common order (Section 47). The same holds for twinned expansions of a
rectangular matrix, read as bipartite blocks, with one constant per shore.
-/

@[expose] public section

namespace SymPlGH.Paper

open SymPlGH.Paper SymPlGH.Paper.Choices

/-- A power sum over a fibre is the core moment of the fibre. -/
theorem sum_filter_eq_fibreMoment' {K P I : Type} [Field K] [Fintype P] [DecidableEq I]
    (a : P → I) (θ : P → K) (b : I) (d : ℕ) :
    (∑ x ∈ Finset.univ.filter (a · = b), θ x ^ d) = fibreMoment a θ b d := by
  rw [Finset.sum_filter]
  unfold fibreMoment
  exact Finset.sum_congr rfl fun x _ => by split_ifs <;> rfl

section Symmetric

variable {K C I : Type} [Field K] [Fintype C] [Fintype I] [DecidableEq I]

/-- **A twinned expansion** of `H`: the matrix `D x y = c θ_x θ_y H(a_x, a_y)`
with an onto index map `a`, phases `θ` of finite order and a nonzero scalar
`c`. -/
structure TwinnedExpansion (H : Matrix I I K) (D : Matrix C C K) where
  index : C → I
  index_surjective : Function.Surjective index
  scale : K
  scale_ne_zero : scale ≠ 0
  phase : C → K
  phase_finOrder : ∀ x, IsOfFinOrder (phase x)
  entry : ∀ x y, D x y = scale * phase x * phase y * H (index x) (index y)

namespace TwinnedExpansion

variable {H : Matrix I I K} {D : Matrix C C K}

/-- The power sum `∑_{a_x = b} θ_x^d` of the twins of index `b` at degree
`d`. -/
def powerSum (T : TwinnedExpansion H D) (b : I) (d : ℕ) : K :=
  ∑ x ∈ Finset.univ.filter (T.index · = b), T.phase x ^ d

end TwinnedExpansion

/-- **Proportional power sums give the same type.** Two twinned expansions
`D`, `D'` of one matrix `H` whose power sums are proportional at every degree
`d`, `∑_{a'_x = b} θ'^d_x = κ_d ∑_{a_x = b} θ^d_x` for all indices `b` with
one nonzero `κ_d`, have finite type together. -/
theorem finiteType_iff_of_powerSum {C' : Type} [Fintype C'] {H : Matrix I I K}
    {D : Matrix C C K} {D' : Matrix C' C' K} (T : TwinnedExpansion H D)
    (T' : TwinnedExpansion H D')
    (hκ : ∀ d, ∃ κ : K, κ ≠ 0 ∧ ∀ b, T'.powerSum b d = κ * T.powerSum b d) :
    FiniteType D ↔ FiniteType D' := by
  rw [finiteType_iff_ordinaryFRT, finiteType_iff_ordinaryFRT]
  refine ordinaryFRT_iff_of_sheetForm H D T.scale T.scale_ne_zero T.phase T.phase_finOrder
    T.index T.index_surjective T.entry D' T'.scale T'.scale_ne_zero T'.phase T'.phase_finOrder
    T'.index T'.index_surjective T'.entry fun d => ?_
  obtain ⟨κ, h0, h⟩ := hκ d
  refine ⟨κ, h0, fun b => ?_⟩
  have := h b
  unfold TwinnedExpansion.powerSum at this
  rwa [sum_filter_eq_fibreMoment', sum_filter_eq_fibreMoment'] at this

end Symmetric

section Block

variable {K L R I J : Type} [Field K] [Fintype L] [Fintype R] [Fintype I] [Fintype J]
  [DecidableEq I] [DecidableEq J]

/-- **A twinned expansion of a rectangular matrix** `H`, read as a bipartite
block: `B x y = c α_x β_y H(a_x, b_y)` with onto index maps `a`, `b` on the
two shores, phases `α`, `β` of finite order and a nonzero scalar `c`. -/
structure TwinnedBlockExpansion (H : Matrix I J K) (B : Matrix L R K) where
  rowIndex : L → I
  colIndex : R → J
  rowIndex_surjective : Function.Surjective rowIndex
  colIndex_surjective : Function.Surjective colIndex
  scale : K
  scale_ne_zero : scale ≠ 0
  rowPhase : L → K
  colPhase : R → K
  rowPhase_finOrder : ∀ x, IsOfFinOrder (rowPhase x)
  colPhase_finOrder : ∀ y, IsOfFinOrder (colPhase y)
  entry : ∀ x y, B x y = scale * rowPhase x * colPhase y * H (rowIndex x) (colIndex y)

namespace TwinnedBlockExpansion

variable {H : Matrix I J K} {B : Matrix L R K}

/-- The power sum of the row twins of index `i` at degree `d`. -/
def rowPowerSum (T : TwinnedBlockExpansion H B) (i : I) (d : ℕ) : K :=
  ∑ x ∈ Finset.univ.filter (T.rowIndex · = i), T.rowPhase x ^ d

/-- The power sum of the column twins of index `j` at degree `d`. -/
def colPowerSum (T : TwinnedBlockExpansion H B) (j : J) (d : ℕ) : K :=
  ∑ y ∈ Finset.univ.filter (T.colIndex · = j), T.colPhase y ^ d

end TwinnedBlockExpansion

/-- **Proportional power sums give the same type, bipartite blocks.** Two
twinned expansions `B`, `B'` of one rectangular matrix `H` whose power sums
are proportional at every degree on each shore, with nonzero constants
independent of the index, have finite type together as bipartite blocks. -/
theorem finiteTypeBlock_iff_of_powerSum {L' R' : Type} [Fintype L'] [Fintype R']
    {H : Matrix I J K} {B : Matrix L R K} {B' : Matrix L' R' K}
    (T : TwinnedBlockExpansion H B) (T' : TwinnedBlockExpansion H B')
    (hrow : ∀ d, ∃ κ : K, κ ≠ 0 ∧ ∀ i, T'.rowPowerSum i d = κ * T.rowPowerSum i d)
    (hcol : ∀ d, ∃ κ : K, κ ≠ 0 ∧ ∀ j, T'.colPowerSum j d = κ * T.colPowerSum j d) :
    FiniteTypeBlock B ↔ FiniteTypeBlock B' := by
  rw [finiteTypeBlock_iff_sortedFRT, finiteTypeBlock_iff_sortedFRT]
  refine sortedFRT_iff_of_sheetForm H B T.scale T.scale_ne_zero T.rowPhase T.colPhase
    T.rowPhase_finOrder T.colPhase_finOrder T.rowIndex T.colIndex T.rowIndex_surjective
    T.colIndex_surjective T.entry B' T'.scale T'.scale_ne_zero T'.rowPhase T'.colPhase
    T'.rowPhase_finOrder T'.colPhase_finOrder T'.rowIndex T'.colIndex T'.rowIndex_surjective
    T'.colIndex_surjective T'.entry (fun d => ?_) (fun d => ?_)
  · obtain ⟨κ, h0, h⟩ := hrow d
    refine ⟨κ, h0, fun i => ?_⟩
    have := h i
    unfold TwinnedBlockExpansion.rowPowerSum at this
    rwa [sum_filter_eq_fibreMoment', sum_filter_eq_fibreMoment'] at this
  · obtain ⟨κ, h0, h⟩ := hcol d
    refine ⟨κ, h0, fun j => ?_⟩
    have := h j
    unfold TwinnedBlockExpansion.colPowerSum at this
    rwa [sum_filter_eq_fibreMoment', sum_filter_eq_fibreMoment'] at this

end Block

end SymPlGH.Paper
