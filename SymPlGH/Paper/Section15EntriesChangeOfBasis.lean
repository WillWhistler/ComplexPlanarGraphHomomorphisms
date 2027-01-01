module

public import SymPlGH.Evaluation.Odd.Record.Cap.CapReadout
public import SymPlGH.Evaluation.Odd.Record.ConvertCoordsAt
public import SymPlGH.Evaluation.Odd.Record.ChainPairing

@[expose] public section

attribute [local simp] Function.swap

/-!
# Change of basis between two bracketings (the proof of Lemma 15.24, Step 2)

Two bracketings of one string give two kept bases `E` and `E'` of the range of the corner projection `𝔇`. The
columns of `E` are projected ambient vectors `𝔇 a`; the columns of `E'` are fixed by `𝔇`.

* `adj_proj_mul_of_fixed`, `trForm_proj_of_fixed`: **`⟨𝔇 a, y⟩ = ⟨a, 𝔇 y⟩ = ⟨a, y⟩`** for a self-adjoint `𝔇` and
  `y` fixed by `𝔇`, both for the `R`-valued pairing (the transfer map of the identity) and for the trace form.
* `crossGram_proj_eq`: the entries of `E^* E'` are the pairings `⟨a_i, E'_l⟩` of the ambient vectors of `E` with the
  columns of `E'`.
* `transfer_product`: the transfer map of the identity between a product of ambient parts and a product of kept
  vectors is the composite of those of the parts, `⟨a₁ ⋆ a₂ | k₁ ⋆ k₂⟩ = a₂^* (⟨a₁ | k₁⟩ ⊗ 1) k₂`.
* `crossGram_readout`: **`E^* E'` is computed in polynomial time**: the program `CapRead.readoutProgram` returns,
  from the tables of the kept basis `E'` and its vector tables at a column `y` of `E'` and at the ambient vectors `a_j`
  of the columns of `E`, the blocks of `(𝔇 a_j)^* y`, which are those of `a_j^* y`.
* `coords_change_of_basis`: **a vector with the coordinates `η` in `E'` has the coordinates
  `(E^* E)⁻¹ E^* E' η` in `E`**.
* `CChain.convertSpec` (the library) is the change of coordinates along two records of one chain, row by row from the
  kept coefficients of the second record.

Paper: Lemma 15.24, Step 2, the step *Change of basis*.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section15

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Record
open SymPlGH.Evaluation.Odd.Record.RecordDatum SymPlGH.Evaluation.Odd.Record.JoinAlg
  SymPlGH.Evaluation.Odd.Record.JoinCore
open scoped BigOperators

variable {L : ExactFieldPresentation} {R : RecordDatum L} (laws : R.Laws)

section Pairing

variable {m : Type} [Fintype m]

/-- **The pairing of a projected vector with a fixed vector is the unprojected pairing**:
`(𝔇 a)^* y = a^* y` for a self-adjoint `𝔇` and `𝔇 y = y`. -/
theorem adj_proj_mul_of_fixed {k : Type} (𝔇 : Matrix m m L.K) (hD : R.adj 𝔇 = 𝔇) (a : Matrix m k L.K)
    {k' : Type} (y : Matrix m k' L.K) (hy : 𝔇 * y = y) : R.adj (𝔇 * a) * y = R.adj a * y := by
  rw [R.adj_mul, hD, Matrix.mul_assoc, hy]

/-- **`⟨𝔇 a, y⟩ = ⟨a, y⟩`** in the trace form, for a self-adjoint `𝔇` and `𝔇 y = y`. -/
theorem trForm_proj_of_fixed (𝔇 : Matrix m m L.K) (hD : R.adj 𝔇 = 𝔇) (a y : Matrix m (R.Reg × Unit) L.K)
    (hy : 𝔇 * y = y) : trForm R (𝔇 * a) y = trForm R a y := by
  simp only [trForm]
  rw [adj_proj_mul_of_fixed 𝔇 hD a y hy]

/-- The cross Gram matrix `E^* E'` of two families in the trace form. -/
def crossGram {k k' : ℕ} (E : Fin k → Matrix m (R.Reg × Unit) L.K) (E' : Fin k' → Matrix m (R.Reg × Unit) L.K) :
    Matrix (Fin k) (Fin k') L.K :=
  Matrix.of fun i l => trForm R (E i) (E' l)

/-- **The entries of `E^* E'` are pairings of ambient vectors**: when the columns of `E` are projections `𝔇 a_i` and
the columns of `E'` are fixed by the self-adjoint `𝔇`, `(E^* E')_{il} = ⟨a_i, E'_l⟩`. -/
theorem crossGram_proj_eq (𝔇 : Matrix m m L.K) (hD : R.adj 𝔇 = 𝔇) {k k' : ℕ}
    (a : Fin k → Matrix m (R.Reg × Unit) L.K) (E' : Fin k' → Matrix m (R.Reg × Unit) L.K)
    (hE' : ∀ l, 𝔇 * E' l = E' l) :
    crossGram (R := R) (fun i => 𝔇 * a i) E' = crossGram (R := R) a E' := by
  ext i l
  exact trForm_proj_of_fixed 𝔇 hD (a i) (E' l) (hE' l)

end Pairing

/-- **The transfer map of a product** (the identity case of the composition of transfer maps): for a product of
ambient parts `a₁ ⋆ a₂` and a product of kept vectors `k₁ ⋆ k₂` on `A ++ B`,
`(a₁ ⋆ a₂)^* (k₁ ⋆ k₂) = a₂^* ((a₁^* k₁) ⊗ 1) k₂`. -/
theorem transfer_product {V : VerShared R laws} (A B : List (Fin V.pieces))
    (a₁ k₁ : Matrix (R.Reg × WordIdx R.letterDim (A.map V.base)) (R.Reg × Unit) L.K)
    (a₂ k₂ : Matrix (R.Reg × WordIdx R.letterDim (B.map V.base)) (R.Reg × Unit) L.K) :
    R.adj (VerShared.chainOn A B a₁ a₂) * VerShared.chainOn A B k₁ k₂ =
      R.adj a₂ * R.lineInsert (W := WordIdx R.letterDim (B.map V.base)) (R.adj a₁ * k₁) * k₂ :=
  VerShared.adj_chainOn_mul_chainOn A B a₁ k₁ a₂ k₂

section Readout

variable {w : List (Fin R.letters)}

include laws in
/-- **`E^* E'` is computed in polynomial time from the ambient vectors of `E` and the kept data of `E'`**: let `g`
be a kept basis (a corner family) of the self-adjoint corner projection `𝔇`, `y` a column of it, and `a_j` the
ambient vectors of the columns `𝔇 a_j` of `E`. On the tables of `g` (with the index of its Gram key) and its vector
tables at `y` followed by the `a_j`, the polynomial-time program `CapRead.readoutProgram` returns the vector table of
the family `a_j` at `y`, the blocks `(a_j^* y)(t, s) = ((𝔇 a_j)^* y)(t, s)`. -/
theorem crossGram_readout (𝔇 : Matrix (R.Reg × WordIdx R.letterDim w) (R.Reg × WordIdx R.letterDim w) L.K)
    (hD : R.adj 𝔇 = 𝔇) {k : ℕ} (g : Fin k → Matrix (R.Reg × WordIdx R.letterDim w) (R.Reg × Unit) L.K)
    (hg : IsCornerFamily laws 𝔇 g) (l : Fin k)
    (ambs : List (Matrix (R.Reg × WordIdx R.letterDim w) (R.Reg × Unit) L.K))
    (ops : List (Matrix (R.Reg × WordIdx R.letterDim w) (R.Reg × WordIdx R.letterDim w) L.K))
    (gram : Fin ops.length) (hgram : ops.get gram = 1) :
    (CapRead.readoutProgram (recPres L) R.conj (Fintype.card R.Reg)).run
        ((semTab R g ops, gram.val), vTab R g (g l :: ambs)) =
      vTab R (fun j : Fin ambs.length => ambs.get j) [g l] ∧
    vTab R (fun j : Fin ambs.length => 𝔇 * ambs.get j) [g l] =
      vTab R (fun j : Fin ambs.length => ambs.get j) [g l] := by
  have hfix : 𝔇 * g l = g l := (hg.1 l).2
  have e : vTab R (fun j : Fin ambs.length => 𝔇 * ambs.get j) [g l] =
      vTab R (fun j : Fin ambs.length => ambs.get j) [g l] := by
    simp only [vTab, List.map_cons, List.map_nil, vBlk, adj_proj_mul_of_fixed 𝔇 hD _ (g l) hfix]
  refine ⟨?_, e⟩
  rw [readoutProgram_correct laws 𝔇 hD g hg (g l) (hg.1 l).1 ambs ops gram hgram, e]

end Readout

section Coordinates

variable {m : Type} [Fintype m]

include laws in
/-- **Change of coordinates between two kept bases**: let `E` be linearly independent and `E'` a family in its span.
A vector `x = ∑_l η_l E'_l` with the coordinates `η` in `E'` has in `E` the coordinates
`ξ = (E^* E)⁻¹ E^* E' η`, the solution of the linear system with the Gram matrix of `E` and the right-hand side
`E^* x`: `x = ∑_i ξ_i E_i`. -/
theorem coords_change_of_basis {k k' : ℕ} (E : Fin k → Matrix m (R.Reg × Unit) L.K)
    (hE : LinearIndependent L.K E) (E' : Fin k' → Matrix m (R.Reg × Unit) L.K)
    (hE' : ∀ l, E' l ∈ Submodule.span L.K (Set.range E)) (η : Fin k' → L.K) :
    ∑ i, ((gramMat R E)⁻¹ *ᵥ (crossGram (R := R) E E' *ᵥ η)) i • E i = ∑ l, η l • E' l := by
  have hx : ∑ l, η l • E' l ∈ Submodule.span L.K (Set.range E) :=
    Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (hE' l)
  obtain ⟨μ, hμ⟩ := (Submodule.mem_span_range_iff_exists_fun L.K).mp hx
  have hunit : IsUnit (gramMat R E).det := isUnit_gramMat laws E hE
  have hsys : gramMat R E *ᵥ μ = crossGram (R := R) E E' *ᵥ η := by
    funext i
    have h1 : trForm R (E i) (∑ j, μ j • E j) = trForm R (E i) (∑ l, η l • E' l) := by rw [hμ]
    rw [trForm_sum_right, trForm_sum_right] at h1
    simp only [Matrix.mulVec, dotProduct, gramMat, crossGram, Matrix.of_apply]
    rw [show ∑ j, trForm R (E i) (E j) * μ j = ∑ j, μ j * trForm R (E i) (E j) from
      Finset.sum_congr rfl fun _ _ => mul_comm _ _, h1]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  have hμ' : (gramMat R E)⁻¹ *ᵥ (crossGram (R := R) E E' *ᵥ η) = μ := by
    rw [← hsys, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hunit, Matrix.one_mulVec]
  rw [hμ', hμ]

include laws in
/-- **The change of basis between two bracketings** (Lemma 15.24, Step 2): for the kept basis `E = (𝔇 a_i)_i` of one
bracketing (linearly independent, with the ambient vectors `a_i`) and the kept basis `E'` of another, both in the
range of the self-adjoint `𝔇` and `E'` in the span of `E`, the matrix `E^* E'` has the entries `⟨a_i, E'_l⟩`, and a
vector with the coordinates `η` in `E'` has the coordinates `(E^* E)⁻¹ E^* E' η` in `E`. -/
theorem change_of_basis_printed (𝔇 : Matrix m m L.K) (hD : R.adj 𝔇 = 𝔇) {k k' : ℕ}
    (a : Fin k → Matrix m (R.Reg × Unit) L.K) (hE : LinearIndependent L.K fun i => 𝔇 * a i)
    (E' : Fin k' → Matrix m (R.Reg × Unit) L.K) (hfix : ∀ l, 𝔇 * E' l = E' l)
    (hE' : ∀ l, E' l ∈ Submodule.span L.K (Set.range fun i => 𝔇 * a i)) (η : Fin k' → L.K) :
    crossGram (R := R) (fun i => 𝔇 * a i) E' = crossGram (R := R) a E' ∧
      ∑ i, ((gramMat R fun i => 𝔇 * a i)⁻¹ *ᵥ (crossGram (R := R) a E' *ᵥ η)) i • (𝔇 * a i) =
        ∑ l, η l • E' l := by
  have h1 := crossGram_proj_eq 𝔇 hD a E' hfix
  refine ⟨h1, ?_⟩
  rw [← h1]
  exact coords_change_of_basis laws _ hE E' hE' η

end Coordinates

end SymPlGH.Paper.Section15
