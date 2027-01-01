module

public import SymPlGH.Paper.AllGraphs.Bipartite

@[expose] public section

attribute [local simp] Function.swap

/-!
# The bipartisation of a real Hadamard matrix is hard on all graphs

For a real Hadamard matrix `H` of order `q`, the bipartisation
`bip(H) = [[0, H], [Hᵀ, 0]]` is the symmetric matrix of order `2q` whose colours
are a shore and an index. It has no twin colours. If `H` fails the group
condition of Goldberg, Grohe, Jerrum and Thurley, the problem of `bip(H)` on all
graphs, loops and parallel edges allowed, is hard under adaptive exact
reductions over every exact presentation, and it is already hard on bipartite
multigraphs (Theorem 8.8 of the paper, the form without twins).

The proof is the one for the twinned double. The gadget `K_{4,4}`, two terminals
on one side, has at terminal colours `(false, i)`, `(false, j)` the value
`F(i,j) = Σ_{x,y} T(i,j,x,y)⁴` with `T(i,j,x,y) = Σ_l H(i,l) H(j,l) H(x,l) H(y,l)`
(the four-row moment), and the value `0` at terminal colours on different
shores. Exchanging the shores turns `bip(H)` into `bip(Hᵀ)`. So a failure of
the row half or of the column half of the group condition gives a positive
diagonal entry, a positive off-diagonal entry and a nonzero `2 × 2` minor of
the gadget matrix, and the theorem of Bulatov and Grohe applies.

The corollaries: the Paley matrix `H₁₂` of order twelve and the twist `T₁₆` of
order sixteen, for the bipartisation and for the twinned double.
-/

namespace SymPlGH.Paper.AllGraphs

open SymPlGH.Statement SymPlGH.Problem.GraphMatrix SymPlGH.Paper.Example
  SymPlGH.Paper.RealHadamard
open scoped BigOperators

variable {q : ℕ}

/-- `S(a,b,x,y) = Σ_c B(a,c) B(b,c) B(x,c) B(y,c)` for the bipartisation `B = bip(H)`. -/
def bipFourSum (H : Matrix (Fin q) (Fin q) ℤ) (a b x y : Bool × Fin q) : ℤ :=
  ∑ c, bipartisation H a c * bipartisation H b c * bipartisation H x c * bipartisation H y c

/-- The value of the gadget `K_{4,4}` on the bipartisation at terminal colours
`a`, `b`: `Σ_{x,y} S(a,b,x,y)⁴`. -/
def bipK44 (H : Matrix (Fin q) (Fin q) ℤ) (a b : Bool × Fin q) : ℤ :=
  ∑ x, ∑ y, bipFourSum H a b x y ^ 4

theorem bipFourSum_false (H : Matrix (Fin q) (Fin q) ℤ) (i j : Fin q) (x y : Bool × Fin q) :
    bipFourSum H (false, i) (false, j) x y =
      if x.1 = false ∧ y.1 = false then fourRowSum H i j x.2 y.2 else 0 := by
  obtain ⟨sx, ix⟩ := x
  obtain ⟨sy, iy⟩ := y
  unfold bipFourSum fourRowSum
  simp only [Fintype.sum_prod_type, Fintype.sum_bool]
  cases sx <;> cases sy <;> simp [bipartisation]

/-- At terminal colours on the shore `false`, the gadget value is the four-row
moment `Σ_{x,y} T(i,j,x,y)⁴`. -/
theorem bipK44_false (H : Matrix (Fin q) (Fin q) ℤ) (i j : Fin q) :
    bipK44 H (false, i) (false, j) = fourRowMoment H i j := by
  unfold bipK44 fourRowMoment
  simp only [bipFourSum_false, Fintype.sum_prod_type, Fintype.sum_bool]
  simp

/-- At terminal colours on different shores, the gadget value is `0`. -/
theorem bipK44_false_true (H : Matrix (Fin q) (Fin q) ℤ) (i j : Fin q) :
    bipK44 H (false, i) (true, j) = 0 := by
  have h : ∀ c : Bool × Fin q, bipartisation H (false, i) c * bipartisation H (true, j) c = 0 := by
    rintro ⟨_ | _, l⟩ <;> simp [bipartisation]
  have hS : ∀ x y, bipFourSum H (false, i) (true, j) x y = 0 := fun x y =>
    Finset.sum_eq_zero fun c _ => by rw [h c, zero_mul, zero_mul]
  unfold bipK44
  simp [hS]

/-- Exchanging the shores of the colours of a bipartisation. -/
def bipShoreFlip : Bool × Fin q ≃ Bool × Fin q where
  toFun x := (!x.1, x.2)
  invFun x := (!x.1, x.2)
  left_inv x := by simp
  right_inv x := by simp

theorem bipartisation_shoreFlip (H : Matrix (Fin q) (Fin q) ℤ) (x y : Bool × Fin q) :
    bipartisation H (bipShoreFlip x) (bipShoreFlip y) = bipartisation H.transpose x y := by
  obtain ⟨sx, ix⟩ := x
  obtain ⟨sy, iy⟩ := y
  cases sx <;> cases sy <;> simp [bipartisation, bipShoreFlip, Matrix.transpose_apply]

theorem bipK44_shoreFlip (H : Matrix (Fin q) (Fin q) ℤ) (a b : Bool × Fin q) :
    bipK44 H (bipShoreFlip a) (bipShoreFlip b) = bipK44 H.transpose a b := by
  unfold bipK44
  rw [← bipShoreFlip.sum_comp]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← bipShoreFlip.sum_comp]
  refine Finset.sum_congr rfl fun y _ => ?_
  unfold bipFourSum
  rw [← bipShoreFlip.sum_comp]
  simp only [bipartisation_shoreFlip]

theorem bipK44_comm (H : Matrix (Fin q) (Fin q) ℤ) (a b : Bool × Fin q) :
    bipK44 H a b = bipK44 H b a := by
  unfold bipK44 bipFourSum
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  congr 1
  refine Finset.sum_congr rfl fun c _ => ?_
  ring

theorem bipK44_nonneg (H : Matrix (Fin q) (Fin q) ℤ) (a b : Bool × Fin q) :
    0 ≤ bipK44 H a b :=
  Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => by positivity

theorem bipK44_minor_false {H : Matrix (Fin q) (Fin q) ℤ} (hH : IsRealHadamard H)
    (hgc : ¬ ∀ l l', rowProducts H l = rowProducts H l') :
    ∃ a b : Bool × Fin q, 0 < bipK44 H a a ∧ 0 < bipK44 H a b ∧
      bipK44 H a a * bipK44 H b b - bipK44 H a b * bipK44 H b a ≠ 0 := by
  obtain ⟨i, j, hpos, hlt⟩ := exists_fourRowMoment_lt hH hgc
  have hq : 0 < q := Fin.pos i
  refine ⟨(false, i), (false, j), ?_, ?_, ?_⟩
  · rw [bipK44_false, fourRowMoment_self hH]
    positivity
  · rw [bipK44_false]
    exact hpos
  · rw [bipK44_comm H (false, j) (false, i), bipK44_false, bipK44_false, bipK44_false,
      fourRowMoment_self hH, fourRowMoment_self hH]
    have hq5 : (0 : ℤ) < (q : ℤ) ^ 5 := by positivity
    nlinarith

/-- **The gadget value on the bipartisation.** For a real Hadamard matrix `H`
failing the group condition, there are colours `a`, `b` of `bip(H)` at which the
value of the gadget `K_{4,4}` has a positive diagonal entry at `a`, a positive
entry at `(a, b)`, and a nonzero minor on `{a, b}`. -/
theorem exists_bipK44_minor {H : Matrix (Fin q) (Fin q) ℤ} (hH : IsRealHadamard H)
    (hgc : ¬ GroupCondition H) :
    ∃ a b : Bool × Fin q, 0 < bipK44 H a a ∧ 0 < bipK44 H a b ∧
      bipK44 H a a * bipK44 H b b - bipK44 H a b * bipK44 H b a ≠ 0 := by
  by_cases hrow : ∀ l l', rowProducts H l = rowProducts H l'
  · have hcol : ¬ ∀ l l', rowProducts H.transpose l = rowProducts H.transpose l' :=
      fun hcol => hgc ⟨hrow, hcol⟩
    obtain ⟨a, b, h1, h2, h3⟩ := bipK44_minor_false (isRealHadamard_transpose hH) hcol
    refine ⟨bipShoreFlip a, bipShoreFlip b, ?_, ?_, ?_⟩ <;>
      simpa only [bipK44_shoreFlip]
  · exact bipK44_minor_false hH hrow

theorem k44_gadgetMatrix_bipartisation {K : Type*} [CommRing K] {n : ℕ}
    (H : Matrix (Fin q) (Fin q) ℤ) (e : Fin n ≃ Bool × Fin q) (i j : Fin n) :
    gadgetMatrix (fun i j => (bipartisation H (e i) (e j) : K)) k44 i j =
      (bipK44 H (e i) (e j) : K) := by
  rw [k44_gadgetMatrix]
  unfold bipK44
  push_cast
  refine Fintype.sum_equiv e _ _ fun x => ?_
  refine Fintype.sum_equiv e _ _ fun y => ?_
  unfold bipFourSum
  push_cast
  congr 1
  exact Fintype.sum_equiv e _ _ fun c => rfl

theorem bipartisation_gadget_hard {H : Matrix (Fin q) (Fin q) ℤ}
    (hH : IsRealHadamard H) (hgc : ¬ GroupCondition H) {d n : ℕ} (P : Presentation d)
    (e : Fin n ≃ Bool × Fin q) :
    GraphMatrixStructuredTuringHard (P.graphDomain n)
      (gadgetMatrix (fun i j => (bipartisation H (e i) (e j) : P.K)) k44) := by
  obtain ⟨a, b, haa, hab, hminor⟩ := exists_bipK44_minor hH hgc
  have hN := graphMatrixStructuredTuringHard_of_integer_minor P
    (fun i j => bipK44 H (e i) (e j)) (fun i j => bipK44_comm H _ _)
    (fun i j => bipK44_nonneg H _ _) (e.symm a) (e.symm b)
    (by simpa using haa.ne') (by simpa using hab.ne') (by simpa using hminor)
  have heq : (fun i j => (bipK44 H (e i) (e j) : P.K)) =
      gadgetMatrix (fun i j => (bipartisation H (e i) (e j) : P.K)) k44 := by
    funext i j
    exact (k44_gadgetMatrix_bipartisation H e i j).symm
  exact graphMatrixStructuredTuringHard_congr P heq hN

/-- **The bipartisation is hard on all graphs.** For a real Hadamard matrix `H`
of order `q` that fails the group condition, and any numbering `e` of the `2q`
colours of `bip(H) = [[0, H], [Hᵀ, 0]]`, the problem of `bip(H)` on all graphs
is hard under adaptive exact reductions, over every exact presentation. -/
theorem bipartisation_graphMatrixHard {H : Matrix (Fin q) (Fin q) ℤ}
    (hH : IsRealHadamard H) (hgc : ¬ GroupCondition H) {d n : ℕ} (P : Presentation d)
    (e : Fin n ≃ Bool × Fin q) :
    GraphMatrixStructuredTuringHard (P.graphDomain n)
      (fun i j => (bipartisation H (e i) (e j) : P.K)) :=
  graphMatrixStructuredTuringHard_of_gadget (P.graphDomain n) _ k44
    (bipartisation_gadget_hard hH hgc P e)

/-- **The bipartisation is hard on bipartite multigraphs.** For a real Hadamard
matrix `H` that fails the group condition, and any numbering `e` of the colours
of `bip(H)`, the problem of `bip(H)` on bipartite multigraphs is hard under
adaptive exact reductions, over every exact presentation. -/
theorem bipartisation_bipartiteGraphMatrixHard {H : Matrix (Fin q) (Fin q) ℤ}
    (hH : IsRealHadamard H) (hgc : ¬ GroupCondition H) {d n : ℕ} (P : Presentation d)
    (e : Fin n ≃ Bool × Fin q) :
    BipartiteGraphMatrixStructuredTuringHard (P.graphDomain n)
      (fun i j => (bipartisation H (e i) (e j) : P.K)) :=
  bipartiteGraphMatrixHard_of_gadget (P.graphDomain n) _ k44 k44Side (by decide) (by decide)
    k44_bipartite (bipartisation_gadget_hard hH hgc P e)

/-! ## The Paley matrix of order twelve and the twist of order sixteen -/

/-- **`bip(H₁₂)` is hard on all graphs.** The bipartisation of the Paley matrix
of order twelve, on `24` colours in any numbering, defines a problem that is
hard on all graphs under adaptive exact reductions, over every exact
presentation. -/
theorem paley_bipartisation_graphMatrixHard {d : ℕ} (P : Presentation d)
    (e : Fin 24 ≃ Bool × Fin 12) :
    GraphMatrixStructuredTuringHard (P.graphDomain 24)
      (fun i j => (bipartisation paley (e i) (e j) : P.K)) :=
  bipartisation_graphMatrixHard paley_isRealHadamard not_groupCondition_paley P e

/-- **`bip(H₁₂)` is hard on bipartite multigraphs**, over every exact
presentation and in any numbering of its `24` colours. -/
theorem paley_bipartisation_bipartiteGraphMatrixHard {d : ℕ} (P : Presentation d)
    (e : Fin 24 ≃ Bool × Fin 12) :
    BipartiteGraphMatrixStructuredTuringHard (P.graphDomain 24)
      (fun i j => (bipartisation paley (e i) (e j) : P.K)) :=
  bipartisation_bipartiteGraphMatrixHard paley_isRealHadamard not_groupCondition_paley P e

/-- **`bip(T₁₆)` is hard on all graphs.** The bipartisation of the twist of
order sixteen, on `32` colours in any numbering, defines a problem that is hard
on all graphs under adaptive exact reductions, over every exact presentation. -/
theorem twist16_bipartisation_graphMatrixHard {d : ℕ} (P : Presentation d)
    (e : Fin 32 ≃ Bool × Fin 16) :
    GraphMatrixStructuredTuringHard (P.graphDomain 32)
      (fun i j => (bipartisation twist16 (e i) (e j) : P.K)) :=
  bipartisation_graphMatrixHard isRealHadamard_twist16 not_groupCondition_twist16 P e

/-- **`bip(T₁₆)` is hard on bipartite multigraphs**, over every exact
presentation and in any numbering of its `32` colours. -/
theorem twist16_bipartisation_bipartiteGraphMatrixHard {d : ℕ} (P : Presentation d)
    (e : Fin 32 ≃ Bool × Fin 16) :
    BipartiteGraphMatrixStructuredTuringHard (P.graphDomain 32)
      (fun i j => (bipartisation twist16 (e i) (e j) : P.K)) :=
  bipartisation_bipartiteGraphMatrixHard isRealHadamard_twist16 not_groupCondition_twist16 P e

/-- **The twinned double of `T₁₆` is hard on all graphs.** The problem of
`M(T₁₆) = bip(T₁₆^±)` on `64` colours, in any numbering, is hard on all graphs
under adaptive exact reductions, over every exact presentation. -/
theorem twist16_twinnedDouble_graphMatrixHard {d : ℕ} (P : Presentation d)
    (e : Fin 64 ≃ Colour 16) :
    GraphMatrixStructuredTuringHard (P.graphDomain 64)
      (fun i j => (twinnedDouble twist16 (e i) (e j) : P.K)) :=
  twinnedDouble_graphMatrixHard isRealHadamard_twist16 not_groupCondition_twist16 P e

/-- **The twinned double of `T₁₆` is hard on bipartite multigraphs**, over every
exact presentation and in any numbering of its `64` colours. -/
theorem twist16_twinnedDouble_bipartiteGraphMatrixHard {d : ℕ} (P : Presentation d)
    (e : Fin 64 ≃ Colour 16) :
    BipartiteGraphMatrixStructuredTuringHard (P.graphDomain 64)
      (fun i j => (twinnedDouble twist16 (e i) (e j) : P.K)) :=
  twinnedDouble_bipartiteGraphMatrixHard isRealHadamard_twist16 not_groupCondition_twist16 P e

end SymPlGH.Paper.AllGraphs
