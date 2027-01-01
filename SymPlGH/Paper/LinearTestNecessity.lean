module

public import SymPlGH.Paper.DoubleSearch.Kind
public import SymPlGH.Paper.SidedTwoTerminalTorsion
public import SymPlGH.Structure.Edge

@[expose] public section

attribute [local simp] Function.swap

/-!
# The necessity half of the linear test (Theorem 41.3(b))

Let `D` be a twinned Hadamard matrix of either kind, read through the embedding of its field,
and let `N` be a positive even integer. The tensors at two terminals of the synchronised power at
`N` are functions of tuples, one entry for each exponent `mixedExp N` of Section 41.1, of pairs of
colour codes (`PowerTensor N`).

* `EdgeProblem.TwoLeftValue τ`: `τ` is the value, on colour codes of the left side, of a gadget of
  `D` with two distinct left terminals (zero at codes that are not colours). The gadget need not
  be connected, and the degrees of its terminals are not restricted.
* `EdgeProblem.twoLeftValue_mem_cycField`: if the entries of `D` lie in `ℚ(ζ_N)`, so do the entries
  of every such value.
* `EdgeProblem.headTail_of_frt`: **Theorem 41.3(b)**. If `D` has finite type, then every
  head–tail difference vanishes at `pw(f)`, for the value `f` of every gadget with two left
  terminals and all assignments `x, y`.
* `EdgeProblem.exists_headTail_of_frt`: the same, with the entries of `D` in `ℚ(ζ_N)`, so that
  the value is a table over `ℚ(ζ_N)`.

The proof: finite type gives torsion of the value at two terminals (Lemma 2.1, both kinds), and
the head and tail coordinates of the power of a torsion value agree (Lemma 41.2(b)).
-/

noncomputable section

namespace SymPlGH.Paper.DoubleSearch

open SymPlGH.Decision.Arithmetic SymPlGH.Decision.Replica SymPlGH.Assembly SymPlGH.FiniteType
open SymPlGH

/-- **The value of a gadget with two distinct left terminals**, in `ℂ`, on colour codes of the
left side, and zero at codes that are not colours. -/
def _root_.SymPlGH.Assembly.EdgeProblem.TwoLeftValue : EdgeProblem → (ℕ × ℕ → ℂ) → Prop
  | .ordinary (q := q) P, τ => ∃ t ∈ ordinaryMarkedTensors (Matrix.of P.interaction.table) 2,
      ∀ z, τ z = if h : z.1 < q ∧ z.2 < q then
        P.field.complexEmbedding (t ![⟨z.1, h.1⟩, ⟨z.2, h.2⟩]) else 0
  | .sorted (l := l) F B, τ => ∃ t ∈ sortedMarkedTensors (Matrix.of B) (fun _ : Fin 2 => 0),
      ∀ z, τ z = if h : z.1 < l ∧ z.2 < l then
        F.complexEmbedding (t ![Sum.inl ⟨z.1, h.1⟩, Sum.inl ⟨z.2, h.2⟩]) else 0

/-- A table on codes that is zero off the colours and the reading of a table with torsion ratios
elsewhere has torsion ratios. -/
theorem hasTorsionRatios_of_codes {K : Type} [Field K] (e : K →+* ℂ) {n : ℕ} {C : Type}
    (col : Fin n → C) (t : (Fin 2 → C) → K) (ht : HasTorsionRatios t) (τ : ℕ × ℕ → ℂ)
    (hτ : ∀ z, τ z = if h : z.1 < n ∧ z.2 < n then e (t ![col ⟨z.1, h.1⟩, col ⟨z.2, h.2⟩])
      else 0) :
    HasTorsionRatios τ := by
  have he := (SymPlGH.Decision.Replica.hasTorsionRatios_map_iff e t).2 ht
  intro z z' hz hz'
  rw [hτ] at hz ⊢
  rw [hτ] at hz' ⊢
  by_cases h : z.1 < n ∧ z.2 < n
  · by_cases h' : z'.1 < n ∧ z'.2 < n
    · rw [dite_eq_left_of_eq_true (eq_true h)] at hz ⊢
      rw [dite_eq_left_of_eq_true (eq_true h')] at hz' ⊢
      exact he _ _ hz hz'
    · rw [dite_eq_right_of_eq_false (eq_false h')] at hz'
      exact absurd rfl hz'
  · rw [dite_eq_right_of_eq_false (eq_false h)] at hz
    exact absurd rfl hz

/-- **Finite type gives torsion of the values at two left terminals**, both kinds. -/
theorem _root_.SymPlGH.Assembly.EdgeProblem.hasTorsionRatios_twoLeftValue {S : EdgeProblem}
    (hS : S.FRT) {τ : ℕ × ℕ → ℂ} (hτ : S.TwoLeftValue τ) : HasTorsionRatios τ := by
  cases S with
  | ordinary P =>
    obtain ⟨t, ht, hτ⟩ := hτ
    exact hasTorsionRatios_of_codes P.field.complexEmbedding id t
      (SymPlGH.Paper.OpeningTorsion.ordinary_twoTerminal_torsion _ hS t ht) τ hτ
  | sorted F B =>
    obtain ⟨t, ht, hτ⟩ := hτ
    exact hasTorsionRatios_of_codes F.complexEmbedding Sum.inl t
      (SymPlGH.Paper.OpeningTorsion.sorted_twoTerminal_torsion _ hS 0 t ht) τ hτ

/-- **Theorem 41.3(b), the necessity half of the linear test**: if `D` has finite type, then for
the value `f` of every gadget of `D` with two left terminals, taken in `ℚ(ζ_N)` for a positive
even `N`, every head–tail difference vanishes at `pw(f)`: the power has the same entry at the
head `(x, …, x, y)` and at the tail `(y, …, y, x)`, for all assignments `x, y`. -/
theorem _root_.SymPlGH.Assembly.EdgeProblem.headTail_of_frt {S : EdgeProblem} (hS : S.FRT)
    {N : ℕ} (hN : 0 < N) (hE : Even N) {τ : ℕ × ℕ → ℂ} (hτ : S.TwoLeftValue τ)
    {f : ℕ × ℕ → cycField N} (hf : ∀ z, (f z : ℂ) = τ z) (x y : ℕ × ℕ) :
    syncPower N f (replicaHead (mixedPrefix N) x y) =
      syncPower N f (replicaTail (mixedPrefix N) x y) := by
  have hτt := S.hasTorsionRatios_twoLeftValue hS hτ
  have hft : HasTorsionRatios f := by
    rw [← hasTorsionRatios_coe_iff]
    simpa only [hf] using hτt
  exact mixedReplica_pass (detectsTorsion_mixedExp hN hE) hft x y

/-- **The values at two left terminals lie in `ℚ(ζ_N)`** when the entries of the matrix do. -/
theorem _root_.SymPlGH.Assembly.EdgeProblem.twoLeftValue_mem_cycField {S : EdgeProblem} {N : ℕ}
    (hD : ∀ x y, S.entry x y ∈ cycField N) {τ : ℕ × ℕ → ℂ} (hτ : S.TwoLeftValue τ) (z : ℕ × ℕ) :
    τ z ∈ cycField N := by
  classical
  cases S with
  | ordinary P =>
    rename_i q
    obtain ⟨t, ⟨V, E, _, _, G, -, A, hA, rfl⟩, hτ⟩ := hτ
    have hA' : A = fun _ => Matrix.of P.interaction.table := funext fun e => hA e
    subst hA'
    rw [hτ]
    split_ifs with h
    · rw [← boundaryGraphValue_map]
      unfold boundaryGraphValue
      refine IntermediateField.sum_mem _ fun c _ => IntermediateField.mul_mem _ ?_ ?_
      · exact IntermediateField.prod_mem _ fun _ _ => IntermediateField.one_mem _
      · exact IntermediateField.prod_mem _ fun e _ => hD _ _
    · exact IntermediateField.zero_mem _
  | sorted F B =>
    rename_i l r
    obtain ⟨t, ⟨V, E, _, _, G, -, sort, rfl⟩, hτ⟩ := hτ
    rw [hτ]
    split_ifs with h
    · rw [← typedBoundaryGraphValue_map, typedBoundaryGraphValue_eq_taggedSum]
      refine IntermediateField.sum_mem _ fun c _ => IntermediateField.mul_mem _ ?_ ?_
      · refine IntermediateField.prod_mem _ fun _ _ => ?_
        split_ifs
        · exact IntermediateField.one_mem _
        · exact IntermediateField.zero_mem _
      · refine IntermediateField.prod_mem _ fun e _ => ?_
        rcases c.val (G.src e) with a | a <;> rcases c.val (G.dst e) with b | b <;>
          simp only [doubleTable, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
            Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply,
            Matrix.transpose_apply, Matrix.map_apply, Matrix.of_apply]
        · exact IntermediateField.zero_mem _
        · exact hD _ _
        · exact hD _ _
        · exact IntermediateField.zero_mem _
    · exact IntermediateField.zero_mem _

/-- **Theorem 41.3(b), with the entries of the matrix in `ℚ(ζ_N)`**: if `D` has finite type, the
value `f` of every gadget with two left terminals is a table over `ℚ(ζ_N)`, and every head–tail
difference vanishes at `pw(f)`. -/
theorem _root_.SymPlGH.Assembly.EdgeProblem.exists_headTail_of_frt {S : EdgeProblem}
    (hS : S.FRT) {N : ℕ} (hN : 0 < N) (hE : Even N) (hD : ∀ x y, S.entry x y ∈ cycField N)
    {τ : ℕ × ℕ → ℂ} (hτ : S.TwoLeftValue τ) :
    ∃ f : ℕ × ℕ → cycField N, (∀ z, (f z : ℂ) = τ z) ∧ ∀ x y : ℕ × ℕ,
      syncPower N f (replicaHead (mixedPrefix N) x y) =
        syncPower N f (replicaTail (mixedPrefix N) x y) :=
  ⟨fun z => ⟨τ z, S.twoLeftValue_mem_cycField hD hτ z⟩, fun _ => rfl,
    S.headTail_of_frt hS hN hE hτ fun _ => rfl⟩

end SymPlGH.Paper.DoubleSearch
