module

public import SymPlGH.Paper.AllGraphs.Hardness
public import SymPlGH.Problem.GraphMatrixTwo.GraphMatrixTwoEquivPrintedAlignment

/-!
# Hardness on bipartite multigraphs

The problem of a matrix `M` on bipartite multigraphs takes a graph code and
returns the value of `M` if the graph is bipartite (its vertices have two sides
and every edge occurrence joins the two sides; so there are no loops), and `0`
otherwise. Substituting a bipartite gadget whose two terminals lie on one side
turns every graph into a bipartite graph. So, for such a gadget, hardness of the
gadget matrix on all graphs gives hardness of `M` on bipartite multigraphs. The
gadget `K_{4,4}`, terminals on one side, is of this kind, and the twinned double
`M(H) = bip(H^±)` of a real Hadamard matrix failing the group condition is hard
on bipartite multigraphs; so is the example of order `48`.
-/

@[expose] public section

namespace SymPlGH.Paper.AllGraphs

open SymPlGH.Statement SymPlGH.Problem.GraphMatrix SymPlGH.Paper.Example
  SymPlGH.Paper.RealHadamard SymPlGH.Reduction.Exact SymPlGH.Complexity
  SymPlGH.Complexity.Structured
open scoped BigOperators

/-- A graph code is bipartite: a choice of side for every vertex puts the two
ends of every edge occurrence on different sides. -/
def IsBipartiteCode (code : Code) : Prop :=
  ∃ side : Fin code.val.variableCount → Bool, ∀ e ∈ edgesOfCode code, side e.1 ≠ side e.2

open Classical in
/-- The problem of `M` on bipartite multigraphs: the value of `M` on a bipartite
graph code, and `0` on any other code. -/
noncomputable def bipartiteValue {R : Type*} [CommSemiring R] {d : ℕ}
    (M : Fin d → Fin d → R) (code : Code) : R :=
  if IsBipartiteCode code then value M code else 0

/-- Hardness of the problem of `M` on bipartite multigraphs, under adaptive
exact reductions. -/
def BipartiteGraphMatrixStructuredTuringHard {d : ℕ} (P : Presentation d)
    (M : Fin d → Fin d → P.K) : Prop :=
  ∀ problem : CountingProblem,
    Nonempty (StructuredAdaptiveFiniteQuery
      bitstringEncoding bitEncoding natBitEncoding P.bitEncoding
      problem.count (bipartiteValue M))

theorem bipartiteValue_polynomialOutputSize {d : ℕ} (P : Presentation d)
    (M : Fin d → Fin d → P.K) :
    PolynomialOutputSize bitEncoding P.bitEncoding (bipartiteValue M) := by
  obtain ⟨C, e, h⟩ := graphMatrixValue_polynomialOutputSize P M
  refine ⟨C + P.bitEncoding.size 0, e, fun code => ?_⟩
  have hpow : 1 ≤ (bitEncoding.size code + 1) ^ e := Nat.one_le_pow _ _ (Nat.succ_pos _)
  show P.bitEncoding.size (bipartiteValue M code) ≤ _
  by_cases hb : IsBipartiteCode code
  · simp only [bipartiteValue, hb, ↓reduceIte]
    calc P.bitEncoding.size (value M code) ≤ C * (bitEncoding.size code + 1) ^ e := h code
      _ ≤ (C + P.bitEncoding.size 0) * (bitEncoding.size code + 1) ^ e :=
          Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
  · simp only [bipartiteValue, hb, ↓reduceIte]
    calc P.bitEncoding.size 0 ≤ P.bitEncoding.size 0 * (bitEncoding.size code + 1) ^ e :=
          Nat.le_mul_of_pos_right _ hpow
      _ ≤ (C + P.bitEncoding.size 0) * (bitEncoding.size code + 1) ^ e :=
          Nat.mul_le_mul_right _ (Nat.le_add_left _ _)

/-- Substituting a gadget with sides `g`, terminals on the side `false`, makes
every graph bipartite. -/
theorem isBipartiteCode_gadgetCode {k : ℕ} (gadget : List (Fin (k + 2) × Fin (k + 2)))
    (g : Fin (k + 2) → Bool) (hg0 : g 0 = false) (hg1 : g 1 = false)
    (hgad : ∀ p ∈ gadget, g p.1 ≠ g p.2) (source : Code) :
    IsBipartiteCode (gadgetCode gadget source) := by
  set n := source.val.variableCount
  set m := (edgesOfCode source).length
  let side : Fin (n + m * k) → Bool :=
    Fin.addCases (fun _ => false) (fun j => g ((finProdFinEquiv.symm j).2).succ.succ)
  have hslots : ∀ (edge : Fin n × Fin n) (i : Fin m),
      side ∘ gadgetSlots edge i = g := by
    intro edge i
    funext s
    refine Fin.cases ?_ (fun s => Fin.cases ?_ (fun t => ?_) s) s
    · simp [side, gadgetSlots, gadgetOld, hg0]
    · simp [side, gadgetSlots, gadgetOld, hg1]
    · simp only [side, gadgetSlots, gadgetInner, Function.comp_apply, Fin.cons_succ,
        Fin.addCases_right, Equiv.symm_apply_apply]
  refine ⟨side, ?_⟩
  unfold gadgetCode
  rw [edgesOfCode_ofEdges]
  intro e he
  unfold gadgetEdges at he
  obtain ⟨l, hl, hel⟩ := List.mem_flatten.mp he
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hl
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hel
  have h1 := congrFun (hslots (edgesOfCode source)[i] i) p.1
  have h2 := congrFun (hslots (edgesOfCode source)[i] i) p.2
  simp only [Function.comp_apply] at h1 h2
  rw [h1, h2]
  exact hgad p hp

/-- One query on a bipartite graph answers the problem of the gadget matrix. -/
noncomputable def gadgetBipartiteFiniteQuery {d k : ℕ} (P : Presentation d)
    (M : Matrix (Fin d) (Fin d) P.K) (gadget : List (Fin (k + 2) × Fin (k + 2)))
    (g : Fin (k + 2) → Bool) (hg0 : g 0 = false) (hg1 : g 1 = false)
    (hgad : ∀ p ∈ gadget, g p.1 ≠ g p.2) :
    StructuredFiniteQuery bitEncoding bitEncoding P.bitEncoding P.bitEncoding
      (value (gadgetMatrix M gadget)) (bipartiteValue M) where
  queries source := [gadgetCode gadget source]
  recover _ answers := answers[0]?.getD 0
  correct source := by
    have hb : bipartiteValue M (gadgetCode gadget source) = value M (gadgetCode gadget source) := by
      unfold bipartiteValue
      simp only [isBipartiteCode_gadgetCode gadget g hg0 hg1 hgad source, ↓reduceIte]
    simpa only [List.map_cons, List.map_nil, List.getElem?_cons_zero, Option.getD_some, hb] using
      gadgetCode_value M gadget source
  queryProgram := (singletonFramedList bitEncoding).comp (gadgetQueryProgram gadget)
  recoveryProgram := seriesSquareExactRecoveryProgram P
  queryProgram_run source := by simp
  recoveryProgram_run input := by
    rcases input with ⟨source, answers⟩
    exact seriesSquareExactRecoveryProgram_run P source answers

/-- **Hardness on bipartite multigraphs through a gadget.** If the gadget is
bipartite with both terminals on one side, hardness of the gadget matrix on all
graphs gives hardness of `M` on bipartite multigraphs. -/
theorem bipartiteGraphMatrixHard_of_gadget {d k : ℕ} (P : Presentation d)
    (M : Matrix (Fin d) (Fin d) P.K) (gadget : List (Fin (k + 2) × Fin (k + 2)))
    (g : Fin (k + 2) → Bool) (hg0 : g 0 = false) (hg1 : g 1 = false)
    (hgad : ∀ p ∈ gadget, g p.1 ≠ g p.2)
    (hsource : GraphMatrixStructuredTuringHard P (gadgetMatrix M gadget)) :
    BipartiteGraphMatrixStructuredTuringHard P M := by
  intro problem
  obtain ⟨outer⟩ := hsource problem
  exact ⟨outer.compOfOracleOutputSize (gadgetBipartiteFiniteQuery P M gadget g hg0 hg1 hgad) []
    (bipartiteValue_polynomialOutputSize P M)⟩

/-- The sides of `K_{4,4}`: the vertices `0` to `3` and `4` to `7`. -/
def k44Side (s : Fin (6 + 2)) : Bool := decide (4 ≤ s.val)

theorem k44_bipartite : ∀ p ∈ k44, k44Side p.1 ≠ k44Side p.2 := by
  decide

theorem twinnedDouble_gadget_hard {q : ℕ} {H : Matrix (Fin q) (Fin q) ℤ}
    (hH : IsRealHadamard H) (hgc : ¬ GroupCondition H) {d n : ℕ} (P : Presentation d)
    (e : Fin n ≃ Colour q) :
    GraphMatrixStructuredTuringHard (P.graphDomain n)
      (gadgetMatrix (fun i j => (twinnedDouble H (e i) (e j) : P.K)) k44) := by
  obtain ⟨a, b, haa, hab, hminor⟩ := exists_twinnedK44_minor hH hgc
  have hN := graphMatrixStructuredTuringHard_of_integer_minor P
    (fun i j => twinnedK44 H (e i) (e j)) (fun i j => twinnedK44_comm H _ _)
    (fun i j => twinnedK44_nonneg H _ _) (e.symm a) (e.symm b)
    (by simpa using haa.ne') (by simpa using hab.ne') (by simpa using hminor)
  have heq : (fun i j => (twinnedK44 H (e i) (e j) : P.K)) =
      gadgetMatrix (fun i j => (twinnedDouble H (e i) (e j) : P.K)) k44 := by
    funext i j
    exact (k44_gadgetMatrix_twinned H e i j).symm
  exact graphMatrixStructuredTuringHard_congr P heq hN

/-- **The twinned double is hard on bipartite multigraphs.** For a real Hadamard
matrix `H` that fails the group condition, and any numbering `e` of the colours
of `M(H) = bip(H^±)`, the problem of `M(H)` on bipartite multigraphs is hard
under adaptive exact reductions, over every exact presentation. -/
theorem twinnedDouble_bipartiteGraphMatrixHard {q : ℕ} {H : Matrix (Fin q) (Fin q) ℤ}
    (hH : IsRealHadamard H) (hgc : ¬ GroupCondition H) {d n : ℕ} (P : Presentation d)
    (e : Fin n ≃ Colour q) :
    BipartiteGraphMatrixStructuredTuringHard (P.graphDomain n)
      (fun i j => (twinnedDouble H (e i) (e j) : P.K)) :=
  bipartiteGraphMatrixHard_of_gadget (P.graphDomain n) _ k44 k44Side (by decide) (by decide)
    k44_bipartite (twinnedDouble_gadget_hard hH hgc P e)

/-- **The example of order `48` is hard on bipartite multigraphs.** The problem
of `bip(H₁₂^±)`, the twinned double of the Paley matrix of order twelve, on
bipartite multigraphs is hard under adaptive exact reductions, over every exact
presentation and in any numbering of its `48` colours. -/
theorem paley_twinnedDouble_bipartiteGraphMatrixHard {d : ℕ} (P : Presentation d)
    (e : Fin 48 ≃ Colour 12) :
    BipartiteGraphMatrixStructuredTuringHard (P.graphDomain 48)
      (fun i j => (twinnedDouble paley (e i) (e j) : P.K)) :=
  twinnedDouble_bipartiteGraphMatrixHard paley_isRealHadamard not_groupCondition_paley P e

end SymPlGH.Paper.AllGraphs
