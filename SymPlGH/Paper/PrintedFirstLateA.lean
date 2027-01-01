module

public import SymPlGH.Paper.SyncPowerBlock
public import SymPlGH.Decision.Arithmetic.MixedUnit
public import SymPlGH.Paper.HadamardTwoCertificate.Certificate
public import SymPlGH.Paper.LoopGenerators.LoopGroupLengths
public import SymPlGH.Paper.Section46Companions
public import SymPlGH.Paper.TensorPowerRank
public import SymPlGH.Paper.Choices.TwoForms
public import SymPlGH.Paper.Witnesses.PrefixPolytime

/-!
# Printed statements of Sections 41 to 48, each as one theorem

Each theorem below states one numbered statement of the paper in full, clause by clause, as a
conjunction, and proves it from the theorems that state its clauses.

* `lemma_41_2_printed`: Lemma 41.2 (the value of the synchronised power).
* `lemma_43_5_printed`: Lemma 43.5 (the certificate for `H₂`).
* `lemma_44_7_printed`: Lemma 44.7 (derivations).
* `lemma_46_3_printed`: Lemma 46.3 (companions).
* `lemma_46_5_printed`: Lemma 46.5 (the rank of a sum of tensor powers).
* `theorem_47_1_printed`: Theorem 47.1 (what a normal form determines).
* `lemma_48_1_printed`: Lemma 48.1 (the prefix pairing).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.PrintedFirstLate

/-! ### Lemma 41.2 -/

section SyncPower

open PlanarCounting.Statement SymPlGH.Decision.Arithmetic SymPlGH.Decision.Replica

variable {N : ℕ}

/-- The power of `f` at the head of `(x, y)`, taken terminal by terminal, is the head value of
the torsion polynomial at `(f x, f y)`. -/
theorem powerValue_replicaHead {C : Type} [Fintype C] {n p : ℕ} (lam : Fin (p + 1) → ℕ)
    (f : (Fin n → C) → cycField N) (x y : Fin n → C) :
    powerValue lam f (fun t => replicaHead p (x t) (y t)) = mixedHead N lam (f x) (f y) := by
  rw [powerValue, mixedHead, Fin.prod_univ_castSucc]
  simp only [replicaHead_castSucc, replicaHead_last]

/-- **Lemma 41.2 (the value of the synchronised power).** Let `f` be the value of a gadget with
`n` terminals.
(a) The same graph is a gadget of the synchronised power, and its value is `pw(f)`: for a matrix
of the nonbipartite kind, and for a block of the bipartite kind with the same sides, where the
power of a function of the colours of the block is the power of the same function read on the
tuples of colours.
(b) For the list of exponents of Section 41 (`N` even) and all assignments `x, y` of colours to
the terminals, the head–tail difference of `pw(f)` is the torsion polynomial at `(f x, f y)`; so
`pw(f)` has the same entry at the head and at the tail iff `f x = 0`, or `f y = 0`, or
`f x / f y` is a root of unity.
(c) The power of `c f` is `∏ σ_{λ_i}(c)` times the power of `f`, and the power of `0` is `0`; so
values on one line have powers on one line. -/
theorem lemma_41_2_printed (hN : 0 < N) (he : Even N) :
    ((∀ {C : Type} [Fintype C] {d : ℕ} (lam : Fin d → ℕ) (D : Matrix C C (cycField N)) {n : ℕ}
        {V E : Type} [Fintype V] [Fintype E] (G : MultiGraph (Fin n ⊕ V) E),
        gadgetValue (syncPower lam D) G = powerValue lam (gadgetValue D G)) ∧
      (∀ {L R : Type} [Fintype L] [Fintype R] {d : ℕ}, 0 < d → ∀ (lam : Fin d → ℕ)
        (B : Matrix L R (cycField N)) {n : ℕ} {V E : Type} [Fintype V] [Fintype E]
        (G : MultiGraph (Fin n ⊕ V) E) (sort : Fin n ⊕ V → Fin 2),
        blockGadgetValue (blockSyncPower lam B) G sort = blockPower lam (blockGadgetValue B G sort)) ∧
      (∀ {L R : Type} [Fintype L] [Fintype R] {d n : ℕ} (lam : Fin d → ℕ)
        (f : (Fin n → L ⊕ R) → cycField N) (w : Fin n → (Fin d → L) ⊕ (Fin d → R)),
        blockPower lam f w = powerValue lam f (fun t i => tupleColour i (w t)))) ∧
    (∀ {C : Type} [Fintype C] {n : ℕ} (f : (Fin n → C) → cycField N) (x y : Fin n → C),
      powerValue (mixedExp N) f (fun t => replicaHead (mixedPrefix N) (x t) (y t)) -
          powerValue (mixedExp N) f (fun t => replicaTail (mixedPrefix N) (x t) (y t)) =
        mixedHead N (mixedExp N) (f x) (f y) - mixedHead N (mixedExp N) (f y) (f x) ∧
      (powerValue (mixedExp N) f (fun t => replicaHead (mixedPrefix N) (x t) (y t)) =
          powerValue (mixedExp N) f (fun t => replicaTail (mixedPrefix N) (x t) (y t)) ↔
        f x = 0 ∨ f y = 0 ∨ IsOfFinOrder (f x / f y))) ∧
    ((∀ {C : Type} [Fintype C] {d n : ℕ} (lam : Fin d → ℕ) (c : cycField N)
        (f : (Fin n → C) → cycField N),
        powerValue lam (fun x => c * f x) = fun w => (∏ i, cycTwist N (lam i) c) * powerValue lam f w) ∧
      (∀ {C : Type} [Fintype C] {d n : ℕ}, 0 < d → ∀ lam : Fin d → ℕ,
        powerValue lam (0 : (Fin n → C) → cycField N) = 0) ∧
      (∀ {C : Type} [Fintype C] {d n : ℕ} (lam : Fin d → ℕ) (f g : (Fin n → C) → cycField N),
        (∃ c : cycField N, g = fun x => c * f x) →
          ∃ c' : cycField N, powerValue lam g = fun w => c' * powerValue lam f w)) := by
  have hhead : ∀ {C : Type} [Fintype C] {n : ℕ} (f : (Fin n → C) → cycField N) (x y : Fin n → C),
      powerValue (mixedExp N) f (fun t => replicaTail (mixedPrefix N) (x t) (y t)) =
        mixedHead N (mixedExp N) (f y) (f x) := fun f x y => by
    simp only [replicaTail_eq]
    exact powerValue_replicaHead (mixedExp N) f y x
  have hmul : ∀ {C : Type} [Fintype C] {d n : ℕ} (lam : Fin d → ℕ) (c : cycField N)
      (f : (Fin n → C) → cycField N),
      powerValue lam (fun x => c * f x) = fun w => (∏ i, cycTwist N (lam i) c) * powerValue lam f w :=
    fun lam c f => by
      funext w
      simp only [powerValue, map_mul, Finset.prod_mul_distrib]
  refine ⟨⟨?_, ?_, fun _ _ _ => rfl⟩, fun f x y => ⟨?_, ?_⟩, hmul, fun hd lam => ?_, ?_⟩
  · intro C _ d lam D n V E _ _ G
    exact funext fun w => gadgetValue_syncPower lam D G w
  · intro L R _ _ d hd lam B n V E _ _ G sort
    exact funext fun w => blockGadgetValue_syncPower hd lam B G sort w
  · rw [powerValue_replicaHead, hhead]
  · rw [powerValue_replicaHead, hhead]
    exact detectsTorsion_mixedExp hN he (f x) (f y)
  · funext w
    exact Finset.prod_eq_zero (Finset.mem_univ ⟨0, hd⟩) (by simp)
  · rintro C _ d n lam f g ⟨c, rfl⟩
    exact ⟨_, hmul lam c f⟩

end SyncPower

/-! ### Lemma 43.5 -/

section HadamardTwo

open SymPlGH.Paper.HadamardTwoCertificate

/-- **Lemma 43.5 (the certificate for `H₂`).** Over a field of characteristic zero: (i) a
permutation of the sixteen classes leaves every given tensor unchanged iff it belongs to `O`;
(ii) `O` has 48 elements; (iii) it has 23 orbits on pairs of classes; (iv) the certified space is
the space of the tensors at two terminals unchanged by `O`; (v) its dimension is 23; (vi) every
head–tail difference vanishes on it. Moreover, for every graph with two marked vertices, planar
or not, and the four copies of `H₂` twisted by any automorphisms of a cyclotomic field, the
function of the two marked tuples obtained by summing the others lies in the certified space. -/
theorem lemma_43_5_printed (K : Type) [Field K] [CharZero K] :
    ((∀ σ : Equiv.Perm Cls, (∀ s ∈ givenTensors K, ∀ x, s.2 (fun i => σ (x i)) = s.2 x) ↔
      σ ∈ orthogonalGroup) ∧
    Nat.card orthogonalGroup = 48 ∧
    Nat.card (MulAction.orbitRel.Quotient orthogonalGroup (Fin 2 → Cls)) = 23 ∧
    certifiedSpace K = invariantSpace K ∧
    Module.finrank K (certifiedSpace K) = 23 ∧
    ∀ T ∈ certifiedSpace K, ∀ x y : ZMod 2 × ZMod 2,
      T ![SymPlGH.Decision.Replica.replicaHead 3 x.1 y.1, SymPlGH.Decision.Replica.replicaHead 3 x.2 y.2] =
        T ![SymPlGH.Decision.Replica.replicaTail 3 x.1 y.1,
          SymPlGH.Decision.Replica.replicaTail 3 x.2 y.2]) ∧
    (∀ (N : ℕ) (lam : Fin 4 → ℕ) {V E : Type} [Fintype V] [Fintype E]
      (G : PlanarCounting.Statement.MultiGraph (Fin 2 ⊕ V) E),
      gadgetValue (syncPower lam (hadamardTwo (N := N))) G ∈
        certifiedSpace (SymPlGH.Decision.Arithmetic.cycField N)) :=
  ⟨hadamardTwo_certificate K, fun _ lam _ _ _ _ G => syncPower_gadgetValue_mem_certifiedSpace lam G⟩

end HadamardTwo

/-! ### Lemma 44.7 -/

section Derivation

open SymPlGH.Decision.Loops SymPlGH.Decision.Loops.LoopGraph

/-- **Lemma 44.7 (loops with trivial image).** For a graph of jumps whose relations contain (G1) to (G3), a
vertex `b` with a spanning tree, the counts and the lattice of the rows:
(a) a loop at `b` is brought to the empty word by a derivation iff its count lies in the lattice,
so the count induces an isomorphism of the loop group at `b` onto `ℤ^{n_ret}` modulo the lattice;
(b) for at most `k` vertices and relations of length at most `ℓ`, a loop of length `L` at `b`
whose count lies in the lattice is brought to the empty word by at most `der(L)` steps. -/
theorem lemma_44_7_printed {g : LoopGraph} {b : Fin g.nv} (T : SpanTree g b) (hc : g.Checks) :
    ((∀ w : List g.Letter, g.Path b b w → ((∃ N, g.StepIn b b N w []) ↔ T.ct w ∈ T.rowLattice)) ∧
      ∃ φ : LoopGroup g b ≃* Multiplicative ((T.NT → ℤ) ⧸ T.rowLattice),
        ∀ (w : List g.Letter) (hw : g.Path b b w),
          φ (LoopGroup.mk w hw) = Multiplicative.ofAdd (QuotientAddGroup.mk (T.ct w))) ∧
    (∀ {k ℓ : ℕ}, g.nv ≤ k → 1 ≤ ℓ → (∀ r ∈ g.rels, r.length ≤ ℓ) →
      ∀ {w : List g.Letter}, g.Path b b w → T.ct w ∈ T.rowLattice →
        g.StepLe b b (der k ℓ w.length) w []) :=
  ⟨T.loopGroup_iso hc, by
    intro k ℓ hk hℓ1 hℓ w hw hin
    exact T.trivial_le_der hc hk hℓ1 hℓ hw hin⟩

end Derivation

/-! ### Lemma 46.3 -/

section Companions

open PlanarCounting.Statement SymPlGH.Paper SymPlGH.Paper.Example SymPlGH.Paper.Companions

variable {m : ℕ} {H : Matrix (Fin m) (Fin m) ℤ}

/-- **Lemma 46.3 (companions of the real Hadamard matrices).** Let `H` be a real Hadamard matrix of order `m`.
(i) For an even `ℓ ≥ 4`, a multiple of the orders of the phases and of the elements of `Ξ`: a
twinned Hadamard matrix of the nonbipartite kind whose Hadamard factor is the character table of
`Ξ` does not have the five values of the twinned double of `H`; one of the bipartite kind that has
them has `c^ℓ = 1`, two twins in every class of rows and of columns, Hadamard factor of order `m`,
and every element of `Ξ` of order at most two, so `m` is a power of two.
(ii) If `m = 2^k`, the twinned Sylvester block is of the bipartite kind, its Hadamard factor is the
character table of `𝔽₂^k`, and it has the values of the twinned double of `H` on every planar
graph.
Consequently a companion that is a character table exists iff `m` is a power of two. -/
theorem lemma_46_3_printed (hH : IsRealHadamard H) :
    (∀ {ℓ : ℕ}, 4 ≤ ℓ → Even ℓ →
      (∀ {q : ℕ} {M : Fin q → Fin q → Qbar} (T : TwinnedHadamard M) {Ξ : Type} [CommGroup Ξ]
        (σ : Fin T.order ≃ Ξ) (χ : Fin T.order ≃ (Ξ →* Qbarˣ)),
        (∀ i k, T.core i k = (χ i (σ k) : Qbar)) → (∀ x, orderOf (T.phase x) ∣ ℓ) →
        (∀ g : Ξ, orderOf g ∣ ℓ) → ¬ HasFiveValuesOfTwinnedDouble (Matrix.of M) H ℓ) ∧
      (∀ {l r : ℕ} {B : Fin l → Fin r → Qbar} (T : TwinnedHadamardBlock B) {Ξ : Type}
        [CommGroup Ξ] (σ : Fin T.order ≃ Ξ) (χ : Fin T.order ≃ (Ξ →* Qbarˣ)),
        (∀ i k, T.core i k = (χ i (σ k) : Qbar)) → (∀ x, orderOf (T.rowPhase x) ∣ ℓ) →
        (∀ y, orderOf (T.colPhase y) ∣ ℓ) → (∀ g : Ξ, orderOf g ∣ ℓ) →
        HasFiveValuesOfTwinnedDouble (blockTable (Matrix.of B)) H ℓ →
        T.scale ^ ℓ = 1 ∧ T.rowSize = 2 ∧ T.colSize = 2 ∧ T.order = m ∧ (∀ g : Ξ, g ^ 2 = 1) ∧
          ∃ k, m = 2 ^ k)) ∧
    (∀ {k : ℕ}, m = 2 ^ k →
      (∃ (σ : Fin (sylvesterTwinned k).order ≃ Multiplicative (Fin k → ZMod 2))
        (χ : Fin (sylvesterTwinned k).order ≃ (Multiplicative (Fin k → ZMod 2) →* Qbarˣ)),
        ∀ i j, (sylvesterTwinned k).core i j = (χ i (σ j) : Qbar)) ∧
      HasPlanarValuesOfTwinnedDouble (blockTable (Matrix.of (sylvesterBlock k))) H) ∧
    (HasCharacterTableCompanion H ↔ ∃ k, m = 2 ^ k) :=
  ⟨fun hℓ hev => lemma_46_3_i hH hℓ hev, fun hk => lemma_46_3_ii hH hk, lemma_46_3 hH⟩

end Companions

/-! ### Lemma 46.5 -/

section TensorRank

open Matrix Module Submodule SymPlGH.Paper.TensorPowerRank SymPlGH.Paper.Example

/-- **Lemma 46.5 (the rank of a sum of tensor powers).** For the matrix `R` with rows `r_x` and
the flattenings `T_n` of `∑_x r_x^{⊗ n}`:
(i) if `r_x = c_x u_{j(x)}` with nonzero pairwise nonproportional `u_1, …, u_k`, then for
`n ≥ max(1, k)` the rank of `T_n` is the dimension of the span of the `u_j` with `s_j(n) ≠ 0`;
(ii) `T_n` has the rank of `R` for infinitely many `n`, and for infinitely many even `n`;
(iii) if `R Θ Rᵀ = F`, then the rank of `F` is at most that of `R`, and at most that of `T_n` for
infinitely many even `n`;
(iv) the twinned double of the Paley matrix of order twelve has rank 24, and two of its rows that
are proportional are equal or opposite; if `R Θ Rᵀ` is that matrix, then `T_n` has rank at least
24 for every even `n ≥ 48`.
In (ii) "infinitely many" cannot be replaced by "all": the four vectors `(1,1,0,0)`,
`(1,-1,0,0)`, `(0,0,0,1)`, `(0,0,0,-1)` have a matrix of rank three, and `T_n` has rank at most
two at every odd `n`. -/
theorem lemma_46_5_printed :
    (∀ {R C ι : Type} [Fintype R] [Fintype C] [Fintype ι] [DecidableEq ι] {M : Matrix R C ℂ}
      {w : ι → C → ℂ} {c : R → ℂ} {κ : R → ι}, (∀ k, w k ≠ 0) →
      (∀ k k', k ≠ k' → ∀ a : ℂ, w k ≠ a • w k') → (∀ i, M i = c i • w (κ i)) →
      ∀ {n : ℕ}, 0 < n → Fintype.card ι ≤ n →
        (tensorPowerSum M n).rank = finrank ℂ (span ℂ (w '' {k | powerSum c κ n k ≠ 0}))) ∧
    (∀ {R C : Type} [Fintype R] [Fintype C] (M : Matrix R C ℂ),
      Set.Infinite {n : ℕ | (tensorPowerSum M n).rank = M.rank} ∧
        Set.Infinite {n : ℕ | Even n ∧ (tensorPowerSum M n).rank = M.rank}) ∧
    (∀ {R C : Type} [Fintype R] [Fintype C] {M : Matrix R C ℂ} {G : Matrix C C ℂ}
      {F : Matrix R R ℂ}, M * G * Mᵀ = F →
        F.rank ≤ M.rank ∧ Set.Infinite {n : ℕ | Even n ∧ F.rank ≤ (tensorPowerSum M n).rank}) ∧
    (paleyTwinnedDouble.rank = 24 ∧
      (∀ {x y : Colour 12} {a : ℂ}, paleyTwinnedDouble x = a • paleyTwinnedDouble y →
        paleyTwinnedDouble x = paleyTwinnedDouble y ∨
          paleyTwinnedDouble x = -paleyTwinnedDouble y) ∧
      ∀ {C : Type} [Fintype C] {M : Matrix (Colour 12) C ℂ} {G : Matrix C C ℂ},
        M * G * Mᵀ = paleyTwinnedDouble → ∀ {n : ℕ}, Even n → 48 ≤ n →
          24 ≤ (tensorPowerSum M n).rank) ∧
    (counterexample.rank = 3 ∧ ∀ {n : ℕ}, Odd n → (tensorPowerSum counterexample n).rank ≤ 2) :=
  ⟨fun hw₀ hw hM _ hn hm => rank_tensorPowerSum hw₀ hw hM hn hm,
    fun M => ⟨infinite_rank_tensorPowerSum_eq M, infinite_even_rank_tensorPowerSum_eq M⟩,
    fun h => ⟨rank_le_of_mul_mul_transpose_eq h, infinite_even_rank_le_tensorPowerSum h⟩,
    ⟨rank_paleyTwinnedDouble, fun h => paleyTwinnedDouble_rows_proportional h,
      fun h _ hn h48 => twentyFour_le_rank_tensorPowerSum h hn h48⟩,
    ⟨counterexample_rank, fun hn => counterexample_rank_tensorPowerSum_le hn⟩⟩

end TensorRank

/-! ### Theorem 47.1 -/

section Choices

open SymPlGH.Paper SymPlGH.Structure SymPlGH.Structure.Grid

/-- **Theorem 47.1 (what a block determines).** Let a nonbipartite or a bipartite block
have two normal forms `F` and `F'`.
(a) The twin classes (the classes of proportional rows, and of proportional columns, of the
block), the partition of the twin classes of each side into the sets with one bit vector, the
partition into the sets with one index, and the numbers `e` of bits and `m` (the order of the
Hadamard factor) are the same for `F` and `F'`.
(b) There are a permutation `σ` of the bits and translations `u, u'` such that a class of rows
with bit vector `s` in `F` has `σ(s) + u` in `F'` and a class of columns with `s'` has
`σ(s') + u'`; for a nonbipartite block `u = u'`. -/
theorem theorem_47_1_printed :
    (∀ {q : ℕ} {A : Fin q → Fin q → ℂ} (F F' : NormalForm A),
      ((∀ x x', RowsProportional A x x' ↔
          (F.colour x).1 = (F.colour x').1 ∧ (F.colour x).2.1 = (F.colour x').2.1) ∧
        (∀ x x', ((F.colour x).1 = (F.colour x').1 ∧ (F.colour x).2.1 = (F.colour x').2.1) ↔
          ((F'.colour x).1 = (F'.colour x').1 ∧ (F'.colour x).2.1 = (F'.colour x').2.1)) ∧
        (∀ x x', (F.colour x).1 = (F.colour x').1 ↔ (F'.colour x).1 = (F'.colour x').1) ∧
        (∀ x x', (F.colour x).2.1 = (F.colour x').2.1 ↔ (F'.colour x).2.1 = (F'.colour x').2.1) ∧
        F.bits = F'.bits ∧ F.order = F'.order) ∧
      ∃ (σ : Fin F.bits ≃ Fin F'.bits) (b : Fin F'.bits → Fin 2),
        ∀ x j, (F'.colour x).1 (σ j) = (F.colour x).1 j + b (σ j)) ∧
    (∀ {l r : ℕ} {A : Fin l → Fin r → ℂ} (F F' : BipartiteNormalForm A),
      ((∀ x x', RowsProportional A x x' ↔
          (F.rowColour x).1 = (F.rowColour x').1 ∧ (F.rowColour x).2.1 = (F.rowColour x').2.1) ∧
        (∀ y y', RowsProportional (transposeTable A) y y' ↔
          (F.colColour y).1 = (F.colColour y').1 ∧ (F.colColour y).2.1 = (F.colColour y').2.1) ∧
        (∀ x x', ((F.rowColour x).1 = (F.rowColour x').1 ∧
            (F.rowColour x).2.1 = (F.rowColour x').2.1) ↔
          ((F'.rowColour x).1 = (F'.rowColour x').1 ∧
            (F'.rowColour x).2.1 = (F'.rowColour x').2.1)) ∧
        (∀ y y', ((F.colColour y).1 = (F.colColour y').1 ∧
            (F.colColour y).2.1 = (F.colColour y').2.1) ↔
          ((F'.colColour y).1 = (F'.colColour y').1 ∧
            (F'.colColour y).2.1 = (F'.colColour y').2.1)) ∧
        (∀ x x', (F.rowColour x).1 = (F.rowColour x').1 ↔ (F'.rowColour x).1 = (F'.rowColour x').1) ∧
        (∀ y y', (F.colColour y).1 = (F.colColour y').1 ↔ (F'.colColour y).1 = (F'.colColour y').1) ∧
        (∀ x x', (F.rowColour x).2.1 = (F.rowColour x').2.1 ↔
          (F'.rowColour x).2.1 = (F'.rowColour x').2.1) ∧
        (∀ y y', (F.colColour y).2.1 = (F.colColour y').2.1 ↔
          (F'.colColour y).2.1 = (F'.colColour y').2.1) ∧
        F.bits = F'.bits ∧ F.order = F'.order) ∧
      ∃ (σ : Fin F.bits ≃ Fin F'.bits) (b b' : Fin F'.bits → Fin 2),
        (∀ x j, (F'.rowColour x).1 (σ j) = (F.rowColour x).1 j + b (σ j)) ∧
          ∀ y j, (F'.colColour y).1 (σ j) = (F.colColour y).1 j + b' (σ j)) :=
  ⟨fun F F' => ⟨⟨F.rowsProportional_iff_colour, F.class_iff F', F.bits_eq_iff F', F.index_eq_iff F',
      F.bits_eq F', F.order_eq F'⟩, F.exists_bits_affine F'⟩,
    fun F F' => ⟨⟨F.rowsProportional_iff_rowColour, F.colsProportional_iff_colColour,
      F.rowClass_iff F', F.colClass_iff F', F.rowBits_eq_iff F', F.colBits_eq_iff F',
      F.rowIndex_eq_iff F', F.colIndex_eq_iff F', F.bits_eq F', F.order_eq F'⟩,
      F.exists_bits_affine F'⟩⟩

end Choices

/-! ### Lemma 48.1 -/

section Prefix

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Paper.Witnesses

/-- **Lemma 48.1 (the prefix lemma).** Let the depth `L` be given in unary by a polynomial-time
program `Lp`, and the imbalance `imb(p)` of every string of at most `L` bits by a polynomial-time
program `Fp`, with `imb(p) = imb(p0) + imb(p1)` for every string of fewer than `L` bits. Then the
witnesses `(p, k)`, `p` a leaf and `0 ≤ k < |imb(p)|`, each with the sign of `imb(p)`, have a
direct pairing, and their imbalance is `imb` at the empty string. -/
theorem lemma_48_1_printed {X : Type} {eX : BitEncoding X} [Inhabited X]
    (Fp : Program (X × List Bool) ℤ (prodBitEncoding eX pathBits) intBitEncoding)
    (Lp : Program X (List Unit) eX levelBits)
    (hadd : ∀ x, Additive (readAt Fp x) (Lp.run x).length) :
    Nonempty (DirectPairing eX witnessBits (prefixWitnesses Fp Lp true) (prefixWitnesses Fp Lp false)) ∧
      ∀ x, imbalance (prefixWitnesses Fp Lp true x) (prefixWitnesses Fp Lp false x) = readAt Fp x [] :=
  ⟨⟨prefixDirectPairing Fp Lp hadd⟩, fun x => imbalance_leafWitnesses (hadd x)⟩

end Prefix

end SymPlGH.Paper.PrintedFirstLate
