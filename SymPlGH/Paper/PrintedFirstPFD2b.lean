module

public import SymPlGH.Structure.Rectangular.SortedUnaryTest
public import SymPlGH.Paper.Section27NetworkFactors
public import SymPlGH.Hardness.Sorted.CyclesScalar
public import SymPlGH.Paper.Standalone.CSPHard.Main
public import SymPlGH.Hardness.Sorted.SortedNecessityClosed

/-!
# Printed statements of Sections 26 to 28, each as one theorem

Each theorem below states one numbered statement of the paper in full, clause by clause, as a
conjunction, and proves it from the theorems that state its clauses.

* `theorem_26_1_printed`: Theorem 26.1 (the test at one terminal).
* `lemma_27_7_printed`: Lemma 27.7 (one edge).
* `lemma_27_9_printed`: Lemma 27.9 (the coefficients).
* `corollary_27_11_printed`: Corollary 27.11 (products).
* `lemma_27_12_printed`: Lemma 27.12 (each factor is a matchgate).
* `theorem_28_1_printed`: Theorem 28.1 (no pump).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.PrintedFirstPFD2

/-! ### Theorem 26.1 -/

section OneTerminal

open SymPlGH.Assembly SymPlGH.FiniteType PlanarCounting.Statement SymPlGH.GHStatement

/-- **Theorem 26.1 (the test at one terminal)**, as printed. If the problem of a twinned Hadamard
matrix `D` (a sheet: a periodic lift in its own mode) is not `#P`-hard, then every one-terminal
value of `D` (the value of a plane gadget with one left terminal, of any degree, not necessarily
connected) is torsion: any two of its nonzero entries have a quotient of finite order. For the
nonbipartite kind the terminal is any vertex; for the bipartite kind it is on the left. -/
theorem theorem_26_1_printed :
    (∀ {q : ℕ} (P : Presentation q), (EdgeProblem.ordinary P).IsSheet →
      ¬ IsTuringHard (EdgeProblem.ordinary P).member.2 →
      ∀ f ∈ ordinaryMarkedTensors (Matrix.of P.interaction.table) 1, SymPlGH.HasTorsionRatios f) ∧
    (∀ {l r : ℕ} (F : ExactFieldPresentation) (B : Fin l → Fin r → F.K),
      (EdgeProblem.sorted F B).IsSheet → ¬ IsTuringHard (EdgeProblem.sorted F B).member.2 →
      ∀ f ∈ sortedMarkedTensors (Matrix.of B) (fun _ : Fin 1 => (0 : Fin 2)),
        SymPlGH.HasTorsionRatios f) :=
  ⟨fun P sheet notHard => SymPlGH.Structure.Rectangular.unaryTestOfNonhard (.ordinary P) sheet
      notHard,
    fun F B sheet notHard => SymPlGH.Structure.Rectangular.unaryTestOfNonhard (.sorted F B) sheet
      notHard⟩

end OneTerminal

/-! ### Lemmas 27.7 and 27.9, Corollary 27.11 -/

section Networks

open MvPolynomial PlanarHom.Boolean SymPlGH.Hardness.Sorted SymPlGH.Hardness.Sorted.Cycles
open scoped Classical

/-- **Lemma 27.7 (one edge; a criterion; a simple cycle)**, as printed. Let `Z` be the polynomial of a plane network `N`
whose constraints are in general position (`NormalFn`), each constraint function the Walsh
transform of a member of a plane class `K`.
(i) For each edge `a` there are polynomials `d ≠ 0`, `c`, `Y_g`, `Y'_g` in the indeterminates of
the other edges with `d Z = c ∏_g (Y_g + Y'_g z_{a g})^{e_g}`; hence a prime factor of `Z` that
involves `z_{a g}` has degree one in it, involves no other indeterminate of `a`, has multiplicity
`e_g` in `Z`, and is the only prime factor that involves `z_{a g}` (up to associates).
(ii) For a polynomial `P` and two of its indeterminates `u ≠ v`: if some substitution of numbers
for the other indeterminates turns `P` into `c (a + b u v)^k` with `c, a, b ≠ 0` and `k ≥ 1`,
then one prime factor of `P` involves both `u` and `v`.
(iii) For a simple cycle `Y` of the network and a variable `x₀` on it there are nonzero numbers
`μ_g` with `Z(s) = Z(s') ∏_i (1 + μ_{g(i)} ∏_{ε ∈ Y} s_{ε, g(i)})` for all `s` vanishing at the
edges off `Y` that meet a vertex of `Y` other than `x₀`, where `s'` is `s` with the value `0` at
the edges of `Y`; hence for two distinct edges of one simple cycle and every group `g` one prime
factor of `Z` involves `z_{ε g}` and `z_{ε' g}`. -/
theorem lemma_27_7_printed_core :
    (∀ {e : ℕ} {G : Type} [Fintype G] {group : Fin e → G} {Lk Cn V : Type} [Fintype Lk]
      [Fintype Cn] [Fintype V] [DecidableEq Lk] {K : PlaneClass group}, 0 < e →
      ∀ (N : Net Lk Cn V) (_ : PlaneNet N) (A : (c : Cn) → (Fin (N.ar c) → Cube e) → ℂ),
        (∀ c, ∃ Q ∈ K.mem (N.ar c), A c = fun α => walshL (List.ofFn α) Q) →
        (∀ c, NormalFn group (N.ar c) (A c)) → ∀ a : Lk,
        OneEdgeForm (fiberCount group) (N.Z group A) a ∧
          ∀ {F : MvPolynomial (Lk × G) ℂ}, Prime F → F ∣ N.Z group A →
            ∀ {g : G}, degreeOf (a, g) F ≠ 0 →
              degreeOf (a, g) F = 1 ∧ (∀ g', g' ≠ g → degreeOf (a, g') F = 0) ∧
                F ^ fiberCount group g ∣ N.Z group A ∧
                ¬ F ^ (fiberCount group g + 1) ∣ N.Z group A ∧
                ∀ F', Prime F' → F' ∣ N.Z group A → degreeOf (a, g) F' ≠ 0 → Associated F F') ∧
    (∀ {σ K : Type} [Field K] [DecidableEq σ] {Z : MvPolynomial σ K} {u v : σ}, u ≠ v →
      ∀ (s : σ → K) {c A B : K} {m : ℕ}, 0 < m → c ≠ 0 → A ≠ 0 → B ≠ 0 →
        (∀ x y : K,
          eval (Function.update (Function.update s u x) v y) Z = c * (A + B * x * y) ^ m) →
        ∃ P, Prime P ∧ P ∣ Z ∧ degreeOf u P ≠ 0 ∧ degreeOf v P ≠ 0) ∧
    (∀ {e : ℕ} {G Lk Cn V : Type} [Fintype Lk] [Fintype Cn] [Fintype V] {N : Net Lk Cn V}
      {group : Fin e → G} {A : (c : Cn) → (Fin (N.ar c) → Cube e) → ℂ},
      (∀ c, NormalFn group (N.ar c) (A c)) →
      ∀ (Y : N.Cycle),
        (∀ {t0 : Fin Y.k} {v0 : V}, Y.vtx t0 = .inr v0 →
          ∃ lam : G → ℂ, (∀ g, lam g ≠ 0) ∧ ∀ s : Lk × G → ℂ,
            (∀ d, Y.Touch t0 d → ∀ h, s (d, h) = 0) →
            eval s (N.Z group A) =
              eval (fun w => if w.1 ∈ Y.links then 0 else s w) (N.Z group A) *
                ∏ i, (1 + lam (group i) * ∏ t, s (Y.lnk t, group i))) ∧
        ∀ {t1 t2 : Fin Y.k}, t1 ≠ t2 → ∀ {g : G}, (∃ i, group i = g) →
          Linked (N.Z group A) g (Y.lnk t1) (Y.lnk t2)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro e G _ group Lk Cn V _ _ _ _ K he N P A hQ hA a
    refine ⟨SymPlGH.Paper.NetworkFactors.oneEdgeForm he N P A hQ hA a, ?_⟩
    intro F hF hFZ g hg
    exact SymPlGH.Paper.NetworkFactors.prime_factor he N P A hQ hA a hF hFZ hg
  · intro σ K _ _ Z u v huv s c A B m hm hc hA hB h
    exact linked_of_eval huv s hm hc hA hB h
  · intro e G Lk Cn V _ _ _ N group A hA Y
    refine ⟨fun h0 => Net.eval_cycle hA Y h0, ?_⟩
    intro t1 t2 h12 g hg
    exact Net.linked_of_cycle hA Y h12 hg

/-- **Lemma 27.9 (which coefficients vanish)**, as printed. For a factorisation of the polynomial of a
network whose constraints are in general position, for every group `g` and every set `S` of
edges: `L_g[S] ≠ 0` if and only if `S` is even; and `L_g[S]^{e_g} = w(η_{g,S})`, the weight of
the labelling `η_{g,S}`. -/
theorem lemma_27_9_printed :
    ∀ {e : ℕ} {G Lk Cn V : Type} [Fintype Lk] [Fintype Cn] [Fintype V] {N : Net Lk Cn V}
      {group : Fin e → G} {A : (c : Cn) → (Fin (N.ar c) → Cube e) → ℂ},
      (∀ c, NormalFn group (N.ar c) (A c)) →
      ∀ (F : N.Factorization group A) (g : Net.Grp group) (S : Finset Lk),
        ((F.L g).coeff (eS g.1 S) ≠ 0 ↔ N.EvenSet S) ∧
          (F.L g).coeff (eS g.1 S) ^ mult group g.1 = N.wt A (etaS group g.1 S) := by
  intro e G Lk Cn V _ _ _ N group A hA F g S
  exact ⟨Net.Factorization.coeff_ne_zero_iff hA F g S, Net.Factorization.coeff_pow_eq F g S⟩

/-- **Corollary 27.11 (closed networks cannot tell `Q` from `Q̃`)**, as printed. For every network whose constraints are in
general position, with a factorisation `F` and the factorisations `F₁ c` of the one-constraint
networks:
(i) for every even set `S` of edges, `L_g[S] = ∏_c φ_{c,g}(S|_c)`, where `S|_c` is the set of the
legs of `c` in `S`;
(ii) the network polynomial does not change when the function of each constraint is replaced by
the product `∏_i φ_{c,g(i)}` of its factors. -/
theorem corollary_27_11_printed :
    ∀ {e : ℕ} {G Lk Cn V : Type} [Fintype Lk] [Fintype Cn] [Fintype V] {N : Net Lk Cn V}
      {group : Fin e → G} {A : (c : Cn) → (Fin (N.ar c) → Cube e) → ℂ},
      (∀ c, NormalFn group (N.ar c) (A c)) →
      ∀ (F : N.Factorization group A)
        (F₁ : (c : Cn) → (oneNet (N.ar c)).Factorization group fun _ => A c),
        (∀ (g : Net.Grp group) (S : Finset Lk), N.EvenSet S →
          (F.L g).coeff (eS g.1 S) = ∏ c, phi (F₁ c) g (N.restr c S)) ∧
        N.Z group A = N.Z group fun c => prodFn (F₁ c) := by
  intro e G Lk Cn V _ _ _ N group A hA F F₁
  exact ⟨fun g S hS => Net.Factorization.coeff_eq_prod hA F F₁ g S hS,
    Net.Factorization.Z_eq_prodFn hA F F₁⟩

end Networks

/-! ### Lemma 27.12 -/

section Matchgate

open SymPlGH.Hardness.Sorted SymPlGH.Hardness.Sorted.Cycles
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.IsingProbes
open PlanarHom.Boolean (Cube)
open SymPlGH.Paper.Standalone SymPlGH.Paper.Standalone.CSPHard
open scoped ComplexConjugate

/-- **Lemma 27.12 (each factor is a matchgate)**, as printed, in the setting of Section 27: a
signature set `atoms` on `𝔽₂ᵉ`, `e ≥ 1`, over a number field closed under complex conjugation,
closed under conjugate mirror images, with a tied Ising family (`frame`, the irreducible
component of the closure of the binary gadget values through `J`), the groups `grp` being those
of the family. The extended gadget values are the members of the plane class of the frame. If
`Pl-#CSP(atoms)` is not `#P`-hard, then for every extended gadget value `Q` in general position
(`Ŵ Q (0, …, 0) = 1`, and at tied labels `Ŵ Q` is nonzero exactly at the even tuples) and every
group `g`, the function `φ_g` of the factorisation of the one-constraint network of `Q`
satisfies the matchgate identities. -/
theorem lemma_27_12_printed {e d : ℕ} (F : ExactFieldPresentation) (cube : Fin d ≃ Cube e)
    (atoms : List (SymPlGH.Statement.Signature F.K d)) (he : 0 < e)
    (hS : ∀ z ∈ coeffField F, conj z ∈ coeffField F) (mirror : MirrorClosed F cube atoms)
    {m : ℕ} (grp : Fin e → Fin m) (frame : TiedBinaryFrame grp F.K)
    (hframe : frame.matrices = frameZero F (atomTensors F cube atoms))
    (notHard : ¬ SymPlGH.Statement.IsTuringHard (cspPresentation F atoms)) :
    ∀ (n : ℕ), ∀ Q ∈ (PlaneClass.ofFrame F (atomTensors F cube atoms) hS
        (fun hf => atomTensors_val F cube atoms hf) frame hframe).mem n,
      (∀ as : List (Cube e), as.length = n → (∀ x ∈ as, IsConst grp x) →
        (walshL as Q ≠ 0 ↔ listSum as = cube0)) →
      walshL (List.replicate n cube0) Q = 1 →
      ∀ F₁ : (oneNet n).Factorization grp (fun _ => walshFn n Q),
        ∀ g, SymPlGH.Bridge.CaiFuMatchgateIdentities (phi F₁ g) := by
  intro n Q hQ hev hone F₁ g
  let pal := atomTensors F cube atoms
  have hpal : ∀ {n : ℕ} {f : Cycles.Tensor e}, f ∈ pal n → ∀ l : List (Cube e), l.length = n →
      f l ∈ coeffField F := fun hf => atomTensors_val F cube atoms hf
  let C := PlaneClass.ofFrame F pal hS hpal frame hframe
  have base := baseAccessTo_of_atoms (cspPresentation F atoms) he F pal cube
    (csp_atom_access F cube atoms mirror) hS hpal grp frame hframe
  exact matchgate_extraction_to (cspPresentation F atoms) notHard grp C pal
    (fun _ _ => Iff.rfl) F rfl cube (fun _ => base) (cut_binaries C) n Q hQ hev hone F₁ g

end Matchgate

/-! ### Theorem 28.1 -/

section NoPump

open SymPlGH.Assembly SymPlGH.FiniteType PlanarCounting.Statement SymPlGH.GHStatement

/-- **Theorem 28.1 (a pump on the left gives hardness)**, as printed. If a bipartite twinned Hadamard matrix `D` (a periodic
lift of the complex image of `B`, with full period `P.period`) has a pump on its left side — a
two-terminal value (a connected plane gadget with two distinct left terminals of degree exactly
the period) that is a nonzero multiple of a real entrywise nonnegative positive semidefinite
matrix with two distinct positive eigenvalues — then its problem is `#P`-hard. -/
theorem theorem_28_1_printed :
    ∀ {l r : ℕ} (F : ExactFieldPresentation) (B : Fin l → Fin r → F.K)
      (P : PeriodicLift fun x y => F.complexEmbedding (B x y)),
      (∃ t ∈ sortedExactTables (Matrix.of B) P.period,
        ∃ (N : Matrix (Fin l) (Fin l) ℝ) (c : ℂ), c ≠ 0 ∧ IsPump N ∧
          t.map F.complexEmbedding = c • N.map Complex.ofReal) →
      IsTuringHard (EdgeProblem.sorted F B).member.2 := by
  intro l r F B P pump
  by_contra notHard
  exact SymPlGH.Hardness.Sorted.sortedNoPump F B P notHard pump

end NoPump

end SymPlGH.Paper.PrintedFirstPFD2
