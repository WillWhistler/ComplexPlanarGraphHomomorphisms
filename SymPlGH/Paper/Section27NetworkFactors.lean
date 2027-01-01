module

public import SymPlGH.Hardness.Sorted.CyclesAugMain
public import SymPlGH.Hardness.Sorted.CutBinariesProof

/-!
# The network polynomial factors (Theorem 27.6 and Lemma 27.7(i))

Theorem 27.6 and Lemma 27.7(i) of the paper, for every plane network over a plane class whose
constraints are in general position. Every plane class has cut binaries (`Cycles.cut_binaries`),
and the network polynomial of normalized constraints has constant term `1`
(`Cycles.Net.constantCoeff_Z`), so neither is a hypothesis here.

* `factorization`: Theorem 27.6, the factorization `Z = ∏_g L_g ^ e_g`.
* `Z_ne_zero`: the network polynomial is not zero.
* `oneEdgeForm`: Lemma 27.7(i), the one-edge form `d Z = c ∏_g (A_g + B_g z_{εg}) ^ e_g` at every
  edge.
* `prime_factor`: Lemma 27.7(i), the consequences for a prime factor of `Z` that involves
  `z_{εg}`.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.NetworkFactors

open MvPolynomial PlanarHom.Boolean SymPlGH.Hardness.Sorted SymPlGH.Hardness.Sorted.Cycles
open scoped Classical

variable {e : ℕ} {G : Type} [Fintype G] {group : Fin e → G}
variable {Lk Cn V : Type} [Fintype Lk] [Fintype Cn] [Fintype V] [DecidableEq Lk]

/-- **Theorem 27.6**: the polynomial of every plane network whose constraints are in general
position factors as `∏_g L_g ^ e_g`, with `L_g` of constant term `1`, of degree at most one in each
indeterminate of the group `g` and free of the indeterminates of the other groups. -/
theorem factorization_core {K : PlaneClass group} (he : 0 < e) (N : Net Lk Cn V) (P : PlaneNet N)
    (A : (c : Cn) → (Fin (N.ar c) → Cube e) → ℂ)
    (hQ : ∀ c, ∃ Q ∈ K.mem (N.ar c), A c = fun α => walshL (List.ofFn α) Q)
    (hA : ∀ c, NormalFn group (N.ar c) (A c)) : Nonempty (N.Factorization group A) :=
  nonempty_factorization (cut_binaries K) he N P A hQ hA

omit [Fintype G] [DecidableEq Lk] in
/-- The polynomial of a network whose constraints are normalized is not zero (its constant term
is `1`). -/
theorem Z_ne_zero (N : Net Lk Cn V) {A : (c : Cn) → (Fin (N.ar c) → Cube e) → ℂ}
    (hA : ∀ c, NormalFn group (N.ar c) (A c)) : N.Z group A ≠ 0 := fun h => by
  have h1 : constantCoeff (N.Z group A) = 1 := N.constantCoeff_Z hA
  rw [h, map_zero] at h1
  exact zero_ne_one h1

/-- **Lemma 27.7(i)**, the one-edge form: for each edge `a` of a plane network whose constraints
are in general position there are polynomials `d ≠ 0`, `c`, `A_g`, `B_g` free of the
indeterminates of `a` with `d Z = c ∏_g (A_g + B_g z_{ag}) ^ e_g`. -/
theorem oneEdgeForm {K : PlaneClass group} (he : 0 < e) (N : Net Lk Cn V) (P : PlaneNet N)
    (A : (c : Cn) → (Fin (N.ar c) → Cube e) → ℂ)
    (hQ : ∀ c, ∃ Q ∈ K.mem (N.ar c), A c = fun α => walshL (List.ofFn α) Q)
    (hA : ∀ c, NormalFn group (N.ar c) (A c)) (a : Lk) :
    OneEdgeForm (fiberCount group) (N.Z group A) a :=
  N.oneEdgeForm P A hQ (cut_binaries K) he (Z_ne_zero N hA) a

/-- **Lemma 27.7(i)**, the prime factors: a prime factor of the polynomial of a plane network
whose constraints are in general position that involves `z_{ag}` has degree one in it, involves
no other indeterminate of `a`, has multiplicity `e_g`, and is the only prime factor, up to
associates, that involves `z_{ag}`. -/
theorem prime_factor {K : PlaneClass group} (he : 0 < e) (N : Net Lk Cn V) (P : PlaneNet N)
    (A : (c : Cn) → (Fin (N.ar c) → Cube e) → ℂ)
    (hQ : ∀ c, ∃ Q ∈ K.mem (N.ar c), A c = fun α => walshL (List.ofFn α) Q)
    (hA : ∀ c, NormalFn group (N.ar c) (A c)) (a : Lk) {F : MvPolynomial (Lk × G) ℂ}
    (hF : Prime F) (hFZ : F ∣ N.Z group A) {g : G} (hg : degreeOf (a, g) F ≠ 0) :
    degreeOf (a, g) F = 1 ∧ (∀ g', g' ≠ g → degreeOf (a, g') F = 0) ∧
      F ^ fiberCount group g ∣ N.Z group A ∧ ¬ F ^ (fiberCount group g + 1) ∣ N.Z group A ∧
      ∀ F', Prime F' → F' ∣ N.Z group A → degreeOf (a, g) F' ≠ 0 → Associated F F' :=
  prime_factor_of_oneEdgeForm (Z_ne_zero N hA) (oneEdgeForm he N P A hQ hA a) hF hFZ hg

end SymPlGH.Paper.NetworkFactors
