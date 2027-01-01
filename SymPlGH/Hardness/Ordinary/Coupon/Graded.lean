module

public import SymPlGH.Hardness.Ordinary.ResidualLift
public import SymPlGH.Problem.Ordinary.OrdinaryHadamardCup

/-!
# Approximable class tensors with phase exponents at the marks

Lemma 38.1 (the gauged palette: odd and even ports,
loops at a vertex, passages), Section 6.

A **graded actual class tensor** at `n` marks with exponents `e` is a class
tensor `A` such that, for an ordered plane graph value `f` of the edge, the
physical value is `c · ∏_j β(x_j)^{e_j} · A(cl ∘ x)`. `gradedApprox P L n e`
is the closure of the scalar multiples of these. It contains the
approximable even tensors at the zero exponents and conversely
(`gradedApprox_zero_iff`), and it is closed under the plane operations:

* `gradedApprox.juxt`: disjoint placement, exponents concatenated;
* `gradedApprox.cap`: the first two marks summed into one inner vertex; the
  class sum carries the moment of the joint exponent (`classMoment`);
* `gradedApprox.merge`: a final block of marks identified with one mark,
  whose exponent is the sum;
* `gradedApprox.reindex`, `rotate`, `rotateBlocks`, `reflect`: plane
  reorderings;
* `gradedApprox.loop`: a loop at a mark (exponent plus two; the diagonal
  of the core is one);
* exponents only matter modulo the period (`gradedApprox.mod`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Hardness.Ordinary.Coupon

open SymPlGH.Assembly SymPlGH.FiniteType PlanarCounting.Statement SymPlGH.GHStatement SymPlGH
  Filter Topology
open scoped BigOperators ComplexConjugate

variable {q : ℕ} {P : Presentation q} {L : OrdLift P}

/-- The phase weight of physical colours at the marks. -/
def phaseWeight (L : OrdLift P) {n : ℕ} (e : Fin n → ℕ) (x : Fin n → Fin q) : ℂ :=
  ∏ j, L.rowPhase (x j) ^ e j

/-- **Graded actual class tensors** with exponents `e`. -/
def gradedActual (P : Presentation q) (L : OrdLift P) (n : ℕ) (e : Fin n → ℕ) :
    Set ((Fin n → Fin L.order) → ℂ) :=
  {A | ∃ f ∈ ordinaryMarkedTensors (edge P) n, ∃ c : ℂ, c ≠ 0 ∧ ∀ x : Fin n → Fin q,
    P.field.complexEmbedding (f x) = c * phaseWeight L e x * A (fun i => L.rowClass (x i))}

/-- Scalar multiples of graded actual class tensors. -/
def gradedScaled (P : Presentation q) (L : OrdLift P) (n : ℕ) (e : Fin n → ℕ) :
    Set ((Fin n → Fin L.order) → ℂ) :=
  {T | ∃ c : ℂ, ∃ A ∈ gradedActual P L n e, T = fun x => c * A x}

/-- **Approximable graded class tensors**: the closure of the scaled graded
actual tensors. -/
def gradedApprox (P : Presentation q) (L : OrdLift P) (n : ℕ) (e : Fin n → ℕ) :
    Set ((Fin n → Fin L.order) → ℂ) :=
  closure (gradedScaled P L n e)

/-- Every graded actual tensor is graded approximable. -/
theorem gradedActual.scaled {n : ℕ} {e : Fin n → ℕ} {A : (Fin n → Fin L.order) → ℂ}
    (hA : A ∈ gradedActual P L n e) : A ∈ gradedApprox P L n e :=
  subset_closure ⟨1, A, hA, by funext x; simp⟩

/-- A continuous map sending graded scaled tensors to graded scaled tensors sends graded
    approximable tensors to graded approximable tensors. -/
theorem gradedApprox.map {n m : ℕ} {e : Fin n → ℕ} {e' : Fin m → ℕ}
    {Φ : ((Fin n → Fin L.order) → ℂ) → ((Fin m → Fin L.order) → ℂ)} (hΦ : Continuous Φ)
    (hG : Set.MapsTo Φ (gradedScaled P L n e) (gradedScaled P L m e'))
    {T : (Fin n → Fin L.order) → ℂ} (hT : T ∈ gradedApprox P L n e) : Φ T ∈ gradedApprox P L m e' :=
  map_mem_closure hΦ hT hG

/-- A continuous binary operation preserving graded scaled tensors preserves graded approximable
    tensors. -/
theorem gradedApprox.map₂ {n m k : ℕ} {e : Fin n → ℕ} {e' : Fin m → ℕ} {e'' : Fin k → ℕ}
    {Φ : ((Fin n → Fin L.order) → ℂ) → ((Fin m → Fin L.order) → ℂ) → ((Fin k → Fin L.order) → ℂ)}
    (hΦ : Continuous (Function.uncurry Φ))
    (hG : ∀ T ∈ gradedScaled P L n e, ∀ U ∈ gradedScaled P L m e', Φ T U ∈ gradedScaled P L k e'')
    {T : (Fin n → Fin L.order) → ℂ} (hT : T ∈ gradedApprox P L n e)
    {U : (Fin m → Fin L.order) → ℂ} (hU : U ∈ gradedApprox P L m e') :
    Φ T U ∈ gradedApprox P L k e'' :=
  map_mem_closure₂ hΦ hT hU hG

/-- A scalar multiple of a graded approximable tensor is graded approximable. -/
theorem gradedApprox.smul {n : ℕ} {e : Fin n → ℕ} {T : (Fin n → Fin L.order) → ℂ}
    (hT : T ∈ gradedApprox P L n e) (d : ℂ) : (fun x => d * T x) ∈ gradedApprox P L n e := by
  refine gradedApprox.map (Φ := fun T x => d * T x) (by fun_prop) ?_ hT
  rintro _ ⟨c, A, hA, rfl⟩
  exact ⟨d * c, A, hA, by funext x; ring⟩

/-- A pointwise limit of graded approximable tensors is graded approximable. -/
theorem gradedApprox.of_tendsto {n : ℕ} {e : Fin n → ℕ} {S : ℕ → (Fin n → Fin L.order) → ℂ}
    (hS : ∀ k, S k ∈ gradedApprox P L n e) {T : (Fin n → Fin L.order) → ℂ}
    (lim : ∀ x, Tendsto (fun k => S k x) atTop (𝓝 (T x))) : T ∈ gradedApprox P L n e :=
  isClosed_closure.mem_of_tendsto (tendsto_pi_nhds.mpr lim) (Eventually.of_forall hS)

/-- A tensor equal to a graded approximable tensor is graded approximable. -/
theorem gradedApprox.congr {n : ℕ} {e : Fin n → ℕ} {T U : (Fin n → Fin L.order) → ℂ}
    (hT : T ∈ gradedApprox P L n e) (h : ∀ x, T x = U x) : U ∈ gradedApprox P L n e := by
  rwa [← funext h]

/-- Graded approximability is stable under rewriting the exponents by an equality. -/
theorem gradedApprox.congr_exp {n : ℕ} {e e' : Fin n → ℕ} {T : (Fin n → Fin L.order) → ℂ}
    (hT : T ∈ gradedApprox P L n e) (h : e = e') : T ∈ gradedApprox P L n e' := h ▸ hT

/-! ### Exponents modulo the period -/

/-- The phase weight depends on the exponents only modulo the period. -/
theorem phaseWeight_mod {n : ℕ} {e e' : Fin n → ℕ} (h : ∀ j, e j % L.period = e' j % L.period)
    (x : Fin n → Fin q) : phaseWeight L e x = phaseWeight L e' x := by
  unfold phaseWeight
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [phase_pow_mod P L (x j) (e j), phase_pow_mod P L (x j) (e' j), h j]

/-- Graded actuality depends on the exponents only modulo the period. -/
theorem gradedActual.mod {n : ℕ} {e e' : Fin n → ℕ} (h : ∀ j, e j % L.period = e' j % L.period)
    {A : (Fin n → Fin L.order) → ℂ} (hA : A ∈ gradedActual P L n e) : A ∈ gradedActual P L n e' := by
  obtain ⟨f, hf, c, hc, hfA⟩ := hA
  exact ⟨f, hf, c, hc, fun x => by rw [hfA, phaseWeight_mod h]⟩

/-- Graded approximability depends on the exponents only modulo the period. -/
theorem gradedApprox.mod {n : ℕ} {e e' : Fin n → ℕ} (h : ∀ j, e j % L.period = e' j % L.period)
    {T : (Fin n → Fin L.order) → ℂ} (hT : T ∈ gradedApprox P L n e) : T ∈ gradedApprox P L n e' := by
  refine gradedApprox.map (Φ := id) continuous_id ?_ hT
  rintro _ ⟨c, A, hA, rfl⟩
  exact ⟨c, A, gradedActual.mod h hA, rfl⟩

/-! ### The zero exponents: approximable even tensors -/

/-- A tensor is graded actual with zero exponents exactly when it is an actual class tensor. -/
theorem gradedActual_zero_iff {n : ℕ} (A : (Fin n → Fin L.order) → ℂ) :
    A ∈ gradedActual P L n (fun _ => 0) ↔ A ∈ ActualClass P L n := by
  simp only [gradedActual, ActualClass, phaseWeight, pow_zero, Finset.prod_const_one, mul_one]

/-- A tensor is graded approximable with zero exponents exactly when it is an even approximable
    tensor. -/
theorem gradedApprox_zero_iff {n : ℕ} (T : (Fin n → Fin L.order) → ℂ) :
    T ∈ gradedApprox P L n (fun _ => 0) ↔ T ∈ ApproxEven P L n := by
  rw [approxEven_eq_closure]
  have : gradedScaled P L n (fun _ => 0) = scaledActual P L n := by
    ext T
    simp only [gradedScaled, scaledActual, gradedActual_zero_iff]
  unfold gradedApprox
  rw [this]

/-- An even approximable tensor is graded approximable for exponents divisible by the period. -/
theorem ApproxEven.graded {n : ℕ} {T : (Fin n → Fin L.order) → ℂ} (hT : T ∈ ApproxEven P L n)
    {e : Fin n → ℕ} (he : ∀ j, e j % L.period = 0) : T ∈ gradedApprox P L n e :=
  gradedApprox.mod (fun j => by rw [he j, Nat.zero_mod]) ((gradedApprox_zero_iff T).mpr hT)

/-! ### Reorderings -/

/-- Reindexing the ports of a graded actual tensor by a bijection preserving marked tensors gives a
    graded actual tensor with permuted exponents. -/
theorem gradedActual.reindex {n m : ℕ} (σ : Fin n → Fin m) {e : Fin n → ℕ} {e' : Fin m → ℕ}
    (hσ : ∀ f ∈ ordinaryMarkedTensors (edge P) n,
      (fun p => f (p ∘ σ)) ∈ ordinaryMarkedTensors (edge P) m)
    (hbij : Function.Bijective σ) (he : ∀ j, e' (σ j) = e j)
    {A : (Fin n → Fin L.order) → ℂ} (hA : A ∈ gradedActual P L n e) :
    (fun x => A (x ∘ σ)) ∈ gradedActual P L m e' := by
  obtain ⟨f, hf, c, hc, hfA⟩ := hA
  refine ⟨_, hσ f hf, c, hc, fun x => ?_⟩
  rw [hfA]
  congr 2
  unfold phaseWeight
  exact Fintype.prod_bijective σ hbij _ _ fun j => by rw [he j]; rfl

/-- Reindexing the ports of a graded approximable tensor by a bijection preserving marked tensors
    gives a graded approximable tensor with permuted exponents. -/
theorem gradedApprox.reindex {n m : ℕ} (σ : Fin n → Fin m) {e : Fin n → ℕ} {e' : Fin m → ℕ}
    (hσ : ∀ f ∈ ordinaryMarkedTensors (edge P) n,
      (fun p => f (p ∘ σ)) ∈ ordinaryMarkedTensors (edge P) m)
    (hbij : Function.Bijective σ) (he : ∀ j, e' (σ j) = e j)
    {T : (Fin n → Fin L.order) → ℂ} (hT : T ∈ gradedApprox P L n e) :
    (fun x => T (x ∘ σ)) ∈ gradedApprox P L m e' := by
  refine gradedApprox.map (Φ := fun T x => T (x ∘ σ)) (by fun_prop) ?_ hT
  rintro _ ⟨c, A, hA, rfl⟩
  exact ⟨c, _, gradedActual.reindex σ hσ hbij he hA, rfl⟩

/-- Rotation of the marks by one place. -/
theorem gradedApprox.rotate {a : ℕ} {e : Fin (a + 2) → ℕ} {T : (Fin (a + 2) → Fin L.order) → ℂ}
    (hT : T ∈ gradedApprox P L (a + 2) e) :
    (fun x => T (x ∘ finRotate (a + 2))) ∈ gradedApprox P L (a + 2) (e ∘ (finRotate (a + 2)).symm) :=
  gradedApprox.reindex _ (fun _ hf => rotateBoundaryTensor_actual _ hf) (finRotate _).bijective
    (fun j => by simp) hT

/-- Exchange of two consecutive blocks of marks. -/
theorem gradedApprox.rotateBlocks {a b : ℕ} {e : Fin (a + b) → ℕ}
    {T : (Fin (a + b) → Fin L.order) → ℂ} (hT : T ∈ gradedApprox P L (a + b) e) :
    (fun x : Fin (b + a) → Fin L.order => T (x ∘ finAddFlip)) ∈
      gradedApprox P L (b + a) (e ∘ finAddFlip.symm) :=
  gradedApprox.reindex _ (fun _ hf => rotateBlockBoundaryTensor_actual _ hf) finAddFlip.bijective
    (fun j => by simp) hT

/-- Reflection of the ordered marks. -/
theorem gradedApprox.reflect {n : ℕ} {e : Fin n → ℕ} {T : (Fin n → Fin L.order) → ℂ}
    (hT : T ∈ gradedApprox P L n e) :
    (fun x => T (x ∘ Fin.rev)) ∈ gradedApprox P L n (e ∘ Fin.rev) :=
  gradedApprox.reindex _ (fun _ hf => reflectBoundaryTensor_actual _ hf) Fin.revPerm.bijective
    (fun j => by simp) hT

/-! ### Disjoint placement -/

/-- The phase weight of concatenated exponents factors. -/
theorem phaseWeight_append {m n : ℕ} (e : Fin m → ℕ) (e' : Fin n → ℕ) (x : Fin (m + n) → Fin q) :
    phaseWeight L (Fin.append e e') x =
      phaseWeight L e (x ∘ Fin.castAdd n) * phaseWeight L e' (x ∘ Fin.natAdd m) := by
  unfold phaseWeight
  rw [Fin.prod_univ_add]
  simp [Fin.append_left, Fin.append_right]

/-- The juxtaposition of two graded actual tensors is graded actual with the concatenated
    exponents. -/
theorem gradedActual.juxt {m n : ℕ} {e : Fin m → ℕ} {e' : Fin n → ℕ}
    {A : (Fin m → Fin L.order) → ℂ} {B : (Fin n → Fin L.order) → ℂ}
    (hA : A ∈ gradedActual P L m e) (hB : B ∈ gradedActual P L n e') :
    (fun x : Fin (m + n) → Fin L.order => A (x ∘ Fin.castAdd n) * B (x ∘ Fin.natAdd m)) ∈
      gradedActual P L (m + n) (Fin.append e e') := by
  obtain ⟨f, hf, c, hc, hfA⟩ := hA
  obtain ⟨g, hg, d, hd, hgB⟩ := hB
  refine ⟨juxtaposeBoundaryTensors f g, juxtaposeBoundaryTensors_actual _ hf hg, c * d,
    mul_ne_zero hc hd, fun x => ?_⟩
  simp only [juxtaposeBoundaryTensors, map_mul, hfA, hgB, phaseWeight_append]
  simp only [Function.comp_def]
  ring

/-- The juxtaposition of two graded approximable tensors is graded approximable with the
    concatenated exponents. -/
theorem gradedApprox.juxt {m n : ℕ} {e : Fin m → ℕ} {e' : Fin n → ℕ}
    {T : (Fin m → Fin L.order) → ℂ} {U : (Fin n → Fin L.order) → ℂ}
    (hT : T ∈ gradedApprox P L m e) (hU : U ∈ gradedApprox P L n e') :
    (fun x : Fin (m + n) → Fin L.order => T (x ∘ Fin.castAdd n) * U (x ∘ Fin.natAdd m)) ∈
      gradedApprox P L (m + n) (Fin.append e e') := by
  refine gradedApprox.map₂ (Φ := fun T U (x : Fin (m + n) → Fin L.order) =>
    T (x ∘ Fin.castAdd n) * U (x ∘ Fin.natAdd m)) ?_ ?_ hT hU
  · refine continuous_pi fun x => ?_
    exact ((continuous_apply _).comp continuous_fst).mul ((continuous_apply _).comp continuous_snd)
  · rintro _ ⟨c, A, hA, rfl⟩ _ ⟨d, B, hB, rfl⟩
    exact ⟨c * d, _, gradedActual.juxt hA hB, by funext x; ring⟩

/-! ### The cap: two marks summed into one inner vertex -/

/-- A sum over physical colours of phase powers times a class function is a sum of class moments. -/
theorem sum_phase_class (s : ℕ) (g : Fin L.order → ℂ) :
    ∑ y : Fin q, L.rowPhase y ^ s * g (L.rowClass y) = ∑ c, classMoment L s c * g c := by
  rw [← Finset.sum_fiberwise Finset.univ L.rowClass]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [classMoment, Finset.sum_mul]
  refine Finset.sum_congr rfl fun y hy => ?_
  rw [(Finset.mem_filter.mp hy).2]

/-- The phase weight at two equal leading pins `y` followed by `x` is the row phase of `y` to the
    power `e 0 + e 1` times the phase weight of `x` with the remaining exponents. -/
theorem phaseWeight_append_two {k : ℕ} (e : Fin (2 + k) → ℕ) (y : Fin q) (x : Fin k → Fin q) :
    phaseWeight L e (Fin.append (fun _ : Fin 2 => y) x) =
      L.rowPhase y ^ (e 0 + e 1) * phaseWeight L (fun j => e (Fin.natAdd 2 j)) x := by
  have h0 : Fin.castAdd k (0 : Fin 2) = 0 := Fin.ext rfl
  have h1 : Fin.castAdd k (1 : Fin 2) = 1 :=
    Fin.ext (by simp [Nat.mod_eq_of_lt (show 1 < 2 + k by omega)])
  unfold phaseWeight
  rw [Fin.prod_univ_add]
  simp only [Fin.append_left, Fin.append_right, Fin.prod_univ_two, pow_add, h0, h1]

/-- Capping the first two ports of a graded actual tensor with the class moment of their total
    exponent gives a graded actual tensor. -/
theorem gradedActual.cap {k : ℕ} {e : Fin (2 + k) → ℕ} {A : (Fin (2 + k) → Fin L.order) → ℂ}
    (hA : A ∈ gradedActual P L (2 + k) e) :
    (fun x : Fin k → Fin L.order => ∑ c, classMoment L (e 0 + e 1) c *
        A (Fin.append (fun _ : Fin 2 => c) x)) ∈
      gradedActual P L k (fun j => e (Fin.natAdd 2 j)) := by
  obtain ⟨f, hf, c, hc, hfA⟩ := hA
  refine ⟨capInitialTensor f, capInitialTensor_actual _ hf, c, hc, fun x => ?_⟩
  have hy : ∀ y : Fin q, (fun i => L.rowClass (Fin.append (fun _ : Fin 2 => y) x i)) =
      Fin.append (fun _ : Fin 2 => L.rowClass y) fun i => L.rowClass (x i) := fun y => by
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp
  simp only [capInitialTensor, map_sum, hfA, phaseWeight_append_two, hy]
  have := sum_phase_class (L := L) (e 0 + e 1)
    (fun a => A (Fin.append (fun _ : Fin 2 => a) fun i => L.rowClass (x i)))
  calc ∑ y, c * (L.rowPhase y ^ (e 0 + e 1) * phaseWeight L (fun j => e (Fin.natAdd 2 j)) x) *
        A (Fin.append (fun _ : Fin 2 => L.rowClass y) fun i => L.rowClass (x i))
      = c * phaseWeight L (fun j => e (Fin.natAdd 2 j)) x *
          ∑ y, L.rowPhase y ^ (e 0 + e 1) *
            A (Fin.append (fun _ : Fin 2 => L.rowClass y) fun i => L.rowClass (x i)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ => ?_
        ring
    _ = _ := by rw [this]

/-- Capping the first two ports of a graded approximable tensor with the class moment of their
    total exponent gives a graded approximable tensor. -/
theorem gradedApprox.cap {k : ℕ} {e : Fin (2 + k) → ℕ} {T : (Fin (2 + k) → Fin L.order) → ℂ}
    (hT : T ∈ gradedApprox P L (2 + k) e) :
    (fun x : Fin k → Fin L.order => ∑ c, classMoment L (e 0 + e 1) c *
        T (Fin.append (fun _ : Fin 2 => c) x)) ∈
      gradedApprox P L k (fun j => e (Fin.natAdd 2 j)) := by
  refine gradedApprox.map (Φ := fun T (x : Fin k → Fin L.order) =>
    ∑ c, classMoment L (e 0 + e 1) c * T (Fin.append (fun _ : Fin 2 => c) x)) (by fun_prop) ?_ hT
  rintro _ ⟨c, A, hA, rfl⟩
  refine ⟨c, _, gradedActual.cap hA, ?_⟩
  funext x
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  ring

/-! ### Identifying a final block of marks -/

/-- The exponents after identifying the final block of `b + 1` marks. -/
def mergeExp {a b : ℕ} (e : Fin (a + (b + 1)) → ℕ) : Fin (a + 1) → ℕ :=
  Fin.append (fun j : Fin a => e (Fin.castAdd (b + 1) j))
    (fun _ : Fin 1 => ∑ j : Fin (b + 1), e (Fin.natAdd a j))

/-- The phase weight of the gathered pins is the phase weight with the merged exponents. -/
theorem phaseWeight_copyGather {a b : ℕ} (e : Fin (a + (b + 1)) → ℕ) (x : Fin (a + 1) → Fin q) :
    phaseWeight L e (copyGatherPins (b := b) x) = phaseWeight L (mergeExp e) x := by
  unfold phaseWeight
  conv_lhs => rw [Fin.prod_univ_add]
  conv_rhs => rw [Fin.prod_univ_castSucc]
  have hl : ∀ j : Fin a, mergeExp e (Fin.castSucc j) = e (Fin.castAdd (b + 1) j) := fun j => by
    simp [mergeExp, show Fin.castSucc j = Fin.castAdd 1 j from rfl]
  have hr : mergeExp e (Fin.last a) = ∑ j : Fin (b + 1), e (Fin.natAdd a j) := by
    simp [mergeExp, show Fin.last a = Fin.natAdd a (0 : Fin 1) from rfl]
  rw [hr, ← Finset.prod_pow_eq_pow_sum]
  simp only [copyGatherPins, Fin.append_left, Fin.append_right, Function.comp_apply, hl]
  rfl

/-- Merging the last ports of a graded actual tensor into one gives a graded actual tensor. -/
theorem gradedActual.merge {a b : ℕ} {e : Fin (a + (b + 1)) → ℕ}
    {A : (Fin (a + (b + 1)) → Fin L.order) → ℂ} (hA : A ∈ gradedActual P L (a + (b + 1)) e) :
    (fun x : Fin (a + 1) → Fin L.order => A (copyGatherPins (b := b) x)) ∈
      gradedActual P L (a + 1) (mergeExp e) := by
  obtain ⟨f, hf, c, hc, hfA⟩ := hA
  exact ⟨_, copyGatherTensor_actual _ hf, c, hc, fun x => by
    rw [hfA, rowClass_comp_copyGatherPins, phaseWeight_copyGather]⟩

/-- Merging the last ports of a graded approximable tensor into one gives a graded approximable
    tensor. -/
theorem gradedApprox.merge {a b : ℕ} {e : Fin (a + (b + 1)) → ℕ}
    {T : (Fin (a + (b + 1)) → Fin L.order) → ℂ} (hT : T ∈ gradedApprox P L (a + (b + 1)) e) :
    (fun x : Fin (a + 1) → Fin L.order => T (copyGatherPins (b := b) x)) ∈
      gradedApprox P L (a + 1) (mergeExp e) := by
  refine gradedApprox.map (Φ := fun T (x : Fin (a + 1) → Fin L.order) =>
    T (copyGatherPins (b := b) x)) (by fun_prop) ?_ hT
  rintro _ ⟨c, A, hA, rfl⟩
  exact ⟨c, _, gradedActual.merge hA, rfl⟩

/-! ### The basic tensors -/

/-- The tensor one at `n` isolated marks. -/
theorem gradedActual_one (n : ℕ) : (fun _ : Fin n → Fin L.order => (1 : ℂ)) ∈
    gradedActual P L n (fun _ => 0) :=
  (gradedActual_zero_iff _).mpr (ActualClass.one n)

/-- **The edge**: the core between two marks of exponent one. -/
theorem gradedActual_edge :
    (fun x : Fin 2 → Fin L.order => L.core (x 0) (x 1)) ∈ gradedActual P L 2 (fun _ => 1) := by
  refine ⟨fun x => edge P (x 0) (x 1), boundaryEdgeTensor_actual _ _ rfl, L.scale, L.scale_ne_zero,
    fun x => ?_⟩
  rw [edge_entry]
  simp only [phaseWeight, pow_one, Fin.prod_univ_two]
  ring

/-- **The conjugate edge** (`period - 1` parallel edges): the conjugate core
between two marks of exponent `period - 1`. -/
theorem gradedActual_conjEdge :
    (fun x : Fin 2 → Fin L.order => conj (L.core (x 0) (x 1))) ∈
      gradedActual P L 2 (fun _ => L.period - 1) := by
  refine ⟨fun x => edge P (x 0) (x 1) ^ (L.period - 1), ordinaryBoundaryEdgePower_actual _ _,
    L.scale ^ (L.period - 1), pow_ne_zero _ L.scale_ne_zero, fun x => ?_⟩
  have hp := L.toPeriodicLift.period_pos
  rw [map_pow, edge_entry]
  have hc : conj (L.core (L.rowClass (x 0)) (L.rowClass (x 1))) =
      L.core (L.rowClass (x 0)) (L.rowClass (x 1)) ^ (L.period - 1) :=
    star_eq_pow_pred_of_torsion hp (L.toPeriodicLift.core_pow_period _ _)
  simp only [phaseWeight, Fin.prod_univ_two]
  rw [hc]
  ring

/-- **A loop** at one mark (exponent two): the diagonal of the core is one. -/
theorem gradedActual_loop (hdiag : ∀ a, L.core a a = 1) :
    (fun _ : Fin 1 → Fin L.order => (1 : ℂ)) ∈ gradedActual P L 1 (fun _ => 2) := by
  refine ⟨fun x => edge P (x 0) (x 0), ?_, L.scale, L.scale_ne_zero, fun x => ?_⟩
  · have h := (copyGatherTensor_actual (a := 0) (b := 1)
      ({edge P} : Set (Matrix (Fin q) (Fin q) P.field.K))
      (boundaryEdgeTensor_actual ({edge P} : Set (Matrix (Fin q) (Fin q) P.field.K)) (edge P) rfl))
    have e : (fun x : Fin 1 → Fin q => edge P (x 0) (x 0)) =
        fun pins : Fin (0 + 1) → Fin q => edge P (copyGatherPins (b := 1) pins 0)
          (copyGatherPins (b := 1) pins 1) := by
      funext x
      simp [copyGatherPins, Fin.append]
      rfl
    rw [e]
    exact h
  · rw [edge_entry, hdiag]
    simp only [phaseWeight, Finset.univ_unique, Finset.prod_singleton, Fin.default_eq_zero]
    ring

end SymPlGH.Hardness.Ordinary.Coupon
