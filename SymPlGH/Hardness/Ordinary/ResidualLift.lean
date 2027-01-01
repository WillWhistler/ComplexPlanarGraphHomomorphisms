module

public import SymPlGH.Hardness.Ordinary.ResidualCalculus
public import SymPlGH.FiniteType.Powers
public import SymPlGH.FiniteType.OrdinaryReadings
public import SymPlGH.Hardness.Ordinary.Chart.ActualMoments
public import SymPlGH.Problem.Ordinary.OrdinaryCodeStates

/-!
# Approximable even tensors and the physical lift of the residual calculus

Section 36.

**Approximable even tensors.** `ApproxEven P L n` is the closure, in the
finite-dimensional space of class tensors at `n` marks, of the scalar
multiples of the class readings of ordered plane graph values of the edge
that are constant on twin classes (`approxEven_eq_closure`). It is closed
under the plane operations, each realised by an operation on
ordered drawings, and under limits:

* `ApproxEven.smul`, `ApproxEven.of_tendsto`: scalars and limits;
* `ApproxEven.juxt`: disjoint placement (`juxtaposeBoundaryTensors_actual`);
* `ApproxEven.cap`: summing the first two marks into one inner vertex
  (`capInitialTensor_actual`; the physical sum is the class sum times the
  class size);
* `ApproxEven.merge`: identifying a final block of marks with one mark
  (`copyGatherTensor_actual`);
* `ApproxEven.rotate`, `ApproxEven.rotateBlocks`, `ApproxEven.reflect`:
  plane reorderings of the marks;
* `ApproxEven.conj`: the conjugate (`ordinary_conj`, bundles of
  `period - 1` edges);
* `ApproxEven.classActual`: every class actual binary.

**Lists.** `LiftSet P L n` is the same set read on lists of class labels.
It is closed under the operations of a plane calculus other than the
three-slot equality: products on consecutive arcs, adjacent contraction
at any position, rotation and conjugate reflection.

**The lift** (`residualCalculus_lift`). For every member `f` of the
residual calculus at `n`, the `F`-lift `u ↦ f (fClass ∘ u)` lies in
`ApproxEven P L n`, given that the indicator of the code `F` does. The
proof is an induction on the plane closure: contraction of an `F`-lift
is the class contraction divided by the `F`-class size; a generator
`compressF T` lifts to `T` with the `F` indicator attached at every mark
(a nest of indicators capped against `T`); the three-slot equality lifts
to two indicators with one mark identified.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Hardness.Ordinary

open SymPlGH.Assembly SymPlGH.FiniteType PlanarCounting.Statement SymPlGH.GHStatement SymPlGH
  Filter Topology
open scoped BigOperators ComplexConjugate

variable {q : ℕ} {P : Presentation q} {L : OrdLift P} {X : Matrix (Fin L.order) (Fin L.order) ℝ}

/-! ### Actual class tensors -/

/-- **Actual class tensors** at `n` marks: class tensors whose pullback to
colours is a nonzero multiple of an ordered plane graph value of the edge. -/
def ActualClass (P : Presentation q) (L : OrdLift P) (n : ℕ) :
    Set ((Fin n → Fin L.order) → ℂ) :=
  {A | ∃ f ∈ ordinaryMarkedTensors (edge P) n, ∃ c : ℂ, c ≠ 0 ∧ ∀ x : Fin n → Fin q,
    P.field.complexEmbedding (f x) = c * A (fun i => L.rowClass (x i))}

/-- Scalar multiples of actual class tensors. -/
def scaledActual (P : Presentation q) (L : OrdLift P) (n : ℕ) :
    Set ((Fin n → Fin L.order) → ℂ) :=
  {T | ∃ c : ℂ, ∃ A ∈ ActualClass P L n, T = fun x => c * A x}

/-- `ApproxEven` is the closure of the scaled actual class tensors. -/
theorem approxEven_eq_closure (n : ℕ) : ApproxEven P L n = closure (scaledActual P L n) := by
  ext T
  constructor
  · rintro ⟨A, c, hA, lim⟩
    exact mem_closure_of_tendsto (f := fun j => fun x => c j * A j x) (tendsto_pi_nhds.mpr lim)
      (Eventually.of_forall fun j => ⟨c j, A j, hA j, rfl⟩)
  · intro hT
    obtain ⟨S, hS, lim⟩ := mem_closure_iff_seq_limit.mp hT
    choose c A hA hSA using hS
    refine ⟨A, c, hA, fun x => ?_⟩
    have := tendsto_pi_nhds.mp lim x
    simpa [hSA] using this

/-- A continuous map sending scaled actual tensors to scaled actual tensors sends even approximable
    tensors to even approximable tensors. -/
theorem ApproxEven.map {n m : ℕ}
    {Φ : ((Fin n → Fin L.order) → ℂ) → ((Fin m → Fin L.order) → ℂ)} (hΦ : Continuous Φ)
    (hG : Set.MapsTo Φ (scaledActual P L n) (scaledActual P L m))
    {T : (Fin n → Fin L.order) → ℂ} (hT : T ∈ ApproxEven P L n) : Φ T ∈ ApproxEven P L m := by
  rw [approxEven_eq_closure] at hT ⊢
  exact map_mem_closure hΦ hT hG

/-- A continuous binary operation preserving scaled actual tensors preserves even approximable
    tensors. -/
theorem ApproxEven.map₂ {n m k : ℕ}
    {Φ : ((Fin n → Fin L.order) → ℂ) → ((Fin m → Fin L.order) → ℂ) → ((Fin k → Fin L.order) → ℂ)}
    (hΦ : Continuous (Function.uncurry Φ))
    (hG : ∀ T ∈ scaledActual P L n, ∀ U ∈ scaledActual P L m, Φ T U ∈ scaledActual P L k)
    {T : (Fin n → Fin L.order) → ℂ} (hT : T ∈ ApproxEven P L n)
    {U : (Fin m → Fin L.order) → ℂ} (hU : U ∈ ApproxEven P L m) : Φ T U ∈ ApproxEven P L k := by
  rw [approxEven_eq_closure] at hT hU ⊢
  exact map_mem_closure₂ hΦ hT hU hG

/-- Scalar multiples. -/
theorem ApproxEven.smul {n : ℕ} {T : (Fin n → Fin L.order) → ℂ} (hT : T ∈ ApproxEven P L n)
    (d : ℂ) : (fun x => d * T x) ∈ ApproxEven P L n := by
  refine ApproxEven.map (Φ := fun T x => d * T x) (by fun_prop) ?_ hT
  rintro _ ⟨c, A, hA, rfl⟩
  exact ⟨d * c, A, hA, by funext x; ring⟩

/-- Pointwise limits. -/
theorem ApproxEven.of_tendsto {n : ℕ} {S : ℕ → (Fin n → Fin L.order) → ℂ}
    (hS : ∀ k, S k ∈ ApproxEven P L n) {T : (Fin n → Fin L.order) → ℂ}
    (lim : ∀ x, Tendsto (fun k => S k x) atTop (𝓝 (T x))) : T ∈ ApproxEven P L n := by
  rw [approxEven_eq_closure] at hS ⊢
  exact isClosed_closure.mem_of_tendsto (tendsto_pi_nhds.mpr lim) (Eventually.of_forall hS)

/-- A tensor equal to an even approximable tensor is even approximable. -/
theorem ApproxEven.congr {n : ℕ} {T U : (Fin n → Fin L.order) → ℂ} (hT : T ∈ ApproxEven P L n)
    (h : ∀ x, T x = U x) : U ∈ ApproxEven P L n := by
  rwa [← funext h]

/-- Reorderings of the marks realised by a plane operation. -/
theorem ActualClass.reindex {n m : ℕ} (σ : Fin n → Fin m)
    (hσ : ∀ f ∈ ordinaryMarkedTensors (edge P) n,
      (fun p => f (p ∘ σ)) ∈ ordinaryMarkedTensors (edge P) m)
    {A : (Fin n → Fin L.order) → ℂ} (hA : A ∈ ActualClass P L n) :
    (fun x => A (x ∘ σ)) ∈ ActualClass P L m := by
  obtain ⟨f, hf, c, hc, hfA⟩ := hA
  exact ⟨_, hσ f hf, c, hc, fun x => by rw [hfA]; rfl⟩

/-- Reindexing the ports of an even approximable tensor by a map preserving marked tensors gives an
    even approximable tensor. -/
theorem ApproxEven.reindex {n m : ℕ} (σ : Fin n → Fin m)
    (hσ : ∀ f ∈ ordinaryMarkedTensors (edge P) n,
      (fun p => f (p ∘ σ)) ∈ ordinaryMarkedTensors (edge P) m)
    {T : (Fin n → Fin L.order) → ℂ} (hT : T ∈ ApproxEven P L n) :
    (fun x => T (x ∘ σ)) ∈ ApproxEven P L m := by
  refine ApproxEven.map (Φ := fun T x => T (x ∘ σ)) (by fun_prop) ?_ hT
  rintro _ ⟨c, A, hA, rfl⟩
  exact ⟨c, _, ActualClass.reindex σ hσ hA, rfl⟩

/-- Rotation of the marks by one place. -/
theorem ApproxEven.rotate {a : ℕ} {T : (Fin (a + 2) → Fin L.order) → ℂ}
    (hT : T ∈ ApproxEven P L (a + 2)) : (fun x => T (x ∘ finRotate (a + 2))) ∈ ApproxEven P L (a + 2) :=
  ApproxEven.reindex _ (fun _ hf => rotateBoundaryTensor_actual _ hf) hT

/-- Exchange of two consecutive blocks of marks (a change of cut). -/
theorem ApproxEven.rotateBlocks {a b : ℕ} {T : (Fin (a + b) → Fin L.order) → ℂ}
    (hT : T ∈ ApproxEven P L (a + b)) :
    (fun x : Fin (b + a) → Fin L.order => T (x ∘ finAddFlip)) ∈ ApproxEven P L (b + a) :=
  ApproxEven.reindex _ (fun _ hf => rotateBlockBoundaryTensor_actual _ hf) hT

/-- Reflection of the ordered marks. -/
theorem ApproxEven.reflect {n : ℕ} {T : (Fin n → Fin L.order) → ℂ} (hT : T ∈ ApproxEven P L n) :
    (fun x => T (x ∘ Fin.rev)) ∈ ApproxEven P L n :=
  ApproxEven.reindex _ (fun _ hf => reflectBoundaryTensor_actual _ hf) hT

/-- Conjugation. -/
theorem ActualClass.conj {n : ℕ} {A : (Fin n → Fin L.order) → ℂ} (hA : A ∈ ActualClass P L n) :
    (fun x => conj (A x)) ∈ ActualClass P L n := by
  obtain ⟨f, hf, c, hc, hfA⟩ := hA
  obtain ⟨g, hg, s, hs, hconj⟩ := ordinary_conj (M := edge P) L hf
  refine ⟨g, hg, s⁻¹ * conj c, mul_ne_zero (inv_ne_zero hs) ((map_ne_zero _).mpr hc), fun x => ?_⟩
  have e := hconj x
  rw [hfA, map_mul] at e
  field_simp
  rw [mul_comm, ← e]

/-- The conjugate of an even approximable tensor is even approximable. -/
theorem ApproxEven.conj {n : ℕ} {T : (Fin n → Fin L.order) → ℂ} (hT : T ∈ ApproxEven P L n) :
    (fun x => conj (T x)) ∈ ApproxEven P L n := by
  refine ApproxEven.map (Φ := fun T x => conj (T x)) (by fun_prop) ?_ hT
  rintro _ ⟨c, A, hA, rfl⟩
  exact ⟨conj c, _, ActualClass.conj hA, by funext x; simp⟩

/-- Disjoint placement. -/
theorem ActualClass.juxt {m n : ℕ} {A : (Fin m → Fin L.order) → ℂ} {B : (Fin n → Fin L.order) → ℂ}
    (hA : A ∈ ActualClass P L m) (hB : B ∈ ActualClass P L n) :
    (fun x : Fin (m + n) → Fin L.order => A (x ∘ Fin.castAdd n) * B (x ∘ Fin.natAdd m)) ∈
      ActualClass P L (m + n) := by
  obtain ⟨f, hf, c, hc, hfA⟩ := hA
  obtain ⟨g, hg, d, hd, hgB⟩ := hB
  refine ⟨juxtaposeBoundaryTensors f g, juxtaposeBoundaryTensors_actual _ hf hg, c * d,
    mul_ne_zero hc hd, fun x => ?_⟩
  simp only [juxtaposeBoundaryTensors, map_mul, hfA, hgB]
  simp only [Function.comp_def]
  ring

/-- The juxtaposition of two even approximable tensors is even approximable. -/
theorem ApproxEven.juxt {m n : ℕ} {T : (Fin m → Fin L.order) → ℂ} {U : (Fin n → Fin L.order) → ℂ}
    (hT : T ∈ ApproxEven P L m) (hU : U ∈ ApproxEven P L n) :
    (fun x : Fin (m + n) → Fin L.order => T (x ∘ Fin.castAdd n) * U (x ∘ Fin.natAdd m)) ∈
      ApproxEven P L (m + n) := by
  refine ApproxEven.map₂ (Φ := fun T U (x : Fin (m + n) → Fin L.order) =>
    T (x ∘ Fin.castAdd n) * U (x ∘ Fin.natAdd m)) ?_ ?_ hT hU
  · refine continuous_pi fun x => ?_
    exact ((continuous_apply _).comp continuous_fst).mul ((continuous_apply _).comp continuous_snd)
  · rintro _ ⟨c, A, hA, rfl⟩ _ ⟨d, B, hB, rfl⟩
    exact ⟨c * d, _, ActualClass.juxt hA hB, by funext x; ring⟩

/-- Row classes of an appended tuple are the appended row classes. -/
theorem rowClass_comp_append {a b : ℕ} (u : Fin a → Fin q) (v : Fin b → Fin q) :
    (fun i => L.rowClass (Fin.append u v i)) =
      Fin.append (fun i => L.rowClass (u i)) (fun i => L.rowClass (v i)) := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp

/-- Summing the first two marks into one inner vertex. -/
theorem ActualClass.cap {k : ℕ} {A : (Fin (2 + k) → Fin L.order) → ℂ}
    (hA : A ∈ ActualClass P L (2 + k)) :
    (fun x : Fin k → Fin L.order => ∑ c, A (Fin.append (fun _ : Fin 2 => c) x)) ∈
      ActualClass P L k := by
  obtain ⟨f, hf, c, hc, hfA⟩ := hA
  refine ⟨capInitialTensor f, capInitialTensor_actual _ hf, c * L.rowSize,
    mul_ne_zero hc (by exact_mod_cast L.rowSize_pos.ne'), fun x => ?_⟩
  simp only [capInitialTensor, map_sum, hfA, rowClass_comp_append]
  rw [← Finset.mul_sum]
  rw [show (∑ y, A (Fin.append (fun _ : Fin 2 => L.rowClass y) fun i => L.rowClass (x i))) =
      L.rowSize • ∑ a, A (Fin.append (fun _ : Fin 2 => a) fun i => L.rowClass (x i)) from
    L.toPeriodicLift.sum_rowClass (fun a => A (Fin.append (fun _ : Fin 2 => a) fun i => L.rowClass (x i)))]
  rw [nsmul_eq_mul]
  ring

/-- Capping the first two ports of an even approximable tensor gives an even approximable tensor. -/
theorem ApproxEven.cap {k : ℕ} {T : (Fin (2 + k) → Fin L.order) → ℂ}
    (hT : T ∈ ApproxEven P L (2 + k)) :
    (fun x : Fin k → Fin L.order => ∑ c, T (Fin.append (fun _ : Fin 2 => c) x)) ∈
      ApproxEven P L k := by
  refine ApproxEven.map (Φ := fun T (x : Fin k → Fin L.order) =>
    ∑ c, T (Fin.append (fun _ : Fin 2 => c) x)) (by fun_prop) ?_ hT
  rintro _ ⟨c, A, hA, rfl⟩
  exact ⟨c, _, ActualClass.cap hA, by funext x; rw [Finset.mul_sum]⟩

/-- The row classes of the gathered pins are the gathered row classes. -/
theorem rowClass_comp_copyGatherPins {a b : ℕ} (x : Fin (a + 1) → Fin q) :
    (fun i => L.rowClass (copyGatherPins (b := b) x i)) =
      copyGatherPins (b := b) (fun i => L.rowClass (x i)) := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp [copyGatherPins]

/-- Identification of a final block of marks with one mark. -/
theorem ActualClass.merge {a b : ℕ} {A : (Fin (a + (b + 1)) → Fin L.order) → ℂ}
    (hA : A ∈ ActualClass P L (a + (b + 1))) :
    (fun x : Fin (a + 1) → Fin L.order => A (copyGatherPins (b := b) x)) ∈ ActualClass P L (a + 1) := by
  obtain ⟨f, hf, c, hc, hfA⟩ := hA
  exact ⟨_, copyGatherTensor_actual _ hf, c, hc, fun x => by
    rw [hfA, rowClass_comp_copyGatherPins]⟩

/-- Merging the last ports of an even approximable tensor into one gives an even approximable
    tensor. -/
theorem ApproxEven.merge {a b : ℕ} {T : (Fin (a + (b + 1)) → Fin L.order) → ℂ}
    (hT : T ∈ ApproxEven P L (a + (b + 1))) :
    (fun x : Fin (a + 1) → Fin L.order => T (copyGatherPins (b := b) x)) ∈ ApproxEven P L (a + 1) := by
  refine ApproxEven.map (Φ := fun T (x : Fin (a + 1) → Fin L.order) =>
    T (copyGatherPins (b := b) x)) (by fun_prop) ?_ hT
  rintro _ ⟨c, A, hA, rfl⟩
  exact ⟨c, _, ActualClass.merge hA, rfl⟩

/-- A pair is determined by its two entries. -/
theorem fin_two_eq (x : Fin 2 → Fin q) : x = ![x 0, x 1] := by
  funext i; fin_cases i <;> rfl

/-- **Class actual binaries are approximable** (constant approximants). -/
theorem ApproxEven.classActual {M : Matrix (Fin L.order) (Fin L.order) ℝ} (h : ClassActual P L M) :
    (fun x : Fin 2 → Fin L.order => (M (x 0) (x 1) : ℂ)) ∈ ApproxEven P L 2 := by
  obtain ⟨T, hT, c, hc, hTM⟩ := h
  obtain ⟨f, hf, u, hfu⟩ := actual_marked hT.1
  have hu : P.field.complexEmbedding (u : P.field.K) ≠ 0 :=
    (map_ne_zero _).mpr u.ne_zero
  have hA : (fun x : Fin 2 → Fin L.order => (M (x 0) (x 1) : ℂ)) ∈ ActualClass P L 2 := by
    refine ⟨f, hf, (P.field.complexEmbedding (u : P.field.K))⁻¹ * c,
      mul_ne_zero (inv_ne_zero hu) hc, fun x => ?_⟩
    have e1 := hfu (x 0) (x 1)
    rw [eq_res_of_even hT.2.1 hT.2.2] at e1
    have e2 := congrFun (congrFun hTM (L.rowClass (x 0))) (L.rowClass (x 1))
    simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, Complex.ofRealHom_eq_coe] at e2
    have e3 := congrArg P.field.complexEmbedding e1
    rw [e2, map_mul, ← fin_two_eq x] at e3
    field_simp
    rw [e3]
    ring
  rw [approxEven_eq_closure]
  exact subset_closure ⟨1, _, hA, by funext x; simp⟩

/-! ### Tensors on lists of class labels -/

/-- Approximable even tensors read on lists of class labels. -/
def LiftSet (P : Presentation q) (L : OrdLift P) (n : ℕ) : Set (List (Fin L.order) → ℂ) :=
  {g | (fun x : Fin n → Fin L.order => g (List.ofFn x)) ∈ ApproxEven P L n}

namespace LiftSet

/-- A list tensor agreeing on lists of length `n` with a member of the lift set is a member. -/
theorem congr {n : ℕ} {g g' : List (Fin L.order) → ℂ} (h : g ∈ LiftSet P L n)
    (e : ∀ l : List (Fin L.order), l.length = n → g l = g' l) : g' ∈ LiftSet P L n :=
  ApproxEven.congr h fun x => e _ (by simp)

/-- A member of the lift set of arity `n` is a member of any equal arity. -/
theorem cast {n n' : ℕ} {g : List (Fin L.order) → ℂ} (h : g ∈ LiftSet P L n) (e : n = n') :
    g ∈ LiftSet P L n' := e ▸ h

/-- A scalar multiple of a member of the lift set is a member. -/
theorem smul {n : ℕ} {g : List (Fin L.order) → ℂ} (h : g ∈ LiftSet P L n) (d : ℂ) :
    (fun l => d * g l) ∈ LiftSet P L n :=
  ApproxEven.smul h d

/-- The juxtaposition of two members of the lift set is a member. -/
theorem juxt {m n : ℕ} {g g' : List (Fin L.order) → ℂ} (h : g ∈ LiftSet P L m)
    (h' : g' ∈ LiftSet P L n) : (fun l => g (l.take m) * g' (l.drop m)) ∈ LiftSet P L (m + n) := by
  refine ApproxEven.congr (ApproxEven.juxt h h') fun x => ?_
  have e : List.ofFn x = List.ofFn (x ∘ Fin.castAdd n) ++ List.ofFn (x ∘ Fin.natAdd m) := by
    conv_lhs => rw [← Fin.append_castAdd_natAdd (f := x)]
    rw [List.ofFn_fin_append]
    rfl
  simp only [e, List.take_left' (List.length_ofFn), List.drop_left' (List.length_ofFn)]

/-- Capping the first two entries of a member of the lift set gives a member. -/
theorem cap {k : ℕ} {g : List (Fin L.order) → ℂ} (h : g ∈ LiftSet P L (2 + k)) :
    (fun l => ∑ z, g (z :: z :: l)) ∈ LiftSet P L k := by
  refine ApproxEven.congr (ApproxEven.cap h) fun x => ?_
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [List.ofFn_fin_append]
  simp

/-- Rotating a member of the lift set by one gives a member. -/
theorem rotate {n : ℕ} {g : List (Fin L.order) → ℂ} (h : g ∈ LiftSet P L n) :
    (fun l => g (l.rotate 1)) ∈ LiftSet P L n := by
  rcases n with _ | _ | a
  · exact congr h fun l hl => by rw [List.length_eq_zero_iff.mp hl]; rfl
  · refine congr h fun l hl => ?_
    obtain ⟨b, rfl⟩ := List.length_eq_one_iff.mp hl
    simp
  · change g ∈ LiftSet P L (a + 2) at h
    show (fun l => g (l.rotate 1)) ∈ LiftSet P L (a + 2)
    refine ApproxEven.congr (ApproxEven.rotate h) fun x => ?_
    congr 1
    apply List.ext_getElem (by simp)
    intro k h1 h2
    rw [List.getElem_rotate]
    simp only [List.getElem_ofFn, Function.comp_apply, List.length_ofFn]
    congr 1
    ext
    rw [finRotate_apply, Fin.val_add]
    simp only [Fin.val_one]

/-- Every rotation of a member of the lift set is a member. -/
theorem rotateN {n : ℕ} {g : List (Fin L.order) → ℂ} (h : g ∈ LiftSet P L n) :
    ∀ j : ℕ, (fun l => g (l.rotate j)) ∈ LiftSet P L n
  | 0 => congr h fun l _ => by simp
  | j + 1 => by
    have := rotate (rotateN h j)
    refine congr this fun l _ => ?_
    simp only [List.rotate_rotate]
    rw [Nat.add_comm]

/-- The conjugate reflection of a member of the lift set is a member. -/
theorem mirror {n : ℕ} {g : List (Fin L.order) → ℂ} (h : g ∈ LiftSet P L n) :
    (fun l => conj (g l.reverse)) ∈ LiftSet P L n := by
  refine ApproxEven.congr (ApproxEven.conj (ApproxEven.reflect h)) fun x => ?_
  simp only [Function.comp_def]
  rw [Residual.PlaneCalculus.ofFn_rev]

/-- Adjacent contraction at any position. -/
theorem contract {m k : ℕ} {g : List (Fin L.order) → ℂ} (h : g ∈ LiftSet P L (m + 2 + k)) :
    (fun l => ∑ z, g (l.take m ++ z :: z :: l.drop m)) ∈ LiftSet P L (m + k) := by
  have h1 := cast (rotateN h (k + 2)) (show m + 2 + k = 2 + (k + m) by omega)
  have h2 := cast (rotateN (cap h1) m) (show k + m = m + k by omega)
  refine congr h2 fun l hl => ?_
  refine Finset.sum_congr rfl fun z _ => ?_
  first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | congr 1
  have hm : m ≤ l.length := by omega
  rw [List.rotate_eq_drop_append_take hm]
  have e : z :: z :: (l.drop m ++ l.take m) = (z :: z :: l.drop m) ++ l.take m := rfl
  rw [e]
  have hlen : (z :: z :: l.drop m).length = k + 2 := by simp; omega
  rw [← hlen, List.rotate_append_length_eq]

/-- Caps of `j` nested pairs of slots in the middle of a word. -/
theorem capsMiddle {p k : ℕ} :
    ∀ (j : ℕ) {g : List (Fin L.order) → ℂ}, g ∈ LiftSet P L (p + j + j + k) →
      (fun l => ∑ s : Fin j → Fin L.order,
        g (l.take p ++ List.ofFn s ++ (List.ofFn s).reverse ++ l.drop p)) ∈ LiftSet P L (p + k)
  | 0, g, hg => congr (cast hg (show p + 0 + 0 + k = p + k by omega)) fun l _ => by simp
  | j + 1, g, hg => by
    have c := contract (m := p + j) (k := j + k)
      (cast hg (show p + (j + 1) + (j + 1) + k = p + j + 2 + (j + k) by omega))
    have ih := capsMiddle j (cast c (show p + j + (j + k) = p + j + j + k by omega))
    refine congr ih fun l hl => ?_
    rw [sum_snoc]
    apply Finset.sum_congr rfl
    intro s _
    apply Finset.sum_congr rfl
    intro z _
    have hp : (List.take p l).length = p := by simp; omega
    have take : (List.take p l ++ List.ofFn s ++ (List.ofFn s).reverse ++ List.drop p l).take
        (p + j) = List.take p l ++ List.ofFn s := by
      rw [List.append_assoc, List.append_assoc, List.take_append, hp]
      simp
    have drop : (List.take p l ++ List.ofFn s ++ (List.ofFn s).reverse ++ List.drop p l).drop
        (p + j) = (List.ofFn s).reverse ++ List.drop p l := by
      rw [List.append_assoc, List.append_assoc, List.drop_append, hp]
      simp
    rw [take, drop]
    congr 1
    rw [List.ofFn_succ']
    simp [Fin.snoc_castSucc, Fin.snoc_last]

end LiftSet

/-! ### The lift of the residual calculus -/

/-- Constant tensors (isolated marks) are actual. -/
theorem ActualClass.one (n : ℕ) : (fun _ : Fin n → Fin L.order => (1 : ℂ)) ∈ ActualClass P L n :=
  ⟨_, SymPlGH.ordinaryBoundaryGraphValue_one _ n, 1, one_ne_zero, fun x => by simp⟩

/-- The constant one lies in the lift set of every arity. -/
theorem LiftSet.one (n : ℕ) : (fun _ : List (Fin L.order) => (1 : ℂ)) ∈ LiftSet P L n := by
  show (fun _ : Fin n → Fin L.order => (1 : ℂ)) ∈ ApproxEven P L n
  rw [approxEven_eq_closure]
  exact subset_closure ⟨1, _, ActualClass.one n, by funext x; simp⟩

/-- A fixed class, the default entry of lists. -/
def classZero (L : OrdLift P) : Fin L.order := ⟨0, L.order_pos⟩

/-- The nest of `n` binaries `F`: slot `n - 1 - i` against slot `n + i`. -/
def nestTensor (F : Fin L.order → Fin L.order → ℂ) (n : ℕ) (w : List (Fin L.order)) : ℂ :=
  ∏ i : Fin n, F (w.getD (n - 1 - i) (classZero L)) (w.getD (n + i) (classZero L))

/-- The nested tensor at a reversed list followed by a list is the product of the binary at the
    pairs. -/
theorem nestTensor_rev_append (F : Fin L.order → Fin L.order → ℂ) {n : ℕ}
    (s x : Fin n → Fin L.order) :
    nestTensor F n ((List.ofFn s).reverse ++ List.ofFn x) = ∏ i, F (s i) (x i) := by
  unfold nestTensor
  refine Finset.prod_congr rfl fun i _ => ?_
  have hi := i.isLt
  have hlen : ((List.ofFn s).reverse ++ List.ofFn x).length = n + n := by simp
  rw [List.getD_eq_getElem _ _ (by rw [hlen]; omega), List.getD_eq_getElem _ _ (by rw [hlen]; omega)]
  rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (by simp)]
  simp only [List.getElem_reverse, List.getElem_ofFn, List.length_ofFn]
  congr 2 <;> ext <;> simp; omega

/-- Entry `k` of the rotation by one is entry `k + 1` of the list, modulo its length. -/
theorem getD_rotate_one (l : List (Fin L.order)) {k : ℕ} (hk : k < l.length) (d : Fin L.order) :
    (l.rotate 1).getD k d = l.getD ((k + 1) % l.length) d := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_rotate hk]

/-- The binary `F` read on lists. -/
theorem LiftSet.pair {F : Fin L.order → Fin L.order → ℂ}
    (hF : (fun x : Fin 2 → Fin L.order => F (x 0) (x 1)) ∈ ApproxEven P L 2) :
    (fun l : List (Fin L.order) => F (l.getD 0 (classZero L)) (l.getD 1 (classZero L))) ∈
      LiftSet P L 2 :=
  ApproxEven.congr hF fun x => by
    show F (x 0) (x 1) = F ((List.ofFn x).getD 0 (classZero L)) ((List.ofFn x).getD 1 (classZero L))
    rw [List.getD_eq_getElem _ _ (by simp), List.getD_eq_getElem _ _ (by simp)]
    simp

/-- The nest of `n` symmetric approximable binaries is approximable. -/
theorem LiftSet.nest {F : Fin L.order → Fin L.order → ℂ}
    (hF : (fun x : Fin 2 → Fin L.order => F (x 0) (x 1)) ∈ ApproxEven P L 2)
    (symm : ∀ a b, F a b = F b a) : ∀ n : ℕ, nestTensor F n ∈ LiftSet P L (n + n)
  | 0 => LiftSet.congr (LiftSet.one 0) fun l _ => by simp [nestTensor]
  | n + 1 => by
    have J := LiftSet.rotate (LiftSet.cast (LiftSet.juxt (LiftSet.nest hF symm n) (LiftSet.pair hF))
      (show n + n + 2 = n + 1 + (n + 1) by omega))
    refine LiftSet.congr J fun l hl => ?_
    simp only [nestTensor]
    rw [Fin.prod_univ_castSucc]
    have hlr : (l.rotate 1).length = n + 1 + (n + 1) := by simp [hl]
    congr 1
    · refine Finset.prod_congr rfl fun i _ => ?_
      have hi := i.isLt
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
        List.getElem?_take, List.getElem?_take, ite_eq_left (by omega), ite_eq_left (by omega),
        ← List.getD_eq_getElem?_getD, ← List.getD_eq_getElem?_getD,
        getD_rotate_one l (by omega), getD_rotate_one l (by omega), hl]
      simp only [Fin.val_castSucc]
      have e1 : (n - 1 - ↑i + 1) % (n + 1 + (n + 1)) = n + 1 - 1 - ↑i := by
        rw [Nat.mod_eq_of_lt (by omega)]; omega
      have e2 : (n + ↑i + 1) % (n + 1 + (n + 1)) = n + 1 + ↑i := by
        rw [Nat.mod_eq_of_lt (by omega)]; omega
      rw [e1, e2]
    · rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_drop,
        List.getElem?_drop, ← List.getD_eq_getElem?_getD, ← List.getD_eq_getElem?_getD,
        getD_rotate_one l (by omega), getD_rotate_one l (by omega), hl]
      simp only [Fin.val_last]
      rw [symm]
      have e3 : (n + n + 1 + 1) % (n + 1 + (n + 1)) = n + 1 - 1 - n := by
        rw [show n + n + 1 + 1 = n + 1 + (n + 1) by omega, Nat.mod_self]; omega
      have e4 : (n + n + 0 + 1) % (n + 1 + (n + 1)) = n + 1 + n := by
        rw [Nat.mod_eq_of_lt (by omega)]; omega
      rw [e3, e4]

/-- The indicator of the code `F`. -/
def fIndicator (C : SeparatedChart P L X) (a b : Fin L.order) : ℂ :=
  if fClass C a = fClass C b then 1 else 0

/-- **Generators lift** (Section 36): the `F`-lift of the `F`-reading of an
approximable tensor is the tensor with the `F` indicator attached at every
mark, a nest of indicators capped against it. -/
theorem LiftSet.compressF (C : SeparatedChart P L X)
    (hF : (fun x : Fin 2 → Fin L.order => fIndicator C (x 0) (x 1)) ∈ ApproxEven P L 2)
    {n : ℕ} {T : (Fin n → Fin L.order) → ℂ} (hT : T ∈ ApproxEven P L n) :
    (fun l => compressF C T (l.map (fClass C))) ∈ LiftSet P L n := by
  set Tl : List (Fin L.order) → ℂ := fun l =>
    if h : l.length = n then T (fun i => l.get (Fin.cast h.symm i)) else 0
  have hTl : Tl ∈ LiftSet P L n := ApproxEven.congr hT fun x => by
    simp only [Tl, List.length_ofFn, dite_true, List.get_eq_getElem, List.getElem_ofFn]
    rfl
  have hsymm : ∀ a b, fIndicator C a b = fIndicator C b a := fun a b => by
    unfold fIndicator; simp only [eq_comm]
  have W := LiftSet.cast (LiftSet.juxt hTl (LiftSet.nest hF hsymm n))
    (show n + (n + n) = 0 + n + n + n by omega)
  have G := LiftSet.capsMiddle (p := 0) (k := n) n W
  refine LiftSet.congr (LiftSet.cast G (by omega)) fun l hl => ?_
  obtain ⟨x, rfl⟩ : ∃ x : Fin n → Fin L.order, l = List.ofFn x := by
    refine ⟨fun i => l.get (Fin.cast hl.symm i), ?_⟩
    apply List.ext_get (by simp [hl])
    intro k h1 h2
    simp
  simp only [List.take_zero, List.nil_append, List.drop_zero]
  have htake : ∀ s : Fin n → Fin L.order,
      (List.ofFn s ++ (List.ofFn s).reverse ++ List.ofFn x).take n = List.ofFn s := fun s => by
    rw [List.append_assoc, List.take_left' (by simp)]
  have hdrop : ∀ s : Fin n → Fin L.order,
      (List.ofFn s ++ (List.ofFn s).reverse ++ List.ofFn x).drop n =
        (List.ofFn s).reverse ++ List.ofFn x := fun s => by
    rw [List.append_assoc, List.drop_left' (by simp)]
  simp only [htake, hdrop, nestTensor_rev_append]
  unfold SymPlGH.Hardness.Ordinary.compressF
  rw [dite_eq_left (by simp)]
  refine Finset.sum_congr rfl fun s _ => ?_
  simp only [Tl, List.length_ofFn, dite_true, List.get_eq_getElem, List.getElem_ofFn,
    List.getElem_map, fIndicator]
  rw [mul_comm]
  congr 1

/-- Every `F`-class has `h · 2^e` colours. -/
theorem card_fClass_fibre (C : SeparatedChart P L X) (z : Fin C.h × Fin C.s) :
    (Finset.univ.filter fun w => fClass C w = z).card = C.h * 2 ^ C.e := by
  have e1 : {w : Fin L.order // fClass C w = z} ≃ Cube C.e × Fin C.h :=
    { toFun := fun w => ((C.label w).2.2.1, (C.label w).2.2.2)
      invFun := fun y => ⟨C.label.symm (z.1, z.2, y.1, y.2), by simp [fClass]⟩
      left_inv := fun w => by
        apply Subtype.ext
        apply C.label.injective
        obtain ⟨w, hw⟩ := w
        simp only [fClass, Prod.ext_iff] at hw
        simp only [Equiv.apply_symm_apply]
        ext <;> simp [hw.1, hw.2]
      right_inv := fun y => by simp }
  rw [← Fintype.card_subtype, Fintype.card_congr e1]
  simp [Cube, ZMod.card, mul_comm]

/-- A sum over colours of a function of the `F`-class is `h 2 ^ e` times the sum over classes. -/
theorem sum_comp_fClass (C : SeparatedChart P L X) (g : Fin C.h × Fin C.s → ℂ) :
    ∑ w, g (fClass C w) = ((C.h * 2 ^ C.e : ℕ) : ℂ) * ∑ z, g z := by
  rw [← Finset.sum_fiberwise Finset.univ (fClass C), Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Finset.sum_congr rfl fun w hw => by rw [(Finset.mem_filter.mp hw).2], Finset.sum_const,
    card_fClass_fibre, nsmul_eq_mul]

/-- The three-slot equality lifts to two `F` indicators with one mark
identified. -/
theorem LiftSet.eqThree (C : SeparatedChart P L X)
    (hF : (fun x : Fin 2 → Fin L.order => fIndicator C (x 0) (x 1)) ∈ ApproxEven P L 2) :
    (fun l => Residual.eqThree (l.map (fClass C))) ∈ LiftSet P L 3 := by
  have J := ApproxEven.juxt hF hF
  have R := ApproxEven.rotate (a := 2) J
  have M := ApproxEven.merge (a := 2) (b := 1) R
  refine ApproxEven.congr M fun z => ?_
  simp only [List.ofFn_succ, List.ofFn_zero, List.map_cons, List.map_nil, Residual.eqThree]
  simp only [Function.comp_apply, copyGatherPins, finRotate_apply, fIndicator]
  have e1 : ((0 : Fin 2).castAdd 2 + 1 : Fin 4) = 1 := by decide
  simp only [Fin.append, Fin.addCases, Fin.castAdd, Fin.natAdd, Fin.castLT, Fin.subNat]
  simp (config := { decide := true })
  by_cases h1 : fClass C (z 0) = fClass C (z 1) <;> by_cases h2 : fClass C (z 1) = fClass C (z 2) <;>
    simp_all [eq_comm]

/-- **The lift of the residual calculus** (Section 36, induction on the plane
closure). -/
theorem LiftSet.planeGen (C : SeparatedChart P L X) {K : Type} [Field K] (ι : K →+* ℂ)
    (hF : (fun x : Fin 2 → Fin L.order => fIndicator C (x 0) (x 1)) ∈ ApproxEven P L 2) :
    ∀ {n : ℕ} {f : List (Fin C.h × Fin C.s) → ℂ},
      Residual.PlaneGen (fun n => SymPlGH.Hardness.Ordinary.compressF C ''
        {T ∈ ApproxEven P L n | ∀ x, T x ∈ Set.range ι}) n f →
      (fun l => f (l.map (fClass C))) ∈ LiftSet P L n := by
  intro n f hf
  induction hf with
  | gen h =>
    obtain ⟨T, ⟨hT, -⟩, rfl⟩ := h
    exact LiftSet.compressF C hF hT
  | congr _ h ih => exact LiftSet.congr ih fun l hl => h _ (by simp [hl])
  | juxt _ _ ihf ihg =>
    exact LiftSet.congr (LiftSet.juxt ihf ihg) fun l _ => by simp [List.map_take, List.map_drop]
  | @contract m k f _ ih =>
    have c := LiftSet.smul (LiftSet.contract ih) ((C.h * 2 ^ C.e : ℕ) : ℂ)⁻¹
    refine LiftSet.congr c fun l _ => ?_
    simp only [List.map_append, List.map_take, List.map_drop, List.map_cons]
    rw [sum_comp_fClass C (fun z => f (List.take m (l.map (fClass C)) ++ z :: z ::
      List.drop m (l.map (fClass C))))]
    have hκ : ((C.h * 2 ^ C.e : ℕ) : ℂ) ≠ 0 := by
      have : 0 < C.h := by have := C.two_le_h; omega
      exact_mod_cast (Nat.mul_pos this (Nat.two_pow_pos _)).ne'
    field_simp
  | rotate _ ih =>
    exact LiftSet.congr (LiftSet.rotate ih) fun l _ => by simp [List.map_rotate]
  | mirror _ ih =>
    exact LiftSet.congr (LiftSet.mirror ih) fun l _ => by simp [List.map_reverse]
  | equality => exact LiftSet.eqThree C hF

/-- **The lift of the residual calculus** (Section 36): the `F`-lift of every
member of `Σ` is an approximable even tensor, given that the indicator of
the code `F` is one. -/
theorem residualCalculus_lift (C : SeparatedChart P L X) {K : Type} [Field K] (ι : K →+* ℂ)
    (hF : (fun x : Fin 2 → Fin L.order => fIndicator C (x 0) (x 1)) ∈ ApproxEven P L 2)
    {n : ℕ} {f : List (Fin C.h × Fin C.s) → ℂ} (hf : f ∈ (residualCalculus C ι).mem n) :
    (fun u : Fin n → Fin L.order => f (List.ofFn fun j => fClass C (u j))) ∈ ApproxEven P L n := by
  have h := LiftSet.planeGen C ι hF hf
  refine ApproxEven.congr h fun u => ?_
  simp only [List.map_ofFn]
  rfl

end SymPlGH.Hardness.Ordinary
