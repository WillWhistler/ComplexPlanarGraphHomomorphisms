module

public import SymPlGH.Paper.FiniteType.Tractability

@[expose] public section

attribute [local simp] Function.swap

/-!
# Finite type of a zero-free matrix

For a zero-free symmetric algebraic matrix `M`, finite type is the same as
being a nonzero scalar multiple of a Hadamard lift of finite type: an
ordinary periodic lift with unit scale (Section 2). The forward direction is the zero-free case of
the Normal form lemma;
the backward direction holds because a scalar multiplies every gadget value
by a power of itself, so it changes no ray.
-/

noncomputable section

namespace SymPlGH.Paper.FiniteType

open SymPlGH.GHStatement SymPlGH.Assembly SymPlGH.FiniteType SymPlGH PlanarHom

section Scalar

variable {C K : Type} [Fintype C] [Field K]

theorem boundaryGraphValue_smul {n : ℕ} {V E : Type} [Fintype V] [Fintype E]
    (G : MultiGraph (Fin n ⊕ V) E) (c : K) (D : Matrix C C K) (x : Fin n → C) :
    boundaryGraphValue G (fun _ => c • D) (fun _ => 1) x =
      c ^ Fintype.card E * boundaryGraphValue G (fun _ => D) (fun _ => 1) x := by
  simp only [boundaryGraphValue, Finset.mul_sum, Matrix.smul_apply, smul_eq_mul,
    Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
  refine Finset.sum_congr rfl fun σ _ => ?_
  ring

theorem projectiveRay_ordinaryMarkedTensors_smul {c : K} (hc : c ≠ 0) (D : Matrix C C K) (m : ℕ) :
    projectiveRay K '' ordinaryMarkedTensors (c • D) m =
      projectiveRay K '' ordinaryMarkedTensors D m := by
  have key : ∀ {V E : Type} [Fintype V] [Fintype E] (G : MultiGraph (Fin m ⊕ V) E),
      projectiveRay K (boundaryGraphValue G (fun _ => c • D) (fun _ => 1)) =
        projectiveRay K (boundaryGraphValue G (fun _ => D) (fun _ => 1)) := by
    intro V E _ _ G
    have hf : boundaryGraphValue G (fun _ => c • D) (fun _ => 1) =
        (c ^ Fintype.card E) • boundaryGraphValue G (fun _ => D) (fun _ => 1) := by
      funext x
      exact boundaryGraphValue_smul G c D x
    rw [hf]
    exact Submodule.span_singleton_smul_eq (IsUnit.mk0 _ (pow_ne_zero _ hc)) _
  ext r
  constructor
  · rintro ⟨f, ⟨V, E, _, _, G, hD, A, hA, rfl⟩, rfl⟩
    have hA' : A = fun _ => c • D := funext fun e => hA e
    subst hA'
    exact ⟨_, ⟨V, E, inferInstance, inferInstance, G, hD, fun _ => D, fun _ => rfl,
      rfl⟩, (key G).symm⟩
  · rintro ⟨f, ⟨V, E, _, _, G, hD, A, hA, rfl⟩, rfl⟩
    have hA' : A = fun _ => D := funext fun e => hA e
    subst hA'
    exact ⟨_, ⟨V, E, inferInstance, inferInstance, G, hD, fun _ => c • D, fun _ => rfl, rfl⟩, key G⟩

/-- Finite raw type is unchanged by a nonzero scalar. -/
theorem ordinaryFRT_smul_iff {c : K} (hc : c ≠ 0) (D : Matrix C C K) :
    OrdinaryFRT (c • D) ↔ OrdinaryFRT D := by
  rw [ordinaryFRT_iff_distinct, ordinaryFRT_iff_distinct]
  simp only [projectiveRay_ordinaryMarkedTensors_smul hc]

end Scalar

section Lift

variable {q : ℕ}

/-- An ordinary lift divided by its scale is an ordinary lift with unit scale. -/
def normalizeLift {D : Matrix (Fin q) (Fin q) ℂ} (L : OrdinaryLift fun i j => D i j) :
    OrdinaryLift fun i j => (L.scale⁻¹ • D) i j :=
  { L.toPeriodicLift with
    scale := 1
    scale_ne_zero := one_ne_zero
    entry := fun x y => by
      rw [Matrix.smul_apply, smul_eq_mul, L.entry x y, ← mul_assoc, ← mul_assoc, ← mul_assoc,
        inv_mul_cancel₀ L.scale_ne_zero]
    class_eq := L.class_eq
    phase_eq := L.phase_eq
    core_symmetric := L.core_symmetric }

@[simp] theorem normalizeLift_scale {D : Matrix (Fin q) (Fin q) ℂ}
    (L : OrdinaryLift fun i j => D i j) : (normalizeLift L).scale = 1 := rfl

/-- A one-colour matrix with a nonzero entry is an ordinary lift of order one. -/
def ordinaryLiftOfOne (D : Matrix (Fin 1) (Fin 1) ℂ) (h : D 0 0 ≠ 0) :
    OrdinaryLift fun i j => D i j where
  order := 1
  order_pos := one_pos
  rowClass := fun _ => 0
  colClass := fun _ => 0
  rowSize := 1
  colSize := 1
  rowSize_pos := one_pos
  colSize_pos := one_pos
  row_card := fun _ => by
    rw [Fintype.card_eq_one_iff]
    exact ⟨⟨0, Subsingleton.elim _ _⟩, fun y => Subtype.ext (Subsingleton.elim _ _)⟩
  col_card := fun _ => by
    rw [Fintype.card_eq_one_iff]
    exact ⟨⟨0, Subsingleton.elim _ _⟩, fun y => Subtype.ext (Subsingleton.elim _ _)⟩
  scale := D 0 0
  scale_ne_zero := h
  rowPhase := fun _ => 1
  colPhase := fun _ => 1
  core := 1
  rowPhase_torsion := fun _ => ⟨1, one_pos, one_pow 1⟩
  colPhase_torsion := fun _ => ⟨1, one_pos, one_pow 1⟩
  core_torsion := fun a b => ⟨1, one_pos, by
    rw [Subsingleton.elim a b, Matrix.one_apply_eq, one_pow]⟩
  hadamard := by
    rw [Matrix.conjTranspose_one, Matrix.one_mul, Nat.cast_one, one_smul]
  entry := fun x y => by
    rw [Subsingleton.elim x 0, Subsingleton.elim y 0, Matrix.one_apply_eq]
    ring
  class_eq := rfl
  phase_eq := rfl
  core_symmetric := Matrix.transpose_one

end Lift

/-- A zero-free symmetric complex matrix of finite raw type is an ordinary
periodic lift, by the zero-free case of the Normal form lemma. -/
theorem ordinaryLift_of_zeroFree (hN : NormalFormLemma) {q : ℕ} (hq : 0 < q)
    (N : Matrix (Fin q) (Fin q) ℂ) (hsymm : N.IsSymm) (zf : ∀ i j, N i j ≠ 0)
    (finite : OrdinaryFRT N) : Nonempty (OrdinaryLift fun i j => N i j) := by
  by_cases one : q = 1
  · subst one
    exact ⟨ordinaryLiftOfOne N (zf 0 0)⟩
  have connected : (supportGraph N).Connected := by
    have : Nonempty (Fin q) := ⟨⟨0, hq⟩⟩
    refine SimpleGraph.Connected.mk fun i j => ?_
    by_cases h : i = j
    · rw [h]
    · exact SimpleGraph.Adj.reachable ((SimpleGraph.fromRel_adj _ _ _).mpr ⟨h, Or.inl (zf i j)⟩)
  have flat := flat_of_ordinaryFRT N (RingHom.id ℂ) finite
  have e : N.map (RingHom.id ℂ) = N := by
    ext i j
    rfl
  rw [e] at flat
  rcases hN N hsymm (by omega) connected flat.1 flat.2 with ⟨_, L⟩ | ⟨side, hside, _⟩
  · exact L
  · exact absurd ((hside ⟨0, hq⟩ ⟨0, hq⟩).mpr rfl) (zf _ _)

/-- **Finite type of a zero-free matrix**, given the Normal form lemma: a
zero-free symmetric algebraic matrix `M` (at an exact presentation, read in
`ℂ`) has finite type if and only if it is a nonzero scalar multiple of a
Hadamard lift of finite type, that is of an ordinary periodic lift with unit
scale whose matrix has finite raw type. -/
theorem zeroFree_frt_iff_of (hN : NormalFormLemma) {q : ℕ} (P : Presentation q) (hq : 0 < q)
    (zf : ∀ i j, P.interaction.table i j ≠ 0) :
    OrdinaryFRT (Matrix.of P.interaction.table) ↔
      ∃ (c : ℂ) (D : Matrix (Fin q) (Fin q) ℂ), c ≠ 0 ∧
        (∀ i j, P.field.complexEmbedding (P.interaction.table i j) = c * D i j) ∧
        (∃ L : OrdinaryLift (fun i j => D i j), L.scale = 1) ∧ OrdinaryFRT D := by
  let ι := P.field.complexEmbedding
  let N : Matrix (Fin q) (Fin q) ℂ := (Matrix.of P.interaction.table).map ι
  have hNfrt : OrdinaryFRT N ↔ OrdinaryFRT (Matrix.of P.interaction.table) :=
    ordinaryFRT_map_iff _ ι
  constructor
  · intro finite
    have fN : OrdinaryFRT N := hNfrt.mpr finite
    have hsymm : N.IsSymm := by
      ext i j
      exact congrArg ι (P.interaction.symmetric j i)
    have zfN : ∀ i j, N i j ≠ 0 := fun i j => (map_ne_zero ι).mpr (zf i j)
    obtain ⟨L⟩ := ordinaryLift_of_zeroFree hN hq N hsymm zfN fN
    refine ⟨L.scale, L.scale⁻¹ • N, L.scale_ne_zero, fun i j => ?_, ⟨normalizeLift L, rfl⟩,
      (ordinaryFRT_smul_iff (inv_ne_zero L.scale_ne_zero) N).mpr fN⟩
    rw [Matrix.smul_apply, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ L.scale_ne_zero, one_mul]
    rfl
  · rintro ⟨c, D, hc, hD, -, finite⟩
    have hND : N = c • D := by
      ext i j
      exact hD i j
    rw [← hNfrt, hND, ordinaryFRT_smul_iff hc]
    exact finite

/-- **Finite type of a zero-free matrix.** A zero-free symmetric algebraic
matrix `M` (at an exact presentation, read in `ℂ`) has finite type if and
only if it is a nonzero scalar multiple of a Hadamard lift of finite type,
that is of an ordinary periodic lift with unit scale whose matrix has finite
raw type. -/
theorem zeroFree_frt_iff {q : ℕ} (P : Presentation q) (hq : 0 < q)
    (zf : ∀ i j, P.interaction.table i j ≠ 0) :
    OrdinaryFRT (Matrix.of P.interaction.table) ↔
      ∃ (c : ℂ) (D : Matrix (Fin q) (Fin q) ℂ), c ≠ 0 ∧
        (∀ i j, P.field.complexEmbedding (P.interaction.table i j) = c * D i j) ∧
        (∃ L : OrdinaryLift (fun i j => D i j), L.scale = 1) ∧ OrdinaryFRT D :=
  zeroFree_frt_iff_of normalFormLemma P hq zf

end SymPlGH.Paper.FiniteType
