module

public import SymPlGH.Evaluation.Frames.CompressedPassage

/-!
# The product law of the compressed passage

Lemma 13.19: the passage of the reference through a carrier is natural for the
product of the reference. For the cable of a carrier of a code family this is `frameMul_cable`
(the frame product law). On orthonormal coordinates `ι` of a subspace of the frame that is closed
under the frame product and whose range projection commutes with the cable (the regular range), the
compressed passage satisfies the product law of the record datum (`compPass_mul`, the form of
`RecordDatum.Laws.passage_mul`) for the compressed product `compMul = ιᴴ m (ι ⊗ ι)`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Frames.CodeFamily

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Opened
open scoped Matrix Kronecker

variable {σ : Type} [Fintype σ] [DecidableEq σ] (F : CodeFamily σ)
  {Y : Type} [Fintype Y] [DecidableEq Y]

/-- The compressed frame product `ιᴴ m (ι ⊗ ι)`, at `(t, (x, z))`. -/
def compMulOf {N : ℕ} (sort : Fin N → σ) {k : ℕ} (ι : Matrix (F.Tup sort) (Fin k) ℂ) :
    Matrix (Fin k) (Fin k × Fin k) ℂ :=
  Matrix.of fun t xz => ∑ d, ∑ e, ∑ f, star (ι d t) * F.frameMul sort d (e, f) * ι e xz.1 * ι f xz.2

/-- The blockwise commutation of the cable with the range projection `Q = ι ιᴴ`. -/
theorem cable_commute_blocks (P : F.Carrier Y) {N : ℕ} (sort : Fin N → σ) {k : ℕ}
    (ι : Matrix (F.Tup sort) (Fin k) ℂ)
    (comm : F.framePassage P sort * ((ι * ιᴴ) ⊗ₖ (1 : Matrix Y Y ℂ)) =
      ((1 : Matrix Y Y ℂ) ⊗ₖ (ι * ιᴴ)) * F.framePassage P sort)
    (a c' : F.Tup sort) :
    ∑ c, (ι * ιᴴ) c c' • cableBlocks (fun i => P.pass (sort i)) a c =
      ∑ a', (ι * ιᴴ) a a' • cableBlocks (fun i => P.pass (sort i)) a' c' := by
  set Q := ι * ιᴴ with hQ
  set B := cableBlocks (fun i => P.pass (sort i)) with hB
  ext y y₂
  have h := congrFun₂ comm (y, a) (c', y₂)
  simp only [framePassage, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
    Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h
  have rhs : ∀ (g : Y → F.Tup sort → ℂ), (∑ x : Y, ∑ a' : F.Tup sort, if y = x then g x a' else 0) =
      ∑ a', g y a' := by
    intro g
    rw [Finset.sum_eq_single y (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
    simp
  rw [rhs] at h
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  rw [Finset.sum_congr rfl fun c _ => mul_comm _ _]
  exact h

variable (P : F.Carrier Y) {N : ℕ} (sort : Fin N → σ) {k : ℕ} (ι : Matrix (F.Tup sort) (Fin k) ℂ)

/-- The cable read on one coordinate at its input: `Bι a x = ∑_c ι(c, x) B(a, c)`. -/
def cableIn (a : F.Tup sort) (x : Fin k) : Matrix Y Y ℂ :=
  ∑ c, ι c x • cableBlocks (fun i => P.pass (sort i)) a c

/-- Entrywise formula for the compressed passage. -/
theorem compPass_apply' (y' : Y) (v u : Fin k) (y : Y) :
    F.compPass P sort ι (y', v) (u, y) = ∑ a, star (ι a v) * F.cableIn P sort ι a u y' y := by
  rw [compPass_apply, Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [cableIn, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  ring

/-- The range projection passes the cable read on coordinates. -/
theorem sum_proj_cableIn (iso : ιᴴ * ι = 1)
    (comm : F.framePassage P sort * ((ι * ιᴴ) ⊗ₖ (1 : Matrix Y Y ℂ)) =
      ((1 : Matrix Y Y ℂ) ⊗ₖ (ι * ιᴴ)) * F.framePassage P sort) (r : F.Tup sort) (z : Fin k) :
    ∑ a, (ι * ιᴴ) r a • F.cableIn P sort ι a z = F.cableIn P sort ι r z := by
  have Qι : ∀ c'', ∑ c, (ι * ιᴴ) c'' c * ι c z = ι c'' z := by
    intro c''
    have := congrFun₂ (show ι * ιᴴ * ι = ι by rw [Matrix.mul_assoc, iso, Matrix.mul_one]) c'' z
    simpa only [Matrix.mul_apply] using this
  calc ∑ a, (ι * ιᴴ) r a • F.cableIn P sort ι a z
      = ∑ c, ι c z • ∑ a, (ι * ιᴴ) r a • cableBlocks (fun i => P.pass (sort i)) a c := by
        simp only [cableIn, Finset.smul_sum, smul_smul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun a _ => ?_
        rw [mul_comm]
    _ = ∑ c, ι c z • ∑ c'', (ι * ιᴴ) c'' c • cableBlocks (fun i => P.pass (sort i)) r c'' := by
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [cable_commute_blocks F P sort ι comm r c]
    _ = F.cableIn P sort ι r z := by
        simp only [cableIn, Finset.smul_sum, smul_smul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun c'' _ => ?_
        rw [← Finset.sum_smul]
        congr 1
        rw [← Qι c'']
        refine Finset.sum_congr rfl fun c _ => ?_
        ring

/-- **The product law on the cable read on coordinates** (Lemma 13.19, from `frameMul_cable`):
`∑_t m̃(t; x, z) Bι(a, t) = ∑_{x', z'} m(a; x', z') Bι(x', x) Bι(z', z)`, when the coordinates span a
subspace closed under the frame product. -/
theorem cableIn_mul
    (mulIn : ∀ c x z, ∑ t, ι c t * F.compMulOf sort ι t (x, z) =
      ∑ e, ∑ f, F.frameMul sort c (e, f) * ι e x * ι f z)
    (a : F.Tup sort) (x z : Fin k) :
    ∑ t, F.compMulOf sort ι t (x, z) • F.cableIn P sort ι a t =
      ∑ x', ∑ z', F.frameMul sort a (x', z') • (F.cableIn P sort ι x' x * F.cableIn P sort ι z' z) := by
  have cable := F.frameMul_cable (fun s => P.pass s) (fun s => P.magic s) (fun s t => P.braid s t) sort a
  set B := cableBlocks (fun i => P.pass (sort i)) with hB
  calc ∑ t, F.compMulOf sort ι t (x, z) • F.cableIn P sort ι a t
      = ∑ c, (∑ t, ι c t * F.compMulOf sort ι t (x, z)) • B a c := by
        simp only [cableIn, Finset.smul_sum, smul_smul, Finset.sum_smul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun t _ => ?_
        rw [mul_comm]
    _ = ∑ c, (∑ e, ∑ f, F.frameMul sort c (e, f) * ι e x * ι f z) • B a c := by
        simp only [mulIn]
    _ = ∑ e, ∑ f, (ι e x * ι f z) • ∑ c, F.frameMul sort c (e, f) • B a c := by
        simp only [Finset.sum_smul, Finset.smul_sum, smul_smul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun e _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun c _ => ?_
        congr 1
        ring
    _ = ∑ e, ∑ f, (ι e x * ι f z) • ∑ x', ∑ z', F.frameMul sort a (x', z') • (B x' e * B z' f) := by
        simp only [cable]
    _ = ∑ x', ∑ z', F.frameMul sort a (x', z') • (F.cableIn P sort ι x' x * F.cableIn P sort ι z' z) := by
        simp only [cableIn, Finset.sum_mul_sum, Finset.smul_sum, smul_mul_smul_comm, smul_smul,
          ← Fintype.sum_prod_type']
        exact Fintype.sum_equiv ⟨fun p => (p.2.2.1, p.2.2.2, p.1, p.2.1), fun p => (p.2.2.1, p.2.2.2, p.1, p.2.1),
          fun _ => rfl, fun _ => rfl⟩ _ _ (fun p => by
            simp only [Equiv.coe_fn_mk]
            congr 1
            ring)

omit [DecidableEq Y] in
/-- A reordering of a fivefold sum. -/
theorem reorder_five {T : Type} [Fintype T] (c₁ c₂ : Fin k → ℂ) (g : T → T → T → ℂ) (ι' : Matrix T (Fin k) ℂ) :
    ∑ s, ∑ t, c₁ s * c₂ t * (∑ d, ∑ p, ∑ r, g d p r * ι' p t * ι' r s) =
      ∑ d, ∑ p, ∑ r, g d p r * (∑ t, ι' p t * c₂ t) * (∑ s, ι' r s * c₁ s) := by
  simp only [Finset.mul_sum, Finset.sum_mul, ← Fintype.sum_prod_type']
  exact Fintype.sum_equiv ⟨fun q => (q.2.2.1, q.2.2.2.1, q.2.2.2.2, q.1, q.2.1),
    fun q => (q.2.2.2.1, q.2.2.2.2, q.1, q.2.1, q.2.2.1), fun _ => rfl, fun _ => rfl⟩ _ _
    (fun _ => by simp only [Equiv.coe_fn_mk]; ring)

/-- The range projection passes the cable read on coordinates, entrywise. -/
theorem proj_entry (iso : ιᴴ * ι = 1)
    (comm : F.framePassage P sort * ((ι * ιᴴ) ⊗ₖ (1 : Matrix Y Y ℂ)) =
      ((1 : Matrix Y Y ℂ) ⊗ₖ (ι * ιᴴ)) * F.framePassage P sort) (p : F.Tup sort) (x : Fin k) (y₁ y₂ : Y) :
    ∑ t, ι p t * ∑ a, star (ι a t) * F.cableIn P sort ι a x y₁ y₂ = F.cableIn P sort ι p x y₁ y₂ := by
  have h := congrFun₂ (F.sum_proj_cableIn P sort ι iso comm p x) y₁ y₂
  rw [← h]
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun t _ => ?_
  ring

/-- **The product law of the compressed passage** (Lemma 13.19), in the form of
`RecordDatum.Laws.passage_mul`: the passage of the compressed frame through a carrier is natural
for the compressed product. -/
theorem compPass_mul (iso : ιᴴ * ι = 1)
    (comm : F.framePassage P sort * ((ι * ιᴴ) ⊗ₖ (1 : Matrix Y Y ℂ)) =
      ((1 : Matrix Y Y ℂ) ⊗ₖ (ι * ιᴴ)) * F.framePassage P sort)
    (mulIn : ∀ c x z, ∑ t, ι c t * F.compMulOf sort ι t (x, z) =
      ∑ e, ∑ f, F.frameMul sort c (e, f) * ι e x * ι f z)
    (y' : Y) (v x : Fin k) (y : Y) (z : Fin k) :
    ∑ t, F.compPass P sort ι (y', v) (t, y) * F.compMulOf sort ι t (x, z) =
      ∑ y₁, ∑ s, ∑ t, F.compPass P sort ι (y₁, s) (z, y) * F.compPass P sort ι (y', t) (x, y₁) *
        F.compMulOf sort ι v (t, s) := by
  have lhs : ∑ t, F.compPass P sort ι (y', v) (t, y) * F.compMulOf sort ι t (x, z) =
      ∑ a, star (ι a v) * ∑ x', ∑ z', F.frameMul sort a (x', z') *
        ∑ y₁, F.cableIn P sort ι x' x y' y₁ * F.cableIn P sort ι z' z y₁ y := by
    simp only [compPass_apply']
    calc ∑ t, (∑ a, star (ι a v) * F.cableIn P sort ι a t y' y) * F.compMulOf sort ι t (x, z)
        = ∑ a, star (ι a v) * (∑ t, F.compMulOf sort ι t (x, z) • F.cableIn P sort ι a t) y' y := by
          simp only [Finset.sum_mul, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun t _ => ?_
          ring
      _ = _ := by
          simp_rw [F.cableIn_mul P sort ι mulIn]
          simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply]
  have rhs : ∑ y₁, ∑ s, ∑ t, F.compPass P sort ι (y₁, s) (z, y) * F.compPass P sort ι (y', t) (x, y₁) *
        F.compMulOf sort ι v (t, s) =
      ∑ y₁, ∑ d, ∑ p, ∑ r, star (ι d v) * F.frameMul sort d (p, r) * F.cableIn P sort ι p x y' y₁ *
        F.cableIn P sort ι r z y₁ y := by
    refine Finset.sum_congr rfl fun y₁ _ => ?_
    have re := reorder_five (fun s => F.compPass P sort ι (y₁, s) (z, y))
      (fun t => F.compPass P sort ι (y', t) (x, y₁)) (fun d p r => star (ι d v) * F.frameMul sort d (p, r)) ι
    simp only [compMulOf, Matrix.of_apply]
    rw [re]
    refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun r _ => ?_
    simp only [compPass_apply', proj_entry F P sort ι iso comm]
  rw [lhs, rhs]
  simp only [Finset.mul_sum, ← Fintype.sum_prod_type']
  exact Fintype.sum_equiv ⟨fun q => (q.2.2.2, q.1, q.2.1, q.2.2.1), fun q => (q.2.1, q.2.2.1, q.2.2.2, q.1),
    fun _ => rfl, fun _ => rfl⟩ _ _ (fun _ => by simp only [Equiv.coe_fn_mk]; ring)

end SymPlGH.Evaluation.Frames.CodeFamily
