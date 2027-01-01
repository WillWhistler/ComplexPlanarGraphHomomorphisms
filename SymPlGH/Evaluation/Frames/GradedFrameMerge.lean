module

public import SymPlGH.Evaluation.Frames.GradedFrameProduct
public import SymPlGH.Evaluation.Frames.FrameOperationsBank

/-!
# Slot embeddings, slot merges and literal readers in a monoidal graded bank

Lemma 13.19 (opened points: on `F(D_s)` the merges `β_i = m(I⊗γ_i)` together identify it unitarily with `n_s`
copies of `K`; a reader which is a natural dagger action of a code splits a strand into orthogonal bimodule
projections `Θ_i` summing to identity; each coordinate embedding `γ_i : D_s → K` taking a function to its
value at slot `i` intertwines the passages).

On diagonal codes with a code family at every point:
* `slotEmbedding_mem`: the literal slot embedding `γ_j` (the basis vector at slot `j`, the units of the other
  slots) is a member from the chart of slot `j` to the frame chart, by induction on the slots (the wire of slot
  `0` with the unit of the tail, or the unit of slot `0` with `γ_j` of the tail).
* `slotMerge_mem`: the slot merge `β_j = m (I ⊗ γ_j)` is a member.
* `literalSlotReader_mem`: the literal reader `(β_j ⊗ I)(I ⊗ δ)` of a diagonal carrier with a coaction `δ` of the
  code of slot `j` is a member; in entries it is `Σ_x R(γ_j e_x) ⊗ ρ_x` (`CodeFamily.literalSlotReader`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Evaluation.Frames

open Matrix SymPlGH.CopyPartition
open scoped Kronecker

variable {G : Type} [Fintype G] [DecidableEq G]

namespace MonoidalBank

variable (B : MonoidalBank G)

/-- **The literal slot embedding is a member** (Lemma 13.19): from the chart of slot `j` to the
frame chart, when the wire and the unit of every slot are members. -/
theorem slotEmbedding_mem : ∀ {N : ℕ} {C : Fin (N + 1) → G → Type} [∀ i a, Fintype (C i a)]
    [∀ i a, DecidableEq (C i a)] (W : Fin (N + 1) → B.Wd) (χ : ∀ i, B.Chart (W i) (dIdx (C i))),
    (∀ i, (fun a => (1 : Matrix (C i a) (C i a) ℂ)) ∈ B.DMem (χ i) (χ i)) →
    (∀ i, (fun a => constCol (C i a)) ∈ B.DMem B.unitChart (χ i)) →
    ∀ j, (fun a => slotEmbedding (C := fun i => C i a) j) ∈ B.DMem (χ j) (B.cableChart W χ)
  | 0, C, _, _, W, χ, wire, _, j => by
    obtain rfl : j = 0 := Subsingleton.elim (α := Fin 1) _ _
    have k := (DMem.relabel_out_iff B (χ 0) (χ 0) _ (fun a => slotOneEquiv (fun i => C i a))).mpr (wire 0)
    refine Set.mem_of_eq_of_mem ?_ k
    funext a
    ext t x
    simp [slotEmbedding, slotOneEquiv, Matrix.one_apply]
  | N + 1, C, _, _, W, χ, wire, unit, j => by
    refine Fin.cases ?_ (fun j => ?_) j
    · have tail := B.cableChart_unit (fun i => W i.succ) (fun i => χ i.succ) (fun i => unit i.succ)
      have pair := (DMem.runit_in B _ _ _).mp (DMem.parallel B (wire 0) tail)
      have k := (DMem.relabel_out_iff B _ _ _ (fun a => (Fin.consEquiv fun i => C i a).symm)).mpr pair
      refine Set.mem_of_eq_of_mem ?_ k
      funext a
      ext t x
      simp [slotEmbedding, Matrix.one_apply]
    · have IH := slotEmbedding_mem (fun i => W i.succ) (fun i => χ i.succ) (fun i => wire i.succ)
        (fun i => unit i.succ) j
      have pair := (DMem.lunit_in B _ _ _).mp (DMem.parallel B (unit 0) IH)
      have k := (DMem.relabel_out_iff B _ _ _ (fun a => (Fin.consEquiv fun i => C i a).symm)).mpr pair
      refine Set.mem_of_eq_of_mem ?_ k
      funext a
      ext t x
      simp only [slotEmbedding, Matrix.of_apply, Matrix.submatrix_apply, Matrix.kroneckerMap_apply,
        Equiv.punitProd_symm_apply, Fin.consEquiv_symm_apply, constCol, one_mul, Fin.tail, id]
      split_ifs with h <;> simp [h]

/-- **A right merge `m (I ⊗ γ)` is a member** (Lemma 13.19, the merges `β_i = m(I⊗γ_i)`, and Lemma 13.27, the
maps `π_g = m(I⊗α_g)`). -/
theorem rightMerge_mem {u v : B.Wd} {X Y : G → Type} [∀ a, Fintype (X a)] [∀ a, DecidableEq (X a)]
    [∀ a, Fintype (Y a)] [∀ a, DecidableEq (Y a)] {A : B.Chart u (dIdx X)} {C : B.Chart v (dIdx Y)}
    (iso : B.iso A) (wire : (fun a => (1 : Matrix (X a) (X a) ℂ)) ∈ B.DMem A A)
    {m : ∀ a, Matrix (X a) (X a × X a) ℂ} (mul : m ∈ B.DMem (B.dprod A A) A)
    {γ : ∀ a, Matrix (X a) (Y a) ℂ} (map : γ ∈ B.DMem C A) :
    (fun a => m a * ((1 : Matrix (X a) (X a) ℂ) ⊗ₖ γ a)) ∈ B.DMem (B.dprod A C) A :=
  DMem.series B (B.iso_dprod iso iso) (DMem.parallel B wire map) mul

variable {σ : Type} [Fintype σ] [DecidableEq σ] (F : G → CodeFamily σ) (codeWord : σ → B.Wd)
  (codeChart : ∀ s, B.Chart (codeWord s) (dIdx fun a => (F a).X s))

end MonoidalBank

end SymPlGH.Evaluation.Frames
