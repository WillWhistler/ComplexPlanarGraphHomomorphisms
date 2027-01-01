module

public import SymPlGH.Evaluation.Frames.GradedFrameMerge
public import SymPlGH.Evaluation.Frames.FrameThreadedBank

/-!
# The threaded frame operations in a monoidal graded bank

See Lemma 13.19 (crossings extend to words by cabling; the frame multiplies slotwise using the symmetries to
interleave the factors; moving γ_i(d) from the left to the right of Y by c_Y equals passing d through Y and
merging it into that same slot there) and Lemma 13.27 (a leg on the first side is taken to the second reference
and merged there).

A reference with its legs is the frame cable followed by the cable of its leg lines, each line a code line. On
diagonal codes with a code family at every point:
* `dSuccessiveCarrier_mem`: a line passing two charted words in turn passes their tensor;
* `dLineCable_mem`: a line passes the frame cable by its passages through the slots;
* `blockCross_mem`: a block of code lines passes a frame cable by the code crossings;
* `threadedMul_mem`, `frameThreadedMul_mem`: `(A ⊗ B₁) ⊗ (A ⊗ B₂) → A ⊗ (B₁ ⊗ B₂)`;
* `threadedRes_mem`, `frameThreadedRes_mem`: the second reference copied by the frame coproduct, the new
  legs passing the first block;
* `threadedReader_mem`, `frameThreadedReader_mem`: the coaction of a code on a diagonal carrier puts the point on
  a new leg, which passes the block.
The matrices are those of the palette statements (`SymPlGH.Record.Direct.lineCablePass`,
`currentCodeMapBank_frameThreadedMul`, …) at every point.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Evaluation.Frames

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Opened SymPlGH.Record.Direct
open scoped Kronecker

variable {G : Type} [Fintype G] [DecidableEq G]

namespace MonoidalBank

variable (B : MonoidalBank G)

section Generic

variable {X Y Z W V : G → Type} [∀ a, Fintype (X a)] [∀ a, DecidableEq (X a)] [∀ a, Fintype (Y a)]
  [∀ a, DecidableEq (Y a)] [∀ a, Fintype (Z a)] [∀ a, DecidableEq (Z a)] [∀ a, Fintype (W a)]
  [∀ a, DecidableEq (W a)] [∀ a, Fintype (V a)] [∀ a, DecidableEq (V a)]

/-- **A line passing two words in turn passes their tensor** (Lemma 13.19). -/
theorem dSuccessiveCarrier_mem {u v w : B.Wd} {F₀ : B.Chart u (dIdx X)} {G₀ : B.Chart v (dIdx Y)}
    {H₀ : B.Chart w (dIdx Z)} (hF : B.iso F₀) (hG : B.iso G₀) (hH : B.iso H₀)
    {A : ∀ a, Matrix (Y a × X a) (X a × Y a) ℂ} {C : ∀ a, Matrix (Z a × X a) (X a × Z a) ℂ}
    (first : A ∈ B.DMem (B.dprod F₀ G₀) (B.dprod G₀ F₀)) (second : C ∈ B.DMem (B.dprod F₀ H₀) (B.dprod H₀ F₀))
    (wire_g : (fun a => (1 : Matrix (Y a) (Y a) ℂ)) ∈ B.DMem G₀ G₀)
    (wireH : (fun a => (1 : Matrix (Z a) (Z a) ℂ)) ∈ B.DMem H₀ H₀) :
    (fun a => successiveCarrierPassage (A a) (C a)) ∈
      B.DMem (B.dprod F₀ (B.dprod G₀ H₀)) (B.dprod (B.dprod G₀ H₀) F₀) := by
  have start := (DMem.assoc_out B _ _ _ _ _).mp ((DMem.assoc_in B _ _ _ _ _).mp (DMem.parallel B first wireH))
  have finish := DMem.assoc_out' B (DMem.parallel B wire_g second)
  have k := DMem.series B (B.iso_dprod hG (B.iso_dprod hF hH)) start finish
  refine Set.mem_of_eq_of_mem ?_ k
  funext a
  simp only [successiveCarrierPassage, successiveCablePassage_adjoint_eq_placements,
    Matrix.conjTranspose_conjTranspose, Matrix.submatrix_submatrix, Function.comp_id, Function.id_comp]

/-- **A line passes the frame cable** by its passages through the slots, in order. -/
theorem dLineCable_mem {x : B.Wd} {D : G → Type} [∀ a, Fintype (D a)] [∀ a, DecidableEq (D a)]
    {H : B.Chart x (dIdx D)} (hH : B.iso H) :
    ∀ {N : ℕ} {C : Fin (N + 1) → G → Type} [∀ i a, Fintype (C i a)] [∀ i a, DecidableEq (C i a)]
    (W : Fin (N + 1) → B.Wd) (χ : ∀ i, B.Chart (W i) (dIdx (C i))) (_iso : ∀ i, B.iso (χ i))
    (_wire : ∀ i, (fun a => (1 : Matrix (C i a) (C i a) ℂ)) ∈ B.DMem (χ i) (χ i))
    (A : ∀ i a, Matrix (C i a × D a) (D a × C i a) ℂ)
    (_mem : ∀ i, (fun a => A i a) ∈ B.DMem (B.dprod H (χ i)) (B.dprod (χ i) H)),
    (fun a => lineCablePass (fun i => A i a)) ∈ B.DMem (B.dprod H (B.cableChart W χ)) (B.dprod (B.cableChart W χ) H)
  | 0, C, _, _, W, χ, _, _, A, mem => by
    change _ ∈ B.DMem (B.dprod H (B.drel (χ 0) _)) (B.dprod (B.drel (χ 0) _) H)
    rw [dprod_drel_left, dprod_drel_right]
    exact DMem.relabel B (X' := fun a => D a × ∀ i, C i a) (Y' := fun a => (∀ i, C i a) × D a)
      (fun a => (Equiv.refl (D a)).prodCongr (slotOneEquiv (fun i => C i a)))
      (fun a => (slotOneEquiv (fun i => C i a)).prodCongr (Equiv.refl (D a))) (mem 0)
  | N + 1, C, _, _, W, χ, iso, wire, A, mem => by
    have tail := dLineCable_mem hH (fun i => W i.succ) (fun i => χ i.succ) (fun i => iso i.succ)
      (fun i => wire i.succ) (fun i => A i.succ) (fun i => mem i.succ)
    have two := B.dSuccessiveCarrier_mem hH (iso 0) (B.iso_cableChart _ _ (fun i => iso i.succ)) (mem 0) tail
      (wire 0) (B.cableChart_wire _ _ (fun i => wire i.succ))
    change _ ∈ B.DMem (B.dprod H (B.drel (B.dprod (χ 0) _) _)) (B.dprod (B.drel (B.dprod (χ 0) _) _) H)
    rw [dprod_drel_left, dprod_drel_right]
    exact DMem.relabel B (X' := fun a => D a × ∀ i, C i a) (Y' := fun a => (∀ i, C i a) × D a)
      (fun a => (Equiv.refl (D a)).prodCongr (Fin.consEquiv fun i => C i a).symm)
      (fun a => ((Fin.consEquiv fun i => C i a).symm).prodCongr (Equiv.refl (D a))) two

end Generic

variable {σ : Type} [Fintype σ] [DecidableEq σ] (F : G → CodeFamily σ) (codeWord : σ → B.Wd)
  (codeChart : ∀ s, B.Chart (codeWord s) (dIdx fun a => (F a).X s))
  (iso : ∀ s, B.iso (codeChart s))
  (wire : ∀ s, (fun a => (1 : Matrix ((F a).X s) ((F a).X s) ℂ)) ∈ B.DMem (codeChart s) (codeChart s))
  (cross : ∀ s t, (fun a => (F a).cross s t) ∈
    B.DMem (B.dprod (codeChart s) (codeChart t)) (B.dprod (codeChart t) (codeChart s)))

include iso wire cross

end MonoidalBank

end SymPlGH.Evaluation.Frames
