module

public import SymPlGH.Evaluation.Frames.FrameRestrictCount
public import SymPlGH.Evaluation.Frames.SlotPermutation

/-!
# Adding several slots to a frame (Lemma 13.19)

See Lemma 13.19 (the frame of a family on slots of given sorts, its regular part; for frames the passage
follows by cabling and restricting) and Lemma 15.17 (the old codes inside the regular opening of the extended
family, with one regular restriction at the exterior).

Let `w` give the sorts of the slots of a frame and `new : Fin M → σ` the sorts of `M` further slots.
`extSort w M new` places the new slots first. The frame on `w` sits in the frame on `extSort w M new`
as the elements constant in the new slots, `v ↦ 1 ⊗ v` (`headChain`, the composite of `M` steps
`headMat`). Each property of one step (`FrameHeadConst`, `FrameRestrict`, `FrameRestrictPassage`,
`FrameRestrictCount`) iterates:

* `frameProd_headChain`, `headChain_frameUnit`: products and the unit are kept;
* `frameLeft_adj_unit_headChain`: the adjoint left multiplication by an element constant in the new
  slots, at the unit, is constant in the new slots;
* `framePassage_headChain`: for every carrier the passage of the big frame restricted to the
  elements constant in the new slots is the passage of the small frame;
* `regular_headChain`: `Q' H = Q' H Q`: a regular list stays regular when its new labels are
  forgotten;
* `regular_headChain_count`: `Q Hᴴ Q' H Q = c · Q` with `c = ∏_j (|X (new j)| − m_j)`, `m_j` the
  number of later slots of the sort of the new slot `j` (`chainCount`); and
  `chainCount_ne_zero`: `c ≠ 0` when no sort has more slots than labels in the big frame.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Evaluation.Frames.CodeFamily

open Matrix SymPlGH.CopyPartition Finset SymPlGH.Evaluation.Odd.Opened
open scoped Kronecker

variable {σ : Type} [Fintype σ] [DecidableEq σ] (F : CodeFamily σ) {n : ℕ} (w : Fin (n + 2) → σ)

/-- **The sorts of the frame with `M` new slots placed first.** -/
def extSort : ∀ M : ℕ, (Fin M → σ) → Fin ((n + M) + 2) → σ
  | 0, _ => w
  | M + 1, new => Fin.cons (new 0) (extSort M (Fin.tail new))

/-- Extending a sort word by no new slots leaves it unchanged. -/
theorem extSort_zero (new : Fin 0 → σ) : extSort w 0 new = w := rfl

/-- Extending a sort word by `M + 1` new slots puts the first new sort in front of the extension by
    the rest. -/
theorem extSort_succ (M : ℕ) (new : Fin (M + 1) → σ) :
    extSort w (M + 1) new = Fin.cons (new 0) (extSort w M (Fin.tail new)) := rfl

/-- One step: the elements of the frame without the first new slot as elements constant in it. -/
def headStep (M : ℕ) (new : Fin (M + 1) → σ) :
    Matrix (F.Tup (extSort w (M + 1) new)) (F.Tup (extSort w M (Fin.tail new))) ℂ :=
  F.headMat (extSort w (M + 1) new)

/-- **The elements of the frame on `w` as elements constant in the new slots.** -/
def headChain : ∀ (M : ℕ) (new : Fin M → σ), Matrix (F.Tup (extSort w M new)) (F.Tup w) ℂ
  | 0, _ => (1 : Matrix (F.Tup w) (F.Tup w) ℂ)
  | M + 1, new => F.headStep w M new * headChain M (Fin.tail new)

/-- The chain of head steps adding `M + 1` slots is one head step after the chain adding the rest. -/
theorem headChain_succ (M : ℕ) (new : Fin (M + 1) → σ) :
    F.headChain w (M + 1) new = F.headStep w M new * F.headChain w M (Fin.tail new) := rfl

section Step

variable (M : ℕ) (new : Fin (M + 1) → σ)

/-- A head step applied to a vector is the head-constant extension of the vector. -/
theorem headStep_mulVec (v : F.Tup (extSort w M (Fin.tail new)) → ℂ) :
    F.headStep w M new *ᵥ v = F.headConst (extSort w (M + 1) new) v :=
  F.headMat_mulVec (extSort w (M + 1) new) v

/-- The frame product on the extended word of two head-step images is the head-step image of their
    frame product. -/
theorem frameProd_headStep (v u : F.Tup (extSort w M (Fin.tail new)) → ℂ) :
    F.frameProd (extSort w (M + 1) new) (F.headStep w M new *ᵥ v) (F.headStep w M new *ᵥ u) =
      F.headStep w M new *ᵥ F.frameProd (extSort w M (Fin.tail new)) v u := by
  rw [headStep_mulVec, headStep_mulVec, headStep_mulVec]
  exact F.frameProd_headConst (extSort w (M + 1) new) v u

/-- A head step sends the frame unit of the shorter word to the frame unit of the extended word. -/
theorem headStep_frameUnit :
    F.headStep w M new *ᵥ F.frameUnit (extSort w M (Fin.tail new)) = F.frameUnit (extSort w (M + 1) new) := by
  rw [headStep_mulVec]
  exact F.headConst_frameUnit (extSort w (M + 1) new)

/-- After a head step, the adjoint left frame action of the image applied to the frame unit is the
    head step of the corresponding vector on the shorter word. -/
theorem frameLeft_adj_unit_headStep (v : F.Tup (extSort w M (Fin.tail new)) → ℂ) :
    (F.frameLeft (extSort w (M + 1) new) (F.headStep w M new *ᵥ v))ᴴ *ᵥ F.frameUnit (extSort w (M + 1) new) =
      F.headStep w M new *ᵥ ((F.frameLeft (extSort w M (Fin.tail new)) v)ᴴ *ᵥ
        F.frameUnit (extSort w M (Fin.tail new))) := by
  rw [headStep_mulVec, headStep_mulVec]
  exact F.frameLeft_adj_unit_headConst (extSort w (M + 1) new) v

/-- The frame passage of a carrier through the extended word intertwines the head step. -/
theorem framePassage_headStep {Y : Type} [Fintype Y] [DecidableEq Y] (P : F.Carrier Y) :
    F.framePassage P (extSort w (M + 1) new) * (F.headStep w M new ⊗ₖ (1 : Matrix Y Y ℂ)) =
      ((1 : Matrix Y Y ℂ) ⊗ₖ F.headStep w M new) * F.framePassage P (extSort w M (Fin.tail new)) :=
  F.framePassage_headMat (extSort w (M + 1) new) P

/-- After a head step, the regular projection on the extended word absorbs the regular projection
    on the shorter word on the right. -/
theorem regular_headStep :
    F.regularProjectionOn (extSort w (M + 1) new) * F.headStep w M new =
      F.regularProjectionOn (extSort w (M + 1) new) * F.headStep w M new *
        F.regularProjectionOn (extSort w M (Fin.tail new)) := by
  have h := F.regularProjection_mul_headKron (extSort w (M + 1) new)
  have hk := F.headKron_mul_headMat (extSort w (M + 1) new)
    (F.regularProjectionOn (tailSort (extSort w (M + 1) new)))
  calc F.regularProjectionOn (extSort w (M + 1) new) * F.headStep w M new
      = F.regularProjectionOn (extSort w (M + 1) new) *
          (F.headKron (extSort w (M + 1) new) (F.regularProjectionOn (tailSort (extSort w (M + 1) new))) *
            F.headStep w M new) := by
        rw [← Matrix.mul_assoc, h]
    _ = _ := by
        rw [show F.headKron (extSort w (M + 1) new) (F.regularProjectionOn (tailSort (extSort w (M + 1) new))) *
            F.headStep w M new = F.headStep w M new * F.regularProjectionOn (extSort w M (Fin.tail new)) from hk,
          Matrix.mul_assoc]

/-- Compressing `(headStep)ᴴ * regularProjection * headStep` by the regular projection on the
    shorter word gives `card (X (new 0)) - headCount` times that projection. -/
theorem regular_headStep_count :
    F.regularProjectionOn (extSort w M (Fin.tail new)) * (F.headStep w M new)ᴴ *
        F.regularProjectionOn (extSort w (M + 1) new) * F.headStep w M new *
        F.regularProjectionOn (extSort w M (Fin.tail new)) =
      ((Fintype.card (F.X (new 0)) : ℂ) - (headCount (extSort w (M + 1) new) : ℂ)) •
        F.regularProjectionOn (extSort w M (Fin.tail new)) :=
  F.regular_headMat_count (extSort w (M + 1) new)

end Step

/-- **Products are kept.** -/
theorem frameProd_headChain : ∀ (M : ℕ) (new : Fin M → σ) (v u : F.Tup w → ℂ),
    F.frameProd (extSort w M new) (F.headChain w M new *ᵥ v) (F.headChain w M new *ᵥ u) =
      F.headChain w M new *ᵥ F.frameProd w v u
  | 0, _, v, u => by
    change F.frameProd w ((1 : Matrix (F.Tup w) (F.Tup w) ℂ) *ᵥ v) ((1 : Matrix (F.Tup w) (F.Tup w) ℂ) *ᵥ u) = (1 : Matrix (F.Tup w) (F.Tup w) ℂ) *ᵥ F.frameProd w v u
    simp only [Matrix.one_mulVec]
  | M + 1, new, v, u => by
    rw [headChain_succ, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, frameProd_headStep,
      frameProd_headChain M (Fin.tail new) v u, Matrix.mulVec_mulVec]

/-- **The unit is kept.** -/
theorem headChain_frameUnit : ∀ (M : ℕ) (new : Fin M → σ),
    F.headChain w M new *ᵥ F.frameUnit w = F.frameUnit (extSort w M new)
  | 0, _ => by
    change (1 : Matrix (F.Tup w) (F.Tup w) ℂ) *ᵥ F.frameUnit w = F.frameUnit w
    rw [Matrix.one_mulVec]
  | M + 1, new => by
    rw [headChain_succ, ← Matrix.mulVec_mulVec, headChain_frameUnit M (Fin.tail new), headStep_frameUnit]

/-- **The adjoint left multiplication by an element constant in the new slots, at the unit.** -/
theorem frameLeft_adj_unit_headChain : ∀ (M : ℕ) (new : Fin M → σ) (v : F.Tup w → ℂ),
    (F.frameLeft (extSort w M new) (F.headChain w M new *ᵥ v))ᴴ *ᵥ F.frameUnit (extSort w M new) =
      F.headChain w M new *ᵥ ((F.frameLeft w v)ᴴ *ᵥ F.frameUnit w)
  | 0, _, v => by
    change (F.frameLeft w ((1 : Matrix (F.Tup w) (F.Tup w) ℂ) *ᵥ v))ᴴ *ᵥ F.frameUnit w = (1 : Matrix (F.Tup w) (F.Tup w) ℂ) *ᵥ ((F.frameLeft w v)ᴴ *ᵥ F.frameUnit w)
    simp only [Matrix.one_mulVec]
  | M + 1, new, v => by
    rw [headChain_succ, ← Matrix.mulVec_mulVec, frameLeft_adj_unit_headStep,
      frameLeft_adj_unit_headChain M (Fin.tail new) v, Matrix.mulVec_mulVec]

/-- **The passages are kept** (Lemma 13.19). -/
theorem framePassage_headChain {Y : Type} [Fintype Y] [DecidableEq Y] (P : F.Carrier Y) :
    ∀ (M : ℕ) (new : Fin M → σ),
    F.framePassage P (extSort w M new) * (F.headChain w M new ⊗ₖ (1 : Matrix Y Y ℂ)) =
      ((1 : Matrix Y Y ℂ) ⊗ₖ F.headChain w M new) * F.framePassage P w
  | 0, _ => by
    change F.framePassage P w * ((1 : Matrix (F.Tup w) (F.Tup w) ℂ) ⊗ₖ (1 : Matrix Y Y ℂ)) =
      ((1 : Matrix Y Y ℂ) ⊗ₖ (1 : Matrix (F.Tup w) (F.Tup w) ℂ)) * F.framePassage P w
    rw [one_kronecker_one, one_kronecker_one, Matrix.mul_one, Matrix.one_mul]
  | M + 1, new => by
    rw [headChain_succ, show (F.headStep w M new * F.headChain w M (Fin.tail new)) ⊗ₖ (1 : Matrix Y Y ℂ) =
        (F.headStep w M new ⊗ₖ (1 : Matrix Y Y ℂ)) * (F.headChain w M (Fin.tail new) ⊗ₖ (1 : Matrix Y Y ℂ)) by
          rw [← mul_kronecker_mul, Matrix.one_mul],
      ← Matrix.mul_assoc, framePassage_headStep, Matrix.mul_assoc, framePassage_headChain P M (Fin.tail new),
      ← Matrix.mul_assoc, ← mul_kronecker_mul, Matrix.one_mul]

/-- **A regular list stays regular when its new labels are forgotten**: `Q' H = Q' H Q`. -/
theorem regular_headChain : ∀ (M : ℕ) (new : Fin M → σ),
    F.regularProjectionOn (extSort w M new) * F.headChain w M new =
      F.regularProjectionOn (extSort w M new) * F.headChain w M new * F.regularProjectionOn w
  | 0, _ => by
    change F.regularProjectionOn w * (1 : Matrix (F.Tup w) (F.Tup w) ℂ) = F.regularProjectionOn w * (1 : Matrix (F.Tup w) (F.Tup w) ℂ) * F.regularProjectionOn w
    rw [Matrix.mul_one]
    exact (F.regularProjectionOn_mul_self w).symm
  | M + 1, new => by
    have h1 := F.regular_headStep w M new
    have ih := regular_headChain M (Fin.tail new)
    rw [headChain_succ]
    calc F.regularProjectionOn (extSort w (M + 1) new) * (F.headStep w M new * F.headChain w M (Fin.tail new))
        = F.regularProjectionOn (extSort w (M + 1) new) * F.headStep w M new *
            F.regularProjectionOn (extSort w M (Fin.tail new)) * F.headChain w M (Fin.tail new) := by
          rw [← h1]; simp only [Matrix.mul_assoc]
      _ = F.regularProjectionOn (extSort w (M + 1) new) * F.headStep w M new *
            (F.regularProjectionOn (extSort w M (Fin.tail new)) * F.headChain w M (Fin.tail new) *
              F.regularProjectionOn w) := by
          rw [Matrix.mul_assoc (F.regularProjectionOn (extSort w (M + 1) new) * F.headStep w M new), ← ih]
      _ = F.regularProjectionOn (extSort w (M + 1) new) * F.headStep w M new *
            F.regularProjectionOn (extSort w M (Fin.tail new)) * F.headChain w M (Fin.tail new) *
              F.regularProjectionOn w := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [← h1]; simp only [Matrix.mul_assoc]

/-- **The count of free labels of the new slots.** -/
def chainCount : ∀ (M : ℕ), (Fin M → σ) → ℂ
  | 0, _ => 1
  | M + 1, new => ((Fintype.card (F.X (new 0)) : ℂ) - (headCount (extSort w (M + 1) new) : ℂ)) *
      chainCount M (Fin.tail new)

/-- **`Q Hᴴ Q' H Q = c · Q`.** -/
theorem regular_headChain_count : ∀ (M : ℕ) (new : Fin M → σ),
    F.regularProjectionOn w * (F.headChain w M new)ᴴ * F.regularProjectionOn (extSort w M new) *
        F.headChain w M new * F.regularProjectionOn w =
      F.chainCount w M new • F.regularProjectionOn w
  | 0, _ => by
    change F.regularProjectionOn w * (1 : Matrix (F.Tup w) (F.Tup w) ℂ)ᴴ * F.regularProjectionOn w * (1 : Matrix (F.Tup w) (F.Tup w) ℂ) * F.regularProjectionOn w =
      (1 : ℂ) • F.regularProjectionOn w
    rw [conjTranspose_one, Matrix.mul_one, Matrix.mul_one, F.regularProjectionOn_mul_self, F.regularProjectionOn_mul_self, one_smul]
  | M + 1, new => by
    have h1 := F.regular_headStep w M new
    have hQadj := F.regularProjectionOn_conjTranspose (extSort w (M + 1) new)
    have hQtadj := F.regularProjectionOn_conjTranspose (extSort w M (Fin.tail new))
    have h1' : (F.headStep w M new)ᴴ * F.regularProjectionOn (extSort w (M + 1) new) =
        F.regularProjectionOn (extSort w M (Fin.tail new)) * (F.headStep w M new)ᴴ *
          F.regularProjectionOn (extSort w (M + 1) new) := by
      have := congrArg conjTranspose h1
      simp only [conjTranspose_mul, hQadj, hQtadj] at this
      rw [this]; simp only [Matrix.mul_assoc]
    have hstep : (F.headStep w M new)ᴴ * F.regularProjectionOn (extSort w (M + 1) new) * F.headStep w M new =
        ((Fintype.card (F.X (new 0)) : ℂ) - (headCount (extSort w (M + 1) new) : ℂ)) •
          F.regularProjectionOn (extSort w M (Fin.tail new)) := by
      calc (F.headStep w M new)ᴴ * F.regularProjectionOn (extSort w (M + 1) new) * F.headStep w M new
          = (F.headStep w M new)ᴴ * (F.regularProjectionOn (extSort w (M + 1) new) * F.headStep w M new *
              F.regularProjectionOn (extSort w M (Fin.tail new))) := by
            rw [← h1]; simp only [Matrix.mul_assoc]
        _ = F.regularProjectionOn (extSort w M (Fin.tail new)) * (F.headStep w M new)ᴴ *
              F.regularProjectionOn (extSort w (M + 1) new) * F.headStep w M new *
              F.regularProjectionOn (extSort w M (Fin.tail new)) := by
            rw [← Matrix.mul_assoc (F.headStep w M new)ᴴ, ← Matrix.mul_assoc (F.headStep w M new)ᴴ, h1']
        _ = _ := F.regular_headStep_count w M new
    have ih := regular_headChain_count M (Fin.tail new)
    rw [headChain_succ, conjTranspose_mul]
    calc F.regularProjectionOn w * ((F.headChain w M (Fin.tail new))ᴴ * (F.headStep w M new)ᴴ) *
          F.regularProjectionOn (extSort w (M + 1) new) * (F.headStep w M new * F.headChain w M (Fin.tail new)) *
          F.regularProjectionOn w
        = F.regularProjectionOn w * (F.headChain w M (Fin.tail new))ᴴ *
            ((F.headStep w M new)ᴴ * F.regularProjectionOn (extSort w (M + 1) new) * F.headStep w M new) *
            F.headChain w M (Fin.tail new) * F.regularProjectionOn w := by
          simp only [Matrix.mul_assoc]
      _ = F.chainCount w (M + 1) new • F.regularProjectionOn w := by
          rw [hstep, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul, ih, smul_smul]
          rfl

/-- The slot count of a sort in `Fin.cons x f` is that in `f`, plus one if `x` is that sort. -/
theorem slotCount_cons {N : ℕ} (x : σ) (f : Fin N → σ) (a : σ) :
    Frames.slotCount (Fin.cons x f : Fin (N + 1) → σ) a = (if x = a then 1 else 0) + Frames.slotCount f a := by
  simp only [Frames.slotCount, Finset.card_filter, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]

/-- **The count is nonzero when no sort has more slots than labels.** -/
theorem chainCount_ne_zero : ∀ (M : ℕ) (new : Fin M → σ),
    (∀ a, Frames.slotCount (extSort w M new) a ≤ Fintype.card (F.X a)) → F.chainCount w M new ≠ 0
  | 0, _, _ => one_ne_zero
  | M + 1, new, h => by
    have hcons : ∀ a, Frames.slotCount (extSort w (M + 1) new) a =
        (if new 0 = a then 1 else 0) + Frames.slotCount (extSort w M (Fin.tail new)) a := fun a => by
      rw [extSort_succ]; exact slotCount_cons _ _ a
    refine mul_ne_zero ?_ (chainCount_ne_zero M (Fin.tail new) fun a => ?_)
    · have h0 := h (new 0)
      rw [hcons] at h0
      simp only [ite_true] at h0
      have hhc : headCount (extSort w (M + 1) new) = Frames.slotCount (extSort w M (Fin.tail new)) (new 0) := rfl
      intro hz
      have := sub_eq_zero.mp hz
      rw [hhc] at this
      norm_cast at this
      omega
    · have := h a
      rw [hcons] at this
      omega

end SymPlGH.Evaluation.Frames.CodeFamily
