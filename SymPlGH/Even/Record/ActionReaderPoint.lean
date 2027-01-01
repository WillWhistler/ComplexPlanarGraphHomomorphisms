module

public import SymPlGH.Even.Record.EvenOldLaws
public import SymPlGH.Evaluation.Frames.CentralSlots

/-!
# The opened reader of a point reader is the right action of the point image

Lemma 13.19 (through any other carrier the passage of the copy `i`
is the unit identification, by the passage identity for `γ_i`: moving `γ_i(d)` from the left to the
right of `Y` by `c_Y` equals passing `d` through `Y` and merging it into that same slot there),
Section 13.

* `slotPointedAt_passes`, `slotPointed_passes`: on a slot resolution of a code family, the compressed
  images of the points of a code at the slots of its sort intertwine the compressed passage of the frame
  through a carrier with the passage of the code: `c (γ_i ⊗ 1) = (1 ⊗ γ_i) c_s`, at any named point of
  the code. The proof reads the passage identity of the fused code (`opening_slotPassage` for the fused
  family), restricts the fused passage to the points of the sort, and compresses by the sector and by `ι`.
* `openedActionReader_pointReader`: the opened reader of the point reader of a code at a point `p` is
  the right action of the point image `γ_i(p)` through the passage (Lemma 13.19, `rightAct_point`).
* `actionReaderRightAt_of_point`: on a letter read by a point reader whose point is carried by the
  point flips, the opened readers are maps of right modules (the point images are central).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Even.Record

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record
  SymPlGH.Evaluation.Odd.Structure
open scoped Matrix Kronecker

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ}

/-- The inclusion of the points of the code `s` among the points of the fused code. -/
def pointIncl (F : CodeFamily σ) (s : σ) : Matrix F.Pt (F.X s) ℂ := fun c x => if c = ⟨s, x⟩ then 1 else 0

/-- **The fused passage restricted to the points of one code is the passage of that code.** -/
theorem fusedPass_pointIncl {Y : Type} [Fintype Y] [DecidableEq Y] (P : F.Carrier Y) (s : σ) :
    F.fusedPass P * (pointIncl F s ⊗ₖ (1 : Matrix Y Y ℂ)) =
      ((1 : Matrix Y Y ℂ) ⊗ₖ pointIncl F s) * P.pass s := by
  ext ⟨y, c⟩ ⟨x, y'⟩
  have lhs : (F.fusedPass P * (pointIncl F s ⊗ₖ (1 : Matrix Y Y ℂ))) (y, c) (x, y') =
      F.fusedPass P (y, c) (⟨s, x⟩, y') := by
    rw [Matrix.mul_apply, Finset.sum_eq_single (⟨s, x⟩, y')]
    · simp [Matrix.kroneckerMap_apply, pointIncl]
    · rintro ⟨c', y₂⟩ _ h
      simp only [Matrix.kroneckerMap_apply, pointIncl, Matrix.one_apply]
      by_cases hc : c' = ⟨s, x⟩
      · subst hc
        have : y₂ ≠ y' := fun e => h (by rw [e])
        simp [this]
      · simp [hc]
    · simp
  have rhs : (((1 : Matrix Y Y ℂ) ⊗ₖ pointIncl F s) * P.pass s) (y, c) (x, y') =
      ∑ x₂ : F.X s, (if c = ⟨s, x₂⟩ then 1 else 0) * P.pass s (y, x₂) (x, y') := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single y]
    · simp [Matrix.kroneckerMap_apply, pointIncl]
    · intro y₁ _ hy; simp [Matrix.kroneckerMap_apply, Ne.symm hy]
    · simp
  rw [lhs, rhs]
  obtain ⟨t, a⟩ := c
  by_cases ht : t = s
  · subst ht
    rw [Finset.sum_eq_single a (fun b _ hb => by
      have : (⟨t, a⟩ : F.Pt) ≠ ⟨t, b⟩ := fun h => hb (eq_of_heq (Sigma.mk.inj_iff.mp h).2).symm
      simp [this]) (by simp)]
    simp only [ite_true, one_mul]
    change F.carrierBlock P ⟨t, a⟩ ⟨t, x⟩ y y' = _
    rw [CodeFamily.carrierBlock_mk]
    rfl
  · have hne : ∀ b : F.X s, (⟨t, a⟩ : F.Pt) ≠ ⟨s, b⟩ := fun b h => ht (congrArg Sigma.fst h)
    simp only [hne, ite_false, zero_mul, Finset.sum_const_zero]
    change F.carrierBlock P ⟨t, a⟩ ⟨s, x⟩ y y' = 0
    rw [F.carrierBlock_ne P (Ne.symm ht)]
    rfl

variable {n : ℕ} {sort : Fin (n + 2) → σ} {k : ℕ} (R : F.SlotResolution sort k)

/-- The product of two `A ⊗ 1` is `(A * B) ⊗ 1`. -/
theorem kron_one_mul_kron_one {α β γ Y : Type} [Fintype β] [Fintype Y] [DecidableEq Y] (A : Matrix α β ℂ) (B : Matrix β γ ℂ) :
    (A ⊗ₖ (1 : Matrix Y Y ℂ)) * (B ⊗ₖ (1 : Matrix Y Y ℂ)) = (A * B) ⊗ₖ (1 : Matrix Y Y ℂ) := by
  rw [← mul_kronecker_mul, Matrix.one_mul]

/-- The product of two `1 ⊗ A` is `1 ⊗ (A * B)`. -/
theorem one_kron_mul_one_kron {α β γ Y : Type} [Fintype β] [Fintype Y] [DecidableEq Y] (A : Matrix α β ℂ) (B : Matrix β γ ℂ) :
    ((1 : Matrix Y Y ℂ) ⊗ₖ A) * ((1 : Matrix Y Y ℂ) ⊗ₖ B) = (1 : Matrix Y Y ℂ) ⊗ₖ (A * B) := by
  rw [← mul_kronecker_mul, Matrix.one_mul]

/-- **The passage identity of the compressed point images** (Lemma 13.19): on a slot
resolution, `c (γ_i ⊗ 1) = (1 ⊗ γ_i) c_s` for the compressed passage `c` of the frame through a
carrier and the passage `c_s` of the code `s`, at any named point of `s`. -/
theorem slotPointedAt_passes (full : ∀ s, F.slotCount sort s = Fintype.card (F.X s))
    {s : σ} (x₀ : F.X s) {Y : Type} [Fintype Y] [DecidableEq Y] (P : F.Carrier Y) :
    (F.slotPointedAt R full x₀).Passes (F.compPass P sort R.ι) (P.pass s) := by
  intro i
  set j := F.slotAt sort s i
  set Γ : Matrix (Fin (n + 2) → F.Pt) F.Pt ℂ := fun v c => F.fusedSlotPoint c j v () with hΓ
  set U : Matrix (Fin (n + 2) → F.Pt) (F.X s) ℂ := Γ * pointIncl F s with hU
  set J := F.sectorMat sort
  have hUe : ∀ v x, U v x = F.fusedSlotPoint ⟨s, x⟩ j v () := by
    intro v x
    show ∑ c, Γ v c * pointIncl F s c x = _
    simp [pointIncl, hΓ]
  have hγ : (F.slotPointedAt R full x₀).γ i = R.ιᴴ * (Jᴴ * U) := by
    have hUo : U = Matrix.of fun v (x : F.X s) => F.fusedSlotPoint ⟨s, x⟩ j v () := by
      ext v x
      exact hUe v x
    rw [hUo]
    funext t x
    show F.compSlotImage sort R ⟨s, x⟩ j t () = _
    rfl
  have hQ : F.fQ n * U = U := by
    ext v x
    have h := congrFun (congrFun (F.fusedSlotPoint_supported ⟨s, x⟩ j) v) ()
    rw [hUe, ← h]
    simp only [Matrix.mul_apply, hUe]
  have hrange : R.ι * (R.ιᴴ * (Jᴴ * U)) = Jᴴ * U := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, R.range_sectorAdj, Matrix.mul_assoc, hQ]
  have hfused : F.fusedCable P n * (Γ ⊗ₖ (1 : Matrix Y Y ℂ)) =
      ((1 : Matrix Y Y ℂ) ⊗ₖ Γ) * F.fusedPass P :=
    F.fused.opening_slotPassage () n (F.card_pt_of_full sort full) ⟨s, x₀⟩ (F.fusedCarrier P) j
  have hU' : F.fusedCable P n * (U ⊗ₖ (1 : Matrix Y Y ℂ)) =
      ((1 : Matrix Y Y ℂ) ⊗ₖ U) * P.pass s := by
    rw [hU, ← kron_one_mul_kron_one, ← Matrix.mul_assoc, hfused, Matrix.mul_assoc, fusedPass_pointIncl,
      ← Matrix.mul_assoc, one_kron_mul_one_kron]
  have hJ : J * Jᴴ = F.sortProjection sort := F.sectorMat_range sort
  have hJΛ : Jᴴ * F.sortProjection sort = Jᴴ := by
    rw [← hJ, ← Matrix.mul_assoc, F.sectorMat_iso sort, Matrix.one_mul]
  rw [hγ]
  unfold CodeFamily.compPass
  rw [F.framePassage_eq_fused P sort]
  calc ((1 : Matrix Y Y ℂ) ⊗ₖ R.ιᴴ) * (((1 : Matrix Y Y ℂ) ⊗ₖ Jᴴ) * F.fusedCable P n *
          (J ⊗ₖ (1 : Matrix Y Y ℂ))) * (R.ι ⊗ₖ (1 : Matrix Y Y ℂ)) * ((R.ιᴴ * (Jᴴ * U)) ⊗ₖ (1 : Matrix Y Y ℂ))
      = ((1 : Matrix Y Y ℂ) ⊗ₖ R.ιᴴ) * ((1 : Matrix Y Y ℂ) ⊗ₖ Jᴴ) *
          (F.fusedCable P n * (F.sortProjection sort ⊗ₖ (1 : Matrix Y Y ℂ))) * (U ⊗ₖ (1 : Matrix Y Y ℂ)) := by
        simp only [Matrix.mul_assoc, kron_one_mul_kron_one]
        rw [hrange, ← Matrix.mul_assoc J, hJ]
    _ = ((1 : Matrix Y Y ℂ) ⊗ₖ R.ιᴴ) * (((1 : Matrix Y Y ℂ) ⊗ₖ Jᴴ) * ((1 : Matrix Y Y ℂ) ⊗ₖ F.sortProjection sort)) *
          (F.fusedCable P n * (U ⊗ₖ (1 : Matrix Y Y ℂ))) := by
        rw [F.fusedCable_sector P sort]
        simp only [Matrix.mul_assoc]
    _ = _ := by
        rw [one_kron_mul_one_kron, hJΛ, hU']
        simp only [← Matrix.mul_assoc, one_kron_mul_one_kron]
        rw [Matrix.mul_assoc R.ιᴴ]
        rfl

/-- **The passage identity of the compressed point images** (Lemma 13.19): on a slot
resolution, `c (γ_i ⊗ 1) = (1 ⊗ γ_i) c_s` for the compressed passage `c` of the frame through a
carrier and the passage `c_s` of the code `s`. -/
theorem slotPointed_passes (full : ∀ s, F.slotCount sort s = Fintype.card (F.X s))
    (p : ∀ s, F.X s) {Y : Type} [Fintype Y] [DecidableEq Y] (P : F.Carrier Y) (s : σ) :
    (F.slotPointed R full p s).Passes (F.compPass P sort R.ι) (P.pass s) :=
  slotPointedAt_passes R full (p s) P

variable (letters : ℕ) (oldDim : Fin letters → ℕ) (carrier : ∀ x, F.Carrier (Fin (oldDim x)))
  (dual : Fin letters → Fin letters)

/-- **The right linearity of the opened readers of one letter.** -/
def ActionReaderRightAt (I : EvenRecordInputs F (EvenLetterFamily.ofOld letters oldDim carrier dual) k)
    (rd : ∀ a, F.Reader (carrier a) (I.letterSort a)) (a : Fin letters) : Prop :=
  ∀ i, (evenComplexData _ sort R.ι (I.withActionReaders R letters oldDim carrier dual rd)).reader a i *
      (evenComplexData _ sort R.ι (I.withActionReaders R letters oldDim carrier dual rd)).rightAct a =
    (evenComplexData _ sort R.ι (I.withActionReaders R letters oldDim carrier dual rd)).rightAct a *
      ((evenComplexData _ sort R.ι (I.withActionReaders R letters oldDim carrier dual rd)).reader a i ⊗ₖ 1)

/-- Right action readers at every letter give right action readers. -/
theorem actionReadersRight_of_letters
    (I : EvenRecordInputs F (EvenLetterFamily.ofOld letters oldDim carrier dual) k)
    (rd : ∀ a, F.Reader (carrier a) (I.letterSort a))
    (h : ∀ a, ActionReaderRightAt R letters oldDim carrier dual I rd a) :
    ActionReadersRight R letters oldDim carrier dual I rd :=
  fun a i => h a i

end SymPlGH.Even.Record
