module

public import SymPlGH.Even.Record.EvenResolution
public import SymPlGH.Evaluation.Frames.SlotPointed
public import SymPlGH.Even.Record.EvenOldLetters
public import SymPlGH.Even.Record.ResolvedReaders
public import SymPlGH.Evaluation.Frames.PointReader
public import SymPlGH.Core.Physical.PhysicalRegularPointReadout

/-!
# The opened readers of a natural action of a code on a letter

Section 13 (the opening of a natural action `θ` at the copy `i`
of the code is `Θ_i`, the sum over the points `x` of the code of the reader projection `E_x` of the
letter tensored with the multiplication by the coordinate idempotent `h_(i,x) = γ_i(e_x)`),
Lemma 13.19 (a reader which is a natural dagger action of a code splits a
strand into orthogonal bimodule projections `Θ_i` summing to the identity), Section 13
(the balanced action of `D_R` on `W`, the right action of `Q_s` on a current), Section 14.

Each letter `a` carries a natural dagger action `ρ : F.Reader (carrier a) (letterSort a)` of the
code of its sort. In the left-free coordinates `K ⊗ Y` of the record datum the opened reader at the
slot `i` is

  `Θ_i = ∑ₓ R(h_(i,x)) ⊗ ρₓ`,

with `R(h)` the right multiplication of the regular range by the compressed image `h_(i,x)` of the
point `x` at the slot `i` (`actionReader`, `openedActionReader`). No named point and no point flip
enters: every point of the sort is read. The compressed images are the points of the codes in the
resolved frame of the slot resolution (`SlotResolution.sortPoints`): self-adjoint right
multiplications (`physicalRegularSlotPoint_read_hermitian`), coordinate idempotents of a slot
(`compSlotImage_mul_point`, `sum_compSlotImage_point`), transported by the slot action
(`compSlotImage_moves`); the reader laws other than right linearity are those of the opened readers on a
resolved frame (`resolvedReader_laws`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Even.Record

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record
  SymPlGH.Evaluation.Odd.Structure
open scoped Matrix Kronecker

section Frame

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ}
  {n : ℕ} {sort : Fin (n + 2) → σ} {k : ℕ} (R : F.SlotResolution sort k)

local notation "Mr" => physicalRegularProduct (n := n) F.fR F.fR_square F.fR_braid F.fR_adjoint F.fR_fix
  F.fR_natural

/-- The compressed image of the point `x` of the code `s` at the slot `i` of `s`, as a vector of the
regular range: the coordinate idempotent `h_(i,x) = γ_i(e_x)`. -/
def slotIdem (s : σ) (i : Fin (F.slotCount sort s)) (x : F.X s) : Fin k → ℂ :=
  fun t => F.compSlotImage sort R ⟨s, x⟩ (F.slotAt sort s i) t ()

/-- Right multiplication is multiplication by the inserted unit. -/
theorem rightMulM_eq_insertRightUnit (m : Matrix (Fin k) (Fin k × Fin k) ℂ) (z : Matrix (Fin k) Unit ℂ) :
    rightMulM m (fun t => z t ()) = m * insertRightUnit z := by
  ext t b
  rw [CodeFamily.mul_insertRightUnit_apply]
  rfl

/-- **Right multiplication by a regular slot point is Hermitian** in the fused frame. -/
theorem fused_rightMul_herm (c : F.Pt) (i : Fin (n + 2)) :
    (Mr * insertRightUnit (F.fusedSlotPoint c i))ᴴ = Mr * insertRightUnit (F.fusedSlotPoint c i) := by
  rw [← physicalRegularSlotPoint_rightRead (n := n) F.fR F.fR_square F.fR_braid F.fR_adjoint F.fR_fix
    F.fR_natural F.fR_flip]
  exact physicalRegularSlotPoint_read_hermitian (n := n) F.fR F.fR_square F.fR_braid F.fR_adjoint
    F.fR_fix F.fR_natural _ (oneWireBasisPoint_copyPoint _) i

/-- Conjugating a hermitian matrix gives a hermitian matrix. -/
theorem conj_herm {A B : Type} [Fintype A] [Fintype B] (V : Matrix A B ℂ) (X : Matrix A A ℂ)
    (hX : Xᴴ = X) : (Vᴴ * X * V)ᴴ = Vᴴ * X * V := by
  rw [conjTranspose_mul, conjTranspose_mul, hX, conjTranspose_conjTranspose, Matrix.mul_assoc]

/-- **Right multiplication by a compressed slot image is Hermitian**, for every point. -/
theorem compSlotImage_rightMul_herm (c : F.Pt) (i : Fin (n + 2)) :
    (rightMulM (F.compMulOf sort R.ι) (fun t => F.compSlotImage sort R c i t ()))ᴴ =
      rightMulM (F.compMulOf sort R.ι) (fun t => F.compSlotImage sort R c i t ()) := by
  rw [rightMulM_eq_insertRightUnit, CodeFamily.compSlotImage,
    R.compMulOf_insertRightUnit (F.fusedSlotPoint_supported _ i)]
  have key := conj_herm (F.sectorMat sort * R.ι) _ (fused_rightMul_herm c i)
  simp only [conjTranspose_mul, Matrix.mul_assoc] at key ⊢
  exact key

/-- The slot idempotent under right multiplication is hermitian. -/
theorem slotIdem_herm (s : σ) (i : Fin (F.slotCount sort s)) (x : F.X s) :
    (rightMulM (F.compMulOf sort R.ι) (slotIdem R s i x))ᴴ = rightMulM (F.compMulOf sort R.ι) (slotIdem R s i x) :=
  compSlotImage_rightMul_herm R _ _

/-- **The coordinate idempotents of one point at two slots** multiply to zero unless the slots
agree. -/
theorem slotIdem_mul (full : ∀ s, F.slotCount sort s = Fintype.card (F.X s)) (s : σ)
    (i j : Fin (F.slotCount sort s)) (x : F.X s) :
    rightMulM (F.compMulOf sort R.ι) (slotIdem R s i x) * rightMulM (F.compMulOf sort R.ι) (slotIdem R s j x) =
      if i = j then rightMulM (F.compMulOf sort R.ι) (slotIdem R s i x) else 0 := by
  rw [rightMulM_mul _ R.compMulOf_assoc]
  have h := R.compSlotImage_mul_point (F.card_pt_of_full sort full) ⟨s, x⟩
    (F.slotAt sort s j) (F.slotAt sort s i)
  have e : (F.slotAt sort s j = F.slotAt sort s i) ↔ j = i :=
    (CodeFamily.slotAt_injective s).eq_iff
  by_cases hij : i = j
  · subst hij
    simp only [ite_true] at h
    simp only [ite_true]
    congr 1
    funext t
    have h' := congrFun (congrFun h t) ()
    simp only [Matrix.mul_apply, columnTensor, of_apply, Fintype.sum_prod_type, ← mul_assoc] at h'
    simpa [slotIdem] using h'
  · have hji : ¬ j = i := fun h => hij h.symm
    simp only [e, hji, ite_false] at h
    simp only [hij, ite_false]
    have zero : (fun t => ∑ a, ∑ b, F.compMulOf sort R.ι t (a, b) * slotIdem R s j x a * slotIdem R s i x b) = 0 := by
      funext t
      have h' := congrFun (congrFun h t) ()
      simp only [Matrix.mul_apply, columnTensor, of_apply, Fintype.sum_prod_type, ← mul_assoc] at h'
      simpa [slotIdem] using h'
    rw [zero]
    ext a b
    simp [rightMulM]

/-- **The coordinate idempotents of one point over the slots of its sort sum to the unit.** -/
theorem sum_slotIdem (full : ∀ s, F.slotCount sort s = Fintype.card (F.X s)) (s : σ) (x : F.X s) :
    ∑ i, rightMulM (F.compMulOf sort R.ι) (slotIdem R s i x) = 1 := by
  rw [← rightMulM_sum]
  apply rightMulM_unit
  have hu : (∑ i ∈ Finset.univ, slotIdem R s i x) = (R.ιᴴ *ᵥ F.frameUnit sort) := by
    funext t
    have h := congrFun (congrFun (R.sum_compSlotImage_point (F.card_pt_of_full sort full) ⟨s, x⟩) t) ()
    simp only [Matrix.sum_apply, of_apply] at h
    rw [← h, Finset.sum_apply, ← (slotSigma sort).symm.sum_comp, Fintype.sum_sigma,
      Finset.sum_eq_single s]
    · rfl
    · intro t' _ ht
      exact Finset.sum_eq_zero fun j _ => by
        rw [R.compSlotImage_eq_zero (by rw [slotSigma_symm_sort sort ⟨t', j⟩]; exact Ne.symm ht)]
        rfl
    · simp
  rw [hu]
  intro i a
  rw [← R.compMulOf_mul_unit i a]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

/-- An automorphism of the regular range carries right multiplications to right
multiplications. -/
theorem hom_rightMulM (m : Matrix (Fin k) (Fin k × Fin k) ℂ) (A : Matrix (Fin k) (Fin k) ℂ)
    (hom : ∀ i a b, ∑ t, A i t * m t (a, b) = ∑ s, ∑ s', m i (s, s') * A s a * A s' b)
    (w : Fin k → ℂ) : A * rightMulM m w = rightMulM m (A *ᵥ w) * A := by
  ext i b
  simp only [Matrix.mul_apply, rightMulM, of_apply, mulVec, dotProduct, Finset.mul_sum]
  calc ∑ t, ∑ u, A i t * (m t (b, u) * w u)
      = ∑ u, (∑ t, A i t * m t (b, u)) * w u := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun u _ => by rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun t _ => by ring
    _ = ∑ u, (∑ s, ∑ s', m i (s, s') * A s b * A s' u) * w u := by simp only [hom]
    _ = _ := by
        simp only [Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun s' _ => Finset.sum_congr rfl fun u _ => by ring

/-- **The slot action moves the coordinate idempotents** (Lemma 13.27, rule 2), for every point. -/
theorem slotIdem_moves (g : SlotPerm (F.slotCount sort)) (s : σ) (i : Fin (F.slotCount sort s))
    (x : F.X s) :
    R.α g * rightMulM (F.compMulOf sort R.ι) (slotIdem R s i x) =
      rightMulM (F.compMulOf sort R.ι) (slotIdem R s (g s i) x) * R.α g := by
  rw [hom_rightMulM _ _ (fun g' a b => by
    have h := R.α_mul_hom g g' a b
    simp only [CodeFamily.compMul_eq_compMulOf] at h
    exact h)]
  congr 2
  funext t
  have h := congrFun (congrFun (R.compSlotImage_moves g ⟨s, x⟩ (F.slotAt sort s i)) t) ()
  rw [CodeFamily.slotPerm_slotAt] at h
  simpa [slotIdem, mulVec, dotProduct, Matrix.mul_apply] using h

/-- **The points of a code in the resolved frame of a slot resolution** (Lemma 13.19): the
compressed images of its points at the slots of its sort, on a frame with as many slots of each sort as points. -/
def _root_.SymPlGH.Evaluation.Frames.CodeFamily.SlotResolution.sortPoints
    (full : ∀ s, F.slotCount sort s = Fintype.card (F.X s)) (s : σ) : SortPoints R.resolvedFrame s where
  X := F.X s
  h := slotIdem R s
  herm i x := slotIdem_herm R s i x
  mul i j x := slotIdem_mul R full s i j x
  sum x := sum_slotIdem R full s x
  moves g i x := slotIdem_moves R g s i x

/-- **A reader of a carrier by a code as a reader of the points of the code** in the resolved frame: its
projections. -/
def _root_.SymPlGH.Evaluation.Frames.CodeFamily.Reader.resolved
    (full : ∀ s, F.slotCount sort s = Fintype.card (F.X s)) {Y : Type} [Fintype Y] [DecidableEq Y]
    {P : F.Carrier Y} {s : σ} (ρ : F.Reader P s) : ResolvedReader (R.sortPoints full s) Y where
  proj := ρ.proj
  herm := ρ.herm
  orth := ρ.orth
  sum := ρ.sum

variable (letters : ℕ) (oldDim : Fin letters → ℕ) (carrier : ∀ x, F.Carrier (Fin (oldDim x)))
  (dual : Fin letters → Fin letters)

/-- **The opened reader of a natural action** on an old letter, at the slot `i` of its sort
(Lemma 13.23). -/
def openedActionReader {s : σ} (a : Fin letters) (ρ : F.Reader (carrier a) s)
    (i : Fin (F.slotCount sort s)) : Matrix (Fin k × Fin (oldDim a)) (Fin k × Fin (oldDim a)) ℂ :=
  actionReader (F.compMulOf sort R.ι) (slotIdem R s i) ρ.proj

/-- **The even inputs on the old letters with the opened readers of their actions.** -/
abbrev EvenRecordInputs.withActionReaders
    (I : EvenRecordInputs F (EvenLetterFamily.ofOld letters oldDim carrier dual) k)
    (rd : ∀ a, F.Reader (carrier a) (I.letterSort a)) :
    EvenRecordInputs F (EvenLetterFamily.ofOld letters oldDim carrier dual) k :=
  I.withResolution _ R (fun a i => openedActionReader R letters oldDim carrier a (rd a) i)

/-- **The reader laws of the opened readers of the actions**, given their right linearity: the laws of the opened
readers on the resolved frame (`resolvedReader_laws`) at the points of the slot resolution. -/
theorem openedActionReader_laws
    (I : EvenRecordInputs F (EvenLetterFamily.ofOld letters oldDim carrier dual) k)
    (full : ∀ s, F.slotCount sort s = Fintype.card (F.X s))
    (rd : ∀ a, F.Reader (carrier a) (I.letterSort a))
    (right : ∀ a i, (evenComplexData _ sort R.ι (I.withActionReaders R letters oldDim carrier dual rd)).reader a i *
        (evenComplexData _ sort R.ι (I.withActionReaders R letters oldDim carrier dual rd)).rightAct a =
      (evenComplexData _ sort R.ι (I.withActionReaders R letters oldDim carrier dual rd)).rightAct a *
        ((evenComplexData _ sort R.ι (I.withActionReaders R letters oldDim carrier dual rd)).reader a i ⊗ₖ 1)) :
    ReaderLaws (evenComplexData _ sort R.ι (I.withActionReaders R letters oldDim carrier dual rd)) :=
  resolvedReader_laws ((EvenLetterFamily.ofOld letters oldDim carrier dual).resolvedLetters R)
    (I.toResolved _ sort (fun _ _ => 0)) (fun a => R.sortPoints full (I.letterSort a))
    (fun a => (rd a).resolved R full) right

/-- **The laws of the even record datum on the old letters with the opened readers of their
actions** (Sections 13 and 14), given the right linearity of the readers and the
table laws. -/
theorem evenLaws_of_actionReaders
    (I : EvenRecordInputs F (EvenLetterFamily.ofOld letters oldDim carrier dual) k)
    (full : ∀ s, F.slotCount sort s = Fintype.card (F.X s))
    (rd : ∀ a, F.Reader (carrier a) (I.letterSort a))
    (right : ∀ a i, (evenComplexData _ sort R.ι (I.withActionReaders R letters oldDim carrier dual rd)).reader a i *
        (evenComplexData _ sort R.ι (I.withActionReaders R letters oldDim carrier dual rd)).rightAct a =
      (evenComplexData _ sort R.ι (I.withActionReaders R letters oldDim carrier dual rd)).rightAct a *
        ((evenComplexData _ sort R.ι (I.withActionReaders R letters oldDim carrier dual rd)).reader a i ⊗ₖ 1))
    (table : EvenTableLaws (evenComplexData _ sort R.ι (I.withActionReaders R letters oldDim carrier dual rd))) :
    (evenComplexData _ sort R.ι (I.withActionReaders R letters oldDim carrier dual rd)).Laws :=
  evenComplexData_laws_of_resolution _ R I _
    (openedActionReader_laws R letters oldDim carrier dual I full rd right) table

end Frame

end SymPlGH.Even.Record
