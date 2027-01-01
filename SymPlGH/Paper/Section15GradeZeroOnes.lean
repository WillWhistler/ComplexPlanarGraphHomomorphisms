module

public import SymPlGH.Paper.Section15StepsNeutral
public import SymPlGH.Evaluation.Odd.Fine.PhysicalInputs
public import SymPlGH.Evaluation.Odd.Fine.VacuumPointPass
public import SymPlGH.Evaluation.Odd.Fine.CodeLaws

@[expose] public section

attribute [local simp] Function.swap

/-!
# Lemma 15.30 (Step 5): the projection onto the part of grade zero fixes the vector `𝟙`

The projection `P_X` onto the part of grade zero of a string of fine classes and their duals fixes the
vector that is `𝟙` on every letter (`gradeZeroProj_ones`), the vector `𝟙` having the grade zero.

* `gradeTable_zero`: `ϑ(z, 0, e) = [e = z]`: the label `0` of the second letter is read as `1 ⊗ P₀`, and
  `μ (P_z ⊗ P₀) μ^* = s⁻¹ P_z`.
* `runStep_zero`, `runTable_zeros`, `zeroTable_zeros`: the running table at the labels `0` is the identity.
* `placeRead_ones`: a label read at a letter of its own side fixes `𝟙` exactly when it is `0`.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted SymPlGH.Evaluation.Odd
  SymPlGH.Evaluation.Odd.Fine MarkedRectangularOperator SymPlGH.Evaluation.Frames
open scoped Classical Matrix Kronecker

variable {q : ℕ} {Hc : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)}
  {X : SupportFinePalette Hc S T}
  {CR : MaskedHadamardClassNumbering Hc S} {CL : MaskedHadamardClassNumbering Hcᵀ T}
  (d : FineCodeData X CR CL)

/-- **The label `0` of the second letter is read as `1 ⊗ P₀`.** -/
theorem secondLabel_zero (b : Bool) :
    secondLabel d b b (fineZero d b) = (1 : Matrix (fineWire d b) (fineWire d b) ℂ) ⊗ₖ fineLabel d b (fineZero d b) := by
  unfold secondLabel
  rw [Finset.sum_eq_single (fineZero d b)]
  · rw [SymPlGH.Evaluation.Odd.Fine.FineCodeData.strand_pass_root d b b (fineZero d b), if_pos rfl,
      Matrix.conjTranspose_one]
  · intro y _ hy
    rw [SymPlGH.Evaluation.Odd.Fine.FineCodeData.strand_pass_root d b b y, if_neg hy,
      Matrix.conjTranspose_zero, Matrix.zero_kronecker]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- **`ϑ(z, 0, e) = [e = z]`.** -/
theorem gradeTable_zero (b : Bool) (z e : Fin (fineCount d b)) :
    gradeTable d b z (fineZero d b) e = if e = z then 1 else 0 := by
  have hI := SymPlGH.Evaluation.Odd.Fine.FineCodeData.physicalFusionInputs d b
  unfold gradeTable
  rw [secondLabel_zero, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
  have hμ : fineMul d b * (fineLabel d b z ⊗ₖ fineLabel d b (fineZero d b)) * (fineMul d b)ᴴ =
      ((fineCount d b : ℂ))⁻¹ • fineLabel d b z := by
    show (coordinateCopy (C := fineWire d b))ᴴ * _ * (coordinateCopy (C := fineWire d b))ᴴᴴ = _
    rw [Matrix.conjTranspose_conjTranspose, coordinateCopy_eq_copyMatrix]
    exact hI.vacuumR z
  rw [hμ, Matrix.mul_smul, Matrix.trace_smul]
  unfold fineLabel
  rw [(d.D b).codeAtom_mul]
  have hn : (fineCount d b : ℂ) ≠ 0 := by
    have : 0 < fineCount d b := Fin.pos (fineZero d b)
    exact_mod_cast this.ne'
  have hr : (fineRank d b : ℂ) ≠ 0 := by
    have : 0 < (d.D b).size (d.root b) * (d.D b).multiplicity (d.root b) :=
      Nat.mul_pos ((d.D b).size_pos _) ((d.D b).multiplicity_pos _)
    rw [SymPlGH.Evaluation.Odd.Fine.FineCodeData.one, Nat.mul_one] at this
    exact_mod_cast this.ne'
  split_ifs with h
  · subst h
    rw [hI.trace, smul_eq_mul]
    field_simp
  · simp

/-- **A letter with the label `0` leaves the running table unchanged.** -/
theorem runStep_zero (l : FineLetter) (ρ : Fin (fineCount d l.1) → ℂ) :
    runStep d l (fineZero d l.1) ρ = ρ := by
  funext z'
  unfold runStep
  cases l.2
  · simp [gradeTable_zero]
  · simp only [if_true, gradeTable_zero]
    have e : ∀ z, ∑ y, (if fineZero d l.1 = y then (1 : ℂ) else 0) * gradeTable d l.1 z y z' =
        gradeTable d l.1 z (fineZero d l.1) z' := fun z => by simp
    simp [e, gradeTable_zero]

/-- **The labels `0` of a string.** -/
def zeros : (L : List FineLetter) → stringLabels d L
  | [] => ()
  | l :: L => (fineZero d l.1, zeros L)

theorem runTable_zeros : ∀ (L : List FineLetter) (ρ : ∀ b : Bool, Fin (fineCount d b) → ℂ),
    runTable d L (zeros d L) ρ = ρ
  | [], _ => rfl
  | l :: L, ρ => by
    show runTable d L (zeros d L) (Function.update ρ l.1 (runStep d l (fineZero d l.1) (ρ l.1))) = ρ
    rw [runStep_zero, Function.update_eq_self, runTable_zeros L]

theorem labelList₀_zeros : ∀ L : List FineLetter, ∀ p ∈ labelList₀ d L (zeros d L), p.2 = fineZero d p.1
  | [], p, hp => by simp [labelList₀] at hp
  | l :: L, p, hp => by
    simp only [labelList₀, zeros, List.mem_cons] at hp
    rcases hp with rfl | hp
    · rfl
    · exact labelList₀_zeros L p hp

theorem zeroTable_zeros (b : Bool) (L : List FineLetter) : zeroTable d b L (zeros d L) = 1 := by
  unfold zeroTable
  rw [runTable_zeros]
  simp only [if_true, one_mul]
  apply List.prod_eq_one
  intro x hx
  simp only [List.mem_map, List.mem_filter] at hx
  obtain ⟨p, ⟨hp, -⟩, rfl⟩ := hx
  simp [labelList₀_zeros d L p hp]

theorem kron_mulVec_tensor {A B C E : Type} [Fintype B] [Fintype E] (M : Matrix A B ℂ) (N : Matrix C E ℂ)
    (x : B → ℂ) (y : E → ℂ) :
    (M ⊗ₖ N) *ᵥ (fun p => x p.1 * y p.2) = fun p => (M *ᵥ x) p.1 * (N *ᵥ y) p.2 := by
  funext ⟨a, c⟩
  simp only [Matrix.mulVec, dotProduct, Matrix.kroneckerMap_apply, Fintype.sum_prod_type, Finset.sum_mul,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem kron_mulVec_ones {A B C E : Type} [Fintype B] [Fintype E] (M : Matrix A B ℂ) (N : Matrix C E ℂ) :
    (M ⊗ₖ N) *ᵥ (fun _ => (1 : ℂ)) = fun p => (M *ᵥ fun _ => (1 : ℂ)) p.1 * (N *ᵥ fun _ => (1 : ℂ)) p.2 := by
  have h := kron_mulVec_tensor M N (fun _ => (1 : ℂ)) (fun _ => (1 : ℂ))
  simp only [mul_one] at h
  exact h

/-- **The zero row of the passage of a label wire through a letter**: the block at the label `0` of the
output is `[x = 0] 1`. -/
theorem labelCross_zero_row (l : FineLetter) (c : Bool) (x : Fin (fineCount d c)) :
    passageBlock (labelCross d l c) (fineZero d c) x = if x = fineZero d c then 1 else 0 := by
  have root := SymPlGH.Evaluation.Odd.Fine.FineCodeData.strand_pass_root d c l.1
  unfold labelCross
  split_ifs with hd hx hx
  · subst hx
    ext u v
    have e := congrFun (congrFun (root (fineZero d c)) u) v
    simp only [passageBlock, labelPassDual, Matrix.of_apply] at e ⊢
    rw [e]; simp [Matrix.one_apply, eq_comm]
  · ext u v
    have e := congrFun (congrFun (root x) u) v
    simp only [passageBlock, labelPassDual, Matrix.of_apply, if_neg hx] at e ⊢
    rw [e]; simp
  · subst hx
    rw [root, if_pos rfl]
  · have m := (SymPlGH.Evaluation.Odd.Fine.FineCodeData.pass_magic d c l.1).rowProduct (fineZero d c)
      (fineZero d c) x
    rw [root (fineZero d c), if_pos rfl, Matrix.one_mul, if_neg (Ne.symm hx)] at m
    exact m

theorem letterRead_self (l : FineLetter) (y : Fin (fineCount d l.1)) :
    letterRead d l l.1 y = if l.2 then dualHead d l.1 y else fineLabel d l.1 y := by
  rcases l with ⟨_ | _, _ | _⟩ <;> rfl

theorem fineLabel_ones (b : Bool) (y : Fin (fineCount d b)) :
    fineLabel d b y *ᵥ (fun _ => (1 : ℂ)) = if y = fineZero d b then (fun _ : fineWire d b => (1 : ℂ)) else 0 := by
  have h := SymPlGH.Evaluation.Odd.Fine.FineCodeData.line d b y
  unfold fineLabel
  convert h using 2

theorem fineLabel_transpose_ones (b : Bool) (y : Fin (fineCount d b)) :
    (fineLabel d b y)ᵀ *ᵥ (fun _ => (1 : ℂ)) = if y = fineZero d b then (fun _ : fineWire d b => (1 : ℂ)) else 0 := by
  have hI := SymPlGH.Evaluation.Odd.Fine.FineCodeData.physicalFusionInputs d b
  have herm : (fineLabel d b y)ᴴ = fineLabel d b y := hI.herm y
  have h := fineLabel_ones d b y
  funext u
  have hu := congrFun h u
  have e : ((fineLabel d b y)ᵀ *ᵥ fun _ => (1 : ℂ)) u = star ((fineLabel d b y *ᵥ fun _ => (1 : ℂ)) u) := by
    conv_lhs => rw [← herm]
    simp [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, star_sum]
  rw [e, hu]
  split_ifs <;> simp

/-- The label read on a dual letter fixes `𝟙` exactly when it is `0`: `Q_x 𝟙 = ϑ(x, 0, 0) 𝟙 = [x = 0] 𝟙`. -/
theorem dualHead_ones (b : Bool) (y : Fin (fineCount d b)) :
    dualHead d b y *ᵥ (fun _ => (1 : ℂ)) = if y = fineZero d b then (fun _ : fineWire d b => (1 : ℂ)) else 0 := by
  unfold dualHead
  rw [Matrix.sum_mulVec]
  simp only [Matrix.smul_mulVec, fineLabel_ones]
  rw [Finset.sum_eq_single (fineZero d b) (fun a _ ha => by rw [if_neg ha, smul_zero]) (by simp), if_pos rfl,
    gradeTable_zero]
  by_cases hy : y = fineZero d b
  · rw [if_pos hy.symm, if_pos hy, one_smul]
  · rw [if_neg (fun h => hy h.symm), if_neg hy, zero_smul]

theorem placeRead_head_ones (l : FineLetter) (L : List FineLetter) (y : Fin (fineCount d l.1)) :
    (letterRead d l l.1 y ⊗ₖ (1 : Matrix (stringWire d L) (stringWire d L) ℂ)) *ᵥ
        (fun _ : fineWire d l.1 × stringWire d L => (1 : ℂ)) =
      if y = fineZero d l.1 then (fun _ : fineWire d l.1 × stringWire d L => (1 : ℂ)) else 0 := by
  have one2 : (fun _ : fineWire d l.1 × stringWire d L => (1 : ℂ)) =
      fun r => (fun _ : fineWire d l.1 => (1 : ℂ)) r.1 * (fun _ : stringWire d L => (1 : ℂ)) r.2 := by
    funext r; simp
  rw [kron_mulVec_ones, Matrix.one_mulVec, letterRead_self]
  split_ifs with hd hy hy
  · rw [dualHead_ones, if_pos hy]; funext r; simp
  · rw [dualHead_ones, if_neg hy]; funext r; simp
  · rw [fineLabel_ones, if_pos hy]; funext r; simp
  · rw [fineLabel_ones, if_neg hy]; funext r; simp

theorem placeRead_tail_ones (l : FineLetter) (L : List FineLetter) (k : ℕ) (c : Bool) (y : Fin (fineCount d c))
    (ih : ∀ z : Fin (fineCount d c), placeRead d L k c z *ᵥ (fun _ => (1 : ℂ)) =
      if z = fineZero d c then (fun _ : stringWire d L => (1 : ℂ)) else 0) :
    (∑ z, (passageBlock (labelCross d l c) z y)ᴴ ⊗ₖ placeRead d L k c z) *ᵥ
        (fun _ : fineWire d l.1 × stringWire d L => (1 : ℂ)) =
      if y = fineZero d c then (fun _ : fineWire d l.1 × stringWire d L => (1 : ℂ)) else 0 := by
  have one2 : (fun _ : fineWire d l.1 × stringWire d L => (1 : ℂ)) =
      fun r => (fun _ : fineWire d l.1 => (1 : ℂ)) r.1 * (fun _ : stringWire d L => (1 : ℂ)) r.2 := by
    funext r; simp
  rw [Matrix.sum_mulVec, Finset.sum_eq_single (fineZero d c)]
  · rw [kron_mulVec_ones, ih, if_pos rfl, labelCross_zero_row]
    split_ifs with hy
    · funext r; simp
    · funext r; simp
  · intro z _ hz
    rw [kron_mulVec_ones, ih, if_neg hz]
    funext r
    simp
  · intro h; exact absurd (Finset.mem_univ _) h

/-- **A label read at a letter of its own side fixes `𝟙` exactly when it is `0`.** -/
theorem placeRead_ones : ∀ (L : List FineLetter) (xs : stringLabels d L),
    ∀ p ∈ labelList d L xs, ∀ y : Fin (fineCount d p.2.1),
      placeRead d L p.1 p.2.1 y *ᵥ (fun _ => (1 : ℂ)) =
        if y = fineZero d p.2.1 then (fun _ : stringWire d L => (1 : ℂ)) else 0
  | [], _, p, hp => by simp [labelList] at hp
  | l :: L, xs, p, hp => by
    simp only [labelList, List.mem_cons, List.mem_map] at hp
    rcases hp with rfl | ⟨p', hp', rfl⟩
    · intro y
      exact placeRead_head_ones d l L y
    · intro y
      exact placeRead_tail_ones d l L p'.1 p'.2.1 y (placeRead_ones L xs.2 p' hp')

theorem labelList₀_eq_map : ∀ (L : List FineLetter) (x : stringLabels d L),
    labelList₀ d L x = (labelList d L x).map Prod.snd
  | [], _ => rfl
  | l :: L, x => by
    show ⟨l.1, x.1⟩ :: labelList₀ d L x.2 = (⟨l.1, x.1⟩ :: ((labelList d L x.2).map fun p => (p.1 + 1, p.2)).map Prod.snd)
    rw [labelList₀_eq_map L x.2, List.map_map]
    rfl

theorem eq_zeros_of_labels : ∀ (L : List FineLetter) (x : stringLabels d L),
    (∀ q ∈ labelList₀ d L x, q.2 = fineZero d q.1) → x = zeros d L
  | [], _, _ => rfl
  | l :: L, x, h => by
    obtain ⟨x0, x'⟩ := x
    have h0 : x0 = fineZero d l.1 := h ⟨l.1, x0⟩ List.mem_cons_self
    have h' := eq_zeros_of_labels L x' (fun q hq => h q (List.mem_cons_of_mem _ hq))
    rw [h0, h']
    rfl

theorem prod_placeRead_ones (L : List FineLetter) (xs : stringLabels d L) :
    ∀ ps : List (ℕ × Σ b : Bool, Fin (fineCount d b)), (∀ p ∈ ps, p ∈ labelList d L xs) →
      (ps.map fun p => placeRead d L p.1 p.2.1 p.2.2).prod *ᵥ (fun _ => (1 : ℂ)) =
        if ∀ p ∈ ps, p.2.2 = fineZero d p.2.1 then (fun _ : stringWire d L => (1 : ℂ)) else 0
  | [], _ => by simp
  | p :: ps, h => by
    rw [List.map_cons, List.prod_cons, ← Matrix.mulVec_mulVec,
      prod_placeRead_ones L xs ps (fun p' hp' => h p' (List.mem_cons_of_mem _ hp'))]
    by_cases hps : ∀ p' ∈ ps, p'.2.2 = fineZero d p'.2.1
    · rw [if_pos hps, placeRead_ones d L xs p (h p List.mem_cons_self)]
      by_cases hp : p.2.2 = fineZero d p.2.1
      · rw [if_pos hp, if_pos]
        intro p' hp'
        rcases List.mem_cons.mp hp' with rfl | hp'
        · exact hp
        · exact hps p' hp'
      · rw [if_neg hp, if_neg]
        intro hall
        exact hp (hall p List.mem_cons_self)
    · rw [if_neg hps, Matrix.mulVec_zero, if_neg]
      intro hall
      exact hps fun p' hp' => hall p' (List.mem_cons_of_mem _ hp')

/-- **Each side's projection fixes `𝟙`.** -/
theorem sideZeroProj_ones (b : Bool) (L : List FineLetter) :
    sideZeroProj d b L *ᵥ (fun _ => (1 : ℂ)) = fun _ => 1 := by
  unfold sideZeroProj
  rw [Matrix.sum_mulVec, Finset.sum_eq_single (zeros d L)]
  · rw [Matrix.smul_mulVec, zeroTable_zeros, one_smul]
    unfold labelsRead
    rw [← List.map_reverse, prod_placeRead_ones d L (zeros d L) _
      (fun p hp => (List.mem_filter.mp (List.mem_reverse.mp hp)).1), if_pos]
    intro p hp
    have hp' := (List.mem_filter.mp (List.mem_reverse.mp hp)).1
    have := labelList₀_zeros d L p.2 (by rw [labelList₀_eq_map]; exact List.mem_map_of_mem hp')
    exact this
  · intro x _ hx
    rw [Matrix.smul_mulVec]
    unfold labelsRead
    rw [← List.map_reverse, prod_placeRead_ones d L x _
      (fun p hp => (List.mem_filter.mp (List.mem_reverse.mp hp)).1)]
    split_ifs with hb
    · -- some label of the other side is not `0`
      have : ∃ q ∈ labelList₀ d L x, q.2 ≠ fineZero d q.1 := by
        by_contra hno
        push_neg at hno
        exact hx (eq_zeros_of_labels d L x hno)
      obtain ⟨q, hq, hq0⟩ := this
      have hqb : q.1 ≠ b := by
        intro hqb
        rw [labelList₀_eq_map] at hq
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
        exact hq0 (hb p (List.mem_reverse.mpr (List.mem_filter.mpr ⟨hp, by simpa using hqb⟩)))
      have hz : zeroTable d b L x = 0 := by
        unfold zeroTable
        rw [List.prod_eq_zero, mul_zero]
        rw [List.mem_map]
        exact ⟨q, List.mem_filter.mpr ⟨hq, by simpa using hqb⟩, by simp [hq0]⟩
      rw [hz, zero_smul]
    · rw [smul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- **Lemma 15.30 (Step 5): the projection onto the part of grade zero fixes `𝟙`.** -/
theorem gradeZeroProj_ones (L : List FineLetter) :
    gradeZeroProj d L *ᵥ (fun _ => (1 : ℂ)) = fun _ => 1 := by
  unfold gradeZeroProj
  rw [← Matrix.mulVec_mulVec, sideZeroProj_ones, sideZeroProj_ones]

end SymPlGH.Paper.Section15Steps
