module

public import SymPlGH.Paper.Section14StepsSquareClassRightMatrices
public import SymPlGH.Evaluation.Frames.CompressedPassUnitary
public import SymPlGH.Paper.Section14StepsPermutedPassage

/-!
# The square classes pass a range of the squares: matrices (Lemma 14.24 (C), Step C)

Let `R_{y'y}` be an array of orthogonal projections on `ℂ^W` with sum `1` in every row and column, indexed
by the colours `y` (the passage `R^{(a)}` of the right colour through the range of the squares `W`, in the
basis `e^{(-1)}_J`), matched: `R_{y'y} e_{cl(y)} = [y' = y] e_{cl(y)}`, and let `E` be an isometry onto a
subspace `D` of the colours (the square classes) with `E_{yJ} ≠ 0` only for `cl(y) = J`, whose range
contains the constant vector.

* `classTransport`: the hypotheses of Lemma 13.3 for the inverse passage, the projection `E E^*` and the
  constant vector;
* `transported_eq_classes`: at finitely many lines of the powers of the transported projection it is
  `E E^*`;
* `pass_comm_classes`: then `R` commutes with the projection onto `D`;
* `tauOf`, `tauOf_unitary`, `tauOf_matched` ((14.taumatched)): the compression
  `τ = (1 ⊗ E^*) R (E ⊗ 1)` is a unitary from `D ⊗ W` to `W ⊗ D` with `τ(e_J ⊗ e_J) = e_J ⊗ e_J`;
* `tauOf_passageArray`, `tauOf_blocks`: when `E_{yJ} = [cl(y) = J] κ` with `κ` real, `κ² t = 1` and every
  class of size `t`, the blocks of `τ` are the class sums of `R` and are orthogonal projections with sum `1`
  in every row and column: `τ` respects the copying tensor of `D`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.StepsClassThroughSquares

open Matrix SymPlGH.CopyPartition SymPlGH.Paper.StepsRuns SymPlGH.Paper.StepsFiveWire SymPlGH.Paper.StepsSquareRange
open SymPlGH.Paper.StepsSquareClassRight SymPlGH.Evaluation.Frames
open scoped Kronecker ComplexOrder

variable {ι : Type} [Fintype ι] [DecidableEq ι] {Cl : Type} [Fintype Cl] [DecidableEq Cl]
  {R : ι → ι → Matrix Cl Cl ℂ} (hR : PassageArray R)

include hR in
theorem bp_unitary : blockPass R * (blockPass R)ᴴ = 1 ∧ (blockPass R)ᴴ * blockPass R = 1 :=
  blocks_unitary (blocksOfArray (passageBlock_blockPass R) hR)

/-- The constant vector of the colours. -/
def onesι : ι → ℂ := fun _ => 1

include hR in
/-- The passage carries the constant vector of the colours across. -/
theorem bp_ones (x : Cl → ℂ) : blockPass R *ᵥ tensorVec onesι x = tensorVec x onesι := by
  funext ⟨w, yh⟩
  have e : (blockPass R *ᵥ tensorVec onesι x) (w, yh) = ((∑ y, R yh y) *ᵥ x) w := by
    simp only [mulVec, dotProduct, blockPass, tensorVec, onesι, Fintype.sum_prod_type, Matrix.of_apply, one_mul,
      Matrix.sum_apply, Finset.sum_mul]
    exact Finset.sum_comm
  rw [e, hR.rowSum, one_mulVec]
  simp [tensorVec, onesι]

include hR in
theorem bpH_ones (x : Cl → ℂ) : (blockPass R)ᴴ *ᵥ tensorVec x onesι = tensorVec onesι x := by
  rw [← bp_ones hR x, mulVec_mulVec, (bp_unitary hR).2, one_mulVec]

variable {E : Matrix ι Cl ℂ} (iso : Eᴴ * E = 1) (ones : (E * Eᴴ) *ᵥ onesι = onesι)

include iso in
theorem projE : IsOrthProjection (E * Eᴴ) :=
  ⟨by rw [Matrix.mul_assoc, ← Matrix.mul_assoc Eᴴ, iso, Matrix.one_mul], by rw [conjTranspose_mul,
    conjTranspose_conjTranspose]⟩

include hR iso ones in
/-- **The hypotheses of Lemma 13.3** for the inverse passage, `E E^*` and the constant vector. -/
theorem classTransport : RangeTransport (blockPass R)ᴴ onesι onesι (E * Eᴴ) :=
  ⟨by rw [conjTranspose_conjTranspose]; exact (bp_unitary hR).1,
    by rw [conjTranspose_conjTranspose]; exact (bp_unitary hR).2, bpH_ones hR, projE iso, ones⟩

theorem onesι_ne [Nonempty ι] : (onesι : ι → ℂ) ≠ 0 := by
  obtain ⟨y⟩ := ‹Nonempty ι›
  intro h
  have := congrFun h y
  simp [onesι] at this

variable (cl : ι → Cl) (matched : ∀ y yh, R yh y *ᵥ Pi.single (cl y) 1 = if yh = y then Pi.single (cl y) 1 else 0)
  (support : ∀ y J, E y J ≠ 0 → cl y = J)

include matched support in
/-- The passage carries `e_J` of the colours with `e_J` of `W` across. -/
theorem bp_class (J : Cl) :
    blockPass R *ᵥ tensorVec (fun y => E y J) (Pi.single J 1) = tensorVec (Pi.single J 1) (fun y => E y J) := by
  funext ⟨w, yh⟩
  have e : (blockPass R *ᵥ tensorVec (fun y => E y J) (Pi.single J 1)) (w, yh) =
      ∑ y, E y J * (R yh y *ᵥ Pi.single J 1) w := by
    simp only [mulVec, dotProduct, blockPass, tensorVec, Fintype.sum_prod_type, Matrix.of_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  rw [e]
  have h : ∀ y, E y J * (R yh y *ᵥ Pi.single J 1) w = if y = yh then E yh J * (Pi.single J (1 : ℂ) : Cl → ℂ) w else 0 := by
    intro y
    by_cases hy : E y J = 0
    · by_cases hyy : y = yh
      · subst hyy; simp [hy]
      · simp [hy, hyy]
    · have hc := support y J hy
      subst hc
      rw [matched y yh]
      by_cases hyy : yh = y
      · subst hyy; simp
      · simp [hyy, Ne.symm hyy]
  simp only [h, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  simp [tensorVec, mul_comm]

include hR iso ones matched support in
/-- **The transported projection is `E E^*`** (Lemma 13.3 applied with `E E^*` and the constant vector). -/
theorem transported_eq_classes [Nonempty ι] [Nonempty Cl]
    (finite : FinitePowerRays (transportedProjection (blockPass R)ᴴ (E * Eᴴ))) :
    transportedProjection (blockPass R)ᴴ (E * Eᴴ) = E * Eᴴ := by
  set T := classTransport hR iso ones
  set P' := transportedProjection (blockPass R)ᴴ (E * Eᴴ)
  have hZ := T.range_eq_kronecker onesι_ne finite
  have hP' := T.projection_isOrthProjection onesι_ne finite
  have fixJ : ∀ J, P' *ᵥ (fun y => E y J) = fun y => E y J := by
    intro J
    have hp := bp_class cl matched support J
    have back : (blockPass R)ᴴ *ᵥ tensorVec (Pi.single J 1) (fun y => E y J) =
        tensorVec (fun y => E y J) (Pi.single J 1) := by
      rw [← hp, mulVec_mulVec, (bp_unitary hR).2, one_mulVec]
    have Pfix : (E * Eᴴ) *ᵥ (fun y => E y J) = fun y => E y J := by
      have : (fun y => E y J) = E *ᵥ Pi.single J 1 := by
        funext y; simp [mulVec, dotProduct, Pi.single_apply]
      rw [this, mulVec_mulVec, Matrix.mul_assoc, iso, Matrix.mul_one]
    have Zv : transportedRange (blockPass R)ᴴ (E * Eᴴ) *ᵥ tensorVec (fun y => E y J) (Pi.single J 1) =
        tensorVec (fun y => E y J) (Pi.single J 1) := by
      rw [transportedRange_eq, ← mulVec_mulVec, ← mulVec_mulVec, conjTranspose_conjTranspose, hp,
        kronecker_mulVec_tensorVec, one_mulVec, Pfix, back]
    rw [hZ, kronecker_mulVec_tensorVec, one_mulVec] at Zv
    funext y
    have := congrFun Zv (y, J)
    simpa [tensorVec] using this
  have PE : P' * E = E := by
    ext y J
    have := congrFun (fixJ J) y
    simpa [mulVec, dotProduct, Matrix.mul_apply] using this
  have PP : P' * (E * Eᴴ) = E * Eᴴ := by rw [← Matrix.mul_assoc, PE]
  have PP' : (E * Eᴴ) * P' = E * Eᴴ := by
    have := congrArg conjTranspose PP
    rwa [conjTranspose_mul, hP'.hermitian, (projE iso).hermitian] at this
  have hQ : IsOrthProjection (P' - E * Eᴴ) := by
    refine ⟨?_, ?_⟩
    · rw [sub_mul, mul_sub, mul_sub, hP'.idempotent, PP, PP', (projE iso).idempotent]; abel
    · rw [conjTranspose_sub, hP'.hermitian, (projE iso).hermitian]
  have tr : trace (P' - E * Eᴴ) = 0 := by rw [trace_sub, T.trace_projection_eq, sub_self]
  have h0 : P' - E * Eᴴ = 0 := by
    have : trace ((P' - E * Eᴴ)ᴴ * (P' - E * Eᴴ)) = 0 := by rw [hQ.hermitian, hQ.idempotent, tr]
    exact Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp this
  exact sub_eq_zero.mp h0

include hR iso ones matched support in
/-- **The passage commutes with the projection onto the square classes** (Step C). -/
theorem pass_comm_classes [Nonempty ι] [Nonempty Cl]
    (finite : FinitePowerRays (transportedProjection (blockPass R)ᴴ (E * Eᴴ))) :
    ((1 : Matrix Cl Cl ℂ) ⊗ₖ (E * Eᴴ)) * blockPass R = blockPass R * ((E * Eᴴ) ⊗ₖ (1 : Matrix Cl Cl ℂ)) := by
  set T := classTransport hR iso ones
  have hZ := T.range_eq_kronecker onesι_ne finite
  rw [transported_eq_classes hR iso ones cl matched support finite, transportedRange_eq,
    conjTranspose_conjTranspose] at hZ
  have e := congrArg (fun M : Matrix (ι × Cl) (ι × Cl) ℂ => blockPass R * M) hZ
  simp only [← Matrix.mul_assoc, (bp_unitary hR).1, Matrix.one_mul] at e
  exact e

/-- **The passage of the square classes through `W`**: `τ = (1 ⊗ E^*) R (E ⊗ 1)`, from `D ⊗ W` to
`W ⊗ D`. -/
def tauOf (R : ι → ι → Matrix Cl Cl ℂ) (E : Matrix ι Cl ℂ) : Matrix (Cl × Cl) (Cl × Cl) ℂ :=
  ((1 : Matrix Cl Cl ℂ) ⊗ₖ Eᴴ) * blockPass R * (E ⊗ₖ (1 : Matrix Cl Cl ℂ))

include hR iso ones matched support in
/-- **`τ` is unitary.** -/
theorem tauOf_unitary [Nonempty ι] [Nonempty Cl]
    (finite : FinitePowerRays (transportedProjection (blockPass R)ᴴ (E * Eᴴ))) :
    (tauOf R E)ᴴ * tauOf R E = 1 ∧ tauOf R E * (tauOf R E)ᴴ = 1 := by
  have c := pass_comm_classes hR iso ones cl matched support finite
  have hu := bp_unitary hR
  exact CodeFamily.compressedPass_unitary (blockPass R) E iso ⟨hu.2, hu.1⟩ c.symm

theorem kron_mulVec_tensorVec' {X X' Y Y' : Type} [Fintype X'] [Fintype Y'] (A : Matrix X X' ℂ)
    (B : Matrix Y Y' ℂ) (u : X' → ℂ) (v : Y' → ℂ) :
    (A ⊗ₖ B) *ᵥ tensorVec u v = tensorVec (A *ᵥ u) (B *ᵥ v) := by
  funext ij
  simp only [mulVec, dotProduct, tensorVec, kroneckerMap_apply, Fintype.sum_prod_type]
  rw [Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

include hR matched support in
/-- **(14.taumatched)**: `τ(e_J ⊗ e_J) = e_J ⊗ e_J`. -/
theorem tauOf_matched (iso : Eᴴ * E = 1) (J : Cl) :
    tauOf R E *ᵥ tensorVec (Pi.single J 1) (Pi.single J 1) = tensorVec (Pi.single J 1) (Pi.single J 1) := by
  have col : E *ᵥ (Pi.single J (1 : ℂ) : Cl → ℂ) = fun y => E y J := by
    funext y; simp [mulVec, dotProduct, Pi.single_apply]
  rw [tauOf, ← mulVec_mulVec, ← mulVec_mulVec, kron_mulVec_tensorVec' E (1 : Matrix Cl Cl ℂ)]
  simp only [Matrix.one_mulVec, col]
  rw [bp_class cl matched support J, kron_mulVec_tensorVec' (1 : Matrix Cl Cl ℂ) Eᴴ]
  simp only [Matrix.one_mulVec]
  rw [← col, mulVec_mulVec, iso, Matrix.one_mulVec]

/-! ### `τ` respects the copying tensor of the square classes -/

section Copy

variable (cl : ι → Cl) {κ : ℂ} {t : ℕ} (hE : ∀ y J, E y J = if cl y = J then κ else 0) (κreal : star κ = κ)
  (fib : ∀ J, (Finset.univ.filter fun y => cl y = J).card = t) (ht : κ * κ * t = 1)

/-- The sum of the entries of `R` from the class `J` to the class `J'`. -/
def classSum (R : ι → ι → Matrix Cl Cl ℂ) (J' J : Cl) : Matrix Cl Cl ℂ :=
  ∑ y' ∈ Finset.univ.filter (fun y' => cl y' = J'), ∑ y ∈ Finset.univ.filter (fun y => cl y = J), R y' y

include hE κreal in
theorem passageBlock_tauOf (J' J : Cl) : passageBlock (tauOf R E) J' J = (κ * κ) • classSum cl R J' J := by
  rw [tauOf, SymPlGH.Paper.StepsPermuted.PermPasses.passageBlock_conj]
  simp only [passageBlock_blockPass, conjTranspose_apply, hE]
  unfold classSum
  rw [Finset.sum_filter, Finset.smul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases ha : cl a = J'
  · simp only [ha, ite_true, Finset.smul_sum]
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun b _ => ?_
    by_cases hb : cl b = J
    · simp [hb, κreal]
    · simp [hb]
  · simp [ha]

include hE κreal ht in
/-- The commutation in classes: `∑_{w ∈ cl u} R_{v w} = ∑_{w ∈ cl v} R_{w u}`. -/
theorem class_comm
    (comm : ((1 : Matrix Cl Cl ℂ) ⊗ₖ (E * Eᴴ)) * blockPass R = blockPass R * ((E * Eᴴ) ⊗ₖ (1 : Matrix Cl Cl ℂ)))
    (v u : ι) :
    ∑ w ∈ Finset.univ.filter (fun w => cl w = cl u), R v w = ∑ w ∈ Finset.univ.filter (fun w => cl w = cl v), R w u := by
  have hb := (matrixPassNatural_iff_block (blockPass R) (blockPass R) (E * Eᴴ)).mp comm.symm v u
  have P : ∀ a b, (E * Eᴴ) a b = if cl a = cl b then κ * κ else 0 := by
    intro a b
    simp only [Matrix.mul_apply, conjTranspose_apply, hE, apply_ite star, star_zero, κreal]
    rw [Finset.sum_eq_single (cl a)]
    · by_cases h : cl a = cl b
      · simp [h]
      · simp [h, Ne.symm h]
    · intro J _ hJ; simp [Ne.symm hJ]
    · simp
  simp only [P, passageBlock_blockPass, ite_smul, zero_smul, ← Finset.sum_filter] at hb
  have hk : κ * κ ≠ 0 := by
    intro h0; rw [h0, zero_mul] at ht; exact zero_ne_one ht
  simp only [← Finset.smul_sum] at hb
  have hb' := congrArg (fun M => (κ * κ)⁻¹ • M) hb
  simp only [smul_smul, inv_mul_cancel₀ hk, one_smul] at hb'
  have e2 : (Finset.univ.filter fun w => cl w = cl v) = Finset.univ.filter fun w => cl v = cl w := by
    ext w; simp [eq_comm]
  rw [e2]
  exact hb'

variable (comm : ((1 : Matrix Cl Cl ℂ) ⊗ₖ (E * Eᴴ)) * blockPass R = blockPass R * ((E * Eᴴ) ⊗ₖ (1 : Matrix Cl Cl ℂ)))

include hE κreal fib ht comm in
/-- A block of `τ` is the sum of the entries of `R` from any colour of the class `J'` into the class `J`,
and the sum of the entries of `R` from the class `J'` into any colour of the class `J`. -/
theorem tauOf_block_rep (J' J : Cl) (yh u : ι) (hyh : cl yh = J') (hu : cl u = J) :
    passageBlock (tauOf R E) J' J = ∑ y ∈ Finset.univ.filter (fun y => cl y = J), R yh y ∧
      passageBlock (tauOf R E) J' J = ∑ w ∈ Finset.univ.filter (fun w => cl w = J'), R w u := by
  have key : ∀ y', cl y' = J' →
      ∑ y ∈ Finset.univ.filter (fun y => cl y = J), R y' y = ∑ w ∈ Finset.univ.filter (fun w => cl w = J'), R w u := by
    intro y' hy'
    have h := class_comm cl hE κreal ht comm y' u
    rw [hu, hy'] at h
    exact h
  have hT : passageBlock (tauOf R E) J' J = ∑ w ∈ Finset.univ.filter (fun w => cl w = J'), R w u := by
    rw [passageBlock_tauOf cl hE κreal, classSum,
      Finset.sum_congr rfl fun y' hy' => key y' (Finset.mem_filter.mp hy').2, Finset.sum_const, fib,
      ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, ht, one_smul]
  exact ⟨by rw [hT, key yh hyh], hT⟩

omit [DecidableEq ι] in
theorem sum_filter_mul_sum_filter {X : Type} [Fintype X] [DecidableEq X] (f : X → Cl) (J J₂ : Cl)
    (A B : X → Matrix Cl Cl ℂ) (h : ∀ x x₂, A x * B x₂ = if x = x₂ then A x else 0) :
    (∑ x ∈ Finset.univ.filter (fun x => f x = J), A x) * ∑ x ∈ Finset.univ.filter (fun x => f x = J₂), B x =
      if J = J₂ then ∑ x ∈ Finset.univ.filter (fun x => f x = J), A x else 0 := by
  rw [Finset.sum_mul_sum]
  simp only [h, Finset.sum_ite_eq, Finset.mem_filter, Finset.mem_univ, true_and]
  split_ifs with hJ
  · subst hJ
    exact Finset.sum_congr rfl fun x hx => by rw [ite_eq_left (Finset.mem_filter.mp hx).2]
  · exact Finset.sum_eq_zero fun x hx => by
      exact ite_eq_right_iff.mpr fun h2 => absurd ((Finset.mem_filter.mp hx).2.symm.trans h2) hJ

include hR hE κreal fib ht comm in
/-- **`τ` respects the copying tensor of the square classes**: its blocks are orthogonal projections with
sum `1` in every row and column. -/
theorem tauOf_passageArray : PassageArray (passageBlock (tauOf R E)) := by
  have tpos : 0 < t := by
    rcases Nat.eq_zero_or_pos t with h0 | h0
    · rw [h0, Nat.cast_zero, mul_zero] at ht; exact absurd ht zero_ne_one
    · exact h0
  have rep : ∀ J, ∃ y, cl y = J := fun J => by
    have : 0 < (Finset.univ.filter fun y => cl y = J).card := by rw [fib]; exact tpos
    obtain ⟨y, hy⟩ := Finset.card_pos.mp this
    exact ⟨y, (Finset.mem_filter.mp hy).2⟩
  have B := tauOf_block_rep cl hE κreal fib ht comm
  refine ⟨fun J' J => ?_, fun J' J J₂ => ?_, fun J' J'' J => ?_, fun J' => ?_, fun J => ?_⟩
  · obtain ⟨yh, hyh⟩ := rep J'; obtain ⟨u, hu⟩ := rep J
    rw [(B J' J yh u hyh hu).1, conjTranspose_sum]
    exact Finset.sum_congr rfl fun y _ => hR.herm yh y
  · obtain ⟨yh, hyh⟩ := rep J'; obtain ⟨u, hu⟩ := rep J; obtain ⟨u₂, hu₂⟩ := rep J₂
    rw [(B J' J yh u hyh hu).1, (B J' J₂ yh u₂ hyh hu₂).1]
    exact sum_filter_mul_sum_filter cl J J₂ _ _ fun y y₂ => hR.row yh y y₂
  · obtain ⟨u, hu⟩ := rep J; obtain ⟨yh, hyh⟩ := rep J'; obtain ⟨yh₂, hyh₂⟩ := rep J''
    rw [(B J' J yh u hyh hu).2, (B J'' J yh₂ u hyh₂ hu).2]
    exact sum_filter_mul_sum_filter cl J' J'' _ _ fun w w₂ => hR.col w w₂ u
  · obtain ⟨yh, hyh⟩ := rep J'
    have e : ∀ J, passageBlock (tauOf R E) J' J = ∑ y ∈ Finset.univ.filter (fun y => cl y = J), R yh y :=
      fun J => by obtain ⟨u, hu⟩ := rep J; exact (B J' J yh u hyh hu).1
    simp_rw [e]
    rw [Finset.sum_fiberwise Finset.univ cl (R yh)]
    exact hR.rowSum yh
  · obtain ⟨u, hu⟩ := rep J
    have e : ∀ J', passageBlock (tauOf R E) J' J = ∑ w ∈ Finset.univ.filter (fun w => cl w = J'), R w u :=
      fun J' => by obtain ⟨yh, hyh⟩ := rep J'; exact (B J' J yh u hyh hu).2
    simp_rw [e]
    rw [Finset.sum_fiberwise Finset.univ cl (fun w => R w u)]
    exact hR.colSum u

include hR hE κreal fib ht comm in
theorem tauOf_blocks : CheckerboardBlockProjections (tauOf R E) :=
  blocksOfArray (fun _ _ => rfl) (tauOf_passageArray hR cl hE κreal fib ht comm)

end Copy

end SymPlGH.Paper.StepsClassThroughSquares
