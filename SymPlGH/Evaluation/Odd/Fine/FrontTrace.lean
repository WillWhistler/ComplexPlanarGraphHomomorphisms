module

public import SymPlGH.Evaluation.Frames.FrameRestrictCount
public import SymPlGH.Evaluation.Odd.Fine.FrameBaseChange
public import SymPlGH.Evaluation.Odd.Fine.SlotSwapLocal

/-!
# The partial trace of the regular projection over the slots before the last two Section 13, Lemma 15.17

Section 13 (the frame is split by the equality patterns. The regular part `K = OA` consists of bijective
lists), Lemma 15.17 (the matrices opened by the slots before the last two).

The regular projection `Q'` of the frame on the slots `0, …, N` is `(1 ⊗ Q)(1 − Σ_j E_j)` on the sector
(`regularProjectionOn_succ`), `E_j` the pair test between slot `0` and slot `j`. The pair test between slot `0` and
another slot is the coordinate equality test of the first two slots transported by an exchange of the other slots,
so its partial trace over slot `0` is the identity (`fusedHeadTrace_fTest`). Hence:

* `headTrace_regularProjectionOn`: **the partial trace over slot `0` of the regular projection is
  `(|X (sort 0)| − m) Q`**, `m` the number of the other slots of the sort of slot `0`;
* `Fine.frontTrace_regularProjectionOn`: the partial trace over the slots before the last two is a multiple of the
  regular projection of the last two slots;
* `Fine.trace_regular_pairOpened`: **for slots before the last two and two last slots of different sorts, the
  regular projection cuts the trace of a matrix opened by the slots before the last two uniformly**:
  `tr ((Q ⊗ 1) M) = c · tr f` with one constant `c`, and `c · |T| = tr Q`, `T` the tuples of the last two slots.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Frames.CodeFamily

open Matrix SymPlGH.CopyPartition Finset Equiv
open scoped Kronecker

variable {σ : Type} [Fintype σ] [DecidableEq σ] (F : CodeFamily σ)

/-! ### The partial trace over the first slot of the fused frame -/

section Fused

variable (N : ℕ)

/-- **The partial trace over the first slot** of a matrix of the fused frame. -/
def fusedHeadTrace (X : Matrix (Fin (N + 1) → F.Pt) (Fin (N + 1) → F.Pt) ℂ) :
    Matrix (Fin N → F.Pt) (Fin N → F.Pt) ℂ :=
  Matrix.of fun v v' => ∑ a, X (Fin.cons a v) (Fin.cons a v')

/-- **Operators on the other slots pass the partial trace over the first slot.** -/
theorem fusedHeadTrace_localize_mul (V : Matrix (Fin (N + 2) → F.Pt) (Fin (N + 2) → F.Pt) ℂ)
    (X : Matrix (Fin ((N + 1) + 2) → F.Pt) (Fin ((N + 1) + 2) → F.Pt) ℂ) :
    F.fusedHeadTrace (N + 2) (localizeMatrix (Fin.succEmb (N + 2)) V * X) = V * F.fusedHeadTrace (N + 2) X := by
  ext v v'
  simp only [fusedHeadTrace, of_apply, Matrix.mul_apply, Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Frames.sum_fin_cons]
  rw [Finset.sum_eq_single a (fun b _ hb => Finset.sum_eq_zero fun w _ => by
    simp [localizeMatrix_apply, equalOffPorts_succEmb, Ne.symm hb])
    (by simp)]
  refine Finset.sum_congr rfl fun w _ => ?_
  simp [localizeMatrix_apply, equalOffPorts_succEmb]

/-- **Operators on the other slots pass the partial trace over the first slot**, on the right. -/
theorem fusedHeadTrace_mul_localize (V : Matrix (Fin (N + 2) → F.Pt) (Fin (N + 2) → F.Pt) ℂ)
    (X : Matrix (Fin ((N + 1) + 2) → F.Pt) (Fin ((N + 1) + 2) → F.Pt) ℂ) :
    F.fusedHeadTrace (N + 2) (X * localizeMatrix (Fin.succEmb (N + 2)) V) = F.fusedHeadTrace (N + 2) X * V := by
  ext v v'
  simp only [fusedHeadTrace, of_apply, Matrix.mul_apply, Finset.sum_mul]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Frames.sum_fin_cons]
  rw [Finset.sum_eq_single a (fun b _ hb => Finset.sum_eq_zero fun w _ => by
    simp [localizeMatrix_apply, equalOffPorts_succEmb, hb])
    (by simp)]
  refine Finset.sum_congr rfl fun w _ => ?_
  simp [localizeMatrix_apply, equalOffPorts_succEmb]

/-- **The partial trace over the first slot of the equality test of the first two slots is the identity.** -/
theorem fusedHeadTrace_coordinateEquality :
    F.fusedHeadTrace (N + 2) (coordinateEqualityProjection (C := F.Pt) (K := ℂ) (0 : Fin ((N + 1) + 2)) 1) = 1 := by
  ext v v'
  simp only [fusedHeadTrace, of_apply, coordinateEqualityProjection, diagonal_apply, Matrix.one_apply]
  by_cases h : v = v'
  · subst h
    simp only [ite_true]
    rw [Finset.sum_eq_single (v 0) (fun b _ hb => by simp [hb]) (by simp)]
    simp
  · have h' : ∀ a : F.Pt, (Fin.cons a v : Fin ((N + 1) + 2) → F.Pt) ≠ Fin.cons a v' := fun a e =>
      h (Fin.cons_right_injective (α := fun _ : Fin ((N + 1) + 2) => F.Pt) a e)
    simp [h', h]

/-- **The partial trace over slot `0` of the pair test between slot `0` and slot `j + 1` is the identity.** -/
theorem fusedHeadTrace_fTest (j : Fin (N + 2)) : F.fusedHeadTrace (N + 2) (F.fTest (N + 1) 0 j.succ) = 1 := by
  have cons : PreservesConsecutivePorts (Fin.succEmb (N + 2)) := by intro i; simp
  have h0 : Perm.viaEmbeddingHom (Fin.succEmb (N + 2)) (Equiv.swap 0 j) (firstOfPair (N + 1)) = 0 := by
    change Perm.viaEmbedding (Equiv.swap 0 j) (Fin.succEmb (N + 2)) 0 = 0
    exact Perm.viaEmbedding_apply_of_notMem _ _ _ (by rintro ⟨i, hi⟩; exact Fin.succ_ne_zero i hi)
  have h1 : Perm.viaEmbeddingHom (Fin.succEmb (N + 2)) (Equiv.swap 0 j) (secondOfPair (N + 1)) = j.succ := by
    change Perm.viaEmbedding (Equiv.swap 0 j) (Fin.succEmb (N + 2)) ((Fin.succEmb (N + 2)) 0) = j.succ
    rw [Perm.viaEmbedding_apply]
    simp
  have cov := physicalCopyPairTest_covariant F.fR F.fR_square F.fR_braid F.fR_adjoint F.fR_fix
    (Perm.viaEmbeddingHom (Fin.succEmb (N + 2)) (Equiv.swap 0 j)) (firstOfPair (N + 1)) (secondOfPair (N + 1))
  rw [h0, h1, physicalCopyPairTest_first F.fR F.fR_square F.fR_braid F.fR_adjoint F.fR_fix,
    conjugateByPermutation, ← map_inv,
    physicalExchangeRepresentation_viaEmbedding F.fR F.fR_square F.fR_braid (Fin.succEmb (N + 2)) cons,
    physicalExchangeRepresentation_viaEmbedding F.fR F.fR_square F.fR_braid (Fin.succEmb (N + 2)) cons] at cov
  have e01 : coordinateEqualityProjection (C := F.Pt) (K := ℂ) (firstOfPair (N + 1)) (secondOfPair (N + 1)) =
      coordinateEqualityProjection (C := F.Pt) (K := ℂ) (0 : Fin ((N + 1) + 2)) 1 := rfl
  change F.fusedHeadTrace (N + 2) (physicalCopyPairTest F.fR F.fR_square F.fR_braid 0 j.succ) = 1
  rw [← cov, e01, F.fusedHeadTrace_mul_localize N, F.fusedHeadTrace_localize_mul N,
    F.fusedHeadTrace_coordinateEquality N, Matrix.mul_one, ← map_mul, mul_inv_cancel, map_one]

end Fused

/-! ### The partial trace over the first slot on the sector -/

section Sector

variable {n : ℕ} (sort : Fin ((n + 1) + 2) → σ)

/-- **The partial trace over slot `0`** of a matrix of the frame on `sort`. -/
def headTrace (M : Matrix (F.Tup sort) (F.Tup sort) ℂ) :
    Matrix (F.Tup (tailSort sort)) (F.Tup (tailSort sort)) ℂ :=
  Matrix.of fun ρ ρ' => ∑ a : F.X (sort 0), M (Fin.cons a ρ : F.Tup sort) (Fin.cons a ρ' : F.Tup sort)

/-- The head trace is additive on differences. -/
theorem headTrace_sub (A B : Matrix (F.Tup sort) (F.Tup sort) ℂ) :
    F.headTrace sort (A - B) = F.headTrace sort A - F.headTrace sort B := by
  ext ρ ρ'
  simp [headTrace, Finset.sum_sub_distrib]

/-- The head trace is additive over finite sums. -/
theorem headTrace_sum {ι : Type} (s : Finset ι) (A : ι → Matrix (F.Tup sort) (F.Tup sort) ℂ) :
    F.headTrace sort (∑ i ∈ s, A i) = ∑ i ∈ s, F.headTrace sort (A i) := by
  ext ρ ρ'
  simp only [headTrace, of_apply, Matrix.sum_apply]
  exact Finset.sum_comm

/-- The head trace of the identity is the size of the first slot times the identity. -/
theorem headTrace_one :
    F.headTrace sort 1 = (Fintype.card (F.X (sort 0)) : ℂ) • (1 : Matrix (F.Tup (tailSort sort)) _ ℂ) := by
  ext ρ ρ'
  simp only [headTrace, of_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul]
  by_cases h : ρ = ρ'
  · subst h; simp
  · have h' : ∀ a : F.X (sort 0), (Fin.cons a ρ : F.Tup sort) ≠ Fin.cons a ρ' := fun a e =>
      h (Fin.cons_right_injective (α := fun i => F.X (sort i)) a e)
    simp [h', h]

/-- **An operator on the other slots passes the partial trace over slot `0`.** -/
theorem headTrace_headKron_mul (A : Matrix (F.Tup (tailSort sort)) (F.Tup (tailSort sort)) ℂ)
    (B : Matrix (F.Tup sort) (F.Tup sort) ℂ) :
    F.headTrace sort (F.headKron sort A * B) = A * F.headTrace sort B := by
  ext ρ ρ'
  simp only [headTrace, headKron, of_apply, Matrix.mul_apply]
  have hy : ∀ a : F.X (sort 0), ∑ y : F.Tup sort, (if (Fin.cons a ρ : F.Tup sort) 0 = y 0 then
      A (Fin.tail (Fin.cons a ρ : F.Tup sort)) (Fin.tail y) else 0) * B y (Fin.cons a ρ' : F.Tup sort) =
      ∑ σ', A ρ σ' * B (Fin.cons a σ' : F.Tup sort) (Fin.cons a ρ' : F.Tup sort) := by
    intro a
    rw [← (Fin.consEquiv fun i : Fin ((n + 1) + 2) => F.X (sort i)).sum_comp, Fintype.sum_prod_type,
      Finset.sum_eq_single a]
    · refine Finset.sum_congr rfl fun x _ => ?_
      change (if (Fin.cons a ρ : F.Tup sort) 0 = (Fin.cons a x : F.Tup sort) 0 then
        A (Fin.tail (Fin.cons a ρ : F.Tup sort)) (Fin.tail (Fin.cons a x : F.Tup sort)) else 0) *
        B (Fin.cons a x : F.Tup sort) (Fin.cons a ρ' : F.Tup sort) = _
      simp
    · intro b _ hb
      refine Finset.sum_eq_zero fun σ' _ => ?_
      change (if (Fin.cons a ρ : F.Tup sort) 0 = (Fin.cons b σ' : F.Tup sort) 0 then _ else 0) * _ = 0
      simp [Ne.symm hb]
    · simp
  rw [Finset.sum_congr rfl fun a _ => hy a, Finset.sum_comm]
  exact Finset.sum_congr rfl fun σ' _ => (Finset.mul_sum _ _ _).symm

/-- The head trace is homogeneous. -/
theorem headTrace_smul (c : ℂ) (A : Matrix (F.Tup sort) (F.Tup sort) ℂ) :
    F.headTrace sort (c • A) = c • F.headTrace sort A := by
  ext ρ ρ'
  simp [headTrace, Finset.mul_sum]

/-- The head trace of zero is zero. -/
theorem headTrace_zero : F.headTrace sort 0 = 0 := by
  ext ρ ρ'
  simp [headTrace]

/-- The sector embedding of a cons tuple is the cons of the first point, tagged with its sort, onto
    the sector embedding of the tail. -/
theorem sectorEmb_fin_cons (a : F.X (sort 0)) (ρ : F.Tup (tailSort sort)) :
    F.sectorEmb sort (Fin.cons a ρ : F.Tup sort) = Fin.cons ⟨sort 0, a⟩ (F.sectorEmb (tailSort sort) ρ) :=
  funext fun i => Fin.cases rfl (fun _ => rfl) i

/-- A pair test between slot `0` and slot `j` vanishes on a column whose points at the two slots have different
sorts. -/
theorem fTest_apply_eq_zero {m : ℕ} (j : Fin (m + 2)) (r z : Fin (m + 2) → F.Pt) (hz : (z 0).1 ≠ (z j).1) :
    F.fTest m 0 j r z = 0 := by
  have e := congrFun (congrFun (F.fTest_mul_sortsDiffer m 0 j) r) z
  rw [mul_diagonal] at e
  simpa [hz] using e

/-- **The partial trace over slot `0` of the pair test between slot `0` and slot `j + 1` on the sector** is the
identity when the two slots have the same sort, and zero otherwise. -/
theorem headTrace_headTest (j : Fin (n + 2)) :
    F.headTrace sort (F.headTest sort j) = if sort j.succ = sort 0 then 1 else 0 := by
  by_cases hs : sort j.succ = sort 0
  · simp only [hs, ite_true]
    ext ρ ρ'
    have key := congrFun (congrFun (F.fusedHeadTrace_fTest n j) (F.sectorEmb (tailSort sort) ρ))
      (F.sectorEmb (tailSort sort) ρ')
    simp only [fusedHeadTrace, of_apply, Fintype.sum_sigma] at key
    rw [Finset.sum_eq_single (sort 0) (fun s _ hs0 => Finset.sum_eq_zero fun x _ =>
      F.fTest_apply_eq_zero j.succ _ _ (by
        change s ≠ (F.sectorEmb (tailSort sort) ρ' j).1
        change s ≠ sort j.succ
        rw [hs]; exact hs0)) (by simp)] at key
    simp only [headTrace, of_apply, headTest, SymPlGH.Evaluation.Odd.Fine.sectorMat_conj_apply, sectorEmb_fin_cons]
    rw [key, Matrix.one_apply, Matrix.one_apply]
    simp only [(F.sectorEmb_injective (tailSort sort)).eq_iff]
  · simp only [hs, ite_false]
    have hΛJ : F.sortProjection sort * F.sectorMat sort = F.sectorMat sort := by
      rw [← F.sectorMat_range sort, Matrix.mul_assoc, F.sectorMat_iso sort, Matrix.mul_one]
    have hz : F.headTest sort j = 0 := by
      change (F.sectorMat sort)ᴴ * F.fTest (n + 1) 0 j.succ * F.sectorMat sort = 0
      rw [← hΛJ, ← Matrix.mul_assoc, Matrix.mul_assoc _ (F.fTest (n + 1) 0 j.succ),
        F.fTest_sortProjection_eq_zero (n + 1) sort (i := 0) (j := j.succ) (Ne.symm hs), Matrix.mul_zero,
        Matrix.zero_mul]
    rw [hz, headTrace_zero]

/-- **The partial trace over slot `0` of the regular projection** Section 13: `(|X (sort 0)| − m) Q`, `Q` the
regular projection of the other slots and `m` the number of the other slots of the sort of slot `0`. -/
theorem headTrace_regularProjectionOn :
    F.headTrace sort (F.regularProjectionOn sort) =
      ((Fintype.card (F.X (sort 0)) : ℂ) - (headCount sort : ℂ)) • F.regularProjectionOn (tailSort sort) := by
  rw [F.regularProjectionOn_succ sort, headTrace_headKron_mul, headTrace_sub, headTrace_one, headTrace_sum]
  simp only [headTrace_headTest]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℂ, ← sub_smul,
    Matrix.mul_smul, Matrix.mul_one]

end Sector

end SymPlGH.Evaluation.Frames.CodeFamily

namespace SymPlGH.Evaluation.Odd.Fine

open Matrix SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
open scoped Kronecker

variable {σ : Type} [Fintype σ] [DecidableEq σ] (F : CodeFamily σ)

/-- **The partial trace over the slots before the last two** of a matrix of the frame. -/
def frontTrace : ∀ {n : ℕ} (sort : Fin (n + 2) → σ), Matrix (F.Tup sort) (F.Tup sort) ℂ →
    Matrix (F.Tup (lastTwo sort)) (F.Tup (lastTwo sort)) ℂ
  | 0, _, M => M
  | _ + 1, sort, M => frontTrace (slotTail sort) (F.headTrace sort M)

/-- The front trace is homogeneous. -/
theorem frontTrace_smul : ∀ {n : ℕ} (sort : Fin (n + 2) → σ) (c : ℂ) (M : Matrix (F.Tup sort) (F.Tup sort) ℂ),
    frontTrace F sort (c • M) = c • frontTrace F sort M
  | 0, _, _, _ => rfl
  | _ + 1, sort, c, M => by
    change frontTrace F (slotTail sort) (F.headTrace sort (c • M)) = c • frontTrace F (slotTail sort) _
    rw [headTrace_smul, frontTrace_smul]

/-- **The partial trace over the slots before the last two of the regular projection** is a multiple of the regular
projection of the last two slots. -/
theorem frontTrace_regularProjectionOn : ∀ {n : ℕ} (sort : Fin (n + 2) → σ),
    ∃ c : ℂ, frontTrace F sort (F.regularProjectionOn sort) = c • F.regularProjectionOn (lastTwo sort)
  | 0, _ => ⟨1, (one_smul ℂ _).symm⟩
  | _ + 1, sort => by
    obtain ⟨c, hc⟩ := frontTrace_regularProjectionOn (slotTail sort)
    refine ⟨((Fintype.card (F.X (sort 0)) : ℂ) - (headCount sort : ℂ)) * c, ?_⟩
    change frontTrace F (slotTail sort) (F.headTrace sort (F.regularProjectionOn sort)) = _
    rw [headTrace_regularProjectionOn, frontTrace_smul, hc, smul_smul]
    rfl

variable {F}

/-- **The trace of a matrix opened by the first slot, cut by a matrix of the frame**: the cut by its partial trace
over the first slot. -/
theorem trace_kron_mul_of_firstOpened {n : ℕ} {sort : Fin ((n + 1) + 2) → σ} {Y : Type} [Fintype Y]
    [DecidableEq Y] (A : Matrix (F.Tup sort) (F.Tup sort) ℂ) {M : Matrix (F.Tup sort × Y) (F.Tup sort × Y) ℂ}
    {g : Matrix (F.Tup (slotTail sort) × Y) (F.Tup (slotTail sort) × Y) ℂ} (h : FirstOpened sort M g) :
    ((A ⊗ₖ (1 : Matrix Y Y ℂ)) * M).trace = ((F.headTrace sort A ⊗ₖ (1 : Matrix Y Y ℂ)) * g).trace := by
  have e : ∀ {T : Type} [Fintype T] [DecidableEq T] (B : Matrix T T ℂ) (N : Matrix (T × Y) (T × Y) ℂ),
      ((B ⊗ₖ (1 : Matrix Y Y ℂ)) * N).trace = ∑ τ, ∑ y, ∑ τ', B τ τ' * N (τ', y) (τ, y) := by
    intro T _ _ B N
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply,
      Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  have hc : ∀ g : F.Tup sort → ℂ, ∑ τ, g τ = ∑ x : F.X (sort 0), ∑ ρ : F.Tup (slotTail sort),
      g (Fin.cons x ρ : F.Tup sort) := fun g => by
    rw [← (Fin.consEquiv fun i : Fin ((n + 1) + 2) => F.X (sort i)).sum_comp, Fintype.sum_prod_type]
    rfl
  rw [e, e]
  rw [hc]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ρ _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp only [headTrace, of_apply, Finset.sum_mul]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [hc]
  rw [Finset.sum_eq_single x (fun x' _ hx' => Finset.sum_eq_zero fun ρ' _ => by
    rw [h x' ρ' y x ρ y]; simp [hx']) (by simp)]
  refine Finset.sum_congr rfl fun ρ' _ => ?_
  rw [h x ρ' y x ρ y]; simp

/-- **The trace of a matrix opened by the slots before the last two, cut by a matrix of the frame**: the cut by its
partial trace over the slots before the last two. -/
theorem trace_kron_mul_of_pairOpened {Y : Type} [Fintype Y] [DecidableEq Y] : ∀ {n : ℕ}
    {sort : Fin (n + 2) → σ} (A : Matrix (F.Tup sort) (F.Tup sort) ℂ)
    {M : Matrix (F.Tup sort × Y) (F.Tup sort × Y) ℂ} {f : Matrix (F.Tup (lastTwo sort) × Y)
      (F.Tup (lastTwo sort) × Y) ℂ}, PairOpened sort M f →
    ((A ⊗ₖ (1 : Matrix Y Y ℂ)) * M).trace = ((frontTrace F sort A ⊗ₖ (1 : Matrix Y Y ℂ)) * f).trace
  | 0, _, A, M, f, h => by
    change M = f at h
    subst h
    rfl
  | _ + 1, _, A, _, _, ⟨_, hM, hM'⟩ =>
    (trace_kron_mul_of_firstOpened A hM).trans (trace_kron_mul_of_pairOpened _ hM')

/-- **The regular projection cuts the traces of the matrices opened by the slots before the last two uniformly**
Section 13, Lemma 15.17: for two last slots of different sorts there is one constant `c` with
`tr ((Q ⊗ 1) M) = c · tr f` for every `M` opened from `f`, and `c · |T| = tr Q`, `T` the tuples of the last two
slots. -/
theorem trace_regular_pairOpened {n : ℕ} (sort : Fin (n + 2) → σ) (hs : lastTwo sort 0 ≠ lastTwo sort 1) :
    ∃ c : ℂ, (∀ {Y : Type} [Fintype Y] [DecidableEq Y] {M : Matrix (F.Tup sort × Y) (F.Tup sort × Y) ℂ}
      {f : Matrix (F.Tup (lastTwo sort) × Y) (F.Tup (lastTwo sort) × Y) ℂ}, PairOpened sort M f →
        ((F.regularProjectionOn sort ⊗ₖ (1 : Matrix Y Y ℂ)) * M).trace = c * f.trace) ∧
      c * (Fintype.card (F.Tup (lastTwo sort)) : ℂ) = (F.regularProjectionOn sort).trace := by
  obtain ⟨c, hc⟩ := frontTrace_regularProjectionOn F sort
  have h2 : F.regularProjectionOn (lastTwo sort) = 1 := regularProjectionOn_two (F := F) (lastTwo sort) hs
  have hall : ∀ {Y : Type} [Fintype Y] [DecidableEq Y] {M : Matrix (F.Tup sort × Y) (F.Tup sort × Y) ℂ}
      {f : Matrix (F.Tup (lastTwo sort) × Y) (F.Tup (lastTwo sort) × Y) ℂ}, PairOpened sort M f →
        ((F.regularProjectionOn sort ⊗ₖ (1 : Matrix Y Y ℂ)) * M).trace = c * f.trace := by
    intro Y _ _ M f h
    rw [trace_kron_mul_of_pairOpened _ h, hc, h2, Matrix.smul_kronecker, one_kronecker_one, Matrix.smul_mul,
      Matrix.one_mul, Matrix.trace_smul, smul_eq_mul]
  refine ⟨c, hall, ?_⟩
  have h1 := hall (Y := Unit) (pairOpened_one sort)
  rw [Matrix.mul_one, Matrix.trace_one, Matrix.trace_kronecker, Matrix.trace_one, Fintype.card_prod,
    Fintype.card_unit, mul_one] at h1
  simpa using h1.symm

end SymPlGH.Evaluation.Odd.Fine
