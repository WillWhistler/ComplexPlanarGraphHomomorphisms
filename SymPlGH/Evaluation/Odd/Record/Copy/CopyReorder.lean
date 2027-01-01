module

public import SymPlGH.Evaluation.Odd.Record.TypedAlphabet
public import SymPlGH.Evaluation.Frames.SlotResolutionPassage
public import SymPlGH.Evaluation.Frames.SlotImageLiteral
public import SymPlGH.Evaluation.Frames.SlotImages
public import SymPlGH.Evaluation.Frames.CodeRelabel

/-!
# The copy reorders of the labelled frame

Section 13, read in the labelled frame of Section 14 (the global
coordinates of Section 14): a permutation `u` of the labels moves the content of the copy `D_v` of the class code
to the copy `D_(u v)`, slot by slot, through the coherent exchange of the frame. This is the twist `A_u` of the
letters in global coordinates: the letter at the lift `l` passes the frame by the untyped cable conjugated by `A_l`.

* `exchange_relabel`, `cableRelabel`: a relabelling of the points that fixes a crossing fixes its coherent
  exchanges; the relabelling of the points of a cable as a matrix.
* `FixesFusedCross`, `cableRelabel_fρ`, `cableRelabel_fQ`, `fusedMul_cableRelabel`, `cableRelabel_sortProjection`,
  `cableRelabel_slotVector`, `fusedCable_relabel`: a relabelling of the points of the fused code that fixes the
  fused crossing commutes with the exchanges, the regular projection and the frame product, moves the sort
  projections and the slot vectors with the points, and conjugates the cable of a carrier to the cable of the
  relabelled carrier.
* `relabelPt`, `relabelPt_fixesFusedCross`, `fusedPass_globalCarrier`: the relabelling of the points of the local
  family by a permutation of the labels fixes the fused crossing; the carrier at the lift `l` is the untyped carrier
  read on the points relabelled by `l`.
* `copySlotPerm`, `sort_copySlotPerm`, `copySlotPerm_mul`, `copySlotConj`: the copy permutation of the slots of a
  frame with as many slots on every copy (`slotCount_relabel_of_full`), and the slot permutations conjugated by it.
* `copyMove`, `copyReorder`: the move of the copies on the fused frame and its reading on the sector of the frame,
  `Â_u`. Laws: `copyReorder_one`, `copyReorder_mul`, `copyReorder_conjTranspose`, `copyReorder_unitary`,
  `copyReorder_frameMul`, `copyReorder_frameUnit`, `copyReorder_regular`, `copyReorder_slotExchange`
  (`Â_u S_g = S_(u g u⁻¹) Â_u`), `framePassage_globalCarrier` (the passage of the letter at the lift `l` is the
  untyped passage conjugated by `Â_l`) and `copyReorder_slotImageOn` (the image of a point at a slot goes to the
  image of the relabelled point at the moved slot).
* `copyReorderComp`: the copy reorder `A_u = ιᴴ Â_u ι` of the regular range, with the same laws on the compressed
  product, unit, slot action and passages (`copyReorderComp_mul`, `copyReorderComp_unitary`,
  `copyReorderComp_compMul`, `copyReorderComp_compUnit`, `copyReorderComp_slotAction`, `compPass_globalCarrier`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Opened Equiv Finset
open scoped Matrix Kronecker

/-! ## Relabelling the points of a cable -/

section CableRelabel

variable {C : Type*} [Fintype C] [DecidableEq C] (e : C ≃ C)

/-- **A relabelling of the points that fixes a crossing fixes its coherent exchanges** (Section 13: a code is
determined by its self-passage; nothing depends on the names of the points). -/
theorem exchange_relabel {k : ℕ} (R : Matrix (Fin 2 → C) (Fin 2 → C) ℂ) (square : R * R = 1)
    (braid : SatisfiesAdjacentBraid R) (hR : ∀ x y, R (fun i => e (x i)) (fun i => e (y i)) = R x y)
    (π : Perm (Fin (k + 1))) (x y : Fin (k + 1) → C) :
    physicalExchangeRepresentation R square braid π (fun i => e (x i)) (fun i => e (y i)) =
      physicalExchangeRepresentation R square braid π x y := by
  set W : (Fin (k + 1) → C) ≃ (Fin (k + 1) → C) := Equiv.arrowCongr (Equiv.refl _) e with hW
  let ρ := physicalExchangeRepresentation (n := k) R square braid
  let ρ' : Perm (Fin (k + 1)) →* Matrix (Fin (k + 1) → C) (Fin (k + 1) → C) ℂ :=
    { toFun := fun τ => (ρ τ).submatrix W W
      map_one' := by simp only [map_one]; exact Matrix.submatrix_one_equiv W
      map_mul' := fun a b => by simp only [map_mul]; exact (Matrix.submatrix_mul_equiv _ _ _ W _).symm }
  have h2 : R.submatrix (Equiv.arrowCongr (Equiv.refl (Fin 2)) e) (Equiv.arrowCongr (Equiv.refl (Fin 2)) e) = R := by
    ext x y
    exact hR x y
  have agree : ∀ i, ρ' (adjacentSwap i) = ρ (adjacentSwap i) := by
    intro i
    change (ρ (adjacentSwap i)).submatrix W W = ρ (adjacentSwap i)
    simp only [ρ, physicalExchangeRepresentation_swap, placedExchange]
    have h := localizeMatrix_relabel (e := e.symm) (adjacentWirePorts i) R
    simp only [Equiv.symm_symm, h2] at h
    exact h.symm
  have h := congrArg (fun f : Perm (Fin (k + 1)) →* Matrix (Fin (k + 1) → C) (Fin (k + 1) → C) ℂ => f π x y)
    (adjacentExchangeRepresentation_unique agree)
  exact h

/-- **The relabelling of the points of a cable**: the basis cable `w` goes to `e ∘ w`. -/
def cableRelabel (N : ℕ) : Matrix (Fin N → C) (Fin N → C) ℂ :=
  Matrix.of fun v w => if v = fun i => e (w i) then 1 else 0

variable {N : ℕ}

/-- Entrywise formula for the cable relabelling followed by `M`. -/
theorem cableRelabel_mul_apply {β : Type*} (M : Matrix (Fin N → C) β ℂ) (v : Fin N → C) (y : β) :
    (cableRelabel e N * M) v y = M (fun i => e.symm (v i)) y := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (fun i => e.symm (v i))]
  · simp [cableRelabel]
  · intro w _ hw
    simp only [cableRelabel, of_apply]
    split_ifs with h
    · exfalso
      apply hw
      funext i
      rw [h]
      simp
    · rw [zero_mul]
  · simp

/-- Entrywise formula for `M` followed by the cable relabelling. -/
theorem mul_cableRelabel_apply {α : Type*} (M : Matrix α (Fin N → C) ℂ) (x : α) (w : Fin N → C) :
    (M * cableRelabel e N) x w = M x (fun i => e (w i)) := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (fun i => e (w i))]
  · simp [cableRelabel]
  · intro v _ hv
    simp [cableRelabel, hv]
  · simp

/-- **A matrix that does not see the names of the points commutes with their relabelling.** -/
theorem cableRelabel_comm (M : Matrix (Fin N → C) (Fin N → C) ℂ)
    (hM : ∀ x y, M (fun i => e (x i)) (fun i => e (y i)) = M x y) :
    cableRelabel e N * M = M * cableRelabel e N := by
  ext v w
  rw [cableRelabel_mul_apply, mul_cableRelabel_apply, ← hM]
  simp

omit [Fintype C] in
/-- The relabelling by the identity is the identity. -/
theorem cableRelabel_refl : cableRelabel (Equiv.refl C) N = 1 := by
  ext v w
  simp only [cableRelabel, of_apply, Equiv.refl_apply, Matrix.one_apply]
  rfl

/-- Relabellings compose. -/
theorem cableRelabel_mul (e' : C ≃ C) : cableRelabel e N * cableRelabel e' N = cableRelabel (e'.trans e) N := by
  ext v w
  rw [mul_cableRelabel_apply]
  simp only [cableRelabel, of_apply, Equiv.trans_apply]
  exact if_congr Iff.rfl rfl rfl

omit [Fintype C] in
/-- The adjoint of the relabelling by `e` is the relabelling by `e.symm`. -/
theorem cableRelabel_conjTranspose : (cableRelabel e N)ᴴ = cableRelabel e.symm N := by
  ext v w
  simp only [cableRelabel, conjTranspose_apply, of_apply, apply_ite star, star_one, star_zero]
  congr 1
  apply propext
  constructor
  · rintro rfl
    funext i
    simp
  · rintro rfl
    funext i
    simp

/-- The relabelling fixes the all-ones vector. -/
theorem cableRelabel_mulVec_one : cableRelabel e N *ᵥ (fun _ => (1 : ℂ)) = fun _ => 1 := by
  funext v
  have h := cableRelabel_mul_apply e (N := N) (Matrix.of fun (_ : Fin N → C) (_ : Unit) => (1 : ℂ)) v ()
  simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply] using h

/-- The relabelling moves the literal slot vector with its point. -/
theorem cableRelabel_slotVector (j : Fin N) (c : C) :
    cableRelabel e N * (Matrix.of fun (v : Fin N → C) (_ : Unit) => if v j = c then (1 : ℂ) else 0) =
      Matrix.of fun (v : Fin N → C) (_ : Unit) => if v j = e c then (1 : ℂ) else 0 := by
  ext v u
  rw [cableRelabel_mul_apply]
  simp only [of_apply]
  congr 1
  apply propext
  constructor
  · intro h
    rw [← h]
    simp
  · intro h
    rw [h]
    simp

/-- The relabelling commutes with the coordinate equality projections. -/
theorem cableRelabel_coordinateEquality (a b : Fin N) :
    cableRelabel e N * coordinateEqualityProjection (C := C) (K := ℂ) a b =
      coordinateEqualityProjection (C := C) (K := ℂ) a b * cableRelabel e N := by
  refine cableRelabel_comm e _ fun x y => ?_
  simp only [coordinateEqualityProjection, diagonal_apply]
  by_cases h : x = y
  · subst h
    simp [e.injective.eq_iff]
  · have h' : (fun i => e (x i)) ≠ fun i => e (y i) := by
      intro h'
      apply h
      funext i
      exact e.injective (congrFun h' i)
    simp [h, h']

/-- Entrywise formula for `1 ⊗` relabelling followed by `M`. -/
theorem one_kron_cableRelabel_mul_apply {Y β : Type*} [Fintype Y] [DecidableEq Y]
    (M : Matrix (Y × (Fin N → C)) β ℂ) (y : Y) (v : Fin N → C) (b : β) :
    (((1 : Matrix Y Y ℂ) ⊗ₖ cableRelabel e N) * M) (y, v) b = M (y, fun i => e.symm (v i)) b := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single y, Finset.sum_eq_single (fun i => e.symm (v i))]
  · simp [cableRelabel]
  · intro w _ hw
    simp only [kronecker_apply, cableRelabel, of_apply, Matrix.one_apply_eq, one_mul]
    split_ifs with h
    · exfalso
      apply hw
      funext i
      rw [h]
      simp
    · rw [zero_mul]
  · simp
  · intro y' _ hy'
    refine Finset.sum_eq_zero fun w _ => ?_
    simp [Ne.symm hy']
  · simp

/-- Entrywise formula for `M` followed by relabelling `⊗ 1`. -/
theorem mul_cableRelabel_kron_one_apply {Y α : Type*} [Fintype Y] [DecidableEq Y]
    (M : Matrix α ((Fin N → C) × Y) ℂ) (a : α) (w : Fin N → C) (z : Y) :
    (M * (cableRelabel e N ⊗ₖ (1 : Matrix Y Y ℂ))) a (w, z) = M a ((fun i => e (w i)), z) := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single (fun i => e (w i)), Finset.sum_eq_single z]
  · simp [cableRelabel]
  · intro z' _ hz'
    simp [hz']
  · simp
  · intro v _ hv
    refine Finset.sum_eq_zero fun z' _ => ?_
    simp [cableRelabel, hv]
  · simp

end CableRelabel

/-! ## Relabelling the points of the fused code -/

section FusedRelabel

variable {σ : Type} [Fintype σ] [DecidableEq σ] (F : CodeFamily σ)

/-- **A relabelling of the points of the fused code fixes the fused crossing.** -/
def FixesFusedCross (e : F.Pt ≃ F.Pt) : Prop :=
  ∀ a b c d : F.Pt, F.fusedCross (e a, e b) (e c, e d) = F.fusedCross (a, b) (c, d)

variable {F} {e : F.Pt ≃ F.Pt}

/-- The fused relation is invariant under a relabelling fixing the fused crossing. -/
theorem fR_relabel (he : FixesFusedCross F e) (x y : Fin 2 → F.Pt) :
    F.fR (fun i => e (x i)) (fun i => e (y i)) = F.fR x y :=
  he (x 0) (x 1) (y 0) (y 1)

/-- The fused permutation action is invariant under a relabelling fixing the fused crossing. -/
theorem fρ_relabel (he : FixesFusedCross F e) {n : ℕ} (π : Perm (Fin (n + 2))) (x y : Fin (n + 2) → F.Pt) :
    F.fρ n π (fun i => e (x i)) (fun i => e (y i)) = F.fρ n π x y :=
  exchange_relabel e F.fR F.fR_square F.fR_braid (fR_relabel he) π x y

/-- **The relabelling commutes with the coherent exchanges.** -/
theorem cableRelabel_fρ (he : FixesFusedCross F e) {n : ℕ} (π : Perm (Fin (n + 2))) :
    cableRelabel e (n + 2) * F.fρ n π = F.fρ n π * cableRelabel e (n + 2) :=
  cableRelabel_comm e _ (fρ_relabel he π)

/-- The relabelling commutes with the fused tests. -/
theorem cableRelabel_fTest (he : FixesFusedCross F e) {n : ℕ} (i j : Fin (n + 2)) :
    cableRelabel e (n + 2) * F.fTest n i j = F.fTest n i j * cableRelabel e (n + 2) := by
  by_cases h : i = j
  · subst h
    rw [CodeFamily.fTest, physicalCopyPairTest_same, Matrix.one_mul, Matrix.mul_one]
  · obtain ⟨τ, hτ⟩ := F.fTest_eq_conj n h
    rw [hτ]
    calc cableRelabel e (n + 2) * (F.fρ n τ * coordinateEqualityProjection (C := F.Pt) (K := ℂ) 0 1 * F.fρ n τ⁻¹)
        = F.fρ n τ * (cableRelabel e (n + 2) * coordinateEqualityProjection (C := F.Pt) (K := ℂ) 0 1) *
            F.fρ n τ⁻¹ := by
          rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, cableRelabel_fρ he τ]
          simp only [Matrix.mul_assoc]
      _ = F.fρ n τ * coordinateEqualityProjection (C := F.Pt) (K := ℂ) 0 1 *
            (cableRelabel e (n + 2) * F.fρ n τ⁻¹) := by
          rw [cableRelabel_coordinateEquality]
          simp only [Matrix.mul_assoc]
      _ = _ := by
          rw [cableRelabel_fρ he τ⁻¹]
          simp only [Matrix.mul_assoc]

/-- **The relabelling commutes with the regular projection of the fused code.** -/
theorem cableRelabel_fQ (he : FixesFusedCross F e) {n : ℕ} :
    cableRelabel e (n + 2) * F.fQ n = F.fQ n * cableRelabel e (n + 2) := by
  let A := physicalEqualityAlgebra (n := n) F.fR F.fR_square F.fR_braid
  have le : A ≤ Subalgebra.centralizer ℂ {cableRelabel e (n + 2)} := by
    apply Algebra.adjoin_le
    rintro _ ⟨⟨i, j⟩, rfl⟩
    rw [SetLike.mem_coe, Subalgebra.mem_centralizer_iff]
    intro g hg
    rw [Set.mem_singleton_iff] at hg
    subst hg
    exact cableRelabel_fTest he i j
  have mem := le (physicalDistinctTupleProjection (n := n) F.fR F.fR_square F.fR_braid
    F.fR_adjoint F.fR_fix F.fR_natural).property
  rw [Subalgebra.mem_centralizer_iff] at mem
  exact mem _ rfl

omit [Fintype σ] [DecidableEq σ] in
/-- A product of renumbered matrices is the renumbered product. -/
theorem prod_ofFn_submatrix_equiv {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (f : α ≃ β) : ∀ {k : ℕ} (M : Fin k → Matrix β β ℂ),
      (List.ofFn fun i => (M i).submatrix f f).prod = ((List.ofFn M).prod).submatrix f f
  | 0, _ => by simp [Matrix.submatrix_one_equiv]
  | k + 1, M => by
    rw [List.ofFn_succ, List.ofFn_succ, List.prod_cons, List.prod_cons,
      prod_ofFn_submatrix_equiv f (fun i => M i.succ), Matrix.submatrix_mul_equiv]

omit [Fintype σ] [DecidableEq σ] in
/-- `prod_ofFn_submatrix_equiv` for a renumbering of one index type. -/
theorem prod_ofFn_submatrix {α : Type*} [Fintype α] [DecidableEq α] (f : α ≃ α) :
    ∀ {k : ℕ} (M : Fin k → Matrix α α ℂ),
      (List.ofFn fun i => (M i).submatrix f f).prod = ((List.ofFn M).prod).submatrix f f :=
  fun M => prod_ofFn_submatrix_equiv f M

/-- The cable blocks of the fused crossing are invariant under a relabelling fixing the fused
    crossing. -/
theorem cableBlocks_fusedCross_relabel (he : FixesFusedCross F e) {k : ℕ} (a c : Fin k → F.Pt) (u w : F.Pt) :
    cableBlocks (fun _ : Fin k => F.fusedCross) (fun i => e (a i)) (fun i => e (c i)) (e u) (e w) =
      cableBlocks (fun _ : Fin k => F.fusedCross) a c u w := by
  have hb : ∀ i, passageBlock F.fusedCross (e (a i)) (e (c i)) =
      (passageBlock F.fusedCross (a i) (c i)).submatrix e.symm e.symm := by
    intro i
    ext u' w'
    simp only [passageBlock, submatrix_apply]
    have h := he (e.symm u') (a i) (c i) (e.symm w')
    simp only [Equiv.apply_symm_apply] at h
    exact h
  unfold cableBlocks
  simp only [hb]
  rw [prod_ofFn_submatrix e.symm (fun i => passageBlock F.fusedCross (a i) (c i))]
  simp

/-- **The frame product of the fused code does not see the names of the points.** -/
theorem fusedMul_relabel (he : FixesFusedCross F e) : ∀ {N : ℕ} (z x y : Fin N → F.Pt),
    F.fusedMul N (fun i => e (z i)) ((fun i => e (x i)), (fun i => e (y i))) = F.fusedMul N z (x, y)
  | 0, _, _, _ => rfl
  | N + 1, z, x, y => by
    rw [F.fusedMul_succ, F.fusedMul_succ]
    by_cases h : x 0 = z 0
    · have h' : e (x 0) = e (z 0) := by rw [h]
      rw [ite_eq_left_of_eq_true _ _ (eq_true h'), ite_eq_left_of_eq_true _ _ (eq_true h)]
      refine (Fintype.sum_equiv (Equiv.arrowCongr (Equiv.refl _) e) _ _ fun a => ?_).symm
      change cableBlocks (fun _ : Fin N => F.fusedCross) a (Fin.tail x) (z 0) (y 0) *
          F.fusedMul N (Fin.tail z) (a, Fin.tail y) =
        cableBlocks (fun _ : Fin N => F.fusedCross) (fun i => e (a i)) (fun i => e (Fin.tail x i)) (e (z 0))
            (e (y 0)) *
          F.fusedMul N (fun i => e (Fin.tail z i)) ((fun i => e (a i)), (fun i => e (Fin.tail y i)))
      rw [cableBlocks_fusedCross_relabel he, fusedMul_relabel he]
    · have h' : ¬ e (x 0) = e (z 0) := fun h' => h (e.injective h')
      rw [ite_eq_right_of_eq_false _ _ (eq_false h'), ite_eq_right_of_eq_false _ _ (eq_false h)]

/-- **The relabelling is an automorphism of the frame product of the fused code.** -/
theorem fusedMul_cableRelabel (he : FixesFusedCross F e) {N : ℕ} :
    F.fusedMul N * (cableRelabel e N ⊗ₖ cableRelabel e N) = cableRelabel e N * F.fusedMul N := by
  ext z ⟨x, y⟩
  rw [cableRelabel_mul_apply, Matrix.mul_apply, Finset.sum_eq_single ((fun i => e (x i)), (fun i => e (y i)))]
  · simp only [kronecker_apply, cableRelabel, of_apply, ite_true, mul_one]
    rw [← fusedMul_relabel he (fun i => e.symm (z i)) x y]
    simp
  · rintro ⟨p, q⟩ _ hpq
    simp only [kronecker_apply, cableRelabel, of_apply]
    split_ifs with h1 h2
    · exact absurd (Prod.ext h1 h2) hpq
    · simp
    · simp
    · simp
  · simp

/-- **The relabelling moves the sort projections with the sorts of the points.** -/
theorem cableRelabel_sortProjection {N : ℕ} (τ : σ → σ) (hτ : Function.Injective τ)
    (hsort : ∀ p, (e p).1 = τ p.1) (w : Fin N → σ) :
    cableRelabel e N * F.sortProjection w = F.sortProjection (fun i => τ (w i)) * cableRelabel e N := by
  ext v y
  rw [cableRelabel_mul_apply]
  simp only [CodeFamily.sortProjection, diagonal_mul, diagonal_apply, cableRelabel, of_apply]
  by_cases hv : v = fun i => e (y i)
  · subst hv
    simp [hsort, hτ.eq_iff]
  · have hv' : (fun i => e.symm (v i)) ≠ y := by
      rintro rfl
      apply hv
      funext i
      simp
    simp [hv, hv']

/-- **The relabelling conjugates the cable of a carrier to the cable of the relabelled carrier.** -/
theorem fusedCable_relabel {Y : Type} [Fintype Y] [DecidableEq Y] (P P' : F.Carrier Y)
    (hP : ∀ (y : Y) (a b : F.Pt) (z : Y), F.fusedPass P' (y, a) (b, z) = F.fusedPass P (y, e a) (e b, z))
    {n : ℕ} :
    F.fusedCable P' n = ((1 : Matrix Y Y ℂ) ⊗ₖ cableRelabel e (n + 2))ᴴ * F.fusedCable P n *
      (cableRelabel e (n + 2) ⊗ₖ (1 : Matrix Y Y ℂ)) := by
  rw [conjTranspose_kronecker, conjTranspose_one, cableRelabel_conjTranspose]
  ext ⟨y, v⟩ ⟨w, z⟩
  rw [mul_cableRelabel_kron_one_apply, one_kron_cableRelabel_mul_apply]
  simp only [Equiv.symm_symm]
  rw [F.fusedCable_apply, F.fusedCable_apply]
  have hb : ∀ i, passageBlock (F.fusedPass P') (v i) (w i) = passageBlock (F.fusedPass P) (e (v i)) (e (w i)) :=
    fun i => by
      ext y' z'
      exact hP y' (v i) (w i) z'
  simp only [cableBlocks, hb]

end FusedRelabel

/-! ## The relabelling of the points of the local family -/

section LocalRelabel

variable {R : Type} [Fintype R] [DecidableEq R] (F₀ : CodeFamily EntranceCode)

/-- The relabelling of the local codes as a permutation. -/
def relabelEquiv (l : Equiv.Perm R) : LocalCode R ≃ LocalCode R where
  toFun := LocalCode.relabel l
  invFun := LocalCode.relabel l⁻¹
  left_inv := LocalCode.relabel_inv_relabel l
  right_inv := LocalCode.relabel_relabel_inv l

/-- The points of a local code read as the points of its relabelled code. -/
def relabelPointEquiv (l : Equiv.Perm R) : ∀ s : LocalCode R,
    (localFamily (R := R) F₀).X s ≃ (localFamily (R := R) F₀).X (LocalCode.relabel l s)
  | .inl _ => Equiv.refl _
  | .inr _ => Equiv.refl _

/-- **The relabelling of the points of the local family** (Section 14): the point `x` of the copy `D_v` is the
point `x` of the copy `D_(l v)`; the points of the pointed codes are fixed. -/
def relabelPt (l : Equiv.Perm R) : (localFamily (R := R) F₀).Pt ≃ (localFamily (R := R) F₀).Pt :=
  Equiv.sigmaCongr (relabelEquiv l) (relabelPointEquiv F₀ l)

/-- The first component of a relabelled point is its relabelled code. -/
theorem relabelPt_fst (l : Equiv.Perm R) (p : (localFamily (R := R) F₀).Pt) :
    (relabelPt F₀ l p).1 = LocalCode.relabel l p.1 := rfl

/-- Relabelling by `v` and then by `u` is relabelling by `u * v`. -/
theorem relabelPt_mul (u v : Equiv.Perm R) : (relabelPt F₀ v).trans (relabelPt F₀ u) = relabelPt F₀ (u * v) := by
  ext ⟨s, x⟩
  · cases s <;> rfl
  · cases s <;> rfl

/-- Relabelling by `1` is the identity. -/
theorem relabelPt_one : relabelPt F₀ (1 : Equiv.Perm R) = Equiv.refl _ := by
  ext ⟨s, x⟩
  · cases s <;> rfl
  · cases s <;> rfl

/-- **The relabelling of the points of the local family fixes the fused crossing**: the crossings of the local
family do not depend on the labels. -/
theorem relabelPt_fixesFusedCross (l : Equiv.Perm R) : FixesFusedCross (localFamily (R := R) F₀) (relabelPt F₀ l) := by
  rintro ⟨t', y⟩ ⟨s, a⟩ ⟨s', b⟩ ⟨t, z⟩
  by_cases h : s' = s ∧ t = t'
  · obtain ⟨rfl, rfl⟩ := h
    change (localFamily (R := R) F₀).fusedCross
        (⟨LocalCode.relabel l t, relabelPointEquiv F₀ l t y⟩, ⟨LocalCode.relabel l s', relabelPointEquiv F₀ l s' a⟩)
        (⟨LocalCode.relabel l s', relabelPointEquiv F₀ l s' b⟩, ⟨LocalCode.relabel l t, relabelPointEquiv F₀ l t z⟩) = _
    rw [(localFamily (R := R) F₀).fusedCross_mk, (localFamily (R := R) F₀).fusedCross_mk]
    cases s' <;> cases t <;> rfl
  · have h1 : ¬ (s' = s ∧ t = t') := h
    rw [(localFamily (R := R) F₀).fusedCross_eq_zero, (localFamily (R := R) F₀).fusedCross_eq_zero]
    all_goals
      by_contra hc
      obtain ⟨h1', h2'⟩ := not_or.mp hc
      first
        | exact h1 ⟨not_not.mp h1', not_not.mp h2'⟩
        | exact h1 ⟨(relabelEquiv l).injective (not_not.mp h1'), (relabelEquiv l).injective (not_not.mp h2')⟩

/-- **The carrier at the lift `l` is the untyped carrier read on the points relabelled by `l`** (Section 14). -/
theorem fusedPass_globalCarrier {Y : Type} [Fintype Y] [DecidableEq Y] (h : (localFamily (R := R) F₀).Carrier Y)
    (l : Equiv.Perm R) (y : Y) (a b : (localFamily (R := R) F₀).Pt) (z : Y) :
    (localFamily (R := R) F₀).fusedPass (globalCarrier h l) (y, a) (b, z) =
      (localFamily (R := R) F₀).fusedPass h (y, relabelPt F₀ l a) (relabelPt F₀ l b, z) := by
  obtain ⟨s, x⟩ := a
  obtain ⟨s', x'⟩ := b
  by_cases hs : s' = s
  · subst hs
    change (localFamily (R := R) F₀).carrierBlock (globalCarrier h l) ⟨s', x⟩ ⟨s', x'⟩ y z =
      (localFamily (R := R) F₀).carrierBlock h ⟨LocalCode.relabel l s', relabelPointEquiv F₀ l s' x⟩
        ⟨LocalCode.relabel l s', relabelPointEquiv F₀ l s' x'⟩ y z
    rw [(localFamily (R := R) F₀).carrierBlock_mk, (localFamily (R := R) F₀).carrierBlock_mk]
    cases s' <;> rfl
  · change (localFamily (R := R) F₀).carrierBlock (globalCarrier h l) ⟨s, x⟩ ⟨s', x'⟩ y z =
      (localFamily (R := R) F₀).carrierBlock h ⟨LocalCode.relabel l s, relabelPointEquiv F₀ l s x⟩
        ⟨LocalCode.relabel l s', relabelPointEquiv F₀ l s' x'⟩ y z
    rw [(localFamily (R := R) F₀).carrierBlock_ne _ hs,
      (localFamily (R := R) F₀).carrierBlock_ne _ (fun h' => hs ((relabelEquiv l).injective h'))]

/-- **The carrier at the lift `l` passes the fused frame by the untyped cable conjugated by the relabelling of the
points by `l`.** -/
theorem fusedCable_globalCarrier {Y : Type} [Fintype Y] [DecidableEq Y] (h : (localFamily (R := R) F₀).Carrier Y)
    (l : Equiv.Perm R) {n : ℕ} :
    (localFamily (R := R) F₀).fusedCable (globalCarrier h l) n =
      ((1 : Matrix Y Y ℂ) ⊗ₖ cableRelabel (relabelPt F₀ l) (n + 2))ᴴ * (localFamily (R := R) F₀).fusedCable h n *
        (cableRelabel (relabelPt F₀ l) (n + 2) ⊗ₖ (1 : Matrix Y Y ℂ)) :=
  fusedCable_relabel h (globalCarrier h l) (fun y a b z => fusedPass_globalCarrier F₀ h l y a b z)

end LocalRelabel

/-! ## The copy permutation of the slots -/

section CopySlots

variable {R : Type} [Fintype R] [DecidableEq R] {N : ℕ} (sort : Fin N → LocalCode R)
  (hcount : ∀ (u : Equiv.Perm R) (c : LocalCode R), slotCount sort (LocalCode.relabel u c) = slotCount sort c)

/-- **A full frame of the local family has the same number of slots on all the copies.** -/
theorem slotCount_relabel_of_full (F₀ : CodeFamily EntranceCode)
    (full : ∀ s, (localFamily (R := R) F₀).slotCount sort s = Fintype.card ((localFamily (R := R) F₀).X s))
    (u : Equiv.Perm R) (c : LocalCode R) : slotCount sort (LocalCode.relabel u c) = slotCount sort c := by
  have h1 := full (LocalCode.relabel u c)
  have h2 := full c
  change slotCount sort _ = _ at h1 h2
  rw [h1, h2]
  exact Fintype.card_congr (relabelPointEquiv F₀ u c).symm

/-- The copy permutation of the numbered slots: the slot `k` of the code `c` is the slot `k` of the code `u c`. -/
def copySigma (u : Equiv.Perm R) : (Σ c, Fin (slotCount sort c)) ≃ (Σ c, Fin (slotCount sort c)) :=
  Equiv.sigmaCongr (relabelEquiv u) fun c => finCongr (hcount u c).symm

/-- **The copy permutation of the slots** (Section 14): the `k`-th slot of the copy `D_v` goes to the `k`-th
slot of the copy `D_(u v)`; the slots of the pointed codes are fixed. -/
def copySlotPerm (u : Equiv.Perm R) : Equiv.Perm (Fin N) :=
  (slotSigma sort).trans ((copySigma sort hcount u).trans (slotSigma sort).symm)

/-- The copy permutation moves the sorts by the relabelling. -/
theorem sort_copySlotPerm (u : Equiv.Perm R) (i : Fin N) :
    sort (copySlotPerm sort hcount u i) = LocalCode.relabel u (sort i) := by
  simp only [copySlotPerm, Equiv.trans_apply]
  exact slotSigma_symm_sort sort _

omit [Fintype R] in
/-- The copy permutations compose. -/
theorem copySigma_mul (u v : Equiv.Perm R) :
    (copySigma sort hcount v).trans (copySigma sort hcount u) = copySigma sort hcount (u * v) := by
  ext ⟨c, k⟩
  · exact (LocalCode.relabel_mul u v c).symm
  · exact (Fin.heq_ext_iff (congrArg (slotCount sort) (LocalCode.relabel_mul u v c).symm)).mpr rfl

omit [Fintype R] in
/-- The copy permutation of `1` is the identity. -/
theorem copySigma_one : copySigma sort hcount 1 = Equiv.refl _ := by
  ext ⟨c, k⟩
  · exact LocalCode.relabel_one c
  · exact (Fin.heq_ext_iff (congrArg (slotCount sort) (LocalCode.relabel_one c))).mpr rfl

omit [Fintype R] in
/-- **The copy permutations compose like the permutations of the labels.** -/
theorem copySlotPerm_mul (u v : Equiv.Perm R) :
    copySlotPerm sort hcount (u * v) = copySlotPerm sort hcount u * copySlotPerm sort hcount v := by
  refine Equiv.ext fun i => ?_
  simp only [copySlotPerm, Equiv.Perm.mul_apply, Equiv.trans_apply, Equiv.apply_symm_apply]
  rw [← copySigma_mul sort hcount u v]
  rfl

omit [Fintype R] in
/-- The copy slot permutation of `1` is `1`. -/
theorem copySlotPerm_one : copySlotPerm sort hcount 1 = 1 := by
  refine Equiv.ext fun i => ?_
  simp [copySlotPerm, copySigma_one]

/-- The sort after the conjugated slot permutation. -/
theorem sort_copySlotPerm_conj (u : Equiv.Perm R) (g : SlotPerm (slotCount sort)) (i : Fin N) :
    sort ((copySlotPerm sort hcount u * slotPerm sort g * (copySlotPerm sort hcount u)⁻¹) i) = sort i := by
  simp only [Equiv.Perm.mul_apply]
  rw [sort_copySlotPerm sort hcount u, sort_slotPerm sort g]
  have h := sort_copySlotPerm sort hcount u ((copySlotPerm sort hcount u)⁻¹ i)
  rw [show copySlotPerm sort hcount u ((copySlotPerm sort hcount u)⁻¹ i) = i from
    (copySlotPerm sort hcount u).apply_symm_apply i] at h
  exact h.symm

/-- **The slot permutation conjugated by the copy permutation** (Section 14, `A_t α_g A_t⁻¹ = α_(t g t⁻¹)`):
the slot permutation `g` read on the copies moved by `u`. -/
def copySlotConj (u : Equiv.Perm R) (g : SlotPerm (slotCount sort)) : SlotPerm (slotCount sort) :=
  Classical.choose (slotPerm_surjective sort _ (sort_copySlotPerm_conj sort hcount u g))

/-- The slot permutation of the conjugated slot permutation is the conjugate by the copy slot
    permutation. -/
theorem slotPerm_copySlotConj (u : Equiv.Perm R) (g : SlotPerm (slotCount sort)) :
    slotPerm sort (copySlotConj sort hcount u g) =
      copySlotPerm sort hcount u * slotPerm sort g * (copySlotPerm sort hcount u)⁻¹ :=
  Classical.choose_spec (slotPerm_surjective sort _ (sort_copySlotPerm_conj sort hcount u g))

/-- The conjugation by the copy permutations is an action on the slot permutations. -/
theorem copySlotConj_mul (u : Equiv.Perm R) (g h : SlotPerm (slotCount sort)) :
    copySlotConj sort hcount u (g * h) = copySlotConj sort hcount u g * copySlotConj sort hcount u h := by
  apply slotPerm_injective sort
  rw [map_mul, slotPerm_copySlotConj, slotPerm_copySlotConj, slotPerm_copySlotConj, map_mul]
  group

/-- Conjugation of slot permutations composes. -/
theorem copySlotConj_comp (u v : Equiv.Perm R) (g : SlotPerm (slotCount sort)) :
    copySlotConj sort hcount (u * v) g = copySlotConj sort hcount u (copySlotConj sort hcount v g) := by
  apply slotPerm_injective sort
  rw [slotPerm_copySlotConj, slotPerm_copySlotConj, slotPerm_copySlotConj, copySlotPerm_mul]
  group

/-- Conjugation by `1` is the identity. -/
theorem copySlotConj_one (g : SlotPerm (slotCount sort)) : copySlotConj sort hcount 1 g = g := by
  apply slotPerm_injective sort
  rw [slotPerm_copySlotConj, copySlotPerm_one]
  group

end CopySlots

/-! ## The copy reorders of the frame -/

section CopyReorder

variable {σ : Type} [Fintype σ] [DecidableEq σ] in
/-- The sort projection absorbs the sector matrix. -/
theorem sortProj_mul_sectorMat (F : CodeFamily σ) {N : ℕ} (sort : Fin N → σ) :
    F.sortProjection sort * F.sectorMat sort = F.sectorMat sort := by
  rw [← F.sectorMat_range sort, Matrix.mul_assoc, F.sectorMat_iso sort, Matrix.mul_one]

variable {σ : Type} [Fintype σ] [DecidableEq σ] in
/-- The adjoint sector matrix absorbs the sort projection. -/
theorem sectorMat_adj_mul_sortProj (F : CodeFamily σ) {N : ℕ} (sort : Fin N → σ) :
    (F.sectorMat sort)ᴴ * F.sortProjection sort = (F.sectorMat sort)ᴴ := by
  rw [← F.sectorMat_range sort, ← Matrix.mul_assoc, F.sectorMat_iso sort, Matrix.one_mul]

section CableConj

variable {Y V T : Type} [Fintype Y] [DecidableEq Y] [Fintype V] [DecidableEq V] [Fintype T] [DecidableEq T]

/-- A cable conjugated by a relabelling and natural for an exchange is the conjugate by their product. -/
theorem cable_conj_of_natural (C C' : Matrix (Y × V) (V × Y) ℂ) (Rl ρ : Matrix V V ℂ)
    (hC' : C' = ((1 : Matrix Y Y ℂ) ⊗ₖ Rl)ᴴ * C * (Rl ⊗ₖ (1 : Matrix Y Y ℂ)))
    (hex : C' * (ρ ⊗ₖ (1 : Matrix Y Y ℂ)) = ((1 : Matrix Y Y ℂ) ⊗ₖ ρ) * C') (hρ : ρᴴ * ρ = 1) :
    C' = ((1 : Matrix Y Y ℂ) ⊗ₖ (Rl * ρ)ᴴ) * C * ((Rl * ρ) ⊗ₖ (1 : Matrix Y Y ℂ)) := by
  have k1 : ∀ (A B : Matrix V V ℂ),
      ((1 : Matrix Y Y ℂ) ⊗ₖ A) * ((1 : Matrix Y Y ℂ) ⊗ₖ B) = (1 : Matrix Y Y ℂ) ⊗ₖ (A * B) := by
    intros
    rw [← mul_kronecker_mul, Matrix.one_mul]
  have k2 : ∀ (A B : Matrix V V ℂ),
      (A ⊗ₖ (1 : Matrix Y Y ℂ)) * (B ⊗ₖ (1 : Matrix Y Y ℂ)) = (A * B) ⊗ₖ (1 : Matrix Y Y ℂ) := by
    intros
    rw [← mul_kronecker_mul, Matrix.one_mul]
  calc C' = ((1 : Matrix Y Y ℂ) ⊗ₖ ρᴴ) * (((1 : Matrix Y Y ℂ) ⊗ₖ ρ) * C') := by
        rw [← Matrix.mul_assoc, k1, hρ, Matrix.one_kronecker_one, Matrix.one_mul]
    _ = ((1 : Matrix Y Y ℂ) ⊗ₖ ρᴴ) * (C' * (ρ ⊗ₖ (1 : Matrix Y Y ℂ))) := by rw [hex]
    _ = ((1 : Matrix Y Y ℂ) ⊗ₖ ρᴴ) * (((1 : Matrix Y Y ℂ) ⊗ₖ Rlᴴ) * C * (Rl ⊗ₖ (1 : Matrix Y Y ℂ)) *
          (ρ ⊗ₖ (1 : Matrix Y Y ℂ))) := by
        rw [hC', conjTranspose_kronecker, conjTranspose_one]
    _ = _ := by
        rw [conjTranspose_mul, ← k1, ← k2]
        simp only [Matrix.mul_assoc]

omit [DecidableEq V] [DecidableEq T] in
/-- A cable conjugated by a matrix that the coordinates of a sector intertwine with `A` is, on the sector, the
conjugate by `A`. -/
theorem sector_cable_conj (J : Matrix V T ℂ) (A : Matrix T T ℂ) (M : Matrix V V ℂ)
    (C C' : Matrix (Y × V) (V × Y) ℂ) (hJA : J * A = M * J)
    (hC' : C' = ((1 : Matrix Y Y ℂ) ⊗ₖ Mᴴ) * C * (M ⊗ₖ (1 : Matrix Y Y ℂ))) :
    ((1 : Matrix Y Y ℂ) ⊗ₖ Jᴴ) * C' * (J ⊗ₖ (1 : Matrix Y Y ℂ)) =
      ((1 : Matrix Y Y ℂ) ⊗ₖ A)ᴴ * (((1 : Matrix Y Y ℂ) ⊗ₖ Jᴴ) * C * (J ⊗ₖ (1 : Matrix Y Y ℂ))) *
        (A ⊗ₖ (1 : Matrix Y Y ℂ)) := by
  have hAJ : Aᴴ * Jᴴ = Jᴴ * Mᴴ := by rw [← conjTranspose_mul, hJA, conjTranspose_mul]
  rw [hC', conjTranspose_kronecker, conjTranspose_one]
  calc ((1 : Matrix Y Y ℂ) ⊗ₖ Jᴴ) * (((1 : Matrix Y Y ℂ) ⊗ₖ Mᴴ) * C * (M ⊗ₖ (1 : Matrix Y Y ℂ))) *
        (J ⊗ₖ (1 : Matrix Y Y ℂ))
      = ((1 : Matrix Y Y ℂ) ⊗ₖ (Jᴴ * Mᴴ)) * C * ((M * J) ⊗ₖ (1 : Matrix Y Y ℂ)) := by
        rw [← Matrix.one_mul (1 : Matrix Y Y ℂ), mul_kronecker_mul, mul_kronecker_mul, Matrix.one_mul]
        simp only [Matrix.mul_assoc]
    _ = _ := by
        rw [← hAJ, ← hJA, ← Matrix.one_mul (1 : Matrix Y Y ℂ), mul_kronecker_mul, mul_kronecker_mul,
          Matrix.one_mul]
        simp only [Matrix.mul_assoc]

end CableConj

variable {R : Type} [Fintype R] [DecidableEq R] (F₀ : CodeFamily EntranceCode) {n : ℕ}
  (sort : Fin (n + 2) → LocalCode R)
  (hcount : ∀ (u : Equiv.Perm R) (c : LocalCode R), slotCount sort (LocalCode.relabel u c) = slotCount sort c)

/-- **The move of the copies on the fused frame** (Section 14): the coherent exchange of the copy permutation
of the slots, then the relabelling of the points; the content of the copy `D_v` lands on the copy `D_(u v)`. -/
def copyMove (u : Equiv.Perm R) :
    Matrix (Fin (n + 2) → (localFamily (R := R) F₀).Pt) (Fin (n + 2) → (localFamily (R := R) F₀).Pt) ℂ :=
  cableRelabel (relabelPt F₀ u) (n + 2) * (localFamily (R := R) F₀).fρ n (copySlotPerm sort hcount u)

/-- The copy moves compose. -/
theorem copyMove_mul (u v : Equiv.Perm R) :
    copyMove F₀ sort hcount (u * v) = copyMove F₀ sort hcount u * copyMove F₀ sort hcount v := by
  unfold copyMove
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc ((localFamily (R := R) F₀).fρ n _),
    ← cableRelabel_fρ (relabelPt_fixesFusedCross F₀ v), Matrix.mul_assoc, ← map_mul, ← Matrix.mul_assoc,
    cableRelabel_mul, relabelPt_mul, copySlotPerm_mul]

/-- The copy move of `1` is `1`. -/
theorem copyMove_one : copyMove F₀ sort hcount 1 = 1 := by
  unfold copyMove
  rw [relabelPt_one, cableRelabel_refl, copySlotPerm_one, map_one, Matrix.mul_one]

/-- The copy moves are isometries. -/
theorem copyMove_conjTranspose_mul (u : Equiv.Perm R) :
    (copyMove F₀ sort hcount u)ᴴ * copyMove F₀ sort hcount u = 1 := by
  unfold copyMove
  rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (cableRelabel (relabelPt F₀ u) (n + 2))ᴴ,
    cableRelabel_conjTranspose, cableRelabel_mul, Equiv.self_trans_symm, cableRelabel_refl, Matrix.one_mul,
    (localFamily (R := R) F₀).fusedExchange_adjoint, ← map_mul, inv_mul_cancel, map_one]

/-- **The move of the copies keeps the sector of the frame**: the copy permutation moves the slots of the copy
`D_v` to those of `D_(u v)`, and the relabelling gives them back their sorts. -/
theorem copyMove_sortProjection (u : Equiv.Perm R) :
    copyMove F₀ sort hcount u * (localFamily (R := R) F₀).sortProjection sort =
      (localFamily (R := R) F₀).sortProjection sort * copyMove F₀ sort hcount u := by
  have hw : (fun i => LocalCode.relabel u (sort ((copySlotPerm sort hcount u)⁻¹ i))) = sort := by
    funext i
    have h := sort_copySlotPerm sort hcount u ((copySlotPerm sort hcount u)⁻¹ i)
    rw [show copySlotPerm sort hcount u ((copySlotPerm sort hcount u)⁻¹ i) = i from
      (copySlotPerm sort hcount u).apply_symm_apply i] at h
    exact h.symm
  unfold copyMove
  rw [Matrix.mul_assoc, (localFamily (R := R) F₀).fusedExchange_sortProjection n _ sort, ← Matrix.mul_assoc,
    cableRelabel_sortProjection (LocalCode.relabel u) (relabelEquiv u).injective (relabelPt_fst F₀ u), hw,
    Matrix.mul_assoc]

/-- The copy moves commute with the fused projection. -/
theorem copyMove_fQ (u : Equiv.Perm R) :
    copyMove F₀ sort hcount u * (localFamily (R := R) F₀).fQ n =
      (localFamily (R := R) F₀).fQ n * copyMove F₀ sort hcount u := by
  have hq : (localFamily (R := R) F₀).fρ n (copySlotPerm sort hcount u) * (localFamily (R := R) F₀).fQ n =
      (localFamily (R := R) F₀).fQ n * (localFamily (R := R) F₀).fρ n (copySlotPerm sort hcount u) :=
    physicalDistinctTupleProjection_commute (localFamily (R := R) F₀).fR (localFamily (R := R) F₀).fR_square
      (localFamily (R := R) F₀).fR_braid (localFamily (R := R) F₀).fR_adjoint (localFamily (R := R) F₀).fR_fix
      (localFamily (R := R) F₀).fR_natural _
  unfold copyMove
  rw [Matrix.mul_assoc, hq, ← Matrix.mul_assoc, cableRelabel_fQ (relabelPt_fixesFusedCross F₀ u), Matrix.mul_assoc]

/-- The copy moves commute with the fused multiplication. -/
theorem copyMove_fusedMul (u : Equiv.Perm R) :
    (localFamily (R := R) F₀).fusedMul (n + 2) * (copyMove F₀ sort hcount u ⊗ₖ copyMove F₀ sort hcount u) =
      copyMove F₀ sort hcount u * (localFamily (R := R) F₀).fusedMul (n + 2) := by
  unfold copyMove
  rw [mul_kronecker_mul, ← Matrix.mul_assoc, fusedMul_cableRelabel (relabelPt_fixesFusedCross F₀ u),
    Matrix.mul_assoc, (localFamily (R := R) F₀).fusedMul_exchange n, ← Matrix.mul_assoc]

/-- The copy moves fix the all-ones vector. -/
theorem copyMove_mulVec_one (u : Equiv.Perm R) :
    copyMove F₀ sort hcount u *ᵥ (fun _ => (1 : ℂ)) = fun _ => 1 := by
  unfold copyMove
  rw [← Matrix.mulVec_mulVec, (localFamily (R := R) F₀).fusedExchange_unit, cableRelabel_mulVec_one]

/-- The move of the copies takes the literal slot vector of a point to that of the relabelled point at the moved
slot. -/
theorem copyMove_slotVector (u : Equiv.Perm R) (j : Fin (n + 2)) (c : (localFamily (R := R) F₀).Pt) :
    copyMove F₀ sort hcount u *
        (Matrix.of fun (v : Fin (n + 2) → (localFamily (R := R) F₀).Pt) (_ : Unit) => if v j = c then (1 : ℂ) else 0) =
      Matrix.of fun (v : Fin (n + 2) → (localFamily (R := R) F₀).Pt) (_ : Unit) =>
        if v (copySlotPerm sort hcount u j) = relabelPt F₀ u c then (1 : ℂ) else 0 := by
  have hmove : (localFamily (R := R) F₀).fρ n (copySlotPerm sort hcount u) *
      (Matrix.of fun (v : Fin (n + 2) → (localFamily (R := R) F₀).Pt) (_ : Unit) => if v j = c then (1 : ℂ) else 0) =
      Matrix.of fun (v : Fin (n + 2) → (localFamily (R := R) F₀).Pt) (_ : Unit) =>
        if v (copySlotPerm sort hcount u j) = c then (1 : ℂ) else 0 := by
    ext v u'
    have h := congrFun (physicalExchangeRepresentation_mulVec_point (localFamily (R := R) F₀).fR
      (localFamily (R := R) F₀).fR_square (localFamily (R := R) F₀).fR_braid (localFamily (R := R) F₀).fR_flip
      (copySlotPerm sort hcount u) j c) v
    simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply] using h
  unfold copyMove
  rw [Matrix.mul_assoc, hmove, cableRelabel_slotVector]

/-- **The move of the copies conjugates the slot exchanges** (Section 14). -/
theorem copyMove_slotPerm (u : Equiv.Perm R) (g : SlotPerm (slotCount sort)) :
    copyMove F₀ sort hcount u * (localFamily (R := R) F₀).fρ n (slotPerm sort g) =
      (localFamily (R := R) F₀).fρ n (slotPerm sort (copySlotConj sort hcount u g)) * copyMove F₀ sort hcount u := by
  have hc := cableRelabel_fρ (relabelPt_fixesFusedCross F₀ u) (slotPerm sort (copySlotConj sort hcount u g))
  unfold copyMove
  calc cableRelabel (relabelPt F₀ u) (n + 2) * (localFamily (R := R) F₀).fρ n (copySlotPerm sort hcount u) *
        (localFamily (R := R) F₀).fρ n (slotPerm sort g)
      = cableRelabel (relabelPt F₀ u) (n + 2) *
          (localFamily (R := R) F₀).fρ n (copySlotPerm sort hcount u * slotPerm sort g) := by
        rw [Matrix.mul_assoc, ← map_mul]
    _ = cableRelabel (relabelPt F₀ u) (n + 2) *
          (localFamily (R := R) F₀).fρ n (slotPerm sort (copySlotConj sort hcount u g) * copySlotPerm sort hcount u) := by
        rw [slotPerm_copySlotConj, inv_mul_cancel_right]
    _ = _ := by
        rw [map_mul, ← Matrix.mul_assoc, hc, Matrix.mul_assoc]

/-- **The copy reorder** `Â_u` of the frame on `sort` (Section 14): the move of the copies read on the
sector of the frame. -/
def copyReorder (u : Equiv.Perm R) :
    Matrix ((localFamily (R := R) F₀).Tup sort) ((localFamily (R := R) F₀).Tup sort) ℂ :=
  ((localFamily (R := R) F₀).sectorMat sort)ᴴ * copyMove F₀ sort hcount u * (localFamily (R := R) F₀).sectorMat sort

/-- The sector matrix times the copy reorder is the copy move times the sector matrix. -/
theorem sectorMat_copyReorder (u : Equiv.Perm R) :
    (localFamily (R := R) F₀).sectorMat sort * copyReorder F₀ sort hcount u =
      copyMove F₀ sort hcount u * (localFamily (R := R) F₀).sectorMat sort := by
  unfold copyReorder
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, (localFamily (R := R) F₀).sectorMat_range sort,
    ← copyMove_sortProjection, Matrix.mul_assoc, sortProj_mul_sectorMat]

/-- The copy reorder times the adjoint sector matrix is the adjoint sector matrix times the copy
    move. -/
theorem copyReorder_mul_sectorMat_adj (u : Equiv.Perm R) :
    copyReorder F₀ sort hcount u * ((localFamily (R := R) F₀).sectorMat sort)ᴴ =
      ((localFamily (R := R) F₀).sectorMat sort)ᴴ * copyMove F₀ sort hcount u := by
  unfold copyReorder
  rw [Matrix.mul_assoc, (localFamily (R := R) F₀).sectorMat_range sort, Matrix.mul_assoc,
    copyMove_sortProjection, ← Matrix.mul_assoc, sectorMat_adj_mul_sortProj]

/-- The copy reorder of `1` is `1`. -/
theorem copyReorder_one : copyReorder F₀ sort hcount 1 = 1 := by
  unfold copyReorder
  rw [copyMove_one, Matrix.mul_one, (localFamily (R := R) F₀).sectorMat_iso sort]

/-- **The copy reorders compose like the permutations of the labels**: `Â_(u v) = Â_u Â_v`. -/
theorem copyReorder_mul (u v : Equiv.Perm R) :
    copyReorder F₀ sort hcount (u * v) = copyReorder F₀ sort hcount u * copyReorder F₀ sort hcount v := by
  conv_rhs => rw [copyReorder, Matrix.mul_assoc, sectorMat_copyReorder]
  rw [copyReorder, copyMove_mul]
  simp only [Matrix.mul_assoc]

/-- The copy reorders are isometries. -/
theorem copyReorder_conjTranspose_mul (u : Equiv.Perm R) :
    (copyReorder F₀ sort hcount u)ᴴ * copyReorder F₀ sort hcount u = 1 := by
  have hadj : (copyReorder F₀ sort hcount u)ᴴ = ((localFamily (R := R) F₀).sectorMat sort)ᴴ *
      (copyMove F₀ sort hcount u)ᴴ * (localFamily (R := R) F₀).sectorMat sort := by
    unfold copyReorder
    rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
  rw [hadj, Matrix.mul_assoc, sectorMat_copyReorder]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (copyMove F₀ sort hcount u)ᴴ, copyMove_conjTranspose_mul, Matrix.one_mul,
    (localFamily (R := R) F₀).sectorMat_iso sort]

/-- **The copy reorders are unitary**: `Â_uᴴ = Â_(u⁻¹)`. -/
theorem copyReorder_conjTranspose (u : Equiv.Perm R) :
    (copyReorder F₀ sort hcount u)ᴴ = copyReorder F₀ sort hcount u⁻¹ := by
  calc (copyReorder F₀ sort hcount u)ᴴ
      = (copyReorder F₀ sort hcount u)ᴴ * (copyReorder F₀ sort hcount u * copyReorder F₀ sort hcount u⁻¹) := by
        rw [← copyReorder_mul, mul_inv_cancel, copyReorder_one, Matrix.mul_one]
    _ = copyReorder F₀ sort hcount u⁻¹ := by
        rw [← Matrix.mul_assoc, copyReorder_conjTranspose_mul, Matrix.one_mul]

/-- **The copy reorders are automorphisms of the frame product** (Section 13): `Â_u m = m (Â_u ⊗ Â_u)`. -/
theorem copyReorder_frameMul (u : Equiv.Perm R) :
    copyReorder F₀ sort hcount u * (localFamily (R := R) F₀).frameMul sort =
      (localFamily (R := R) F₀).frameMul sort * (copyReorder F₀ sort hcount u ⊗ₖ copyReorder F₀ sort hcount u) := by
  rw [(localFamily (R := R) F₀).frameMul_eq_sectorMat sort, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    copyReorder_mul_sectorMat_adj, Matrix.mul_assoc _ (copyMove F₀ sort hcount u), ← copyMove_fusedMul]
  simp only [Matrix.mul_assoc]
  rw [← mul_kronecker_mul, ← mul_kronecker_mul, ← sectorMat_copyReorder]

/-- **The copy reorders fix the frame unit.** -/
theorem copyReorder_frameUnit (u : Equiv.Perm R) :
    copyReorder F₀ sort hcount u *ᵥ (localFamily (R := R) F₀).frameUnit sort =
      (localFamily (R := R) F₀).frameUnit sort := by
  rw [← (localFamily (R := R) F₀).sectorMat_unit sort, Matrix.mulVec_mulVec, copyReorder_mul_sectorMat_adj,
    ← Matrix.mulVec_mulVec, copyMove_mulVec_one]

/-- **The copy reorders commute with the regular projection of the frame** (Section 13). -/
theorem copyReorder_regular (u : Equiv.Perm R) :
    copyReorder F₀ sort hcount u * (localFamily (R := R) F₀).regularProjectionOn sort =
      (localFamily (R := R) F₀).regularProjectionOn sort * copyReorder F₀ sort hcount u := by
  change copyReorder F₀ sort hcount u * (((localFamily (R := R) F₀).sectorMat sort)ᴴ * (localFamily (R := R) F₀).fQ n *
      (localFamily (R := R) F₀).sectorMat sort) =
    ((localFamily (R := R) F₀).sectorMat sort)ᴴ * (localFamily (R := R) F₀).fQ n *
      (localFamily (R := R) F₀).sectorMat sort * copyReorder F₀ sort hcount u
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, copyReorder_mul_sectorMat_adj]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (copyMove F₀ sort hcount u) ((localFamily (R := R) F₀).fQ n), copyMove_fQ,
    sectorMat_copyReorder]
  simp only [Matrix.mul_assoc]

/-- **The copy reorders conjugate the slot exchanges** (Lemma 13.27 and Section 14):
`Â_u S_g = S_(u g u⁻¹) Â_u`. -/
theorem copyReorder_slotExchange (u : Equiv.Perm R) (g : SlotPerm (slotCount sort)) :
    copyReorder F₀ sort hcount u * (localFamily (R := R) F₀).slotExchange sort g =
      (localFamily (R := R) F₀).slotExchange sort (copySlotConj sort hcount u g) * copyReorder F₀ sort hcount u := by
  change copyReorder F₀ sort hcount u * (((localFamily (R := R) F₀).sectorMat sort)ᴴ *
      (localFamily (R := R) F₀).fρ n (slotPerm sort g) * (localFamily (R := R) F₀).sectorMat sort) =
    ((localFamily (R := R) F₀).sectorMat sort)ᴴ * (localFamily (R := R) F₀).fρ n (slotPerm sort (copySlotConj sort hcount u g)) *
      (localFamily (R := R) F₀).sectorMat sort * copyReorder F₀ sort hcount u
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, copyReorder_mul_sectorMat_adj]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (copyMove F₀ sort hcount u) ((localFamily (R := R) F₀).fρ n (slotPerm sort g)),
    copyMove_slotPerm, sectorMat_copyReorder]
  simp only [Matrix.mul_assoc]

/-- **The letter at the lift `l` passes the fused frame by the untyped cable conjugated by the move of the copies.** -/
theorem fusedCable_globalCarrier_move {Y : Type} [Fintype Y] [DecidableEq Y]
    (h : (localFamily (R := R) F₀).Carrier Y) (l : Equiv.Perm R) :
    (localFamily (R := R) F₀).fusedCable (globalCarrier h l) n =
      ((1 : Matrix Y Y ℂ) ⊗ₖ (copyMove F₀ sort hcount l)ᴴ) * (localFamily (R := R) F₀).fusedCable h n *
        (copyMove F₀ sort hcount l ⊗ₖ (1 : Matrix Y Y ℂ)) := by
  have hρ : ((localFamily (R := R) F₀).fρ n (copySlotPerm sort hcount l))ᴴ *
      (localFamily (R := R) F₀).fρ n (copySlotPerm sort hcount l) = 1 := by
    rw [(localFamily (R := R) F₀).fusedExchange_adjoint, ← map_mul, inv_mul_cancel, map_one]
  exact cable_conj_of_natural _ _ _ _ (fusedCable_globalCarrier F₀ h l)
    ((localFamily (R := R) F₀).fusedCable_exchange (globalCarrier h l) (copySlotPerm sort hcount l)) hρ

/-- **The letter at the lift `l` passes the frame by the untyped cable conjugated by `Â_l`** (Section 14,
`C^g_(x@l) = (1 ⊗ A_l)⁻¹ C_x (A_l ⊗ 1)`). -/
theorem framePassage_globalCarrier {Y : Type} [Fintype Y] [DecidableEq Y]
    (h : (localFamily (R := R) F₀).Carrier Y) (l : Equiv.Perm R) :
    (localFamily (R := R) F₀).framePassage (globalCarrier h l) sort =
      ((1 : Matrix Y Y ℂ) ⊗ₖ copyReorder F₀ sort hcount l)ᴴ * (localFamily (R := R) F₀).framePassage h sort *
        (copyReorder F₀ sort hcount l ⊗ₖ (1 : Matrix Y Y ℂ)) := by
  rw [(localFamily (R := R) F₀).framePassage_eq_fused (globalCarrier h l) sort,
    (localFamily (R := R) F₀).framePassage_eq_fused h sort]
  exact sector_cable_conj _ _ _ _ _ (sectorMat_copyReorder F₀ sort hcount l)
    (fusedCable_globalCarrier_move F₀ sort hcount h l)

/-- **The copy reorders move the slot images** (Lemma 13.19 and Section 14): the image of a point at a slot goes to
the image of the relabelled point at the moved slot. -/
theorem copyReorder_slotImageOn (u : Equiv.Perm R) (j : Fin (n + 2)) (c : (localFamily (R := R) F₀).Pt) :
    copyReorder F₀ sort hcount u * (localFamily (R := R) F₀).slotImageOn sort j c =
      (localFamily (R := R) F₀).slotImageOn sort (copySlotPerm sort hcount u j) (relabelPt F₀ u c) := by
  rw [CodeFamily.slotImageOn, CodeFamily.slotImageOn, CodeFamily.fusedSlotPoint_eq_regular,
    CodeFamily.fusedSlotPoint_eq_regular, ← Matrix.mul_assoc, copyReorder_mul_sectorMat_adj, Matrix.mul_assoc,
    ← Matrix.mul_assoc (copyMove F₀ sort hcount u), copyMove_fQ, Matrix.mul_assoc, copyMove_slotVector]

end CopyReorder

/-! ## The copy reorders of the regular range -/

section Compressed

variable {R : Type} [Fintype R] [DecidableEq R] (F₀ : CodeFamily EntranceCode) {n : ℕ}
  (sort : Fin (n + 2) → LocalCode R)
  (hcount : ∀ (u : Equiv.Perm R) (c : LocalCode R), slotCount sort (LocalCode.relabel u c) = slotCount sort c)
  {k : ℕ} (Rs : (localFamily (R := R) F₀).SlotResolution sort k)

/-- **The copy reorder of the regular range** `A_u = ιᴴ Â_u ι` (Section 14; Lemma 13.27). -/
def copyReorderComp (u : Equiv.Perm R) : Matrix (Fin k) (Fin k) ℂ :=
  Rs.ιᴴ * copyReorder F₀ sort hcount u * Rs.ι

/-- The copy reorders preserve the range of the inclusion. -/
theorem copyReorder_range (u : Equiv.Perm R) :
    copyReorder F₀ sort hcount u * (Rs.ι * Rs.ιᴴ) = (Rs.ι * Rs.ιᴴ) * copyReorder F₀ sort hcount u := by
  rw [Rs.range]
  exact copyReorder_regular F₀ sort hcount u

/-- The coordinates of the regular range intertwine the copy reorders: `Â_u ι = ι A_u`. -/
theorem copyReorder_ι (u : Equiv.Perm R) :
    copyReorder F₀ sort hcount u * Rs.ι = Rs.ι * copyReorderComp F₀ sort hcount Rs u := by
  unfold copyReorderComp
  calc copyReorder F₀ sort hcount u * Rs.ι = copyReorder F₀ sort hcount u * (Rs.ι * Rs.ιᴴ) * Rs.ι := by
        rw [Matrix.mul_assoc, Matrix.mul_assoc, Rs.iso, Matrix.mul_one]
    _ = Rs.ι * Rs.ιᴴ * copyReorder F₀ sort hcount u * Rs.ι := by rw [copyReorder_range]
    _ = _ := by simp only [Matrix.mul_assoc]

/-- The adjoint inclusion after a copy reorder is the compressed reorder. -/
theorem ι_adj_copyReorder (u : Equiv.Perm R) :
    Rs.ιᴴ * copyReorder F₀ sort hcount u = copyReorderComp F₀ sort hcount Rs u * Rs.ιᴴ := by
  unfold copyReorderComp
  calc Rs.ιᴴ * copyReorder F₀ sort hcount u = Rs.ιᴴ * ((Rs.ι * Rs.ιᴴ) * copyReorder F₀ sort hcount u) := by
        rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Rs.iso, Matrix.one_mul]
    _ = Rs.ιᴴ * (copyReorder F₀ sort hcount u * (Rs.ι * Rs.ιᴴ)) := by rw [copyReorder_range]
    _ = _ := by simp only [Matrix.mul_assoc]

/-- The compressed copy reorder of `1` is `1`. -/
theorem copyReorderComp_one : copyReorderComp F₀ sort hcount Rs 1 = 1 := by
  rw [copyReorderComp, copyReorder_one, Matrix.mul_one, Rs.iso]

/-- **The copy reorders of the regular range compose like the permutations of the labels.** -/
theorem copyReorderComp_mul (u v : Equiv.Perm R) :
    copyReorderComp F₀ sort hcount Rs (u * v) =
      copyReorderComp F₀ sort hcount Rs u * copyReorderComp F₀ sort hcount Rs v := by
  conv_rhs => rw [copyReorderComp, Matrix.mul_assoc, ← copyReorder_ι, ← Matrix.mul_assoc]
  rw [copyReorderComp, copyReorder_mul]
  simp only [Matrix.mul_assoc]

/-- The adjoint of the compressed copy reorder at `u` is the compressed copy reorder at `u⁻¹`. -/
theorem copyReorderComp_conjTranspose (u : Equiv.Perm R) :
    (copyReorderComp F₀ sort hcount Rs u)ᴴ = copyReorderComp F₀ sort hcount Rs u⁻¹ := by
  rw [copyReorderComp, copyReorderComp, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
    copyReorder_conjTranspose, Matrix.mul_assoc]

/-- The compressed copy reorders are isometries. -/
theorem copyReorderComp_conjTranspose_mul (u : Equiv.Perm R) :
    (copyReorderComp F₀ sort hcount Rs u)ᴴ * copyReorderComp F₀ sort hcount Rs u = 1 := by
  rw [copyReorderComp_conjTranspose, ← copyReorderComp_mul, inv_mul_cancel, copyReorderComp_one]

/-- Products of elements of the regular range in matrix form. -/
theorem ι_compMul :
    Rs.ι * (localFamily (R := R) F₀).compMul sort Rs.ι = (localFamily (R := R) F₀).frameMul sort * (Rs.ι ⊗ₖ Rs.ι) := by
  rw [(localFamily (R := R) F₀).compMul_eq_compMulOf sort Rs.ι]
  ext c ⟨x, z⟩
  rw [Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_prod_type, Rs.mulIn c x z]
  simp only [kronecker_apply, mul_assoc]

/-- **The copy reorders of the regular range are automorphisms of its product** (Section 13). -/
theorem copyReorderComp_compMul (u : Equiv.Perm R) :
    copyReorderComp F₀ sort hcount Rs u * (localFamily (R := R) F₀).compMul sort Rs.ι =
      (localFamily (R := R) F₀).compMul sort Rs.ι *
        (copyReorderComp F₀ sort hcount Rs u ⊗ₖ copyReorderComp F₀ sort hcount Rs u) := by
  have hrange : Rs.ι * Rs.ιᴴ * ((localFamily (R := R) F₀).frameMul sort * (Rs.ι ⊗ₖ Rs.ι)) =
      (localFamily (R := R) F₀).frameMul sort * (Rs.ι ⊗ₖ Rs.ι) := by
    rw [← ι_compMul, ← Matrix.mul_assoc, Matrix.mul_assoc Rs.ι, Rs.iso, Matrix.mul_one]
  calc copyReorderComp F₀ sort hcount Rs u * (localFamily (R := R) F₀).compMul sort Rs.ι
      = Rs.ιᴴ * copyReorder F₀ sort hcount u *
          (Rs.ι * Rs.ιᴴ * ((localFamily (R := R) F₀).frameMul sort * (Rs.ι ⊗ₖ Rs.ι))) := by
        rw [copyReorderComp, CodeFamily.compMul]
        simp only [Matrix.mul_assoc]
    _ = Rs.ιᴴ * (copyReorder F₀ sort hcount u * (localFamily (R := R) F₀).frameMul sort) * (Rs.ι ⊗ₖ Rs.ι) := by
        rw [hrange]
        simp only [Matrix.mul_assoc]
    _ = Rs.ιᴴ * (localFamily (R := R) F₀).frameMul sort *
          ((copyReorder F₀ sort hcount u * Rs.ι) ⊗ₖ (copyReorder F₀ sort hcount u * Rs.ι)) := by
        rw [copyReorder_frameMul, mul_kronecker_mul]
        simp only [Matrix.mul_assoc]
    _ = _ := by
        rw [copyReorder_ι, mul_kronecker_mul, CodeFamily.compMul]
        simp only [Matrix.mul_assoc]

/-- **The copy reorders of the regular range fix its unit.** -/
theorem copyReorderComp_compUnit (u : Equiv.Perm R) :
    copyReorderComp F₀ sort hcount Rs u *ᵥ (localFamily (R := R) F₀).compUnit sort Rs.ι =
      (localFamily (R := R) F₀).compUnit sort Rs.ι := by
  rw [CodeFamily.compUnit, Matrix.mulVec_mulVec, ← ι_adj_copyReorder, ← Matrix.mulVec_mulVec, copyReorder_frameUnit]

/-- The inclusion intertwines the slot actions. -/
theorem ι_slotAction (g : SlotPerm ((localFamily (R := R) F₀).slotCount sort)) :
    Rs.ι * Rs.α g = (localFamily (R := R) F₀).slotExchange sort g * Rs.ι := by
  rw [Rs.α_def g]
  calc Rs.ι * (Rs.ιᴴ * (localFamily (R := R) F₀).slotExchange sort g * Rs.ι)
      = (Rs.ι * Rs.ιᴴ) * (localFamily (R := R) F₀).slotExchange sort g * Rs.ι := by
        simp only [Matrix.mul_assoc]
    _ = (localFamily (R := R) F₀).slotExchange sort g * (Rs.ι * Rs.ιᴴ) * Rs.ι := by
        rw [Rs.range, (localFamily (R := R) F₀).slotExchange_regular sort g]
    _ = _ := by rw [Matrix.mul_assoc, Matrix.mul_assoc, Rs.iso, Matrix.mul_one]

/-- **The copy reorders of the regular range conjugate the slot action** (Lemma 13.27 and Section 14):
`A_u α_g = α_(u g u⁻¹) A_u`. -/
theorem copyReorderComp_slotAction (u : Equiv.Perm R) (g : SlotPerm (slotCount sort)) :
    copyReorderComp F₀ sort hcount Rs u * Rs.α g =
      Rs.α (copySlotConj sort hcount u g) * copyReorderComp F₀ sort hcount Rs u := by
  calc copyReorderComp F₀ sort hcount Rs u * Rs.α g
      = Rs.ιᴴ * (copyReorder F₀ sort hcount u * (localFamily (R := R) F₀).slotExchange sort g) * Rs.ι := by
        rw [copyReorderComp, Matrix.mul_assoc, ι_slotAction]
        simp only [Matrix.mul_assoc]
    _ = Rs.ιᴴ * (localFamily (R := R) F₀).slotExchange sort (copySlotConj sort hcount u g) *
          (copyReorder F₀ sort hcount u * Rs.ι) := by
        rw [copyReorder_slotExchange]
        simp only [Matrix.mul_assoc]
    _ = _ := by
        rw [copyReorder_ι, Rs.α_def]
        simp only [Matrix.mul_assoc]

/-- **The compressed passage of the letter at the lift `l` is the untyped compressed passage conjugated by
`A_l`** (Section 14, in the coordinates of the regular range). -/
theorem compPass_globalCarrier {Y : Type} [Fintype Y] [DecidableEq Y]
    (h : (localFamily (R := R) F₀).Carrier Y) (l : Equiv.Perm R) :
    (localFamily (R := R) F₀).compPass (globalCarrier h l) sort Rs.ι =
      ((1 : Matrix Y Y ℂ) ⊗ₖ copyReorderComp F₀ sort hcount Rs l)ᴴ *
        (localFamily (R := R) F₀).compPass h sort Rs.ι * (copyReorderComp F₀ sort hcount Rs l ⊗ₖ (1 : Matrix Y Y ℂ)) := by
  have hC := framePassage_globalCarrier F₀ sort hcount h l
  rw [conjTranspose_kronecker, conjTranspose_one] at hC
  exact sector_cable_conj Rs.ι _ _ _ _ (copyReorder_ι F₀ sort hcount Rs l).symm hC

end Compressed

end SymPlGH.Record.Direct
