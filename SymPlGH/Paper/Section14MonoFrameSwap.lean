module

public import SymPlGH.Paper.Section14MonoFrameInterface

/-!
# Frames whose fused crossing is monomial: the crossing is the swap

For a code family whose fused crossing is monomial on distinct points (`FusedMono`), the unit flips force every
entry at a swap to be `1` and the fixed copy gives the diagonal columns, so the fused crossing is the swap of the two
points (`fusedCross_eq_swap`). Hence the coherent exchanges are the permutation matrices of the cables
(`fusedExchangeOn_eq_permMat`), the pair tests are the diagonal equality tests, the regular projection of the fused
frame is the projection onto the injective cables (`fusedRegularOn_eq`), and the fused frame product is pointwise
(`fusedMul_eq`). This gives (1a)–(1e).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.MonoFrame

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd.Opened Equiv
open scoped Matrix Kronecker

section Generic

variable {σ : Type} [Fintype σ] [DecidableEq σ] (F : CodeFamily σ)

/-- A column of a matrix: the matrix applied to a base vector. -/
theorem mulVec_single_one {α β : Type} [Fintype β] [DecidableEq β] (M : Matrix α β ℂ) (j : β) :
    M *ᵥ Pi.single j 1 = fun i => M i j := by
  funext i
  simp [mulVec, dotProduct, Pi.single_apply]

theorem fusedCross_copy_column (p : F.Pt × F.Pt) (c : F.Pt) :
    F.fusedCross p (c, c) = if p = (c, c) then 1 else 0 := by
  have h := congrFun (congrFun F.fusedCross_fixesCopy p) c
  rw [Matrix.mul_apply] at h
  simp only [copyMatrix] at h
  rw [Finset.sum_eq_single (c, c)] at h
  · simp only [and_self, ↓reduceIte, mul_one] at h
    rw [h]
    by_cases hp : p = (c, c)
    · subst hp; simp
    · have : ¬ (p.1 = c ∧ p.2 = c) := fun e => hp (Prod.ext e.1 e.2)
      simp [hp, this]
  · intro b _ hb
    have : ¬ (b.1 = c ∧ b.2 = c) := fun e => hb (Prod.ext e.1 e.2)
    simp [this]
  · simp

/-- **Under `FusedMono` the fused crossing is the swap of the two points.** -/
theorem fusedCross_eq_swap (h : FusedMono F) (p q : F.Pt × F.Pt) :
    F.fusedCross p q = if p = (q.2, q.1) then 1 else 0 := by
  obtain ⟨a, b⟩ := q
  by_cases hab : a = b
  · subst hab
    exact fusedCross_copy_column F p a
  · by_cases hp : p = (b, a)
    · subst hp
      simp only [↓reduceIte]
      have hf := congrFun (F.fusedCross_unitFlip a a) b
      simp only [↓reduceIte, mulVec, dotProduct, mul_one] at hf
      rw [Finset.sum_eq_single b] at hf
      · exact hf
      · intro z _ hz
        change F.fusedCross (b, a) (a, z) = 0
        by_cases haz : a = z
        · subst haz
          rw [fusedCross_copy_column F]
          have : (b, a) ≠ (a, a) := fun e => hab (congrArg Prod.fst e).symm
          simp [this]
        · by_contra hne
          have := h (a, z) (b, a) haz hne
          exact hz (congrArg Prod.fst this).symm
      · simp
    · rw [ite_eq_right hp]
      by_contra hne
      exact hp (h (a, b) p hab hne)

/-- (1a) -/
theorem monoCross : MonoCross F := by
  intro h x y
  refine ⟨1, by simp, ?_⟩
  rw [mulVec_single_one, one_smul]
  funext p
  rw [fusedCross_eq_swap F h, Pi.single_apply]

/-! ## The permutation matrices of the cables -/

/-- The permutation matrix of a permutation of the slots: the base cable `v` goes to `v ∘ π⁻¹`. -/
def permMat {N : ℕ} (π : Perm (Fin N)) : Matrix (Fin N → F.Pt) (Fin N → F.Pt) ℂ :=
  Matrix.of fun u v => if v = u ∘ π then 1 else 0

theorem permMat_mul {N : ℕ} (a b : Perm (Fin N)) : permMat F (a * b) = permMat F a * permMat F b := by
  ext u v
  simp only [permMat, Matrix.mul_apply, Matrix.of_apply, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_ite_eq' Finset.univ (u ∘ a)]
  simp only [Finset.mem_univ, ↓reduceIte, Perm.coe_mul]
  exact if_congr Iff.rfl rfl rfl

theorem permMat_one {N : ℕ} : permMat F (1 : Perm (Fin N)) = 1 := by
  ext u v
  simp only [permMat, Matrix.of_apply, Perm.coe_one, Function.comp_id, Matrix.one_apply]
  by_cases e : u = v
  · subst e; simp
  · simp [e, Ne.symm e]

/-- The permutation matrices as a representation. -/
def permHom (N : ℕ) : Perm (Fin N) →* Matrix (Fin N → F.Pt) (Fin N → F.Pt) ℂ where
  toFun := permMat F
  map_one' := permMat_one F
  map_mul' := permMat_mul F

theorem fR_eq_swap (h : FusedMono F) (u v : Fin 2 → F.Pt) :
    F.fR u v = if u 0 = v 1 ∧ u 1 = v 0 then 1 else 0 := by
  rw [fR_apply, fusedCross_eq_swap F h]
  simp only [Prod.mk.injEq]

theorem placedExchange_eq (h : FusedMono F) {n : ℕ} (i : Fin n) :
    placedExchange F.fR i = permMat F (adjacentSwap i) := by
  ext u v
  rw [placedExchange, localizeMatrix_apply]
  have p0 : (adjacentWirePorts i 0) = i.castSucc := Fin.ext (Nat.add_zero _)
  have p1 : (adjacentWirePorts i 1) = i.succ := Fin.ext rfl
  have hcs : i.castSucc ≠ i.succ := Fin.castSucc_lt_succ.ne
  have range : ∀ j, j ∉ Set.range (adjacentWirePorts i) ↔ j ≠ i.castSucc ∧ j ≠ i.succ := by
    intro j
    constructor
    · intro hj
      exact ⟨fun e => hj ⟨0, p0.trans e.symm⟩, fun e => hj ⟨1, p1.trans e.symm⟩⟩
    · rintro ⟨h0, h1⟩ ⟨p, rfl⟩
      fin_cases p
      · exact h0 p0
      · exact h1 p1
  have key : (EqualOffPorts (adjacentWirePorts i) u v ∧
      (u ∘ adjacentWirePorts i) 0 = (v ∘ adjacentWirePorts i) 1 ∧
        (u ∘ adjacentWirePorts i) 1 = (v ∘ adjacentWirePorts i) 0) ↔ v = u ∘ adjacentSwap i := by
    simp only [Function.comp_apply, p0, p1, adjacentSwap]
    constructor
    · rintro ⟨off, e0, e1⟩
      funext j
      simp only [Function.comp_apply]
      by_cases j0 : j = i.castSucc
      · subst j0; rw [swap_apply_left, e1]
      · by_cases j1 : j = i.succ
        · subst j1; rw [swap_apply_right, e0]
        · rw [swap_apply_of_ne_of_ne j0 j1]
          exact (off j ((range j).2 ⟨j0, j1⟩)).symm
    · intro hv
      subst hv
      refine ⟨fun j hj => ?_, ?_, ?_⟩
      · obtain ⟨j0, j1⟩ := (range j).1 hj
        simp [swap_apply_of_ne_of_ne j0 j1]
      · simp
      · simp
  rw [permMat, Matrix.of_apply]
  by_cases off : EqualOffPorts (adjacentWirePorts i) u v
  · rw [ite_eq_left off, fR_eq_swap F h]
    by_cases hv : v = u ∘ adjacentSwap i
    · rw [ite_eq_left hv, ite_eq_left (key.mpr hv).2]
    · rw [ite_eq_right hv, ite_eq_right (fun e => hv (key.mp ⟨off, e⟩))]
  · rw [ite_eq_right off, ite_eq_right (fun e => off (key.mpr e).1)]

/-- **The coherent exchanges are the permutation matrices.** -/
theorem physicalExchange_eq_permMat (h : FusedMono F) {n : ℕ} (π : Perm (Fin (n + 1))) :
    physicalExchangeRepresentation (n := n) F.fR F.fR_square F.fR_braid π = permMat F π := by
  have e : physicalExchangeRepresentation (n := n) F.fR F.fR_square F.fR_braid = permHom F (n + 1) := by
    apply adjacentExchangeRepresentation_unique
    intro i
    rw [physicalExchangeRepresentation_swap, placedExchange_eq F h]
    rfl
  rw [e]
  rfl

theorem fρ_eq_permMat (h : FusedMono F) (m : ℕ) (π : Perm (Fin (m + 2))) : F.fρ m π = permMat F π :=
  physicalExchange_eq_permMat F h π

theorem fusedExchangeOn_eq_permMat (h : FusedMono F) (N : ℕ) (π : Perm (Fin N)) :
    F.fusedExchangeOn N π = permMat F π := by
  cases N with
  | zero =>
    ext u v
    have huv : u = v := Subsingleton.elim _ _
    have hv : v = u ∘ π := Subsingleton.elim _ _
    change (1 : Matrix _ _ ℂ) u v = permMat F π u v
    rw [Matrix.one_apply, permMat, Matrix.of_apply, ite_eq_left huv, ite_eq_left hv]
  | succ n => exact physicalExchange_eq_permMat F h π

theorem permMat_mulVec_single {N : ℕ} (π : Perm (Fin N)) (v : Fin N → F.Pt) :
    permMat F π *ᵥ Pi.single v 1 = Pi.single (fun i => v (π.symm i)) 1 := by
  rw [mulVec_single_one]
  funext u
  simp only [permMat, Matrix.of_apply, Pi.single_apply]
  have : v = u ∘ π ↔ u = fun i => v (π.symm i) := by
    constructor
    · rintro rfl; funext i; simp
    · rintro rfl; funext i; simp
  simp only [this]

/-- (1b) -/
theorem monoExchange : MonoExchange F := by
  intro h N g v
  refine ⟨1, by simp, ?_⟩
  rw [one_smul, fusedExchangeOn_eq_permMat F h, permMat_mulVec_single F]

/-! ## The regular projection -/

theorem permMat_conj_diagonal {N : ℕ} (π : Perm (Fin N)) (d : (Fin N → F.Pt) → ℂ) :
    permMat F π * diagonal d * permMat F π⁻¹ = diagonal fun u => d (u ∘ π) := by
  ext u v
  rw [Matrix.mul_apply, Finset.sum_eq_single (u ∘ π)]
  · rw [Matrix.mul_diagonal]
    simp only [permMat, Matrix.of_apply, ↓reduceIte, one_mul, diagonal_apply]
    have e : (u ∘ ⇑π) ∘ ⇑π⁻¹ = u := by funext i; simp
    rw [e]
    by_cases huv : u = v
    · subst huv; simp
    · simp [huv, Ne.symm huv]
  · intro j _ hj
    rw [Matrix.mul_diagonal]
    simp [permMat, hj]
  · simp

theorem fTest_eq (h : FusedMono F) (m : ℕ) (i j : Fin (m + 2)) :
    F.fTest m i j = diagonal fun v => if v i = v j then 1 else 0 := by
  by_cases hij : i = j
  · subst hij
    rw [fTest, physicalCopyPairTest_same]
    simp
  · obtain ⟨τ, h0, h1⟩ := exists_perm_zero_one hij
    obtain ⟨τ', hτ'⟩ := F.fTest_eq_conj m hij
    have cov := physicalCopyPairTest_covariant F.fR F.fR_square F.fR_braid F.fR_adjoint F.fR_fix τ 0 1
    rw [h0, h1] at cov
    change physicalCopyPairTest F.fR F.fR_square F.fR_braid i j = _
    rw [← cov, conjugateByPermutation,
      physicalCopyPairTest_consecutive F.fR F.fR_square F.fR_braid F.fR_adjoint F.fR_fix F.fR_natural
        (i := 0) (j := 1) (by simp)]
    change F.fρ m τ * coordinateEqualityProjection 0 1 * F.fρ m τ⁻¹ = _
    rw [fρ_eq_permMat F h, fρ_eq_permMat F h, coordinateEqualityProjection, permMat_conj_diagonal F]
    simp only [Function.comp_apply, h0, h1]

/-- **The regular projection of the fused frame is the projection onto the injective cables.** -/
theorem fQ_eq (h : FusedMono F) (m : ℕ) :
    F.fQ m = diagonal fun v => if Function.Injective v then 1 else 0 := by
  let _ := physicalEqualityAlgebraCommRing (n := m) F.fR F.fR_square F.fR_braid F.fR_adjoint F.fR_fix
    F.fR_natural
  have key := map_distinctTupleProjection_eq
    (physicalEqualityAlgebra (n := m) F.fR F.fR_square F.fR_braid).val.toRingHom
    (Matrix.diagonalRingHom (Fin (m + 2) → F.Pt) ℂ)
    (equalityElement F.fR F.fR_square F.fR_braid)
    (fun i j (v : Fin (m + 2) → F.Pt) => if v i = v j then (1 : ℂ) else 0)
    (fun i j => fTest_eq F h m i j)
  change (physicalEqualityAlgebra (n := m) F.fR F.fR_square F.fR_braid).val.toRingHom
    (distinctTupleProjection (equalityElement F.fR F.fR_square F.fR_braid)) = _
  rw [key]
  change diagonal _ = _
  congr 1
  funext x
  have r := distinctTupleProjection_read (K := ℂ) (I := Fin (m + 2)) x
  convert r using 3
  funext j v
  split_ifs <;> rfl

theorem fusedRegularOn_eq (h : FusedMono F) (N : ℕ) :
    F.fusedRegularOn N = diagonal fun v => if Function.Injective v then 1 else 0 := by
  match N with
  | 0 =>
    ext u v
    have hu : Function.Injective u := fun a => a.elim0
    simp [fusedRegularOn, diagonal_apply, Matrix.one_apply, hu]
  | 1 =>
    ext u v
    have hu : Function.Injective u := fun a b _ => Subsingleton.elim a b
    simp [fusedRegularOn, diagonal_apply, Matrix.one_apply, hu]
  | n + 2 => exact fQ_eq F h n

theorem sectorMat_apply {N : ℕ} (sort : Fin N → σ) (v : Fin N → F.Pt) (x : F.Tup sort) :
    F.sectorMat sort v x = if v = F.sectorEmb sort x then 1 else 0 := rfl

/-- (1c) -/
theorem monoRegular : MonoRegular F := by
  intro h N sort x y
  simp only [regularProjectionOn, Matrix.mul_apply, conjTranspose_apply, sectorMat_apply, fusedRegularOn_eq F h,
    diagonal_apply, apply_ite star, star_one, star_zero, mul_ite, mul_one,
    mul_zero]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  by_cases hxy : x = y
  · subst hxy
    by_cases hr : IsRegularTup F sort x
    · have : Function.Injective (F.sectorEmb sort x) := hr
      simp [hr, this]
    · have : ¬ Function.Injective (F.sectorEmb sort x) := hr
      simp [hr, this]
  · have : F.sectorEmb sort x ≠ F.sectorEmb sort y := fun e => hxy (F.sectorEmb_injective sort e)
    simp [hxy]
    intro _ e
    exact this e.symm

/-! ## The frame product -/

theorem passageBlock_fusedCross_eq (h : FusedMono F) (a b : F.Pt) :
    passageBlock F.fusedCross a b = if a = b then 1 else 0 := by
  ext y z
  change F.fusedCross (y, a) (b, z) = _
  rw [fusedCross_eq_swap F h]
  by_cases hab : a = b
  · subst hab
    simp [Matrix.one_apply]
  · simp [hab]

theorem cableBlocks_fusedCross_eq (h : FusedMono F) :
    ∀ {k : ℕ} (a c : Fin k → F.Pt),
      cableBlocks (fun _ : Fin k => F.fusedCross) a c = if a = c then 1 else 0
  | 0, a, c => by
    have : a = c := Subsingleton.elim _ _
    simp [cableBlocks, this]
  | k + 1, a, c => by
    rw [cableBlocks_succ]
    have ih := cableBlocks_fusedCross_eq h (fun i : Fin k => a i.succ) (fun i => c i.succ)
    rw [ih, passageBlock_fusedCross_eq F h]
    have e : a = c ↔ a 0 = c 0 ∧ (fun i : Fin k => a i.succ) = fun i => c i.succ := by
      constructor
      · rintro rfl; exact ⟨rfl, rfl⟩
      · rintro ⟨h0, ht⟩
        funext i
        refine Fin.cases h0 (fun j => congrFun ht j) i
    by_cases h0 : a 0 = c 0 <;> by_cases ht : (fun i : Fin k => a i.succ) = fun i => c i.succ <;>
      simp [e, h0, ht]

/-- **The fused frame product is pointwise.** -/
theorem fusedMul_eq (h : FusedMono F) :
    ∀ (N : ℕ) (z x y : Fin N → F.Pt), F.fusedMul N z (x, y) = if x = z ∧ y = z then 1 else 0
  | 0, z, x, y => by
    have hx : x = z := Subsingleton.elim _ _
    have hy : y = z := Subsingleton.elim _ _
    simp [fusedMul_zero, hx, hy]
  | N + 1, z, x, y => by
    rw [fusedMul_succ]
    simp only [cableBlocks_fusedCross_eq F h, fusedMul_eq h N]
    rw [Finset.sum_eq_single (Fin.tail x)]
    · have ex : x = z ↔ x 0 = z 0 ∧ Fin.tail x = Fin.tail z := by
        constructor
        · rintro rfl; exact ⟨rfl, rfl⟩
        · rintro ⟨h0, ht⟩; rw [← Fin.cons_self_tail x, ← Fin.cons_self_tail z, h0, ht]
      have ey : y = z ↔ z 0 = y 0 ∧ Fin.tail y = Fin.tail z := by
        constructor
        · rintro rfl; exact ⟨rfl, rfl⟩
        · rintro ⟨h0, ht⟩; rw [← Fin.cons_self_tail y, ← Fin.cons_self_tail z, h0.symm, ht]
      simp only [↓reduceIte, Matrix.one_apply]
      split_ifs <;> simp_all
    · intro b _ hb
      simp [hb]
    · simp

/-- (1d) -/
theorem monoFrameMul : MonoFrameMul F := by
  intro h N sort z x y
  rw [F.frameMul_sector sort, fusedMul_eq F h]
  have ix : F.sectorEmb sort x = F.sectorEmb sort z ↔ x = z := (F.sectorEmb_injective sort).eq_iff
  have iy : F.sectorEmb sort y = F.sectorEmb sort z ↔ y = z := (F.sectorEmb_injective sort).eq_iff
  simp only [ix, iy]

/-! ## The slot exchanges -/

theorem sectorMat_mulVec_single {N : ℕ} (sort : Fin N → σ) (τ : F.Tup sort) :
    F.sectorMat sort *ᵥ Pi.single τ 1 = Pi.single (F.sectorEmb sort τ) 1 := by
  rw [mulVec_single_one]
  funext v
  rw [sectorMat_apply, Pi.single_apply]

theorem sectorMat_adj_mulVec_single {N : ℕ} (sort : Fin N → σ) (τ : F.Tup sort) :
    (F.sectorMat sort)ᴴ *ᵥ Pi.single (F.sectorEmb sort τ) 1 = Pi.single τ 1 := by
  rw [mulVec_single_one]
  funext x
  rw [conjTranspose_apply, sectorMat_apply, Pi.single_apply]
  have : F.sectorEmb sort τ = F.sectorEmb sort x ↔ x = τ :=
    (F.sectorEmb_injective sort).eq_iff.trans eq_comm
  by_cases e : x = τ <;> simp [this, e]

theorem sectorEmb_moveTup {N : ℕ} (sort : Fin N → σ) (g : SlotPerm (F.slotCount sort)) (τ : F.Tup sort) :
    F.sectorEmb sort (moveTup F sort g τ) = fun i => F.sectorEmb sort τ ((slotPerm sort g).symm i) := by
  funext i
  exact Sigma.ext (sort_slotPerm_symm F sort g i).symm (cast_heq _ _)

/-- **The slot exchange moves the tuples.** -/
theorem slotExchange_mulVec_single (h : FusedMono F) {N : ℕ} (sort : Fin N → σ) (g : SlotPerm (F.slotCount sort))
    (τ : F.Tup sort) :
    F.slotExchange sort g *ᵥ Pi.single τ 1 = Pi.single (moveTup F sort g τ) 1 := by
  rw [slotExchange, ← mulVec_mulVec, ← mulVec_mulVec, sectorMat_mulVec_single F, fusedExchangeOn_eq_permMat F h,
    permMat_mulVec_single F, ← sectorEmb_moveTup F, sectorMat_adj_mulVec_single F]

/-- (1e) -/
theorem monoSlotExchange : MonoSlotExchange F := by
  intro h N sort g τ
  exact ⟨1, by simp, by rw [one_smul, slotExchange_mulVec_single F h]⟩

/-! ## The carrier blocks -/

/-- (1g) -/
theorem monoBlocksCommute : MonoBlocksCommute F := by
  intro h Y _ _ P a b c d _ _
  have br := F.fusedPass_braid P a b c d
  simp only [passageBlock_fusedPass, fusedCross_eq_swap F h, ite_smul, one_smul, zero_smul] at br
  rw [Finset.sum_eq_single (b, d), Finset.sum_eq_single (c, a)] at br
  · simpa using br
  all_goals first
    | (intro i _ hi
       split_ifs with e
       · exfalso
         apply hi
         first
           | exact e
           | (simp only [Prod.mk.injEq] at e; exact Prod.ext e.2.symm e.1.symm)
       · rfl)
    | simp

end Generic

end SymPlGH.Paper.MonoFrame
