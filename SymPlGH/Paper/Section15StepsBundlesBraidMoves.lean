module

public import SymPlGH.Paper.Section15StepsBundlesBraidBlock

/-!
# Section 15.11, Lemma 15.59: renumberings of the lists extended by further lists

A renumbering `β : 𝒩_A → 𝒩_B` of the lists that is natural for the passages of the wires through the lists extends to
the lists with further numbers, on either side: `β ⊗ 1 : 𝒩_A ⊗ 𝒲 → 𝒩_B ⊗ 𝒲` (`sufExt`) and
`1 ⊗ β : 𝒵 ⊗ 𝒩_A → 𝒵 ⊗ 𝒩_B` (`preExt`), read through the joins of tuples. Both are again unitary, carry the unit and
the product (the further lists cross the renumbered ones naturally), and are natural for the passages of all wires.
The **front swap** of two numbers is the block braid of the two single numbers, extended by the remaining lists.

* `sufExt` with `sufExt_apply`, `sufExt_iso`, `sufExt_coiso`, `sufExt_unit`, `sufExt_mul`, `sufExt_pass`,
  `sufExt_appendedConst`, `sufExt_tail`;
* `preExt` with `preExt_apply`, `preExt_iso`, `preExt_coiso`, `preExt_unit`, `preExt_mul`, `preExt_pass`,
  `preExt_head`, `preExt_tail`;
* `tailCross_eq_listRhoPass`: the crossing of two blocks in the product is the passage of a carrier of tuples;
* `blockBraid_prependedConst`: the block braid on elements constant on the first block.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Opened
open SymPlGH.Paper.Section15 (tupCarrier)
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section Sums

variable {α₁ α₂ α₃ M : Type} [Fintype α₁] [Fintype α₂] [Fintype α₃] [AddCommMonoid M]

theorem brd_sum3_last (g : α₁ → α₂ → α₃ → M) : ∑ a, ∑ b, ∑ c, g a b c = ∑ b, ∑ c, ∑ a, g a b c := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_comm]

end Sums

section Cross

variable (F : CodeFamily Bool) {N P : ℕ} (s : Fin N → Bool) (t : Fin P → Bool)

/-- **The crossing of the tuples on `t` through those on `s`** (in the product of the lists on `s` then `t`) **is the
passage of the tuples on `t`, as a carrier, through the list wire `s`.** -/
theorem tailCross_eq_listRhoPass (w h : F.Tup s) (A C : F.Tup t) :
    F.tailCross t s w h A C = listRhoPass F s (tupCarrier F t) (w, A) (C, h) := by
  rw [tailCross_eq_blockPass, listRhoPass, conjTranspose_apply]

end Cross

section CrossBraid

variable (F : CodeFamily Bool) {N : ℕ} (s t : Fin N → Bool)

/-- **The block braid on elements constant on the first block**: they go to the same elements on the second block. -/
theorem blockBraid_prependedConst (u : F.Tup t → ℂ) :
    blockBraid F s t *ᵥ (fun Z => u (F.tupSplit t s Z).2) = fun Z => u (F.tupSplit s t Z).1 := by
  funext Z
  obtain ⟨⟨b', a'⟩, rfl⟩ := (F.tupJoinEquiv s t).surjective Z
  simp only [Matrix.mulVec, dotProduct, CodeFamily.tupJoinEquiv_apply, CodeFamily.tupSplit_tupJoin]
  rw [F.sum_tupJoin t s]
  simp only [blockBraid_apply F s t, CodeFamily.tupSplit_tupJoin]
  rw [Finset.sum_comm]
  have hr := SymPlGH.Evaluation.Frames.cableBlocks_rowSum (fun i => (tupCarrier F t).pass (s i))
    (fun i => ((tupCarrier F t).magic (s i)).rowSum) a'
  have e : ∀ b : F.Tup t, ∑ a : F.Tup s, listBlockPass F s t (b', a') (a, b) * u b =
      (if b' = b then (1 : ℂ) else 0) * u b := by
    intro b
    rw [← Finset.sum_mul]
    congr 1
    have := congrFun (congrFun hr b') b
    rw [Matrix.sum_apply, Matrix.one_apply] at this
    exact this
  simp only [e, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]

end CrossBraid

section Suffix

variable (F : CodeFamily Bool) {n m : ℕ} {sA sB : Fin n → Bool}

/-- **A renumbering of the lists beside further lists** `β ⊗ 1 : 𝒩_A ⊗ 𝒲 → 𝒩_B ⊗ 𝒲`. -/
def sufExt (β : Matrix (F.Tup sB) (F.Tup sA) ℂ) (w : Fin m → Bool) :
    Matrix (F.Tup (CodeFamily.appendSort w sB)) (F.Tup (CodeFamily.appendSort w sA)) ℂ :=
  (β ⊗ₖ (1 : Matrix (F.Tup w) (F.Tup w) ℂ)).submatrix (F.tupJoinEquiv w sB).symm (F.tupJoinEquiv w sA).symm

variable {F} (β : Matrix (F.Tup sB) (F.Tup sA) ℂ) (w : Fin m → Bool)

theorem sufExt_apply (z' : F.Tup sB) (zt' : F.Tup w) (z : F.Tup sA) (zt : F.Tup w) :
    sufExt F β w (F.tupJoin w sB z' zt') (F.tupJoin w sA z zt) = β z' z * (if zt' = zt then 1 else 0) := by
  show (β ⊗ₖ (1 : Matrix (F.Tup w) (F.Tup w) ℂ)) ((F.tupJoinEquiv w sB).symm (F.tupJoinEquiv w sB (z', zt')))
    ((F.tupJoinEquiv w sA).symm (F.tupJoinEquiv w sA (z, zt))) = _
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply, kroneckerMap_apply, Matrix.one_apply]

theorem sufExt_iso (hiso : βᴴ * β = 1) : (sufExt F β w)ᴴ * sufExt F β w = 1 := by
  rw [sufExt, conjTranspose_submatrix, submatrix_mul_equiv, conjTranspose_kronecker, conjTranspose_one,
    ← mul_kronecker_mul, hiso, Matrix.one_mul, one_kronecker_one, submatrix_one_equiv]

theorem sufExt_coiso (hco : β * βᴴ = 1) : sufExt F β w * (sufExt F β w)ᴴ = 1 := by
  rw [sufExt, conjTranspose_submatrix, submatrix_mul_equiv, conjTranspose_kronecker, conjTranspose_one,
    ← mul_kronecker_mul, hco, Matrix.one_mul, one_kronecker_one, submatrix_one_equiv]

/-- **The extension on elements constant on the further numbers** is the renumbering of the restriction. -/
theorem sufExt_appendedConst (v : F.Tup sA → ℂ) :
    sufExt F β w *ᵥ F.appendedConst w sA v = F.appendedConst w sB (β *ᵥ v) := by
  funext Z
  obtain ⟨⟨z', zt'⟩, rfl⟩ := (F.tupJoinEquiv w sB).surjective Z
  simp only [Matrix.mulVec, dotProduct, CodeFamily.tupJoinEquiv_apply]
  rw [F.sum_tupJoin w sA]
  simp only [sufExt_apply, CodeFamily.appendedConst, CodeFamily.tupSplit_tupJoin]
  refine Finset.sum_congr rfl fun z _ => ?_
  simp only [mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]

/-- **The extension fixes the elements constant on the renumbered numbers** when `β` carries the unit. -/
theorem sufExt_tail (hu : β *ᵥ F.frameUnit sA = F.frameUnit sB) (u : F.Tup w → ℂ) :
    sufExt F β w *ᵥ (fun Z => u (F.tupSplit w sA Z).2) = fun Z => u (F.tupSplit w sB Z).2 := by
  funext Z
  obtain ⟨⟨z', zt'⟩, rfl⟩ := (F.tupJoinEquiv w sB).surjective Z
  simp only [Matrix.mulVec, dotProduct, CodeFamily.tupJoinEquiv_apply]
  rw [F.sum_tupJoin w sA]
  simp only [sufExt_apply, CodeFamily.tupSplit_tupJoin]
  have h1 := congrFun hu z'
  simp only [Matrix.mulVec, dotProduct, CodeFamily.frameUnit, mul_one] at h1
  have e : ∀ z : F.Tup sA, ∑ zt : F.Tup w, β z' z * (if zt' = zt then 1 else 0) * u zt = β z' z * u zt' := by
    intro z
    simp only [mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  simp only [e, ← Finset.sum_mul, h1, one_mul]

theorem sufExt_unit (hu : β *ᵥ F.frameUnit sA = F.frameUnit sB) :
    sufExt F β w *ᵥ F.frameUnit (CodeFamily.appendSort w sA) = F.frameUnit (CodeFamily.appendSort w sB) :=
  sufExt_tail β w hu (fun _ => 1)

/-- **The extension carries the product** when `β` does and is natural for the passage of the further tuples. -/
theorem sufExt_mul (hmul : β * F.frameMul sA = F.frameMul sB * (β ⊗ₖ β))
    (hnat : CommutesPass (listRhoPass F sA (tupCarrier F w)) (listRhoPass F sB (tupCarrier F w)) β) :
    sufExt F β w * F.frameMul (CodeFamily.appendSort w sA) =
      F.frameMul (CodeFamily.appendSort w sB) * (sufExt F β w ⊗ₖ sufExt F β w) := by
  have hM : ∀ (z' : F.Tup sB) (x v : F.Tup sA), ∑ z, β z' z * F.frameMul sA z (x, v) =
      ∑ p, ∑ v', F.frameMul sB z' (p, v') * (β p x * β v' v) := by
    intro z' x v
    have h := congrFun (congrFun hmul z') (x, v)
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply] at h
    exact h
  have hN : ∀ (v' : F.Tup sB) (A xt : F.Tup w) (y : F.Tup sA),
      ∑ v, β v' v * listRhoPass F sA (tupCarrier F w) (v, A) (xt, y) =
        ∑ q, listRhoPass F sB (tupCarrier F w) (v', A) (xt, q) * β q y := by
    intro v' A xt y
    have h := congrFun (congrFun hnat (v', A)) (xt, y)
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply, ite_mul, one_mul,
      zero_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true] at h
    rw [Fintype.sum_eq_single xt (fun x hx => by simp [hx])] at h
    simp only [if_true] at h
    exact h.symm
  ext Z XY
  obtain ⟨X, Y⟩ := XY
  obtain ⟨⟨z', zt'⟩, rfl⟩ := (F.tupJoinEquiv w sB).surjective Z
  obtain ⟨⟨x, xt⟩, rfl⟩ := (F.tupJoinEquiv w sA).surjective X
  obtain ⟨⟨y, yt⟩, rfl⟩ := (F.tupJoinEquiv w sA).surjective Y
  simp only [CodeFamily.tupJoinEquiv_apply]
  rw [Matrix.mul_apply, F.sum_tupJoin w sA, Matrix.mul_apply, Fintype.sum_prod_type, F.sum_tupJoin w sB]
  simp only [F.sum_tupJoin w sB, sufExt_apply, kroneckerMap_apply, F.frameMul_appendSort w sA,
    F.frameMul_appendSort w sB, tailCross_eq_listRhoPass F sA w, tailCross_eq_listRhoPass F sB w]
  have L : ∀ z : F.Tup sA, (∑ zt : F.Tup w, (β z' z * if zt' = zt then 1 else 0) *
      ∑ v, ∑ A, F.frameMul sA z (x, v) * listRhoPass F sA (tupCarrier F w) (v, A) (xt, y) * F.frameMul w zt (A, yt)) =
      β z' z * ∑ v, ∑ A, F.frameMul sA z (x, v) * listRhoPass F sA (tupCarrier F w) (v, A) (xt, y) * F.frameMul w zt' (A, yt) := by
    intro z
    simp only [mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  have R : ∀ p : F.Tup sB, (∑ pt : F.Tup w, ∑ q : F.Tup sB, ∑ qt : F.Tup w,
      (∑ v', ∑ A, F.frameMul sB z' (p, v') * listRhoPass F sB (tupCarrier F w) (v', A) (pt, q) * F.frameMul w zt' (A, qt)) *
        ((β p x * if pt = xt then 1 else 0) * (β q y * if qt = yt then 1 else 0))) =
      ∑ q, (∑ v', ∑ A, F.frameMul sB z' (p, v') * listRhoPass F sB (tupCarrier F w) (v', A) (xt, q) * F.frameMul w zt' (A, yt)) *
        (β p x * β q y) := by
    intro p
    rw [Fintype.sum_eq_single xt (fun pt hp => by simp [hp])]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [Fintype.sum_eq_single yt (fun qt hq => by simp [hq])]
    simp
  simp only [L, R]
  calc (∑ z, β z' z * ∑ v, ∑ A, F.frameMul sA z (x, v) * listRhoPass F sA (tupCarrier F w) (v, A) (xt, y) * F.frameMul w zt' (A, yt))
      = ∑ p, ∑ v', ∑ A, F.frameMul sB z' (p, v') * β p x * (∑ v, β v' v * listRhoPass F sA (tupCarrier F w) (v, A) (xt, y)) *
          F.frameMul w zt' (A, yt) := by
        have e : (∑ z, β z' z * ∑ v, ∑ A, F.frameMul sA z (x, v) * listRhoPass F sA (tupCarrier F w) (v, A) (xt, y) * F.frameMul w zt' (A, yt)) =
            ∑ v, ∑ A, (∑ z, β z' z * F.frameMul sA z (x, v)) * listRhoPass F sA (tupCarrier F w) (v, A) (xt, y) * F.frameMul w zt' (A, yt) := by
          simp only [Finset.mul_sum, Finset.sum_mul]
          rw [brd_sum3_last]
          refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun A _ => Finset.sum_congr rfl fun z _ => ?_
          ring
        rw [e]
        simp only [hM, Finset.mul_sum, Finset.sum_mul]
        rw [brd_sum4]
        refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun v' _ =>
          Finset.sum_congr rfl fun A _ => Finset.sum_congr rfl fun v _ => ?_
        ring
    _ = ∑ p, ∑ v', ∑ A, F.frameMul sB z' (p, v') * β p x * (∑ q, listRhoPass F sB (tupCarrier F w) (v', A) (xt, q) * β q y) *
          F.frameMul w zt' (A, yt) := by simp only [hN]
    _ = _ := by
        refine Finset.sum_congr rfl fun p _ => ?_
        simp only [Finset.mul_sum, Finset.sum_mul]
        conv_rhs => rw [brd_sum3_last]
        refine Finset.sum_congr rfl fun v' _ => Finset.sum_congr rfl fun A _ => Finset.sum_congr rfl fun q _ => ?_
        ring


/-- **The extension is natural for the passage of a wire** when `β` is. -/
theorem sufExt_pass {Y : Type} [Fintype Y] [DecidableEq Y] (P : F.Carrier Y)
    (hP : CommutesPass (listRhoPass F sA P) (listRhoPass F sB P) β) :
    CommutesPass (listRhoPass F (CodeFamily.appendSort w sA) P) (listRhoPass F (CodeFamily.appendSort w sB) P)
      (sufExt F β w) := by
  rw [listRhoPass_appendSort F P sA w, listRhoPass_appendSort F P sB w]
  exact commutesPass_submatrix (CommutesPass.passKron hP CommutesPass.passOne) (F.tupJoinEquiv w sA).symm
    (F.tupJoinEquiv w sB).symm

end Suffix

section Prefix

variable (F : CodeFamily Bool) {n m : ℕ} {sA sB : Fin n → Bool}

/-- **A renumbering of the lists after further lists** `1 ⊗ β : 𝒵 ⊗ 𝒩_A → 𝒵 ⊗ 𝒩_B`. -/
def preExt (z : Fin m → Bool) (β : Matrix (F.Tup sB) (F.Tup sA) ℂ) :
    Matrix (F.Tup (CodeFamily.appendSort sB z)) (F.Tup (CodeFamily.appendSort sA z)) ℂ :=
  ((1 : Matrix (F.Tup z) (F.Tup z) ℂ) ⊗ₖ β).submatrix (F.tupJoinEquiv sB z).symm (F.tupJoinEquiv sA z).symm

variable {F} (z : Fin m → Bool) (β : Matrix (F.Tup sB) (F.Tup sA) ℂ)

theorem preExt_apply (c' : F.Tup z) (a' : F.Tup sB) (c : F.Tup z) (a : F.Tup sA) :
    preExt F z β (F.tupJoin sB z c' a') (F.tupJoin sA z c a) = (if c' = c then 1 else 0) * β a' a := by
  show ((1 : Matrix (F.Tup z) (F.Tup z) ℂ) ⊗ₖ β) ((F.tupJoinEquiv sB z).symm (F.tupJoinEquiv sB z (c', a')))
    ((F.tupJoinEquiv sA z).symm (F.tupJoinEquiv sA z (c, a))) = _
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply, kroneckerMap_apply, Matrix.one_apply]

theorem preExt_iso (hiso : βᴴ * β = 1) : (preExt F z β)ᴴ * preExt F z β = 1 := by
  rw [preExt, conjTranspose_submatrix, submatrix_mul_equiv, conjTranspose_kronecker, conjTranspose_one,
    ← mul_kronecker_mul, hiso, Matrix.one_mul, one_kronecker_one, submatrix_one_equiv]

theorem preExt_coiso (hco : β * βᴴ = 1) : preExt F z β * (preExt F z β)ᴴ = 1 := by
  rw [preExt, conjTranspose_submatrix, submatrix_mul_equiv, conjTranspose_kronecker, conjTranspose_one,
    ← mul_kronecker_mul, hco, Matrix.one_mul, one_kronecker_one, submatrix_one_equiv]

/-- **The extension renumbers the elements constant on the further numbers.** -/
theorem preExt_tail (v : F.Tup sA → ℂ) :
    preExt F z β *ᵥ (fun Z => v (F.tupSplit sA z Z).2) = fun Z => (β *ᵥ v) (F.tupSplit sB z Z).2 := by
  funext Z
  obtain ⟨⟨c', a'⟩, rfl⟩ := (F.tupJoinEquiv sB z).surjective Z
  simp only [Matrix.mulVec, dotProduct, CodeFamily.tupJoinEquiv_apply]
  rw [F.sum_tupJoin sA z]
  simp only [preExt_apply, CodeFamily.tupSplit_tupJoin, ite_mul, one_mul, zero_mul]
  rw [Fintype.sum_eq_single c' (fun c hc => by simp [Ne.symm hc])]
  simp only [if_true]

/-- **The extension fixes the elements constant on the renumbered numbers** when `β` carries the unit. -/
theorem preExt_head (hu : β *ᵥ F.frameUnit sA = F.frameUnit sB) (u : F.Tup z → ℂ) :
    preExt F z β *ᵥ (fun Z => u (F.tupSplit sA z Z).1) = fun Z => u (F.tupSplit sB z Z).1 := by
  funext Z
  obtain ⟨⟨c', a'⟩, rfl⟩ := (F.tupJoinEquiv sB z).surjective Z
  simp only [Matrix.mulVec, dotProduct, CodeFamily.tupJoinEquiv_apply]
  rw [F.sum_tupJoin sA z]
  simp only [preExt_apply, CodeFamily.tupSplit_tupJoin]
  have h1 := congrFun hu a'
  simp only [Matrix.mulVec, dotProduct, CodeFamily.frameUnit, mul_one] at h1
  simp only [ite_mul, one_mul, zero_mul]
  rw [Fintype.sum_eq_single c' (fun c hc => by simp [Ne.symm hc])]
  simp only [if_true, ← Finset.sum_mul, h1, one_mul]

theorem preExt_unit (hu : β *ᵥ F.frameUnit sA = F.frameUnit sB) :
    preExt F z β *ᵥ F.frameUnit (CodeFamily.appendSort sA z) = F.frameUnit (CodeFamily.appendSort sB z) :=
  preExt_head z β hu (fun _ => 1)

/-- **The extension is natural for the passage of a wire** when `β` is. -/
theorem preExt_pass {Y : Type} [Fintype Y] [DecidableEq Y] (P : F.Carrier Y)
    (hP : CommutesPass (listRhoPass F sA P) (listRhoPass F sB P) β) :
    CommutesPass (listRhoPass F (CodeFamily.appendSort sA z) P) (listRhoPass F (CodeFamily.appendSort sB z) P)
      (preExt F z β) := by
  rw [listRhoPass_appendSort F P z sA, listRhoPass_appendSort F P z sB]
  exact commutesPass_submatrix (CommutesPass.passKron CommutesPass.passOne hP) (F.tupJoinEquiv sA z).symm
    (F.tupJoinEquiv sB z).symm

/-- A renumbering natural for the passages of the lines of the codes is natural for the codes as a map of the
carriers of tuples. -/
theorem tupCarrier_hom_of_pass (hl : ∀ r, CommutesPass (listRhoPass F sA (F.lineCarrier r))
    (listRhoPass F sB (F.lineCarrier r)) β) :
    CodeFamily.Carrier.Hom (tupCarrier F sA) (tupCarrier F sB) β := by
  intro r a b
  exact (commutesPass_iff_block _ _ _).1 (hl r) a b

/-- **The renumbering is natural for the passage of the tuples, as a carrier, through further lists.** -/
theorem listRhoPass_tupCarrier_natural (hiso : βᴴ * β = 1) (hco : β * βᴴ = 1)
    (hl : ∀ r, CommutesPass (listRhoPass F sA (F.lineCarrier r)) (listRhoPass F sB (F.lineCarrier r)) β)
    (v : F.Tup z) (A' : F.Tup sB) (xa : F.Tup sA) (y : F.Tup z) :
    ∑ A, β A' A * listRhoPass F z (tupCarrier F sA) (v, A) (xa, y) =
      ∑ xb, listRhoPass F z (tupCarrier F sB) (v, A') (xb, y) * β xb xa := by
  have hc := cableBlocks_hom (tupCarrier_hom_of_pass β hl) z y v
  have hadj : (cableBlocks (fun i => (tupCarrier F sB).pass (z i)) y v)ᴴ * β =
      β * (cableBlocks (fun i => (tupCarrier F sA).pass (z i)) y v)ᴴ := by
    have e := congrArg Matrix.conjTranspose hc
    rw [conjTranspose_mul, conjTranspose_mul] at e
    calc (cableBlocks (fun i => (tupCarrier F sB).pass (z i)) y v)ᴴ * β
        = β * (βᴴ * (cableBlocks (fun i => (tupCarrier F sB).pass (z i)) y v)ᴴ) * β := by
          rw [← Matrix.mul_assoc β, hco, Matrix.one_mul]
      _ = β * ((cableBlocks (fun i => (tupCarrier F sA).pass (z i)) y v)ᴴ * βᴴ) * β := by rw [e]
      _ = _ := by rw [Matrix.mul_assoc, Matrix.mul_assoc, hiso, Matrix.mul_one]
  have h := congrFun (congrFun hadj A') xa
  simp only [Matrix.mul_apply, conjTranspose_apply] at h
  simp only [listRhoPass, conjTranspose_apply]
  change ∑ A, β A' A * star (cableBlocks (fun i => (tupCarrier F sA).pass (z i)) y v xa A) =
    ∑ xb, star (cableBlocks (fun i => (tupCarrier F sB).pass (z i)) y v xb A') * β xb xa
  rw [h]

/-- **The extension carries the product** when `β` does and is natural for the passages of the lines of the codes. -/
theorem preExt_mul (hiso : βᴴ * β = 1) (hco : β * βᴴ = 1) (hmul : β * F.frameMul sA = F.frameMul sB * (β ⊗ₖ β))
    (hl : ∀ r, CommutesPass (listRhoPass F sA (F.lineCarrier r)) (listRhoPass F sB (F.lineCarrier r)) β) :
    preExt F z β * F.frameMul (CodeFamily.appendSort sA z) =
      F.frameMul (CodeFamily.appendSort sB z) * (preExt F z β ⊗ₖ preExt F z β) := by
  have hM : ∀ (a' : F.Tup sB) (A ya : F.Tup sA), ∑ a, β a' a * F.frameMul sA a (A, ya) =
      ∑ A', ∑ ya', F.frameMul sB a' (A', ya') * (β A' A * β ya' ya) := by
    intro a' A ya
    have h := congrFun (congrFun hmul a') (A, ya)
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply] at h
    exact h
  have hH := listRhoPass_tupCarrier_natural z β hiso hco hl
  ext Z XY
  obtain ⟨X, Y⟩ := XY
  obtain ⟨⟨c', a'⟩, rfl⟩ := (F.tupJoinEquiv sB z).surjective Z
  obtain ⟨⟨x, xa⟩, rfl⟩ := (F.tupJoinEquiv sA z).surjective X
  obtain ⟨⟨y, ya⟩, rfl⟩ := (F.tupJoinEquiv sA z).surjective Y
  simp only [CodeFamily.tupJoinEquiv_apply]
  rw [Matrix.mul_apply, F.sum_tupJoin sA z, Matrix.mul_apply, Fintype.sum_prod_type, F.sum_tupJoin sB z]
  simp only [F.sum_tupJoin sB z, preExt_apply, kroneckerMap_apply, F.frameMul_appendSort sA z,
    F.frameMul_appendSort sB z, tailCross_eq_listRhoPass F z sA, tailCross_eq_listRhoPass F z sB]
  have L : (∑ c : F.Tup z, ∑ a : F.Tup sA, ((if c' = c then 1 else 0) * β a' a) *
      ∑ v, ∑ A, F.frameMul z c (x, v) * listRhoPass F z (tupCarrier F sA) (v, A) (xa, y) * F.frameMul sA a (A, ya)) =
      ∑ a, β a' a * ∑ v, ∑ A, F.frameMul z c' (x, v) * listRhoPass F z (tupCarrier F sA) (v, A) (xa, y) * F.frameMul sA a (A, ya) := by
    rw [Fintype.sum_eq_single c' (fun c hc => by simp [Ne.symm hc])]
    simp
  have R : (∑ p : F.Tup z, ∑ pb : F.Tup sB, ∑ q : F.Tup z, ∑ qb : F.Tup sB,
      (∑ v, ∑ A', F.frameMul z c' (p, v) * listRhoPass F z (tupCarrier F sB) (v, A') (pb, q) * F.frameMul sB a' (A', qb)) *
        (((if p = x then 1 else 0) * β pb xa) * ((if q = y then 1 else 0) * β qb ya))) =
      ∑ pb, ∑ qb, (∑ v, ∑ A', F.frameMul z c' (x, v) * listRhoPass F z (tupCarrier F sB) (v, A') (pb, y) * F.frameMul sB a' (A', qb)) *
        (β pb xa * β qb ya) := by
    rw [Fintype.sum_eq_single x (fun p hp => by simp [hp])]
    refine Finset.sum_congr rfl fun pb _ => ?_
    rw [Fintype.sum_eq_single y (fun q hq => by simp [hq])]
    simp
  rw [L, R]
  calc (∑ a, β a' a * ∑ v, ∑ A, F.frameMul z c' (x, v) * listRhoPass F z (tupCarrier F sA) (v, A) (xa, y) * F.frameMul sA a (A, ya))
      = ∑ v, ∑ A', ∑ ya', F.frameMul z c' (x, v) * F.frameMul sB a' (A', ya') * β ya' ya *
          (∑ A, β A' A * listRhoPass F z (tupCarrier F sA) (v, A) (xa, y)) := by
        have e : (∑ a, β a' a * ∑ v, ∑ A, F.frameMul z c' (x, v) * listRhoPass F z (tupCarrier F sA) (v, A) (xa, y) * F.frameMul sA a (A, ya)) =
            ∑ v, ∑ A, F.frameMul z c' (x, v) * listRhoPass F z (tupCarrier F sA) (v, A) (xa, y) * ∑ a, β a' a * F.frameMul sA a (A, ya) := by
          simp only [Finset.mul_sum]
          rw [brd_sum3_last]
          refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun A _ => Finset.sum_congr rfl fun a _ => ?_
          ring
        rw [e]
        simp only [hM, Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [brd_sum3_last]
        refine Finset.sum_congr rfl fun A' _ => Finset.sum_congr rfl fun ya' _ => Finset.sum_congr rfl fun A _ => ?_
        ring
    _ = ∑ v, ∑ A', ∑ ya', F.frameMul z c' (x, v) * F.frameMul sB a' (A', ya') * β ya' ya *
          (∑ xb, listRhoPass F z (tupCarrier F sB) (v, A') (xb, y) * β xb xa) := by simp only [hH]
    _ = _ := by
        simp only [Finset.mul_sum, Finset.sum_mul]
        conv_rhs => rw [brd_sum4]
        refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun A' _ =>
          Finset.sum_congr rfl fun ya' _ => Finset.sum_congr rfl fun xb _ => ?_
        ring

end Prefix

end SymPlGH.Paper.Section15Steps
