module

public import SymPlGH.Paper.Section15StepsBundlesCoarseCrossYB
public import SymPlGH.Paper.Section15StepsBundlesEqual
public import SymPlGH.Paper.Section15StepsBundlesLongerFree

/-!
# Section 15.11, Lemma 15.59 over `𝒪`: the part of `𝒪 ⊗ X̲` where the labels of the bundle are the entries of the list

Over the list algebra `𝒪` of one number of each kind (the functions on the pairs of coarse classes), the part of
`𝒪 ⊗ X̲` on which the labels of a bimodule `X̲` are the entries of the list is the range of the isometry

  `w(x) = ∑_q e_q ⊗ l(e_q) x`

(`baseW`). It carries the left action of `𝒪` on `X̲` to that on `𝒪 ⊗ X̲`. For the strings `𝒪 ⊗ T` it is the copying
of the list, it is natural for the codes and it carries the right action to the right action through the passage of
`𝒪` through `𝒪 ⊗ T`; a realisation `ρ : X̲ → 𝒪 ⊗ T` carries these two facts to `X̲` (proof of Lemma 15.59).

* `tailCross_self_bundle`: the crossing of the lists of `𝒪` through themselves fixes the copying;
* `baseW`, `baseW_iso`, `baseW_left`;
* `baseW_string_eq`, `baseW_string_hom`, `baseW_string_right`: the copying of the lists of the strings;
* `baseW_hom_of_real`, `baseW_right_of_real`: the same for a bimodule with a realisation.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Opened
open SymPlGH.Paper.Section15 (tupCarrier)
open SymPlGH.Evaluation.Odd.Structure (leftMulM rightMulM rightActM)
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section Base

variable {F : CodeFamily Bool} (hM : MixedLiteral F)

/-- The cable of the passages of the two numbers of `𝒪`. -/
theorem cableBlocks_bundle {Y : Type} [Fintype Y] [DecidableEq Y] (pass : ∀ s, Matrix (Y × F.X s) (F.X s × Y) ℂ)
    (a c : F.Tup bundleSort) :
    cableBlocks (fun i => pass (bundleSort i)) a c =
      passageBlock (pass false) (a 0) (c 0) * passageBlock (pass true) (a 1) (c 1) := by
  rw [F.cableBlocks_head bundleSort pass a c]
  simp only [cableBlocks, List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, Matrix.mul_one]
  rfl

include hM in
/-- **The crossing of the lists of `𝒪` through themselves**, slot by slot: the two coarse codes cross each other by the
exchange. -/
theorem tailCross_bundle_bundle (w y zt xt : F.Tup bundleSort) :
    F.tailCross bundleSort bundleSort w y zt xt =
      passageBlock (F.cross false false) (zt 0) (xt 0) (w 0) (y 0) *
        passageBlock (F.cross true true) (zt 1) (xt 1) (w 1) (y 1) := by
  rw [F.tailCross_succ]
  simp only [F.tailCross_succ, CodeFamily.tailCross]
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  have h0 := cableBlocks_bundle (F := F) (fun r => F.cross r (bundleSort 0))
  have h1 := cableBlocks_bundle (F := F) (fun r => F.cross r (Fin.tail bundleSort 0))
  simp only [h0, h1]
  have e10 : passageBlock (F.cross true (bundleSort 0)) = fun a b : F.X true => if a = b then (1 : Matrix (F.X false)
      (F.X false) ℂ) else 0 := by
    funext a b; exact hM true false (by decide) a b
  have e01 : passageBlock (F.cross false (Fin.tail bundleSort 0)) = fun a b : F.X false => if a = b then
      (1 : Matrix (F.X true) (F.X true) ℂ) else 0 := by
    funext a b; exact hM false true (by decide) a b
  simp only [e10, e01]
  have hA0 : (Function.update xt 0 (zt 0)) 0 = zt 0 := Function.update_self _ _ _
  have hA1 : (Function.update xt 0 (zt 0)) 1 = xt 1 := Function.update_of_ne (by decide) _ _
  rw [Finset.sum_eq_single (Function.update xt 0 (zt 0))]
  · split_ifs with h1 h0
    · simp only [hA0, hA1]
      erw [Matrix.mul_one, Matrix.one_mul]
      rfl
    · exact absurd hA0.symm h0
    · exact absurd hA1 h1
    · exact absurd hA1 h1
  · intro A _ hA
    split_ifs with h1 h0
    · exact absurd (bundleTup_ext _ _ (by rw [hA0]; exact h0.symm) (by rw [hA1]; exact h1)) hA
    · exact mul_eq_zero_of_right _ (by erw [Matrix.zero_mul]; rfl)
    · exact mul_eq_zero_of_left (by erw [Matrix.mul_zero]; rfl) _
    · exact mul_eq_zero_of_right _ (by erw [Matrix.zero_mul]; rfl)
  · simp

theorem bundleTup_eq_iff (k c : F.Tup bundleSort) : k = c ↔ k 0 = c 0 ∧ k 1 = c 1 :=
  ⟨fun h => h ▸ ⟨rfl, rfl⟩, fun h => bundleTup_ext _ _ h.1 h.2⟩

include hM in
/-- **The lists of `𝒪` cross themselves fixing the copying**: `tailCross(c, k; H, c) = [k = c ∧ H = c]`. -/
theorem tailCross_self_bundle (c k H : F.Tup bundleSort) :
    F.tailCross bundleSort bundleSort c k H c = if k = c ∧ H = c then 1 else 0 := by
  have e0 : passageBlock (F.cross false false) (H 0) (c 0) (c 0) (k 0) = if H 0 = c 0 ∧ k 0 = c 0 then 1 else 0 :=
    passageBlock_self_diag F false (H 0) (c 0) (k 0)
  have e1 : passageBlock (F.cross true true) (H 1) (c 1) (c 1) (k 1) = if H 1 = c 1 ∧ k 1 = c 1 then 1 else 0 :=
    passageBlock_self_diag F true (H 1) (c 1) (k 1)
  rw [tailCross_bundle_bundle hM, e0, e1]
  by_cases hc : k = c ∧ H = c
  · obtain ⟨rfl, rfl⟩ := hc
    rw [if_pos ⟨rfl, rfl⟩, if_pos ⟨rfl, rfl⟩, if_pos ⟨rfl, rfl⟩, one_mul]
  · have hn : ¬ (H 0 = c 0 ∧ k 0 = c 0) ∨ ¬ (H 1 = c 1 ∧ k 1 = c 1) := by
      by_contra hn
      push_neg at hn
      exact hc ⟨bundleTup_ext _ _ hn.1.2 hn.2.2, bundleTup_ext _ _ hn.1.1 hn.2.1⟩
    rw [if_neg hc]
    rcases hn with h | h
    · rw [if_neg h, zero_mul]
    · rw [if_neg h, mul_zero]

include hM in
/-- The left multiplication by a point of `𝒪` is the projection onto it. -/
theorem listLeft_single_bundle (q k k' : F.Tup bundleSort) :
    listLeft F bundleSort (Pi.single q 1) k k' = if k = q ∧ k' = q then 1 else 0 := by
  simp only [listLeft, leftMulM, Matrix.of_apply, frameMul_bundleSort hM, Pi.single_apply, mul_ite, mul_one,
    mul_zero]
  rw [Finset.sum_eq_single q]
  · by_cases h1 : q = k <;> by_cases h2 : k' = k <;> simp [h1, h2, eq_comm]
  · intro b _ hb; simp [hb]
  · simp

include hM in
/-- The right action of an element of `𝒪` on `𝒪 ⊗ Y`, in entries. -/
theorem adjRight_bundle_apply {Y : Type} [Fintype Y] [DecidableEq Y] (P : F.Carrier Y) (η : F.Tup bundleSort → ℂ)
    (p : F.Tup bundleSort) (y : Y) (c : F.Tup bundleSort) (y' : Y) :
    adjRight F bundleSort P η (p, y) (c, y') =
      if c = p then ∑ b, star (F.framePassage P bundleSort (y', b) (p, y)) * η b else 0 := by
  simp only [adjRight, rightActM, Matrix.of_apply, frameMul_bundleSort hM, Matrix.conjTranspose_apply]
  rw [Finset.sum_eq_single p]
  · by_cases h : c = p <;> simp [h]
  · intro b _ hb; simp [hb, Ne.symm hb]
  · simp

end Base

section Copy

variable {F : CodeFamily Bool} (hM : MixedLiteral F) {L : Type} [Fintype L] [DecidableEq L]

/-- **The part of `𝒪 ⊗ X̲` where the labels are the entries of the list**: `x ↦ ∑_q e_q ⊗ l(e_q) x`. -/
def baseW (l : (F.Tup bundleSort → ℂ) → Matrix L L ℂ) : Matrix (F.Tup bundleSort × L) L ℂ :=
  Matrix.of fun p x => l (Pi.single p.1 1) p.2 x

theorem baseW_apply (l : (F.Tup bundleSort → ℂ) → Matrix L L ℂ) (q : F.Tup bundleSort) (y x : L) :
    baseW l (q, y) x = l (Pi.single q 1) y x := rfl

include hM in
theorem bundle_point_mul {l : (F.Tup bundleSort → ℂ) → Matrix L L ℂ} (hl : IsLeftActionOf bundleSort l)
    (q q' : F.Tup bundleSort) :
    l (Pi.single q 1) * l (Pi.single q' 1) = if q = q' then l (Pi.single q 1) else 0 := by
  rw [← hl.mul, frameProd_single_of_copying bundleSort (fun z x y => frameMul_bundleSort hM z x y)]
  split_ifs
  · rfl
  · rw [hl.expand]; simp

include hM in
/-- **`w` is an isometry.** -/
theorem baseW_iso {l : (F.Tup bundleSort → ℂ) → Matrix L L ℂ} (hl : IsLeftActionOf bundleSort l)
    (hh : ∀ q, (l (Pi.single q 1))ᴴ = l (Pi.single q 1)) : (baseW l)ᴴ * baseW l = 1 := by
  have hs : ∑ q, l (Pi.single q 1) = 1 := by
    rw [← hl.unit, hl.expand (F.frameUnit bundleSort)]; simp [CodeFamily.frameUnit]
  have e : (baseW l)ᴴ * baseW l = ∑ q, (l (Pi.single q 1))ᴴ * l (Pi.single q 1) := by
    ext x x'
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.conjTranspose_apply, baseW_apply, Matrix.sum_apply]
  rw [e]
  simp only [hh, bundle_point_mul hM hl, ite_true]
  exact hs

include hM in
theorem bundle_point_mul_elem {l : (F.Tup bundleSort → ℂ) → Matrix L L ℂ} (hl : IsLeftActionOf bundleSort l)
    (q : F.Tup bundleSort) (e : F.Tup bundleSort → ℂ) : l (Pi.single q 1) * l e = e q • l (Pi.single q 1) := by
  conv_lhs => rw [hl.expand e]
  rw [Matrix.mul_sum]
  simp only [Matrix.mul_smul, bundle_point_mul hM hl, smul_ite, smul_zero]
  rw [Finset.sum_ite_eq]
  simp

include hM in
/-- **`w` carries the left action of `𝒪` to that on `𝒪 ⊗ X̲`.** -/
theorem baseW_left {l : (F.Tup bundleSort → ℂ) → Matrix L L ℂ} (hl : IsLeftActionOf bundleSort l)
    (e : F.Tup bundleSort → ℂ) : baseW l * l e = adjLeft (Y := L) F bundleSort e * baseW l := by
  ext ⟨q, y⟩ x
  have e1 := congrFun (congrFun (bundle_point_mul_elem hM hl q e) y) x
  rw [Matrix.mul_apply] at e1
  rw [Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [baseW_apply]
  rw [e1]
  simp only [adjLeft, Matrix.kroneckerMap_apply, listLeft, leftMulM, Matrix.of_apply, frameMul_bundleSort hM,
    Matrix.one_apply, Matrix.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single q]
  · rw [Finset.sum_eq_single y]
    · rw [Finset.sum_eq_single q]
      · simp
      · intro b _ hb; simp [hb]
      · simp
    · intro b _ hb; simp [Ne.symm hb]
    · simp
  · intro b _ hb
    refine Finset.sum_eq_zero fun y' _ => ?_
    rw [Finset.sum_eq_zero]
    · simp
    · intro a _
      by_cases h : b = q
      · exact absurd h hb
      · simp [h]
  · simp

end Copy

section String

variable {F : CodeFamily Bool} (hM : MixedLiteral F) {T : Type} [Fintype T] [DecidableEq T]

include hM in
theorem baseW_string_apply (q k : F.Tup bundleSort) (t : T) (k' : F.Tup bundleSort) (t' : T) :
    baseW (adjLeft (Y := T) F bundleSort) (q, (k, t)) (k', t') = if k = q ∧ k' = q ∧ t = t' then 1 else 0 := by
  rw [baseW_apply]
  simp only [adjLeft, Matrix.kroneckerMap_apply, listLeft_single_bundle hM, Matrix.one_apply]
  by_cases h1 : k = q <;> by_cases h2 : k' = q <;> by_cases h3 : t = t' <;> simp [h1, h2, h3]

include hM in
/-- **For the strings, `w` is the copying of the list.** -/
theorem baseW_string_eq :
    baseW (adjLeft (Y := T) F bundleSort) =
      (CodeFamily.Carrier.assocMat (F.Tup bundleSort) (F.Tup bundleSort) T)ᴴ *
        ((F.frameMul bundleSort)ᴴ ⊗ₖ (1 : Matrix T T ℂ)) := by
  ext ⟨q, ⟨k, t⟩⟩ ⟨k', t'⟩
  rw [baseW_string_apply hM, Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp only [CodeFamily.Carrier.assocMat, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.kroneckerMap_apply,
    frameMul_bundleSort hM, Matrix.one_apply]
  simp only [apply_ite star, star_one, star_zero, ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero,
    ite_and]
  simp only [Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_ite_irrel,
    Finset.sum_const_zero]
  by_cases h1 : k = q <;> by_cases h2 : k' = q <;> by_cases h3 : t = t' <;> simp [h1, h2, h3, eq_comm] <;>
    exact fun h => h1 h.symm

include hM in
/-- **For the strings, `w` is natural for the codes.** -/
theorem baseW_string_hom (Q : F.Carrier T) :
    CodeFamily.Carrier.Hom ((tupCarrier F bundleSort).tensor Q)
      ((tupCarrier F bundleSort).tensor ((tupCarrier F bundleSort).tensor Q)) (baseW (adjLeft (Y := T) F bundleSort)) := by
  rw [baseW_string_eq hM]
  exact CodeFamily.Carrier.Hom.comp
    (CodeFamily.Carrier.Hom.kron (SymPlGH.Paper.Section15.frameMul_hom F bundleSort).adjoint
      (CodeFamily.Carrier.Hom.id Q))
    (CodeFamily.Carrier.Hom.assoc (tupCarrier F bundleSort) (tupCarrier F bundleSort) Q).adjoint

include hM in
/-- **For the strings, `w` carries the right action to the right action through the passage of `𝒪`.** -/
theorem baseW_string_right (Q : F.Carrier T) (η : F.Tup bundleSort → ℂ) :
    adjRight F bundleSort ((tupCarrier F bundleSort).tensor Q) η * baseW (adjLeft (Y := T) F bundleSort) =
      baseW (adjLeft (Y := T) F bundleSort) * adjRight F bundleSort Q η := by
  ext ⟨p, ⟨k, t⟩⟩ ⟨c, t'⟩
  rw [Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp only [baseW_string_apply hM, Fintype.sum_prod_type]
  simp only [mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul, ite_and]
  simp only [Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_ite_irrel,
    Finset.sum_const_zero]
  rw [adjRight_bundle_apply hM, adjRight_bundle_apply hM]
  simp only [framePassage_tensor_apply]
  have hT : ∀ H : F.Tup bundleSort, F.framePassage (tupCarrier F bundleSort) bundleSort (p, H) (p, k) =
      if k = p ∧ H = p then 1 else 0 := by
    intro H
    rw [← tailCross_self_bundle hM]
    exact (tailCross_swap_eq_blockPass F bundleSort bundleSort p k H p).symm
  by_cases hcp : c = p
  · subst hcp
    by_cases hk : k = c
    · subst hk
      simp only [ite_true, hT, and_true]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.sum_eq_single k (fun H _ hH => by simp [hH]) (by simp)]
      simp
    · simp only [ite_true, hT, hk, false_and, if_false, zero_mul, Finset.sum_const_zero, star_zero]
  · simp [hcp]

end String

section Real

variable {F : CodeFamily Bool} (hM : MixedLiteral F) {L T : Type} [Fintype L] [DecidableEq L] [Fintype T]
  [DecidableEq T] {P : F.Carrier L} {Q : F.Carrier T} {l r : (F.Tup bundleSort → ℂ) → Matrix L L ℂ}
  {ρ : Matrix (F.Tup bundleSort × T) L ℂ}

/-- A realisation carries `w` of the bimodule to `w` of the string. -/
theorem kron_real_baseW (hρl : ∀ e, ρ * l e = adjLeft (Y := T) F bundleSort e * ρ) :
    ((1 : Matrix (F.Tup bundleSort) (F.Tup bundleSort) ℂ) ⊗ₖ ρ) * baseW l = baseW (adjLeft (Y := T) F bundleSort) * ρ := by
  ext ⟨q, ⟨k, t⟩⟩ x
  have e := congrFun (congrFun (hρl (Pi.single q 1)) (k, t)) x
  have l1 : (((1 : Matrix (F.Tup bundleSort) (F.Tup bundleSort) ℂ) ⊗ₖ ρ) * baseW l) (q, (k, t)) x =
      (ρ * l (Pi.single q 1)) (k, t) x := by
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply, baseW_apply,
      ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    rw [Finset.sum_eq_single q (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
    simp [Matrix.mul_apply]
  rw [l1, e]
  rfl

/-- A map with a scalar left inverse cancels. -/
theorem kron_real_cancel {ν : ℂ} (hν : ν ≠ 0) (hg : ρᴴ * ρ = ν • 1) {Z : Type} [Fintype Z]
    {A B : Matrix (F.Tup bundleSort × L) Z ℂ}
    (h : ((1 : Matrix (F.Tup bundleSort) (F.Tup bundleSort) ℂ) ⊗ₖ ρ) * A =
      ((1 : Matrix (F.Tup bundleSort) (F.Tup bundleSort) ℂ) ⊗ₖ ρ) * B) : A = B := by
  have hl : ν⁻¹ • ((1 : Matrix (F.Tup bundleSort) (F.Tup bundleSort) ℂ) ⊗ₖ ρᴴ) *
      ((1 : Matrix (F.Tup bundleSort) (F.Tup bundleSort) ℂ) ⊗ₖ ρ) = 1 := by
    rw [Matrix.smul_mul, ← mul_kronecker_mul, hg, Matrix.mul_one, kronecker_smul, one_kronecker_one, smul_smul,
      inv_mul_cancel₀ hν, one_smul]
  calc A = (ν⁻¹ • ((1 : Matrix (F.Tup bundleSort) (F.Tup bundleSort) ℂ) ⊗ₖ ρᴴ) *
        ((1 : Matrix (F.Tup bundleSort) (F.Tup bundleSort) ℂ) ⊗ₖ ρ)) * A := by rw [hl, Matrix.one_mul]
    _ = _ := by rw [Matrix.mul_assoc, h, ← Matrix.mul_assoc, hl, Matrix.one_mul]

include hM in
/-- **`w` is natural for the codes**, for a bimodule with a realisation natural for the codes. -/
theorem baseW_hom_of_real (hρl : ∀ e, ρ * l e = adjLeft (Y := T) F bundleSort e * ρ)
    (hρ : CodeFamily.Carrier.Hom P ((tupCarrier F bundleSort).tensor Q) ρ) {ν : ℂ} (hν : ν ≠ 0)
    (hg : ρᴴ * ρ = ν • 1) :
    CodeFamily.Carrier.Hom P ((tupCarrier F bundleSort).tensor P) (baseW l) := by
  have hk : CodeFamily.Carrier.Hom ((tupCarrier F bundleSort).tensor P)
      ((tupCarrier F bundleSort).tensor ((tupCarrier F bundleSort).tensor Q))
      ((1 : Matrix (F.Tup bundleSort) (F.Tup bundleSort) ℂ) ⊗ₖ ρ) :=
    CodeFamily.Carrier.Hom.kron (CodeFamily.Carrier.Hom.id _) hρ
  have hs := baseW_string_hom hM Q
  intro c a b
  refine kron_real_cancel hν hg ?_
  rw [← Matrix.mul_assoc, ← hk c a b, Matrix.mul_assoc, kron_real_baseW hρl, ← Matrix.mul_assoc, hs c a b,
    Matrix.mul_assoc, hρ c a b, ← Matrix.mul_assoc, ← kron_real_baseW hρl, Matrix.mul_assoc]

include hM in
/-- **`w` carries the right action of `𝒪` to that on `𝒪 ⊗ X̲` through the passage of `𝒪`**, for a bimodule with a
realisation. -/
theorem baseW_right_of_real (hρl : ∀ e, ρ * l e = adjLeft (Y := T) F bundleSort e * ρ)
    (hρr : ∀ e, ρ * r e = adjRight F bundleSort Q e * ρ)
    (hρ : CodeFamily.Carrier.Hom P ((tupCarrier F bundleSort).tensor Q) ρ) {ν : ℂ} (hν : ν ≠ 0)
    (hg : ρᴴ * ρ = ν • 1) (e : F.Tup bundleSort → ℂ) :
    baseW l * r e = adjRight F bundleSort P e * baseW l := by
  refine kron_real_cancel hν hg ?_
  rw [← Matrix.mul_assoc, kron_real_baseW hρl, Matrix.mul_assoc, hρr e, ← Matrix.mul_assoc,
    ← baseW_string_right hM Q e, Matrix.mul_assoc, ← kron_real_baseW hρl, ← Matrix.mul_assoc,
    ← adjRight_carrierHom bundleSort P _ ρ hρ e, Matrix.mul_assoc]

end Real

end SymPlGH.Paper.Section15Steps
