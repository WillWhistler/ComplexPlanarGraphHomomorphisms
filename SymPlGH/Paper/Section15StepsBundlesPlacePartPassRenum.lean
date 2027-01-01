module

public import SymPlGH.Paper.Section15StepsBundlesPlacePartPass
public import SymPlGH.Paper.Section15StepsBundlesPairTriple

/-!
# Section 15.11, Lemma 15.59 at any place: the passage clause carried by the renumbering

For a renumbering `β : 𝒩_A → 𝒩_B` of the lists (`ListIso`) through which the list wire passes a string `T`
compatibly (`RenumPasses`), the free modules `X ⊗_𝒩 (𝒩 ⊗ T) = X ⊗ T` and `(𝒩 ⊗ T) ⊗_𝒩 X = T ⊗ X` over `𝒩_B` of a
renumbered bimodule are those over `𝒩_A` carried by `β ⊗ 1`; so the passage of a renumbered lift through `T`, read
on the free modules, is that of the lift (`freeRead_renumber`). The passage `Ξ_T = (c_{𝒩,T} ⊗ 1)(1_𝒩 ⊗ R̲_{X,T})` of
`𝒩 ⊗ X̲` is carried by `β` too (`bundleListPass_renum`). Hence the passage clause
`(1_T ⊗ W) R̲' = Ξ_T (W ⊗ 1_T)` at the place of `𝒪` in `𝒪 ⊗ ℛ` gives it at every place `c`, with `W_c = (β ⊗ 1) W`
(`renumPart_pass`, proof of Lemma 15.59).

* `freeRA_renumW`, `freeLA_renumW`, `freeRead_renumber`;
* `bundleListPass_renum`, `renumPart_pass`.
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

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Opened
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section Renum

variable {F : CodeFamily Bool} {N : ℕ} {sA sB : Fin N → Bool} {β : Matrix (F.Tup sB) (F.Tup sA) ℂ}
  (hβ : ListIso β) {Y : Type} [Fintype Y] [DecidableEq Y] {L : Type} [Fintype L] [DecidableEq L]

include hβ in
/-- **`X ⊗ T → X ⊗_𝒩 (𝒩 ⊗ T)` for a renumbered bimodule** is the map over `𝒩_A` carried by `β ⊗ 1`. -/
theorem freeRA_renumW (Bm : BimoduleWire (F.frameMul sA) (F.frameUnit sA) L) :
    freeRA sB Y (Bm.renumber hβ).r = ((1 : Matrix L L ℂ) ⊗ₖ renumW β Y) * freeRA sA Y Bm.r := by
  have hb : balanceWith sB (Bm.renumber hβ).r (adjLeft (Y := Y) F sB) *
      ((1 : Matrix L L ℂ) ⊗ₖ renumW β Y) =
      ((1 : Matrix L L ℂ) ⊗ₖ renumW β Y) * balanceWith sA Bm.r (adjLeft (Y := Y) F sA) :=
    balanceWith_renum hβ (Bm.renumber hβ).isRightActionOf.expand (isLeftActionOf_adjLeft (sort := sB)).expand _ _
      (fun η => by rw [bimod_renumber_r_beta hβ, Matrix.one_mul, Matrix.mul_one])
      (fun η => renumW_adjLeft hβ η)
  unfold freeRA
  rw [← renumW_unitIns hβ, ← Matrix.mul_one (1 : Matrix L L ℂ), mul_kronecker_mul, Matrix.mul_one,
    ← Matrix.mul_assoc, hb, Matrix.mul_assoc]

include hβ in
/-- **`T ⊗ X → (𝒩 ⊗ T) ⊗_𝒩 X` for a renumbered bimodule** is the map over `𝒩_A` carried by `β ⊗ 1`, when the list
wire passes `T` compatibly with `β`. -/
theorem freeLA_renumW (Q : F.Carrier Y) (hQ : RenumPasses β Q)
    (Bm : BimoduleWire (F.frameMul sA) (F.frameUnit sA) L) :
    freeLA sB Y Q (Bm.renumber hβ).l = (renumW β Y ⊗ₖ (1 : Matrix L L ℂ)) * freeLA sA Y Q Bm.l := by
  have hb : balanceWith sB (adjRight F sB Q) (Bm.renumber hβ).l * (renumW β Y ⊗ₖ (1 : Matrix L L ℂ)) =
      (renumW β Y ⊗ₖ (1 : Matrix L L ℂ)) * balanceWith sA (adjRight F sA Q) Bm.l :=
    balanceWith_renum hβ (isRightActionOf_adjRight (sort := sB) Q).expand (Bm.renumber hβ).isLeftActionOf.expand _ _
      (fun η => renumW_adjRight hβ Q hQ η)
      (fun η => by rw [bimod_renumber_l_beta hβ, Matrix.one_mul, Matrix.mul_one])
  unfold freeLA
  rw [← renumW_unitIns hβ, ← Matrix.mul_one (1 : Matrix L L ℂ), mul_kronecker_mul, Matrix.mul_one,
    ← Matrix.mul_assoc, hb, Matrix.mul_assoc]

include hβ in
/-- **The passage of a renumbered lift, read on the free modules, is that of the lift**: for the passage
`conjLR (β ⊗ 1) (β ⊗ 1) R` of the renumbered lift (`PlaceLift.renumber_R`),
`freeLA_B^* (conjLR R) freeRA_B = freeLA_A^* R freeRA_A`. -/
theorem freeRead_renumber (Q : F.Carrier Y) (hQ : RenumPasses β Q)
    (Bm : BimoduleWire (F.frameMul sA) (F.frameUnit sA) L)
    (R : Matrix ((F.Tup sA × Y) × L) (L × (F.Tup sA × Y)) ℂ) :
    (freeLA sB Y Q (Bm.renumber hβ).l)ᴴ * conjLR (renumW β Y) (renumW β Y) R * freeRA sB Y (Bm.renumber hβ).r =
      (freeLA sA Y Q Bm.l)ᴴ * R * freeRA sA Y Bm.r := by
  rw [freeLA_renumW hβ Q hQ, freeRA_renumW hβ, conjLR, conjTranspose_mul, conjTranspose_kronecker,
    conjTranspose_one]
  have e1 : (freeLA sA Y Q Bm.l)ᴴ * ((renumW β Y)ᴴ ⊗ₖ (1 : Matrix L L ℂ)) * ((renumW β Y ⊗ₖ (1 : Matrix L L ℂ)) *
      R * ((1 : Matrix L L ℂ) ⊗ₖ (renumW β Y)ᴴ)) * (((1 : Matrix L L ℂ) ⊗ₖ renumW β Y) * freeRA sA Y Bm.r) =
      (freeLA sA Y Q Bm.l)ᴴ * (((renumW β Y)ᴴ * renumW β Y) ⊗ₖ ((1 : Matrix L L ℂ) * 1)) * R *
        (((1 : Matrix L L ℂ) * 1) ⊗ₖ ((renumW β Y)ᴴ * renumW β Y)) * freeRA sA Y Bm.r := by
    simp only [mul_kronecker_mul, Matrix.mul_assoc]
  rw [e1]
  simp only [renumW_iso hβ, Matrix.mul_one, one_kronecker_one]

/-- **The passage `Ξ_T` of `𝒩 ⊗ X̲` is carried by the renumbering**: `Ξ_T^B (β ⊗ 1 ⊗ 1) = (1 ⊗ β ⊗ 1) Ξ_T^A`. -/
theorem bundleListPass_renum (Q : F.Carrier Y) (hQ : RenumPasses β Q) (Rb : Matrix (Y × L) (L × Y) ℂ) :
    bundleListPass sB Q Rb * (renumW β L ⊗ₖ (1 : Matrix Y Y ℂ)) =
      ((1 : Matrix Y Y ℂ) ⊗ₖ renumW β L) * bundleListPass sA Q Rb := by
  ext ⟨y, ⟨n, x⟩⟩ ⟨⟨n', x'⟩, y'⟩
  have hc : ∀ (y2 : Y), ∑ m, F.framePassage Q sB (y, n) (m, y2) * β m n' =
      ∑ n'', β n n'' * F.framePassage Q sA (y, n'') (n', y2) := by
    intro y2
    have e := congrFun (congrFun hQ (y, n)) (n', y2)
    simp only [renumW, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply,
      ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true, Finset.sum_ite_irrel, Finset.sum_const_zero] at e
    exact e.symm
  have lhs : (bundleListPass sB Q Rb * (renumW β L ⊗ₖ (1 : Matrix Y Y ℂ))) (y, (n, x)) ((n', x'), y') =
      ∑ m, (∑ y2, F.framePassage Q sB (y, n) (m, y2) * Rb (y2, x) (x', y')) * β m n' := by
    simp only [renumW, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
      Finset.sum_ite_irrel, Finset.sum_const_zero, bundleListPass_apply, ite_and]
  have rhs : (((1 : Matrix Y Y ℂ) ⊗ₖ renumW β L) * bundleListPass sA Q Rb) (y, (n, x)) ((n', x'), y') =
      ∑ n'', β n n'' * ∑ y2, F.framePassage Q sA (y, n'') (n', y2) * Rb (y2, x) (x', y') := by
    simp only [renumW, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply,
      ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
      Finset.sum_ite_irrel, Finset.sum_const_zero, bundleListPass_apply, ite_and]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.sum_eq_single x (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
    all_goals simp
  rw [lhs, rhs]
  simp only [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y2 _ => ?_
  have h := congrArg (fun z => z * Rb (y2, x) (x', y')) (hc y2)
  simp only [Finset.sum_mul] at h
  calc ∑ m, F.framePassage Q sB (y, n) (m, y2) * Rb (y2, x) (x', y') * β m n'
      = ∑ m, F.framePassage Q sB (y, n) (m, y2) * β m n' * Rb (y2, x) (x', y') :=
        Finset.sum_congr rfl fun m _ => by ring
    _ = ∑ n'', β n n'' * F.framePassage Q sA (y, n'') (n', y2) * Rb (y2, x) (x', y') := h
    _ = _ := Finset.sum_congr rfl fun n'' _ => by ring

/-- **The passage clause carried by the renumbering**: if `(1_T ⊗ W) R̲' = Ξ_T^A (W ⊗ 1_T)` over `𝒩_A`, then
`(1_T ⊗ W_c) R̲' = Ξ_T^B (W_c ⊗ 1_T)` with `W_c = (β ⊗ 1) W` (proof of Lemma 15.59). -/
theorem renumPart_pass {L' : Type} [Fintype L'] [DecidableEq L'] (Q : F.Carrier Y) (hQ : RenumPasses β Q)
    (Rb : Matrix (Y × L) (L × Y) ℂ) (W : Matrix (F.Tup sA × L) L' ℂ) (Rp : Matrix (Y × L') (L' × Y) ℂ)
    (h : ((1 : Matrix Y Y ℂ) ⊗ₖ W) * Rp = bundleListPass sA Q Rb * (W ⊗ₖ (1 : Matrix Y Y ℂ))) :
    ((1 : Matrix Y Y ℂ) ⊗ₖ (renumW β L * W)) * Rp =
      bundleListPass sB Q Rb * ((renumW β L * W) ⊗ₖ (1 : Matrix Y Y ℂ)) := by
  have e1 : ((1 : Matrix Y Y ℂ) ⊗ₖ (renumW β L * W)) =
      ((1 : Matrix Y Y ℂ) ⊗ₖ renumW β L) * ((1 : Matrix Y Y ℂ) ⊗ₖ W) := by
    rw [← mul_kronecker_mul, Matrix.one_mul]
  have e2 : ((renumW β L * W) ⊗ₖ (1 : Matrix Y Y ℂ)) =
      (renumW β L ⊗ₖ (1 : Matrix Y Y ℂ)) * (W ⊗ₖ (1 : Matrix Y Y ℂ)) := by
    rw [← mul_kronecker_mul, Matrix.one_mul]
  rw [e1, e2, Matrix.mul_assoc, h, ← Matrix.mul_assoc, ← Matrix.mul_assoc, bundleListPass_renum Q hQ Rb]

end Renum

end SymPlGH.Paper.Section15Steps
