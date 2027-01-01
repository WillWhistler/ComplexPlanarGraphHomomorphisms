module

public import SymPlGH.Paper.Section15BundlesPairLegsNatural
public import SymPlGH.Paper.Section15StepsBundlesPairCross
public import SymPlGH.Paper.Section15StepsLiftsConcatRules
public import SymPlGH.Paper.Section15StepsLiftsCross
public import SymPlGH.Paper.Section15StepsLiftsCupMaps
public import SymPlGH.Paper.Section15StepsBundlesBraidBlock

/-!
# Section 15.11, Lemma 15.68: the realised units at the second numbers

On `𝒪 ⊗ 𝒪'` (the sorts `appendSort σ σ`) an element `𝟙 ⊗ η`, constant at the first numbers, acts as `η` at the
second numbers: the insertion `D = 𝟙 ⊗ ·` of `𝒪 ⊗ T` at the second numbers (`secondIns`) carries the right action of
`η` to that of `𝟙 ⊗ η` (`adjRight_secondIns`), the action at a junction likewise (`junctionAction_secondIns`), and the
concatenation over `𝒪` to that over `𝒪 ⊗ 𝒪'` (`strConcat_secondIns`). The first numbers pass the strings by the unit,
which every code fixes: summed over the first numbers, the product and the passage of `𝒪 ⊗ 𝒪'` are those of `𝒪` at the
second numbers (`second_frameMul_sum`, `second_framePassage_sum`).

So the realised units and the cup cut at the place `p₂ = β p₁` of the second numbers, read at the unit, are the
realised units and the cup cut at `p` read at the unit and inserted at the second numbers (`secondUnits_ones`,
`secondCup_ones`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Opened
open SymPlGH.Paper.Section15 (tupCarrier)
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section Frame

variable {F : CodeFamily Bool} {n : ℕ} (σ : Fin n → Bool)

/-- Four sums in another order. -/
theorem second_sum_swap {α β γ δ : Type} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    (f : α → β → γ → δ → ℂ) :
    ∑ a, ∑ b, ∑ c, ∑ d, f a b c d = ∑ c, ∑ d, ∑ a, ∑ b, f a b c d := by
  calc ∑ a, ∑ b, ∑ c, ∑ d, f a b c d = ∑ a, ∑ c, ∑ d, ∑ b, f a b c d :=
        Finset.sum_congr rfl fun a _ => Finset.sum_comm.trans (Finset.sum_congr rfl fun c _ => Finset.sum_comm)
    _ = _ := Finset.sum_comm.trans (Finset.sum_congr rfl fun c _ => Finset.sum_comm)

/-- **The unit of the first numbers passes the second numbers**: summed over the tuples it crosses, the crossing is the
identity. -/
theorem second_tailCross_sum (w A xt : F.Tup σ) :
    ∑ y, F.tailCross σ σ w y A xt = if xt = A then 1 else 0 := by
  simp only [tailCross_eq_blockPass F σ σ]
  rw [← star_sum]
  have h := CodeFamily.cableBlocks_colSum_of (fun i => (tupCarrier F σ).pass (σ i))
    (fun i c => ((tupCarrier F σ).magic (σ i)).columnSum c) w
  have e : ∑ y, listBlockPass F σ σ (xt, y) (w, A) =
      (∑ y, cableBlocks (fun i => (tupCarrier F σ).pass (σ i)) y w) xt A := by
    rw [Matrix.sum_apply]; rfl
  rw [e, h, Matrix.one_apply]
  split_ifs <;> simp

/-- **Summed over the first numbers of both factors, the product of `𝒪 ⊗ 𝒪'` is the product of `𝒪` at the second
numbers.** -/
theorem second_frameMul_sum (z zt xt yt : F.Tup σ) :
    ∑ x, ∑ y, F.frameMul (CodeFamily.appendSort σ σ) (F.tupJoin σ σ z zt)
        (F.tupJoin σ σ x xt, F.tupJoin σ σ y yt) = F.frameMul σ zt (xt, yt) := by
  simp only [F.frameMul_appendSort σ σ]
  rw [second_sum_swap]
  have e : ∀ w A, ∑ x, ∑ y, F.frameMul σ z (x, w) * F.tailCross σ σ w y A xt * F.frameMul σ zt (A, yt) =
      (if z = w then 1 else 0) * ((if xt = A then 1 else 0) * F.frameMul σ zt (A, yt)) := by
    intro w A
    rw [← F.frame_unit_mul σ z w, ← second_tailCross_sum σ w A xt, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun y _ => by ring
  simp only [e]
  simp

/-- **The product with an element at the second numbers, summed over the first numbers of the left factor.** -/
theorem second_frameMul_sum_vec (z zt b : F.Tup σ) (h : F.Tup σ → ℂ) :
    ∑ B, ∑ ζ, F.frameMul (CodeFamily.appendSort σ σ) (F.tupJoin σ σ z zt) (F.tupJoin σ σ B b, ζ) *
        h (F.tupSplit σ σ ζ).2 = ∑ ζ, F.frameMul σ zt (b, ζ) * h ζ := by
  have e : ∀ B, ∑ ζ, F.frameMul (CodeFamily.appendSort σ σ) (F.tupJoin σ σ z zt) (F.tupJoin σ σ B b, ζ) *
      h (F.tupSplit σ σ ζ).2 = ∑ ζ₁, ∑ ζ₂, F.frameMul (CodeFamily.appendSort σ σ) (F.tupJoin σ σ z zt)
        (F.tupJoin σ σ B b, F.tupJoin σ σ ζ₁ ζ₂) * h ζ₂ := by
    intro B
    rw [F.sum_tupJoin σ σ]
    simp only [CodeFamily.tupSplit_tupJoin]
  simp only [e]
  rw [(Finset.sum_congr rfl fun B _ => Finset.sum_comm).trans Finset.sum_comm]
  refine Finset.sum_congr rfl fun ζ₂ _ => ?_
  rw [← second_frameMul_sum σ z zt b ζ₂, Finset.sum_mul]
  refine Finset.sum_congr rfl fun B _ => ?_
  rw [Finset.sum_mul]

variable {Y : Type} [Fintype Y] [DecidableEq Y]

/-- **Summed over the first numbers of its tuple, the passage of `𝒪 ⊗ 𝒪'` through a carrier is the passage of `𝒪` at
the second numbers**: the codes of the first numbers sum to the identity. -/
theorem second_framePassage_sum (P : F.Carrier Y) (y' y : Y) (c ζ₁ ζ₂ : F.Tup σ) :
    ∑ C, F.framePassage P (CodeFamily.appendSort σ σ) (y', F.tupJoin σ σ C c) (F.tupJoin σ σ ζ₁ ζ₂, y) =
      F.framePassage P σ (y', c) (ζ₂, y) := by
  have e : ∀ C, F.framePassage P (CodeFamily.appendSort σ σ) (y', F.tupJoin σ σ C c) (F.tupJoin σ σ ζ₁ ζ₂, y) =
      (cableBlocks (fun i => P.pass (σ i)) C ζ₁ * cableBlocks (fun i => P.pass (σ i)) c ζ₂) y' y := fun C =>
    congrFun (congrFun (F.cableBlocks_appendSort (fun r => P.pass r) σ σ C ζ₁ c ζ₂) y') y
  simp only [e]
  have hs : ∑ C, cableBlocks (fun i => P.pass (σ i)) C ζ₁ * cableBlocks (fun i => P.pass (σ i)) c ζ₂ =
      cableBlocks (fun i => P.pass (σ i)) c ζ₂ := by
    rw [← Finset.sum_mul, CodeFamily.cableBlocks_colSum_of _ (fun i c => (P.magic (σ i)).columnSum c), Matrix.one_mul]
  have := congrFun (congrFun hs y') y
  rw [Matrix.sum_apply] at this
  exact this

/-- The inverse passage against an element at the second numbers. -/
theorem second_framePassage_adj_sum (P : F.Carrier Y) (y'' y : Y) (ζ₁ ζ₂ : F.Tup σ) (η : F.Tup σ → ℂ) :
    ∑ B, (F.framePassage P (CodeFamily.appendSort σ σ))ᴴ (F.tupJoin σ σ ζ₁ ζ₂, y) (y'', B) *
        η (F.tupSplit σ σ B).2 = ∑ B, (F.framePassage P σ)ᴴ (ζ₂, y) (y'', B) * η B := by
  rw [F.sum_tupJoin σ σ, Finset.sum_comm]
  simp only [CodeFamily.tupSplit_tupJoin, Matrix.conjTranspose_apply]
  refine Finset.sum_congr rfl fun B₂ _ => ?_
  rw [← Finset.sum_mul, ← star_sum, second_framePassage_sum]

/-- A map into the insertion at the second numbers, in entries. -/
theorem mul_secondIns_apply {Rw : Type} [Fintype Rw] (Mx : Matrix Rw (F.Tup (CodeFamily.appendSort σ σ) × Y) ℂ)
    (r : Rw) (o : F.Tup σ) (y : Y) :
    (Mx * secondIns σ Y : Matrix Rw (F.Tup σ × Y) ℂ) r (o, y) = ∑ B, Mx r (F.tupJoin σ σ B o, y) := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type, F.sum_tupJoin σ σ]
  simp only [secondIns, Matrix.of_apply, CodeFamily.tupSplit_tupJoin]
  refine Finset.sum_congr rfl fun B _ => ?_
  rw [Finset.sum_eq_single o (fun b _ hb => Finset.sum_eq_zero fun y' _ => by simp [hb]) (by simp)]
  rw [Finset.sum_eq_single y (fun b _ hb => by simp [hb]) (by simp)]
  simp

/-- The insertion at the second numbers after a map, in entries. -/
theorem secondIns_mul_apply {Cl : Type} [Fintype Cl] (Nx : Matrix (F.Tup σ × Y) Cl ℂ) (z zt : F.Tup σ) (y : Y)
    (c : Cl) : (secondIns σ Y * Nx : Matrix (F.Tup (CodeFamily.appendSort σ σ) × Y) Cl ℂ) (F.tupJoin σ σ z zt, y) c = Nx (zt, y) c := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [secondIns, Matrix.of_apply, CodeFamily.tupSplit_tupJoin]
  rw [Finset.sum_eq_single zt (fun b _ hb => Finset.sum_eq_zero fun y' _ => by simp [Ne.symm hb]) (by simp)]
  rw [Finset.sum_eq_single y (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
  simp

/-- The insertion at the second numbers of a vector, in entries. -/
theorem secondIns_mulVec (X : F.Tup σ × Y → ℂ) :
    secondIns σ Y *ᵥ X = fun p => X ((F.tupSplit σ σ p.1).2, p.2) := by
  funext ⟨Z, y⟩
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, secondIns, Matrix.of_apply]
  rw [Finset.sum_eq_single (F.tupSplit σ σ Z).2 (fun b _ hb => Finset.sum_eq_zero fun y' _ => by
    simp [Ne.symm hb]) (by simp)]
  rw [Finset.sum_eq_single y (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
  simp

/-- **The right action of an element at the second numbers is its right action at the second numbers**:
`r(𝟙 ⊗ η) D = D r(η)`. -/
theorem adjRight_secondIns (P : F.Carrier Y) (η : F.Tup σ → ℂ) :
    adjRight F (CodeFamily.appendSort σ σ) P (fun Z => η (F.tupSplit σ σ Z).2) * secondIns σ Y =
      secondIns σ Y * adjRight F σ P η := by
  ext ⟨Z, y⟩ ⟨o, y''⟩
  obtain ⟨⟨z, zt⟩, rfl⟩ := (F.tupJoinEquiv σ σ).surjective Z
  simp only [CodeFamily.tupJoinEquiv_apply]
  rw [mul_secondIns_apply, secondIns_mul_apply]
  simp only [adjRight, rightActM, Matrix.of_apply]
  have e : ∀ B : F.Tup σ, ∀ ζ : F.Tup (CodeFamily.appendSort σ σ),
      F.frameMul (CodeFamily.appendSort σ σ) (F.tupJoin σ σ z zt) (F.tupJoin σ σ B o, ζ) *
        ∑ b, (F.framePassage P (CodeFamily.appendSort σ σ))ᴴ (ζ, y) (y'', b) * η (F.tupSplit σ σ b).2 =
      F.frameMul (CodeFamily.appendSort σ σ) (F.tupJoin σ σ z zt) (F.tupJoin σ σ B o, ζ) *
        (fun ζ₂ => ∑ b, (F.framePassage P σ)ᴴ (ζ₂, y) (y'', b) * η b) (F.tupSplit σ σ ζ).2 := by
    intro B ζ
    congr 1
    obtain ⟨⟨ζ₁, ζ₂⟩, rfl⟩ := (F.tupJoinEquiv σ σ).surjective ζ
    simp only [CodeFamily.tupJoinEquiv_apply, CodeFamily.tupSplit_tupJoin]
    exact second_framePassage_adj_sum σ P y'' y ζ₁ ζ₂ η
  simp only [e]
  exact second_frameMul_sum_vec σ z zt o (fun ζ₂ => ∑ b, (F.framePassage P σ)ᴴ (ζ₂, y) (y'', b) * η b)

/-- **The concatenation at the second numbers**: `ε (D ⊗ D) = D ε`, the concatenation over `𝒪 ⊗ 𝒪'` of two strings
inserted at the second numbers is the concatenation over `𝒪` inserted at the second numbers. -/
theorem strConcat_secondIns {l r : ℕ} {Pr : Presentation l r} {R : ResiduePalette Pr} {q : ℕ}
    (K : KindCharts R F q) (S S' : List Bool) :
    strConcat K (CodeFamily.appendSort σ σ) S S' * (secondIns σ (strType q S) ⊗ₖ secondIns σ (strType q S')) =
      secondIns σ (strType q (S ++ S')) * strConcat K σ S S' := by
  ext ⟨Z, t⟩ ⟨⟨b, s⟩, ⟨c, s'⟩⟩
  obtain ⟨⟨z, zt⟩, rfl⟩ := (F.tupJoinEquiv σ σ).surjective Z
  simp only [CodeFamily.tupJoinEquiv_apply]
  rw [secondIns_mul_apply]
  have hk : ∀ (Bs : F.Tup (CodeFamily.appendSort σ σ) × strType q S)
      (Cs : F.Tup (CodeFamily.appendSort σ σ) × strType q S'),
      (secondIns σ (strType q S) ⊗ₖ secondIns σ (strType q S')) (Bs, Cs) ((b, s), (c, s')) =
        secondIns σ (strType q S) Bs (b, s) * secondIns σ (strType q S') Cs (c, s') := fun _ _ => rfl
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [hk]
  have e1 : ∀ Bs : F.Tup (CodeFamily.appendSort σ σ) × strType q S,
      ∑ Cs, strConcat K (CodeFamily.appendSort σ σ) S S' (F.tupJoin σ σ z zt, t) (Bs, Cs) *
        (secondIns σ (strType q S) Bs (b, s) * secondIns σ (strType q S') Cs (c, s')) =
      secondIns σ (strType q S) Bs (b, s) *
        ∑ C, strConcat K (CodeFamily.appendSort σ σ) S S' (F.tupJoin σ σ z zt, t) (Bs, (F.tupJoin σ σ C c, s')) := by
    intro Bs
    have := mul_secondIns_apply σ
      (Matrix.of fun (r : Unit) Cs => strConcat K (CodeFamily.appendSort σ σ) S S' (F.tupJoin σ σ z zt, t) (Bs, Cs))
      () c s'
    simp only [Matrix.mul_apply, Matrix.of_apply] at this
    refine Eq.trans ?_ (congrArg (secondIns σ (strType q S) Bs (b, s) * ·) this)
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun Cs _ => by ring
  simp only [e1]
  have := mul_secondIns_apply σ
    (Matrix.of fun (r : Unit) Bs => ∑ C, strConcat K (CodeFamily.appendSort σ σ) S S' (F.tupJoin σ σ z zt, t)
      (Bs, (F.tupJoin σ σ C c, s'))) () b s
  simp only [Matrix.mul_apply, Matrix.of_apply] at this
  rw [Finset.sum_congr rfl fun Bs _ => mul_comm _ _, this]
  -- the entries of the concatenation
  set y := strAppendEquiv S S' (Equiv.cast (congrArg (strType q) (rfl : S ++ S' = S ++ S').symm) t) with hy
  have e2 : ∀ B C : F.Tup σ, strConcat K (CodeFamily.appendSort σ σ) S S' (F.tupJoin σ σ z zt, t)
      ((F.tupJoin σ σ B b, s), (F.tupJoin σ σ C c, s')) =
      ∑ ζ, F.frameMul (CodeFamily.appendSort σ σ) (F.tupJoin σ σ z zt) (F.tupJoin σ σ B b, ζ) *
        (F.framePassage (K.strCarrier S) (CodeFamily.appendSort σ σ))ᴴ (ζ, y.1) (s, F.tupJoin σ σ C c) *
          (if y.2 = s' then 1 else 0) := fun _ _ => rfl
  have e3 : strConcat K σ S S' (zt, t) ((b, s), (c, s')) =
      ∑ ζ, F.frameMul σ zt (b, ζ) * (F.framePassage (K.strCarrier S) σ)ᴴ (ζ, y.1) (s, c) *
        (if y.2 = s' then 1 else 0) := rfl
  simp only [e2, e3]
  have e4 : ∀ B : F.Tup σ, ∑ C : F.Tup σ, ∑ ζ, F.frameMul (CodeFamily.appendSort σ σ) (F.tupJoin σ σ z zt)
      (F.tupJoin σ σ B b, ζ) * (F.framePassage (K.strCarrier S) (CodeFamily.appendSort σ σ))ᴴ (ζ, y.1)
        (s, F.tupJoin σ σ C c) * (if y.2 = s' then 1 else 0) =
      ∑ ζ, F.frameMul (CodeFamily.appendSort σ σ) (F.tupJoin σ σ z zt) (F.tupJoin σ σ B b, ζ) *
        (fun ζ₂ => (F.framePassage (K.strCarrier S) σ)ᴴ (ζ₂, y.1) (s, c) * (if y.2 = s' then 1 else 0))
          (F.tupSplit σ σ ζ).2 := by
    intro B
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ζ _ => ?_
    obtain ⟨⟨ζ₁, ζ₂⟩, rfl⟩ := (F.tupJoinEquiv σ σ).surjective ζ
    simp only [CodeFamily.tupJoinEquiv_apply, CodeFamily.tupSplit_tupJoin, Matrix.conjTranspose_apply]
    rw [← second_framePassage_sum σ (K.strCarrier S) s y.1 c ζ₁ ζ₂, star_sum, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun C _ => by ring
  simp only [e4]
  refine (second_frameMul_sum_vec σ z zt b (fun ζ₂ => (F.framePassage (K.strCarrier S) σ)ᴴ (ζ₂, y.1) (s, c) *
    (if y.2 = s' then 1 else 0))).trans ?_
  exact Finset.sum_congr rfl fun ζ _ => by ring

end Frame

section Junction

variable {l r : ℕ} {Pr : Presentation l r} {R : ResiduePalette Pr} {F : CodeFamily Bool} {q : ℕ}
  (K : KindCharts R F q) {n : ℕ} (σ : Fin n → Bool)

/-- The insertion at the second numbers read in the coordinates `(𝒪 ⊗ S) ⊗ S'`. -/
theorem secondIns_strSplit (S S' : List Bool) :
    secondIns (F := F) σ (strType q (S ++ S')) =
      (secondIns σ (strType q S) ⊗ₖ (1 : Matrix (strType q S') (strType q S') ℂ)).submatrix
        (strSplit (CodeFamily.appendSort σ σ) S S') (strSplit σ S S') := by
  ext ⟨Z, t⟩ ⟨o, t'⟩
  simp only [secondIns, Matrix.of_apply, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, strSplit,
    Equiv.trans_apply, Equiv.prodCongr_apply, Equiv.coe_refl, Prod.map_apply, id_eq, Equiv.prodAssoc_symm_apply]
  have ht : t = t' ↔ (strAppendEquiv S S' t).1 = (strAppendEquiv S S' t').1 ∧
      (strAppendEquiv S S' t).2 = (strAppendEquiv S S' t').2 := by
    rw [← Prod.ext_iff, (strAppendEquiv S S').apply_eq_iff_eq]
  by_cases h1 : (F.tupSplit σ σ Z).2 = o <;> by_cases h3 : (strAppendEquiv S S' t).1 = (strAppendEquiv S S' t').1 <;>
    by_cases h4 : (strAppendEquiv S S' t).2 = (strAppendEquiv S S' t').2 <;> simp [h1, h3, h4, ht]

/-- **The action at a junction of an element at the second numbers** is its action at the second numbers:
`r_i(𝟙 ⊗ η) D = D r_i(η)`. -/
theorem junctionAction_secondIns (S S' : List Bool) (η : F.Tup σ → ℂ) :
    junctionAction K (CodeFamily.appendSort σ σ) S S' (fun Z => η (F.tupSplit σ σ Z).2) *
        secondIns σ (strType q (S ++ S')) =
      secondIns σ (strType q (S ++ S')) * junctionAction K σ S S' η := by
  rw [junctionAction, junctionAction, secondIns_strSplit, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv,
    ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one, adjRight_secondIns]

/-- `junctionAction_secondIns` for the action at a junction of a string given as `S S'`, on vectors. -/
theorem junctionAt_secondIns_mulVec (S S' : List Bool) {T : List Bool} (h : S ++ S' = T) (η : F.Tup σ → ℂ)
    (X : F.Tup σ × strType q T → ℂ) :
    junctionAt K (CodeFamily.appendSort σ σ) S S' h (fun Z => η (F.tupSplit σ σ Z).2) *ᵥ
        (secondIns σ (strType q T) *ᵥ X) =
      secondIns σ (strType q T) *ᵥ (junctionAt K σ S S' h η *ᵥ X) := by
  subst h
  have e : ∀ {m : ℕ} (s : Fin m → Bool) (v : F.Tup s → ℂ),
      junctionAt K s S S' (rfl : S ++ S' = S ++ S') v = junctionAction K s S S' v := fun _ _ => rfl
  rw [e, e, Matrix.mulVec_mulVec, junctionAction_secondIns, ← Matrix.mulVec_mulVec]

/-- An insertion of a vector, at the unit, is the same vector at the second numbers. -/
theorem insertVec_secondIns_ones {Y : Type} [Fintype Y] [DecidableEq Y] (v : Y → ℂ) :
    insertVec F (CodeFamily.appendSort σ σ) v *ᵥ (fun _ => (1 : ℂ)) =
      secondIns σ Y *ᵥ (insertVec F σ v *ᵥ fun _ => (1 : ℂ)) := by
  have e : ∀ {m : ℕ} (s : Fin m → Bool), insertVec F s v *ᵥ (fun _ => (1 : ℂ)) = fun a => v a.2 := by
    intro m s
    funext a
    simp [insertVec, Matrix.mulVec, dotProduct]
  rw [e, e, secondIns_mulVec]

/-- **The realised unit of an element at the second numbers, at the unit**, is the realised unit of the element at the
unit, inserted at the second numbers. -/
theorem realUnit_secondIns_ones (η : F.Tup σ → ℂ) :
    realUnit K (CodeFamily.appendSort σ σ) (fun Z => η (F.tupSplit σ σ Z).2) *ᵥ (fun _ => (1 : ℂ)) =
      secondIns σ (strType q realString) *ᵥ (realUnit K σ η *ᵥ fun _ => (1 : ℂ)) := by
  rw [realUnit, realUnit, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    ← Matrix.mulVec_mulVec, nestedCup, nestedCup, insertVec_secondIns_ones, junctionAt_secondIns_mulVec,
    junctionAt_secondIns_mulVec]

/-- **The cup cut at an element at the second numbers, at the unit**, is the cup cut at the element, at the unit,
inserted at the second numbers. -/
theorem cutCup_secondIns_ones (η : F.Tup σ → ℂ) :
    (junctionAction K (CodeFamily.appendSort σ σ) [false] [true] (fun Z => η (F.tupSplit σ σ Z).2) *
        cupMap F (CodeFamily.appendSort σ σ)) *ᵥ (fun _ => (1 : ℂ)) =
      secondIns σ (strType q [false, true]) *ᵥ
        ((junctionAction K σ [false] [true] η * cupMap F σ) *ᵥ fun _ => (1 : ℂ)) := by
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, cupMap, cupMap, insertVec_secondIns_ones]
  exact junctionAt_secondIns_mulVec K σ [false] [true] rfl η _

end Junction

section Shore

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  (M : pair.ShoreMatrices C finite charts)

/-- The product over `𝒩` of two maps out of `𝒩`, at the unit: the concatenation of their values at the unit. -/
theorem concatMaps_mulVec_ones {N : ℕ} (sort : Fin (N + 1) → Bool) {T₁ T₂ : List Bool}
    (g₁ : Matrix (CodeFamily.Tup (shoreFamily M) sort × strType q T₁) (CodeFamily.Tup (shoreFamily M) sort) ℂ)
    (g₂ : Matrix (CodeFamily.Tup (shoreFamily M) sort × strType q T₂) (CodeFamily.Tup (shoreFamily M) sort) ℂ) :
    concatMaps (M := M) (sort := sort) g₁ g₂ *ᵥ (fun _ => (1 : ℂ)) =
      strConcat (shoreKindCharts M) sort T₁ T₂ *ᵥ
        (fun bc => (g₁ *ᵥ fun _ => (1 : ℂ)) bc.1 * (g₂ *ᵥ fun _ => (1 : ℂ)) bc.2) := by
  have e : concatMaps (M := M) (sort := sort) g₁ g₂ = strConcat (shoreKindCharts M) sort T₁ T₂ *
      Matrix.of (fun bc η => g₁ bc.1 η * (g₂ *ᵥ fun _ => (1 : ℂ)) bc.2) := by
    have hu : (shoreFamily M).frameUnit sort = fun _ => (1 : ℂ) := rfl
    ext a η
    simp only [concatMaps, Matrix.of_apply, Matrix.mul_apply, Fintype.sum_prod_type, hu]
    exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun _ _ => by ring
  rw [e, ← Matrix.mulVec_mulVec]
  congr 1
  funext bc
  simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, mul_one, Finset.sum_mul]

/-- **The product over `𝒪 ⊗ 𝒪'` of maps whose values at the unit sit at the second numbers** has its value at the unit
at the second numbers. -/
theorem concatMaps_secondIns_ones {T₁ T₂ : List Bool}
    (g₁ : Matrix ((shoreFamily M).Tup bundleSort4 × strType q T₁) ((shoreFamily M).Tup bundleSort4) ℂ)
    (g₂ : Matrix ((shoreFamily M).Tup bundleSort4 × strType q T₂) ((shoreFamily M).Tup bundleSort4) ℂ)
    (h₁ : Matrix ((shoreFamily M).Tup bundleSort × strType q T₁) ((shoreFamily M).Tup bundleSort) ℂ)
    (h₂ : Matrix ((shoreFamily M).Tup bundleSort × strType q T₂) ((shoreFamily M).Tup bundleSort) ℂ)
    (e₁ : g₁ *ᵥ (fun _ => (1 : ℂ)) = secondIns bundleSort (strType q T₁) *ᵥ (h₁ *ᵥ fun _ => (1 : ℂ)))
    (e₂ : g₂ *ᵥ (fun _ => (1 : ℂ)) = secondIns bundleSort (strType q T₂) *ᵥ (h₂ *ᵥ fun _ => (1 : ℂ))) :
    concatMaps (M := M) (sort := bundleSort4) g₁ g₂ *ᵥ (fun _ => (1 : ℂ)) =
      secondIns bundleSort (strType q (T₁ ++ T₂)) *ᵥ
        (concatMaps (M := M) (sort := bundleSort) h₁ h₂ *ᵥ fun _ => (1 : ℂ)) := by
  rw [concatMaps_mulVec_ones, concatMaps_mulVec_ones, e₁, e₂, ← kronecker_mulVec_prod, Matrix.mulVec_mulVec,
    strConcat_secondIns, ← Matrix.mulVec_mulVec]

/-- **The products of the realised units of an element at the second numbers, at the unit**, are those of the element,
at the unit, inserted at the second numbers. -/
theorem realUnitPow_secondIns_ones (pc : (shoreFamily M).Tup bundleSort → ℂ) :
    ∀ k, realUnitPow M bundleSort4 (fun Z => pc ((shoreFamily M).tupSplit bundleSort bundleSort Z).2) k *ᵥ
        (fun _ => (1 : ℂ)) =
      secondIns bundleSort (strType q (realPow k)) *ᵥ (realUnitPow M bundleSort pc k *ᵥ fun _ => (1 : ℂ))
  | 0 => by
    have e : ∀ {m : ℕ} (s : Fin (m + 1) → Bool) (v : (shoreFamily M).Tup s → ℂ),
        realUnitPow M s v 0 *ᵥ (fun _ => (1 : ℂ)) = fun _ => 1 := by
      intro m s v
      funext a
      simp [realUnitPow, Matrix.mulVec, dotProduct]
    rw [e, e, secondIns_mulVec]
  | k + 1 => by
    have e : ∀ (s : Fin 2 → Bool) (v : (shoreFamily M).Tup s → ℂ), realUnitPow M s v (k + 1) =
        concatMaps (M := M) (sort := s) (realUnit (shoreKindCharts M) s v) (realUnitPow M s v k) := fun _ _ => rfl
    have e4 : ∀ (v : (shoreFamily M).Tup bundleSort4 → ℂ), realUnitPow M bundleSort4 v (k + 1) =
        concatMaps (M := M) (sort := bundleSort4) (realUnit (shoreKindCharts M) bundleSort4 v)
          (realUnitPow M bundleSort4 v k) := fun _ => rfl
    rw [e4, e]
    exact concatMaps_secondIns_ones M _ _ _ _ (realUnit_secondIns_ones (shoreKindCharts M) bundleSort pc)
      (realUnitPow_secondIns_ones pc k)

end Shore

section Bundles

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (M : pair.ShoreMatrices C finite S.charts)
  {pc : (shoreFamily M).Tup bundleSort → ℂ}

/-- The place `p₂ = β p₁` of the second numbers is the place `p` at the second numbers. -/
theorem pairPlace₂_eq :
    pairBraid M *ᵥ (shoreFamily M).appendedConst bundleSort bundleSort pc =
      fun Z => pc ((shoreFamily M).tupSplit bundleSort bundleSort Z).2 :=
  blockBraid_appendedConst (shoreFamily M) bundleSort bundleSort pc

/-- **Lemma 15.68, the realised units at the second numbers**: the product over `𝒪 ⊗ 𝒪'` of `k` realised units with
the cup, cut at the place `p₂` of the second numbers, has at the unit the value of the same product over `𝒪`, cut at
`p`, inserted at the second numbers. -/
theorem secondUnits_ones (k : ℕ) :
    concatMaps (M := M) (sort := bundleSort4)
        (realUnitPow M bundleSort4 (pairBraid M *ᵥ (shoreFamily M).appendedConst bundleSort bundleSort pc) k)
        (junctionAction (shoreKindCharts M) bundleSort4 [false] [true]
            (pairBraid M *ᵥ (shoreFamily M).appendedConst bundleSort bundleSort pc) *
          cupMap (shoreFamily M) bundleSort4) *ᵥ (fun _ => (1 : ℂ)) =
      secondIns bundleSort (strType q (realPow k ++ [false, true])) *ᵥ
        (concatMaps (M := M) (sort := bundleSort) (realUnitPow M bundleSort pc k)
          (junctionAction (shoreKindCharts M) bundleSort [false] [true] pc * cupMap (shoreFamily M) bundleSort) *ᵥ
            fun _ => (1 : ℂ)) := by
  rw [pairPlace₂_eq]
  exact concatMaps_secondIns_ones M _ _ _ _ (realUnitPow_secondIns_ones M pc k)
    (cutCup_secondIns_ones (shoreKindCharts M) bundleSort pc)

/-- **Lemma 15.68, the cup cut at the second numbers**: the cup cut at the place `p₂` of the second numbers has at the
unit the value of the cup cut at `p`, inserted at the second numbers. -/
theorem secondCup_ones :
    (junctionAction (shoreKindCharts M) bundleSort4 [false] [true]
          (pairBraid M *ᵥ (shoreFamily M).appendedConst bundleSort bundleSort pc) *
        cupMap (shoreFamily M) bundleSort4) *ᵥ (fun _ => (1 : ℂ)) =
      secondIns bundleSort (strType q [false, true]) *ᵥ
        ((junctionAction (shoreKindCharts M) bundleSort [false] [true] pc * cupMap (shoreFamily M) bundleSort) *ᵥ
          fun _ => (1 : ℂ)) := by
  rw [pairPlace₂_eq]
  exact cutCup_secondIns_ones (shoreKindCharts M) bundleSort pc

end Bundles

end SymPlGH.Paper.Section15Steps
