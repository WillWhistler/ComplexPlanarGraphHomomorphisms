module

public import SymPlGH.Paper.Section15StepsCapsUncutColsFalseCore

/-!
# Section 15.11, Lemma 15.52 ((10h)) on the other side: the uncut cap of `Vᵛ V` after the gluing (15.uncutcap)

For strings `S`, `S'` the uncut cap of `Vᵛ V` on `S Vᵛ V S'`, read through the gluing map `Θ_{S Vᵛ, V S'}`, is the
contraction `ε_{S,S'}` after the action of `A^p` on the first letter of `V S'` by the product `m` of the two letters
of the transfer wire: `cap Θ(a ⊗ x ⊗ b) = ε(a ⊗ m(x) · b)`.

* `castStr`: the relabelling of the coordinates along an equality of strings;
* `capJunction_eq_capStr`: the cap at the junction is the uncut cap of the strings;
* `uncutCapFalse_gluing`: **(15.uncutcap)**.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024

namespace SymPlGH.Paper.Section15Steps.Corner

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Codes SymPlGH.TwoSorted
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀}
  {period : ℕ} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (M : pair.ShoreMatrices C finite charts) (k : ℕ)

local notation "OF" => outerCodeFamily _ _ M.hL M.hR
local notation "KK" => mirrorKindCharts M
local notation "NN" => ListTupC M k

/-- **The relabelling of the coordinates of a string along an equality of strings.** -/
def castStr : {T U : List Bool} → T = U → Matrix (NN × strType q U) (NN × strType q T) ℂ
  | _, _, rfl => 1

theorem castStr_rfl (T : List Bool) : castStr M k (rfl : T = T) = 1 := rfl

theorem castStr_coiso {T U : List Bool} (h : T = U) : castStr M k h * (castStr M k h)ᴴ = 1 := by
  subst h; rw [castStr_rfl, conjTranspose_one, Matrix.one_mul]

theorem returning_castStr {T U : List Bool} (h : T = U) (pc : NN → ℂ) :
    returning (KK) (listL k) pc U * castStr M k h = castStr M k h * returning (KK) (listL k) pc T := by
  subst h; rw [castStr_rfl, Matrix.mul_one, Matrix.one_mul]

theorem castStr_strConcat (X Y U : List Bool) (h : X ++ Y = U) :
    castStr M k h * strConcat (KK) (listL k) X Y = strConcatTo (KK) (listL k) X Y U h := by
  subst h; rw [castStr_rfl, Matrix.one_mul]

theorem castStr_commutes (r : Fin k) {T U : List Bool} (h : T = U) :
    CommutesPass (stringPassColumn M k r T) (stringPassColumn M k r U) (castStr M k h) := by
  subst h; rw [castStr_rfl]; exact CommutesPass.passOne

include M in
theorem capStr_apply' (S₁ S₂ : List Bool) (b : Bool) (z : strType q (S₁ ++ S₂))
    (x : strType q (S₁ ++ ([b, !b] ++ S₂))) :
    capStr (q := q) S₁ S₂ b z x =
      (if strAppendEquiv S₁ S₂ z = ((strAppendEquiv S₁ ([b, !b] ++ S₂) x).1,
          (strAppendEquiv [b, !b] S₂ (strAppendEquiv S₁ ([b, !b] ++ S₂) x).2).2) then 1 else 0) *
        (if (strAppendEquiv [b, !b] S₂ (strAppendEquiv S₁ ([b, !b] ++ S₂) x).2).1.1 =
          (strAppendEquiv [b, !b] S₂ (strAppendEquiv S₁ ([b, !b] ++ S₂) x).2).1.2.1 then 1 else 0) := by
  have e := congrFun (congrFun (uncutCap_eq M (sort := (Fin.elim0 : Fin 0 → Bool)) S₁ S₂ b)
    ((fun i => i.elim0 : CodeFamily.Tup (shoreFamily M) (Fin.elim0 : Fin 0 → Bool)), z))
    ((fun i => i.elim0 : CodeFamily.Tup (shoreFamily M) (Fin.elim0 : Fin 0 → Bool)), x)
  simp only [kroneckerMap_apply, Matrix.one_apply, if_true, one_mul] at e
  rw [← e]
  simp only [uncutCap, Matrix.of_apply, if_true, one_mul]

/-- **The cap at the junction is the uncut cap of the strings.** -/
theorem capJunction_eq_capStr (S S' : List Bool) :
    capJunction M (listL k) S S' (S ++ S') rfl =
      (1 : Matrix NN NN ℂ) ⊗ₖ capStr (q := q) S S' false := by
  ext ⟨g, t⟩ ⟨g', x⟩
  obtain ⟨v, rfl⟩ : ∃ v, x = (strAppendEquiv S (false :: true :: S')).symm v :=
    ⟨strAppendEquiv S (false :: true :: S') x, by rw [Equiv.symm_apply_apply]⟩
  obtain ⟨v1, v2, v3, v4⟩ := v
  erw [capJunction_entry M k S S' g g' t (v1, (v2, (v3, v4))), kroneckerMap_apply]
  erw [capStr_apply' M S S' false t ((strAppendEquiv S (false :: true :: S')).symm (v1, (v2, (v3, v4))))]
  erw [Equiv.apply_symm_apply]
  have e3 : strAppendEquiv [false, true] S' ((v2, (v3, v4)) : strType q (false :: true :: S')) =
      (((v2, (v3, ())) : strType q [false, true]), v4) := rfl
  erw [e3]
  simp only [Matrix.one_apply]
  by_cases hg : g = g'
  · subst hg
    obtain ⟨u1, u2⟩ := strAppendEquiv S S' t
    by_cases h1 : u1 = v1 <;> by_cases h2 : v2 = v3 <;> by_cases h3 : u2 = v4 <;> simp [h1, h2, h3]
  · simp [hg]

section Identity

variable (r : Fin k) (S₁ S₂ : List Bool)

local notation "T'" => pair.leftSupport
local notation "pR" => placeOne (outerCodeFamily _ _ M.hL M.hR) (listL k) r charts.left.referenceClass
local notation "lp" => adjLeft (outerCodeFamily _ _ M.hL M.hR) (listL k) pR
local notation "rA" => adjRight (outerCodeFamily _ _ M.hL M.hR) (listL k) M.AR pR
local notation "εA" => concatGen (listL k) M.AR (Y := Fin q)
local notation "tv" => Evaluation.Frames.tensorVec
local notation "SA" => ListTupC M k × strType q (S₁ ++ [false])
local notation "SB" => ListTupC M k × strType q (true :: S₂)

/-- The cut of the uncut cap of `Vᵛ V` in the middle of `S Vᵛ V S'`. -/
def capFalseMat : Matrix (NN × strType q (S₁ ++ S₂)) (NN × strType q (S₁ ++ (false :: true :: S₂))) ℂ :=
  ((1 : Matrix NN NN ℂ) ⊗ₖ capStr (q := q) S₁ S₂ false) * returning (KK) (listL k) pR (S₁ ++ ([false, !false] ++ S₂))

/-- **The gluing map `Θ_{S Vᵛ, V S'}`** onto the coordinates of `S Vᵛ V S'`. -/
def gluingCapF : Matrix (NN × strType q (S₁ ++ (false :: true :: S₂))) ((SA × (NN × (Fin q × Fin q))) × SB) ℂ :=
  castStr M k (append_cap_junction S₁ S₂) * gluingC M k r S₁ false true S₂

/-- **The right side of (15.uncutcap)**: `a ⊗ x ⊗ b ↦ ε(a ⊗ m(x) · b)`. -/
def uncutCapFalseRight : Matrix (NN × strType q (S₁ ++ S₂)) ((SA × (NN × (Fin q × Fin q))) × SB) ℂ :=
  capConcatTo M (KK) (listL k) pR S₁ S₂ (S₁ ++ S₂) rfl *
    (((1 : Matrix SA SA ℂ) ⊗ₖ actFirst M k true S₂) * (Carrier.assocMat SA (NN × T') SB)ᴴ *
      (((1 : Matrix SA SA ℂ) ⊗ₖ mJv M k r) ⊗ₖ (1 : Matrix SB SB ℂ)))

theorem uncutCapFalseRight_tv (u : SA → ℂ) (x : NN × (Fin q × Fin q) → ℂ) (v : SB → ℂ) :
    uncutCapFalseRight M k r S₁ S₂ *ᵥ tv (tv u x) v =
      capConcatTo M (KK) (listL k) pR S₁ S₂ (S₁ ++ S₂) rfl *ᵥ tv u (actFirst M k true S₂ *ᵥ tv (mJv M k r *ᵥ x) v) := by
  rw [uncutCapFalseRight, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    kronecker_mulVec_tensorVec', Matrix.one_mulVec, kronecker_mulVec_tensorVec', Matrix.one_mulVec,
    assocMat_adj_mulVec_tv, kronecker_mulVec_tensorVec', Matrix.one_mulVec]


/-- **(15.uncutcap) on tensor vectors**: both sides are `R ε(l(p) α ⊗ ⟨r(p) β · l(p) z₁, r(p) z₂ · l(p) γ⟩ r(p) δ)`. -/
theorem uncutCapFalse_gluing_tv (α : NN × strType q S₁ → ℂ) (β : NN × strType q [false] → ℂ)
    (z₁ z₂ : NN × Fin q → ℂ) (γ : NN × strType q [true] → ℂ) (δ : NN × strType q S₂ → ℂ) :
    capFalseMat M k r S₁ S₂ *ᵥ (gluingCapF M k r S₁ S₂ *ᵥ
        tv (tv (strConcat (KK) (listL k) S₁ [false] *ᵥ tv α β) (εA *ᵥ tv z₁ z₂))
          (strConcat (KK) (listL k) [true] S₂ *ᵥ tv γ δ)) =
      uncutCapFalseRight M k r S₁ S₂ *ᵥ
        tv (tv (strConcat (KK) (listL k) S₁ [false] *ᵥ tv α β) (εA *ᵥ tv z₁ z₂))
          (strConcat (KK) (listL k) [true] S₂ *ᵥ tv γ δ) := by
  set rF := adjRight (OF) (listL k) ((KK).strCarrier [false]) pR with hrF
  set rS := adjRight (OF) (listL k) ((KK).strCarrier S₂) pR with hrS
  have hu : returning (KK) (listL k) pR (S₁ ++ [false]) *ᵥ (strConcat (KK) (listL k) S₁ [false] *ᵥ tv α β) =
      strConcat (KK) (listL k) S₁ [false] *ᵥ tv (lp *ᵥ α) (rF *ᵥ β) :=
    returning_strConcat_mulVecColumn M k r S₁ [false] α β
  have hv : returning (KK) (listL k) pR (true :: S₂) *ᵥ (strConcat (KK) (listL k) [true] S₂ *ᵥ tv γ δ) =
      strConcat (KK) (listL k) [true] S₂ *ᵥ tv (lp *ᵥ γ) (rS *ᵥ δ) :=
    returning_strConcat_mulVecColumn M k r [true] S₂ γ δ
  have hF : ∀ z : NN × Fin q → ℂ, firstProdColumn M k true S₂ z
      (strConcat (KK) (listL k) [true] S₂ *ᵥ tv (lp *ᵥ γ) (rS *ᵥ δ)) =
      strConcat (KK) (listL k) [true] S₂ *ᵥ tv (firstProdColumn M k true [] z (lp *ᵥ γ)) (rS *ᵥ δ) :=
    fun z => firstProd_strConcatColumn M k true [] S₂ z _ _
  -- the left side
  have hL : capFalseMat M k r S₁ S₂ *ᵥ (gluingCapF M k r S₁ S₂ *ᵥ
        tv (tv (strConcat (KK) (listL k) S₁ [false] *ᵥ tv α β) (εA *ᵥ tv z₁ z₂))
          (strConcat (KK) (listL k) [true] S₂ *ᵥ tv γ δ)) =
      returning (KK) (listL k) pR (S₁ ++ S₂) *ᵥ (strConcat (KK) (listL k) S₁ S₂ *ᵥ tv (lp *ᵥ α)
        (adjLeft (OF) (listL k) (junctionCap M k (lastProdColumn M k [] false (rF *ᵥ β) (lp *ᵥ z₁))
          (firstProdColumn M k true [] (rA *ᵥ z₂) (lp *ᵥ γ))) *ᵥ (rS *ᵥ δ))) := by
    rw [gluingCapF, ← Matrix.mulVec_mulVec, gluing_normalColumn, hu, lastProd_strConcat_last]
    erw [hv, hF]
    have h1 : ∀ W : NN × strType q ((S₁ ++ [false]) ++ (true :: S₂)) → ℂ,
        castStr M k (append_cap_junction S₁ S₂) *ᵥ (returning (KK) (listL k) pR ((S₁ ++ [false]) ++ (true :: S₂)) *ᵥ W) =
          returning (KK) (listL k) pR (S₁ ++ (false :: true :: S₂)) *ᵥ (castStr M k (append_cap_junction S₁ S₂) *ᵥ W) := by
      intro W
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, returning_castStr]
    have h2 : ∀ Z : NN × strType q (S₁ ++ ([false, !false] ++ S₂)) → ℂ,
        capFalseMat M k r S₁ S₂ *ᵥ (returning (KK) (listL k) pR (S₁ ++ ([false, !false] ++ S₂)) *ᵥ Z) =
          returning (KK) (listL k) pR (S₁ ++ S₂) *ᵥ (((1 : Matrix NN NN ℂ) ⊗ₖ capStr (q := q) S₁ S₂ false) *ᵥ Z) := by
      intro Z
      rw [capFalseMat, Matrix.mulVec_mulVec, Matrix.mul_assoc, returning_idem _ _ _ _ (pR_idemColumn M k r),
        uncutCap_returningMirror M k r, ← Matrix.mulVec_mulVec]
    rw [h1]
    erw [h2]
    rw [Matrix.mulVec_mulVec _ (castStr M k (append_cap_junction S₁ S₂)), castStr_strConcat]
    erw [← capJunction_eq_capStr]
    congr 1
    exact capJunction_concat M k S₁ S₂ _ _ _ _
  -- the right side
  rw [hL, uncutCapFalseRight_tv, capConcatTo, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    kronecker_mulVec_tensorVec', hu, actFirst_eq_firstProd]
  erw [firstProd_strConcatColumn M k true [] S₂, returning_strConcat_mulVecColumn M k r [true] S₂]
  rw [capJunction_concat, junctionCap_transfer, actFirst_eq_firstProd]

end Identity

end SymPlGH.Paper.Section15Steps.Corner
