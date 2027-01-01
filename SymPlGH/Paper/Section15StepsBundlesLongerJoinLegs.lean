module

public import SymPlGH.Paper.Section15StepsBundlesLongerJoinUnits
public import SymPlGH.Paper.Section15StepsBundlesLongStringMaps
public import SymPlGH.Paper.Section15StepsBundlesHostModules
public import SymPlGH.Paper.Section15StepsBundlesLawsPhi

/-!
# Section 15.11, Lemma 15.56 (iii): the concatenations and the cap of the leg, beside `ℛ`

Over `𝒩' = 𝒩 ⊗ ℛ`, at a place of `𝒩`, with the further lists joined on every output (`JoinRule`), the concatenation of
two strings, its adjoint, the cap of the leg and the insertion of its cup are the same maps over `𝒩` beside `ℛ`
(proof of Lemma 15.56, (iii)).

* `frameMul_mulAssoc`, `frameMul_leftUnitLaw`, `frameMul_rightUnitLaw`, `framePassage_rightProductLaw`: the laws of `ℛ`;
* `tilde2_eq_kron_longMul`: `f~ = (f ⊗ 1) m_{A,B}`;
* `joinRule_strConcatTo`, `joinRule_strConcatTo_adjoint`: the concatenation and its adjoint;
* `JoinRule.insertRight`: the insertion of a vector transparent for the passages of `ℛ`;
* `joinProd_legs_capVec`: `g_{HM} Ω' = Ω ⊗ 𝟙`; `joinRule_omegaIns`: the insertion `m ↦ m ⊗ Ω`;
* `joinRule_legCapN`: the cap of the leg.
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

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Opened
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section Laws

variable (F : CodeFamily Bool) {P : ℕ} (t : Fin P → Bool)

theorem frameMul_mulAssoc : MulAssoc (F.frameMul t) := fun r a b u => F.frameMul_assoc t r a b u

theorem frameMul_leftUnitLaw : LeftUnitLaw (F.frameMul t) := F.frame_unit_mul t

theorem frameMul_rightUnitLaw : RightUnitLaw (F.frameMul t) := F.frame_mul_unit t

theorem framePassage_rightProductLaw {Y : Type} [Fintype Y] [DecidableEq Y] (Pc : F.Carrier Y) :
    RightProductLaw (F.framePassage Pc t) (F.frameMul t) :=
  rightProductLaw_of_leftProductLaw _ _ (framePassage_unitary F t Pc) (leftProductLaw_framePassage F t Pc)

end Laws

section Generic

variable {A B C R : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [Fintype C] [DecidableEq C]
  [Fintype R] [DecidableEq R]

/-- **A map of two wires beside `ℛ` is the map beside the identity, after the multiplication**: `f~ = (f ⊗ 1) m_{A,B}`. -/
theorem tilde2_eq_kron_longMul (f : Matrix C (A × B) ℂ) (ΦB : Matrix (B × R) (R × B) ℂ) (m : Matrix R (R × R) ℂ) :
    tilde2 f ΦB m = (f ⊗ₖ (1 : Matrix R R ℂ)) * longMul A ΦB m := by
  ext ⟨c, r⟩ ⟨⟨a, ra⟩, ⟨b, rb⟩⟩
  simp only [tilde2, of_apply, Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply, longMul_apply,
    ite_mul, zero_mul, mul_ite, mul_zero, one_mul, mul_one, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b' _ => Finset.sum_congr rfl fun r' _ => by ring

variable {A' D D' : Type} [Fintype A'] [DecidableEq A'] [Fintype D] [DecidableEq D] [Fintype D'] [DecidableEq D']

/-- **The insertion of a vector transparent for the passages of `ℛ`**, on the right: if `g_D v' = v ⊗ 𝟙` and `v` is
transparent for `Φ_D`, then `g_{AD} (1 ⊗ v') = ((1 ⊗ v) ⊗ 1) g_A`. -/
theorem JoinRule.insertRight {m : Matrix R (R × R) ℂ} (hr : RightUnitLaw m) (gA : Matrix (A × R) A' ℂ)
    (gD : Matrix (D × R) D' ℂ) (ΦD : Matrix (D × R) (R × D) ℂ) (v : D → ℂ) (v' : D' → ℂ)
    (hv : gD *ᵥ v' = fun p => v p.1) (ht : Transparent ΦD v) :
    JoinRule gA (joinProd m gA gD ΦD) (vecInsR (X := A) v) (vecInsR (X := A') v') := by
  have ht' : ∀ (b : D) (r ra : R), ∑ b₁, ΦD (b, r) (ra, b₁) * v b₁ = if r = ra then v b else 0 := by
    intro b r ra
    have e := congrFun (ht r ra) b
    simp only [passageBlock, mulVec, dotProduct] at e
    rw [e]; split_ifs <;> rfl
  have hv' : ∀ (b : D) (r : R), ∑ d', gD (b, r) d' * v' d' = v b := by
    intro b r
    have e := congrFun hv (b, r)
    simpa only [mulVec, dotProduct] using e
  unfold JoinRule joinProd
  ext ⟨⟨a, b⟩, r⟩ a'
  have lhs : (longMul A ΦD m * (gA ⊗ₖ gD) * vecInsR (X := A') v') ((a, b), r) a' =
      ∑ ra, ∑ b₁, ∑ rb, ∑ x, ΦD (b, x) (ra, b₁) * m r (x, rb) * gA (a, ra) a' * v b₁ := by
    rw [Matrix.mul_assoc, Matrix.mul_apply]
    simp only [Fintype.sum_prod_type, longMul_apply, Matrix.mul_apply, kroneckerMap_apply, vecInsR, of_apply,
      ite_mul, zero_mul, mul_ite, mul_zero, one_mul, mul_one, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true, Finset.sum_ite_irrel, Finset.sum_const_zero]
    refine Finset.sum_congr rfl fun ra _ => Finset.sum_congr rfl fun b₁ _ => ?_
    simp only [Finset.sum_mul]
    refine Finset.sum_congr rfl fun rb _ => ?_
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← hv' b₁ rb, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [lhs]
  have rhs : ((vecInsR (X := A) v ⊗ₖ (1 : Matrix R R ℂ)) * gA) ((a, b), r) a' = v b * gA (a, r) a' := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    simp only [kroneckerMap_apply, vecInsR, of_apply, Matrix.one_apply, ite_mul, zero_mul, mul_ite, mul_zero, one_mul,
      mul_one, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [rhs]
  calc ∑ ra, ∑ b₁, ∑ rb, ∑ x, ΦD (b, x) (ra, b₁) * m r (x, rb) * gA (a, ra) a' * v b₁
      = ∑ ra, ∑ x, (∑ b₁, ΦD (b, x) (ra, b₁) * v b₁) * (∑ rb, m r (x, rb)) * gA (a, ra) a' := by
        refine Finset.sum_congr rfl fun ra _ => ?_
        rw [show (∑ b₁, ∑ rb, ∑ x, ΦD (b, x) (ra, b₁) * m r (x, rb) * gA (a, ra) a' * v b₁) =
          ∑ b₁, ∑ x, ∑ rb, ΦD (b, x) (ra, b₁) * m r (x, rb) * gA (a, ra) a' * v b₁ from
          Finset.sum_congr rfl fun b₁ _ => Finset.sum_comm]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun b₁ _ => ?_
        rw [Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun _ _ => by ring
    _ = ∑ ra, ∑ x, (if x = ra then v b else 0) * (if r = x then 1 else 0) * gA (a, ra) a' := by
        refine Finset.sum_congr rfl fun ra _ => Finset.sum_congr rfl fun x _ => ?_
        rw [ht' b x ra, hr r x]
    _ = v b * gA (a, r) a' := by
        simp only [ite_mul, zero_mul, mul_ite, mul_one, mul_zero, one_mul, Finset.sum_ite_eq, Finset.sum_ite_eq',
          Finset.mem_univ, ite_true]

/-- **The cup beside `ℛ` is the adjoint multiplication applied to the cup beside the unit.** -/
theorem kapTilde_eq_longMul {H M : Type} [Fintype H] [DecidableEq H] [Fintype M] [DecidableEq M] (κ : H × M → ℂ)
    (ΦM : Matrix (M × R) (R × M) ℂ) (m : Matrix R (R × R) ℂ) :
    kapTilde κ ΦM m = (longMul H ΦM m)ᴴ *ᵥ fun p => κ p.1 := by
  funext ⟨⟨h, rh⟩, ⟨m₀, rm⟩⟩
  simp only [kapTilde, mulVec, dotProduct, conjTranspose_apply, longMul_apply, Fintype.sum_prod_type,
    apply_ite star, star_sum, star_mul', star_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, Finset.sum_mul, Finset.mul_sum, Finset.sum_ite_irrel, Finset.sum_const_zero]
  refine Finset.sum_congr rfl fun m' _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

end Generic

section Shores

variable {q : ℕ} {Pq : Presentation q q} {R₀ : ResiduePalette Pq} {D : FramedProductData Pq R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (M : pair.ShoreMatrices C finite S.charts)
  {n : ℕ} (s : Fin (n + 2) → Bool) (pc : (shoreFamily M).Tup s → ℂ) {P : ℕ} (t : Fin P → Bool)

local notation "Ks" => shoreKindCharts M
local notation "mR" => CodeFamily.frameMul (shoreFamily M) t
local notation "Γ[" T "]" => longOut (shoreFamily M) s t (KindCharts.strCarrier (shoreKindCharts M) T)
local notation "LS[" T "]" => longPhi (shoreFamily M) s t (KindCharts.strCarrier (shoreKindCharts M) T)

/-- **The concatenation of two strings over `𝒩'` is the concatenation over `𝒩` beside `ℛ`.** -/
theorem joinRule_strConcatTo (S S' U : List Bool) (h : S ++ S' = U) :
    JoinRule (joinProd mR Γ[S] Γ[S'] LS[S']) Γ[U] (strConcatTo Ks s S S' U h)
      (strConcatTo Ks (CodeFamily.appendSort t s) S S' U h) := by
  unfold JoinRule joinProd
  rw [longOut_strConcatTo M s t S S' U h, tilde2_eq_kron_longMul, Matrix.mul_assoc]

/-- **The adjoint concatenation over `𝒩'` is the adjoint concatenation over `𝒩` beside `ℛ`.** -/
theorem joinRule_strConcatTo_adjoint (S S' U : List Bool) (h : S ++ S' = U) :
    JoinRule Γ[U] (joinProd mR Γ[S] Γ[S'] LS[S']) (strConcatTo Ks s S S' U h)ᴴ
      (strConcatTo Ks (CodeFamily.appendSort t s) S S' U h)ᴴ := by
  have h0 := joinRule_strConcatTo M s t S S' U h
  unfold JoinRule joinProd at h0 ⊢
  set L := longMul ((shoreFamily M).Tup s × strType q S) LS[S'] mR with hL
  set G := Γ[S] ⊗ₖ Γ[S'] with hG
  have uU := longOut_unitary (shoreFamily M) s t ((shoreKindCharts M).strCarrier U)
  have uS := longOut_unitary (shoreFamily M) s t ((shoreKindCharts M).strCarrier S)
  have uS' := longOut_unitary (shoreFamily M) s t ((shoreKindCharts M).strCarrier S')
  have hGG : G * Gᴴ = 1 := by
    rw [hG, conjTranspose_kronecker, ← mul_kronecker_mul, uS.1, uS'.1, one_kronecker_one]
  have hLL : L * Lᴴ = 1 := longMul_coiso _ _ _ (longListPass_unitary (shoreFamily M) s t _).1
    (listMul_coisometry (shoreFamily M) t)
  have e1 : (strConcatTo Ks (CodeFamily.appendSort t s) S S' U h)ᴴ =
      Gᴴ * Lᴴ * ((strConcatTo Ks s S S' U h)ᴴ ⊗ₖ (1 : Matrix ((shoreFamily M).Tup t) ((shoreFamily M).Tup t) ℂ)) *
        Γ[U] := by
    have e2 := congrArg Matrix.conjTranspose h0
    simp only [conjTranspose_mul, conjTranspose_kronecker, conjTranspose_one] at e2
    calc (strConcatTo Ks (CodeFamily.appendSort t s) S S' U h)ᴴ
        = (strConcatTo Ks (CodeFamily.appendSort t s) S S' U h)ᴴ * ((Γ[U])ᴴ * Γ[U]) := by rw [uU.2, Matrix.mul_one]
      _ = _ := by rw [← Matrix.mul_assoc, e2]
  rw [e1]
  calc L * G * (Gᴴ * Lᴴ * ((strConcatTo Ks s S S' U h)ᴴ ⊗ₖ (1 : Matrix ((shoreFamily M).Tup t) ((shoreFamily M).Tup t) ℂ)) *
        Γ[U])
      = L * (G * Gᴴ) * Lᴴ * ((strConcatTo Ks s S S' U h)ᴴ ⊗ₖ (1 : Matrix ((shoreFamily M).Tup t) ((shoreFamily M).Tup t) ℂ)) *
          Γ[U] := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [hGG, Matrix.mul_one, hLL, Matrix.one_mul]

/-- **The cup of the leg over `𝒩'`, with the further lists joined, is the cup over `𝒩` beside the unit of `ℛ`.** -/
theorem joinProd_legs_capVec (hpc : IsPlace M s pc) :
    joinProd mR Γ[[false]] Γ[[true]] LS[[true]] *ᵥ
        capVec M (CodeFamily.appendSort t s) ((shoreFamily M).appendedConst t s pc) =
      fun p => capVec M s pc p.1 := by
  have hk := longOut_legKappa M s pc t hpc
  have hκ := kapTilde_eq_longMul (legKappa M s pc) LS[[true]] mR
  have hLL := longMul_coiso ((shoreFamily M).Tup s × strType q [false]) LS[[true]] mR
    (longListPass_unitary (shoreFamily M) s t _).1 (listMul_coisometry (shoreFamily M) t)
  have e : capVec M (CodeFamily.appendSort t s) ((shoreFamily M).appendedConst t s pc) =
      legKappa M (n := P + n) (CodeFamily.appendSort t s) ((shoreFamily M).appendedConst t s pc) := rfl
  unfold joinProd
  rw [e, ← Matrix.mulVec_mulVec, hk, hκ, Matrix.mulVec_mulVec, hLL, Matrix.one_mulVec]
  rfl

/-- **The insertion `m ↦ m ⊗ Ω` over `𝒩'` is the insertion over `𝒩` beside `ℛ`.** -/
theorem joinRule_omegaIns (hpc : IsPlace M s pc) :
    JoinRule Γ[[true]] (joinProd mR Γ[[true]] (joinProd mR Γ[[false]] Γ[[true]] LS[[true]])
        (successiveCarrierPassage LS[[false]] LS[[true]]))
      (omegaIns M s pc) (omegaIns M (n := P + n) (CodeFamily.appendSort t s) ((shoreFamily M).appendedConst t s pc)) := by
  have e1 : omegaIns M s pc = vecInsR (X := (shoreFamily M).Tup s × strType q [true]) (capVec M s pc) := by
    ext p m₂; simp [omegaIns, vecInsR]
  have e2 : omegaIns M (n := P + n) (CodeFamily.appendSort t s) ((shoreFamily M).appendedConst t s pc) =
      vecInsR (X := (shoreFamily M).Tup (CodeFamily.appendSort t s) × strType q [true])
        (capVec M (CodeFamily.appendSort t s) ((shoreFamily M).appendedConst t s pc)) := by
    ext p m₂; simp [omegaIns, vecInsR]
  rw [e1, e2]
  exact JoinRule.insertRight (frameMul_rightUnitLaw (shoreFamily M) t) _ _ _ _ _
    (joinProd_legs_capVec M s pc t hpc) (legKappa_transparent M s pc t hpc)

/-- **The cap of the leg over `𝒩'`, onto `𝒩' ⊗ ∅`, is the cap over `𝒩` beside `ℛ`.** -/
theorem joinRule_legCapN (hpc : IsPlace M s pc) :
    JoinRule (joinProd mR Γ[[false]] Γ[[true]] LS[[true]]) Γ[[]] (legCapN M s pc)
      (legCapN M (n := P + n) (CodeFamily.appendSort t s) ((shoreFamily M).appendedConst t s pc)) := by
  have hPm := (legs_longStrPass M s t pc hpc).1
  have hL : legCapRaw M s t pc = (tilde2 (legCap Ks s pc) LS[[true]] mR).submatrix
      ((shoreFamily M).tupJoinEquiv t s).symm id := by
    have e1 : legCapRaw M s t pc = ((((cupMap (shoreFamily M) (q := q) s)ᴴ ⊗ₖ
        (1 : Matrix ((shoreFamily M).Tup t) ((shoreFamily M).Tup t) ℂ)) *
        tilde2 (strConcatTo Ks s [false] [true] [false, true] rfl) LS[[true]] mR *
        ((legHs Ks s pc ⊗ₖ (1 : Matrix ((shoreFamily M).Tup t) ((shoreFamily M).Tup t) ℂ)) ⊗ₖ
          (legMs (q := q) s pc ⊗ₖ (1 : Matrix ((shoreFamily M).Tup t) ((shoreFamily M).Tup t) ℂ))))).submatrix
        ((shoreFamily M).tupJoinEquiv t s).symm id := by
      rw [legCapRaw]
      erw [rawConc_eq M s t [false] [true]]
      rw [conjTranspose_submatrix, conjTranspose_kronecker, conjTranspose_one, submatrix_rows_mul, submatrix_rows_mul]
      rfl
    have eL : legCap Ks s pc = (cupMap (shoreFamily M) (q := q) s)ᴴ *
        strConcatTo Ks s [false] [true] [false, true] rfl * (legHs Ks s pc ⊗ₖ legMs (q := q) s pc) := by
      unfold legCap; rfl
    rw [e1, Matrix.mul_assoc, tilde2_mul_cuts _ _ _ _ _ hPm, kron_one_mul_tilde2, eL, Matrix.mul_assoc]
  have hcap : legCap Ks (CodeFamily.appendSort t s) ((shoreFamily M).appendedConst t s pc) =
      legCapRaw M s t pc * (Γ[[false]] ⊗ₖ Γ[[true]]) := by
    rw [legCap_appended M s t hpc]; rfl
  unfold JoinRule joinProd
  rw [longOut_nil_mul (shoreFamily M) s t Ks]
  ext ⟨⟨g, u⟩, r⟩ p
  simp only [submatrix_apply, id]
  rw [hcap, hL, submatrix_rows_mul, submatrix_apply, id,
    show ((shoreFamily M).tupJoinEquiv t s).symm ((shoreFamily M).tupJoin t s g r) = (g, r) from
      ((shoreFamily M).tupJoinEquiv t s).symm_apply_apply (g, r), tilde2_eq_kron_longMul, Matrix.mul_assoc]
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply, mul_ite, mul_one, mul_zero,
    ite_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rfl

end Shores

end SymPlGH.Paper.Section15Steps
