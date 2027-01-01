module

public import SymPlGH.Paper.Section14StepsPiecesSquares

/-!
# Strings of numbered parts (Lemma 14.33)

For one label wire `L_s` of a family with its algebra of numberings `N` (`codeAlg`), the simple summands
of `N` given by matrix units, a wire `S` with a projection `T` on `N ⊗ S` commuting with both actions
(a numbered part, or a string of them), and a wire `Y` decomposed by `L_s` as in Lemma 14.32:

* `strT`: a map `B` of `N ⊗ Y` placed after the string `S`, `P_S⁻¹ (1 ⊗ B) P_S` on `N ⊗ S ⊗ Y`;
* `rho_tensor`: the right action of `N` on `N ⊗ S ⊗ Y` is the right action on `N ⊗ Y` placed after `S`;
* `string_matching`: the string of the numbered part `T` of `S` and the numbered part `Θ_i` of `Y` is a
  single numbered part of `S ⊗ Y`, with the composed matching `λ_i ∘ λ_T`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.StepsNumberedStrings

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Structure
open SymPlGH.Paper.NumberedWires SymPlGH.Paper.StepsNumbering SymPlGH.Paper.StepsNumbers
open SymPlGH.Paper.StepsNumberedAlgebra SymPlGH.Paper.StepsSingleParts SymPlGH.Paper.StepsWedderburn
open SymPlGH.Paper.StepsNumberedPieces SymPlGH.Paper.StepsPiecesDisplacement
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

variable {σ : Type} [Fintype σ] [DecidableEq σ] (F : CodeFamily σ) (s : σ) (n : ℕ)

local notation "H" => (Fin (n + 2) → F.X s)
local notation "O" => F.regularProjection s n
local notation "m" => F.regularMul s n

variable {S Y : Type} [Fintype S] [DecidableEq S] [Fintype Y] [DecidableEq Y]

/-- **A map `B` of `N ⊗ Y` placed after the string `S`**: `P_S⁻¹ (1 ⊗ B) P_S` on `N ⊗ S ⊗ Y`, read on
`N ⊗ (S ⊗ Y)`. -/
def strT (PS : F.Carrier S) (B : Matrix (H × Y) (H × Y) ℂ) : Matrix (H × (S × Y)) (H × (S × Y)) ℂ :=
  reN F s n (((numPass F s n (PS.pass s))ᴴ ⊗ₖ (1 : Matrix Y Y ℂ)) *
    ((1 : Matrix S S ℂ) ⊗ₖ B).submatrix (Equiv.prodAssoc S H Y) (Equiv.prodAssoc S H Y) *
    (numPass F s n (PS.pass s) ⊗ₖ (1 : Matrix Y Y ℂ)))

theorem strT_theta (PS : F.Carrier S) {P : F.Carrier Y} (D : Decomposition F s P) (i : Fin (n + 2)) :
    strT F s n PS (Theta F s n D i) = reN F s n (thetaAfter F s n PS D i) := rfl

theorem strT_zero (PS : F.Carrier S) : strT F s n PS (0 : Matrix (H × Y) (H × Y) ℂ) = 0 := by
  ext p q
  simp [strT, reN]

theorem strT_sum (PS : F.Carrier S) {ι : Type} [Fintype ι] (B : ι → Matrix (H × Y) (H × Y) ℂ) :
    strT F s n PS (∑ j, B j) = ∑ j, strT F s n PS (B j) := by
  unfold strT
  rw [numKron_sum, submatrix_finset_sum, Matrix.mul_sum, Matrix.sum_mul, reN_sum]

/-- `P_S⁻¹ (1 ⊗ rm_v ⊗ Q) P_S = R_v ⊗ Q` with the right action `R_v = P_S⁻¹ (1 ⊗ rm_v) P_S` on `N ⊗ S`. -/
theorem strT_rm_kron (PS : F.Carrier S) (v : H → ℂ) (Q : Matrix Y Y ℂ) :
    strT F s n PS (rightMulM m v ⊗ₖ Q) =
      reN F s n (rhoPass (codeAlg F s n) (numPass F s n (PS.pass s)) v ⊗ₖ Q) := by
  unfold strT
  rw [kron_one_kron_submatrix, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul,
    Matrix.mul_one]
  rfl

/-- `strT` is multiplicative on maps supported on `N`. -/
theorem strT_mul (PS : F.Carrier S) (B B' : Matrix (H × Y) (H × Y) ℂ)
    (h : (O ⊗ₖ (1 : Matrix Y Y ℂ)) * B' = B') :
    strT F s n PS B * strT F s n PS B' = strT F s n PS (B * B') := by
  obtain ⟨_, _, hcc', _, _⟩ := AdjoiningNumbering.numbering_passage F s n PS
  have cc : numPass F s n (PS.pass s) * (numPass F s n (PS.pass s))ᴴ = (1 : Matrix S S ℂ) ⊗ₖ O := hcc'
  unfold strT
  rw [reN_mul]
  congr 1
  set c := numPass F s n (PS.pass s)
  set e := Equiv.prodAssoc S H Y
  have mid : (c ⊗ₖ (1 : Matrix Y Y ℂ)) * (cᴴ ⊗ₖ (1 : Matrix Y Y ℂ)) =
      ((1 : Matrix S S ℂ) ⊗ₖ (O ⊗ₖ (1 : Matrix Y Y ℂ))).submatrix e e := by
    rw [← Matrix.mul_kronecker_mul, cc, Matrix.one_mul, kron_one_kron_submatrix]
  calc (cᴴ ⊗ₖ (1 : Matrix Y Y ℂ)) * ((1 : Matrix S S ℂ) ⊗ₖ B).submatrix e e * (c ⊗ₖ (1 : Matrix Y Y ℂ)) *
        ((cᴴ ⊗ₖ (1 : Matrix Y Y ℂ)) * ((1 : Matrix S S ℂ) ⊗ₖ B').submatrix e e * (c ⊗ₖ (1 : Matrix Y Y ℂ)))
      = (cᴴ ⊗ₖ (1 : Matrix Y Y ℂ)) * (((1 : Matrix S S ℂ) ⊗ₖ B).submatrix e e *
          ((c ⊗ₖ (1 : Matrix Y Y ℂ)) * (cᴴ ⊗ₖ (1 : Matrix Y Y ℂ))) *
          ((1 : Matrix S S ℂ) ⊗ₖ B').submatrix e e) * (c ⊗ₖ (1 : Matrix Y Y ℂ)) := by
        simp only [Matrix.mul_assoc]
    _ = _ := by
        rw [mid, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul,
          ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.mul_one, Matrix.mul_assoc B, h]

/-- The blocks of a map of `N ⊗ Y` whose blocks are right multiplications. -/
theorem eq_sum_rm_kron (B : Matrix (H × Y) (H × Y) ℂ) (x : Y → Y → H → ℂ)
    (hB : ∀ y y', numBlock F s n B y y' = rightMulM m (x y y')) :
    B = ∑ y, ∑ y', rightMulM m (x y y') ⊗ₖ Matrix.single y y' (1 : ℂ) := by
  refine block_ext F s n fun a b => ?_
  rw [hB]
  ext k' k
  simp only [numBlock, Matrix.of_apply, Matrix.sum_apply, kroneckerMap_apply, Matrix.single_apply]
  rw [Finset.sum_eq_single a, Finset.sum_eq_single b]
  · simp
  · intro y' _ hy; simp [hy]
  · simp
  · intro y _ hy; refine Finset.sum_eq_zero fun y' _ => ?_; simp [hy]
  · simp

theorem numBlock_sum {Y' : Type} {ι : Type} [Fintype ι] (T : ι → Matrix (H × Y') (H × Y) ℂ) (a : Y')
    (b : Y) : numBlock F s n (∑ j, T j) a b = ∑ j, numBlock F s n (T j) a b := by
  ext k' k; simp [numBlock, Matrix.sum_apply]

/-- **The right action on a string is the right action on the last wire placed after the string**:
`ρ_{S ⊗ Y}(w) = P_S⁻¹ (1 ⊗ ρ_Y(w)) P_S` for `w ∈ N`. -/
theorem rho_tensor (PS : F.Carrier S) (P : F.Carrier Y) {w : H → ℂ} (hw : InN F s n w) :
    rhoPass (codeAlg F s n) (numPass F s n ((PS.tensor P).pass s)) w =
      strT F s n PS (rhoPass (codeAlg F s n) (numPass F s n (P.pass s)) w) := by
  have eY : rhoPass (codeAlg F s n) (numPass F s n (P.pass s)) w =
      ∑ y, ∑ y', rightMulM m (passVec F s n (P.pass s) y y' w) ⊗ₖ Matrix.single y y' (1 : ℂ) := by
    refine eq_sum_rm_kron F s n _ _ fun y y' => ?_
    change numBlock F s n ((numPass F s n (P.pass s))ᴴ * ((1 : Matrix Y Y ℂ) ⊗ₖ rightMulM m w) *
      numPass F s n (P.pass s)) y y' = _
    rw [conj_rightMul, block_rightAct]
  rw [eY, strT_sum]
  simp only [strT_sum, strT_rm_kron]
  change (numPass F s n ((PS.tensor P).pass s))ᴴ * ((1 : Matrix (S × Y) (S × Y) ℂ) ⊗ₖ rightMulM m w) *
    numPass F s n ((PS.tensor P).pass s) = _
  rw [conj_rightMul]
  refine block_ext F s n fun p q => ?_
  obtain ⟨a, y⟩ := p
  obtain ⟨a', y'⟩ := q
  rw [block_rightAct, passVec_tensor F s n PS P a a' y y' hw, numBlock_sum]
  simp only [numBlock_sum, numBlock_reN_kron, Matrix.single_apply]
  rw [Finset.sum_eq_single y, Finset.sum_eq_single y']
  · simp only [and_self, ite_true, one_smul]
    change _ = numBlock F s n ((numPass F s n (PS.pass s))ᴴ *
      ((1 : Matrix S S ℂ) ⊗ₖ rightMulM m (passVec F s n (P.pass s) y y' w)) * numPass F s n (PS.pass s)) a a'
    rw [conj_rightMul, block_rightAct]
  · intro b _ hb; simp [hb]
  · simp
  · intro b _ hb; refine Finset.sum_eq_zero fun b' _ => ?_; simp [hb]
  · simp

/-! ### Parts of pairs that vanish -/

section Generic

variable {K : Type} [Fintype K] [DecidableEq K] {A : NumAlg K} (W : Wedderburn A)
  {Z : Type} [Fintype Z] [DecidableEq Z] {Pn : Matrix (Z × K) (K × Z) ℂ}
  (coiso : Pn * Pnᴴ = (1 : Matrix Z Z ℂ) ⊗ₖ A.O)
  (hρ : ∀ w, A.InNum w → A.ract Pn w = rhoPass A Pn w)
  {Θ : Matrix (K × Z) (K × Z) ℂ} (hcomm : A.Commutes Pn Pn Θ) (Θidem : Θ * Θ = Θ)

include coiso hρ hcomm Θidem in
/-- A pair of multiplicity `0` has the projection `0`. -/
theorem pairProj_eq_zero {b c : W.B} (h : pairMult A W Pn (LinearMap.range Θ.mulVecLin) b c = 0) :
    pairProj W Pn Θ b c = 0 := by
  have e1 := finrank_part W coiso hρ hcomm Θidem b c
  have e2 := pairMult_eq W coiso hρ hcomm Θidem b c
  rw [h] at e2
  have cr0 : cornerRank W Pn Θ b c = 0 := by exact_mod_cast e2.symm
  rw [cr0, mul_zero] at e1
  have hb := Submodule.finrank_eq_zero.1 e1
  rw [← range_pairProj W coiso hρ hcomm Θidem] at hb
  have h0 := LinearMap.range_eq_bot.1 hb
  ext i j
  have := congrArg (fun f => f (Pi.single j 1) i) h0
  simpa [Matrix.mulVecLin_apply, Matrix.mulVec_single] using this

include coiso hρ hcomm Θidem in
/-- A pair whose projection is `0` has the multiplicity `0`. -/
theorem pairMult_eq_zero {b c : W.B} (h : pairProj W Pn Θ b c = 0) :
    pairMult A W Pn (LinearMap.range Θ.mulVecLin) b c = 0 := by
  rw [pairMult, ← range_pairProj W coiso hρ hcomm Θidem, h]
  simp

/-- **The unit of a simple summand is central**: `lm_{z_d} = rm_{z_d}`. -/
theorem z_central (d : W.B) : leftMulM A.m (W.z d) = rightMulM A.m (W.z d) := by
  have key : ∀ v, leftMulM A.m (W.z d) *ᵥ v = rightMulM A.m (W.z d) *ᵥ v := by
    intro v
    rw [← A.leftMulM_O, ← A.rightMulM_O, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    obtain ⟨cf, hcf⟩ := W.span (A.O *ᵥ v) (by
      unfold NumAlg.InNum; rw [Matrix.mulVec_mulVec, A.O_idem])
    rw [hcf]
    simp only [Matrix.mulVec_sum, Matrix.mulVec_smul, lmul_vec, rmul_vec]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun i _ =>
      Finset.sum_congr rfl fun j _ => ?_
    congr 1
    rw [Wedderburn.z, ← lmul_vec, ← rmul_vec, lmul_sum, rmul_sum, Matrix.sum_mulVec, Matrix.sum_mulVec]
    simp only [lmul_vec, rmul_vec]
    by_cases hb : d = b
    · subst hb
      simp only [e_mul, Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    · simp only [W.mul_blk _ _ _ _ _ _ hb, W.mul_blk _ _ _ _ _ _ (Ne.symm hb), Finset.sum_const_zero]
  exact Matrix.toLin'.injective (LinearMap.ext key)

end Generic

theorem trace_reN (T : Matrix ((H × S) × Y) ((H × S) × Y) ℂ) : (reN F s n T).trace = T.trace := by
  simp only [reN, Matrix.trace, Matrix.diag, Matrix.submatrix_apply]
  exact Equiv.sum_comp (Equiv.prodAssoc _ S Y).symm (fun q => T q q)

/-- The left support of the right action through a passage. -/
theorem proj_rho (P : F.Carrier Y) (w : H → ℂ) :
    (O ⊗ₖ (1 : Matrix Y Y ℂ)) * rhoPass (codeAlg F s n) (numPass F s n (P.pass s)) w =
      rhoPass (codeAlg F s n) (numPass F s n (P.pass s)) w := by
  obtain ⟨_, hcc, hcc', _, _⟩ := AdjoiningNumbering.numbering_passage F s n P
  have iso : (numPass F s n (P.pass s))ᴴ * numPass F s n (P.pass s) = O ⊗ₖ (1 : Matrix Y Y ℂ) := hcc
  have coiso : numPass F s n (P.pass s) * (numPass F s n (P.pass s))ᴴ = (1 : Matrix Y Y ℂ) ⊗ₖ O := hcc'
  unfold rhoPass
  rw [← iso]
  calc (numPass F s n (P.pass s))ᴴ * numPass F s n (P.pass s) *
        ((numPass F s n (P.pass s))ᴴ * ((1 : Matrix Y Y ℂ) ⊗ₖ rightMulM (codeAlg F s n).m w) *
          numPass F s n (P.pass s))
      = (numPass F s n (P.pass s))ᴴ * (((1 : Matrix Y Y ℂ) ⊗ₖ O) *
          ((1 : Matrix Y Y ℂ) ⊗ₖ rightMulM (codeAlg F s n).m w)) * numPass F s n (P.pass s) := by
        rw [← coiso]; simp only [Matrix.mul_assoc]
    _ = _ := by
        rw [← Matrix.mul_kronecker_mul, Matrix.one_mul]
        congr 3
        exact (codeAlg F s n).O_rightMulM w

/-- The traces of a projection of rank at most one, `dim Y = dim L_s` of them summing to `1`, are `1`. -/
theorem trace_Q_eq_one {P : F.Carrier Y} (D : Decomposition F s P) (rank : ∀ a, (D.Q F s a).rank ≤ 1)
    (hcard : Fintype.card Y = Fintype.card (F.X s)) (a : F.X s) : (D.Q F s a).trace = 1 := by
  have tr : ∀ a, (D.Q F s a).trace = ((D.Q F s a).rank : ℂ) := fun a =>
    SymPlGH.Core.matrixIdempotent_trace_eq_rank _ (D.idem a)
  have hs : ∑ a, (D.Q F s a).trace = Fintype.card Y := by
    rw [← Matrix.trace_sum]
    change (∑ a, (Matrix.of fun y y' => D.θ y (a, y'))).trace = _
    rw [D.sum, Matrix.trace_one]
  simp only [tr] at hs
  have hn : ∑ a, (D.Q F s a).rank = ∑ _a : F.X s, 1 := by
    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one, ← hcard]
    exact_mod_cast hs
  have each := (Finset.sum_eq_sum_iff_of_le (fun a _ => rank a)).1 hn a (Finset.mem_univ a)
  rw [tr, each]; simp

/-- **Lemma 14.33 (strings of numbered parts).** Let `T` be a projection on `N ⊗ S` commuting with both
actions whose range matches the simple summands by a bijection `λ_T` (multiplicity `1` exactly for
the pairs `(b, λ_T(b))`), and let `Y` be decomposed by `L_s` as in Lemma 14.32, its numbered part
`Θ_i` matching by `λ_i`. Then the string `T ⊗ Θ_i` (that is `(T ⊗ 1) P_S⁻¹ (1 ⊗ Θ_i) P_S` on
`N ⊗ S ⊗ Y`) is a projection commuting with both actions, and its range is a single numbered part with
the composed matching: the multiplicity of `(b, c)` is `1` if `c = λ_i(λ_T(b))` and `0` otherwise. -/
theorem string_matching (full : Fintype.card (F.X s) = n + 2) (W : Wedderburn (codeAlg F s n))
    (PS : F.Carrier S) (T : Matrix (H × S) (H × S) ℂ) (hT : CommutesBoth F s n (PS.pass s) (PS.pass s) T)
    (Tidem : T * T = T) (lam1 : W.B ≃ W.B) (size1 : ∀ b, W.size (lam1 b) = W.size b)
    (match1 : ∀ b c, pairMult (codeAlg F s n) W (numPass F s n (PS.pass s))
      (LinearMap.range T.mulVecLin) b c = if c = lam1 b then 1 else 0)
    (P : F.Carrier Y) (D : Decomposition F s P) (rank : ∀ a, (D.Q F s a).rank ≤ 1)
    (hcard : Fintype.card Y = Fintype.card (F.X s)) (i : Fin (n + 2)) (lam2 : W.B ≃ W.B)
    (size2 : ∀ b, W.size (lam2 b) = W.size b)
    (match2 : ∀ b c, pairMult (codeAlg F s n) W (numPass F s n (P.pass s))
      (LinearMap.range (Theta F s n D i).mulVecLin) b c = if c = lam2 b then 1 else 0) :
    CommutesBoth F s n ((PS.tensor P).pass s) ((PS.tensor P).pass s)
        (reN F s n (T ⊗ₖ (1 : Matrix Y Y ℂ)) * strT F s n PS (Theta F s n D i)) ∧
      (reN F s n (T ⊗ₖ (1 : Matrix Y Y ℂ)) * strT F s n PS (Theta F s n D i)) *
          (reN F s n (T ⊗ₖ (1 : Matrix Y Y ℂ)) * strT F s n PS (Theta F s n D i)) =
        reN F s n (T ⊗ₖ (1 : Matrix Y Y ℂ)) * strT F s n PS (Theta F s n D i) ∧
      ∀ b c, pairMult (codeAlg F s n) W (numPass F s n ((PS.tensor P).pass s))
        (LinearMap.range (reN F s n (T ⊗ₖ (1 : Matrix Y Y ℂ)) *
          strT F s n PS (Theta F s n D i)).mulVecLin) b c = if c = lam2 (lam1 b) then 1 else 0 := by
  classical
  -- the passages
  have isoS : (numPass F s n (PS.pass s))ᴴ * numPass F s n (PS.pass s) =
      (codeAlg F s n).O ⊗ₖ (1 : Matrix S S ℂ) := (AdjoiningNumbering.numbering_passage F s n PS).2.1
  have coisoS : numPass F s n (PS.pass s) * (numPass F s n (PS.pass s))ᴴ =
      (1 : Matrix S S ℂ) ⊗ₖ (codeAlg F s n).O := (AdjoiningNumbering.numbering_passage F s n PS).2.2.1
  have coisoY : numPass F s n (P.pass s) * (numPass F s n (P.pass s))ᴴ =
      (1 : Matrix Y Y ℂ) ⊗ₖ (codeAlg F s n).O := (AdjoiningNumbering.numbering_passage F s n P).2.2.1
  have iso : (numPass F s n ((PS.tensor P).pass s))ᴴ * numPass F s n ((PS.tensor P).pass s) =
      (codeAlg F s n).O ⊗ₖ (1 : Matrix (S × Y) (S × Y) ℂ) :=
    (AdjoiningNumbering.numbering_passage F s n (PS.tensor P)).2.1
  have coiso : numPass F s n ((PS.tensor P).pass s) * (numPass F s n ((PS.tensor P).pass s))ᴴ =
      (1 : Matrix (S × Y) (S × Y) ℂ) ⊗ₖ (codeAlg F s n).O :=
    (AdjoiningNumbering.numbering_passage F s n (PS.tensor P)).2.2.1
  have hρS : ∀ w, (codeAlg F s n).InNum w → (codeAlg F s n).ract (numPass F s n (PS.pass s)) w =
      rhoPass (codeAlg F s n) (numPass F s n (PS.pass s)) w := fun w _ => code_ract_eq_rho PS w
  have hρY : ∀ w, (codeAlg F s n).InNum w → (codeAlg F s n).ract (numPass F s n (P.pass s)) w =
      rhoPass (codeAlg F s n) (numPass F s n (P.pass s)) w := fun w _ => code_ract_eq_rho P w
  have hρ : ∀ w, (codeAlg F s n).InNum w → (codeAlg F s n).ract (numPass F s n ((PS.tensor P).pass s)) w =
      rhoPass (codeAlg F s n) (numPass F s n ((PS.tensor P).pass s)) w :=
    fun w _ => code_ract_eq_rho (PS.tensor P) w
  have partsY := theta_numberedParts F s n full P D
  have hcommY : (codeAlg F s n).Commutes (numPass F s n (P.pass s)) (numPass F s n (P.pass s))
      (Theta F s n D i) := partsY.1 i
  have ΘYidem : Theta F s n D i * Theta F s n D i = Theta F s n D i := by
    rw [partsY.2.2.1 i i, if_pos rfl]
  have hcommT : (codeAlg F s n).Commutes (numPass F s n (PS.pass s)) (numPass F s n (PS.pass s)) T := hT
  have T_rho : ∀ w, InN F s n w → T * rhoPass (codeAlg F s n) (numPass F s n (PS.pass s)) w =
      rhoPass (codeAlg F s n) (numPass F s n (PS.pass s)) w * T := by
    intro w hw
    have e : rhoPass (codeAlg F s n) (numPass F s n (PS.pass s)) w = rightAct F s n (PS.pass s) w :=
      conj_rightMul F s n PS w
    rw [e]; exact (hT.2 w hw).2
  have TO : T * (O ⊗ₖ (1 : Matrix S S ℂ)) = T := hT.1.2
  set X := reN F s n (T ⊗ₖ (1 : Matrix Y Y ℂ)) with hX
  set Z := strT F s n PS (Theta F s n D i) with hZ
  have Zsum : Z = ∑ a, reN F s n (rhoPass (codeAlg F s n) (numPass F s n (PS.pass s)) (gam F s n i a) ⊗ₖ
      D.Q F s a) := by
    have e : Theta F s n D i = ∑ a, rightMulM m (gam F s n i a) ⊗ₖ D.Q F s a := rfl
    rw [hZ, e, strT_sum]
    simp only [strT_rm_kron]
  have XZ : X * Z = Z * X := by
    rw [Zsum, Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [hX, reN_mul, reN_mul, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
      T_rho _ (gam_inN F s n i a), Matrix.one_mul, Matrix.mul_one]
  have Xidem : X * X = X := by rw [hX, reN_mul, ← Matrix.mul_kronecker_mul, Tidem, Matrix.one_mul]
  have Zidem : Z * Z = Z := by
    rw [hZ, strT_theta, reN_mul, (thetaAfter_projections F s n full PS D).2.1 i i, if_pos rfl]
  have hcommS : CommutesBoth F s n ((PS.tensor P).pass s) ((PS.tensor P).pass s) (X * Z) := by
    refine commutesBoth_mul F s n _ (ext_commutesBoth F s n PS P hT) ?_
    rw [hZ, strT_theta]; exact thetaAfter_commutesBoth F s n full PS D i
  have ΘSidem : X * Z * (X * Z) = X * Z := by
    calc X * Z * (X * Z) = X * (Z * X) * Z := by simp only [Matrix.mul_assoc]
      _ = X * (X * Z) * Z := by rw [XZ]
      _ = (X * X) * (Z * Z) := by simp only [Matrix.mul_assoc]
      _ = X * Z := by rw [Xidem, Zidem]
  have hcommS' : (codeAlg F s n).Commutes (numPass F s n ((PS.tensor P).pass s))
      (numPass F s n ((PS.tensor P).pass s)) (X * Z) := hcommS
  refine ⟨hcommS, ΘSidem, ?_⟩
  -- the corner ranks of `T`
  have crT : ∀ b d, cornerRank W (numPass F s n (PS.pass s)) T b d = if d = lam1 b then 1 else 0 := by
    intro b d
    have e := pairMult_eq W coisoS hρS hcommT Tidem b d
    rw [match1] at e
    split_ifs at e ⊢ with h
    · exact_mod_cast e.symm
    · exact_mod_cast e.symm
  -- the trace of the left action on the string
  have trQ := trace_Q_eq_one F s D rank hcard
  have sum_gam : ∑ a, gam F s n i a = (codeAlg F s n).u := by
    funext k
    have e := congrFun (congrFun (F.sum_slotImage s n i) k) ()
    simp only [Matrix.sum_apply] at e
    simpa only [Finset.sum_apply, CodeFamily.regularUnit, codeAlg, gam] using e
  have trace_eq : ∀ x, ((codeAlg F s n).lact (Y := S × Y) x * (X * Z)).trace =
      ((codeAlg F s n).lact (Y := S) x * T).trace := by
    intro x
    have hL : (codeAlg F s n).lact (Y := S × Y) x = reN F s n (leftAct F s n x ⊗ₖ (1 : Matrix Y Y ℂ)) :=
      (reN_leftAct F s n x).symm
    rw [hL, Zsum, hX, ← Matrix.mul_assoc, reN_mul, Matrix.mul_sum]
    simp only [reN_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.trace_sum, trace_reN,
      Matrix.trace_kronecker, trQ, mul_one]
    rw [← Matrix.trace_sum, ← Matrix.mul_sum, ← rho_sum, sum_gam, rho_unit isoS coisoS]
    change (leftAct F s n x * T * (O ⊗ₖ (1 : Matrix S S ℂ))).trace = _
    rw [Matrix.mul_assoc, TO]
    rfl
  -- the zero pattern
  have hzero : ∀ b c, c ≠ lam2 (lam1 b) →
      pairProj W (numPass F s n ((PS.tensor P).pass s)) (X * Z) b c = 0 := by
    intro b c hc
    set L := (codeAlg F s n).lact (Y := S × Y) (W.z b)
    set R := rhoPass (codeAlg F s n) (numPass F s n ((PS.tensor P).pass s)) (W.z c) with hR
    set E : W.B → Matrix (H × (S × Y)) (H × (S × Y)) ℂ := fun d =>
      reN F s n (rhoPass (codeAlg F s n) (numPass F s n (PS.pass s)) (W.z d) ⊗ₖ (1 : Matrix Y Y ℂ))
      with hE
    have hRs : R = strT F s n PS (rhoPass (codeAlg F s n) (numPass F s n (P.pass s)) (W.z c)) :=
      rho_tensor F s n PS P (z_inN W c)
    have hEs : ∀ d, E d = strT F s n PS ((codeAlg F s n).lact (Y := Y) (W.z d)) := by
      intro d
      change _ = strT F s n PS (leftMulM (codeAlg F s n).m (W.z d) ⊗ₖ (1 : Matrix Y Y ℂ))
      rw [z_central W d]
      exact (strT_rm_kron F s n PS (W.z d) 1).symm
    have Xsum : X = ∑ d, X * E d := by
      have h1 : ∑ d, E d = reN F s n ((O ⊗ₖ (1 : Matrix S S ℂ)) ⊗ₖ (1 : Matrix Y Y ℂ)) := by
        simp only [hE]
        rw [← reN_sum, ← numSum_kron, ← rho_sum, sum_z W, rho_unit isoS coisoS]
        rfl
      rw [← Matrix.mul_sum, h1, hX, reN_mul, ← Matrix.mul_kronecker_mul, TO, Matrix.one_mul]
    have f1 : R * X = X * R := by
      have e : R = rightAct F s n ((PS.tensor P).pass s) (W.z c) := conj_rightMul F s n (PS.tensor P) _
      rw [e]; exact ((ext_commutesBoth F s n PS P hT).2 _ (z_inN W c)).2.symm
    have lactO : ∀ d, (O ⊗ₖ (1 : Matrix Y Y ℂ)) * (codeAlg F s n).lact (Y := Y) (W.z d) =
        (codeAlg F s n).lact (W.z d) := by
      intro d
      change _ * (leftMulM (codeAlg F s n).m (W.z d) ⊗ₖ (1 : Matrix Y Y ℂ)) = _
      rw [← Matrix.mul_kronecker_mul, Matrix.one_mul]
      congr 1
      exact (codeAlg F s n).O_leftMulM _
    have f2 : ∀ d, R * E d = E d * R := by
      intro d
      rw [hRs, hEs, strT_mul F s n PS _ _ (lactO d), strT_mul F s n PS _ _ (proj_rho F s n P _)]
      congr 1
      exact (lact_rho_comm (Y := Y) hρY (z_inN W c)).symm
    have f3 : ∀ d, X * E d = E d * X := by
      intro d
      rw [hX, hE, reN_mul, reN_mul, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
        T_rho _ (z_inN W d)]
    have f4 : ∀ d, E d * E d = E d := by
      intro d
      rw [hE, reN_mul, ← Matrix.mul_kronecker_mul, rho_z_idem W coisoS d, Matrix.one_mul]
    have term : ∀ d, L * R * (X * E d * Z) =
        reN F s n (pairProj W (numPass F s n (PS.pass s)) T b d ⊗ₖ (1 : Matrix Y Y ℂ)) *
          strT F s n PS (pairProj W (numPass F s n (P.pass s)) (Theta F s n D i) d c) := by
      intro d
      have left : reN F s n (pairProj W (numPass F s n (PS.pass s)) T b d ⊗ₖ (1 : Matrix Y Y ℂ)) =
          L * E d * X := by
        unfold pairProj
        rw [show L = reN F s n (leftAct F s n (W.z b) ⊗ₖ (1 : Matrix Y Y ℂ)) from
          (reN_leftAct F s n _).symm]
        show _ = reN F s n (leftAct F s n (W.z b) ⊗ₖ (1 : Matrix Y Y ℂ)) *
          reN F s n (rhoPass (codeAlg F s n) (numPass F s n (PS.pass s)) (W.z d) ⊗ₖ (1 : Matrix Y Y ℂ)) *
          reN F s n (T ⊗ₖ (1 : Matrix Y Y ℂ))
        rw [reN_mul, reN_mul, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul,
          Matrix.one_mul]
        rfl
      have right : strT F s n PS (pairProj W (numPass F s n (P.pass s)) (Theta F s n D i) d c) =
          E d * R * Z := by
        unfold pairProj
        have s1 : (O ⊗ₖ (1 : Matrix Y Y ℂ)) * (rhoPass (codeAlg F s n) (numPass F s n (P.pass s)) (W.z c) *
            Theta F s n D i) = rhoPass (codeAlg F s n) (numPass F s n (P.pass s)) (W.z c) * Theta F s n D i := by
          rw [← Matrix.mul_assoc, proj_rho]
        have s2 : (O ⊗ₖ (1 : Matrix Y Y ℂ)) * Theta F s n D i = Theta F s n D i := hcommY.1.1
        rw [Matrix.mul_assoc, ← strT_mul F s n PS _ _ s1, ← strT_mul F s n PS _ _ s2, ← hEs, ← hRs,
          hZ, Matrix.mul_assoc]
      rw [left, right]
      calc L * R * (X * E d * Z) = L * (R * X) * E d * Z := by simp only [Matrix.mul_assoc]
        _ = L * X * (R * E d) * Z := by rw [f1]; simp only [Matrix.mul_assoc]
        _ = L * X * (E d * E d) * R * Z := by rw [f2, f4]; simp only [Matrix.mul_assoc]
        _ = L * (X * E d) * E d * R * Z := by simp only [Matrix.mul_assoc]
        _ = L * E d * X * (E d * R * Z) := by rw [f3]; simp only [Matrix.mul_assoc]
    change L * R * (X * Z) = 0
    rw [Xsum, Finset.sum_mul, Matrix.mul_sum]
    refine Finset.sum_eq_zero fun d _ => ?_
    rw [term]
    by_cases hd : d = lam1 b
    · have h2 : pairMult (codeAlg F s n) W (numPass F s n (P.pass s))
          (LinearMap.range (Theta F s n D i).mulVecLin) d c = 0 := by
        rw [match2, if_neg]; rw [hd]; exact hc
      rw [pairProj_eq_zero W coisoY hρY hcommY ΘYidem h2, strT_zero, Matrix.mul_zero]
    · have h1 : pairMult (codeAlg F s n) W (numPass F s n (PS.pass s))
          (LinearMap.range T.mulVecLin) b d = 0 := by
        rw [match1, if_neg hd]
      rw [pairProj_eq_zero W coisoS hρS hcommT Tidem h1, Matrix.zero_kronecker, reN_zero, Matrix.zero_mul]
  -- the corner ranks of the string
  have crS0 : ∀ b c, c ≠ lam2 (lam1 b) → cornerRank W (numPass F s n ((PS.tensor P).pass s)) (X * Z) b c = 0 := by
    intro b c hc
    have e := pairMult_eq W coiso hρ hcommS' ΘSidem b c
    rw [pairMult_eq_zero W coiso hρ hcommS' ΘSidem (hzero b c hc)] at e
    exact_mod_cast e.symm
  have crS1 : ∀ b, cornerRank W (numPass F s n ((PS.tensor P).pass s)) (X * Z) b (lam2 (lam1 b)) = 1 := by
    intro b
    have cS := trace_left_count W iso coiso hρ hcommS' ΘSidem b
    have cT := trace_left_count W isoS coisoS hρS hcommT Tidem b
    rw [trace_eq, cT] at cS
    simp only [crT, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true] at cS
    rw [Finset.sum_eq_single (lam2 (lam1 b))] at cS
    · rw [size2, size1] at cS
      have hs : (W.size b : ℂ) ≠ 0 := by exact_mod_cast (W.size_pos b).ne'
      have h := cS.symm
      rw [mul_eq_left₀ hs] at h
      exact_mod_cast h
    · intro c _ hc; rw [crS0 b c hc]; simp
    · simp
  intro b c
  have e := pairMult_eq W coiso hρ hcommS' ΘSidem b c
  rw [e]
  split_ifs with hc
  · rw [hc, crS1]; norm_num
  · rw [crS0 b c hc]; norm_num

end SymPlGH.Paper.StepsNumberedStrings
