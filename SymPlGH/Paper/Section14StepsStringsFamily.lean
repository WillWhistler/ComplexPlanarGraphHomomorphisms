module

public import SymPlGH.Paper.Section14StepsNumberedStrings

/-!
# Strings of numbered parts over any algebra of numberings (Lemma 14.33, the family form)

For an algebra of numberings `N` (`NumAlg`) with its simple summands given by matrix units, wires `S`
and `Y` passed by the list wire (passages `P_S`, `P_Y`), and the passage through `S ⊗ Y` the passage
through `Y` followed by that through `S` (`successiveCarrierPassage`):

* `strTg`: a map `B` of `N ⊗ Y` placed after `S`, `P_S⁻¹ (1 ⊗ B) P_S`;
* `rho_successive`: the right action on `N ⊗ S ⊗ Y` is the right action on `N ⊗ Y` placed after `S`;
* `string_matching_gen`: a string of a numbered part `T` of `S` (matching `λ_T`) and a numbered part
  `Θ = ∑_a rm(h_a) ⊗ Q_a` of `Y` (matching `λ`, `tr Q_a = 1`) is a single numbered part with the
  composed matching `λ ∘ λ_T`;
* `fam_string_matching`: the statement for carriers of a family of label wires, with the algebra of
  numberings of the family.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.StepsStringsFamily

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Structure
open SymPlGH.Paper.StepsNumberedAlgebra SymPlGH.Paper.StepsSingleParts SymPlGH.Paper.StepsNumberedStrings
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

variable {K : Type} [Fintype K] [DecidableEq K] (A : NumAlg K)
  {S Y : Type} [Fintype S] [DecidableEq S] [Fintype Y] [DecidableEq Y]

/-- A map of `N ⊗ S ⊗ Y`, read on `N ⊗ (S ⊗ Y)`. -/
def reNg (T : Matrix ((K × S) × Y) ((K × S) × Y) ℂ) : Matrix (K × (S × Y)) (K × (S × Y)) ℂ :=
  T.submatrix (Equiv.prodAssoc K S Y).symm (Equiv.prodAssoc K S Y).symm

theorem reNg_mul (T U : Matrix ((K × S) × Y) ((K × S) × Y) ℂ) : reNg T * reNg U = reNg (T * U) :=
  Matrix.submatrix_mul_equiv _ _ _ _ _

theorem reNg_sum {ι : Type} [Fintype ι] (T : ι → Matrix ((K × S) × Y) ((K × S) × Y) ℂ) :
    reNg (∑ j, T j) = ∑ j, reNg (T j) := by
  ext p q; simp [reNg, Matrix.sum_apply]

theorem reNg_zero : reNg (0 : Matrix ((K × S) × Y) ((K × S) × Y) ℂ) = 0 := by
  ext p q; simp [reNg]

theorem trace_reNg (T : Matrix ((K × S) × Y) ((K × S) × Y) ℂ) : (reNg T).trace = T.trace := by
  simp only [reNg, Matrix.trace, Matrix.diag, Matrix.submatrix_apply]
  exact Equiv.sum_comp (Equiv.prodAssoc K S Y).symm (fun q => T q q)

theorem reNg_lact (w : K → ℂ) :
    reNg (A.lact (Y := S) w ⊗ₖ (1 : Matrix Y Y ℂ)) = A.lact (Y := S × Y) w := by
  ext ⟨k, a, y⟩ ⟨k', a', y'⟩
  by_cases ha : a = a' <;> by_cases hy : y = y' <;>
    simp [reNg, NumAlg.lact, kroneckerMap_apply, Matrix.one_apply, ha, hy]

/-- **A map `B` of `N ⊗ Y` placed after `S`**: `P_S⁻¹ (1 ⊗ B) P_S`. -/
def strTg (PS : Matrix (S × K) (K × S) ℂ) (B : Matrix (K × Y) (K × Y) ℂ) :
    Matrix (K × (S × Y)) (K × (S × Y)) ℂ :=
  reNg ((PSᴴ ⊗ₖ (1 : Matrix Y Y ℂ)) *
    ((1 : Matrix S S ℂ) ⊗ₖ B).submatrix (Equiv.prodAssoc S K Y) (Equiv.prodAssoc S K Y) *
    (PS ⊗ₖ (1 : Matrix Y Y ℂ)))

theorem strTg_zero (PS : Matrix (S × K) (K × S) ℂ) : strTg PS (0 : Matrix (K × Y) (K × Y) ℂ) = 0 := by
  ext p q; simp [strTg, reNg]

theorem strTg_sum (PS : Matrix (S × K) (K × S) ℂ) {ι : Type} [Fintype ι] (B : ι → Matrix (K × Y) (K × Y) ℂ) :
    strTg PS (∑ j, B j) = ∑ j, strTg PS (B j) := by
  unfold strTg
  rw [StepsNumbering.numKron_sum, StepsNumbers.submatrix_finset_sum, Matrix.mul_sum, Matrix.sum_mul, reNg_sum]

theorem strTg_rm_kron (PS : Matrix (S × K) (K × S) ℂ) (v : K → ℂ) (Q : Matrix Y Y ℂ) :
    strTg PS (rightMulM A.m v ⊗ₖ Q) = reNg (rhoPass A PS v ⊗ₖ Q) := by
  unfold strTg
  rw [StepsNumbers.kron_one_kron_submatrix, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
    Matrix.one_mul, Matrix.mul_one]
  rfl

theorem strTg_mul (PS : Matrix (S × K) (K × S) ℂ) (coS : PS * PSᴴ = (1 : Matrix S S ℂ) ⊗ₖ A.O)
    (B B' : Matrix (K × Y) (K × Y) ℂ) (h : (A.O ⊗ₖ (1 : Matrix Y Y ℂ)) * B' = B') :
    strTg PS B * strTg PS B' = strTg PS (B * B') := by
  unfold strTg
  rw [reNg_mul]
  congr 1
  set e := Equiv.prodAssoc S K Y
  have mid : (PS ⊗ₖ (1 : Matrix Y Y ℂ)) * (PSᴴ ⊗ₖ (1 : Matrix Y Y ℂ)) =
      ((1 : Matrix S S ℂ) ⊗ₖ (A.O ⊗ₖ (1 : Matrix Y Y ℂ))).submatrix e e := by
    rw [← Matrix.mul_kronecker_mul, coS, Matrix.one_mul, StepsNumbers.kron_one_kron_submatrix]
  calc (PSᴴ ⊗ₖ (1 : Matrix Y Y ℂ)) * ((1 : Matrix S S ℂ) ⊗ₖ B).submatrix e e * (PS ⊗ₖ (1 : Matrix Y Y ℂ)) *
        ((PSᴴ ⊗ₖ (1 : Matrix Y Y ℂ)) * ((1 : Matrix S S ℂ) ⊗ₖ B').submatrix e e * (PS ⊗ₖ (1 : Matrix Y Y ℂ)))
      = (PSᴴ ⊗ₖ (1 : Matrix Y Y ℂ)) * (((1 : Matrix S S ℂ) ⊗ₖ B).submatrix e e *
          ((PS ⊗ₖ (1 : Matrix Y Y ℂ)) * (PSᴴ ⊗ₖ (1 : Matrix Y Y ℂ))) *
          ((1 : Matrix S S ℂ) ⊗ₖ B').submatrix e e) * (PS ⊗ₖ (1 : Matrix Y Y ℂ)) := by
        simp only [Matrix.mul_assoc]
    _ = _ := by
        rw [mid, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul,
          ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.mul_one, Matrix.mul_assoc B, h]

theorem perm5 {A B C D E : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D] [Fintype E]
    (f : A → B → C → D → E → ℂ) :
    ∑ a, ∑ b, ∑ c, ∑ d, ∑ e, f a b c d e = ∑ c, ∑ e, ∑ a, ∑ b, ∑ d, f a b c d e := by
  rw [show (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, f a b c d e) = ∑ a, ∑ b, ∑ c, ∑ e, ∑ d, f a b c d e from
    Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ =>
      Finset.sum_comm]
  rw [show (∑ a, ∑ b, ∑ c, ∑ e, ∑ d, f a b c d e) = ∑ a, ∑ c, ∑ b, ∑ e, ∑ d, f a b c d e from
    Finset.sum_congr rfl fun a _ => Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [show (∑ a, ∑ b, ∑ e, ∑ d, f a b c d e) = ∑ a, ∑ e, ∑ b, ∑ d, f a b c d e from
    Finset.sum_congr rfl fun a _ => Finset.sum_comm]
  exact Finset.sum_comm

/-- **The right action through a successive passage** is the right action through the second wire
placed after the first: `ρ_{S ⊗ Y}(w) = P_S⁻¹ (1 ⊗ ρ_Y(w)) P_S`. -/
theorem rho_successive (PS : Matrix (S × K) (K × S) ℂ) (PY : Matrix (Y × K) (K × Y) ℂ) (w : K → ℂ) :
    rhoPass A (successiveCarrierPassage PS PY) w = strTg PS (rhoPass A PY w) := by
  ext ⟨u', s', y'⟩ ⟨u, s, y⟩
  simp only [rhoPass, strTg, reNg, Matrix.submatrix_apply, Equiv.prodAssoc_symm_apply, Matrix.mul_apply,
    Fintype.sum_prod_type, Matrix.conjTranspose_apply, successiveCarrierPassage_apply, kroneckerMap_apply,
    Matrix.one_apply, Equiv.prodAssoc_apply]
  simp only [star_sum, star_mul, Finset.sum_mul, Finset.mul_sum, ite_mul, mul_ite, one_mul, mul_one, zero_mul,
    mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_ite_irrel,
    Finset.sum_const_zero]
  simp only [Prod.mk.injEq, ite_and, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  refine Finset.sum_congr rfl fun s1 _ => ?_
  rw [perm5]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
  ring

/-- The left support of the right action through a passage. -/
theorem proj_rho_g (PY : Matrix (Y × K) (K × Y) ℂ) (isoY : PYᴴ * PY = A.O ⊗ₖ (1 : Matrix Y Y ℂ))
    (coY : PY * PYᴴ = (1 : Matrix Y Y ℂ) ⊗ₖ A.O) (w : K → ℂ) :
    (A.O ⊗ₖ (1 : Matrix Y Y ℂ)) * rhoPass A PY w = rhoPass A PY w := by
  unfold rhoPass
  rw [← isoY]
  calc PYᴴ * PY * (PYᴴ * ((1 : Matrix Y Y ℂ) ⊗ₖ rightMulM A.m w) * PY)
      = PYᴴ * (((1 : Matrix Y Y ℂ) ⊗ₖ A.O) * ((1 : Matrix Y Y ℂ) ⊗ₖ rightMulM A.m w)) * PY := by
        rw [← coY]; simp only [Matrix.mul_assoc]
    _ = _ := by rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, A.O_rightMulM]

/-- The right support of the right action through a passage. -/
theorem rho_proj_g (PY : Matrix (Y × K) (K × Y) ℂ) (isoY : PYᴴ * PY = A.O ⊗ₖ (1 : Matrix Y Y ℂ))
    (coY : PY * PYᴴ = (1 : Matrix Y Y ℂ) ⊗ₖ A.O) (w : K → ℂ) :
    rhoPass A PY w * (A.O ⊗ₖ (1 : Matrix Y Y ℂ)) = rhoPass A PY w := by
  unfold rhoPass
  rw [← isoY]
  calc PYᴴ * ((1 : Matrix Y Y ℂ) ⊗ₖ rightMulM A.m w) * PY * (PYᴴ * PY)
      = PYᴴ * (((1 : Matrix Y Y ℂ) ⊗ₖ rightMulM A.m w) * ((1 : Matrix Y Y ℂ) ⊗ₖ A.O)) * PY := by
        rw [← coY]; simp only [Matrix.mul_assoc]
    _ = _ := by rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, A.rightMulM_O]

/-- A map of `N ⊗ Y` whose blocks are right multiplications. -/
theorem eq_sum_rm_kron_g (B : Matrix (K × Y) (K × Y) ℂ) (x : Y → Y → K → ℂ)
    (hB : ∀ y y', (Matrix.of fun p q => B (p, y) (q, y')) = rightMulM A.m (x y y')) :
    B = ∑ y, ∑ y', rightMulM A.m (x y y') ⊗ₖ Matrix.single y y' (1 : ℂ) := by
  ext ⟨k', a⟩ ⟨k, b⟩
  have e := congrFun (congrFun (hB a b) k') k
  simp only [Matrix.of_apply] at e
  rw [e]
  simp only [Matrix.sum_apply, kroneckerMap_apply, Matrix.single_apply]
  rw [Finset.sum_eq_single a, Finset.sum_eq_single b]
  · simp
  · intro y' _ hy; simp [hy]
  · simp
  · intro y _ hy; refine Finset.sum_eq_zero fun y' _ => ?_; simp [hy]
  · simp

/-- **Lemma 14.33 (strings of numbered parts), over any algebra of numberings.** Let `T` be a projection on
`N ⊗ S` commuting with both actions, its range matching the simple summands by a bijection `λ_T`, and let
`Θ = ∑_a rm(h_a) ⊗ Q_a` be a projection on `N ⊗ Y` commuting with both actions (`h_a ∈ N` of sum `1`,
`tr Q_a = 1`), its range matching by `λ`. With the passage through `S ⊗ Y` the passage through `Y`
followed by that through `S`, the string `(T ⊗ 1) P_S⁻¹ (1 ⊗ Θ) P_S` is a projection commuting with
both actions, and its range is a single numbered part with the composed matching: the multiplicity of
`(b, c)` is `1` if `c = λ(λ_T(b))` and `0` otherwise. -/
theorem string_matching_gen (W : Wedderburn A) (PS : Matrix (S × K) (K × S) ℂ) (PY : Matrix (Y × K) (K × Y) ℂ)
    (isoS : PSᴴ * PS = A.O ⊗ₖ (1 : Matrix S S ℂ)) (coS : PS * PSᴴ = (1 : Matrix S S ℂ) ⊗ₖ A.O)
    (isoY : PYᴴ * PY = A.O ⊗ₖ (1 : Matrix Y Y ℂ)) (coY : PY * PYᴴ = (1 : Matrix Y Y ℂ) ⊗ₖ A.O)
    (iso : (successiveCarrierPassage PS PY)ᴴ * successiveCarrierPassage PS PY =
      A.O ⊗ₖ (1 : Matrix (S × Y) (S × Y) ℂ))
    (co : successiveCarrierPassage PS PY * (successiveCarrierPassage PS PY)ᴴ =
      (1 : Matrix (S × Y) (S × Y) ℂ) ⊗ₖ A.O)
    (hρS : ∀ w, A.InNum w → A.ract PS w = rhoPass A PS w)
    (hρY : ∀ w, A.InNum w → A.ract PY w = rhoPass A PY w)
    (hρ : ∀ w, A.InNum w → A.ract (successiveCarrierPassage PS PY) w =
      rhoPass A (successiveCarrierPassage PS PY) w)
    (pvIn : ∀ a b w, A.InNum w → A.InNum (listPv PY a b w))
    (T : Matrix (K × S) (K × S) ℂ) (hT : A.Commutes PS PS T) (Tidem : T * T = T)
    (lam1 : W.B ≃ W.B) (size1 : ∀ b, W.size (lam1 b) = W.size b)
    (match1 : ∀ b c, pairMult A W PS (LinearMap.range T.mulVecLin) b c = if c = lam1 b then 1 else 0)
    {X : Type} [Fintype X] (Θ : Matrix (K × Y) (K × Y) ℂ) (hΘ : A.Commutes PY PY Θ) (Θidem : Θ * Θ = Θ)
    (h : X → K → ℂ) (Q : X → Matrix Y Y ℂ) (hN : ∀ a, A.InNum (h a)) (hsum : ∑ a, h a = A.u)
    (form : Θ = ∑ a, rightMulM A.m (h a) ⊗ₖ Q a) (trQ : ∀ a, (Q a).trace = 1)
    (lam2 : W.B ≃ W.B) (size2 : ∀ b, W.size (lam2 b) = W.size b)
    (match2 : ∀ b c, pairMult A W PY (LinearMap.range Θ.mulVecLin) b c = if c = lam2 b then 1 else 0) :
    A.Commutes (successiveCarrierPassage PS PY) (successiveCarrierPassage PS PY)
        (reNg (T ⊗ₖ (1 : Matrix Y Y ℂ)) * strTg PS Θ) ∧
      reNg (T ⊗ₖ (1 : Matrix Y Y ℂ)) * strTg PS Θ * (reNg (T ⊗ₖ (1 : Matrix Y Y ℂ)) * strTg PS Θ) =
        reNg (T ⊗ₖ (1 : Matrix Y Y ℂ)) * strTg PS Θ ∧
      ∀ b c, pairMult A W (successiveCarrierPassage PS PY)
        (LinearMap.range (reNg (T ⊗ₖ (1 : Matrix Y Y ℂ)) * strTg PS Θ).mulVecLin) b c =
          if c = lam2 (lam1 b) then 1 else 0 := by
  classical
  set Pn := successiveCarrierPassage PS PY with hPn
  have T_rho : ∀ w, A.InNum w → T * rhoPass A PS w = rhoPass A PS w * T := by
    intro w hw; rw [← hρS w hw]; exact (hT.2 w hw).2
  have TO : T * (A.O ⊗ₖ (1 : Matrix S S ℂ)) = T := hT.1.2
  have OT : (A.O ⊗ₖ (1 : Matrix S S ℂ)) * T = T := hT.1.1
  have OΘ : (A.O ⊗ₖ (1 : Matrix Y Y ℂ)) * Θ = Θ := hΘ.1.1
  set X := reNg (T ⊗ₖ (1 : Matrix Y Y ℂ)) with hX
  set Z := strTg PS Θ with hZ
  have Zsum : Z = ∑ a, reNg (rhoPass A PS (h a) ⊗ₖ Q a) := by
    rw [hZ, form, strTg_sum]
    simp only [strTg_rm_kron]
  have XZ : X * Z = Z * X := by
    rw [Zsum, Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [hX, reNg_mul, reNg_mul, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
      T_rho _ (hN a), Matrix.one_mul, Matrix.mul_one]
  have Xidem : X * X = X := by rw [hX, reNg_mul, ← Matrix.mul_kronecker_mul, Tidem, Matrix.one_mul]
  have Zidem : Z * Z = Z := by rw [hZ, strTg_mul A PS coS _ _ OΘ, Θidem]
  have ΘSidem : X * Z * (X * Z) = X * Z := by
    calc X * Z * (X * Z) = X * (Z * X) * Z := by simp only [Matrix.mul_assoc]
      _ = X * (X * Z) * Z := by rw [XZ]
      _ = (X * X) * (Z * Z) := by simp only [Matrix.mul_assoc]
      _ = X * Z := by rw [Xidem, Zidem]
  -- the right action on the string
  have hρt : ∀ w, rhoPass A Pn w = strTg PS (rhoPass A PY w) := fun w => rho_successive A PS PY w
  have ρY_sum : ∀ w, A.InNum w → rhoPass A PY w =
      ∑ y, ∑ y', rightMulM A.m (listPv PY y y' w) ⊗ₖ Matrix.single y y' (1 : ℂ) := by
    intro w hw
    refine eq_sum_rm_kron_g A _ _ fun y y' => ?_
    rw [← hρY w hw]
    exact blk_ract A PY w y y'
  have X_rho : ∀ w, A.InNum w → X * rhoPass A Pn w = rhoPass A Pn w * X := by
    intro w hw
    rw [hρt, ρY_sum w hw, strTg_sum]
    simp only [strTg_sum, strTg_rm_kron, Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun y' _ => ?_
    rw [hX, reNg_mul, reNg_mul, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
      T_rho _ (pvIn y y' w hw), Matrix.one_mul, Matrix.mul_one]
  have hOS : (A.O ⊗ₖ (1 : Matrix (S × Y) (S × Y) ℂ)) = reNg ((A.O ⊗ₖ (1 : Matrix S S ℂ)) ⊗ₖ (1 : Matrix Y Y ℂ)) := by
    rw [← lact_unit A, ← lact_unit A, reNg_lact]
  have hcommS : A.Commutes Pn Pn (X * Z) := by
    refine ⟨⟨?_, ?_⟩, fun w hw => ⟨?_, ?_⟩⟩
    · rw [← Matrix.mul_assoc, hOS, hX, reNg_mul, ← Matrix.mul_kronecker_mul, OT, Matrix.one_mul]
    · rw [Matrix.mul_assoc, Zsum, Matrix.sum_mul, hOS]
      congr 1
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [reNg_mul, ← Matrix.mul_kronecker_mul, rho_proj_g A PS isoS coS, Matrix.mul_one]
    · rw [← reNg_lact A w]
      have hZl : Z * reNg (A.lact w ⊗ₖ (1 : Matrix Y Y ℂ)) = reNg (A.lact w ⊗ₖ (1 : Matrix Y Y ℂ)) * Z := by
        rw [Zsum, Matrix.sum_mul, Matrix.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [reNg_mul, reNg_mul, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul,
          Matrix.mul_one, lact_rho_comm (Y := S) hρS (hN a)]
      have hXl : X * reNg (A.lact w ⊗ₖ (1 : Matrix Y Y ℂ)) = reNg (A.lact w ⊗ₖ (1 : Matrix Y Y ℂ)) * X := by
        rw [hX, reNg_mul, reNg_mul, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul,
          (hT.2 w hw).1]
      rw [Matrix.mul_assoc, hZl, ← Matrix.mul_assoc, hXl, Matrix.mul_assoc]
    · rw [hρ w hw]
      have hZr : Z * rhoPass A Pn w = rhoPass A Pn w * Z := by
        rw [hρt, hZ, strTg_mul A PS coS _ _ (proj_rho_g A PY isoY coY w), strTg_mul A PS coS _ _ OΘ]
        congr 1
        rw [← hρY w hw]; exact (hΘ.2 w hw).2
      rw [Matrix.mul_assoc, hZr, ← Matrix.mul_assoc, X_rho w hw, Matrix.mul_assoc]
  refine ⟨hcommS, ΘSidem, ?_⟩
  have hcommT : A.Commutes PS PS T := hT
  have crT : ∀ b d, cornerRank W PS T b d = if d = lam1 b then 1 else 0 := by
    intro b d
    have e := pairMult_eq W coS hρS hcommT Tidem b d
    rw [match1] at e
    split_ifs at e ⊢ with h
    · exact_mod_cast e.symm
    · exact_mod_cast e.symm
  have trace_eq : ∀ x, (A.lact (Y := S × Y) x * (X * Z)).trace = (A.lact (Y := S) x * T).trace := by
    intro x
    rw [← reNg_lact A x, Zsum, hX, ← Matrix.mul_assoc, reNg_mul, Matrix.mul_sum]
    simp only [reNg_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.trace_sum, trace_reNg,
      Matrix.trace_kronecker, trQ, mul_one]
    rw [← Matrix.trace_sum, ← Matrix.mul_sum, ← rho_sum, hsum, rho_unit isoS coS, Matrix.mul_assoc, TO]
  have hzero : ∀ b c, c ≠ lam2 (lam1 b) → pairProj W Pn (X * Z) b c = 0 := by
    intro b c hc
    set L := A.lact (Y := S × Y) (W.z b)
    set R := rhoPass A Pn (W.z c) with hR
    set E : W.B → Matrix (K × (S × Y)) (K × (S × Y)) ℂ := fun d =>
      reNg (rhoPass A PS (W.z d) ⊗ₖ (1 : Matrix Y Y ℂ)) with hE
    have hRs : R = strTg PS (rhoPass A PY (W.z c)) := hρt _
    have hEs : ∀ d, E d = strTg PS (A.lact (Y := Y) (W.z d)) := by
      intro d
      change _ = strTg PS (leftMulM A.m (W.z d) ⊗ₖ (1 : Matrix Y Y ℂ))
      rw [z_central W d]
      exact (strTg_rm_kron A PS (W.z d) 1).symm
    have Xsum : X = ∑ d, X * E d := by
      have h1 : ∑ d, E d = reNg ((A.O ⊗ₖ (1 : Matrix S S ℂ)) ⊗ₖ (1 : Matrix Y Y ℂ)) := by
        simp only [hE]
        rw [← reNg_sum, ← StepsNumbering.numSum_kron, ← rho_sum, sum_z W, rho_unit isoS coS]
      rw [← Matrix.mul_sum, h1, hX, reNg_mul, ← Matrix.mul_kronecker_mul, TO, Matrix.one_mul]
    have f1 : R * X = X * R := (X_rho _ (z_inN W c)).symm
    have lactO : ∀ d, (A.O ⊗ₖ (1 : Matrix Y Y ℂ)) * A.lact (Y := Y) (W.z d) = A.lact (W.z d) := by
      intro d
      change _ * (leftMulM A.m (W.z d) ⊗ₖ (1 : Matrix Y Y ℂ)) = _
      rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, A.O_leftMulM]
      rfl
    have f2 : ∀ d, R * E d = E d * R := by
      intro d
      rw [hRs, hEs, strTg_mul A PS coS _ _ (lactO d), strTg_mul A PS coS _ _ (proj_rho_g A PY isoY coY _)]
      congr 1
      exact (lact_rho_comm (Y := Y) hρY (z_inN W c)).symm
    have f3 : ∀ d, X * E d = E d * X := by
      intro d
      rw [hX, hE, reNg_mul, reNg_mul, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
        T_rho _ (z_inN W d)]
    have f4 : ∀ d, E d * E d = E d := by
      intro d
      rw [hE, reNg_mul, ← Matrix.mul_kronecker_mul, rho_z_idem W coS d, Matrix.one_mul]
    have term : ∀ d, L * R * (X * E d * Z) =
        reNg (pairProj W PS T b d ⊗ₖ (1 : Matrix Y Y ℂ)) * strTg PS (pairProj W PY Θ d c) := by
      intro d
      have left : reNg (pairProj W PS T b d ⊗ₖ (1 : Matrix Y Y ℂ)) = L * E d * X := by
        unfold pairProj
        rw [show L = reNg (A.lact (Y := S) (W.z b) ⊗ₖ (1 : Matrix Y Y ℂ)) from (reNg_lact A _).symm]
        show _ = reNg (A.lact (Y := S) (W.z b) ⊗ₖ (1 : Matrix Y Y ℂ)) *
          reNg (rhoPass A PS (W.z d) ⊗ₖ (1 : Matrix Y Y ℂ)) * reNg (T ⊗ₖ (1 : Matrix Y Y ℂ))
        rw [reNg_mul, reNg_mul, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul,
          Matrix.one_mul]
      have right : strTg PS (pairProj W PY Θ d c) = E d * R * Z := by
        unfold pairProj
        have s1 : (A.O ⊗ₖ (1 : Matrix Y Y ℂ)) * (rhoPass A PY (W.z c) * Θ) = rhoPass A PY (W.z c) * Θ := by
          rw [← Matrix.mul_assoc, proj_rho_g A PY isoY coY]
        rw [Matrix.mul_assoc, ← strTg_mul A PS coS _ _ s1, ← strTg_mul A PS coS _ _ OΘ, ← hEs, ← hRs,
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
    · have h2 : pairMult A W PY (LinearMap.range Θ.mulVecLin) d c = 0 := by
        rw [match2, if_neg]; rw [hd]; exact hc
      rw [pairProj_eq_zero W coY hρY hΘ Θidem h2, strTg_zero, Matrix.mul_zero]
    · have h1 : pairMult A W PS (LinearMap.range T.mulVecLin) b d = 0 := by
        rw [match1, if_neg hd]
      rw [pairProj_eq_zero W coS hρS hcommT Tidem h1, Matrix.zero_kronecker, reNg_zero, Matrix.zero_mul]
  have crS0 : ∀ b c, c ≠ lam2 (lam1 b) → cornerRank W Pn (X * Z) b c = 0 := by
    intro b c hc
    have e := pairMult_eq W co hρ hcommS ΘSidem b c
    rw [pairMult_eq_zero W co hρ hcommS ΘSidem (hzero b c hc)] at e
    exact_mod_cast e.symm
  have crS1 : ∀ b, cornerRank W Pn (X * Z) b (lam2 (lam1 b)) = 1 := by
    intro b
    have cS := trace_left_count W iso co hρ hcommS ΘSidem b
    have cT := trace_left_count W isoS coS hρS hcommT Tidem b
    rw [trace_eq, cT] at cS
    simp only [crT, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true] at cS
    rw [Finset.sum_eq_single (lam2 (lam1 b))] at cS
    · rw [size2, size1] at cS
      have hs : (W.size b : ℂ) ≠ 0 := by exact_mod_cast (W.size_pos b).ne'
      have h' := cS.symm
      rw [mul_eq_left₀ hs] at h'
      exact_mod_cast h'
    · intro c _ hc; rw [crS0 b c hc]; simp
    · simp
  intro b c
  have e := pairMult_eq W co hρ hcommS ΘSidem b c
  rw [e]
  split_ifs with hc
  · rw [hc, crS1]; norm_num
  · rw [crS0 b c hc]; norm_num

/-- The inverse passage takes values in `N` when the passage is supported on `N`. -/
theorem pvIn_of_reg (PY : Matrix (Y × K) (K × Y) ℂ) (reg : PY * (A.O ⊗ₖ (1 : Matrix Y Y ℂ)) = PY)
    (a y : Y) (w : K → ℂ) : A.InNum (listPv PY a y w) := by
  have regH : (A.O ⊗ₖ (1 : Matrix Y Y ℂ)) * PYᴴ = PYᴴ := by
    have h := congrArg Matrix.conjTranspose reg
    rwa [Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker, A.O_adj,
      Matrix.conjTranspose_one] at h
  funext t
  simp only [Matrix.mulVec, dotProduct, listPv, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun h _ => ?_
  have e := congrFun (congrFun regH (t, a)) (y, h)
  rw [Matrix.mul_apply, Fintype.sum_prod_type] at e
  rw [← e, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_eq_single a]
  · simp only [kroneckerMap_apply, Matrix.one_apply, ite_true, mul_one]; ring
  · intro c _ hc; simp [Ne.symm hc]
  · simp

/-- Projections of rank at most one, as many as the dimension, with sum `1`, have trace `1`. -/
theorem trace_eq_one_of_rank {X : Type} [Fintype X] (Q : X → Matrix Y Y ℂ) (idem : ∀ a, Q a * Q a = Q a)
    (sum : ∑ a, Q a = 1) (rank : ∀ a, (Q a).rank ≤ 1) (hcard : Fintype.card Y = Fintype.card X) (a : X) :
    (Q a).trace = 1 := by
  have tr : ∀ a, (Q a).trace = ((Q a).rank : ℂ) := fun a =>
    SymPlGH.Core.matrixIdempotent_trace_eq_rank _ (idem a)
  have hs : ∑ a, (Q a).trace = Fintype.card Y := by
    rw [← Matrix.trace_sum, sum, Matrix.trace_one]
  simp only [tr] at hs
  have hn : ∑ a, (Q a).rank = ∑ _a : X, 1 := by
    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one, ← hcard]
    exact_mod_cast hs
  have each := (Finset.sum_eq_sum_iff_of_le (fun a _ => rank a)).1 hn a (Finset.mem_univ a)
  rw [tr, each]; simp

section Family

open SymPlGH.Paper.StepsFamilyNumbering SymPlGH.Paper.StepsFamilySingle

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} {n : ℕ} {sort : Fin (n + 2) → σ}
  {k : ℕ} (R : F.SlotResolution sort k) (full : ∀ s, F.slotCount sort s = Fintype.card (F.X s))

/-- **Lemma 14.33 (strings of numbered parts) for a family of label wires**, with the algebra of
numberings `N` of the family and its simple summands given by matrix units. Let `T` be a projection on
`N ⊗ S` commuting with both actions, for a carrier `S` of the family, whose range matches the simple
summands by a bijection `λ_T`; and let a carrier `Y` be decomposed by the wire `L_s` as in Lemma 14.32
(projections of rank at most one, `dim Y = dim L_s`), its numbered part `Θ_j` matching by `λ_j`. Then
the string `(T ⊗ 1) P_S⁻¹ (1 ⊗ Θ_j) P_S` on `N ⊗ S ⊗ Y` is a projection commuting with both actions,
and its range is a single numbered part of the carrier `S ⊗ Y` with the composed matching
`λ_j ∘ λ_T`. -/
theorem fam_string_matching (W : Wedderburn (famAlg R)) (PS : F.Carrier S) (T : Matrix (Fin k × S) (Fin k × S) ℂ)
    (hT : (famAlg R).Commutes (F.compPass PS sort R.ι) (F.compPass PS sort R.ι) T) (Tidem : T * T = T)
    (lam1 : W.B ≃ W.B) (size1 : ∀ b, W.size (lam1 b) = W.size b)
    (match1 : ∀ b c, pairMult (famAlg R) W (F.compPass PS sort R.ι) (LinearMap.range T.mulVecLin) b c =
      if c = lam1 b then 1 else 0)
    (s : σ) (P : F.Carrier Y) (θ : Matrix Y (F.X s × Y) ℂ)
    (hθ : CodeFamily.Carrier.Hom ((F.lineCarrier s).tensor P) P θ)
    (herm : ∀ a, (NumWires.decQ θ a).IsHermitian)
    (idem : ∀ a, NumWires.decQ θ a * NumWires.decQ θ a = NumWires.decQ θ a)
    (sum : ∑ a, NumWires.decQ θ a = 1) (rank : ∀ a, (NumWires.decQ θ a).rank ≤ 1)
    (hcard : Fintype.card Y = Fintype.card (F.X s)) (j : Fin (F.slotCount sort s))
    (lam2 : W.B ≃ W.B) (size2 : ∀ b, W.size (lam2 b) = W.size b)
    (match2 : ∀ b c, pairMult (famAlg R) W (F.compPass P sort R.ι)
      (LinearMap.range ((famWires R full).Theta θ j).mulVecLin) b c = if c = lam2 b then 1 else 0) :
    (famAlg R).Commutes (F.compPass (PS.tensor P) sort R.ι) (F.compPass (PS.tensor P) sort R.ι)
        (reNg (T ⊗ₖ (1 : Matrix Y Y ℂ)) * strTg (F.compPass PS sort R.ι) ((famWires R full).Theta θ j)) ∧
      reNg (T ⊗ₖ (1 : Matrix Y Y ℂ)) * strTg (F.compPass PS sort R.ι) ((famWires R full).Theta θ j) *
          (reNg (T ⊗ₖ (1 : Matrix Y Y ℂ)) * strTg (F.compPass PS sort R.ι) ((famWires R full).Theta θ j)) =
        reNg (T ⊗ₖ (1 : Matrix Y Y ℂ)) * strTg (F.compPass PS sort R.ι) ((famWires R full).Theta θ j) ∧
      ∀ b c, pairMult (famAlg R) W (F.compPass (PS.tensor P) sort R.ι)
        (LinearMap.range (reNg (T ⊗ₖ (1 : Matrix Y Y ℂ)) *
          strTg (F.compPass PS sort R.ι) ((famWires R full).Theta θ j)).mulVecLin) b c =
          if c = lam2 (lam1 b) then 1 else 0 := by
  have parts := (famWires R full).Theta_parts θ herm idem sum
  let LS := famPass R full PS
  let LY := famPass R full P
  let LT := famPass R full (PS.tensor P)
  have ct : F.compPass (PS.tensor P) sort R.ι =
      successiveCarrierPassage (F.compPass PS sort R.ι) (F.compPass P sort R.ι) := CodeFamily.compPass_tensor R PS P
  have iso := LT.iso
  have co := LT.coiso
  change (F.compPass (PS.tensor P) sort R.ι)ᴴ * F.compPass (PS.tensor P) sort R.ι = _ at iso
  change F.compPass (PS.tensor P) sort R.ι * (F.compPass (PS.tensor P) sort R.ι)ᴴ = _ at co
  have hρ : ∀ w, (famAlg R).InNum w → (famAlg R).ract (F.compPass (PS.tensor P) sort R.ι) w =
      rhoPass (famAlg R) (F.compPass (PS.tensor P) sort R.ι) w := fun w _ => fam_ract_eq_rho R (PS.tensor P) w
  rw [ct] at iso co hρ ⊢
  exact string_matching_gen (famAlg R) W (F.compPass PS sort R.ι) (F.compPass P sort R.ι)
    LS.iso LS.coiso LY.iso LY.coiso iso co (fun w _ => fam_ract_eq_rho R PS w)
    (fun w _ => fam_ract_eq_rho R P w) hρ (fun a b w _ => pvIn_of_reg (famAlg R) _ LY.reg a b w)
    T hT Tidem lam1 size1 match1 ((famWires R full).Theta θ j) (fam_Theta_commutes R full s P θ hθ j)
    (by rw [parts.2.2.1 j j, if_pos rfl]) ((famWires R full).γ s j) (NumWires.decQ θ)
    ((famWires R full).inN s j) ((famWires R full).sum_x s j) rfl
    (trace_eq_one_of_rank (NumWires.decQ θ) idem sum rank (by rw [hcard]))
    lam2 size2 match2

end Family

end SymPlGH.Paper.StepsStringsFamily
