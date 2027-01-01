module

public import SymPlGH.Paper.Section15StepsLiftsBalance
public import SymPlGH.Paper.Section15StepsLiftsPassing

/-!
# Section 15.11, Lemma 15.45 (proof): the passage of a lift through the empty string

For a lift `X^♮` at a place (Lemma 15.43(iv)), the passage `R_{X,∅}` through the empty string is the
canonical identification `X^♮ ⊗_𝒩 𝒩 = X^♮ = 𝒩 ⊗_𝒩 X^♮`.

* `liftSrcProj`, `liftTgtProj`: the projections onto `X^♮ ⊗_𝒩 (𝒩 ⊗ ∅)` and `(𝒩 ⊗ ∅) ⊗_𝒩 X^♮`.
* `emptyInR`, `emptyInL`: `x ↦ x ⊗ 𝟙` and `x ↦ 𝟙 ⊗ x`.
* `emptyPassage`: the canonical identification `X^♮ ⊗_𝒩 𝒩 → X^♮ → 𝒩 ⊗_𝒩 X^♮`.
* `emptyPassage_isLiftPassage`: it is a passage of the lift through the empty string (when some
  passage through the empty string exists, the two projections being then self-adjoint).
* `liftPassage_empty`: by the uniqueness of Lemma 15.43(iv), `R_{X,∅}` is the canonical
  identification: it passes the identity of `𝒩` unchanged.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.TwoSorted
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

instance strType_nil_unique (q : ℕ) : Unique (strType q []) := inferInstanceAs (Unique Unit)

/-! ### Projections and isometries -/

/-- A projection `P` with `J^* P J = 1` and `P J A = P` is the range of the isometry `P J`, and
`J^* P = A`. -/
theorem proj_isometry_of {S L : Type} [Fintype S] [Fintype L] [DecidableEq L] (P : Matrix S S ℂ)
    (J : Matrix S L ℂ) (A : Matrix L S ℂ) (hPh : Pᴴ = P) (hPP : P * P = P) (hJ : Jᴴ * P * J = 1)
    (hPJA : P * J * A = P) :
    Jᴴ * P = A ∧ (P * J)ᴴ * (P * J) = 1 ∧ (P * J) * (P * J)ᴴ = P := by
  have hA : Jᴴ * P = A := by
    calc Jᴴ * P = Jᴴ * (P * J * A) := by rw [hPJA]
      _ = (Jᴴ * P * J) * A := by simp only [Matrix.mul_assoc]
      _ = A := by rw [hJ, Matrix.one_mul]
  refine ⟨hA, ?_, ?_⟩
  · rw [Matrix.conjTranspose_mul, hPh, Matrix.mul_assoc, ← Matrix.mul_assoc P P, hPP, ← Matrix.mul_assoc, hJ]
  · rw [Matrix.conjTranspose_mul, hPh, Matrix.mul_assoc, hA, ← Matrix.mul_assoc, hPJA]

/-! ### Reading a padding through the host -/

theorem sum_perm6 {A B C D E F : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D] [Fintype E] [Fintype F]
    (T : A → B → C → D → E → F → ℂ) :
    ∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ f, T a b c d e f = ∑ f, ∑ d, ∑ e, ∑ a, ∑ c, ∑ b, T a b c d e f := by
  calc ∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ f, T a b c d e f
      = ∑ a, ∑ b, ∑ c, ∑ d, ∑ f, ∑ e, T a b c d e f :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ a, ∑ b, ∑ c, ∑ f, ∑ d, ∑ e, T a b c d e f :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
          Finset.sum_comm
    _ = ∑ a, ∑ b, ∑ f, ∑ c, ∑ d, ∑ e, T a b c d e f :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ a, ∑ f, ∑ b, ∑ c, ∑ d, ∑ e, T a b c d e f := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ f, ∑ a, ∑ b, ∑ c, ∑ d, ∑ e, T a b c d e f := Finset.sum_comm
    _ = ∑ f, ∑ a, ∑ b, ∑ d, ∑ c, ∑ e, T a b c d e f :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ f, ∑ a, ∑ d, ∑ b, ∑ c, ∑ e, T a b c d e f :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ f, ∑ d, ∑ a, ∑ b, ∑ c, ∑ e, T a b c d e f :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ f, ∑ d, ∑ a, ∑ b, ∑ e, ∑ c, T a b c d e f :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ f, ∑ d, ∑ a, ∑ e, ∑ b, ∑ c, T a b c d e f :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ f, ∑ d, ∑ e, ∑ a, ∑ b, ∑ c, T a b c d e f :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ f, ∑ d, ∑ e, ∑ a, ∑ c, ∑ b, T a b c d e f :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm

theorem sum_perm3 {A B C : Type} [Fintype A] [Fintype B] [Fintype C] (T : A → B → C → ℂ) :
    ∑ a, ∑ b, ∑ c, T a b c = ∑ c, ∑ a, ∑ b, T a b c := by
  calc ∑ a, ∑ b, ∑ c, T a b c = ∑ a, ∑ c, ∑ b, T a b c := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = _ := Finset.sum_comm

theorem sum_perm4_last {A B C D : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D] (T : A → B → C → D → ℂ) :
    ∑ a, ∑ b, ∑ c, ∑ d, T a b c d = ∑ d, ∑ a, ∑ b, ∑ c, T a b c d := by
  calc ∑ a, ∑ b, ∑ c, ∑ d, T a b c d = ∑ a, ∑ b, ∑ d, ∑ c, T a b c d :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ a, ∑ d, ∑ b, ∑ c, T a b c d := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = _ := Finset.sum_comm

theorem padding_of_host_core {D M E H L Xo : Type} [Fintype D] [DecidableEq D] [Fintype M] [DecidableEq M]
    [Fintype E] [DecidableEq E] [Fintype H] [DecidableEq H] [Fintype L] [DecidableEq L] [Fintype Xo] [DecidableEq Xo]
    (ε : Matrix D (M × H) ℂ) (ε0 : Matrix M (M × E) ℂ) (ψ : Matrix (H × Xo) (L × H) ℂ)
    (R : Matrix (E × L) (L × E) ℂ) (φ : Matrix (M × L) (Xo × M) ℂ) (C : Matrix (D × Xo) (Xo × D) ℂ)
    (host : (ε ⊗ₖ (1 : Matrix Xo Xo ℂ)) * ((1 : Matrix M M ℂ) ⊗ₖ ψ).submatrix (Equiv.prodAssoc M H Xo) id *
      ((φ ⊗ₖ (1 : Matrix H H ℂ)).submatrix (Equiv.prodAssoc M L H).symm (Equiv.prodAssoc Xo M H).symm) =
      C * ((1 : Matrix Xo Xo ℂ) ⊗ₖ ε))
    (core : ∀ m2 x2 xo' m n, ∑ m1, ∑ n1, ∑ x3, ε0 m2 (m1, n1) * R (n1, x2) (x3, n) * φ (m1, x3) (xo', m) =
      ∑ m', φ (m2, x2) (xo', m') * ε0 m' (m, n)) :
    ((ε * (ε0 ⊗ₖ (1 : Matrix H H ℂ))) ⊗ₖ (1 : Matrix Xo Xo ℂ)) *
      ((1 : Matrix M M ℂ) ⊗ₖ ((1 : Matrix E E ℂ) ⊗ₖ ψ)).submatrix
        ((Equiv.prodAssoc (M × E) H Xo).trans (Equiv.prodAssoc M E (H × Xo))) id *
      (((1 : Matrix M M ℂ) ⊗ₖ R) ⊗ₖ (1 : Matrix H H ℂ)).submatrix
        ((Equiv.prodCongr (Equiv.refl M) (Equiv.prodAssoc E L H)).symm.trans (Equiv.prodAssoc M (E × L) H).symm)
        (Equiv.prodCongr (Equiv.prodAssoc M L E) (Equiv.refl H)) *
      ((φ ⊗ₖ (1 : Matrix E E ℂ)) ⊗ₖ (1 : Matrix H H ℂ)).submatrix id
        ((Equiv.prodAssoc Xo (M × E) H).symm.trans (Equiv.prodCongr (Equiv.prodAssoc Xo M E).symm (Equiv.refl H))) =
    C * ((1 : Matrix Xo Xo ℂ) ⊗ₖ (ε * (ε0 ⊗ₖ (1 : Matrix H H ℂ)))) := by
  set P := ε * (ε0 ⊗ₖ (1 : Matrix H H ℂ)) with hP
  ext ⟨d, xo⟩ ⟨xo', ⟨⟨m, n⟩, h⟩⟩
  have eL : (((P ⊗ₖ (1 : Matrix Xo Xo ℂ)) *
      ((1 : Matrix M M ℂ) ⊗ₖ ((1 : Matrix E E ℂ) ⊗ₖ ψ)).submatrix
        ((Equiv.prodAssoc (M × E) H Xo).trans (Equiv.prodAssoc M E (H × Xo))) id *
      (((1 : Matrix M M ℂ) ⊗ₖ R) ⊗ₖ (1 : Matrix H H ℂ)).submatrix
        ((Equiv.prodCongr (Equiv.refl M) (Equiv.prodAssoc E L H)).symm.trans (Equiv.prodAssoc M (E × L) H).symm)
        (Equiv.prodCongr (Equiv.prodAssoc M L E) (Equiv.refl H)) *
      ((φ ⊗ₖ (1 : Matrix E E ℂ)) ⊗ₖ (1 : Matrix H H ℂ)).submatrix id
        ((Equiv.prodAssoc Xo (M × E) H).symm.trans (Equiv.prodCongr (Equiv.prodAssoc Xo M E).symm (Equiv.refl H))))
      (d, xo) (xo', ((m, n), h))) =
      ∑ m1, ∑ x3, ∑ n1, ∑ x2, ∑ h1, P d ((m1, n1), h1) * ψ (h1, xo) (x2, h) * R (n1, x2) (x3, n) * φ (m1, x3) (xo', m) := by
    simp only [Matrix.mul_apply, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
      Fintype.sum_prod_type, Equiv.trans_apply, Equiv.prodAssoc_apply, Equiv.prodAssoc_symm_apply,
      Equiv.prodCongr_apply, Equiv.prodCongr_symm, Equiv.refl_symm, Equiv.refl_apply, Prod.map_apply, id,
      mul_ite, ite_mul, mul_one, one_mul, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_mul]
  have eH : ∀ m', (C * ((1 : Matrix Xo Xo ℂ) ⊗ₖ ε)) (d, xo) (xo', (m', h)) =
      ∑ m2, ∑ x2, ∑ h1, ε d (m2, h1) * ψ (h1, xo) (x2, h) * φ (m2, x2) (xo', m') := by
    intro m'
    rw [← host]
    simp only [Matrix.mul_apply, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
      Fintype.sum_prod_type, Equiv.trans_apply, Equiv.prodAssoc_apply, Equiv.prodAssoc_symm_apply,
      Equiv.prodCongr_apply, Equiv.prodCongr_symm, Equiv.refl_symm, Equiv.refl_apply, Prod.map_apply, id,
      mul_ite, ite_mul, mul_one, one_mul, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_mul]
  have eR : (C * ((1 : Matrix Xo Xo ℂ) ⊗ₖ P)) (d, xo) (xo', ((m, n), h)) =
      ∑ m', (C * ((1 : Matrix Xo Xo ℂ) ⊗ₖ ε)) (d, xo) (xo', (m', h)) * ε0 m' (m, n) := by
    simp only [hP, Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
      Fintype.sum_prod_type, mul_ite, ite_mul, mul_one, one_mul, mul_zero, zero_mul, Finset.sum_ite_eq,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_mul,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => (mul_assoc _ _ _).symm
  have eP : ∀ m1 n1 h1, P d ((m1, n1), h1) = ∑ m2, ε d (m2, h1) * ε0 m2 (m1, n1) := by
    intro m1 n1 h1
    simp only [hP, Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
      Fintype.sum_prod_type, mul_ite, ite_mul, mul_one, one_mul, mul_zero, zero_mul, Finset.sum_ite_eq,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_ite_irrel, Finset.sum_const_zero]
  rw [eL, eR]
  simp only [eH, eP, Finset.sum_mul]
  calc _ = ∑ m2, ∑ x2, ∑ h1, ε d (m2, h1) * ψ (h1, xo) (x2, h) *
        ∑ m1, ∑ n1, ∑ x3, ε0 m2 (m1, n1) * R (n1, x2) (x3, n) * φ (m1, x3) (xo', m) := by
        rw [sum_perm6]
        refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
        simp only [Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    _ = ∑ m2, ∑ x2, ∑ h1, ε d (m2, h1) * ψ (h1, xo) (x2, h) * ∑ m', φ (m2, x2) (xo', m') * ε0 m' (m, n) := by
        simp only [core]
    _ = _ := by
        simp only [Finset.mul_sum]
        rw [sum_perm4_last]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
          Finset.sum_congr rfl fun _ _ => by ring

/-! ### The empty string -/

section Nil

variable {F : CodeFamily Bool} {N : ℕ} {sort : Fin N → Bool}

theorem ofFn_prod_ite_unit {n : ℕ} {C : Fin n → Type} [∀ i, DecidableEq (C i)] (a c : ∀ i, C i) :
    (List.ofFn fun i => if a i = c i then (1 : Matrix Unit Unit ℂ) else 0).prod =
      if a = c then 1 else 0 := by
  by_cases h : a = c
  · subst h
    rw [ite_eq_left_iff.2 (fun h => absurd rfl h)]
    refine List.prod_eq_one fun x hx => ?_
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hx
    simp
  · rw [ite_eq_right_iff.2 (fun h' => absurd h' h)]
    obtain ⟨i, hi⟩ := Function.ne_iff.1 h
    exact List.prod_eq_zero (List.mem_ofFn.2 ⟨i, by simp [hi]⟩)

/-- The passage of the list wire through the empty string is the identity. -/
theorem framePassage_unitC_apply (y y' : Unit) (a c : F.Tup sort) :
    F.framePassage (CodeFamily.Carrier.unitC F) sort (y, a) (c, y') = if a = c then 1 else 0 := by
  change Evaluation.Odd.Opened.cableBlocks _ a c y y' = _
  rw [Evaluation.Odd.Opened.cableBlocks]
  simp only [CodeFamily.Carrier.unitC_block]
  rw [ofFn_prod_ite_unit a c]
  split_ifs <;> simp

variable {l r : ℕ} {Pr : Presentation l r} {R : ResiduePalette Pr} {q : ℕ} (K : KindCharts R F q)

/-- **The right action on `𝒩 ⊗ ∅`** is the right multiplication of `𝒩`. -/
theorem adjRight_nil (η : F.Tup sort → ℂ) :
    adjRight F sort (K.strCarrier []) η =
      listRight F sort η ⊗ₖ (1 : Matrix (strType q []) (strType q []) ℂ) := by
  ext p p'
  have hp : p.2 = p'.2 := Subsingleton.elim _ _
  change Evaluation.Odd.Structure.rightActM (F.frameMul sort)
    (F.framePassage (CodeFamily.Carrier.unitC F) sort)ᴴ η p p' = _
  simp only [Evaluation.Odd.Structure.rightActM, Matrix.of_apply, Matrix.conjTranspose_apply,
    framePassage_unitC_apply, listRight, Evaluation.Odd.Structure.rightMulM, Matrix.kroneckerMap_apply,
    apply_ite star, star_one, star_zero, ite_mul, one_mul, zero_mul]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [hp, Matrix.one_apply_eq, mul_one]
  rfl

end Nil

/-! ### The canonical identification -/

section Lift

variable {l r : ℕ} {Pr : Presentation l r} {R : ResiduePalette Pr} {F : CodeFamily Bool} {q : ℕ}
  {K : KindCharts R F q} {N : ℕ} {sort : Fin N → Bool} {pc : F.Tup sort → ℂ} {Xo : Type} [Fintype Xo]
  [DecidableEq Xo]
  {cX : ∀ T : List Bool, Matrix ((F.Tup sort × strType q (padded T)) × Xo) (Xo × (F.Tup sort × strType q (padded T))) ℂ}

/-- The projection onto `X^♮ ⊗_𝒩 (𝒩 ⊗ ∅)`. -/
def liftSrcProj (Λ : LiftAt K sort pc Xo cX) :
    Matrix (Λ.L × (F.Tup sort × strType q [])) (Λ.L × (F.Tup sort × strType q [])) ℂ :=
  balanceWith sort Λ.bim.r (adjLeft (Y := strType q []) F sort)

/-- The projection onto `(𝒩 ⊗ ∅) ⊗_𝒩 X^♮`. -/
def liftTgtProj (Λ : LiftAt K sort pc Xo cX) :
    Matrix ((F.Tup sort × strType q []) × Λ.L) ((F.Tup sort × strType q []) × Λ.L) ℂ :=
  balanceWith sort (adjRight F sort (K.strCarrier [])) Λ.bim.l

/-- `x ↦ x ⊗ 𝟙`. -/
def emptyInR (Λ : LiftAt K sort pc Xo cX) : Matrix (Λ.L × (F.Tup sort × strType q [])) Λ.L ℂ :=
  Matrix.of fun p x => if p.1 = x then 1 else 0

/-- `x ↦ 𝟙 ⊗ x`. -/
def emptyInL (Λ : LiftAt K sort pc Xo cX) : Matrix ((F.Tup sort × strType q []) × Λ.L) Λ.L ℂ :=
  Matrix.of fun p x => if p.2 = x then 1 else 0

/-- The right action `x ⊗ η ↦ x η`. -/
def emptyActR (Λ : LiftAt K sort pc Xo cX) : Matrix Λ.L (Λ.L × (F.Tup sort × strType q [])) ℂ :=
  Matrix.of fun x p => Λ.bim.r (Pi.single p.2.1 1) x p.1

/-- The left action `η ⊗ x ↦ η x`. -/
def emptyActL (Λ : LiftAt K sort pc Xo cX) : Matrix Λ.L ((F.Tup sort × strType q []) × Λ.L) ℂ :=
  Matrix.of fun x p => Λ.bim.l (Pi.single p.1.1 1) x p.2

/-- **The canonical identification** `X^♮ ⊗_𝒩 (𝒩 ⊗ ∅) → X^♮ → (𝒩 ⊗ ∅) ⊗_𝒩 X^♮`. -/
def emptyPassage (Λ : LiftAt K sort pc Xo cX) :
    Matrix ((F.Tup sort × strType q []) × Λ.L) (Λ.L × (F.Tup sort × strType q [])) ℂ :=
  liftTgtProj Λ * emptyInL Λ * (emptyInR Λ)ᴴ * liftSrcProj Λ

/-- The column of points `g`, on `𝒩 ⊗ ∅`. -/
def emptyPointCol (g : F.Tup sort) :
    Matrix (F.Tup sort × strType q []) (F.Tup sort × strType q []) ℂ :=
  Matrix.of fun _ p' => if p'.1 = g then 1 else 0

variable (Λ : LiftAt K sort pc Xo cX)

theorem emptyInR_compress (M : Matrix Λ.L Λ.L ℂ) (A : Matrix (F.Tup sort × strType q []) (F.Tup sort × strType q []) ℂ) :
    (emptyInR Λ)ᴴ * (M ⊗ₖ A) * emptyInR Λ = (∑ p', ∑ p, A p p') • M := by
  ext x x'
  simp only [emptyInR, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.kroneckerMap_apply,
    Fintype.sum_prod_type, apply_ite star, star_one, star_zero, ite_mul, one_mul, zero_mul, mul_ite, mul_one,
    mul_zero, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    Matrix.smul_apply, smul_eq_mul, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => mul_comm _ _

theorem emptyInL_compress (M : Matrix Λ.L Λ.L ℂ) (A : Matrix (F.Tup sort × strType q []) (F.Tup sort × strType q []) ℂ) :
    (emptyInL Λ)ᴴ * (A ⊗ₖ M) * emptyInL Λ = (∑ p', ∑ p, A p p') • M := by
  ext x x'
  simp only [emptyInL, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.kroneckerMap_apply,
    Fintype.sum_prod_type, apply_ite star, star_one, star_zero, ite_mul, one_mul, zero_mul, mul_ite, mul_one,
    mul_zero, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    Matrix.smul_apply, smul_eq_mul, Finset.sum_mul]

omit [Fintype Xo] [DecidableEq Xo] in
theorem sum_adjLeft_nil_single (h : F.Tup sort) :
    ∑ p', ∑ p, adjLeft (Y := strType q []) F sort (Pi.single h 1) p p' = 1 := by
  have e : ∀ p p' : F.Tup sort × strType q [], adjLeft (Y := strType q []) F sort (Pi.single h 1) p p' =
      F.frameMul sort p.1 (h, p'.1) := by
    intro p p'
    have hp : p.2 = p'.2 := Subsingleton.elim _ _
    simp only [adjLeft, listLeft, Evaluation.Odd.Structure.leftMulM, Matrix.kroneckerMap_apply]
    simp [Pi.single_apply]
    rw [hp, Matrix.one_apply_eq, mul_one]
  simp only [e, Fintype.sum_prod_type, Fintype.sum_unique]
  rw [Finset.sum_comm]
  simp [F.frame_mul_unit sort]

omit [Fintype Xo] [DecidableEq Xo] in
theorem sum_adjRight_nil_single (h : F.Tup sort) :
    ∑ p', ∑ p, adjRight F sort (K.strCarrier []) (Pi.single h 1) p p' = 1 := by
  have e : ∀ p p' : F.Tup sort × strType q [], adjRight F sort (K.strCarrier []) (Pi.single h 1) p p' =
      F.frameMul sort p.1 (p'.1, h) := by
    intro p p'
    have hp : p.2 = p'.2 := Subsingleton.elim _ _
    rw [adjRight_nil]
    simp only [listRight, Evaluation.Odd.Structure.rightMulM, Matrix.kroneckerMap_apply]
    simp [Pi.single_apply]
    rw [hp, Matrix.one_apply_eq, mul_one]
  simp only [e, Fintype.sum_prod_type, Fintype.sum_unique]
  rw [Finset.sum_comm]
  simp [F.frame_unit_mul sort]

/-- `J^* P J = 1` for the source projection. -/
theorem emptyInR_norm : (emptyInR Λ)ᴴ * liftSrcProj Λ * emptyInR Λ = 1 := by
  simp only [liftSrcProj, balanceWith, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul,
    emptyInR_compress, sum_adjLeft_nil_single, one_smul]
  rw [Fintype.sum_prod_type]
  simp only [← Finset.sum_smul, coUnit_sum_snd, one_smul]
  rw [← Λ.bim.r_unit, (BimoduleWire.isRightActionOf Λ.bim).expand (F.frameUnit sort)]
  simp [CodeFamily.frameUnit]

/-- `J^* P J = 1` for the target projection. -/
theorem emptyInL_norm : (emptyInL Λ)ᴴ * liftTgtProj Λ * emptyInL Λ = 1 := by
  simp only [liftTgtProj, balanceWith, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul,
    emptyInL_compress, sum_adjRight_nil_single, one_smul]
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  simp only [← Finset.sum_smul, coUnit_sum_fst, one_smul]
  rw [← Λ.bim.l_unit, (BimoduleWire.isLeftActionOf Λ.bim).expand (F.frameUnit sort)]
  simp [CodeFamily.frameUnit]

omit [Fintype Xo] [DecidableEq Xo] in
theorem adjLeft_nil_single_apply (h : F.Tup sort) (p p' : F.Tup sort × strType q []) :
    adjLeft (Y := strType q []) F sort (Pi.single h 1) p p' = F.frameMul sort p.1 (h, p'.1) := by
  have hp : p.2 = p'.2 := Subsingleton.elim _ _
  simp only [adjLeft, listLeft, Evaluation.Odd.Structure.leftMulM, Matrix.kroneckerMap_apply]
  simp [Pi.single_apply]
  rw [hp, Matrix.one_apply_eq, mul_one]

omit [Fintype Xo] [DecidableEq Xo] in
theorem adjRight_nil_single_apply (h : F.Tup sort) (p p' : F.Tup sort × strType q []) :
    adjRight F sort (K.strCarrier []) (Pi.single h 1) p p' = F.frameMul sort p.1 (p'.1, h) := by
  have hp : p.2 = p'.2 := Subsingleton.elim _ _
  rw [adjRight_nil]
  simp only [listRight, Evaluation.Odd.Structure.rightMulM, Matrix.kroneckerMap_apply]
  simp [Pi.single_apply]
  rw [hp, Matrix.one_apply_eq, mul_one]

omit [Fintype Xo] [DecidableEq Xo] in
theorem nil_one_apply (p p' : F.Tup sort × strType q []) :
    (1 : Matrix (F.Tup sort × strType q []) (F.Tup sort × strType q []) ℂ) p p' = if p.1 = p'.1 then 1 else 0 := by
  have hp : p.2 = p'.2 := Subsingleton.elim _ _
  rw [Matrix.one_apply]
  by_cases h : p.1 = p'.1
  · rw [if_pos (Prod.ext h hp), if_pos h]
  · rw [if_neg (fun e => h (congrArg Prod.fst e)), if_neg h]

omit [Fintype Xo] [DecidableEq Xo] in
theorem sum_adjLeft_nil_point :
    ∑ g, adjLeft (Y := strType q []) F sort (Pi.single g 1) * emptyPointCol g =
      (1 : Matrix (F.Tup sort × strType q []) (F.Tup sort × strType q []) ℂ) := by
  ext p p'
  simp only [Matrix.sum_apply, Matrix.mul_apply, adjLeft_nil_single_apply, emptyPointCol, Matrix.of_apply,
    mul_ite, mul_one, mul_zero, Fintype.sum_prod_type, Fintype.sum_unique, nil_one_apply]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  exact F.frame_mul_unit sort p.1 p'.1

omit [Fintype Xo] [DecidableEq Xo] in
theorem sum_adjRight_nil_point :
    ∑ g, adjRight F sort (K.strCarrier []) (Pi.single g 1) * emptyPointCol g =
      (1 : Matrix (F.Tup sort × strType q []) (F.Tup sort × strType q []) ℂ) := by
  ext p p'
  simp only [Matrix.sum_apply, Matrix.mul_apply, adjRight_nil_single_apply, emptyPointCol, Matrix.of_apply,
    mul_ite, mul_one, mul_zero, Fintype.sum_prod_type, Fintype.sum_unique, nil_one_apply]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  exact F.frame_unit_mul sort p.1 p'.1

theorem kronecker_sum_right' {ι A B C D : Type} [Fintype ι] (M : Matrix A B ℂ) (X : ι → Matrix C D ℂ) :
    ∑ i, M ⊗ₖ X i = M ⊗ₖ ∑ i, X i := by
  ext p p'
  simp [Matrix.sum_apply, Finset.mul_sum]

theorem kronecker_sum_left' {ι A B C D : Type} [Fintype ι] (X : ι → Matrix A B ℂ) (M : Matrix C D ℂ) :
    ∑ i, X i ⊗ₖ M = (∑ i, X i) ⊗ₖ M := by
  ext p p'
  simp [Matrix.sum_apply, Finset.sum_mul]

theorem emptyInR_mul_actR :
    emptyInR Λ * emptyActR Λ = ∑ g, Λ.bim.r (Pi.single g 1) ⊗ₖ emptyPointCol g := by
  ext ⟨x, p⟩ ⟨x', p'⟩
  simp [emptyInR, emptyActR, emptyPointCol, Matrix.mul_apply, Matrix.sum_apply, Matrix.kroneckerMap_apply]

theorem emptyInL_mul_actL :
    emptyInL Λ * emptyActL Λ = ∑ g, emptyPointCol g ⊗ₖ Λ.bim.l (Pi.single g 1) := by
  ext ⟨p, x⟩ ⟨p', x'⟩
  simp [emptyInL, emptyActL, emptyPointCol, Matrix.mul_apply, Matrix.sum_apply, Matrix.kroneckerMap_apply]

/-- `P J A = P` for the source projection. -/
theorem liftSrcProj_in_act : liftSrcProj Λ * emptyInR Λ * emptyActR Λ = liftSrcProj Λ := by
  have key : ∀ g, liftSrcProj Λ * (Λ.bim.r (Pi.single g 1) ⊗ₖ emptyPointCol g) =
      liftSrcProj Λ * ((1 : Matrix Λ.L Λ.L ℂ) ⊗ₖ
        (adjLeft (Y := strType q []) F sort (Pi.single g 1) * emptyPointCol g)) := by
    intro g
    simp only [liftSrcProj]
    rw [show Λ.bim.r (Pi.single g 1) ⊗ₖ emptyPointCol g =
        (Λ.bim.r (Pi.single g 1) ⊗ₖ (1 : Matrix (F.Tup sort × strType q []) _ ℂ)) *
          ((1 : Matrix Λ.L Λ.L ℂ) ⊗ₖ emptyPointCol g) by
      rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul], ← Matrix.mul_assoc,
      balanceWith_balance (BimoduleWire.isRightActionOf Λ.bim) isLeftActionOf_adjLeft, Matrix.mul_assoc,
      ← Matrix.mul_kronecker_mul, Matrix.one_mul]
  rw [Matrix.mul_assoc, emptyInR_mul_actR, Matrix.mul_sum]
  simp only [key]
  rw [← Matrix.mul_sum, kronecker_sum_right', sum_adjLeft_nil_point, Matrix.one_kronecker_one, Matrix.mul_one]

/-- `P J A = P` for the target projection. -/
theorem liftTgtProj_in_act : liftTgtProj Λ * emptyInL Λ * emptyActL Λ = liftTgtProj Λ := by
  have key : ∀ g, liftTgtProj Λ * (emptyPointCol g ⊗ₖ Λ.bim.l (Pi.single g 1)) =
      liftTgtProj Λ * ((adjRight F sort (K.strCarrier []) (Pi.single g 1) * emptyPointCol g) ⊗ₖ
        (1 : Matrix Λ.L Λ.L ℂ)) := by
    intro g
    simp only [liftTgtProj]
    rw [show emptyPointCol g ⊗ₖ Λ.bim.l (Pi.single g 1) =
        ((1 : Matrix (F.Tup sort × strType q []) _ ℂ) ⊗ₖ Λ.bim.l (Pi.single g 1)) *
          (emptyPointCol g ⊗ₖ (1 : Matrix Λ.L Λ.L ℂ)) by
      rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul], ← Matrix.mul_assoc,
      ← balanceWith_balance (isRightActionOf_adjRight _) (BimoduleWire.isLeftActionOf Λ.bim), Matrix.mul_assoc,
      ← Matrix.mul_kronecker_mul, Matrix.one_mul]
  rw [Matrix.mul_assoc, emptyInL_mul_actL, Matrix.mul_sum]
  simp only [key]
  rw [← Matrix.mul_sum, kronecker_sum_left', sum_adjRight_nil_point, Matrix.one_kronecker_one, Matrix.mul_one]

omit [Fintype Xo] [DecidableEq Xo] in
theorem adjLeft_nil_apply (η : F.Tup sort → ℂ) (p p' : F.Tup sort × strType q []) :
    adjLeft (Y := strType q []) F sort η p p' = ∑ a, F.frameMul sort p.1 (a, p'.1) * η a := by
  have hp : p.2 = p'.2 := Subsingleton.elim _ _
  simp only [adjLeft, listLeft, Evaluation.Odd.Structure.leftMulM, Matrix.kroneckerMap_apply]
  rw [hp, Matrix.one_apply_eq, mul_one]
  rfl

omit [Fintype Xo] [DecidableEq Xo] in
theorem adjRight_nil_apply (η : F.Tup sort → ℂ) (p p' : F.Tup sort × strType q []) :
    adjRight F sort (K.strCarrier []) η p p' = ∑ s, F.frameMul sort p.1 (p'.1, s) * η s := by
  have hp : p.2 = p'.2 := Subsingleton.elim _ _
  rw [adjRight_nil]
  simp only [listRight, Evaluation.Odd.Structure.rightMulM, Matrix.kroneckerMap_apply]
  rw [hp, Matrix.one_apply_eq, mul_one]
  rfl

omit [Fintype Xo] [DecidableEq Xo] in
theorem rowSum_adjLeft_nil (η : F.Tup sort → ℂ) (p : F.Tup sort × strType q []) :
    ∑ p', adjLeft (Y := strType q []) F sort η p p' = η p.1 := by
  simp only [adjLeft_nil_apply, Fintype.sum_prod_type, Fintype.sum_unique]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul, F.frame_mul_unit sort, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true]

omit [Fintype Xo] [DecidableEq Xo] in
theorem rowSum_adjRight_nil (η : F.Tup sort → ℂ) (p : F.Tup sort × strType q []) :
    ∑ p', adjRight F sort (K.strCarrier []) η p p' = η p.1 := by
  simp only [adjRight_nil_apply, Fintype.sum_prod_type, Fintype.sum_unique]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul, F.frame_unit_mul sort, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true]

theorem kron_emptyInR_apply (A : Matrix (F.Tup sort × strType q []) (F.Tup sort × strType q []) ℂ)
    (x : Λ.L) (p : F.Tup sort × strType q []) (x' : Λ.L) :
    (((1 : Matrix Λ.L Λ.L ℂ) ⊗ₖ A) * emptyInR Λ) (x, p) x' = if x = x' then ∑ p', A p p' else 0 := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [emptyInR, Matrix.of_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, mul_ite, mul_one,
    mul_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq',
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]

theorem kron_emptyInL_apply (A : Matrix (F.Tup sort × strType q []) (F.Tup sort × strType q []) ℂ)
    (p : F.Tup sort × strType q []) (x x' : Λ.L) :
    ((A ⊗ₖ (1 : Matrix Λ.L Λ.L ℂ)) * emptyInL Λ) (p, x) x' = if x = x' then ∑ p', A p p' else 0 := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_comm]
  simp only [emptyInL, Matrix.of_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, mul_ite, mul_one,
    mul_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq',
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]

theorem emptyInR_mul (M : Matrix Λ.L Λ.L ℂ) :
    emptyInR Λ * M = (M ⊗ₖ (1 : Matrix (F.Tup sort × strType q []) _ ℂ)) * emptyInR Λ := by
  ext ⟨x, p⟩ x'
  simp [emptyInR, Matrix.mul_apply, Matrix.kroneckerMap_apply, Fintype.sum_prod_type, Matrix.one_apply]

theorem emptyInL_mul (M : Matrix Λ.L Λ.L ℂ) :
    emptyInL Λ * M = ((1 : Matrix (F.Tup sort × strType q []) _ ℂ) ⊗ₖ M) * emptyInL Λ := by
  ext ⟨p, x⟩ x'
  simp [emptyInL, Matrix.mul_apply, Matrix.kroneckerMap_apply, Fintype.sum_prod_type, Matrix.one_apply]

theorem emptyInR_adjoint_mul (M : Matrix Λ.L Λ.L ℂ) :
    (emptyInR Λ)ᴴ * (M ⊗ₖ (1 : Matrix (F.Tup sort × strType q []) _ ℂ)) = M * (emptyInR Λ)ᴴ := by
  have h := congrArg conjTranspose (emptyInR_mul Λ Mᴴ)
  simpa [Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker] using h.symm

/-- On `x ⊗ 𝟙`, the two actions of `𝒩` on `𝒩 ⊗ ∅` agree. -/
theorem adjLeft_emptyInR (η : F.Tup sort → ℂ) :
    ((1 : Matrix Λ.L Λ.L ℂ) ⊗ₖ adjLeft (Y := strType q []) F sort η) * emptyInR Λ =
      ((1 : Matrix Λ.L Λ.L ℂ) ⊗ₖ adjRight F sort (K.strCarrier []) η) * emptyInR Λ := by
  ext ⟨x, p⟩ x'
  rw [kron_emptyInR_apply, kron_emptyInR_apply, rowSum_adjLeft_nil, rowSum_adjRight_nil]

/-- On `𝟙 ⊗ x`, the two actions of `𝒩` on `𝒩 ⊗ ∅` agree. -/
theorem adjRight_emptyInL (η : F.Tup sort → ℂ) :
    (adjRight F sort (K.strCarrier []) η ⊗ₖ (1 : Matrix Λ.L Λ.L ℂ)) * emptyInL Λ =
      (adjLeft (Y := strType q []) F sort η ⊗ₖ (1 : Matrix Λ.L Λ.L ℂ)) * emptyInL Λ := by
  ext ⟨p, x⟩ x'
  rw [kron_emptyInL_apply, kron_emptyInL_apply, rowSum_adjLeft_nil, rowSum_adjRight_nil]

theorem liftSrcProj_idem : liftSrcProj Λ * liftSrcProj Λ = liftSrcProj Λ :=
  balanceWith_idem (BimoduleWire.isRightActionOf Λ.bim) isLeftActionOf_adjLeft

theorem liftTgtProj_idem : liftTgtProj Λ * liftTgtProj Λ = liftTgtProj Λ :=
  balanceWith_idem (isRightActionOf_adjRight _) (BimoduleWire.isLeftActionOf Λ.bim)

/-- The source projection commutes with the left action on `X^♮`. -/
theorem liftSrcProj_left (η : F.Tup sort → ℂ) :
    (Λ.bim.l η ⊗ₖ (1 : Matrix (F.Tup sort × strType q []) _ ℂ)) * liftSrcProj Λ =
      liftSrcProj Λ * (Λ.bim.l η ⊗ₖ (1 : Matrix (F.Tup sort × strType q []) _ ℂ)) :=
  balanceWith_commute_left fun η' => Λ.bim.comm η η'

/-- The source projection commutes with the right action on `𝒩 ⊗ ∅`. -/
theorem liftSrcProj_right (η : F.Tup sort → ℂ) :
    ((1 : Matrix Λ.L Λ.L ℂ) ⊗ₖ adjRight F sort (K.strCarrier []) η) * liftSrcProj Λ =
      liftSrcProj Λ * ((1 : Matrix Λ.L Λ.L ℂ) ⊗ₖ adjRight F sort (K.strCarrier []) η) :=
  balanceWith_commute_right fun η' => (adjLeft_adjRight_comm F sort _ η' η).symm

/-- The target projection commutes with the left action on `𝒩 ⊗ ∅`. -/
theorem liftTgtProj_left (η : F.Tup sort → ℂ) :
    (adjLeft (Y := strType q []) F sort η ⊗ₖ (1 : Matrix Λ.L Λ.L ℂ)) * liftTgtProj Λ =
      liftTgtProj Λ * (adjLeft (Y := strType q []) F sort η ⊗ₖ (1 : Matrix Λ.L Λ.L ℂ)) :=
  balanceWith_commute_left fun η' => adjLeft_adjRight_comm F sort _ η η'

/-- The target projection commutes with the right action on `X^♮`. -/
theorem liftTgtProj_right (η : F.Tup sort → ℂ) :
    ((1 : Matrix (F.Tup sort × strType q []) _ ℂ) ⊗ₖ Λ.bim.r η) * liftTgtProj Λ =
      liftTgtProj Λ * ((1 : Matrix (F.Tup sort × strType q []) _ ℂ) ⊗ₖ Λ.bim.r η) :=
  balanceWith_commute_right fun η' => (Λ.bim.comm η' η).symm

/-- `x ↦ x ⊗ 𝟙` followed by the source projection carries the left action. -/
theorem srcIso_left (η : F.Tup sort → ℂ) :
    (emptyInR Λ)ᴴ * liftSrcProj Λ * (Λ.bim.l η ⊗ₖ (1 : Matrix (F.Tup sort × strType q []) _ ℂ)) =
      Λ.bim.l η * ((emptyInR Λ)ᴴ * liftSrcProj Λ) := by
  rw [Matrix.mul_assoc, ← liftSrcProj_left, ← Matrix.mul_assoc, emptyInR_adjoint_mul, Matrix.mul_assoc]

/-- The source isometry carries the right action. -/
theorem srcIso_right (η : F.Tup sort → ℂ) :
    liftSrcProj Λ * emptyInR Λ * Λ.bim.r η =
      ((1 : Matrix Λ.L Λ.L ℂ) ⊗ₖ adjRight F sort (K.strCarrier []) η) * (liftSrcProj Λ * emptyInR Λ) := by
  rw [Matrix.mul_assoc, emptyInR_mul, ← Matrix.mul_assoc, liftSrcProj,
    balanceWith_balance (BimoduleWire.isRightActionOf Λ.bim) isLeftActionOf_adjLeft, Matrix.mul_assoc,
    adjLeft_emptyInR, ← Matrix.mul_assoc, ← liftSrcProj, ← liftSrcProj_right, Matrix.mul_assoc]

/-- The target isometry carries the left action. -/
theorem tgtIso_left (η : F.Tup sort → ℂ) :
    liftTgtProj Λ * emptyInL Λ * Λ.bim.l η =
      (adjLeft (Y := strType q []) F sort η ⊗ₖ (1 : Matrix Λ.L Λ.L ℂ)) * (liftTgtProj Λ * emptyInL Λ) := by
  rw [Matrix.mul_assoc, emptyInL_mul, ← Matrix.mul_assoc, liftTgtProj,
    ← balanceWith_balance (isRightActionOf_adjRight _) (BimoduleWire.isLeftActionOf Λ.bim), Matrix.mul_assoc,
    adjRight_emptyInL, ← Matrix.mul_assoc, ← liftTgtProj, ← liftTgtProj_left, Matrix.mul_assoc]

/-- The target isometry carries the right action. -/
theorem tgtIso_right (η : F.Tup sort → ℂ) :
    liftTgtProj Λ * emptyInL Λ * Λ.bim.r η =
      ((1 : Matrix (F.Tup sort × strType q []) _ ℂ) ⊗ₖ Λ.bim.r η) * (liftTgtProj Λ * emptyInL Λ) := by
  rw [Matrix.mul_assoc, emptyInL_mul, ← Matrix.mul_assoc, ← liftTgtProj_right, Matrix.mul_assoc]

/-- **The canonical identification satisfies the first four conditions of a passage**, when the two
projections are self-adjoint. -/
theorem emptyPassage_conditions (h1 : (liftSrcProj Λ)ᴴ = liftSrcProj Λ) (h2 : (liftTgtProj Λ)ᴴ = liftTgtProj Λ) :
    (emptyPassage Λ)ᴴ * emptyPassage Λ = liftSrcProj Λ ∧
    emptyPassage Λ * (emptyPassage Λ)ᴴ = liftTgtProj Λ ∧
    (∀ η, emptyPassage Λ * (Λ.bim.l η ⊗ₖ (1 : Matrix (F.Tup sort × strType q []) _ ℂ)) =
      (adjLeft (Y := strType q []) F sort η ⊗ₖ (1 : Matrix Λ.L Λ.L ℂ)) * emptyPassage Λ) ∧
    (∀ η, emptyPassage Λ * ((1 : Matrix Λ.L Λ.L ℂ) ⊗ₖ adjRight F sort (K.strCarrier []) η) =
      ((1 : Matrix (F.Tup sort × strType q []) _ ℂ) ⊗ₖ Λ.bim.r η) * emptyPassage Λ) := by
  obtain ⟨-, hV1, hV1'⟩ := proj_isometry_of (liftSrcProj Λ) (emptyInR Λ) (emptyActR Λ) h1
    (liftSrcProj_idem Λ) (emptyInR_norm Λ) (liftSrcProj_in_act Λ)
  obtain ⟨-, hV2, hV2'⟩ := proj_isometry_of (liftTgtProj Λ) (emptyInL Λ) (emptyActL Λ) h2
    (liftTgtProj_idem Λ) (emptyInL_norm Λ) (liftTgtProj_in_act Λ)
  obtain ⟨V1, hV1def⟩ : ∃ V, V = liftSrcProj Λ * emptyInR Λ := ⟨_, rfl⟩
  obtain ⟨V2, hV2def⟩ : ∃ V, V = liftTgtProj Λ * emptyInL Λ := ⟨_, rfl⟩
  rw [← hV1def] at hV1 hV1'
  rw [← hV2def] at hV2 hV2'
  have hV1a : V1ᴴ = (emptyInR Λ)ᴴ * liftSrcProj Λ := by rw [hV1def, Matrix.conjTranspose_mul, h1]
  have hR0 : emptyPassage Λ = V2 * V1ᴴ := by
    rw [hV1a, hV2def]; simp only [emptyPassage, Matrix.mul_assoc]
  have hV1P : V1ᴴ * liftSrcProj Λ = V1ᴴ := by rw [hV1a, Matrix.mul_assoc, liftSrcProj_idem]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hR0, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    calc V1 * V2ᴴ * (V2 * V1ᴴ) = V1 * (V2ᴴ * V2) * V1ᴴ := by simp only [Matrix.mul_assoc]
      _ = liftSrcProj Λ := by rw [hV2, Matrix.mul_one, hV1']
  · rw [hR0, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    calc V2 * V1ᴴ * (V1 * V2ᴴ) = V2 * (V1ᴴ * V1) * V2ᴴ := by simp only [Matrix.mul_assoc]
      _ = liftTgtProj Λ := by rw [hV1, Matrix.mul_one, hV2']
  · intro η
    rw [hR0, Matrix.mul_assoc, hV1a, srcIso_left, ← hV1a, ← Matrix.mul_assoc, hV2def, tgtIso_left, ← hV2def,
      Matrix.mul_assoc]
  · intro η
    have hd : V1ᴴ * ((1 : Matrix Λ.L Λ.L ℂ) ⊗ₖ adjRight F sort (K.strCarrier []) η) = Λ.bim.r η * V1ᴴ := by
      calc V1ᴴ * ((1 : Matrix Λ.L Λ.L ℂ) ⊗ₖ adjRight F sort (K.strCarrier []) η)
          = V1ᴴ * liftSrcProj Λ * ((1 : Matrix Λ.L Λ.L ℂ) ⊗ₖ adjRight F sort (K.strCarrier []) η) := by rw [hV1P]
        _ = V1ᴴ * ((1 : Matrix Λ.L Λ.L ℂ) ⊗ₖ adjRight F sort (K.strCarrier []) η) * (V1 * V1ᴴ) := by
            rw [hV1', Matrix.mul_assoc, ← liftSrcProj_right, Matrix.mul_assoc]
        _ = V1ᴴ * (V1 * Λ.bim.r η) * V1ᴴ := by
            rw [hV1def, srcIso_right, ← hV1def]; simp only [Matrix.mul_assoc]
        _ = Λ.bim.r η * V1ᴴ := by rw [← Matrix.mul_assoc, hV1, Matrix.one_mul]
    rw [hR0, Matrix.mul_assoc, hd, ← Matrix.mul_assoc, hV2def, tgtIso_right, ← hV2def, Matrix.mul_assoc]

omit [Fintype Xo] [DecidableEq Xo] in
/-- The insertion `𝒩 → 𝒩 ⊗ ∅` carries the right multiplication to the right action. -/
theorem nilIns_listRight (η : F.Tup sort → ℂ) :
    (Matrix.of fun (a : F.Tup sort × strType q []) (z : F.Tup sort) => if a.1 = z then (1 : ℂ) else 0) *
        listRight F sort η =
      adjRight F sort (K.strCarrier []) η *
        Matrix.of fun (a : F.Tup sort × strType q []) (z : F.Tup sort) => if a.1 = z then (1 : ℂ) else 0 := by
  ext p g
  simp only [Matrix.mul_apply, Matrix.of_apply, adjRight_nil_apply, Fintype.sum_prod_type, Fintype.sum_unique,
    mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]
  rfl

/-- **The canonical identification passes the identity of `𝒩` unchanged.** -/
theorem emptyPassage_unchanged :
    emptyPassage Λ * ((1 : Matrix Λ.L Λ.L ℂ) ⊗ₖ
        Matrix.of fun (a : F.Tup sort × strType q []) (z : F.Tup sort) => if a.1 = z then (1 : ℂ) else 0) *
      (Matrix.of fun (p : Λ.L × F.Tup sort) (x : Λ.L) => if p.1 = x then (1 : ℂ) else 0) =
    ((Matrix.of fun (a : F.Tup sort × strType q []) (z : F.Tup sort) => if a.1 = z then (1 : ℂ) else 0) ⊗ₖ
        (1 : Matrix Λ.L Λ.L ℂ)) * balanceWith sort (listRight F sort) Λ.bim.l *
      (Matrix.of fun (p : F.Tup sort × Λ.L) (x : Λ.L) => if p.2 = x then (1 : ℂ) else 0) := by
  set ι := Matrix.of fun (a : F.Tup sort × strType q []) (z : F.Tup sort) => if a.1 = z then (1 : ℂ) else 0
    with hι
  have hR : ((1 : Matrix Λ.L Λ.L ℂ) ⊗ₖ ι) *
      (Matrix.of fun (p : Λ.L × F.Tup sort) (x : Λ.L) => if p.1 = x then (1 : ℂ) else 0) = emptyInR Λ := by
    ext ⟨x, p⟩ x'
    simp only [hι, emptyInR, Matrix.mul_apply, Matrix.of_apply, Matrix.kroneckerMap_apply, Fintype.sum_prod_type,
      Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_ite_irrel, Finset.sum_const_zero]
  have hL : (ι ⊗ₖ (1 : Matrix Λ.L Λ.L ℂ)) *
      (Matrix.of fun (p : F.Tup sort × Λ.L) (x : Λ.L) => if p.2 = x then (1 : ℂ) else 0) = emptyInL Λ := by
    ext ⟨p, x⟩ x'
    simp only [hι, emptyInL, Matrix.mul_apply, Matrix.of_apply, Matrix.kroneckerMap_apply, Fintype.sum_prod_type,
      Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_ite_irrel, Finset.sum_const_zero]
  have hB : (ι ⊗ₖ (1 : Matrix Λ.L Λ.L ℂ)) * balanceWith sort (listRight F sort) Λ.bim.l =
      liftTgtProj Λ * (ι ⊗ₖ (1 : Matrix Λ.L Λ.L ℂ)) := by
    simp only [liftTgtProj, balanceWith, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul,
      ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, hι]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [nilIns_listRight (K := K)]
  rw [Matrix.mul_assoc, hR, hB, Matrix.mul_assoc, hL, emptyPassage,
    Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc (emptyInR Λ)ᴴ, emptyInR_norm, Matrix.mul_one]

/-- The concatenation of `V` with the empty string is the right action of `𝒩` on `M`. -/
theorem strConcat_nil_apply (m' m : F.Tup sort × strType q [true]) (n : F.Tup sort × strType q []) :
    strConcatTo K sort [true] [] [true] rfl m' (m, n) =
      adjRight F sort (K.strCarrier [true]) (Pi.single n.1 1) m' m := by
  have e1 : ((strAppendEquiv [true] []) m'.2).1 = m'.2 := by
    rcases m' with ⟨g, i, u⟩
    rfl
  have e2 : ((strAppendEquiv [true] []) m'.2).2 = n.2 := Subsingleton.elim _ _
  simp only [strConcatTo, adjRight, Evaluation.Odd.Structure.rightActM, Matrix.of_apply]
  simp [Pi.single_apply, e1, e2]

/-- `φ (1 ⊗ ε₀) = (1 ⊗ r) (φ ⊗ 1)`, in coordinates. -/
theorem phi_concat_nil (m2 : F.Tup sort × strType q [true]) (x4 : Λ.L) (xo' : Xo)
    (m : F.Tup sort × strType q [true]) (n : F.Tup sort × strType q []) :
    ∑ x3, emptyActR Λ x4 (x3, n) * Λ.φ (m2, x3) (xo', m) =
      ∑ m', Λ.φ (m2, x4) (xo', m') * strConcatTo K sort [true] [] [true] rfl m' (m, n) := by
  have h := congrFun (congrFun (Λ.φ_right (Pi.single n.1 1)) (m2, x4)) (xo', m)
  simp only [Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type, ite_mul,
    mul_ite, one_mul, zero_mul, mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    Finset.sum_ite_irrel, Finset.sum_const_zero] at h
  have h2 : (((1 : Matrix (F.Tup sort × strType q [true]) (F.Tup sort × strType q [true]) ℂ) ⊗ₖ
      Λ.bim.r (Pi.single n.1 1) : Matrix ((F.Tup sort × strType q [true]) × Λ.L)
        ((F.Tup sort × strType q [true]) × Λ.L) ℂ) * Λ.φ :
      Matrix ((F.Tup sort × strType q [true]) × Λ.L) (Xo × (F.Tup sort × strType q [true])) ℂ) (m2, x4) (xo', m) = ∑ x3, Λ.bim.r (Pi.single n.1 1) x4 x3 * Λ.φ (m2, x3) (xo', m) := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_irrel,
      Finset.sum_const_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  simp only [strConcat_nil_apply, emptyActR, Matrix.of_apply, Fintype.sum_prod_type]
  rw [← h2, h]
  rfl

/-- The target isometry `x ↦ P (𝟙 ⊗ x)`, in coordinates. -/
theorem tgtIso_apply (n1 : F.Tup sort × strType q []) (x2 x4 : Λ.L) :
    (liftTgtProj Λ * emptyInL Λ) (n1, x2) x4 = ∑ c : F.Tup sort × F.Tup sort,
      coUnit (F.frameMul sort) (F.frameUnit sort) c * (Pi.single c.1 (1 : ℂ) : F.Tup sort → ℂ) n1.1 *
        Λ.bim.l (Pi.single c.2 1) x2 x4 := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [emptyInL, Matrix.of_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have e : ∀ n', liftTgtProj Λ (n1, x2) (n', x4) = ∑ c : F.Tup sort × F.Tup sort,
      coUnit (F.frameMul sort) (F.frameUnit sort) c *
        (adjRight F sort (K.strCarrier []) (Pi.single c.1 1) n1 n' * Λ.bim.l (Pi.single c.2 1) x2 x4) := by
    intro n'
    simp only [liftTgtProj, balanceWith, Matrix.sum_apply, Matrix.smul_apply, Matrix.kroneckerMap_apply,
      smul_eq_mul]
  simp only [e]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [← Finset.mul_sum, ← Finset.sum_mul, rowSum_adjRight_nil, mul_assoc]

/-- `(ε₀ ⊗ 1)(1 ⊗ x ↦ P (𝟙 ⊗ x))` is the product over `𝒩` of `M` and `X^♮`, in coordinates. -/
theorem concat_tgtIso (m2 m1 : F.Tup sort × strType q [true]) (x2 x4 : Λ.L) :
    ∑ n1, strConcatTo K sort [true] [] [true] rfl m2 (m1, n1) * (liftTgtProj Λ * emptyInL Λ) (n1, x2) x4 =
      balanceWith sort (adjRight F sort (K.strCarrier [true])) Λ.bim.l (m2, x2) (m1, x4) := by
  simp only [tgtIso_apply, balanceWith, Matrix.sum_apply, Matrix.smul_apply, Matrix.kroneckerMap_apply,
    smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_unique, strConcat_nil_apply, Pi.single_apply, mul_ite, mul_one, mul_zero, ite_mul,
    zero_mul, Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  ring

/-- **`φ` lands in the product over `𝒩`**: `Q φ = φ` for the projection `Q` onto `M ⊗_𝒩 X^♮`. -/
theorem balance_phi :
    balanceWith sort (adjRight F sort (K.strCarrier [true])) Λ.bim.l * Λ.φ = Λ.φ := by
  set Q := balanceWith sort (adjRight F sort (K.strCarrier [true])) Λ.bim.l with hQdef
  have hQQ : Q * Q = Q := balanceWith_idem (isRightActionOf_adjRight _) (BimoduleWire.isLeftActionOf Λ.bim)
  have hcomm : (legMs sort pc ⊗ₖ (1 : Matrix Λ.L Λ.L ℂ)) * Q = Q * (legMs sort pc ⊗ₖ (1 : Matrix Λ.L Λ.L ℂ)) :=
    balanceWith_commute_left fun η => adjLeft_adjRight_comm F sort _ pc η
  have key : Q * (Λ.φ * Λ.φᴴ) = Λ.φ * Λ.φᴴ := by
    rw [Λ.φ_range, ← hQdef, ← Matrix.mul_assoc, ← hcomm, Matrix.mul_assoc, hQQ]
  have hX : (Q * Λ.φ - Λ.φ) * (Q * Λ.φ - Λ.φ)ᴴ = 0 := by
    calc (Q * Λ.φ - Λ.φ) * (Q * Λ.φ - Λ.φ)ᴴ
        = Q * (Λ.φ * Λ.φᴴ) * Qᴴ - Q * (Λ.φ * Λ.φᴴ) - Λ.φ * Λ.φᴴ * Qᴴ + Λ.φ * Λ.φᴴ := by
          rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul]
          simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]
          abel
      _ = 0 := by rw [key]; abel
  have hX' : ((Q * Λ.φ - Λ.φ)ᴴ)ᴴ * (Q * Λ.φ - Λ.φ)ᴴ = 0 := by rw [Matrix.conjTranspose_conjTranspose]; exact hX
  have h0 := Matrix.conjTranspose_mul_self_eq_zero.mp hX'
  rw [Matrix.conjTranspose_eq_zero] at h0
  exact sub_eq_zero.mp h0

/-- **The core of the padding**: `(ε₀ ⊗ 1)(1 ⊗ R)(φ ⊗ 1) = φ (1 ⊗ ε₀)`, in coordinates. -/
theorem emptyPassage_core (h1 : (liftSrcProj Λ)ᴴ = liftSrcProj Λ) (m2 : F.Tup sort × strType q [true]) (x2 : Λ.L)
    (xo' : Xo) (m : F.Tup sort × strType q [true]) (n : F.Tup sort × strType q []) :
    ∑ m1, ∑ n1, ∑ x3, strConcatTo K sort [true] [] [true] rfl m2 (m1, n1) * emptyPassage Λ (n1, x2) (x3, n) *
        Λ.φ (m1, x3) (xo', m) =
      ∑ m', Λ.φ (m2, x2) (xo', m') * strConcatTo K sort [true] [] [true] rfl m' (m, n) := by
  obtain ⟨hA, -, -⟩ := proj_isometry_of (liftSrcProj Λ) (emptyInR Λ) (emptyActR Λ) h1
    (liftSrcProj_idem Λ) (emptyInR_norm Λ) (liftSrcProj_in_act Λ)
  have hR0 : emptyPassage Λ = (liftTgtProj Λ * emptyInL Λ) * emptyActR Λ := by
    rw [← hA]; simp only [emptyPassage, Matrix.mul_assoc]
  have eR : ∀ n1 x3, emptyPassage Λ (n1, x2) (x3, n) =
      ∑ x4, (liftTgtProj Λ * emptyInL Λ) (n1, x2) x4 * emptyActR Λ x4 (x3, n) := by
    intro n1 x3; rw [hR0, Matrix.mul_apply]
  set ε0 := strConcatTo K sort [true] [] [true] rfl with hε0
  set V2 := liftTgtProj Λ * emptyInL Λ with hV2
  calc _ = ∑ m1, ∑ x4, (∑ n1, ε0 m2 (m1, n1) * V2 (n1, x2) x4) *
        (∑ x3, emptyActR Λ x4 (x3, n) * Λ.φ (m1, x3) (xo', m)) := by
        simp only [eR, Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun _ _ => ?_
        rw [sum_perm3]
        refine Finset.sum_congr rfl fun _ _ => ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    _ = ∑ m1, ∑ x4, balanceWith sort (adjRight F sort (K.strCarrier [true])) Λ.bim.l (m2, x2) (m1, x4) *
        ∑ m', Λ.φ (m1, x4) (xo', m') * ε0 m' (m, n) := by
        simp only [hV2, hε0, concat_tgtIso, phi_concat_nil]
    _ = ∑ m', (∑ m1, ∑ x4, balanceWith sort (adjRight F sort (K.strCarrier [true])) Λ.bim.l (m2, x2) (m1, x4) *
        Λ.φ (m1, x4) (xo', m')) * ε0 m' (m, n) := by
        simp only [Finset.mul_sum, Finset.sum_mul]
        rw [sum_perm3]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    _ = _ := by
        refine Finset.sum_congr rfl fun m' _ => ?_
        congr 1
        have h := congrFun (congrFun (balance_phi Λ) (m2, x2)) (xo', m')
        rw [Matrix.mul_apply, Fintype.sum_prod_type] at h
        exact h

/-- **The canonical identification is a passage of the lift through the empty string**, as soon as
some passage through the empty string exists. -/
theorem emptyPassage_isLiftPassage
    {Rm : Matrix ((F.Tup sort × strType q []) × Λ.L) (Λ.L × (F.Tup sort × strType q [])) ℂ}
    (hR : IsLiftPassage Λ [] Rm) : IsLiftPassage Λ [] (emptyPassage Λ) := by
  have h1 : (liftSrcProj Λ)ᴴ = liftSrcProj Λ := by
    have e : liftSrcProj Λ = Rmᴴ * Rm := hR.1.symm
    rw [e, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  have h2 : (liftTgtProj Λ)ᴴ = liftTgtProj Λ := by
    have e : liftTgtProj Λ = Rm * Rmᴴ := hR.2.1.symm
    rw [e, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  obtain ⟨a, b, c, d⟩ := emptyPassage_conditions Λ h1 h2
  refine ⟨a, b, c, d, ?_⟩
  unfold padConc
  exact padding_of_host_core _ _ Λ.ψ (emptyPassage Λ) Λ.φ (cX []) Λ.host (emptyPassage_core Λ h1)

end Lift

/-! ### Lemma 15.45 (proof): `R_{X,∅}` at the shores -/

section Shore

open SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Fine

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  {M : pair.ShoreMatrices C finite charts} {N : ℕ} {sort : Fin N → Bool}
  {pc : CodeFamily.Tup (shoreFamily M) sort → ℂ} {Xo : Type} [Fintype Xo] [DecidableEq Xo]
  {cX : ∀ T : List Bool, Matrix ((CodeFamily.Tup (shoreFamily M) sort × strType q (padded T)) × Xo)
    (Xo × (CodeFamily.Tup (shoreFamily M) sort × strType q (padded T))) ℂ}

/-- **The passage of a lift through the empty string is the canonical identification**
(Lemma 15.45, proof): by the uniqueness of the passages (Lemma 15.43(iv)), `R_{X,∅}` is the
identification `X^♮ ⊗_𝒩 𝒩 = X^♮ = 𝒩 ⊗_𝒩 X^♮`, so it passes the identity of `𝒩` unchanged. -/
theorem liftPassage_empty (Y : PlaceLift (pc := pc) Xo cX) (hU : liftPassage_statement Y.Λ) :
    liftPassage_empty_statement Y := by
  have hE := emptyPassage_isLiftPassage Y.Λ (Y.isPass [])
  obtain ⟨R', -, huniq⟩ := hU []
  have hY : Y.R [] = emptyPassage Y.Λ := (huniq _ (Y.isPass [])).trans (huniq _ hE).symm
  unfold liftPassage_empty_statement LiftPassesUnchanged emptyIns
  rw [hY]
  exact emptyPassage_unchanged Y.Λ

end Shore

end SymPlGH.Paper.Section15Steps
