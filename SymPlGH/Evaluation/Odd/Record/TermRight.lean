module

public import SymPlGH.Evaluation.Odd.Record.RightAction
public import SymPlGH.Evaluation.Odd.Record.LeftLinear

/-!
# Terms of the record are right-linear

Lemmas 13.19, 13.25 and 13.27 (the right action of `F(Y)` through the passage; the product law;
`π_g = m (I ⊗ α_g)` with `α_g` a unitary algebra automorphism; the Frobenius laws of the
regular summand), Lemma 15.24 (`u, v : R → T` are physical bimodule
maps).

The values at the unit of the terms of the record are right-linear for the right actions of the
opened words (`term_rightLin`). The ingredients:

* the datum's passages satisfy the product law in operator form (`passLeft_letter`,
  `passLeft_wordPassage`);
* the right Frobenius law `m^* R_w = (I ⊗ R_w) m^*`, the conjugate of the left one
  (`comul_rightMul`);
* `Π̂_g = Π_g (η ⊗ I) = π_g^* α_g` is right-linear (`resolutionUnit_rightMul`);
* the readers are right-linear (`reader_rightLin`), from the datum's law for the right action
  `(m ⊗ I)(I ⊗ c^{-1})`, which equals the transported right action under the unit law and the
  product law.

The same holds for the terms with lifts (`liftTerm_rightLin`, Lemma 13.25 in global coordinates):
the passages at the lifts satisfy the product and unit laws, the resolution of a node of twist `t` is read through a
multiplicative unitary `B_t` on the second factor (`conjResolutionUnit_rightMul`), and the tensor rule passes the left
word at two lifts (`rightLin_tensorConjAt`); `term_rightLin` is the case of the trivial lifts.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped BigOperators Kronecker

namespace RecordDatum

variable {L : ExactFieldPresentation} (R : RecordDatum L)

/-- The regular summand is associative. -/
theorem regAlgebra_assoc (laws : R.Laws) : (R.regAlgebra laws).Assoc := laws.mul_assoc

/-- **The passage through a letter satisfies the product law** (Lemma 13.19). -/
theorem passLeft_letter (laws : R.Laws) (a : Fin R.letters) :
    (R.refPassage laws a).PassLeft (R.regAlgebra laws) :=
  passLeft_of_passMul _ _ (laws.passage_mul a)

/-- **The passage through a word satisfies the product law.** -/
theorem passLeft_wordPassage (laws : R.Laws) (w : List (Fin R.letters)) :
    (wordPassage (R.refPassage laws) w).PassLeft (R.regAlgebra laws) :=
  passLeft_word _ _ (R.passLeft_letter laws) w

/-- The conjugation of the record field is an involution. -/
theorem conj_conj (laws : R.Laws) (z : L.K) : R.conj (R.conj z) = z := by
  apply L.complexEmbedding.injective
  rw [laws.conj_embedding, laws.conj_embedding]
  simp

/-- `m^*` in coordinates is the conjugate of `m`. -/
theorem comul_apply (i j k : R.Reg) : R.comul (i, j) k = R.conj (R.mul k (i, j)) := rfl

/-- **The right Frobenius law** `Δ(b c) = Δ(b)(1 ⊗ c)` in coordinates: the conjugate of the left
law at permuted indices. -/
theorem frobenius_right (laws : R.Laws) (i j a b : R.Reg) :
    ∑ t, R.comul (i, j) t * R.mul t (a, b) = ∑ s, R.comul (i, s) a * R.mul j (s, b) := by
  have hc := congrArg R.conj (laws.frobenius a b i j)
  simp only [map_sum, map_mul, comul_apply, R.conj_conj laws] at hc
  simp only [comul_apply]
  calc ∑ t, R.conj (R.mul t (i, j)) * R.mul t (a, b)
        = ∑ t, R.mul t (a, b) * R.conj (R.mul t (i, j)) :=
          Finset.sum_congr rfl fun _ _ => mul_comm _ _
    _ = _ := hc.symm

/-- **`m^* R_z = (I ⊗ R_z) m^*`** (the right Frobenius law). -/
theorem comul_rightMul (laws : R.Laws) (z : R.Reg → L.K) :
    R.comul * rightMulR (R.regAlgebra laws) z =
      ((1 : Matrix R.Reg R.Reg L.K) ⊗ₖ rightMulR (R.regAlgebra laws) z) * R.comul := by
  ext ⟨i, j⟩ b
  rw [one_kron_mul_apply, Matrix.mul_apply]
  simp only [rightMulR, regAlgebra, Matrix.of_apply]
  rw [sum_mul_sum_swap]
  simp only [Finset.sum_mul]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  calc ∑ t, R.comul (i, j) t * (R.mul t (b, c) * z c)
        = (∑ t, R.comul (i, j) t * R.mul t (b, c)) * z c := by
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by ring
    _ = (∑ s, R.comul (i, s) b * R.mul j (s, c)) * z c := by rw [R.frobenius_right laws]
    _ = ∑ s, R.mul j (s, c) * z c * R.comul (i, s) b := by
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by ring

/-- The product law of a matrix on `R`, `φ m = m (φ ⊗ φ)`, in coordinates. -/
theorem mulHom_apply {φ : Matrix R.Reg R.Reg L.K} (hφ : φ * R.mul = R.mul * (φ ⊗ₖ φ)) (i a c : R.Reg) :
    ∑ t, φ i t * R.mul t (a, c) = ∑ s, ∑ s', R.mul i (s, s') * φ s a * φ s' c := by
  have h := congrFun (congrFun hφ i) (a, c)
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply] at h
  rw [h]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- **The slot permutations are multiplicative**: `α_g m = m (α_g ⊗ α_g)`. -/
theorem slotAction_mul_eq (laws : R.Laws) (g : R.Perms) :
    R.slotAction g * R.mul = R.mul * (R.slotAction g ⊗ₖ R.slotAction g) := by
  ext i ⟨a, c⟩
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply]
  rw [laws.slotAction_mul_hom g i a c]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- **A multiplicative matrix moves right multiplication**: `φ m = m (φ ⊗ φ)` gives `φ R_z = R_{φ z} φ`. -/
theorem rightMul_of_mul_eq (laws : R.Laws) {φ : Matrix R.Reg R.Reg L.K} (hφ : φ * R.mul = R.mul * (φ ⊗ₖ φ))
    (z : R.Reg → L.K) :
    φ * rightMulR (R.regAlgebra laws) z = rightMulR (R.regAlgebra laws) (φ *ᵥ z) * φ := by
  ext i a
  simp only [Matrix.mul_apply, rightMulR, regAlgebra, Matrix.of_apply, Matrix.mulVec, dotProduct]
  rw [sum_mul_sum_swap]
  have h : ∀ c, ∑ t, φ i t * R.mul t (a, c) = ∑ s, ∑ s', R.mul i (s, s') * φ s a * φ s' c :=
    fun c => R.mulHom_apply hφ i a c
  calc ∑ c, ∑ t, φ i t * (R.mul t (a, c) * z c)
        = ∑ c, (∑ t, φ i t * R.mul t (a, c)) * z c := by
          refine Finset.sum_congr rfl fun c _ => ?_
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by ring
    _ = ∑ c, (∑ s, ∑ s', R.mul i (s, s') * φ s a * φ s' c) * z c := by
          simp only [h]
    _ = ∑ s, (∑ s', R.mul i (s, s') * ∑ c, φ s' c * z c) * φ s a := by
          simp only [Finset.mul_sum, Finset.sum_mul]
          conv_lhs => rw [Finset.sum_comm]
          conv_lhs => enter [2, s]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
            Finset.sum_congr rfl fun _ _ => by ring

/-- **A multiplicative matrix moves left multiplication**: `φ m = m (φ ⊗ φ)` gives `φ L_x = L_{φ x} φ`. -/
theorem leftMul_of_mul_eq (laws : R.Laws) {φ : Matrix R.Reg R.Reg L.K} (hφ : φ * R.mul = R.mul * (φ ⊗ₖ φ))
    (x : R.Reg → L.K) :
    φ * leftMulR (R.regAlgebra laws) x = leftMulR (R.regAlgebra laws) (φ *ᵥ x) * φ := by
  ext i b
  simp only [Matrix.mul_apply, leftMulR, regAlgebra, Matrix.of_apply, Matrix.mulVec, dotProduct]
  rw [sum_mul_sum_swap']
  have h : ∀ c, ∑ t, φ i t * R.mul t (c, b) = ∑ s, ∑ s', R.mul i (s, s') * φ s c * φ s' b :=
    fun c => R.mulHom_apply hφ i c b
  calc ∑ c, ∑ t, φ i t * (R.mul t (c, b) * x c)
        = ∑ c, (∑ t, φ i t * R.mul t (c, b)) * x c := by
          refine Finset.sum_congr rfl fun c _ => ?_
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by ring
    _ = ∑ c, (∑ s, ∑ s', R.mul i (s, s') * φ s c * φ s' b) * x c := by
          simp only [h]
    _ = ∑ s', (∑ s, R.mul i (s, s') * ∑ c, φ s c * x c) * φ s' b := by
          simp only [Finset.mul_sum, Finset.sum_mul]
          conv_lhs => rw [Finset.sum_comm]
          conv_lhs => enter [2, s]; rw [Finset.sum_comm]
          conv_lhs => rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
            Finset.sum_congr rfl fun _ _ => by ring

/-- **`α_g R_z = R_{α_g z} α_g`** (`α_g` is an algebra automorphism). -/
theorem slotAction_rightMul (laws : R.Laws) (g : R.Perms) (z : R.Reg → L.K) :
    R.slotAction g * rightMulR (R.regAlgebra laws) z =
      rightMulR (R.regAlgebra laws) (R.slotAction g *ᵥ z) * R.slotAction g :=
  R.rightMul_of_mul_eq laws (R.slotAction_mul_eq laws g) z

/-- **`α_g^* = α_{g⁻¹}`**. -/
theorem adj_slotAction (laws : R.Laws) (g : R.Perms) :
    R.adj (R.slotAction g) = R.slotAction g⁻¹ := by
  have h1 : R.slotAction g * R.adj (R.slotAction g) = 1 := laws.slotAction_unitary g
  have h2 : R.slotAction g⁻¹ * R.slotAction g = 1 := by
    rw [← laws.slotAction_mul, inv_mul_cancel, laws.slotAction_one]
  calc R.adj (R.slotAction g) = (R.slotAction g⁻¹ * R.slotAction g) * R.adj (R.slotAction g) := by
        rw [h2, Matrix.one_mul]
    _ = R.slotAction g⁻¹ := by rw [Matrix.mul_assoc, h1, Matrix.mul_one]

/-- The unit inserted in the first factor: `c ↦ 1 ⊗ c`. -/
def insertUnit : Matrix (R.Reg × R.Reg) R.Reg L.K :=
  Matrix.of fun q c => R.unit q.1 * if q.2 = c then 1 else 0

/-- `π_g (1 ⊗ ·) = α_g`. -/
theorem pi_insertUnit (laws : R.Laws) (g : R.Perms) : R.pi g * R.insertUnit = R.slotAction g := by
  ext i c
  simp only [Matrix.mul_apply, insertUnit, RecordDatum.pi, Matrix.of_apply, Fintype.sum_prod_type,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  calc ∑ u, (∑ t, R.mul i (u, t) * R.slotAction g t c) * R.unit u
        = ∑ t, (∑ u, R.unit u * R.mul i (u, t)) * R.slotAction g t c := by
          simp only [Finset.sum_mul]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    _ = R.slotAction g i c := by
          simp only [laws.unit_mul, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ,
            ite_true]

/-- **`Π_g (1 ⊗ ·) = π_g^* α_g` is right-linear**: `Π̂_g R_z = (I ⊗ R_z) Π̂_g`. -/
theorem resolutionUnit_rightMul (laws : R.Laws) (g : R.Perms) (z : R.Reg → L.K) :
    R.resolution g * R.insertUnit * rightMulR (R.regAlgebra laws) z =
      ((1 : Matrix R.Reg R.Reg L.K) ⊗ₖ rightMulR (R.regAlgebra laws) z) *
        (R.resolution g * R.insertUnit) := by
  have hres : R.resolution g * R.insertUnit =
      ((1 : Matrix R.Reg R.Reg L.K) ⊗ₖ R.slotAction g⁻¹) * R.comul * R.slotAction g := by
    unfold resolution
    rw [Matrix.mul_assoc, R.pi_insertUnit laws, R.adj_pi, R.adj_slotAction laws]
  have hinv : R.slotAction g⁻¹ *ᵥ (R.slotAction g *ᵥ z) = z := by
    rw [Matrix.mulVec_mulVec, ← laws.slotAction_mul, inv_mul_cancel, laws.slotAction_one,
      Matrix.one_mulVec]
  rw [hres, Matrix.mul_assoc, R.slotAction_rightMul laws, ← Matrix.mul_assoc,
    Matrix.mul_assoc _ R.comul, R.comul_rightMul laws, ← Matrix.mul_assoc,
    ← Matrix.mul_kronecker_mul, Matrix.mul_one, R.slotAction_rightMul laws, hinv,
    show (1 : Matrix R.Reg R.Reg L.K) ⊗ₖ (rightMulR (R.regAlgebra laws) z * R.slotAction g⁻¹) =
      ((1 : Matrix R.Reg R.Reg L.K) ⊗ₖ rightMulR (R.regAlgebra laws) z) *
        ((1 : Matrix R.Reg R.Reg L.K) ⊗ₖ R.slotAction g⁻¹) by
      rw [← Matrix.mul_kronecker_mul, Matrix.mul_one]]
  simp only [Matrix.mul_assoc]

/-- `(1 ⊗ B)(1 ⊗ ·) = (1 ⊗ ·) B`. -/
theorem one_kron_insertUnit (B : Matrix R.Reg R.Reg L.K) :
    ((1 : Matrix R.Reg R.Reg L.K) ⊗ₖ B) * R.insertUnit = R.insertUnit * B := by
  ext ⟨a, b⟩ c
  simp only [Matrix.mul_apply, insertUnit, Matrix.of_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
    Fintype.sum_prod_type, ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  ring

/-- **The resolution read through `B` at the unit**: `(1 ⊗ B)^* Π_g (1 ⊗ B)(1 ⊗ ·) = (1 ⊗ B)^* Π̂_g B`. -/
theorem conjResolution_insertUnit (B : Matrix R.Reg R.Reg L.K) (g : R.Perms) :
    R.conjResolution B g * R.insertUnit =
      R.adj ((1 : Matrix R.Reg R.Reg L.K) ⊗ₖ B) * (R.resolution g * R.insertUnit) * B := by
  unfold conjResolution
  rw [Matrix.mul_assoc _ _ R.insertUnit, R.one_kron_insertUnit]
  simp only [Matrix.mul_assoc]

/-- **`Π̂^B_g R_z = (I ⊗ R_z) Π̂^B_g`** for a multiplicative unitary `B` (Lemma 13.27: the twisted
resolution is a bimodule map). -/
theorem conjResolutionUnit_rightMul (laws : R.Laws) {B : Matrix R.Reg R.Reg L.K}
    (hBm : B * R.mul = R.mul * (B ⊗ₖ B)) (hBu : B * R.adj B = 1) (g : R.Perms) (z : R.Reg → L.K) :
    R.conjResolution B g * R.insertUnit * rightMulR (R.regAlgebra laws) z =
      ((1 : Matrix R.Reg R.Reg L.K) ⊗ₖ rightMulR (R.regAlgebra laws) z) *
        (R.conjResolution B g * R.insertUnit) := by
  have hBu' : R.adj B * B = 1 := mul_eq_one_comm.mp hBu
  have hr := R.rightMul_of_mul_eq laws hBm z
  have hr' : R.adj B * rightMulR (R.regAlgebra laws) (B *ᵥ z) =
      rightMulR (R.regAlgebra laws) z * R.adj B := by
    calc R.adj B * rightMulR (R.regAlgebra laws) (B *ᵥ z)
          = R.adj B * (rightMulR (R.regAlgebra laws) (B *ᵥ z) * B) * R.adj B := by
            simp only [Matrix.mul_assoc, hBu, Matrix.mul_one]
      _ = R.adj B * (B * rightMulR (R.regAlgebra laws) z) * R.adj B := by rw [hr]
      _ = rightMulR (R.regAlgebra laws) z * R.adj B := by
            rw [← Matrix.mul_assoc (R.adj B), hBu', Matrix.one_mul]
  have hk : R.adj ((1 : Matrix R.Reg R.Reg L.K) ⊗ₖ B) *
      ((1 : Matrix R.Reg R.Reg L.K) ⊗ₖ rightMulR (R.regAlgebra laws) (B *ᵥ z)) =
      ((1 : Matrix R.Reg R.Reg L.K) ⊗ₖ rightMulR (R.regAlgebra laws) z) *
        R.adj ((1 : Matrix R.Reg R.Reg L.K) ⊗ₖ B) := by
    rw [R.adj_one_kronecker, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, hr']
  rw [R.conjResolution_insertUnit, Matrix.mul_assoc _ B, hr, ← Matrix.mul_assoc _ _ B,
    Matrix.mul_assoc (R.adj _), R.resolutionUnit_rightMul laws g (B *ᵥ z), ← Matrix.mul_assoc (R.adj _), hk]
  simp only [Matrix.mul_assoc]

/-- **The unit law of the datum's passages.** -/
theorem passUnit_letter (laws : R.Laws) (a : Fin R.letters) :
    (R.refPassage laws a).PassUnit (R.regAlgebra laws) := laws.passage_unit a

/-- The word passage of every word passes the unit. -/
theorem passUnit_wordPassage (laws : R.Laws) (w : List (Fin R.letters)) :
    (wordPassage (R.refPassage laws) w).PassUnit (R.regAlgebra laws) :=
  passUnit_word _ _ (R.passUnit_letter laws) w

/-- Left multiplication `a ⊗ w ↦ a · w` from `R ⊗ F(V)` to `F(V)`. -/
def mulOut (V : Type) [DecidableEq V] : Matrix (R.Reg × V) (R.Reg × (R.Reg × V)) L.K :=
  Matrix.of fun p q => R.mul p.1 (q.1, q.2.1) * if p.2 = q.2.2 then 1 else 0

/-- `H ⊗ I_Y` for `H : R → R ⊗ R`. -/
def hatOn (H : Matrix (R.Reg × R.Reg) R.Reg L.K) (Y : Type) [DecidableEq Y] :
    Matrix (R.Reg × (R.Reg × Y)) (R.Reg × Y) L.K :=
  Matrix.of fun p q => H (p.1, p.2.1) q.1 * if p.2.2 = q.2 then 1 else 0

variable {Y V : Type} [Fintype Y] [DecidableEq Y] [Fintype V] [DecidableEq V]

/-- **The value at the unit of a resolved left-linear map**: `m (I ⊗ M_0)(Π̂ ⊗ I)`. -/
theorem atUnit_resolve_leftExtend (laws : R.Laws) (Pi : Matrix (R.Reg × R.Reg) (R.Reg × R.Reg) L.K)
    (M0 : Matrix (R.Reg × V) (R.Reg × Y) L.K) :
    atUnit (R.regAlgebra laws) (Expr.resolve Pi (leftExtend (R.regAlgebra laws) M0)) =
      R.mulOut V * onSecond R.Reg M0 * R.hatOn (Pi * R.insertUnit) Y := by
  ext ⟨i, v⟩ ⟨b, y⟩
  simp only [atUnit, Expr.resolve, leftExtend, regAlgebra, mulOut, hatOn, onSecond, insertUnit,
    Matrix.mul_apply, Matrix.of_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
    Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul,
    Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]
  rw [sum_mul_sum_swap']
  refine Finset.sum_congr rfl fun a' _ => ?_
  rw [sum_mul_sum_swap']
  refine Finset.sum_congr rfl fun b' _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun u _ => by ring

/-- **`H ⊗ I` intertwines the right actions** for every `H : R → R ⊗ R` with `H R_z = (I ⊗ R_z) H`:
`(H ⊗ I) r_Y(z) = (I ⊗ r_Y(z))(H ⊗ I)`. -/
theorem hatOn_rightAct_of (laws : R.Laws) (H : Matrix (R.Reg × R.Reg) R.Reg L.K)
    (hHz : ∀ z, H * rightMulR (R.regAlgebra laws) z = ((1 : Matrix R.Reg R.Reg L.K) ⊗ₖ rightMulR (R.regAlgebra laws) z) * H)
    (P : RefPassage R.Reg Y L.K)
    (hP : P.PassLeft (R.regAlgebra laws)) (hU : P.PassUnit (R.regAlgebra laws)) (z : R.Reg → L.K) :
    R.hatOn H Y * passRightAct (R.regAlgebra laws) P z =
      onSecond R.Reg (passRightAct (R.regAlgebra laws) P z) * R.hatOn H Y := by
  have hH : ∀ s a t b, ∑ b₂, H (a, t) b₂ * R.mul b₂ (b, s) = ∑ t₂, R.mul t (t₂, s) * H (a, t₂) b := by
    intro s a t b
    have h := congrFun (congrFun (hHz (Pi.single s 1)) (a, t)) b
    rw [Matrix.mul_apply, one_kron_mul_apply] at h
    simp only [rightMulR, regAlgebra, Matrix.of_apply, Pi.single_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h
    exact h
  have htext := rightAct_text (R.regAlgebra laws) (R.regAlgebra_assoc laws) P hP hU laws.mul_unit z
  ext ⟨a, t, y'⟩ ⟨b, y⟩
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, hatOn, onSecond, Matrix.of_apply, mul_ite,
    mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_irrel, Finset.sum_const_zero,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  simp only [htext]
  set ρ : R.Reg → L.K := fun s => ∑ t', P.cinv (s, y') (y, t') * z t'
  change ∑ x, H (a, t) x * ∑ s, (R.regAlgebra laws).mul x (b, s) * ρ s =
    ∑ x, (∑ s, (R.regAlgebra laws).mul t (x, s) * ρ s) * H (a, x) b
  simp only [regAlgebra]
  calc ∑ x, H (a, t) x * ∑ s, R.mul x (b, s) * ρ s
        = ∑ s, (∑ x, H (a, t) x * R.mul x (b, s)) * ρ s := by
          rw [sum_mul_sum_swap']
          refine Finset.sum_congr rfl fun _ _ => ?_
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by ring
    _ = ∑ s, (∑ t₂, R.mul t (t₂, s) * H (a, t₂) b) * ρ s := by
          simp only [hH]
    _ = ∑ x, (∑ s, R.mul t (x, s) * ρ s) * H (a, x) b := by
          simp only [Finset.sum_mul]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- **Left multiplication passes an operator commuting with left multiplication.** -/
theorem mulOut_comm (laws : R.Laws) {S : Matrix (R.Reg × V) (R.Reg × V) L.K}
    (hS : ∀ x, (leftMulR (R.regAlgebra laws) x ⊗ₖ (1 : Matrix V V L.K)) * S =
      S * (leftMulR (R.regAlgebra laws) x ⊗ₖ (1 : Matrix V V L.K))) :
    R.mulOut V * onSecond R.Reg S = S * R.mulOut V := by
  ext ⟨i, v⟩ ⟨a, t₂, v₂⟩
  have h := congrFun (congrFun (hS (Pi.single a 1)) (i, v)) (t₂, v₂)
  rw [kron_one_mul_apply'', mul_kron_one_apply'] at h
  simp only [leftMulR_single, regAlgebra] at h
  simp only [mulOut, onSecond, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.of_apply, mul_ite,
    mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_irrel, Finset.sum_const_zero,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  exact h

/-- **Resolving the reference edge by a bimodule resolution keeps right-linearity** (Lemma 13.27: `Π_g` is a bimodule
map): for every `Π` with `Π̂ R_z = (I ⊗ R_z) Π̂`, `Π̂ = Π (1 ⊗ ·)`. -/
theorem rightLin_resolve_of (laws : R.Laws) (Pi : Matrix (R.Reg × R.Reg) (R.Reg × R.Reg) L.K)
    (hPi : ∀ z, Pi * R.insertUnit * rightMulR (R.regAlgebra laws) z =
      ((1 : Matrix R.Reg R.Reg L.K) ⊗ₖ rightMulR (R.regAlgebra laws) z) * (Pi * R.insertUnit))
    (PY : RefPassage R.Reg Y L.K)
    (PV : RefPassage R.Reg V L.K) (hPY : PY.PassLeft (R.regAlgebra laws))
    (hUY : PY.PassUnit (R.regAlgebra laws)) (hPV : PV.PassLeft (R.regAlgebra laws))
    {M0 : Matrix (R.Reg × V) (R.Reg × Y) L.K} (hM : RightLin (R.regAlgebra laws) PY PV M0) :
    RightLin (R.regAlgebra laws) PY PV
      (atUnit (R.regAlgebra laws) (Expr.resolve Pi (leftExtend (R.regAlgebra laws) M0))) := by
  intro z
  rw [R.atUnit_resolve_leftExtend laws]
  have hS : ∀ x, (leftMulR (R.regAlgebra laws) x ⊗ₖ (1 : Matrix V V L.K)) *
      passRightAct (R.regAlgebra laws) PV z = passRightAct (R.regAlgebra laws) PV z *
        (leftMulR (R.regAlgebra laws) x ⊗ₖ (1 : Matrix V V L.K)) :=
    fun x => leftMul_comm_rightAct _ (R.regAlgebra_assoc laws) PV hPV x z
  calc R.mulOut V * onSecond R.Reg M0 * R.hatOn (Pi * R.insertUnit) Y *
        passRightAct (R.regAlgebra laws) PY z
        = R.mulOut V * onSecond R.Reg (M0 * passRightAct (R.regAlgebra laws) PY z) *
            R.hatOn (Pi * R.insertUnit) Y := by
          rw [Matrix.mul_assoc, R.hatOn_rightAct_of laws _ hPi PY hPY hUY, ← Matrix.mul_assoc,
            Matrix.mul_assoc (R.mulOut V), onSecond_mul]
    _ = R.mulOut V * onSecond R.Reg (passRightAct (R.regAlgebra laws) PV z) * onSecond R.Reg M0 *
            R.hatOn (Pi * R.insertUnit) Y := by
          rw [hM z, ← onSecond_mul, ← Matrix.mul_assoc]
    _ = passRightAct (R.regAlgebra laws) PV z *
          (R.mulOut V * onSecond R.Reg M0 * R.hatOn (Pi * R.insertUnit) Y) := by
          rw [R.mulOut_comm laws hS]
          simp only [Matrix.mul_assoc]

/-- **Resolving the reference edge through a multiplicative unitary `B` keeps right-linearity** (Lemma 13.27: the
twisted resolution is a bimodule map). -/
theorem rightLin_resolveConj (laws : R.Laws) {B : Matrix R.Reg R.Reg L.K} (hBm : B * R.mul = R.mul * (B ⊗ₖ B))
    (hBu : B * R.adj B = 1) (g : R.Perms) (PY : RefPassage R.Reg Y L.K)
    (PV : RefPassage R.Reg V L.K) (hPY : PY.PassLeft (R.regAlgebra laws))
    (hUY : PY.PassUnit (R.regAlgebra laws)) (hPV : PV.PassLeft (R.regAlgebra laws))
    {M0 : Matrix (R.Reg × V) (R.Reg × Y) L.K} (hM : RightLin (R.regAlgebra laws) PY PV M0) :
    RightLin (R.regAlgebra laws) PY PV
      (atUnit (R.regAlgebra laws) (Expr.resolve (R.conjResolution B g) (leftExtend (R.regAlgebra laws) M0))) :=
  R.rightLin_resolve_of laws _ (R.conjResolutionUnit_rightMul laws hBm hBu g) PY PV hPY hUY hPV hM

/-- **The readers are right-linear** (Lemma 13.19, opened points: bimodule projections; the
datum's law `reader_right` for the right action `(m ⊗ I)(I ⊗ c^{-1})`). -/
theorem reader_rightLin (laws : R.Laws) (a : Fin R.letters) (i : Fin (R.readerCount a)) :
    RightLin (R.regAlgebra laws) (wordPassage (R.refPassage laws) [a])
      (wordPassage (R.refPassage laws) [a]) (R.wordReader a i) := by
  intro z
  have htext := rightAct_text (R.regAlgebra laws) (R.regAlgebra_assoc laws)
    (wordPassage (R.refPassage laws) [a]) (R.passLeft_wordPassage laws [a])
    (R.passUnit_wordPassage laws [a]) laws.mul_unit z
  have hcinv : ∀ s q (w : Unit) y (w' : Unit) t,
      (wordPassage (R.refPassage laws) [a]).cinv (s, (q, w)) ((y, w'), t) =
      R.adj (R.passage a) (s, q) (y, t) := by
    intro s q w y w' t
    cases w; cases w'
    change ((R.refPassage laws a).cable (RefPassage.trivial R.Reg L.K)).cinv (s, (q, ())) ((y, ()), t) = _
    rw [RefPassage.cable_cinv_apply]
    simp [RefPassage.trivial, refPassage]
  ext ⟨i', y', u'⟩ ⟨b, y, u⟩
  cases u'; cases u
  have hr := congrFun (congrFun (laws.reader_right a i) (i', y'))
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, wordReader,
    Matrix.submatrix_apply, Equiv.prodCongr_apply, Equiv.coe_refl, Prod.map, id,
    Equiv.prodPUnit_apply, Fintype.sum_unique]
  simp only [htext, hcinv]
  simp only [regAlgebra]
  have key : ∀ t, ∑ x, ∑ x₁, R.reader a i (i', y') (x, x₁) *
      ∑ s, R.mul x (b, s) * R.adj (R.passage a) (s, x₁) (y, t) =
      ∑ x, ∑ x₁, (∑ s, R.mul i' (x, s) * R.adj (R.passage a) (s, y') (x₁, t)) *
        R.reader a i (x, x₁) (b, y) := by
    intro t
    have h := hr ((b, y), t)
    have e := Matrix.mul_apply (M := R.rightAct a)
      (N := (R.reader a i ⊗ₖ (1 : Matrix R.Reg R.Reg L.K))) (i := (i', y')) (k := ((b, y), t))
    rw [Matrix.mul_apply] at h
    have h2 := h.trans e
    simp only [Fintype.sum_prod_type, RecordDatum.rightAct, Matrix.of_apply,
      Matrix.kroneckerMap_apply, Matrix.one_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h2
    exact h2
  -- multiply by `z t` and sum
  calc ∑ x, ∑ x₁, R.reader a i (i', y') (x, x₁) *
          ∑ s, R.mul x (b, s) * ∑ t, R.adj (R.passage a) (s, x₁) (y, t) * z t
        = ∑ t, (∑ x, ∑ x₁, R.reader a i (i', y') (x, x₁) *
            ∑ s, R.mul x (b, s) * R.adj (R.passage a) (s, x₁) (y, t)) * z t := by
          simp only [Finset.mul_sum, Finset.sum_mul]
          conv_rhs => rw [Finset.sum_comm]
          conv_rhs => enter [2, x]; rw [Finset.sum_comm]
          conv_rhs => enter [2, x, 2, x₁]; rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
            Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    _ = ∑ t, (∑ x, ∑ x₁, (∑ s, R.mul i' (x, s) * R.adj (R.passage a) (s, y') (x₁, t)) *
            R.reader a i (x, x₁) (b, y)) * z t := by simp only [key]
    _ = ∑ x, ∑ x₁, (∑ s, R.mul i' (x, s) * ∑ t, R.adj (R.passage a) (s, y') (x₁, t) * z t) *
          R.reader a i (x, x₁) (b, y) := by
          simp only [Finset.mul_sum, Finset.sum_mul]
          conv_lhs => rw [Finset.sum_comm]
          conv_lhs => enter [2, x]; rw [Finset.sum_comm]
          conv_lhs => enter [2, x, 2, x₁]; rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
            Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

omit [Fintype Y] [DecidableEq Y] [Fintype V] [DecidableEq V] in
/-- Reindexing the letters of an extension at the unit. -/
theorem leftExtend_submatrix (laws : R.Laws) {Y' V' : Type} (X : Matrix (R.Reg × V) (R.Reg × Y) L.K)
    (eV : V' ≃ V) (eY : Y' ≃ Y) :
    (leftExtend (R.regAlgebra laws) X).submatrix (Equiv.prodCongr (Equiv.refl _) eV)
        (Equiv.prodCongr (Equiv.refl _) eY) =
      leftExtend (R.regAlgebra laws) (X.submatrix (Equiv.prodCongr (Equiv.refl _) eV)
        (Equiv.prodCongr (Equiv.refl _) eY)) := by
  ext ⟨i, v⟩ ⟨⟨a, b⟩, y⟩
  rfl

/-- The right action of the passage through a concatenation is the reindexed right action of the
successive passage. -/
theorem passRightAct_append (laws : R.Laws) (u u' : List (Fin R.letters)) (z : R.Reg → L.K) :
    passRightAct (R.regAlgebra laws) (wordPassage (R.refPassage laws) (u ++ u')) z =
      (passRightAct (R.regAlgebra laws)
        ((wordPassage (R.refPassage laws) u).cable (wordPassage (R.refPassage laws) u')) z).submatrix
        (Equiv.prodCongr (Equiv.refl _) (appendEquiv R.letterDim u u'))
        (Equiv.prodCongr (Equiv.refl _) (appendEquiv R.letterDim u u')) :=
  passRightAct_reindex _ _ _ _ (Expr.wordPassage_append_c _ u u')
    (Expr.wordPassage_append_cinv _ u u') z

/-- The right action of the passage through a concatenation at a lift is the reindexed right action of the
successive passage, the second part at the lift after the first. -/
theorem passRightAct_appendAt (laws : R.Laws) {n : ℕ} {dim : Fin n → ℕ} {H : Type} [Group H] (σ : Fin n → H)
    (P : H → ∀ a, RefPassage R.Reg (Fin (dim a)) L.K) (u u' : List (Fin n)) (l l' : H)
    (hl : l' = wordPerm σ u * l) (z : R.Reg → L.K) :
    passRightAct (R.regAlgebra laws) (wordPassageAt σ P (u ++ u') l) z =
      (passRightAct (R.regAlgebra laws) ((wordPassageAt σ P u l).cable (wordPassageAt σ P u' l')) z).submatrix
        (Equiv.prodCongr (Equiv.refl _) (appendEquiv dim u u'))
        (Equiv.prodCongr (Equiv.refl _) (appendEquiv dim u u')) :=
  passRightAct_reindex _ _ _ _ (wordPassageAt_append_c σ P u u' l l' hl)
    (wordPassageAt_append_cinv σ P u u' l l' hl) z

/-- **Every term with lifts is right-linear at the unit** (Lemmas 13.19, 13.25, 13.27 and 15.24, in the labelled frame
of Lemma 13.25): through the passages of its input and output words at their lifts, when the passages of the letters
satisfy the product and unit laws at every lift, the resolution of every node is read through a multiplicative unitary,
and the readers are right-linear. -/
theorem liftTerm_rightLin (laws : R.Laws) {n : ℕ} {S : CouponSignature n} (dim : Fin n → ℕ) {H : Type} [Group H]
    (σ : Fin n → H) (P : H → ∀ a, RefPassage R.Reg (Fin (dim a)) L.K)
    (hPL : ∀ l a, (P l a).PassLeft (R.regAlgebra laws)) (hPU : ∀ l a, (P l a).PassUnit (R.regAlgebra laws))
    (mat : ∀ k, Matrix (WordIdx dim (S.output k)) (WordIdx dim (S.input k)) L.K)
    (B : H → Matrix R.Reg R.Reg L.K) (hBm : ∀ t, B t * R.mul = R.mul * (B t ⊗ₖ B t))
    (hBu : ∀ t, B t * R.adj (B t) = 1) (readers : Fin n → ℕ)
    (Θ : H → ∀ a, Fin (readers a) → Matrix (R.Reg × WordIdx dim [a]) (R.Reg × WordIdx dim [a]) L.K)
    (hΘ : ∀ l a i, RightLin (R.regAlgebra laws) (wordPassageAt σ P [a] l) (wordPassageAt σ P [a] l) (Θ l a i)) :
    ∀ (ρ : H) {u v : List (Fin n)} (e : Expr S u v) (ℓ : Expr.Labels R.Perms readers e),
      RightLin (R.regAlgebra laws) (wordPassageAt σ P u (leftLift σ u ρ)) (wordPassageAt σ P v (leftLift σ v ρ))
        (atUnit (R.regAlgebra laws) (Expr.liftTerm (R.regAlgebra laws) dim σ P mat
          (fun t g => R.conjResolution (B t) g) readers Θ ρ e ℓ))
  | _, _, _, .coupon _, g =>
      R.rightLin_resolveConj laws (hBm _) (hBu _) g _ _ (passLeft_wordPassageAt σ _ P hPL _ _)
        (passUnit_wordPassageAt σ _ P hPU _ _) (passLeft_wordPassageAt σ _ P hPL _ _) (rightLin_conjugate _ _ _ _)
  | _, _, _, .id _, g =>
      R.rightLin_resolveConj laws (hBm _) (hBu _) g _ _ (passLeft_wordPassageAt σ _ P hPL _ _)
        (passUnit_wordPassageAt σ _ P hPU _ _) (passLeft_wordPassageAt σ _ P hPL _ _) (rightLin_conjugate _ _ _ _)
  | ρ, _, _, .read a, ℓ =>
      R.rightLin_resolveConj laws (hBm _) (hBu _) ℓ.1 _ _ (passLeft_wordPassageAt σ _ P hPL _ _)
        (passUnit_wordPassageAt σ _ P hPU _ _) (passLeft_wordPassageAt σ _ P hPL _ _) (hΘ _ a ℓ.2)
  | ρ, _, _, .comp f g, ℓ => by
      change RightLin _ _ _ (atUnit _ (Expr.resolve (R.conjResolution (B _) ℓ.1) (compNode _ _ _)))
      rw [R.compNode_liftTerm_eq laws dim σ P mat B readers Θ ρ g ℓ.2.2 f ℓ.2.1]
      exact R.rightLin_resolveConj laws (hBm _) (hBu _) ℓ.1 _ _ (passLeft_wordPassageAt σ _ P hPL _ _)
        (passUnit_wordPassageAt σ _ P hPU _ _) (passLeft_wordPassageAt σ _ P hPL _ _)
        ((liftTerm_rightLin laws dim σ P hPL hPU mat B hBm hBu readers Θ hΘ ρ g ℓ.2.2).mul
          (liftTerm_rightLin laws dim σ P hPL hPU mat B hBm hBu readers Θ hΘ ρ f ℓ.2.1))
  | ρ, _, _, .tensor (u := u) (v := v) (u' := u') (v' := v') f g, ℓ => by
      change RightLin _ _ _ (atUnit _ (Expr.resolve (R.conjResolution (B _) ℓ.1)
        ((leftExtend _ (tensorConjAt _ _ _ _ _)).submatrix _ _)))
      rw [R.leftExtend_submatrix laws]
      refine R.rightLin_resolveConj laws (hBm _) (hBu _) ℓ.1 _ _ (passLeft_wordPassageAt σ _ P hPL _ _)
        (passUnit_wordPassageAt σ _ P hPU _ _) (passLeft_wordPassageAt σ _ P hPL _ _) ?_
      have hout := R.passRightAct_appendAt laws σ P v v' (leftLift σ (v ++ v') ρ) (leftLift σ v' ρ)
        (by rw [leftLift_append, wordPerm_mul_leftLift])
      have hin := R.passRightAct_appendAt laws σ P u u' (leftLift σ (u ++ u') ρ) (leftLift σ u' ρ)
        (wordPerm_mul_leftLift_append σ u u' ρ).symm
      have hf := liftTerm_rightLin laws dim σ P hPL hPU mat B hBm hBu readers Θ hΘ (leftLift σ v' ρ) f ℓ.2.1
      rw [← leftLift_append σ v v' ρ] at hf
      exact RightLin.reindex (appendEquiv dim u u') (appendEquiv dim v v') hin hout
        (rightLin_tensorConjAt _ (R.regAlgebra_assoc laws) _ _ _ _ _ (passLeft_wordPassageAt σ _ P hPL _ _)
          _ _ hf (liftTerm_rightLin laws dim σ P hPL hPU mat B hBm hBu readers Θ hΘ ρ g ℓ.2.2))

/-- **Every term of the record is right-linear at the unit** (for Theorem 15.20). -/
theorem term_rightLin (laws : R.Laws) {u v : List (Fin R.letters)} (e : Expr R.signature u v)
    (ℓ : Expr.Labels R.Perms R.readerCount e) :
    RightLin (R.regAlgebra laws) (wordPassage (R.refPassage laws) u)
      (wordPassage (R.refPassage laws) v)
      (atUnit (R.regAlgebra laws) (Expr.term (R.regAlgebra laws) R.letterDim (R.refPassage laws)
        R.signatureMat R.resolution R.readerCount R.wordReader e ℓ)) := by
  have h := R.liftTerm_rightLin laws R.letterDim (fun _ => (1 : Unit)) (fun _ => R.refPassage laws)
    (fun _ => R.passLeft_letter laws) (fun _ => R.passUnit_letter laws) R.signatureMat (fun _ => 1)
    (fun _ => by rw [Matrix.one_kronecker_one, Matrix.one_mul, Matrix.mul_one])
    (fun _ => by rw [R.adj_one_reg, Matrix.one_mul]) R.readerCount (fun _ => R.wordReader)
    (fun _ a i => by rw [wordPassageAt_const]; exact R.reader_rightLin laws a i) () e ℓ
  rw [wordPassageAt_const, wordPassageAt_const] at h
  rw [R.term_eq_liftTerm laws e ℓ]
  exact h

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
