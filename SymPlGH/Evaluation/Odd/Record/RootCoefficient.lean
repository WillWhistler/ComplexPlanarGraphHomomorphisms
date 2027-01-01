module

public import SymPlGH.Evaluation.Odd.Record.TermRight
public import SymPlGH.Evaluation.Odd.Record.Shape

/-!
# The coefficient of a shaped record at the root

Lemma 13.27 (at a branch `(π_g ⊗ π_h) δ π_k^*` vanishes unless `k = gh`, and
at the root `ε = π_1` and `σ = π_1^*`), Lemma 15.24 (`v^* u` is an element of
`e R`; the left action of the central element `c`; `F(z) = ζ_α(v^* u)`).

For a shaped record `t ; c` at labels with root label `1`, top label `g` of the tree state and top
label `g'` of the cap system, the composite of the two unit values `X = C_0 U_0` is a left
multiplication `L_γ` (right-linearity, `term_rightLin`) with `γ x = α_{g' g}(x) γ` (the top
resolutions twist the left action), and the root reading gives `F = [g' g = 1] ζ_α(γ)`, with `γ`
central when `g' g = 1`.

* `resolutionUnit_leftMul`: `Π̂_g L_x = (L_{α_g x} ⊗ I) Π̂_g`.
* `twistedLeft_resolve`: the value at the unit of a resolved left-linear map twists the left
  action by `α_g`.
* `TwistedBy`, `conjResolutionUnit_leftMul`, `twistedLeft_resolveConj`: a map twisted by a matrix `φ` on `R`; read
  through a multiplicative `B` on the second factor (the twisted resolution of Lemma 13.27, `B = A_t`),
  the resolution twists the left action by the stored list `α_g B`.
* `Expr.top`, `liftTerm_twistedBy`: the label at the root of a labelled expression; the value at the unit of every
  term with lifts is twisted by `α_g B_t`, `g` its top label and `t` the twist of its node (Lemma 13.27);
  `term_twistedLeft` is the case of the trivial lifts.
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

/-- **`α_g L_x = L_{α_g x} α_g`** (`α_g` is an algebra automorphism). -/
theorem slotAction_leftMul (laws : R.Laws) (g : R.Perms) (x : R.Reg → L.K) :
    R.slotAction g * leftMulR (R.regAlgebra laws) x =
      leftMulR (R.regAlgebra laws) (R.slotAction g *ᵥ x) * R.slotAction g :=
  R.leftMul_of_mul_eq laws (R.slotAction_mul_eq laws g) x

/-- Left multiplication in the regular algebra is the record's left multiplication. -/
theorem leftMulR_eq (laws : R.Laws) (x : R.Reg → L.K) :
    leftMulR (R.regAlgebra laws) x = R.leftMul x := rfl

/-- **`Π̂_g L_x = (L_{α_g x} ⊗ I) Π̂_g`**: the resolution at the unit twists the left action. -/
theorem resolutionUnit_leftMul (laws : R.Laws) (g : R.Perms) (x : R.Reg → L.K) :
    R.resolution g * R.insertUnit * leftMulR (R.regAlgebra laws) x =
      (leftMulR (R.regAlgebra laws) (R.slotAction g *ᵥ x) ⊗ₖ (1 : Matrix R.Reg R.Reg L.K)) *
        (R.resolution g * R.insertUnit) := by
  have hres : R.resolution g * R.insertUnit =
      ((1 : Matrix R.Reg R.Reg L.K) ⊗ₖ R.slotAction g⁻¹) * R.comul * R.slotAction g := by
    unfold resolution
    rw [Matrix.mul_assoc, R.pi_insertUnit laws, R.adj_pi, R.adj_slotAction laws]
  rw [hres, Matrix.mul_assoc, R.slotAction_leftMul laws, ← Matrix.mul_assoc, Matrix.mul_assoc _ R.comul,
    R.leftMulR_eq laws, R.comul_leftMul laws, leftE, ← Matrix.mul_assoc,
    ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one,
    show R.leftMul (R.slotAction g *ᵥ x) ⊗ₖ R.slotAction g⁻¹ =
      (R.leftMul (R.slotAction g *ᵥ x) ⊗ₖ (1 : Matrix R.Reg R.Reg L.K)) *
        ((1 : Matrix R.Reg R.Reg L.K) ⊗ₖ R.slotAction g⁻¹) by
      rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]]
  simp only [Matrix.mul_assoc]

/-- **`Π̂^B_g L_x = (L_{α_g B x} ⊗ I) Π̂^B_g`** for a multiplicative `B` (for Theorem 15.20): the resolution
read through `B` twists the left action by the stored list `α_g B`. -/
theorem conjResolutionUnit_leftMul (laws : R.Laws) {B : Matrix R.Reg R.Reg L.K}
    (hB : B * R.mul = R.mul * (B ⊗ₖ B)) (g : R.Perms) (x : R.Reg → L.K) :
    R.conjResolution B g * R.insertUnit * leftMulR (R.regAlgebra laws) x =
      (leftMulR (R.regAlgebra laws) ((R.slotAction g * B) *ᵥ x) ⊗ₖ (1 : Matrix R.Reg R.Reg L.K)) *
        (R.conjResolution B g * R.insertUnit) := by
  have hk : R.adj ((1 : Matrix R.Reg R.Reg L.K) ⊗ₖ B) *
      (leftMulR (R.regAlgebra laws) (R.slotAction g *ᵥ (B *ᵥ x)) ⊗ₖ (1 : Matrix R.Reg R.Reg L.K)) =
      (leftMulR (R.regAlgebra laws) (R.slotAction g *ᵥ (B *ᵥ x)) ⊗ₖ (1 : Matrix R.Reg R.Reg L.K)) *
        R.adj ((1 : Matrix R.Reg R.Reg L.K) ⊗ₖ B) := by
    rw [R.adj_one_kronecker, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul,
      Matrix.mul_one, Matrix.one_mul, Matrix.mul_one]
  rw [R.conjResolution_insertUnit, Matrix.mul_assoc _ B, R.leftMul_of_mul_eq laws hB, ← Matrix.mul_assoc _ _ B,
    Matrix.mul_assoc (R.adj _), R.resolutionUnit_leftMul laws g (B *ᵥ x), ← Matrix.mul_assoc (R.adj _), hk,
    Matrix.mulVec_mulVec]
  simp only [Matrix.mul_assoc]

variable {Y V : Type} [Fintype Y] [DecidableEq Y] [Fintype V] [DecidableEq V]

/-- `(H ⊗ I)(L_x ⊗ I) = (L_φ ⊗ I)(H ⊗ I)` when `H L_x = (L_φ ⊗ I) H`. -/
theorem hatOn_leftMul (H : Matrix (R.Reg × R.Reg) R.Reg L.K) (x φ : R.Reg → L.K)
    (laws : R.Laws)
    (hH : H * leftMulR (R.regAlgebra laws) x =
      (leftMulR (R.regAlgebra laws) φ ⊗ₖ (1 : Matrix R.Reg R.Reg L.K)) * H) :
    R.hatOn H Y * (leftMulR (R.regAlgebra laws) x ⊗ₖ (1 : Matrix Y Y L.K)) =
      (leftMulR (R.regAlgebra laws) φ ⊗ₖ (1 : Matrix (R.Reg × Y) (R.Reg × Y) L.K)) * R.hatOn H Y := by
  ext ⟨a, t, y'⟩ ⟨b, y⟩
  have h := congrFun (congrFun hH (a, t)) b
  rw [Matrix.mul_apply, kron_one_mul_apply''] at h
  rw [mul_kron_one_apply', kron_one_mul_apply'']
  simp only [hatOn, Matrix.of_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_irrel,
    Finset.sum_const_zero]
  by_cases hy : y' = y
  · simp only [hy, ite_true]; exact h
  · simp [hy]

/-- Left multiplication on the outer factor commutes with `I ⊗ N_0`. -/
theorem onSecond_leftMul {B C : Type} [Fintype B] [DecidableEq B] [Fintype C] [DecidableEq C]
    (N : Matrix (R.Reg × B) (R.Reg × C) L.K) (Lx : Matrix R.Reg R.Reg L.K) :
    onSecond R.Reg N * (Lx ⊗ₖ (1 : Matrix (R.Reg × C) (R.Reg × C) L.K)) =
      (Lx ⊗ₖ (1 : Matrix (R.Reg × B) (R.Reg × B) L.K)) * onSecond R.Reg N := by
  ext ⟨a, p⟩ ⟨a', q⟩
  rw [mul_kron_one_apply', kron_one_mul_apply'']
  simp only [onSecond, Matrix.of_apply, ite_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  ring

/-- Left multiplication commutes past the product into `F(V)`. -/
theorem mulOut_leftMul (laws : R.Laws) (x : R.Reg → L.K) :
    R.mulOut V * (leftMulR (R.regAlgebra laws) x ⊗ₖ (1 : Matrix (R.Reg × V) (R.Reg × V) L.K)) =
      (leftMulR (R.regAlgebra laws) x ⊗ₖ (1 : Matrix V V L.K)) * R.mulOut V := by
  ext ⟨i, v⟩ ⟨a, t, v'⟩
  rw [mul_kron_one_apply', kron_one_mul_apply'']
  simp only [mulOut, Matrix.of_apply, leftMulR, regAlgebra]
  by_cases hv : v = v'
  · subst hv
    simp only [ite_true, mul_one]
    calc ∑ a', R.mul i (a', t) * ∑ c, R.mul a' (c, a) * x c
          = ∑ j, (∑ c, R.mul i (c, j) * x c) * R.mul j (a, t) := R.assoc_weighted laws x i a t
      _ = _ := Finset.sum_congr rfl fun _ _ => by ring
  · simp [hv]

/-- **A map twisted by a matrix `φ` on `R`**: `U (L_x ⊗ I) = (L_{φ x} ⊗ I) U` on `F(Y) → F(V)`. -/
def TwistedBy (laws : R.Laws) (φ : Matrix R.Reg R.Reg L.K) (U : Matrix (R.Reg × V) (R.Reg × Y) L.K) : Prop :=
  ∀ x, U * (leftMulR (R.regAlgebra laws) x ⊗ₖ (1 : Matrix Y Y L.K)) =
    (leftMulR (R.regAlgebra laws) (φ *ᵥ x) ⊗ₖ (1 : Matrix V V L.K)) * U

/-- **Resolving the reference edge through a multiplicative `B` twists the left action by `α_g B`**: for a
left-linear `N`, `(Π^B_g N)(1 ⊗ ·)` is twisted by the stored list `α_g B` (Lemma 13.27). -/
theorem twistedLeft_resolveConj (laws : R.Laws) {B : Matrix R.Reg R.Reg L.K}
    (hB : B * R.mul = R.mul * (B ⊗ₖ B)) (g : R.Perms)
    {N : Matrix (R.Reg × V) ((R.Reg × R.Reg) × Y) L.K} (hN : R.LeftLinear N) :
    R.TwistedBy laws (R.slotAction g * B) (atUnit (R.regAlgebra laws) (Expr.resolve (R.conjResolution B g) N)) := by
  intro x
  rw [eq_leftExtend_atUnit laws hN, R.atUnit_resolve_leftExtend laws, Matrix.mul_assoc,
    R.hatOn_leftMul _ x _ laws (R.conjResolutionUnit_leftMul laws hB g x), ← Matrix.mul_assoc,
    Matrix.mul_assoc (R.mulOut V), R.onSecond_leftMul, ← Matrix.mul_assoc (R.mulOut V),
    R.mulOut_leftMul laws]
  simp only [Matrix.mul_assoc]

/-- **Resolving the reference edge by `Π_g` twists the left action by `α_g`**: for a left-linear
`N`, `(Π_g N)(1 ⊗ ·)` satisfies `X (L_x ⊗ I) = (L_{α_g x} ⊗ I) X`. -/
theorem twistedLeft_resolve (laws : R.Laws) (g : R.Perms)
    {N : Matrix (R.Reg × V) ((R.Reg × R.Reg) × Y) L.K} (hN : R.LeftLinear N) (x : R.Reg → L.K) :
    atUnit (R.regAlgebra laws) (Expr.resolve (R.resolution g) N) *
        (leftMulR (R.regAlgebra laws) x ⊗ₖ (1 : Matrix Y Y L.K)) =
      (leftMulR (R.regAlgebra laws) (R.slotAction g *ᵥ x) ⊗ₖ (1 : Matrix V V L.K)) *
        atUnit (R.regAlgebra laws) (Expr.resolve (R.resolution g) N) := by
  have h := R.twistedLeft_resolveConj laws (B := 1)
    (by rw [Matrix.one_kronecker_one, Matrix.one_mul, Matrix.mul_one]) g hN x
  rwa [R.conjResolution_one, Matrix.mul_one] at h

/-- The label on the reference edge at the top of an expression. -/
def topLabel : ∀ {u v : List (Fin R.letters)} (e : Expr R.signature u v),
    Expr.Labels R.Perms R.readerCount e → R.Perms
  | _, _, .coupon _, g => g
  | _, _, .id _, g => g
  | _, _, .read _, ℓ => ℓ.1
  | _, _, .comp _ _, ℓ => ℓ.1
  | _, _, .tensor _ _, ℓ => ℓ.1

end RecordDatum

/-- **The label at the root of a labelled expression**: the label on the reference edge of its top node. -/
def Expr.top {n : ℕ} {S : CouponSignature n} {G : Type} {readers : Fin n → ℕ} :
    ∀ {u v : List (Fin n)} (e : Expr S u v), Expr.Labels G readers e → G
  | _, _, .coupon _, g => g
  | _, _, .id _, g => g
  | _, _, .read _, ℓ => ℓ.1
  | _, _, .comp _ _, ℓ => ℓ.1
  | _, _, .tensor _ _, ℓ => ℓ.1

namespace RecordDatum

variable {L : ExactFieldPresentation} (R : RecordDatum L)
variable {Y V : Type} [Fintype Y] [DecidableEq Y] [Fintype V] [DecidableEq V]

/-- The top label of the datum's expressions is the label at the root. -/
theorem topLabel_eq_top {u v : List (Fin R.letters)} (e : Expr R.signature u v)
    (ℓ : Expr.Labels R.Perms R.readerCount e) : R.topLabel e ℓ = Expr.top e ℓ := by
  cases e <;> rfl

/-- **The value at the unit of every term with lifts is twisted by its stored list** (Lemma 13.27, in
global coordinates): by `α_g B_t`, `g` the label at its root and `t` the twist of its node, when the resolution of a
node of twist `t` is read through the multiplicative `B_t`. -/
theorem liftTerm_twistedBy (laws : R.Laws) {n : ℕ} {S : CouponSignature n} (dim : Fin n → ℕ) {H : Type} [Group H]
    (σ : Fin n → H) (P : H → ∀ a, RefPassage R.Reg (Fin (dim a)) L.K)
    (mat : ∀ k, Matrix (WordIdx dim (S.output k)) (WordIdx dim (S.input k)) L.K)
    (B : H → Matrix R.Reg R.Reg L.K) (hB : ∀ t, B t * R.mul = R.mul * (B t ⊗ₖ B t)) (readers : Fin n → ℕ)
    (Θ : H → ∀ a, Fin (readers a) → Matrix (R.Reg × WordIdx dim [a]) (R.Reg × WordIdx dim [a]) L.K) :
    ∀ (ρ : H) {u v : List (Fin n)} (e : Expr S u v) (ℓ : Expr.Labels R.Perms readers e),
      R.TwistedBy laws (R.slotAction (Expr.top e ℓ) * B (nodeTwist σ u v ρ))
        (atUnit (R.regAlgebra laws) (Expr.liftTerm (R.regAlgebra laws) dim σ P mat
          (fun t g => R.conjResolution (B t) g) readers Θ ρ e ℓ))
  | _, _, _, .coupon _, g => R.twistedLeft_resolveConj laws (hB _) g (leftLinear_leftExtend laws _)
  | _, _, _, .id _, g => R.twistedLeft_resolveConj laws (hB _) g (leftLinear_leftExtend laws _)
  | _, _, _, .read _, ℓ => R.twistedLeft_resolveConj laws (hB _) ℓ.1 (leftLinear_leftExtend laws _)
  | ρ, _, _, .comp _ g, ℓ => R.twistedLeft_resolveConj laws (hB _) ℓ.1
      (leftLinear_compNode laws (R.liftTerm_leftLinear laws dim σ P mat B readers Θ ρ g ℓ.2.2) _)
  | _, _, _, .tensor _ _, ℓ => R.twistedLeft_resolveConj laws (hB _) ℓ.1
      (leftLinear_submatrix laws (leftLinear_leftExtend laws _) _ _)

/-- **The value at the unit of a term twists the left action by its top label.** -/
theorem term_twistedLeft (laws : R.Laws) {u v : List (Fin R.letters)} (e : Expr R.signature u v)
    (ℓ : Expr.Labels R.Perms R.readerCount e) (x : R.Reg → L.K) :
    atUnit (R.regAlgebra laws) (Expr.term (R.regAlgebra laws) R.letterDim (R.refPassage laws)
        R.signatureMat R.resolution R.readerCount R.wordReader e ℓ) *
        (leftMulR (R.regAlgebra laws) x ⊗ₖ (1 : Matrix (WordIdx R.letterDim u) (WordIdx R.letterDim u) L.K)) =
      (leftMulR (R.regAlgebra laws) (R.slotAction (R.topLabel e ℓ) *ᵥ x) ⊗ₖ
        (1 : Matrix (WordIdx R.letterDim v) (WordIdx R.letterDim v) L.K)) *
      atUnit (R.regAlgebra laws) (Expr.term (R.regAlgebra laws) R.letterDim (R.refPassage laws)
        R.signatureMat R.resolution R.readerCount R.wordReader e ℓ) := by
  have h := R.liftTerm_twistedBy laws R.letterDim (fun _ => (1 : Unit)) (fun _ => R.refPassage laws)
    R.signatureMat (fun _ => 1) (fun _ => by rw [Matrix.one_kronecker_one, Matrix.one_mul, Matrix.mul_one])
    R.readerCount (fun _ => R.wordReader) () e ℓ x
  rw [Matrix.mul_one, ← R.topLabel_eq_top, ← R.term_eq_liftTerm laws e ℓ] at h
  exact h

/-- The right action on the empty word is right multiplication. -/
theorem passRightAct_trivial (laws : R.Laws) (z : R.Reg → L.K) (i a : R.Reg) (u u' : Unit) :
    passRightAct (R.regAlgebra laws) (RefPassage.trivial R.Reg L.K) z (i, u) (a, u') =
      rightMulR (R.regAlgebra laws) z i a := by
  rw [rightAct_apply]
  simp [RefPassage.trivial]

/-- The value at the unit of a closed composite, as a matrix on `R`. -/
def closedMatrix (X : Matrix (R.Reg × Unit) (R.Reg × Unit) L.K) : Matrix R.Reg R.Reg L.K :=
  Matrix.of fun i a => X (i, ()) (a, ())

/-- **A right-linear endomorphism of `R` is a left multiplication**: `X = L_γ` with `γ = X 1`. -/
theorem closed_eq_leftMul (laws : R.Laws) {X : Matrix (R.Reg × Unit) (R.Reg × Unit) L.K}
    (hX : RightLin (R.regAlgebra laws) (RefPassage.trivial R.Reg L.K) (RefPassage.trivial R.Reg L.K) X)
    (i b : R.Reg) :
    X (i, ()) (b, ()) = ∑ t, R.mul i (t, b) * ∑ u, R.unit u * X (t, ()) (u, ()) := by
  have h : ∀ u, R.unit u * (X * passRightAct (R.regAlgebra laws) (RefPassage.trivial R.Reg L.K)
      (Pi.single b 1)) (i, ()) (u, ()) = R.unit u * (passRightAct (R.regAlgebra laws)
      (RefPassage.trivial R.Reg L.K) (Pi.single b 1) * X) (i, ()) (u, ()) := by
    intro u; rw [hX]
  have hsum := Finset.sum_congr rfl fun u (_ : u ∈ Finset.univ) => h u
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_unique,
    R.passRightAct_trivial laws] at hsum
  simp only [rightMulR, regAlgebra, Matrix.of_apply, Pi.single_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at hsum
  have lhs : ∑ u, R.unit u * ∑ s, X (i, ()) (s, ()) * R.mul s (u, b) = X (i, ()) (b, ()) := by
    rw [sum_mul_sum_swap']
    calc ∑ s, ∑ u, R.unit u * (X (i, ()) (s, ()) * R.mul s (u, b))
          = ∑ s, X (i, ()) (s, ()) * ∑ u, R.unit u * R.mul s (u, b) := by
            refine Finset.sum_congr rfl fun _ _ => ?_
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
      _ = X (i, ()) (b, ()) := by
            simp only [laws.unit_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq',
              Finset.mem_univ, ite_true]
  calc X (i, ()) (b, ()) = ∑ u, R.unit u * ∑ s, X (i, ()) (s, ()) * R.mul s (u, b) := lhs.symm
    _ = ∑ u, R.unit u * ∑ t, R.mul i (t, b) * X (t, ()) (u, ()) := hsum
    _ = ∑ t, R.mul i (t, b) * ∑ u, R.unit u * X (t, ()) (u, ()) := by
          rw [sum_mul_sum_swap']
          refine Finset.sum_congr rfl fun _ _ => ?_
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring

/-- `m (I ⊗ R_γ) = R_γ m` (associativity). -/
theorem mul_one_kron_rightMul (laws : R.Laws) (γ : R.Reg → L.K) :
    R.mul * ((1 : Matrix R.Reg R.Reg L.K) ⊗ₖ rightMulR (R.regAlgebra laws) γ) =
      rightMulR (R.regAlgebra laws) γ * R.mul := by
  ext i ⟨a, b⟩
  rw [mul_one_kron_apply, Matrix.mul_apply]
  simp only [rightMulR, regAlgebra, Matrix.of_apply]
  calc ∑ s, R.mul i (a, s) * ∑ c, R.mul s (b, c) * γ c
        = ∑ c, (∑ s, R.mul i (a, s) * R.mul s (b, c)) * γ c := by
          rw [sum_mul_sum_swap']
          refine Finset.sum_congr rfl fun _ _ => ?_
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by ring
    _ = ∑ c, (∑ s, R.mul i (s, c) * R.mul s (a, b)) * γ c := by
          simp only [laws.mul_assoc]
    _ = ∑ s, (∑ c, R.mul i (s, c) * γ c) * R.mul s (a, b) := by
          simp only [Finset.sum_mul]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- **A twisted-central element**: if `γ x = α_g(x) γ` for all `x`, then `L_γ = R_γ α_g`. -/
theorem leftMul_eq_of_twisted (laws : R.Laws) (g : R.Perms) (γ : R.Reg → L.K)
    (hγ : ∀ x, R.prod γ x = R.prod (R.slotAction g *ᵥ x) γ) :
    leftMulR (R.regAlgebra laws) γ = rightMulR (R.regAlgebra laws) γ * R.slotAction g := by
  ext s b
  have h := congrFun (hγ (Pi.single b 1)) s
  simp only [prod, Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, Matrix.mulVec, dotProduct] at h
  simp only [leftMulR, rightMulR, regAlgebra, Matrix.of_apply, Matrix.mul_apply]
  rw [h]
  simp only [Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- The root reading of an extension at the unit, as a matrix product:
`m (I ⊗ X) m^* h`. -/
theorem rootValue_leftExtend (laws : R.Laws) (X : Matrix (R.Reg × Unit) (R.Reg × Unit) L.K) (i : R.Reg) :
    R.rootValue (leftExtend (R.regAlgebra laws) X) i =
      ((R.mul * ((1 : Matrix R.Reg R.Reg L.K) ⊗ₖ R.closedMatrix X) * R.comul) *ᵥ R.root) i := by
  rw [← Matrix.mulVec_mulVec]
  change ∑ q, leftExtend (R.regAlgebra laws) X (i, ()) (q, ()) * (R.comul *ᵥ R.root) q =
    ∑ q, (R.mul * ((1 : Matrix R.Reg R.Reg L.K) ⊗ₖ R.closedMatrix X)) i q * (R.comul *ᵥ R.root) q
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [mul_one_kron_apply]
  rfl

section Shaped

variable (laws : R.Laws) {w : List (Fin R.letters)} (t : Expr R.signature [] w)
  (c : Expr R.signature w []) (ℓt : Expr.Labels R.Perms R.readerCount t)
  (ℓc : Expr.Labels R.Perms R.readerCount c)

/-- The composite `C_0 U_0` of the unit values of a cap system and a tree state. -/
def shapedX : Matrix (R.Reg × Unit) (R.Reg × Unit) L.K :=
  atUnit (R.regAlgebra laws) (Expr.term (R.regAlgebra laws) R.letterDim (R.refPassage laws)
      R.signatureMat R.resolution R.readerCount R.wordReader c ℓc) *
    atUnit (R.regAlgebra laws) (Expr.term (R.regAlgebra laws) R.letterDim (R.refPassage laws)
      R.signatureMat R.resolution R.readerCount R.wordReader t ℓt)

/-- **The coefficient `γ = v^* u`** (for Theorem 15.20): the composite applied to the unit. -/
def shapedCoeff : R.Reg → L.K :=
  fun s => ∑ u, R.unit u * R.shapedX laws t c ℓt ℓc (s, ()) (u, ())

/-- **The composite is the left multiplication by the coefficient.** -/
theorem shapedX_apply (i b : R.Reg) :
    R.shapedX laws t c ℓt ℓc (i, ()) (b, ()) = ∑ s, R.mul i (s, b) * R.shapedCoeff laws t c ℓt ℓc s :=
  R.closed_eq_leftMul laws ((R.term_rightLin laws c ℓc).mul (R.term_rightLin laws t ℓt)) i b

/-- **The coefficient is twisted-central**: `γ x = α_{g' g}(x) γ`, `g` and `g'` the top labels of
the tree state and of the cap system. -/
theorem shapedCoeff_twisted (x : R.Reg → L.K) :
    R.prod (R.shapedCoeff laws t c ℓt ℓc) x =
      R.prod (R.slotAction (R.topLabel c ℓc * R.topLabel t ℓt) *ᵥ x) (R.shapedCoeff laws t c ℓt ℓc) := by
  set γ := R.shapedCoeff laws t c ℓt ℓc
  set X := R.shapedX laws t c ℓt ℓc
  have hX : X * (leftMulR (R.regAlgebra laws) x ⊗ₖ (1 : Matrix Unit Unit L.K)) =
      (leftMulR (R.regAlgebra laws) (R.slotAction (R.topLabel c ℓc * R.topLabel t ℓt) *ᵥ x) ⊗ₖ
        (1 : Matrix Unit Unit L.K)) * X := by
    simp only [X, shapedX]
    rw [Matrix.mul_assoc, R.term_twistedLeft laws t ℓt x, ← Matrix.mul_assoc,
      R.term_twistedLeft laws c ℓc, Matrix.mul_assoc, Matrix.mulVec_mulVec, ← laws.slotAction_mul]
  set φ := R.slotAction (R.topLabel c ℓc * R.topLabel t ℓt) *ᵥ x
  funext i
  have hu : ∀ u, ∑ s, X (i, ()) (s, ()) * leftMulR (R.regAlgebra laws) x s u =
      ∑ j, leftMulR (R.regAlgebra laws) φ i j * X (j, ()) (u, ()) := by
    intro u
    have h := congrFun (congrFun hX (i, ())) (u, ())
    rw [mul_kron_one_apply', kron_one_mul_apply''] at h
    exact h
  have hunit : ∀ s, ∑ u, R.unit u * leftMulR (R.regAlgebra laws) x s u = x s := by
    intro s
    simp only [leftMulR, regAlgebra, Matrix.of_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    calc ∑ a, ∑ u, R.unit u * (R.mul s (a, u) * x a)
          = ∑ a, (∑ u, R.unit u * R.mul s (a, u)) * x a := by
            refine Finset.sum_congr rfl fun _ _ => ?_
            rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by ring
      _ = x s := by
            simp only [laws.mul_unit, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq',
              Finset.mem_univ, ite_true]
  calc R.prod γ x i = ∑ s, X (i, ()) (s, ()) * x s := by
        simp only [prod]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [show X (i, ()) (s, ()) = _ from R.shapedX_apply laws t c ℓt ℓc i s, Finset.sum_mul]
    _ = ∑ u, R.unit u * ∑ s, X (i, ()) (s, ()) * leftMulR (R.regAlgebra laws) x s u := by
        rw [sum_mul_sum_swap']
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [← hunit s, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => by ring
    _ = ∑ u, R.unit u * ∑ j, leftMulR (R.regAlgebra laws) φ i j * X (j, ()) (u, ()) := by
        simp only [hu]
    _ = ∑ j, leftMulR (R.regAlgebra laws) φ i j * γ j := by
        rw [sum_mul_sum_swap']
        refine Finset.sum_congr rfl fun _ _ => ?_
        simp only [γ, X, shapedCoeff, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => by ring
    _ = R.prod φ γ i := by
        simp only [prod, leftMulR, regAlgebra, Matrix.of_apply, Finset.sum_mul]
        rw [Finset.sum_comm]

/-- The composite as a matrix on `R` is `L_γ`. -/
theorem closedMatrix_shapedX :
    R.closedMatrix (R.shapedX laws t c ℓt ℓc) = leftMulR (R.regAlgebra laws) (R.shapedCoeff laws t c ℓt ℓc) := by
  ext i b
  simp only [closedMatrix, Matrix.of_apply, R.shapedX_apply laws, leftMulR, regAlgebra]

/-- **The root reading of a shaped record** (Lemmas 13.27 and 15.24, at the root): it vanishes
unless `g' g = 1`, and is then `h γ`. -/
theorem rootValue_shaped (i : R.Reg) :
    R.rootValue (leftExtend (R.regAlgebra laws) (R.shapedX laws t c ℓt ℓc)) i =
      if R.topLabel c ℓc * R.topLabel t ℓt = 1 then R.prod R.root (R.shapedCoeff laws t c ℓt ℓc) i
      else 0 := by
  set g := R.topLabel c ℓc * R.topLabel t ℓt
  set γ := R.shapedCoeff laws t c ℓt ℓc
  have hL := R.leftMul_eq_of_twisted laws g γ (R.shapedCoeff_twisted laws t c ℓt ℓc)
  have hmat : R.mul * ((1 : Matrix R.Reg R.Reg L.K) ⊗ₖ R.closedMatrix (R.shapedX laws t c ℓt ℓc)) *
      R.comul = rightMulR (R.regAlgebra laws) γ * (R.pi g * R.comul) := by
    rw [R.closedMatrix_shapedX laws, hL,
      show (1 : Matrix R.Reg R.Reg L.K) ⊗ₖ (rightMulR (R.regAlgebra laws) γ * R.slotAction g) =
        ((1 : Matrix R.Reg R.Reg L.K) ⊗ₖ rightMulR (R.regAlgebra laws) γ) *
          ((1 : Matrix R.Reg R.Reg L.K) ⊗ₖ R.slotAction g) by
        rw [← Matrix.mul_kronecker_mul, Matrix.one_mul],
      ← Matrix.mul_assoc, R.mul_one_kron_rightMul laws, Matrix.mul_assoc _ R.mul, ← R.pi_eq]
    simp only [Matrix.mul_assoc]
  rw [R.rootValue_leftExtend laws, hmat, R.pi_mul_comul laws]
  split_ifs with hg
  · simp only [Matrix.mul_one, Matrix.mulVec, dotProduct, prod, rightMulR, regAlgebra,
      Matrix.of_apply, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  · simp

/-- **The record of a shaped expression is the reading of the coefficient** (Theorem 15.20:
`F(z) = ζ_α(v^* u)`): at labels `(k, ℓ_t, ℓ_c)` it is `ζ_α(γ)` when `k = 1` and `g' g = 1`, where
`γ = C_0 U_0 (1)` is central, and `0` otherwise. -/
theorem recordOf_shaped (k : R.Perms) :
    R.recordOf laws (Expr.comp t c) (k, ℓt, ℓc) =
      if k = 1 ∧ R.topLabel c ℓc * R.topLabel t ℓt = 1 then
        ∑ i, R.reading i * R.shapedCoeff laws t c ℓt ℓc i
      else 0 := by
  rw [R.recordOf_comp laws, compNode_term_eq laws]
  change (if k = 1 then ∑ i, R.reading i * R.rootValue (leftExtend (R.regAlgebra laws)
    (R.shapedX laws t c ℓt ℓc)) i else 0) = _
  simp only [R.rootValue_shaped laws]
  by_cases hk : k = 1
  · by_cases hg : R.topLabel c ℓc * R.topLabel t ℓt = 1
    · simp only [hk, hg, and_self, ite_true]
      have hcent : R.IsCentral (R.shapedCoeff laws t c ℓt ℓc) := by
        have hL := R.leftMul_eq_of_twisted laws _ _ (R.shapedCoeff_twisted laws t c ℓt ℓc)
        rw [hg, laws.slotAction_one, Matrix.mul_one] at hL
        exact hL
      have h := laws.reading_mul R.root (R.shapedCoeff laws t c ℓt ℓc) laws.root_central hcent
      rw [laws.reading_root, one_mul] at h
      exact h
    · simp [hk, hg]
  · simp [hk]

end Shaped

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
