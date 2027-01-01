module

public import SymPlGH.Even.Direct.TransportOwnSquare

/-!
# The reader square of the travelling letter of a transport, cabled through both rails

Lemma 14.24 (for the travelling argument of a transport, its reader square is cabled through both
physical rails. At its reader leg this gives the restricted code cable on the bounded current; the
restricted code cable is
`h_P^M = Cab(c_(P,S), c_(P,S))|_(PM)`: if `c(e_i ⊗ y) = Σ_k C_(ki) y ⊗ e_k`, its `(j, i)` block on `Z ∈ End(S)` is
`Σ_k C_(ki) Z C_(kj)`; Lemma 14.13: the letter transport is the cable of the
letter through `End(A_s)` in the coordinates of the two currents).

Let `H_(im)` be the blocks of the passage of the strand `A_s` through a letter (output colour `i`, input colour `m`),
`θ` a reader of the letter by a code with points `x`, and `c` the passage of the code through the strand, numbered:
`c f l y x` from the code point `y` and the strand colour `x` to the strand colour `f` and the code point `l`. The
**reader square at the gate** is `H_(im) θ_(x') = Σ_(x, m') conj(c m x' x m') θ_x H_(im')` (`GateReaderSquare`).

The cable of the letter through `End(A_s)` at a current `X` is `Σ_(a', b'') X(a', b'') H_(b'' v) H_(a' u)` at the pair
of colours `w = (u, v)` (`TransportLabel.letterCable`, `cableBlock`). **Cabling the reader square through both rails**
(`cab_readerSquare`): two moves of the reader through the two blocks give
`cab X w θ_(x') = Σ_(x, w₁) K(x, w₁; x', w) θ_x cab X w₁`, `K = Σ_(x₁) conj(c u x' x₁ u₁) conj(c v x₁ x v₁)`.
**The transport** (`transportBlock_readerSquare`): in the coordinates `Mc`, `Nc` of the currents `M`, `N`, when the
cable of `y ⊗ M` lies in `N ⊗ y` (the range of the transport, Lemma 14.13), the transport `β` carries the reader:
`β_(n') θ_(x') = Σ_(x, n₀) conj(P(x, x')(n₀, n')) θ_x β_(n₀)`, with `P` the cable of `c` through `End(A_s)` in the
coordinates of `N`, `P(x, x')(n₀, n') = Σ conj(Nc n₀ (u, v)) c u l x' u' Nc n' (u', v') c v' l x v` (the restricted
code cable of the passage of the code through the current), when the passage of the code reflects its four ports
(`c f l y x = c x y l f`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Record.Direct

open scoped Matrix BigOperators

/-- Moving the innermost of three sums outermost. -/
theorem sum_comm3_out {A B C M : Type} [Fintype A] [Fintype B] [Fintype C] [AddCommMonoid M]
    (f : A → B → C → M) : ∑ a, ∑ b, ∑ c, f a b c = ∑ c, ∑ a, ∑ b, f a b c := by
  rw [Finset.sum_congr rfl fun a _ => Finset.sum_comm]
  exact Finset.sum_comm

section Cable

variable {q d p : ℕ} {Pt : Type} [Fintype Pt] (e : Pt ≃ Fin p) (h : ℕ → ℕ → ℕ → ℕ → ℂ)
  (θ : Pt → Matrix (Fin d) (Fin d) ℂ) (c : ℕ → ℕ → ℕ → ℕ → ℂ)

/-- The block `H_(im)` of the passage of the strand through the letter, as a matrix. -/
def strandBlock (i m : ℕ) : Matrix (Fin d) (Fin d) ℂ := Matrix.of fun a' a => h i m a' a

/-- **The reader square at the gate, in matrix form**: `H_(im) θ_(x') = Σ_(x, m') conj(c m x' x m') θ_x H_(im')`. -/
def GateReaderSquare : Prop :=
  ∀ (x' : Pt) (m i : Fin q), strandBlock (d := d) h i m * θ x' =
    ∑ x, ∑ m' : Fin q, star (c m (e x') (e x) m') • (θ x * strandBlock h i m')

/-- The cable of the letter through `End(A)` at a current `X`, as a matrix on the letter (Section 14). -/
def cableBlock (X : ℕ → ℕ → ℂ) (w : Fin q × Fin q) : Matrix (Fin d) (Fin d) ℂ :=
  Matrix.of fun j b => TransportLabel.letterCable q d h b X w.1 w.2 j

/-- The cable block as a sum of products of strand blocks. -/
theorem cableBlock_eq (X : ℕ → ℕ → ℂ) (w : Fin q × Fin q) :
    cableBlock (d := d) h X w =
      ∑ a₁ : Fin q, ∑ b₁ : Fin q, X a₁ b₁ • (strandBlock h b₁ w.2 * strandBlock h a₁ w.1) := by
  ext j b
  simp only [cableBlock, TransportLabel.letterCable, strandBlock, Matrix.of_apply, Matrix.sum_apply,
    Matrix.smul_apply, Matrix.mul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_comm _ _

/-- The coefficient of the two moves of the reader through the two rails. -/
def twoRailCoeff (x : Pt) (w₁ : Fin q × Fin q) (x' : Pt) (w : Fin q × Fin q) : ℂ :=
  ∑ x₁, star (c w.1 (e x') (e x₁) w₁.1) * star (c w.2 (e x₁) (e x) w₁.2)

variable {e h θ c}

/-- **Two moves of the reader through two blocks** (Lemma 14.24): the reader passes the block of the first rail and
then that of the second. -/
theorem two_moves (G : GateReaderSquare (q := q) e h θ c) (a₁ b₁ : Fin q) (x' : Pt) (w : Fin q × Fin q) :
    strandBlock h b₁ w.2 * (strandBlock h a₁ w.1 * θ x') =
      ∑ x, ∑ w₁ : Fin q × Fin q, twoRailCoeff e c x w₁ x' w •
        (θ x * (strandBlock h b₁ w₁.2 * strandBlock h a₁ w₁.1)) := by
  rw [G x' w.1 a₁, Matrix.mul_sum]
  have step : ∀ x₁, strandBlock h b₁ w.2 * ∑ u₁ : Fin q, star (c w.1 (e x') (e x₁) u₁) •
      (θ x₁ * strandBlock h a₁ u₁) =
      ∑ u₁ : Fin q, ∑ x, ∑ v₁ : Fin q, (star (c w.1 (e x') (e x₁) u₁) * star (c w.2 (e x₁) (e x) v₁)) •
        (θ x * (strandBlock h b₁ v₁ * strandBlock h a₁ u₁)) := by
    intro x₁
    rw [Matrix.mul_sum]
    refine Finset.sum_congr rfl fun u₁ _ => ?_
    rw [Matrix.mul_smul, ← Matrix.mul_assoc, G x₁ w.2 b₁, Matrix.sum_mul, Finset.smul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Matrix.sum_mul, Finset.smul_sum]
    refine Finset.sum_congr rfl fun v₁ _ => ?_
    rw [Matrix.smul_mul, smul_smul, Matrix.mul_assoc]
  simp only [step]
  rw [sum_comm3_out]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun u₁ _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v₁ _ => ?_
  simp only [twoRailCoeff, Finset.sum_smul]

/-- **Cabling the reader square through both rails** (Lemmas 14.13 and 14.24): the cable of the letter at a current
carries the reader, with the coefficient of the two moves. -/
theorem cab_readerSquare (G : GateReaderSquare (q := q) e h θ c) (X : ℕ → ℕ → ℂ) (x' : Pt) (w : Fin q × Fin q) :
    cableBlock (d := d) h X w * θ x' =
      ∑ x, ∑ w₁ : Fin q × Fin q, twoRailCoeff e c x w₁ x' w • (θ x * cableBlock h X w₁) := by
  rw [cableBlock_eq, Matrix.sum_mul]
  have inner : ∀ a₁ : Fin q, (∑ b₁ : Fin q, X a₁ b₁ • (strandBlock h b₁ w.2 * strandBlock h a₁ w.1)) * θ x' =
      ∑ b₁ : Fin q, ∑ x, ∑ w₁ : Fin q × Fin q, (X a₁ b₁ * twoRailCoeff e c x w₁ x' w) •
        (θ x * (strandBlock h b₁ w₁.2 * strandBlock h a₁ w₁.1)) := by
    intro a₁
    rw [Matrix.sum_mul]
    refine Finset.sum_congr rfl fun b₁ _ => ?_
    rw [Matrix.smul_mul, Matrix.mul_assoc, two_moves G a₁ b₁ x' w, Finset.smul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun w₁ _ => smul_smul _ _ _
  simp only [inner]
  rw [sum_comm3_out]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [sum_comm3_out]
  refine Finset.sum_congr rfl fun w₁ _ => ?_
  rw [cableBlock_eq, Matrix.mul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun a₁ _ => ?_
  rw [Matrix.mul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun b₁ _ => ?_
  rw [Matrix.mul_smul, smul_smul, mul_comm (twoRailCoeff e c x w₁ x' w)]


variable (h) in
/-- The transport as a matrix on the letter, at the coordinate `n` of the output current and `a` of the input
(Section 14). -/
def transportBlock (Mc Nc : ℕ → ℕ → ℕ → ℂ) (n a : ℕ) : Matrix (Fin d) (Fin d) ℂ :=
  Matrix.of fun j b => TransportLabel.letterTransport q d h Mc Nc n j b a

variable (e c) in
/-- **The passage of the code through the current, in the form**: the cable of the passage of the code through
`End(A_s)`, `Σ_k C_(ki) Z C_(kj)`, in the coordinates `Nc` of the current. -/
def codeCable (Nc : ℕ → ℕ → ℕ → ℂ) (x x' : Pt) (n₀ n' : ℕ) : ℂ :=
  ∑ u : Fin q, ∑ v : Fin q, star (Nc n₀ u v) *
    ∑ l : Fin p, ∑ u' : Fin q, ∑ v' : Fin q, c u l (e x') u' * Nc n' u' v' * c v' l (e x) v

/-- The transport block as a sum of cable blocks. -/
theorem transportBlock_eq (Mc Nc : ℕ → ℕ → ℕ → ℂ) (n a : ℕ) :
    transportBlock (q := q) (d := d) h Mc Nc n a =
      ∑ w : Fin q × Fin q, star (Nc n w.1 w.2) • cableBlock h (Mc a) w := by
  ext j b
  simp only [transportBlock, TransportLabel.letterTransport, cableBlock, Matrix.of_apply, Matrix.sum_apply,
    Matrix.smul_apply, smul_eq_mul, Fintype.sum_prod_type]

/-- **The coefficient of the cabled reader in the coordinates of the currents is the conjugate passage of the code
through the current** (the restricted code cable, with the reflection of the four ports of the code passage). -/
theorem codeCable_star (reflect : ∀ (f x : Fin q) (l y : Fin p), c f l y x = c x y l f) (Nc : ℕ → ℕ → ℕ → ℂ)
    (x x' : Pt) (n₀ n' : ℕ) :
    star (codeCable (q := q) e c Nc x x' n₀ n') =
      ∑ w : Fin q × Fin q, ∑ w₁ : Fin q × Fin q,
        star (Nc n' w.1 w.2) * twoRailCoeff e c x w₁ x' w * Nc n₀ w₁.1 w₁.2 := by
  have step1 : star (codeCable (q := q) e c Nc x x' n₀ n') =
      ∑ u : Fin q, ∑ v : Fin q, ∑ x₁ : Pt, ∑ u' : Fin q, ∑ v' : Fin q,
        star (Nc n' u' v') * star (c u' (e x') (e x₁) u) * star (c v' (e x₁) (e x) v) * Nc n₀ u v := by
    simp only [codeCable, star_sum, star_mul', star_star, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    refine (Fintype.sum_equiv e _ _ fun x₁ => ?_).symm
    refine Finset.sum_congr rfl fun u' _ => Finset.sum_congr rfl fun v' _ => ?_
    rw [reflect u u' (e x₁) (e x')]
    ring
  rw [step1]
  simp only [Fintype.sum_prod_type, twoRailCoeff, Finset.mul_sum, Finset.sum_mul]
  have reorder : ∀ F : Fin q → Fin q → Pt → Fin q → Fin q → ℂ,
      ∑ u : Fin q, ∑ v : Fin q, ∑ x₁ : Pt, ∑ u' : Fin q, ∑ v' : Fin q, F u v x₁ u' v' =
        ∑ u' : Fin q, ∑ v' : Fin q, ∑ u : Fin q, ∑ v : Fin q, ∑ x₁ : Pt, F u v x₁ u' v' := by
    intro F
    have inner : ∀ u v : Fin q, ∑ x₁ : Pt, ∑ u' : Fin q, ∑ v' : Fin q, F u v x₁ u' v' =
        ∑ u' : Fin q, ∑ v' : Fin q, ∑ x₁ : Pt, F u v x₁ u' v' := by
      intro u v
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun u' _ => Finset.sum_comm
    simp only [inner]
    rw [sum_comm3_out]
    refine Finset.sum_congr rfl fun u' _ => ?_
    rw [sum_comm3_out]
  rw [reorder]
  refine Finset.sum_congr rfl fun u' _ => Finset.sum_congr rfl fun v' _ => Finset.sum_congr rfl fun u _ =>
    Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun x₁ _ => ?_
  ring

/-- **The transport carries the reader of the travelling letter** (Lemma 14.24: for the travelling argument of a
transport, its reader square is cabled through both physical rails. At its reader leg this gives the
restricted code cable on the
bounded current): when the cable of `y ⊗ M` lies in `N ⊗ y` (the range of the transport, Lemma 14.13),
`β_(n') θ_(x') = Σ_(x, n₀) conj(P(x, x')(n₀, n')) θ_x β_(n₀)`, `P` the passage of the code through `N`. -/
theorem transportBlock_readerSquare (G : GateReaderSquare (q := q) e h θ c)
    (reflect : ∀ (f x : Fin q) (l y : Fin p), c f l y x = c x y l f) {dM dN : ℕ} (Mc Nc : ℕ → ℕ → ℕ → ℂ)
    (rangeFwd : ∀ (b : Fin d) (a : Fin dM) (u v : Fin q) (j : Fin d),
      ∑ n : Fin dN, Nc n u v * TransportLabel.letterTransport q d h Mc Nc n j b a =
        TransportLabel.letterCable q d h b (Mc a) u v j)
    (x' : Pt) (n' : ℕ) (a : Fin dM) :
    transportBlock (q := q) (d := d) h Mc Nc n' a * θ x' =
      ∑ x, ∑ n₀ : Fin dN,
        star (codeCable (q := q) e c Nc x x' n₀ n') • (θ x * transportBlock (q := q) h Mc Nc n₀ a) := by
  have rangeM : ∀ w : Fin q × Fin q,
      cableBlock (d := d) h (Mc a) w = ∑ n : Fin dN, Nc n w.1 w.2 • transportBlock (q := q) h Mc Nc n a := by
    intro w
    ext j b
    simp only [cableBlock, transportBlock, Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    exact (rangeFwd b a w.1 w.2 j).symm
  have each : ∀ w : Fin q × Fin q, (star (Nc n' w.1 w.2) • cableBlock (d := d) h (Mc a) w) * θ x' =
      ∑ x, ∑ n₀ : Fin dN, (∑ w₁ : Fin q × Fin q, star (Nc n' w.1 w.2) * twoRailCoeff e c x w₁ x' w * Nc n₀ w₁.1 w₁.2) •
        (θ x * transportBlock (q := q) h Mc Nc n₀ a) := by
    intro w
    rw [Matrix.smul_mul, cab_readerSquare G, Finset.smul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [rangeM, Matrix.mul_sum, Finset.smul_sum, Matrix.mul_smul, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun n₀ _ => ?_
    rw [Finset.sum_smul]
    refine Finset.sum_congr rfl fun w₁ _ => ?_
    rw [mul_assoc]
  rw [transportBlock_eq, Matrix.sum_mul]
  simp only [each]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun n₀ _ => ?_
  rw [← Finset.sum_smul, codeCable_star reflect]

end Cable

end SymPlGH.Record.Direct
