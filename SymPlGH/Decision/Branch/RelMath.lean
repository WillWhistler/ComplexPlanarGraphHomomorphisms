module

public import SymPlGH.Decision.Branch.Tests
public import SymPlGH.Problem.Projecting.ProjectingSpiderUnitary

/-!
# The identities checked by the reduction of Lemma 45.1

Lemma 45.1(c) and Theorem 16.8: every vertex of this triangle is even; the
`U_a` are unitary and `∑_a U_a = √q I`; with these columns in `V`, the unit
is `1 = ∑_α V_α`, and `m(c;a,b) = ∑_α V(c,α) conj(V(a,α)V(b,α))`, `Λ = √q V̄`;
after the order test the sorted matrix is `B(x,α) = β_x² Λ(i(x),α)`.

The decision reads a proposed sorted matrix through the row-indexed array
`g x α = ν B(x,α) / M(x,x)`. The facts checked on the numbers (`RelFacts`)
are written with the ordinary entries `M` only, without the lift; at any
ordinary lift with core diagonal one they give (`RelFacts.classes`):

* the number of columns is the order (the Gram identities `g g* = [i x = i x']`
  and `n g* g = q·1` make `g* g` idempotent and scalar);
* the class matrix `G a α = g x_a α` is unitary with column sums one and
  satisfies the triangle law of the core
  (`M(x,y) M(x,z) conj M(y,z) = s |s|² β_x² · H(c,a) H(c,b) conj H(a,b)` and
  `M(x,x) = s β_x²`);
* the sorted matrix `M(x,x) g(x,α) / ν = (s/ν) β_x² G(i x, α)` has a periodic
  lift (`RelFacts.sortedLift`), its core `G / g₀` having torsion entries by
  the order test and being complex Hadamard since `|G| = |g₀|` and `n|g₀|² = 1`.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Decision.Branch

open SymPlGH.Assembly SymPlGH.ProjectingSpider
open scoped BigOperators Matrix ComplexConjugate Classical

variable {q : ℕ} {D : Fin q → Fin q → ℂ}

/-- **The identities of the reduction**, at the ordinary entries `D` and a
row-indexed array `g` with `n` columns. -/
structure RelFacts (D : Fin q → Fin q → ℂ) (cls : Fin q → Fin q → Prop) (n : ℕ)
    (g : Fin q → Fin n → ℂ) (N : ℕ) : Prop where
  const : ∀ x x', cls x x' → ∀ α, g x α = g x' α
  rows : ∀ x x', (∑ α, g x α * conj (g x' α)) = if cls x x' then 1 else 0
  cols : ∀ α β, (n : ℂ) * (∑ x, conj (g x α) * g x β) = if α = β then (q : ℂ) else 0
  sums : ∀ α, (n : ℂ) * (∑ x, g x α) = q
  tri : ∀ x y z, D x y * D x z * conj (D y z) =
    (n : ℂ) * (D x x * conj (D x x) * D x x) * ∑ α, conj (g x α) * g y α * g z α
  pos : 0 < N
  tors : ∀ (x : Fin q) (α : Fin n) (x₀ : Fin q) (α₀ : Fin n), g x α ^ N = g x₀ α₀ ^ N

variable (L : OrdinaryLift D)

/-- Every entry of an ordinary edge with a periodic lift is the scale times the two row phases
    times the core entry of the two classes. -/
theorem ord_entry (x y : Fin q) :
    D x y = L.scale * L.rowPhase x * L.rowPhase y * L.core (L.rowClass x) (L.rowClass y) := by
  have h := L.entry x y
  rw [← L.class_eq, ← L.phase_eq] at h
  exact h

/-- Every row phase of the lift has absolute value one. -/
theorem phase_star (x : Fin q) : conj (L.rowPhase x) * L.rowPhase x = 1 := by
  obtain ⟨n, hn, h⟩ := L.rowPhase_torsion x
  exact star_mul_self_of_torsion hn h

/-- A colour of each class. -/
def rep (a : Fin L.order) : Fin q := (exists_row L.toPeriodicLift a).choose

/-- The chosen representative of a class lies in that class. -/
theorem rep_spec (a : Fin L.order) : L.rowClass (rep L a) = a :=
  (exists_row L.toPeriodicLift a).choose_spec

/-- The number of rows is the class size times the order of the lift. -/
theorem card_eq : (q : ℂ) = L.rowSize * L.order := by
  have h := L.toPeriodicLift.sum_rowClass (M := ℂ) fun _ => 1
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at h
  exact h

section General

variable {L} {n : ℕ} {g : Fin q → Fin n → ℂ} {N : ℕ}
  (R : RelFacts D (fun x x' => L.rowClass x = L.rowClass x') n g N)
include R

/-- The class matrix. -/
def classG (a : Fin L.order) (α : Fin n) : ℂ := g (rep L a) α

omit R in
/-- Under the reduction facts the function `g` at a row is its class function at the class of that
    row. -/
theorem g_eq_classG (R : RelFacts D (fun x x' => L.rowClass x = L.rowClass x') n g N)
    (x : Fin q) (α : Fin n) : g x α = classG (L := L) (g := g) (L.rowClass x) α :=
  R.const x _ (rep_spec L _).symm α

/-- The class functions satisfy the row orthogonality relations. -/
theorem classG_rows (a a' : Fin L.order) :
    (∑ α, classG (L := L) (g := g) a α * conj (classG (L := L) (g := g) a' α)) =
      if a = a' then 1 else 0 := by
  have := R.rows (rep L a) (rep L a')
  rw [rep_spec, rep_spec] at this
  refine (Eq.trans ?_ this).trans ?_
  · rfl
  · split_ifs <;> rfl

omit R in
/-- Summing a function of the class over all rows is the class size times the sum over the classes. -/
theorem sum_classes (f : Fin L.order → ℂ) :
    ∑ x, f (L.rowClass x) = (L.rowSize : ℂ) * ∑ a, f a := by
  rw [L.toPeriodicLift.sum_rowClass, nsmul_eq_mul]

/-- The class functions satisfy the column orthogonality relations. -/
theorem classG_cols (α β : Fin n) :
    (n : ℂ) * (∑ a, conj (classG (L := L) (g := g) a α) * classG (L := L) (g := g) a β) =
      if α = β then (L.order : ℂ) else 0 := by
  have h := R.cols α β
  have hs : (∑ x, conj (g x α) * g x β) =
      L.rowSize * ∑ a, conj (classG (L := L) (g := g) a α) * classG (L := L) (g := g) a β := by
    rw [← sum_classes (fun a => conj (classG (L := L) (g := g) a α) * classG (L := L) (g := g) a β)]
    simp only [← g_eq_classG R]
  rw [hs, card_eq L] at h
  have hr : (L.rowSize : ℂ) ≠ 0 := by exact_mod_cast L.rowSize_pos.ne'
  apply mul_left_cancel₀ hr
  rw [show (L.rowSize : ℂ) * ((n : ℂ) * ∑ a, conj (classG (L := L) (g := g) a α) *
      classG (L := L) (g := g) a β) = (n : ℂ) * ((L.rowSize : ℂ) * ∑ a,
      conj (classG (L := L) (g := g) a α) * classG (L := L) (g := g) a β) by ring, h]
  split_ifs <;> ring

/-- **The number of columns is the order.** -/
theorem n_eq_order : n = L.order := by
  have hord : (L.order : ℂ) ≠ 0 := by exact_mod_cast L.order_pos.ne'
  let a₀ : Fin L.order := ⟨0, L.order_pos⟩
  have hn : 0 < n := by
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h
      have := classG_rows R a₀ a₀
      simp at this
    · exact h
  let α₀ : Fin n := ⟨0, hn⟩
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  set A : Matrix (Fin L.order) (Fin n) ℂ := Matrix.of (classG (L := L) (g := g))
  have hAA : A * Aᴴ = 1 := by
    ext a a'
    simp only [A, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.one_apply]
    exact classG_rows R a a'
  have hcols : Aᴴ * A = ((L.order : ℂ) / n) • (1 : Matrix (Fin n) (Fin n) ℂ) := by
    ext α β
    have := classG_cols R α β
    simp only [A, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.smul_apply,
      Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
    split_ifs at this ⊢ with h
    · rw [eq_div_iff hn']; rw [mul_comm]; exact this
    · exact (mul_eq_zero.mp this).resolve_left hn'
  have hid : (Aᴴ * A) * (Aᴴ * A) = Aᴴ * A := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc A, hAA, Matrix.one_mul]
  rw [hcols, smul_mul_smul_comm, Matrix.one_mul] at hid
  have h00 := congrFun (congrFun hid α₀) α₀
  simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at h00
  have : (L.order : ℂ) / n = 1 := by
    have hne : (L.order : ℂ) / n ≠ 0 := div_ne_zero hord hn'
    exact mul_left_cancel₀ hne (by rw [mul_one]; exact h00)
  rw [div_eq_one_iff_eq hn'] at this
  exact_mod_cast this.symm

omit R in
/-- If the core has ones on its diagonal, the diagonal entries of the edge are the scale times the
    squared row phases. -/
theorem diag_entry (hdiag : ∀ a, L.core a a = 1) (x : Fin q) :
    D x x = L.scale * L.rowPhase x ^ 2 := by
  rw [ord_entry L, hdiag]; ring

end General

section Square

variable {L : OrdinaryLift D} {g : Fin q → Fin L.order → ℂ} {N : ℕ}
  (R : RelFacts D (fun x x' => L.rowClass x = L.rowClass x') L.order g N)
include R

omit R in
/-- The class matrix as a square matrix. -/
def classM (L : OrdinaryLift D) (g : Fin q → Fin L.order → ℂ) : Matrix (Fin L.order) (Fin L.order) ℂ :=
  Matrix.of (classG (L := L) (g := g))

/-- The class matrix `classM L g` is unitary. -/
theorem classM_unitary : (classM L g)ᴴ * classM L g = 1 := by
  have hord : (L.order : ℂ) ≠ 0 := by exact_mod_cast L.order_pos.ne'
  ext α β
  have := classG_cols R α β
  simp only [classM, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.one_apply]
  split_ifs at this ⊢ with h
  · exact mul_left_cancel₀ hord (by rw [mul_one]; exact this)
  · exact (mul_eq_zero.mp this).resolve_left hord

/-- The class matrix is unitary. -/
theorem classM_rows : classM L g * (classM L g)ᴴ = 1 := by
  ext a a'
  simp only [classM, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.one_apply]
  exact classG_rows R a a'

/-- Every column of the class matrix `classM L g` sums to one. -/
theorem classM_colsum (α : Fin L.order) : ∑ a, classM L g a α = 1 := by
  have h := R.sums α
  have hs : (∑ x, g x α) = L.rowSize * ∑ a, classM L g a α := by
    rw [← sum_classes (fun a => classM L g a α)]
    simp only [classM, Matrix.of_apply, ← g_eq_classG R]
  rw [hs, card_eq L] at h
  have hr : (L.rowSize : ℂ) * L.order ≠ 0 :=
    mul_ne_zero (by exact_mod_cast L.rowSize_pos.ne') (by exact_mod_cast L.order_pos.ne')
  apply mul_left_cancel₀ hr
  rw [mul_one]
  linear_combination h

/-- **The triangle law of the core** (Lemma 45.1). -/
theorem classM_triangle (hdiag : ∀ a, L.core a a = 1) : TriangleLaw L.core (classM L g) := by
  intro c a b
  have h := R.tri (rep L c) (rep L a) (rep L b)
  simp only [ord_entry L, g_eq_classG R, rep_spec, hdiag, map_mul, mul_one] at h
  simp only [physicalTriangle, classM, Matrix.of_apply, Complex.star_def]
  have hsa := phase_star L (rep L a)
  have hsb := phase_star L (rep L b)
  have hsc := phase_star L (rep L c)
  have hs0 : L.scale ≠ 0 := L.scale_ne_zero
  have hc0 : L.rowPhase (rep L c) ≠ 0 := rowPhase_ne L.toPeriodicLift _
  have hK : L.scale * (conj L.scale * L.scale) * L.rowPhase (rep L c) ^ 2 ≠ 0 :=
    mul_ne_zero (mul_ne_zero hs0 (mul_ne_zero ((map_ne_zero _).mpr hs0) hs0)) (pow_ne_zero _ hc0)
  apply mul_left_cancel₀ hK
  linear_combination h -
    (L.scale * (conj L.scale * L.scale) * L.rowPhase (rep L c) ^ 2 *
      (L.core c a * L.core c b * conj (L.core a b))) * hsa -
    (L.scale * (conj L.scale * L.scale) * L.rowPhase (rep L c) ^ 2 *
      (L.core c a * L.core c b * conj (L.core a b)) *
      (conj (L.rowPhase (rep L a)) * L.rowPhase (rep L a))) * hsb +
    ((L.order : ℂ) * (L.scale * (conj L.scale * L.scale) * L.rowPhase (rep L c) ^ 2) *
      (∑ r, conj (classG (L := L) (g := g) c r) * classG (L := L) (g := g) a r *
        classG (L := L) (g := g) b r) *
      (conj (L.rowPhase (rep L c)) * L.rowPhase (rep L c) + 1)) * hsc

/-- The function `g` at a row is the class matrix at the class of that row. -/
theorem g_eq_classM (x : Fin q) (α : Fin L.order) : g x α = classM L g (L.rowClass x) α :=
  g_eq_classG R x α

/-- **The proposed sorted matrix** in lift data: `M(x,x) g(x,α)/ν = (s/ν) β_x² G(i x, α)`. -/
theorem sorted_eq (hdiag : ∀ a, L.core a a = 1) (ν : ℂ) (x : Fin q) (α : Fin L.order) :
    D x x * g x α / ν = L.scale / ν * L.rowPhase x ^ 2 * classM L g (L.rowClass x) α := by
  rw [diag_entry hdiag x, g_eq_classM R]; ring

/-- Every row of the class matrix has squared norm one. -/
theorem classM_norm (a : Fin L.order) : ∑ α, classM L g a α * conj (classM L g a α) = 1 := by
  have := congrFun (congrFun (classM_rows R) a) a
  simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using this

/-- The reference entry `g₀`. -/
def g0 (L : OrdinaryLift D) (g : Fin q → Fin L.order → ℂ) : ℂ :=
  classM L g (L.rowClass ⟨0, L.toPeriodicLift.rows_pos⟩) ⟨0, L.order_pos⟩

/-- Every entry of the class matrix has the same `N`-th power as the base entry `g0`. -/
theorem classM_pow (a : Fin L.order) (α : Fin L.order) : classM L g a α ^ N = g0 L g ^ N := by
  have := R.tors (rep L a) α ⟨0, L.toPeriodicLift.rows_pos⟩ ⟨0, L.order_pos⟩
  rw [g_eq_classM R, g_eq_classM R, rep_spec] at this
  exact this

/-- The base entry `g0` is nonzero. -/
theorem g0_ne : g0 L g ≠ 0 := by
  intro h0
  have hz : ∀ a α, classM L g a α = 0 := fun a α => by
    have := classM_pow R a α
    rw [h0, zero_pow R.pos.ne'] at this
    exact pow_eq_zero_iff R.pos.ne' |>.mp this
  have := classM_norm R ⟨0, L.order_pos⟩
  simp [hz] at this

/-- The ratio of every class-matrix entry to `g0 L g` is an `N`-th root of unity. -/
theorem core_torsion' (a α : Fin L.order) : (classM L g a α / g0 L g) ^ N = 1 := by
  rw [div_pow, classM_pow R, div_self (pow_ne_zero _ (g0_ne R))]

/-- Every entry of the class matrix has the same modulus as the base entry `g0`. -/
theorem classM_abs (a α : Fin L.order) :
    classM L g a α * conj (classM L g a α) = g0 L g * conj (g0 L g) := by
  have h := star_mul_self_of_torsion R.pos (core_torsion' R a α)
  have h0 := g0_ne R
  have h0' : conj (g0 L g) ≠ 0 := (map_ne_zero _).mpr h0
  rw [Complex.star_def, map_div₀] at h
  field_simp at h
  linear_combination h

/-- The base entry has squared modulus `1 / order`. -/
theorem g0_abs : (L.order : ℂ) * (g0 L g * conj (g0 L g)) = 1 := by
  have := classM_norm R ⟨0, L.order_pos⟩
  simp only [classM_abs R, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
  exact this

/-- **The sorted matrix is a periodic lift** (Lemma 45.1: right classes singletons,
sorted core `Λ/κ`, external scalar `κ`). -/
def sortedLift (hdiag : ∀ a, L.core a a = 1) (ν : ℂ) (hν : ν ≠ 0) :
    PeriodicLift fun x α => D x x * g x α / ν where
  order := L.order
  order_pos := L.order_pos
  rowClass := L.rowClass
  colClass := id
  rowSize := L.rowSize
  colSize := 1
  rowSize_pos := L.rowSize_pos
  colSize_pos := Nat.one_pos
  row_card := L.row_card
  col_card := fun b => by simp
  scale := L.scale / ν * g0 L g
  scale_ne_zero := mul_ne_zero (div_ne_zero L.scale_ne_zero hν) (g0_ne R)
  rowPhase := fun x => L.rowPhase x ^ 2
  colPhase := fun _ => 1
  core := Matrix.of fun a α => classM L g a α / g0 L g
  rowPhase_torsion := fun x => by
    obtain ⟨m, hm, h⟩ := L.rowPhase_torsion x
    exact ⟨m, hm, by rw [← pow_mul, mul_comm, pow_mul, h, one_pow]⟩
  colPhase_torsion := fun _ => ⟨1, Nat.one_pos, one_pow 1⟩
  core_torsion := fun a α => ⟨N, R.pos, core_torsion' R a α⟩
  hadamard := by
    have habs := g0_abs R
    have hinv : (g0 L g * conj (g0 L g))⁻¹ = (L.order : ℂ) := (eq_inv_of_mul_eq_one_left habs).symm
    ext a a'
    have hr := congrFun (congrFun (classM_rows R) a) a'
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, Complex.star_def] at hr
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.smul_apply,
      Matrix.one_apply, smul_eq_mul, Complex.star_def, map_div₀]
    have : ∀ α, classM L g a α / g0 L g * (conj (classM L g a' α) / conj (g0 L g)) =
        (classM L g a α * conj (classM L g a' α)) * (L.order : ℂ) := by
      intro α
      rw [div_mul_div_comm, div_eq_mul_inv, hinv]
    rw [Finset.sum_congr rfl fun α _ => this α, ← Finset.sum_mul, hr]
    split_ifs <;> ring
  entry := fun x α => by
    rw [sorted_eq R hdiag ν x α]
    have h0 := g0_ne R
    simp only [Matrix.of_apply, id, mul_one]
    field_simp

end Square

end SymPlGH.Decision.Branch
