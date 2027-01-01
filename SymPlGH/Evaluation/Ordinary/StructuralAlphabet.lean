module

public import SymPlGH.Evaluation.Ordinary.WordCrossing
public import SymPlGH.Evaluation.Symmetric.Rigid
public import SymPlGH.Evaluation.Parity.Triangle
public import SymPlGH.Evaluation.Frames.Point

/-!
# The structural alphabet of the parity palette

See Theorem 17.5 and Section 17: a dagger library on words in `V`, containing all coordinate COPY operations, the unit
`η`, the genuine duality and the four-cycle `R` and its adjoint, and the even library of the typed
problem. The even strand `V = A` is one letter of dimension `n`
with the class basis; the specified maps are COPY
`Δ e_a = e_a ⊗ e_a`, its unit `η = ∑_a e_a` and the four-cycle
`R((d, e), (a, b)) = S(d, e) S(a, b) / (n S(d, a) S(e, b))` of the normalized
core `S` (Section 17).

* `structuralAlphabet D`: the alphabet;
* `fourCycle_unitary`: `R` is unitary (from the Hadamard rows of `S`);
* `structuralDuals`: the genuine duality: the letter is self-dual and its
  cup and cap, `Δ η` and `η* Δ*`, are generated (`LetterDuals`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Evaluation.Ordinary

open SymPlGH.Decision.Spaces Word OrderedCoordinateMatrix Matrix SymPlGH.Evaluation.Parity
open scoped Matrix Kronecker

set_option linter.unusedSimpArgs false

/-- The specified maps of the structural library: COPY, its unit, the
four-cycle. -/
inductive StructuralGen : Word Unit → Word Unit → Type
  | copy : StructuralGen (.letter ()) (.tensor (.letter ()) (.letter ()))
  | unit : StructuralGen .empty (.letter ())
  | four : StructuralGen (.tensor (.letter ()) (.letter ())) (.tensor (.letter ()) (.letter ()))

variable {n : ℕ} (D : TriangleData n)

/-- The four-cycle `R((d, e), (a, b)) = S(d, e) S(a, b) / (n S(d, a) S(e, b))`,
written with `1/S = S̄` for the unimodular entries. -/
def fourCycle : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ :=
  fun de ab => D.H de.1 de.2 * D.H ab.1 ab.2 * star (D.H de.1 ab.1) * star (D.H de.2 ab.2) / n

/-- The unit of COPY: the sum of all points. -/
def unitMatrix : Matrix (Fin n) Unit ℂ := fun _ _ => 1

/-- **The structural alphabet of the parity palette.** -/
def structuralAlphabet : Alphabet Unit where
  dim _ := n
  Gen := StructuralGen
  read
    | .copy => SymPlGH.Evaluation.Frames.copyMatrix (Fin n)
    | .unit => unitMatrix (n := n)
    | .four => fourCycle D

/-- Rows of `S` are orthogonal. -/
theorem H_rows (a c : Fin n) : ∑ y, star (D.H a y) * D.H c y = if a = c then (n : ℂ) else 0 := by
  have := congrFun (congrFun D.row_hadamard c) a
  simp only [Matrix.mul_apply, conjTranspose_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul] at this
  rw [Finset.sum_congr rfl fun y _ => mul_comm _ _, this]
  by_cases h : a = c
  · subst h; simp
  · simp [h, Ne.symm h]

/-- Columns of `S` are orthogonal. -/
theorem H_cols (a a' : Fin n) : ∑ d, D.H d a * star (D.H d a') = if a = a' then (n : ℂ) else 0 := by
  have e : ∑ d, D.H d a * star (D.H d a') = ∑ d, star (D.H a' d) * D.H a d :=
    Finset.sum_congr rfl fun d _ => by rw [D.symmetric d a, D.symmetric d a', mul_comm]
  rw [e, H_rows D a' a]
  by_cases h : a = a'
  · subst h; simp
  · simp [h, Ne.symm h]

/-- **The four-cycle is unitary.** -/
theorem fourCycle_unitary : (fourCycle D)ᴴ * fourCycle D = 1 := by
  have hn : (n : ℂ) ≠ 0 := D.n_ne_zero
  ext ⟨a, b⟩ ⟨a', b'⟩
  simp only [Matrix.mul_apply, conjTranspose_apply, fourCycle, Fintype.sum_prod_type]
  have term : ∀ d e : Fin n,
      star (D.H d e * D.H a b * star (D.H d a) * star (D.H e b) / n) *
        (D.H d e * D.H a' b' * star (D.H d a') * star (D.H e b') / n) =
      (star (D.H a b) * D.H a' b' / ((n : ℂ) * n)) * (D.H d a * star (D.H d a')) *
        (D.H e b * star (D.H e b')) := by
    intro d e
    have u := D.entry_unit d e
    rw [star_div₀, star_mul', star_mul', star_mul', star_star, star_star, star_natCast]
    field_simp
    have u' : star (D.H d e) * D.H d e = 1 := by rw [mul_comm]; exact u
    linear_combination (star (D.H a b) * D.H d a * D.H e b * D.H a' b' * star (D.H d a') *
      star (D.H e b')) * u'
  simp only [term]
  rw [show (∑ d, ∑ e, star (D.H a b) * D.H a' b' / ((n : ℂ) * n) * (D.H d a * star (D.H d a')) *
      (D.H e b * star (D.H e b'))) = star (D.H a b) * D.H a' b' / ((n : ℂ) * n) *
      ((∑ d, D.H d a * star (D.H d a')) * ∑ e, D.H e b * star (D.H e b')) by
    rw [Finset.sum_mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring]
  rw [H_cols, H_cols, Matrix.one_apply]
  by_cases ha : a = a'
  · subst ha
    by_cases hb : b = b'
    · subst hb
      have u := D.entry_unit a b
      simp only [ite_true]
      field_simp
      have u' : star (D.H a b) * D.H a b = 1 := by rw [mul_comm]; exact u
      linear_combination u'
    · simp [hb]
  · simp [ha]

/-- The coevaluation is the copy matrix applied to the unit. -/
theorem coev_eq : coevM (Equiv.refl (Fin n)) =
    SymPlGH.Evaluation.Frames.copyMatrix (Fin n) * unitMatrix (n := n) := by
  ext ⟨b, c⟩ u
  simp only [coevM, Matrix.of_apply, Equiv.refl_apply, Matrix.mul_apply, SymPlGH.Evaluation.Frames.copyMatrix,
    unitMatrix, mul_one]
  by_cases h : b = c
  · subst h; simp
  · simp [h]
    rw [eq_comm, Nat.cast_eq_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro x _ ⟨h1, h2⟩
    exact h (h1.trans h2.symm)

/-- The evaluation is the adjoint unit composed with the adjoint copy. -/
theorem ev_eq : evM (Equiv.refl (Fin n)) =
    (unitMatrix (n := n))ᴴ * (SymPlGH.Evaluation.Frames.copyMatrix (Fin n))ᴴ := by
  rw [← conjTranspose_mul, ← coev_eq]
  ext u ⟨b, c⟩
  simp only [evM, coevM, Matrix.of_apply, conjTranspose_apply, Equiv.refl_apply]
  by_cases h : b = c
  · subst h; simp
  · simp [h, Ne.symm h]

/-- **The genuine duality** of the structural alphabet: the letter is
self-dual, with the class cup `Δ η` and cap `η* μ` (Theorem 17.5). -/
def structuralDuals : LetterDuals (structuralAlphabet D) where
  dual _ := ()
  pair _ := Equiv.refl (Fin n)
  coev_mem a := by
    cases a
    have h := (structuralAlphabet D).comp_mem ((structuralAlphabet D).gen_mem StructuralGen.unit)
      ((structuralAlphabet D).gen_mem StructuralGen.copy)
    have e := coev_eq (n := n)
    exact e ▸ h
  ev_mem a := by
    cases a
    have h := (structuralAlphabet D).comp_mem
      ((structuralAlphabet D).adjoint_mem ((structuralAlphabet D).gen_mem StructuralGen.copy))
      ((structuralAlphabet D).adjoint_mem ((structuralAlphabet D).gen_mem StructuralGen.unit))
    have e := ev_eq (n := n)
    exact e ▸ h

/-- The host entries have modulus one. -/
theorem H_star_mul (a b : Fin n) : star (D.H a b) * D.H a b = 1 := by
  rw [mul_comm]; exact D.entry_unit a b

/-- `∑_q S(y₁, q) S̄(y₂, q) = n [y₁ = y₂]`. -/
theorem H_rows' (y₁ y₂ : Fin n) : ∑ q, D.H y₁ q * star (D.H y₂ q) = if y₁ = y₂ then (n : ℂ) else 0 := by
  rw [Finset.sum_congr rfl fun q _ => mul_comm _ _, H_rows D y₂ y₁]
  by_cases h : y₁ = y₂
  · subst h; simp
  · simp [h, Ne.symm h]

/-- **The cabled four-cycle is natural for COPY** (second variable):
`∑_q R((y₁,q),(e,x)) R((y₂,e'),(q,x)) = [y₁ = y₂] R((y₁,e'),(e,x))`. -/
theorem fourCycle_copy_right (y₁ y₂ e' e x : Fin n) :
    ∑ q, fourCycle D (y₁, q) (e, x) * fourCycle D (y₂, e') (q, x) =
      if y₁ = y₂ then fourCycle D (y₁, e') (e, x) else 0 := by
  have hn : (n : ℂ) ≠ 0 := D.n_ne_zero
  have term : ∀ q, fourCycle D (y₁, q) (e, x) * fourCycle D (y₂, e') (q, x) =
      (D.H e x * star (D.H y₁ e) * D.H y₂ e' * star (D.H e' x) / ((n : ℂ) * n)) *
        (D.H y₁ q * star (D.H y₂ q)) := by
    intro q
    simp only [fourCycle]
    have u := H_star_mul D q x
    field_simp
    linear_combination (D.H e x * star (D.H y₁ e) * D.H y₂ e' * star (D.H e' x) * D.H y₁ q *
      star (D.H y₂ q)) * u
  rw [Finset.sum_congr rfl fun q _ => term q, ← Finset.mul_sum, H_rows']
  by_cases h : y₁ = y₂
  · subst h
    simp only [ite_true, fourCycle]
    field_simp
  · simp [h]

/-- **The unit flip** in the second variable: `∑_y R((y,e'),(e,y')) = [e = e']`. -/
theorem fourCycle_unit_right (y e' e : Fin n) :
    ∑ y', fourCycle D (y, e') (e, y') = if e' = e then 1 else 0 := by
  have hn : (n : ℂ) ≠ 0 := D.n_ne_zero
  have term : ∀ y', fourCycle D (y, e') (e, y') =
      (D.H y e' * star (D.H y e) / n) * (D.H e y' * star (D.H e' y')) := by
    intro y'
    simp only [fourCycle]
    ring
  rw [Finset.sum_congr rfl fun y' _ => term y', ← Finset.mul_sum, H_rows']
  by_cases h : e' = e
  · subst h
    have u := D.entry_unit y e'
    simp only [ite_true]
    field_simp
    linear_combination u
  · simp [h, Ne.symm h]

/-- **The cabled four-cycle is natural for COPY** (first variable):
`∑_m R((z,a),(x₀,m)) R((m,b),(x₀,z₀)) = [a = b] R((z,a),(x₀,z₀))`. -/
theorem fourCycle_copy_left (z a b x₀ z₀ : Fin n) :
    ∑ m, fourCycle D (z, a) (x₀, m) * fourCycle D (m, b) (x₀, z₀) =
      if a = b then fourCycle D (z, a) (x₀, z₀) else 0 := by
  have hn : (n : ℂ) ≠ 0 := D.n_ne_zero
  have term : ∀ m, fourCycle D (z, a) (x₀, m) * fourCycle D (m, b) (x₀, z₀) =
      (D.H z a * star (D.H z x₀) * D.H x₀ z₀ * star (D.H b z₀) / ((n : ℂ) * n)) *
        (D.H b m * star (D.H a m)) := by
    intro m
    simp only [fourCycle]
    have u := H_star_mul D x₀ m
    rw [D.symmetric m x₀, D.symmetric m b]
    field_simp
    linear_combination (D.H z a * star (D.H z x₀) * D.H x₀ z₀ * star (D.H b z₀) * D.H b m *
      star (D.H a m)) * u
  rw [Finset.sum_congr rfl fun m _ => term m, ← Finset.mul_sum, H_rows']
  by_cases h : b = a
  · subst h
    simp only [ite_true, fourCycle]
    field_simp
  · simp [h, Ne.symm h]

/-- **The unit flip** in the first variable: `∑_x R((z,x'),(x,z₀)) = [z = z₀]`. -/
theorem fourCycle_unit_left (z x' z₀ : Fin n) :
    ∑ x, fourCycle D (z, x') (x, z₀) = if z = z₀ then 1 else 0 := by
  have hn : (n : ℂ) ≠ 0 := D.n_ne_zero
  have term : ∀ x, fourCycle D (z, x') (x, z₀) =
      (D.H z x' * star (D.H x' z₀) / n) * (D.H z₀ x * star (D.H z x)) := by
    intro x
    simp only [fourCycle]
    rw [D.symmetric x z₀]
    ring
  rw [Finset.sum_congr rfl fun x _ => term x, ← Finset.mul_sum, H_rows']
  by_cases h : z = z₀
  · subst h
    have u := D.entry_unit z x'
    simp only [ite_true]
    rw [D.symmetric x' z]
    field_simp
    linear_combination u
  · simp [h, Ne.symm h]

/-- The letter crossing of the structural alphabet: the four-cycle. -/
def structuralCross : ∀ ℓ ℓ' : Unit, Mat (structuralAlphabet D).dim
    (.tensor (.letter ℓ) (.letter ℓ')) (.tensor (.letter ℓ') (.letter ℓ)) :=
  fun _ _ => fourCycle D

/-- The structural crossing lies in the structural span. -/
theorem structuralCross_mem (ℓ ℓ' : Unit) : structuralCross D ℓ ℓ' ∈ (structuralAlphabet D).homSpan
    (.tensor (.letter ℓ) (.letter ℓ')) (.tensor (.letter ℓ') (.letter ℓ)) := by
  cases ℓ; cases ℓ'
  exact (structuralAlphabet D).gen_mem StructuralGen.four

/-- The structural crossing is an isometry. -/
theorem structuralCross_unitary (ℓ ℓ' : Unit) : (structuralCross D ℓ ℓ')ᴴ * structuralCross D ℓ ℓ' = 1 :=
  fourCycle_unitary D

/-- A summation identity for the naturality of the copy. -/
theorem copy_natural_aux (y₁ y₂ e' e x : Fin n) :
    ∑ x', SymPlGH.Evaluation.Frames.copyMatrix (Fin n) (y₁, y₂) x' * fourCycle D (x', e') (e, x) =
      ∑ p : Fin n × Fin n, (∑ q, fourCycle D (y₁, q) (e, p.1) * fourCycle D (y₂, e') (q, p.2)) *
        SymPlGH.Evaluation.Frames.copyMatrix (Fin n) p x := by
  rw [Fintype.sum_eq_single (x, x)]
  · rw [fourCycle_copy_right]
    simp only [SymPlGH.Evaluation.Frames.copyMatrix, and_self, ite_true, mul_one, ite_mul, one_mul,
      zero_mul]
    by_cases h : y₁ = y₂
    · subst h
      rw [Finset.sum_eq_single y₁]
      · simp
      · intro b _ hb; simp [Ne.symm hb]
      · simp
    · simp only [h, ite_false]
      exact Finset.sum_eq_zero fun b _ => by
        by_cases hb : y₁ = b
        · subst hb; simp [h, Ne.symm h]
        · simp [hb]
  · rintro ⟨p, r⟩ hne
    simp only [SymPlGH.Evaluation.Frames.copyMatrix]
    rw [ite_eq_right_iff.mpr]
    · simp
    · rintro ⟨rfl, rfl⟩; exact absurd rfl hne

/-- COPY is natural for the cabled four-cycle in the second variable. -/
theorem copy_passageNatural (ℓ : Unit) :
    PassageNatural (structuralAlphabet D) ((structuralAlphabet D).dim ℓ) (fun ℓ' => structuralCross D ℓ ℓ')
      ((structuralAlphabet D).read StructuralGen.copy) := by
  rw [passageNatural_iff]
  rintro ⟨y₁, y₂⟩ e' e x
  exact copy_natural_aux D y₁ y₂ e' e x

/-- The unit is natural for the cabled four-cycle in the second variable
(the unit flip). -/
theorem unit_passageNatural (ℓ : Unit) :
    PassageNatural (structuralAlphabet D) ((structuralAlphabet D).dim ℓ) (fun ℓ' => structuralCross D ℓ ℓ')
      ((structuralAlphabet D).read StructuralGen.unit) := by
  rw [passageNatural_iff]
  intro y e' e u
  show (∑ x' : Unit, (1 : ℂ) * (if e' = e then 1 else 0)) =
    ∑ y' : Fin n, fourCycle D (y, e') (e, y') * 1
  simp only [Finset.univ_unique, Finset.sum_singleton, one_mul, mul_one]
  exact (fourCycle_unit_right D y e' e).symm

/-- A summation identity for the left naturality of the copy. -/
theorem copy_naturalLeft_aux (z a b x₀ z₀ : Fin n) :
    ∑ p : Fin n × Fin n, (∑ m, fourCycle D (z, a) (p.1, m) * fourCycle D (m, b) (p.2, z₀)) *
        SymPlGH.Evaluation.Frames.copyMatrix (Fin n) p x₀ =
      ∑ x, SymPlGH.Evaluation.Frames.copyMatrix (Fin n) (a, b) x * fourCycle D (z, x) (x₀, z₀) := by
  rw [Fintype.sum_eq_single (x₀, x₀)]
  · rw [fourCycle_copy_left]
    simp only [SymPlGH.Evaluation.Frames.copyMatrix, and_self, ite_true, mul_one, ite_mul, one_mul,
      zero_mul]
    by_cases h : a = b
    · subst h
      rw [Finset.sum_eq_single a]
      · simp
      · intro c _ hc; simp [Ne.symm hc]
      · simp
    · simp only [h, ite_false]
      symm
      exact Finset.sum_eq_zero fun c _ => ite_eq_right_iff.mpr (fun hc => absurd (hc.1.trans hc.2.symm) h)
  · rintro ⟨p, r⟩ hne
    simp only [SymPlGH.Evaluation.Frames.copyMatrix]
    rw [ite_eq_right_iff.mpr]
    · simp
    · rintro ⟨rfl, rfl⟩; exact absurd rfl hne

/-- COPY is natural for the cabled four-cycle in the first variable. -/
theorem copy_naturalLeft (ℓ : Unit) :
    NaturalLeft (structuralAlphabet D) (structuralCross D) ((structuralAlphabet D).read StructuralGen.copy)
      (.letter ℓ) := by
  rintro z ⟨a, b⟩ x₀ z₀
  exact copy_naturalLeft_aux D z a b x₀ z₀

/-- The unit flip in the first variable. -/
theorem unit_naturalLeft (ℓ : Unit) :
    NaturalLeft (structuralAlphabet D) (structuralCross D) ((structuralAlphabet D).read StructuralGen.unit)
      (.letter ℓ) := by
  intro z x' u z₀
  show (∑ x : Fin n, fourCycle D (z, x') (x, z₀) * 1) =
    ∑ x : Unit, (1 : ℂ) * (if z = z₀ then 1 else 0)
  simp only [Finset.univ_unique, Finset.sum_singleton, one_mul, mul_one]
  exact fourCycle_unit_left D z x' z₀

end SymPlGH.Evaluation.Ordinary
