module

public import SymPlGH.Paper.QuadraticPhaseClosure
public import SymPlGH.Paper.QuadraticPhaseSums
public import Mathlib.Analysis.Fourier.FiniteAbelian.Orthogonality

@[expose] public section

noncomputable section

/-!
# A weighted Hadamard matrix of quadratic type has finite type

A weighted Hadamard matrix is a complex Hadamard matrix with entries roots of
unity of some period `ℓ`, together with finite sets of weights on its rows and on
its columns, one set for each degree class modulo `ℓ`, containing the constant
`1` at degree zero and closed under products and complex conjugation. Its gadgets
are bipartite multigraphs with ordered terminals on both sides and a weight at
every inner vertex; their values sum, over the colourings of the inner vertices,
one matrix entry per edge times the weights.

It is of quadratic type when the matrix is the character table of a finite
abelian group `A` (rows `A`, columns the characters of `A`) and every weight is
zero or a scalar times a quadratic phase on a coset. Then every gadget value, with
any repetition of terminals, is again zero or a scalar times a quadratic phase on
a coset of the group of terminal colourings; so its nonzero values differ by
roots of unity of order dividing `2 |A| |Â|`, and the values at each boundary lie
on finitely many lines: the weighted Hadamard matrix has finite type (Lemma 11.3). The statement is
proved for every pairing that is a bicharacter
of absolute value one, the character table being one.
-/

namespace SymPlGH.Paper.QuadraticPhase

open ComplexConjugate SymPlGH.Core
open scoped Classical

section Defs

variable (R C : Type*) [Fintype R] [Fintype C] [DecidableEq R]

/-- A **weighted Hadamard matrix**: a complex Hadamard matrix with entries `ℓ`-th roots
of unity, and for each degree class `r` modulo `ℓ` finite sets of weights on the rows
and on the columns, with `1` at degree zero, closed under products (degrees add) and
conjugation (degrees change sign). -/
structure WeightedHadamard where
  matrix : Matrix R C ℂ
  period : ℕ
  period_pos : 0 < period
  entry_pow : ∀ r c, matrix r c ^ period = 1
  hadamard : matrix * matrix.conjTranspose = (Fintype.card C : ℂ) • (1 : Matrix R R ℂ)
  left : ZMod period → Set (R → ℂ)
  right : ZMod period → Set (C → ℂ)
  left_finite : ∀ r, (left r).Finite
  right_finite : ∀ r, (right r).Finite
  one_left : (fun _ => (1 : ℂ)) ∈ left 0
  one_right : (fun _ => (1 : ℂ)) ∈ right 0
  mul_left : ∀ r r' f g, f ∈ left r → g ∈ left r' → (fun x => f x * g x) ∈ left (r + r')
  mul_right : ∀ r r' f g, f ∈ right r → g ∈ right r' → (fun x => f x * g x) ∈ right (r + r')
  conj_left : ∀ r f, f ∈ left r → (fun x => conj (f x)) ∈ left (-r)
  conj_right : ∀ r f, f ∈ right r → (fun x => conj (f x)) ∈ right (-r)

variable {R C}

/-- The value of a bipartite gadget with `p` left and `q` right terminals: edges
`e` join `lend e` (a left terminal or an inner left vertex) to `rend e`; inner
vertices carry weights `wl`, `wr`. At a colouring `xy` of the terminals, the sum
over the colourings of the inner vertices of one matrix entry per edge times the
weights. -/
noncomputable def gadgetValue (M : Matrix R C ℂ) {p q : ℕ} {VL VR E : Type*} [Fintype VL]
    [Fintype VR] [Fintype E] (lend : E → Fin p ⊕ VL) (rend : E → Fin q ⊕ VR)
    (wl : VL → R → ℂ) (wr : VR → C → ℂ) (xy : (Fin p → R) × (Fin q → C)) : ℂ :=
  ∑ σ : (VL → R) × (VR → C),
    (∏ e, M (Sum.elim xy.1 σ.1 (lend e)) (Sum.elim xy.2 σ.2 (rend e))) *
      ((∏ v, wl v (σ.1 v)) * ∏ v, wr v (σ.2 v))

/-- Repeated terminals: slot `i` on the left reads terminal `occL i`, slot `j` on the
right reads terminal `occR j`. -/
noncomputable def identifySlots [DecidableEq C] {p q p' q' : ℕ}
    (occL : Fin p' → Fin p) (occR : Fin q' → Fin q) (T : (Fin p → R) × (Fin q → C) → ℂ) :
    (Fin p' → R) × (Fin q' → C) → ℂ :=
  fun xy' => ∑ xy, T xy * ((∏ i, if xy'.1 i = xy.1 (occL i) then (1 : ℂ) else 0) *
    ∏ j, if xy'.2 j = xy.2 (occR j) then (1 : ℂ) else 0)

/-- The values of the gadgets of a weighted Hadamard matrix with `p` left and `q` right
terminals, every inner vertex carrying a weight of the matrix. -/
def gadgetValues (W : WeightedHadamard R C) (p q : ℕ) : Set ((Fin p → R) × (Fin q → C) → ℂ) :=
  {T | ∃ (VL VR E : Type) (_ : Fintype VL) (_ : Fintype VR) (_ : Fintype E)
    (lend : E → Fin p ⊕ VL) (rend : E → Fin q ⊕ VR) (wl : VL → R → ℂ) (wr : VR → C → ℂ),
    (∀ v, ∃ r, wl v ∈ W.left r) ∧ (∀ v, ∃ r, wr v ∈ W.right r) ∧
      T = gadgetValue W.matrix lend rend wl wr}

/-- **Finite type** of a weighted Hadamard matrix: at every boundary, with repeated
terminals, the gadget values lie on finitely many lines. Gadgets here are all
bipartite gadgets, plane or not, so this implies the same statement for plane
gadgets. -/
def WeightedHadamard.FiniteType [DecidableEq C] (W : WeightedHadamard R C) :
    Prop :=
  ∀ (p q p' q' : ℕ) (occL : Fin p' → Fin p) (occR : Fin q' → Fin q),
    Function.Surjective occL → Function.Surjective occR →
      ((fun T => Submodule.span ℂ {T}) '' (identifySlots occL occR '' gadgetValues W p q)).Finite

end Defs

section Pairing

variable {A B : Type*} [AddCommGroup A] [AddCommGroup B]

/-- A pairing of absolute value one that is a bicharacter. -/
structure IsUnitBichar (e : A → B → ℂ) : Prop where
  norm_one : ∀ a b, ‖e a b‖ = 1
  add_left : ∀ a a' b, e (a + a') b = e a b * e a' b
  add_right : ∀ a b b', e a (b + b') = e a b * e a b'

/-- A unit bicharacter is a quadratic phase on the product group. -/
theorem IsUnitBichar.isQuadraticMark {e : A → B → ℂ} (he : IsUnitBichar e) :
    IsQuadraticMark (fun x : A × B => e x.1 x.2) := by
  have ne : ∀ a b, e a b ≠ 0 := fun a b h => by
    have := he.norm_one a b; rw [h, norm_zero] at this; exact zero_ne_one this
  have hn : ∀ u ∈ (⊤ : AddSubgroup (A × B)), ‖(fun x : A × B => e x.1 x.2) (0 + u)‖ = 1 :=
    fun u _ => he.norm_one _ _
  -- the second difference at `0` is `e(u₁, v₂) e(v₁, u₂)`
  have hB : ∀ u v : A × B, bichar (fun x : A × B => e x.1 x.2) 0 u v = e u.1 v.2 * e v.1 u.2 := by
    intro u v
    simp only [bichar, secondDiff, zero_add, Prod.fst_add, Prod.snd_add, Prod.fst_zero,
      Prod.snd_zero, he.add_left, he.add_right]
    have := ne u.1 u.2; have := ne v.1 v.2; have := ne 0 0
    have h00 : e 0 0 = 1 := by
      have h := he.add_left 0 0 0
      rw [add_zero] at h
      have h' : e 0 0 * (e 0 0 - 1) = 0 := by rw [mul_sub, mul_one, ← h, sub_self]
      rcases mul_eq_zero.mp h' with h1 | h1
      · exact absurd h1 (ne 0 0)
      · exact sub_eq_zero.mp h1
    rw [h00]
    field_simp
  have hq : IsQuadraticPhase ⊤ 0 (fun x : A × B => e x.1 x.2) :=
    isQuadraticPhase_of_bicharLeft hn fun u _ u' _ v _ => by
      rw [hB, hB, hB, Prod.fst_add, Prod.snd_add, he.add_left, he.add_right]; ring
  refine Or.inr ⟨⊤, 0, 1, _, one_ne_zero, hq, fun u _ => by simp, fun a ha => ?_⟩
  exact absurd (AddSubgroup.mem_top _) ha

/-- The character table is a unit bicharacter. -/
theorem isUnitBichar_characterTable [Fintype A] :
    IsUnitBichar (fun (a : A) (χ : AddChar A ℂ) => χ a) where
  norm_one a χ := norm_addChar χ a
  add_left a a' χ := AddChar.map_add_eq_mul χ a a'
  add_right a χ χ' := AddChar.add_apply χ χ' a

end Pairing

section Marks

variable {H : Type*} [AddCommGroup H] [Fintype H]

omit [Fintype H] in
/-- A quadratic mark on a group killed by `N > 0` is a nonzero scalar times a function
whose values are `0` or roots of unity of order dividing `2N`. -/
theorem IsQuadraticMark.exists_scale {m : H → ℂ} (hm : IsQuadraticMark m) (N : ℕ)
    (kill : ∀ h : H, N • h = 0) :
    ∃ s : ℂ, s ≠ 0 ∧ ∀ h, m h / s = 0 ∨ (m h / s) ^ (2 * N) = 1 := by
  rw [isQuadraticMark_iff] at hm
  rcases hm with hzero | ⟨⟨Q⟩⟩
  · exact ⟨1, one_ne_zero, fun h => Or.inl (by simp [hzero])⟩
  refine ⟨Q.scalar, Q.scalar_ne_zero, fun h => ?_⟩
  by_cases hin : h - Q.shift ∈ Q.subgroup
  · right
    have e := Q.on_coset ⟨h - Q.shift, hin⟩
    simp only [add_sub_cancel] at e
    rw [e, mul_div_cancel_left₀ _ Q.scalar_ne_zero]
    exact Q.phase_quadratic.pow_two_annihilator N
      (fun y => Subtype.ext (by simpa using kill y.val)) _
  · left
    rw [Q.outside_coset h hin, zero_div]

omit [AddCommGroup H] in
/-- The functions whose values are `0` or roots of unity of order dividing `2N`, `N > 0`,
are finitely many. -/
theorem finite_rootValued (N : ℕ) (hN : 0 < N) :
    {g : H → ℂ | ∀ h, g h = 0 ∨ g h ^ (2 * N) = 1}.Finite := by
  have hF : {w : ℂ | w = 0 ∨ w ^ (2 * N) = 1}.Finite := by
    rw [Set.ofPred_or, Set.ofPred_eq_eq_singleton]
    refine (Set.finite_singleton 0).union ?_
    have : {w : ℂ | w ^ (2 * N) = 1} ⊆ ((Polynomial.nthRoots (2 * N)
      (1 : ℂ)).toFinset : Set ℂ) := by
      intro w hw
      have hw' : w ^ (2 * N) = 1 := hw
      simp [Polynomial.mem_nthRoots (by omega : 0 < 2 * N), hw']
    exact (Finset.finite_toSet _).subset this
  have := Set.Finite.pi (t := fun _ : H => {w : ℂ | w = 0 ∨ w ^ (2 * N) = 1}) fun _ => hF
  refine this.subset fun g hg => ?_
  simpa [Set.mem_pi] using hg

/-- A family of quadratic marks on a group killed by `N > 0` lies on finitely many
lines. -/
theorem finite_lines_of_marks (S : Set (H → ℂ)) (hS : ∀ m ∈ S, IsQuadraticMark m) (N : ℕ)
    (hN : 0 < N) (kill : ∀ h : H, N • h = 0) :
    ((fun T => Submodule.span ℂ {T}) '' S).Finite := by
  refine ((finite_rootValued N hN).image (fun g => Submodule.span ℂ {g})).subset ?_
  rintro _ ⟨T, hT, rfl⟩
  obtain ⟨s, hs, hval⟩ := (hS T hT).exists_scale N kill
  refine ⟨fun h => T h / s, hval, ?_⟩
  have : T = s • fun h => T h / s := by
    funext h; simp only [Pi.smul_apply, smul_eq_mul]; field_simp
  conv_rhs => rw [this]
  exact (Submodule.span_singleton_smul_eq (IsUnit.mk0 s hs) _).symm

end Marks

section Gadgets

variable {A B : Type*} [AddCommGroup A] [AddCommGroup B] [Fintype A] [Fintype B]
  [DecidableEq A] [DecidableEq B]

/-- The additive map reading the two ends of an edge. -/
def edgeEnds {p q : ℕ} {VL VR E : Type*} (lend : E → Fin p ⊕ VL) (rend : E → Fin q ⊕ VR) (e : E) :
    ((Fin p → A) × (Fin q → B)) × ((VL → A) × (VR → B)) →+ A × B :=
  AddMonoidHom.mk' (fun x => (Sum.elim x.1.1 x.2.1 (lend e), Sum.elim x.1.2 x.2.2 (rend e)))
    (fun x y => by cases lend e <;> cases rend e <;> rfl)

omit [DecidableEq A] [DecidableEq B] in
/-- **Gadget values are quadratic marks.** For a unit bicharacter pairing and weights
that are quadratic marks, the value of every gadget is zero or a scalar times a
quadratic phase on a coset of the group of terminal colourings. -/
theorem isQuadraticMark_gadgetValue {e : A → B → ℂ} (he : IsUnitBichar e) {p q : ℕ}
    {VL VR E : Type*} [Fintype VL] [Fintype VR] [Fintype E] (lend : E → Fin p ⊕ VL)
    (rend : E → Fin q ⊕ VR) (wl : VL → A → ℂ)
    (wr : VR → B → ℂ) (hl : ∀ v, IsQuadraticMark (wl v)) (hr : ∀ v, IsQuadraticMark (wr v)) :
    IsQuadraticMark (gadgetValue (Matrix.of e) lend rend wl wr) := by
  classical
  unfold gadgetValue
  refine IsQuadraticMark.sum_snd (m := fun x : ((Fin p → A) × (Fin q → B)) ×
    ((VL → A) × (VR → B)) =>
    (∏ k, Matrix.of e (Sum.elim x.1.1 x.2.1 (lend k)) (Sum.elim x.1.2 x.2.2 (rend k))) *
      ((∏ v, wl v (x.2.1 v)) * ∏ v, wr v (x.2.2 v))) ?_
  refine IsQuadraticMark.mul ?_ (IsQuadraticMark.mul ?_ ?_)
  · refine isQuadraticMark_prod Finset.univ _ fun k _ => ?_
    exact he.isQuadraticMark.comp (edgeEnds lend rend k)
  · refine isQuadraticMark_prod Finset.univ _ fun v _ => ?_
    exact (hl v).comp (AddMonoidHom.mk'
      (fun x : ((Fin p → A) × (Fin q → B)) × ((VL → A) × (VR → B)) => x.2.1 v) fun _ _ => rfl)
  · refine isQuadraticMark_prod Finset.univ _ fun v _ => ?_
    exact (hr v).comp (AddMonoidHom.mk'
      (fun x : ((Fin p → A) × (Fin q → B)) × ((VL → A) × (VR → B)) => x.2.2 v) fun _ _ => rfl)

/-- The indicator of an equality `f x = g x` between two additive maps is a quadratic
mark. -/
theorem isQuadraticMark_eqIndicator {G M : Type*} [AddCommGroup G] [AddCommGroup M] [DecidableEq M]
    (f g : G →+ M) : IsQuadraticMark (fun x => if f x = g x then (1 : ℂ) else 0) := by
  classical
  have h := (isQuadraticMark_cosetIndicator (⊥ : AddSubgroup M) 0).comp (f - g)
  convert h using 2 with x
  simp [sub_eq_zero]

/-- Repeating terminals keeps a quadratic mark. -/
theorem IsQuadraticMark.identifySlots {p q p' q' : ℕ} (occL : Fin p' → Fin p)
    (occR : Fin q' → Fin q) {T : (Fin p → A) × (Fin q → B) → ℂ} (hT : IsQuadraticMark T) :
    IsQuadraticMark (identifySlots occL occR T) := by
  classical
  unfold QuadraticPhase.identifySlots
  refine IsQuadraticMark.sum_snd (m := fun x : ((Fin p' → A) × (Fin q' → B)) ×
      ((Fin p → A) × (Fin q → B)) => T x.2 * ((∏ i, if x.1.1 i =
        x.2.1 (occL i) then (1 : ℂ) else 0) *
        ∏ j, if x.1.2 j = x.2.2 (occR j) then (1 : ℂ) else 0)) ?_
  refine (hT.comp (AddMonoidHom.snd ((Fin p' → A) × (Fin q' → B)) ((Fin p → A) × (Fin q → B)))).mul
    (IsQuadraticMark.mul ?_ ?_)
  · refine isQuadraticMark_prod Finset.univ _ fun i _ => ?_
    exact isQuadraticMark_eqIndicator
      (AddMonoidHom.mk' (fun x : ((Fin p' → A) × (Fin q' → B)) × ((Fin p → A) × (Fin q → B)) =>
        x.1.1 i) fun _ _ => rfl)
      (AddMonoidHom.mk' (fun x : ((Fin p' → A) × (Fin q' → B)) × ((Fin p → A) × (Fin q → B)) =>
        x.2.1 (occL i)) fun _ _ => rfl)
  · refine isQuadraticMark_prod Finset.univ _ fun j _ => ?_
    exact isQuadraticMark_eqIndicator
      (AddMonoidHom.mk' (fun x : ((Fin p' → A) × (Fin q' → B)) × ((Fin p → A) × (Fin q → B)) =>
        x.1.2 j) fun _ _ => rfl)
      (AddMonoidHom.mk' (fun x : ((Fin p' → A) × (Fin q' → B)) × ((Fin p → A) × (Fin q → B)) =>
        x.2.2 (occR j)) fun _ _ => rfl)

omit [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] in
theorem kill_terminals {n : ℕ} (hA : ∀ a : A, n • a = 0) (hB : ∀ b : B, n • b = 0) (p q : ℕ)
    (x : (Fin p → A) × (Fin q → B)) : n • x = 0 :=
  Prod.ext (funext fun i => hA (x.1 i)) (funext fun j => hB (x.2 j))

omit [AddCommGroup B] [DecidableEq A] [DecidableEq B] in
theorem kill_card_A (a : A) : (Fintype.card A * Fintype.card B) • a = 0 := by
  rw [mul_comm, ← smul_smul, card_nsmul_eq_zero, smul_zero]

omit [AddCommGroup A] [DecidableEq A] [DecidableEq B] in
theorem kill_card_B (b : B) : (Fintype.card A * Fintype.card B) • b = 0 := by
  rw [← smul_smul, card_nsmul_eq_zero, smul_zero]

/-- **Bounded torsion of gadget values.** For a weighted Hadamard matrix whose matrix is a
unit bicharacter and whose weights are quadratic marks, every gadget value with
repeated terminals is a nonzero scalar times a function whose values are `0` or
roots of unity of order dividing `2n`, for every `n` killing `A` and `B`. -/
theorem gadgetValue_torsion (W : WeightedHadamard A B) {e : A → B → ℂ} (he : IsUnitBichar e)
    {n : ℕ} (hA : ∀ a : A, n • a = 0) (hB : ∀ b : B, n • b = 0)
    (hM : W.matrix = Matrix.of e) (hl : ∀ r f, f ∈ W.left r → IsQuadraticMark f)
    (hr : ∀ r f, f ∈ W.right r → IsQuadraticMark f) {p q p' q' : ℕ} (occL : Fin p' → Fin p)
    (occR : Fin q' → Fin q) {T : (Fin p → A) × (Fin q → B) → ℂ} (hT : T ∈ gadgetValues W p q) :
    IsQuadraticMark (identifySlots occL occR T) ∧
      ∃ s : ℂ, s ≠ 0 ∧ ∀ xy, identifySlots occL occR T xy / s = 0 ∨
        (identifySlots occL occR T xy / s) ^ (2 * n) = 1 := by
  classical
  obtain ⟨VL, VR, E, _, _, _, lend, rend, wl, wr, hwl, hwr, rfl⟩ := hT
  have hmark : IsQuadraticMark (gadgetValue W.matrix lend rend wl wr) := by
    rw [hM]
    exact isQuadraticMark_gadgetValue he lend rend wl wr
      (fun v => (hwl v).elim fun r h => hl r _ h) (fun v => (hwr v).elim fun r h => hr r _ h)
  have hid := hmark.identifySlots occL occR
  exact ⟨hid, hid.exists_scale _ (kill_terminals hA hB p' q')⟩

/-- Weighted Hadamard matrices whose matrix is a unit bicharacter and whose weights are
quadratic marks have finite type. -/
theorem finiteType_of_unitBichar (W : WeightedHadamard A B) {e : A → B → ℂ} (he : IsUnitBichar e)
    (hM : W.matrix = Matrix.of e) (hl : ∀ r f, f ∈ W.left r → IsQuadraticMark f)
    (hr : ∀ r f, f ∈ W.right r → IsQuadraticMark f) : W.FiniteType := by
  intro p q p' q' occL occR _ _
  refine finite_lines_of_marks _ ?_ (Fintype.card A * Fintype.card B)
    (Nat.mul_pos Fintype.card_pos Fintype.card_pos) (kill_terminals kill_card_A kill_card_B p' q')
  rintro _ ⟨T, hT, rfl⟩
  exact (gadgetValue_torsion W he kill_card_A kill_card_B hM hl hr occL occR hT).1

end Gadgets

section CharacterTable

variable {A : Type*} [AddCommGroup A] [Fintype A] [DecidableEq A]

/-- A weighted Hadamard matrix on the character table of `A` is **of quadratic type**
when its matrix is the character table and every weight is a quadratic mark. -/
structure IsQuadraticType (W : WeightedHadamard A (AddChar A ℂ)) : Prop where
  matrix_eq : ∀ a χ, W.matrix a χ = χ a
  left_mark : ∀ r f, f ∈ W.left r → IsQuadraticMark f
  right_mark : ∀ r f, f ∈ W.right r → IsQuadraticMark f

omit [Fintype A] [DecidableEq A] in
/-- The exponent of `A` kills the characters of `A`. -/
theorem exponent_nsmul_addChar (χ : AddChar A ℂ) : AddMonoid.exponent A • χ = 0 := by
  ext a
  rw [AddChar.nsmul_apply, ← AddChar.map_nsmul_eq_pow, AddMonoid.exponent_nsmul_eq_zero,
    AddChar.map_zero_eq_one, AddChar.zero_apply]

/-- **Quadratic type gives finite type** (Lemma 11.3). For a weighted Hadamard
matrix of quadratic type on a finite abelian group `A` of exponent `e`, the nonzero values
of every gadget value, with any repetition of terminals, differ by roots of unity of order
dividing `2e`, and the weighted Hadamard matrix has finite type. -/
theorem IsQuadraticType.finiteType {W : WeightedHadamard A (AddChar A ℂ)}
    (hW : IsQuadraticType W) :
    (∀ {p q p' q' : ℕ} (occL : Fin p' → Fin p) (occR : Fin q' → Fin q)
      {T : (Fin p → A) × (Fin q → AddChar A ℂ) → ℂ}, T ∈ gadgetValues W p q →
        ∀ xy xy', identifySlots occL occR T xy ≠ 0 → identifySlots occL occR T xy' ≠ 0 →
          (identifySlots occL occR T xy / identifySlots occL occR T xy') ^
            (2 * AddMonoid.exponent A) = 1) ∧ W.FiniteType := by
  have hM : W.matrix = Matrix.of fun (a : A) (χ : AddChar A ℂ) => χ a := by
    ext a χ; exact hW.matrix_eq a χ
  refine ⟨fun occL occR T hT xy xy' h1 h2 => ?_,
    finiteType_of_unitBichar W isUnitBichar_characterTable hM hW.left_mark hW.right_mark⟩
  obtain ⟨-, s, hs, hval⟩ := gadgetValue_torsion W isUnitBichar_characterTable
    AddMonoid.exponent_nsmul_eq_zero exponent_nsmul_addChar hM hW.left_mark hW.right_mark
    occL occR hT
  have r1 := (hval xy).resolve_left (div_ne_zero h1 hs)
  have r2 := (hval xy').resolve_left (div_ne_zero h2 hs)
  have : identifySlots occL occR T xy / identifySlots occL occR T xy' =
      (identifySlots occL occR T xy / s) / (identifySlots occL occR T xy' / s) := by
    field_simp
  rw [this, div_pow, r1, r2, div_one]

end CharacterTable

end SymPlGH.Paper.QuadraticPhase
