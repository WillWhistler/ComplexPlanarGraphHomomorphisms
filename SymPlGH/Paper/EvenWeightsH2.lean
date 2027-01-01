module

public import SymPlGH.Paper.EvenWeightsClosure
public import SymPlGH.Paper.GadgetsConjugate

/-!
# Even weights: the gadgets of `H₂` with sides and no weight at the odd class

Let `𝒲` be the matrix `H₂ = ((-1)^{xy})` with sides, of period `2`, with the weight `1` at the
degree class `0` and no weight at the class `1`. Its gadgets are the plane bipartite graphs all
of whose inner vertices have even degree.

* **Partitions** (`mem_iff_of_mul`): a set of functions `Fin k → 𝔽₂` that contains the
  constant `1` and is closed under sums and products consists of the functions constant on the
  blocks of a partition.
* **The value at colour legs** (`value_eq_partition`): for a gadget whose terminals are rows of
  even degree, the value is a nonzero constant times the indicator of the colourings of the
  terminals constant on the blocks of a partition of the terminals. Summing the colour of each
  column gives `2` or `0`, so the value counts the admissible sets of rows with the given trace;
  these traces form a vector space, closed under products by the planar argument
  (`admissible_trace_mul`).
* **The least expectation is the identity** (`pinching_not_realisable`,
  `realisableExpectation_eq_id`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.EvenWeights

open PlanarCounting.Statement SymPlGH.Paper SymPlGH.Paper.OrderEight
open scoped BigOperators

set_option linter.unusedSectionVars false

/-! ### Partitions -/

section Partition

variable {k : ℕ}

/-- **A subalgebra of `𝔽₂^k` is the algebra of the functions constant on the blocks of a
partition**: for a set `S` containing `1` and closed under sums and products, with the relation
`i ~ j` when every member of `S` agrees at `i` and `j`, a function lies in `S` exactly when it is
constant on the classes. -/
theorem mem_iff_of_mul (S : Set (Fin k → ZMod 2)) (one : (1 : Fin k → ZMod 2) ∈ S)
    (add : ∀ x ∈ S, ∀ y ∈ S, x + y ∈ S) (mul : ∀ x ∈ S, ∀ y ∈ S, x * y ∈ S)
    (x : Fin k → ZMod 2) : x ∈ S ↔ ∀ i j, (∀ z ∈ S, z i = z j) → x i = x j := by
  constructor
  · intro hx i j h
    exact h x hx
  · intro hx
    classical
    -- a member of `S` that is `1` at `i` and `0` at `j`, for `i ≁ j`
    have sep : ∀ i j, ¬ (∀ z ∈ S, z i = z j) → ∃ z ∈ S, z i = 1 ∧ z j = 0 := by
      intro i j h
      push Not at h
      obtain ⟨z, hz, hne⟩ := h
      have cases : ∀ a b : ZMod 2, a ≠ b → (a = 1 ∧ b = 0) ∨ (a = 0 ∧ b = 1) := by decide
      rcases cases _ _ hne with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨z, hz, h1, h2⟩
      · refine ⟨z + 1, add _ hz _ one, ?_, ?_⟩
        · simp [h1]
        · simp only [Pi.add_apply, h2, Pi.one_apply]; decide
    have prod_mem : ∀ (T : Finset (Fin k)) (f : Fin k → Fin k → ZMod 2),
        (∀ j ∈ T, f j ∈ S) → (∏ j ∈ T, f j) ∈ S := by
      intro T f hf
      induction T using Finset.induction_on with
      | empty => simpa using one
      | insert a T ha ih =>
        rw [Finset.prod_insert ha]
        exact mul _ (hf a (Finset.mem_insert_self a T)) _
          (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))
    -- the indicator of the class of `i`
    let rel : Fin k → Fin k → Prop := fun i j => ∀ z ∈ S, z i = z j
    let w : Fin k → Fin k → Fin k → ZMod 2 := fun i j =>
      if h : rel i j then 1 else (sep i j h).choose
    have w_mem : ∀ i j, w i j ∈ S := by
      intro i j
      simp only [w]
      split_ifs with h
      · exact one
      · exact (sep i j h).choose_spec.1
    let e : Fin k → Fin k → ZMod 2 := fun i => ∏ j, w i j
    have e_mem : ∀ i, e i ∈ S := fun i => prod_mem _ _ fun j _ => w_mem i j
    have e_apply : ∀ i m, e i m = if rel i m then 1 else 0 := by
      intro i m
      simp only [e, Finset.prod_apply]
      split_ifs with hm
      · refine Finset.prod_eq_one fun j _ => ?_
        simp only [w]
        split_ifs with h
        · rfl
        · rw [← hm _ (sep i j h).choose_spec.1]
          exact (sep i j h).choose_spec.2.1
      · refine Finset.prod_eq_zero (Finset.mem_univ m) ?_
        simp only [w, dite_eq_right hm]
        exact (sep i m hm).choose_spec.2.2
    -- `x = 1 + ∏_{x i = 1} (1 + e i)`
    have key : x = 1 + ∏ i ∈ Finset.univ.filter (fun i => x i = 1), (1 + e i) := by
      funext m
      simp only [Pi.add_apply, Pi.one_apply, Finset.prod_apply, e_apply]
      by_cases hm : x m = 1
      · rw [Finset.prod_eq_zero (i := m) (by simp [hm])]
        · rw [hm, add_zero]
        · rw [ite_eq_left (fun z _ => rfl)]; decide
      · rw [Finset.prod_eq_one]
        · have : x m = 0 := by
            have := (by decide : ∀ a : ZMod 2, a ≠ 1 → a = 0)
            exact this _ hm
          rw [this]; decide
        · intro i hi
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
          rw [ite_eq_right (fun h => hm (by rw [← hx i m h]; exact hi)), add_zero]
    rw [key]
    exact add _ one _ (prod_mem _ _ fun i _ => add _ one _ (e_mem i))

end Partition

/-! ### Counting admissible sets -/

section Count

variable {k : ℕ} {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
variable (G : MultiGraph (Fin k ⊕ V) E) (side : Fin k ⊕ V → Fin 2) (s : Fin 2)

/-- The inner rows. -/
abbrev Rw := {v : V // side (.inr v) = s}

/-- The inner columns. -/
abbrev Cl := {v : V // ¬ side (.inr v) = s}

/-- The vector with the values `x` at the terminals, `y` at the inner rows and `0` at the
columns. -/
def fill (x : Fin k → ZMod 2) (y : Rw side s → ZMod 2) : Fin k ⊕ V → ZMod 2 :=
  Sum.elim x fun v => if h : side (.inr v) = s then y ⟨v, h⟩ else 0

/-- The number, modulo two, of the edges from `c` into `Z`. -/
def colSum (Z : Fin k ⊕ V → ZMod 2) (c : Fin k ⊕ V) : ZMod 2 :=
  ∑ e, ((if G.src e = c then Z (G.dst e) else 0) + (if G.dst e = c then Z (G.src e) else 0))

open scoped Classical in
/-- The values at the inner rows that, with `x` at the terminals, give an admissible vector. -/
def adm (x : Fin k → ZMod 2) : Finset (Rw side s → ZMod 2) :=
  Finset.univ.filter fun y => ∀ c : Cl side s, colSum G (fill side s x y) (.inr c.1) = 0

variable {G side s}

theorem fill_add (x x' : Fin k → ZMod 2) (y y' : Rw side s → ZMod 2) :
    fill side s (x + x') (y + y') = fill side s x y + fill side s x' y' := by
  funext u
  rcases u with t | v
  · rfl
  · simp only [fill, Sum.elim_inr, Pi.add_apply]
    split_ifs <;> simp

theorem colSum_add (Z Z' : Fin k ⊕ V → ZMod 2) (c : Fin k ⊕ V) :
    colSum G (Z + Z') c = colSum G Z c + colSum G Z' c := by
  simp only [colSum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  simp only [Pi.add_apply]
  split_ifs <;> ring

theorem isAdmissible_fill_iff (hterm : ∀ t, side (.inl t) = s) (x : Fin k → ZMod 2)
    (y : Rw side s → ZMod 2) :
    IsAdmissible G side s (fill side s x y) ↔ y ∈ adm G side s x := by
  classical
  simp only [adm, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro h c
    exact h.2 _ c.2
  · intro h
    refine ⟨fun u hu => ?_, fun u hu => ?_⟩
    · rcases u with t | v
      · exact absurd (hterm t) hu
      · simp [fill, hu]
    · rcases u with t | v
      · exact absurd (hterm t) hu
      · exact h ⟨v, hu⟩

theorem eq_fill_of_isAdmissible {Z : Fin k ⊕ V → ZMod 2} (h : IsAdmissible G side s Z) :
    Z = fill side s (fun t => Z (.inl t)) (fun r => Z (.inr r.1)) := by
  funext u
  rcases u with t | v
  · rfl
  · simp only [fill, Sum.elim_inr]
    split_ifs with hv
    · rfl
    · exact h.1 _ hv

/-- The traces of admissible vectors. -/
def traces (G : MultiGraph (Fin k ⊕ V) E) (side : Fin k ⊕ V → Fin 2) (s : Fin 2) :
    Set (Fin k → ZMod 2) :=
  {x | (adm G side s x).Nonempty}

open scoped Classical in
/-- In a fibre over a trace there are as many admissible vectors as over `0`. -/
theorem card_adm (x : Fin k → ZMod 2) :
    (adm G side s x).card = if x ∈ traces G side s then (adm G side s 0).card else 0 := by
  classical
  split_ifs with hx
  · obtain ⟨y₀, hy₀⟩ := hx
    have h0 : ∀ c : Cl side s, colSum G (fill side s x y₀) (.inr c.1) = 0 := by
      simpa [adm] using hy₀
    refine Finset.card_nbij' (fun y => y - y₀) (fun y => y + y₀) ?_ ?_ ?_ ?_
    · intro y hy
      simp only [adm, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hy ⊢
      intro c
      have e : fill side s 0 (y - y₀) = fill side s x y + fill side s x y₀ := by
        rw [← fill_add]
        congr 1
        · funext t; simp [CharTwo.add_self_eq_zero]
        · funext r; simp [sub_eq_add_neg]
      rw [e, colSum_add, hy c, h0 c, add_zero]
    · intro y hy
      simp only [adm, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hy ⊢
      intro c
      have e : fill side s x (y + y₀) = fill side s 0 y + fill side s x y₀ := by
        rw [← fill_add, zero_add]
      rw [e, colSum_add, hy c, h0 c, add_zero]
    · intro y _; simp
    · intro y _; simp
  · rw [Finset.card_eq_zero]
    exact Finset.not_nonempty_iff_eq_empty.mp hx

variable (hbip : ∀ e, side (G.src e) ≠ side (G.dst e)) (hterm : ∀ t, side (.inl t) = s)
  (heven : ∀ u, Even (vertexDegree G u))

include hbip hterm heven in
theorem traces_mul (hG : Nonempty (TerminalDrawing G)) {x₁ x₂ : Fin k → ZMod 2}
    (h₁ : x₁ ∈ traces G side s) (h₂ : x₂ ∈ traces G side s) : x₁ * x₂ ∈ traces G side s := by
  obtain ⟨y₁, hy₁⟩ := h₁
  obtain ⟨y₂, hy₂⟩ := h₂
  obtain ⟨Z, hZ, hτ⟩ := admissible_trace_mul G hG side s hbip hterm heven
    ((isAdmissible_fill_iff hterm _ _).mpr hy₁) ((isAdmissible_fill_iff hterm _ _).mpr hy₂)
  refine ⟨fun r => Z (.inr r.1), ?_⟩
  have hx : (fun t => Z (.inl t)) = x₁ * x₂ := funext fun t => hτ t
  rw [← isAdmissible_fill_iff hterm, ← hx, ← eq_fill_of_isAdmissible hZ]
  exact hZ

theorem traces_add {x₁ x₂ : Fin k → ZMod 2} (h₁ : x₁ ∈ traces G side s)
    (h₂ : x₂ ∈ traces G side s) : x₁ + x₂ ∈ traces G side s := by
  classical
  obtain ⟨y₁, hy₁⟩ := h₁
  obtain ⟨y₂, hy₂⟩ := h₂
  refine ⟨y₁ + y₂, ?_⟩
  simp only [adm, Finset.mem_filter, Finset.mem_univ, true_and] at hy₁ hy₂ ⊢
  intro c
  rw [fill_add, colSum_add, hy₁ c, hy₂ c, add_zero]

include hbip hterm heven in
theorem one_mem_traces : (1 : Fin k → ZMod 2) ∈ traces G side s := by
  classical
  refine ⟨1, ?_⟩
  simp only [adm, Finset.mem_filter, Finset.mem_univ, true_and]
  intro c
  have hc : ¬ side (.inr c.1) = s := c.2
  have deg := (ZMod.natCast_eq_zero_iff_even).mpr (heven (.inr c.1))
  rw [vertexDegree_eq_sum, Nat.cast_sum] at deg
  rw [← deg, colSum]
  refine Finset.sum_congr rfl fun e _ => ?_
  have row : ∀ u, ¬ side u = s → ∀ e, (G.src e = u → fill side s 1 1 (G.dst e) = 1) ∧
      (G.dst e = u → fill side s 1 1 (G.src e) = 1) := by
    intro u hu e
    constructor
    · intro h
      have hd : side (G.dst e) = s := (fin_two_ne_iff (hbip e).symm).mpr (h ▸ hu)
      rcases hdst : G.dst e with t | v
      · rfl
      · rw [hdst] at hd; simp [fill, hd]
    · intro h
      have hd : side (G.src e) = s := (fin_two_ne_iff (hbip e)).mpr (h ▸ hu)
      rcases hsrc : G.src e with t | v
      · rfl
      · rw [hsrc] at hd; simp [fill, hd]
  push_cast
  congr 1
  · split_ifs with h
    · exact (row _ hc e).1 h
    · rfl
  · split_ifs with h
    · exact (row _ hc e).2 h
    · rfl

/-! ### The sum over the columns -/

/-- The sign `(-1)^z` of a bit. -/
def chi (z : ZMod 2) : ℂ := if z = 0 then 1 else -1

theorem zmod_two_cases : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide

theorem chi_add (a b : ZMod 2) : chi (a + b) = chi a * chi b := by
  rcases zmod_two_cases a with rfl | rfl <;> rcases zmod_two_cases b with rfl | rfl <;>
    simp [chi, show (1 + 1 : ZMod 2) = 0 from rfl]

theorem chi_sum {ι : Type} (T : Finset ι) (f : ι → ZMod 2) :
    chi (∑ i ∈ T, f i) = ∏ i ∈ T, chi (f i) := by
  classical
  induction T using Finset.induction_on with
  | empty => simp [chi]
  | insert a T ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, chi_add, ih]

theorem sum_chi_mul (N : ZMod 2) : ∑ b : ZMod 2, chi (b * N) = if N = 0 then 2 else 0 := by
  rw [show (Finset.univ : Finset (ZMod 2)) = {0, 1} from by decide,
    Finset.sum_pair (by decide : (0 : ZMod 2) ≠ 1)]
  rcases zmod_two_cases N with rfl | rfl <;> simp [chi]
  norm_num

include hbip hterm in
/-- One edge, read at its column end. -/
theorem edge_term (x : Fin k → ZMod 2) (yr : Rw side s → ZMod 2) (yc : Cl side s → ZMod 2)
    (e : E) :
    ∑ c : Cl side s, yc c * ((if G.src e = .inr c.1 then fill side s x yr (G.dst e) else 0) +
        (if G.dst e = .inr c.1 then fill side s x yr (G.src e) else 0)) =
      Sum.elim x ((Equiv.piEquivPiSubtypeProd (fun v => side (.inr v) = s) fun _ => ZMod 2).symm
          (yr, yc)) (G.src e) *
        Sum.elim x ((Equiv.piEquivPiSubtypeProd (fun v => side (.inr v) = s) fun _ => ZMod 2).symm
          (yr, yc)) (G.dst e) := by
  classical
  set Y := Sum.elim x ((Equiv.piEquivPiSubtypeProd (fun v => side (.inr v) = s) fun _ => ZMod 2).symm
    (yr, yc))
  have rowY : ∀ u, side u = s → Y u = fill side s x yr u := by
    intro u hu
    rcases u with t | v
    · rfl
    · simp [Y, fill, hu, Equiv.piEquivPiSubtypeProd]
  have colY : ∀ (v : V) (hv : ¬ side (.inr v) = s), Y (.inr v) = yc ⟨v, hv⟩ := by
    intro v hv
    simp [Y, Equiv.piEquivPiSubtypeProd, hv]
  have notcol : ∀ u, side u = s → ∀ c : Cl side s, u ≠ .inr c.1 := by
    intro u hu c h
    exact c.2 (h ▸ hu)
  by_cases hs : side (G.src e) = s
  · have hd : ¬ side (G.dst e) = s := fun h => hbip e (hs.trans h.symm)
    rcases hdst : G.dst e with t | d
    · exact absurd (hterm t) (hdst ▸ hd)
    · have hd' : ¬ side (.inr d) = s := hdst ▸ hd
      rw [Finset.sum_eq_single (⟨d, hd'⟩ : Cl side s)]
      · rw [ite_eq_right (notcol _ hs _), ite_eq_left rfl, zero_add, rowY _ hs, colY d hd']
        ring
      · intro c _ hc
        rw [ite_eq_right (notcol _ hs _), ite_eq_right (fun h => hc (Subtype.ext
          (Sum.inr.inj h).symm)), add_zero, mul_zero]
      · simp
  · have hd : side (G.dst e) = s := (fin_two_ne_iff (hbip e).symm).mpr hs
    rcases hsrc : G.src e with t | d
    · exact absurd (hterm t) (hsrc ▸ hs)
    · have hd' : ¬ side (.inr d) = s := hsrc ▸ hs
      rw [Finset.sum_eq_single (⟨d, hd'⟩ : Cl side s)]
      · rw [ite_eq_right (notcol _ hd _), ite_eq_left rfl, add_zero, rowY _ hd, colY d hd']
      · intro c _ hc
        rw [ite_eq_right (notcol _ hd _), ite_eq_right (fun h => hc (Subtype.ext
          (Sum.inr.inj h).symm)), add_zero, mul_zero]
      · simp

include hbip hterm in
/-- **Summing the colours of the columns**: the sum over all colourings of the inner vertices of
the product of the signs on the edges is `2 ^ (number of columns)` times the number of
admissible vectors with the given values at the terminals. -/
theorem sum_chi_eq (x : Fin k → ZMod 2) :
    ∑ y : V → ZMod 2, ∏ e, chi (Sum.elim x y (G.src e) * Sum.elim x y (G.dst e)) =
      2 ^ Fintype.card (Cl side s) * (adm G side s x).card := by
  classical
  let eqv := Equiv.piEquivPiSubtypeProd (fun v => side (.inr v) = s) fun _ => ZMod 2
  rw [← eqv.symm.sum_comp, Fintype.sum_prod_type]
  have step : ∀ (yr : Rw side s → ZMod 2) (yc : Cl side s → ZMod 2),
      ∏ e, chi (Sum.elim x (eqv.symm (yr, yc)) (G.src e) * Sum.elim x (eqv.symm (yr, yc)) (G.dst e)) =
        ∏ c : Cl side s, chi (yc c * colSum G (fill side s x yr) (.inr c.1)) := by
    intro yr yc
    rw [← chi_sum, ← chi_sum]
    congr 1
    simp only [colSum, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun e _ => (edge_term hbip hterm x yr yc e).symm
  simp only [step]
  have step2 : ∀ yr : Rw side s → ZMod 2,
      ∑ yc : Cl side s → ZMod 2, ∏ c : Cl side s, chi (yc c * colSum G (fill side s x yr) (.inr c.1)) =
        if yr ∈ adm G side s x then 2 ^ Fintype.card (Cl side s) else 0 := by
    intro yr
    have e := (Fintype.prod_sum
      (fun (c : Cl side s) (b : ZMod 2) => chi (b * colSum G (fill side s x yr) (.inr c.1)))).symm
    refine e.trans ?_
    simp only [sum_chi_mul]
    rw [Fintype.prod_ite_zero, Finset.prod_const, Finset.card_univ]
    simp [adm]
  simp only [step2]
  rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_comm]

end Count

/-! ### The weighted Hadamard matrix `H₂` with even weights -/

section Weighted

/-- The symmetric Hadamard matrix `H₂ = ((-1)^{xy})` on `Fin 2`. -/
def h2 : Matrix (Fin 2) (Fin 2) ℂ := fun a b => if a = 1 ∧ b = 1 then -1 else 1

/-- The colours `Fin 2` read as bits. -/
abbrev bit : Fin 2 ≃+* ZMod 2 := ZMod.finEquiv 2

theorem h2_eq_chi (a b : Fin 2) : h2 a b = chi (bit a * bit b) := by
  fin_cases a <;> fin_cases b <;> simp [h2, chi]

/-- The weighted Hadamard matrix `H₂` with sides, of period `2`, with the weight `1` at the
degree class `0` and no weight at the class `1`. -/
structure IsEvenH2 (W : WeightedHadamard 2 2) : Prop where
  core : ∀ a b, W.core a b = h2 a b
  one_only : ∀ s r w, w ∈ W.weights s r → w = fun _ => 1
  odd_empty : ∀ s, W.weights s 1 = ∅

variable {W : WeightedHadamard 2 2} (hW : IsEvenH2 W) {k : ℕ}

include hW in
/-- **Every inner vertex of a gadget of the even `H₂` has even degree.** -/
theorem even_inner (Ψ : WeightedGadget W k) (v : Ψ.V) : Even (vertexDegree Ψ.graph (.inr v)) := by
  have h := Ψ.weight_mem v
  rw [← ZMod.natCast_eq_zero_iff_even]
  rcases zmod_two_cases (vertexDegree Ψ.graph (.inr v) : ZMod 2) with h0 | h1
  · exact h0
  · rw [h1, hW.odd_empty] at h
    exact h.elim

open scoped Classical in
include hW in
/-- **The value of a gadget of the even `H₂` at colour legs**: if its edges join the two sides
and its terminals are on the side `s`, the value at colours `α` of the terminals is
`2 ^ (number of columns)` times the number of admissible vectors with the bits of `α` at the
terminals. -/
theorem value_eq_card (Ψ : WeightedGadget W k) (s : Fin 2)
    (hbip : ∀ e, Ψ.side (Ψ.graph.src e) ≠ Ψ.side (Ψ.graph.dst e))
    (hterm : ∀ t, Ψ.side (.inl t) = s) (α : Fin k → Fin 2) :
    Ψ.value α = 2 ^ Fintype.card (Cl Ψ.side s) * (adm Ψ.graph Ψ.side s (bit ∘ α)).card := by
  classical
  rw [← sum_chi_eq hbip hterm]
  unfold WeightedGadget.value
  have hw : ∀ v, Ψ.weight v = fun _ => 1 := fun v => hW.one_only _ _ _ (Ψ.weight_mem v)
  have hread : ∀ s s' a b, W.read s s' a b = h2 a b := by
    intro s s' a b
    unfold WeightedHadamard.read
    split_ifs
    · rw [hW.core]; simp only [h2, and_comm]
    · exact hW.core a b
  let eqv : (Ψ.V → Fin 2) ≃ (Ψ.V → ZMod 2) := Equiv.arrowCongr (Equiv.refl _) bit.toEquiv
  refine Fintype.sum_equiv eqv _ _ fun β => ?_
  simp only [hw, Finset.prod_const_one, one_mul, hread, h2_eq_chi]
  refine Finset.prod_congr rfl fun e _ => ?_
  congr 2

open scoped Classical in
include hW in
/-- **The value of a gadget of the even `H₂` at colour legs is a multiple of the indicator of
the colourings constant on the blocks of a partition of the legs.** For a plane gadget whose
edges join the two sides and whose terminals are rows of even degree, there are an equivalence
relation `r` on the terminals and a nonzero `c` such that the value at `α` is `c` if `α` is
constant on the classes of `r` and `0` otherwise. -/
theorem value_eq_partition (Ψ : WeightedGadget W k) (s : Fin 2)
    (hbip : ∀ e, Ψ.side (Ψ.graph.src e) ≠ Ψ.side (Ψ.graph.dst e))
    (hterm : ∀ t, Ψ.side (.inl t) = s) (hleg : ∀ t, Even (vertexDegree Ψ.graph (.inl t))) :
    ∃ (r : Setoid (Fin k)) (c : ℂ), c ≠ 0 ∧
      ∀ α, Ψ.value α = if ∀ i j, r i j → α i = α j then c else 0 := by
  classical
  have heven : ∀ u, Even (vertexDegree Ψ.graph u) := by
    rintro (t | v)
    · exact hleg t
    · exact even_inner hW Ψ v
  let S := traces Ψ.graph Ψ.side s
  have one := one_mem_traces hbip hterm heven
  have add : ∀ x ∈ S, ∀ y ∈ S, x + y ∈ S := fun x hx y hy => traces_add hx hy
  have mul : ∀ x ∈ S, ∀ y ∈ S, x * y ∈ S := fun x hx y hy =>
    traces_mul hbip hterm heven Ψ.drawing hx hy
  let r : Setoid (Fin k) :=
    { r := fun i j => ∀ z ∈ S, z i = z j
      iseqv := ⟨fun _ _ _ => rfl, fun h z hz => (h z hz).symm,
        fun h h' z hz => (h z hz).trans (h' z hz)⟩ }
  have hzero : (0 : Fin k → ZMod 2) ∈ S := by
    have := add 1 one 1 one
    rwa [show (1 : Fin k → ZMod 2) + 1 = 0 from funext fun _ => rfl] at this
  refine ⟨r, 2 ^ Fintype.card (Cl Ψ.side s) * (adm Ψ.graph Ψ.side s 0).card, ?_, fun α => ?_⟩
  · refine mul_ne_zero (pow_ne_zero _ two_ne_zero) ?_
    exact_mod_cast (Finset.card_pos.mpr hzero).ne'
  · rw [value_eq_card hW Ψ s hbip hterm, card_adm]
    have iff : bit ∘ α ∈ S ↔ ∀ i j, r i j → α i = α j := by
      rw [mem_iff_of_mul S one add mul]
      exact ⟨fun h i j hij => bit.injective (h i j hij), fun h i j hij => by
        simp only [Function.comp_apply, h i j hij]⟩
    by_cases h : ∀ i j, r i j → α i = α j
    · rw [ite_eq_left (iff.mpr h), ite_eq_left h]
    · rw [ite_eq_right (fun h' => h (iff.mp h')), ite_eq_right h]
      simp

/-! ### Four legs: the least expectation is the identity -/

/-- The tensor of the map `Y ↦ P₀ Y P₀ + P₁ Y P₁` at its legs `(y₁, y₂, x₂, x₁)`:
`½ [y₁ + y₂ + x₂ + x₁ even]`. -/
def pinching (α : Fin 4 → Fin 2) : ℂ :=
  if bit (α 0) + bit (α 1) + bit (α 2) + bit (α 3) = 0 then 1 / 2 else 0

/-- The map on matrices of a four-leg gadget, scaled by `λ`: legs `(y₁, y₂, x₂, x₁)`. -/
def legMap (Ψ : WeightedGadget W 4) (lam : ℂ) (Y : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  fun y₁ y₂ => lam * ∑ x₁, ∑ x₂, Ψ.value ![y₁, y₂, x₂, x₁] * Y x₁ x₂

/-- A constant-or-zero value that vanishes at a colouring: the colouring separates two legs of
one class. -/
theorem exists_sep {r : Setoid (Fin 4)} {α : Fin 4 → Fin 2} (h : ¬ ∀ i j, r i j → α i = α j) :
    ∃ i j, r i j ∧ α i ≠ α j := by
  push Not at h
  obtain ⟨i, j, h1, h2⟩ := h
  exact ⟨i, j, h1, h2⟩

open scoped Classical in
include hW in
/-- **The pinching is not realisable** for the even `H₂`: no plane gadget whose edges join the
two sides and whose four terminals are rows of even degree has a value proportional to the tensor
of `Y ↦ P₀ Y P₀ + P₁ Y P₁`. -/
theorem pinching_not_realisable (Ψ : WeightedGadget W 4) (s : Fin 2)
    (hbip : ∀ e, Ψ.side (Ψ.graph.src e) ≠ Ψ.side (Ψ.graph.dst e))
    (hterm : ∀ t, Ψ.side (.inl t) = s) (hleg : ∀ t, Even (vertexDegree Ψ.graph (.inl t)))
    (lam : ℂ) (hlam : lam ≠ 0) : ¬ ∀ α, Ψ.value α = lam * pinching α := by
  intro h
  obtain ⟨r, c, hc, hv⟩ := value_eq_partition hW Ψ s hbip hterm hleg
  have nz : ∀ α, pinching α ≠ 0 → ∀ i j, r i j → α i = α j := by
    intro α hα
    by_contra hn
    have := h α
    rw [hv, ite_eq_right hn] at this
    exact mul_ne_zero hlam hα this.symm
  have p1 : ∀ i j, r i j → (![1, 1, 0, 0] : Fin 4 → Fin 2) i = ![1, 1, 0, 0] j :=
    nz _ (by simp [pinching]; decide)
  have p2 : ∀ i j, r i j → (![1, 0, 1, 0] : Fin 4 → Fin 2) i = ![1, 0, 1, 0] j :=
    nz _ (by simp [pinching]; decide)
  have p3 : ∀ i j, r i j → (![1, 0, 0, 1] : Fin 4 → Fin 2) i = ![1, 0, 0, 1] j :=
    nz _ (by simp [pinching]; decide)
  have disc : ∀ i j, r i j → i = j := by
    intro i j hij
    have a := p1 i j hij
    have b := p2 i j hij
    have d := p3 i j hij
    fin_cases i <;> fin_cases j <;> simp_all
  have := h ![1, 0, 0, 0]
  rw [hv, ite_eq_left (fun i j hij => by rw [disc i j hij])] at this
  apply hc
  rw [this]
  simp [pinching]

theorem classes_iff (r : Setoid (Fin 4)) {p q u w : Fin 4} (hpq : r p q) (huw : r u w)
    (hall : ∀ i j, r i j → i = j ∨ (i = p ∧ j = q) ∨ (i = q ∧ j = p) ∨ (i = u ∧ j = w) ∨
      (i = w ∧ j = u)) (α : Fin 4 → Fin 2) :
    (∀ i j, r i j → α i = α j) ↔ α p = α q ∧ α u = α w := by
  constructor
  · intro hp; exact ⟨hp p q hpq, hp u w huw⟩
  · rintro ⟨a, b⟩ i j hij
    rcases hall i j hij with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [h]
    · exact a
    · exact a.symm
    · exact b
    · exact b.symm

theorem classes_all (r : Setoid (Fin 4)) {p q u w : Fin 4}
    (hne : ∀ i j, ¬ (i = j ∨ (i = p ∧ j = q) ∨ (i = q ∧ j = p) ∨ (i = u ∧ j = w) ∨
      (i = w ∧ j = u)) → ¬ r i j) :
    ∀ i j, r i j → i = j ∨ (i = p ∧ j = q) ∨ (i = q ∧ j = p) ∨ (i = u ∧ j = w) ∨
      (i = w ∧ j = u) := fun i j h => by
  by_contra hc
  exact hne i j hc h

/-- **A realisable expectation on the colour wire**, for the even `H₂`: a plane gadget with four
terminals, rows of even degree, edges joining the two sides, and a scalar `λ`, whose map on
matrices fixes the identity and the all-ones matrix and is idempotent (as the orthogonal
projection onto an algebra containing both is). -/
structure IsRealisableExpectation (Ψ : WeightedGadget W 4) (s : Fin 2) (lam : ℂ) : Prop where
  bip : ∀ e, Ψ.side (Ψ.graph.src e) ≠ Ψ.side (Ψ.graph.dst e)
  term : ∀ t, Ψ.side (.inl t) = s
  leg : ∀ t, Even (vertexDegree Ψ.graph (.inl t))
  fix_one : legMap Ψ lam 1 = 1
  fix_ones : legMap Ψ lam (Matrix.of fun _ _ => 1) = Matrix.of fun _ _ => 1
  idem : ∀ Y, legMap Ψ lam (legMap Ψ lam Y) = legMap Ψ lam Y

open scoped Classical in
include hW in
/-- **For the even `H₂` the least expectation is the identity map**: every realisable
expectation on the colour wire is the identity. Hence the algebra `𝒜` consists of the multiples
of the identity, and the colour wire has one label. -/
theorem realisableExpectation_eq_id (Ψ : WeightedGadget W 4) (s : Fin 2) (lam : ℂ)
    (hE : IsRealisableExpectation Ψ s lam) (Y : Matrix (Fin 2) (Fin 2) ℂ) :
    legMap Ψ lam Y = Y := by
  obtain ⟨r, c, hc, hv⟩ := value_eq_partition hW Ψ s hE.bip hE.term hE.leg
  let P : (Fin 4 → Fin 2) → Prop := fun α => ∀ i j, r i j → α i = α j
  have val : ∀ α, Ψ.value α = if P α then c else 0 := hv
  have entry : ∀ (Y : Matrix (Fin 2) (Fin 2) ℂ) y₁ y₂, legMap Ψ lam Y y₁ y₂ =
      lam * (Ψ.value ![y₁, y₂, 0, 0] * Y 0 0 + Ψ.value ![y₁, y₂, 1, 0] * Y 0 1 +
        (Ψ.value ![y₁, y₂, 0, 1] * Y 1 0 + Ψ.value ![y₁, y₂, 1, 1] * Y 1 1)) := by
    intro Y y₁ y₂
    simp only [legMap, Fin.sum_univ_two]
  have one00 := congrFun (congrFun hE.fix_one 0) 0
  have one01 := congrFun (congrFun hE.fix_one 0) 1
  have J00 := congrFun (congrFun hE.fix_ones 0) 0
  have J01 := congrFun (congrFun hE.fix_ones 0) 1
  rw [entry] at one00 one01 J00 J01
  simp only [Matrix.of_apply, Matrix.one_apply_eq, Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
    Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0), mul_one, mul_zero, add_zero,
    zero_add] at one00 one01 J00 J01
  have hlam : lam ≠ 0 := by rintro rfl; simp at one00
  -- the value at a colouring is `c` or `0`
  have cases : ∀ α, Ψ.value α = c ∨ Ψ.value α = 0 := by
    intro α; rw [val]; split_ifs <;> simp
  have zero_of_sum : ∀ α β, Ψ.value α + Ψ.value β = 0 → Ψ.value α = 0 ∧ Ψ.value β = 0 := by
    intro α β h
    rcases cases α with ha | ha <;> rcases cases β with hb | hb
    · rw [ha, hb, ← two_mul] at h; exact absurd h (mul_ne_zero two_ne_zero hc)
    · rw [ha, hb, add_zero] at h; exact absurd h hc
    · rw [ha, hb, zero_add] at h; exact absurd h hc
    · exact ⟨ha, hb⟩
  have notP : ∀ α, Ψ.value α = 0 → ¬ P α := by
    intro α h hp
    rw [val, ite_eq_left hp] at h
    exact hc h
  have isP : ∀ α, Ψ.value α ≠ 0 → P α := by
    intro α h
    by_contra hp
    rw [val, ite_eq_right hp] at h
    exact h rfl
  -- (0, 0, 1, 0) and (0, 0, 0, 1)
  have off : Ψ.value ![0, 0, 1, 0] + Ψ.value ![0, 0, 0, 1] = 0 := by
    have : lam * (Ψ.value ![0, 0, 1, 0] + Ψ.value ![0, 0, 0, 1]) = 0 := by
      linear_combination J00 - one00
    exact (mul_eq_zero.mp this).resolve_left hlam
  obtain ⟨z1, z2⟩ := zero_of_sum _ _ off
  have diag : Ψ.value ![0, 1, 0, 0] + Ψ.value ![0, 1, 1, 1] = 0 :=
    (mul_eq_zero.mp one01).resolve_left hlam
  obtain ⟨z3, z4⟩ := zero_of_sum _ _ diag
  -- legs `0` and `1` lie in different classes
  have n01 : ¬ r 0 1 := by
    intro h01
    have nz : ∃ α : Fin 4 → Fin 2, α 0 = 0 ∧ α 1 = 1 ∧ Ψ.value α ≠ 0 := by
      by_contra hn
      push Not at hn
      have e : ∀ x₂ x₁ : Fin 2, Ψ.value ![0, 1, x₂, x₁] = 0 := fun x₂ x₁ => hn _ rfl rfl
      rw [e, e, e, e] at J01
      simp at J01
    obtain ⟨α, h0, h1, hα⟩ := nz
    have := isP α hα 0 1 h01
    rw [h0, h1] at this
    exact absurd this (by decide)
  have sep : ∀ α, Ψ.value α = 0 → ∃ i j, r i j ∧ α i ≠ α j := fun α h => exists_sep (notP α h)
  have symm : ∀ {i j}, r i j → r j i := fun h => r.iseqv.symm h
  have trans : ∀ {i j l}, r i j → r j l → r i l := fun h h' => r.iseqv.trans h h'
  -- every leg shares its class with another leg
  have l0 : r 0 2 ∨ r 0 3 := by
    obtain ⟨i, j, hij, hne⟩ := sep _ z4
    fin_cases i <;> fin_cases j <;> simp at hne <;> first
      | exact absurd hij n01 | exact absurd (symm hij) n01 | (left; assumption)
      | (right; assumption) | (left; exact symm hij) | (right; exact symm hij)
  have l1 : r 1 2 ∨ r 1 3 := by
    obtain ⟨i, j, hij, hne⟩ := sep _ z3
    fin_cases i <;> fin_cases j <;> simp at hne <;> first
      | exact absurd hij n01 | exact absurd (symm hij) n01 | (left; assumption)
      | (right; assumption) | (left; exact symm hij) | (right; exact symm hij)
  -- the classes are `{0, 3}` and `{1, 2}`
  have r03 : r 0 3 ∧ r 1 2 := by
    rcases l1 with h12 | h13
    · rcases l0 with h02 | h03
      · exact absurd (trans h02 (symm h12)) n01
      · exact ⟨h03, h12⟩
    · rcases l0 with h02 | h03
      · -- the classes `{0, 2}` and `{1, 3}`: the map is the transpose, not idempotent
        exfalso
        have n03 : ¬ r 0 3 := fun h => n01 (trans h (symm h13))
        have n12 : ¬ r 1 2 := fun h => n01 (trans h02 (symm h))
        have n23 : ¬ r 2 3 := fun h => n01 (trans h02 (trans h (symm h13)))
        have hall := classes_all r (p := 0) (q := 2) (u := 1) (w := 3) (by
          intro i j hc hij
          fin_cases i <;> fin_cases j <;> simp at hc <;> first
            | exact n01 hij | exact n01 (symm hij) | exact n03 hij | exact n03 (symm hij)
            | exact n12 hij | exact n12 (symm hij) | exact n23 hij | exact n23 (symm hij))
        have Pt : ∀ α : Fin 4 → Fin 2, P α ↔ α 0 = α 2 ∧ α 1 = α 3 :=
          classes_iff r h02 h13 hall
        have v : ∀ y₁ y₂ x₂ x₁ : Fin 2, Ψ.value ![y₁, y₂, x₂, x₁] =
            if y₁ = x₂ ∧ y₂ = x₁ then c else 0 := by
          intro y₁ y₂ x₂ x₁
          rw [val]
          exact if_congr (Pt _) rfl rfl
        have lc : lam * c = 1 := by
          rw [v, v] at one00; simpa using one00
        let Y₀ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun a b => if a = 0 ∧ b = 1 then 1 else 0
        have eY : legMap Ψ lam Y₀ = Matrix.of fun a b => if a = 1 ∧ b = 0 then 1 else 0 := by
          ext y₁ y₂
          rw [entry]
          fin_cases y₁ <;> fin_cases y₂ <;> simp [v, Y₀, lc]
        have eY2 := congrFun (congrFun (hE.idem Y₀) 0) 1
        rw [eY, entry] at eY2
        have : lam * c = 0 := by simpa [v] using eY2
        rw [lc] at this
        exact one_ne_zero this
      · exact absurd (trans h03 (symm h13)) n01
  obtain ⟨h03, h12⟩ := r03
  have n02 : ¬ r 0 2 := fun h => n01 (trans h (symm h12))
  have n13 : ¬ r 1 3 := fun h => n01 (symm (trans h (symm h03)))
  have n23 : ¬ r 2 3 := fun h => n02 (trans h03 (symm h))
  have hall := classes_all r (p := 0) (q := 3) (u := 1) (w := 2) (by
    intro i j hc hij
    fin_cases i <;> fin_cases j <;> simp at hc <;> first
      | exact n01 hij | exact n01 (symm hij) | exact n02 hij | exact n02 (symm hij)
      | exact n13 hij | exact n13 (symm hij) | exact n23 hij | exact n23 (symm hij))
  have Pid : ∀ α : Fin 4 → Fin 2, P α ↔ α 0 = α 3 ∧ α 1 = α 2 :=
    classes_iff r h03 h12 hall
  have v : ∀ y₁ y₂ x₂ x₁ : Fin 2, Ψ.value ![y₁, y₂, x₂, x₁] =
      if y₁ = x₁ ∧ y₂ = x₂ then c else 0 := by
    intro y₁ y₂ x₂ x₁
    rw [val]
    exact if_congr (Pid _) rfl rfl
  have lc : lam * c = 1 := by
    rw [v, v] at one00; simpa using one00
  funext y₁ y₂
  rw [entry]
  fin_cases y₁ <;> fin_cases y₂ <;> simp [v] <;> rw [← mul_assoc, lc, one_mul]

end Weighted

end SymPlGH.Paper.EvenWeights
