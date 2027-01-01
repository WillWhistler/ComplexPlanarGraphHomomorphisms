module

public import SymPlGH.Algebra.SuperPoly.Model
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Data.List.Sort

/-!
# Products of variables in the free graded-commutative algebra

For a tuple `v` of variables, the product `v₁ v₂ ⋯ vₙ` in `FreeSuper X` is a unit multiple of the basis
vector `X^p e_S` of its exponents when no odd variable occurs twice, and zero otherwise (`prodGen_eq`).
The exponents of a tuple are its variable counts (`monoIdx`); tuples with equal counts differ by a
permutation of the positions (`exists_perm_of_varCount`), every basis vector is the product of a tuple
whose classes are sorted (`exists_tuple_of_index`), and the class multidegree of the basis vector of a
tuple is its count of classes (`basisDeg_monoIdx`).

These are the facts about ordered monomials used in Lemma 15.24.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Algebra.SuperPoly

open MvPolynomial

variable (X : SuperVars)

/-- The number of occurrences of a variable in a tuple. -/
def varCount {n : ℕ} (v : Fin n → X.V) (w : X.V) : ℕ := (List.ofFn v).count w

/-- No odd variable occurs twice. -/
def OddNodup {n : ℕ} (v : Fin n → X.V) : Prop := ∀ w, X.deg w = 1 → varCount X v w ≤ 1

/-- The basis index of the exponents of a tuple: the counts of the even variables and the set of the
odd variables that occur. -/
def monoIdx {n : ℕ} (v : Fin n → X.V) : (EvenVar X →₀ ℕ) × Finset (OddVar X) :=
  (Finsupp.equivFunOnFinite.symm fun e => varCount X v e.1,
    Finset.univ.filter fun o : OddVar X => varCount X v o.1 ≠ 0)

/-- The product of the variables of a tuple in position order. -/
def prodGen {n : ℕ} (v : Fin n → X.V) : FreeSuper X :=
  (List.ofFn fun i => gen X (v i)).prod

variable {X}

attribute [local instance] oddOrder

/-- An odd generator is the odd basis monomial of its singleton. -/
theorem gen_odd_eq_oddBasis (o : OddVar X) : gen X o.1 = oddBasis X {o} := by
  rw [gen_of_odd X o.2, oddBasis_eq_prod, Finset.sort_singleton]
  simp

/-- Multiplying a basis element by an even generator raises its exponent at that variable by one. -/
theorem gen_mul_freeBasis_even (e : EvenVar X) (q : EvenVar X →₀ ℕ) (S : Finset (OddVar X)) :
    gen X e.1 * freeBasis X (q, S) = freeBasis X (q + Finsupp.single e 1, S) := by
  rw [gen_of_even X e.2, freeBasis_apply, freeBasis_apply, Algebra.smul_def, Algebra.smul_def,
    ← mul_assoc, ← map_mul]
  congr 2
  rw [show (MvPolynomial.X ⟨e.1, e.2⟩ : EvenPoly X) = monomial (Finsupp.single e 1) 1 from rfl,
    monomial_mul_monomial, one_mul, add_comm]

/-- Multiplying a basis element by an odd generator already present in it gives zero. -/
theorem gen_mul_freeBasis_odd_mem (o : OddVar X) (q : EvenVar X →₀ ℕ) (S : Finset (OddVar X))
    (h : o ∈ S) : gen X o.1 * freeBasis X (q, S) = 0 := by
  rw [freeBasis_apply, mul_smul_comm, gen_odd_eq_oddBasis]
  have hnd : ¬ Disjoint ({o} : Finset (OddVar X)) S := by
    rw [Finset.disjoint_singleton_left]; exact not_not.mpr h
  have h0 := ExteriorAlgebra.basis_mul_of_not_disjoint (Pi.basisFun (EvenPoly X) (OddVar X))
    (Set.powersetCard.ofCard (rfl : ({o} : Finset (OddVar X)).card = _))
    (Set.powersetCard.ofCard (rfl : S.card = S.card)) hnd
  unfold oddBasis
  exact (congrArg _ h0).trans (smul_zero _)

/-- Multiplying a basis element by an odd generator not present in it gives a signed basis element
    with that generator added. -/
theorem gen_mul_freeBasis_odd_not_mem (o : OddVar X) (q : EvenVar X →₀ ℕ) (S : Finset (OddVar X))
    (h : o ∉ S) : ∃ u : ℤˣ, gen X o.1 * freeBasis X (q, S) = u • freeBasis X (q, insert o S) := by
  rw [freeBasis_apply, mul_smul_comm, gen_odd_eq_oddBasis]
  have hd : Disjoint ({o} : Finset (OddVar X)) S := Finset.disjoint_singleton_left.mpr h
  have h1 := ExteriorAlgebra.basis_mul_of_disjoint (Pi.basisFun (EvenPoly X) (OddVar X))
    (Set.powersetCard.ofCard (rfl : ({o} : Finset (OddVar X)).card = _))
    (Set.powersetCard.ofCard (rfl : S.card = S.card)) hd
  refine ⟨Equiv.Perm.sign (Set.powersetCard.permOfDisjoint
    (s := Set.powersetCard.ofCard (rfl : ({o} : Finset (OddVar X)).card = _))
    (t := Set.powersetCard.ofCard (rfl : S.card = S.card)) hd), ?_⟩
  rw [freeBasis_apply]
  unfold oddBasis
  refine (congrArg _ h1).trans ?_
  have hS : ((Set.powersetCard.disjUnion
      (s := Set.powersetCard.ofCard (rfl : ({o} : Finset (OddVar X)).card = _))
      (t := Set.powersetCard.ofCard (rfl : S.card = S.card)) hd :
        Set.powersetCard (OddVar X) _) : Finset (OddVar X)) = insert o S := by
    show ({o} : Finset (OddVar X)).disjUnion S hd = insert o S
    rw [Finset.disjUnion_eq_union, Finset.insert_eq]
  rw [smul_comm, hS]

/-- The product of generators along a tuple with a new first entry is that generator times the
    product of the rest. -/
theorem prodGen_cons {n : ℕ} (a : X.V) (t : Fin n → X.V) :
    prodGen X (Fin.cons a t : Fin (n + 1) → X.V) = gen X a * prodGen X t := by
  simp [prodGen, List.ofFn_succ]

/-- The number of occurrences of `w` in a tuple with head `a` is that in the tail plus one if `a =
    w`. -/
theorem varCount_cons {n : ℕ} (a : X.V) (t : Fin n → X.V) (w : X.V) :
    varCount X (Fin.cons a t : Fin (n + 1) → X.V) w = (if a = w then 1 else 0) + varCount X t w := by
  simp only [varCount, List.ofFn_succ, Fin.cons_zero, Fin.cons_succ, List.count_cons, beq_iff_eq]
  ring

/-- The empty tuple has no occurrences of any variable. -/
theorem varCount_zero (v : Fin 0 → X.V) (w : X.V) : varCount X v w = 0 := by
  simp [varCount]

/-- **The product of a tuple of variables**: a unit multiple of the basis vector of its exponents if no
odd variable repeats, and zero otherwise. -/
theorem prodGen_eq : ∀ {n : ℕ} (v : Fin n → X.V),
    (OddNodup X v → ∃ u : ℤˣ, prodGen X v = u • freeBasis X (monoIdx X v)) ∧
      (¬ OddNodup X v → prodGen X v = 0)
  | 0, v => by
    have hnd : OddNodup X v := fun w _ => by rw [varCount_zero]; omega
    have hidx : monoIdx X v = (0, ∅) := by
      refine Prod.ext ?_ ?_
      · ext e; simp [monoIdx, varCount_zero]
      · ext o; simp [monoIdx, varCount_zero]
    refine ⟨fun _ => ⟨1, ?_⟩, fun h => absurd hnd h⟩
    rw [hidx, freeBasis_zero_empty, one_smul]
    simp [prodGen]
  | n + 1, v => by
    obtain ⟨ih₁, ih₂⟩ := prodGen_eq (Fin.tail v)
    have hv : v = Fin.cons (v 0) (Fin.tail v) := (Fin.cons_self_tail v).symm
    set a := v 0
    set t := Fin.tail v
    rw [hv]
    have hcount : ∀ w, varCount X (Fin.cons a t : Fin (n + 1) → X.V) w =
        (if a = w then 1 else 0) + varCount X t w := varCount_cons a t
    rcases deg_eq_zero_or_one X a with ha | ha
    · -- an even first variable
      have hiff : OddNodup X (Fin.cons a t : Fin (n + 1) → X.V) ↔ OddNodup X t := by
        constructor
        · intro h w hw; have := h w hw; rw [hcount] at this; omega
        · intro h w hw
          have hne : a ≠ w := fun e => by rw [e] at ha; rw [ha] at hw; exact absurd hw (by decide)
          rw [hcount]; simpa [hne] using h w hw
      have hidx : monoIdx X (Fin.cons a t : Fin (n + 1) → X.V) =
          ((monoIdx X t).1 + Finsupp.single ⟨a, ha⟩ 1, (monoIdx X t).2) := by
        refine Prod.ext ?_ ?_
        · ext e
          simp only [monoIdx, Finsupp.equivFunOnFinite_symm_apply_apply, Finsupp.coe_add,
            Pi.add_apply, hcount, Finsupp.single_apply]
          by_cases hae : a = e.1
          · have : (⟨a, ha⟩ : EvenVar X) = e := Subtype.ext hae
            simp only [show (a = e.1) = True from eq_true hae,
              show ((⟨a, ha⟩ : EvenVar X) = e) = True from eq_true this,
              show (e = (⟨a, ha⟩ : EvenVar X)) = True from eq_true this.symm, ite_true]; ring
          · have : (⟨a, ha⟩ : EvenVar X) ≠ e := fun h => hae (congrArg Subtype.val h)
            simp only [show (a = e.1) = False from eq_false hae,
              show ((⟨a, ha⟩ : EvenVar X) = e) = False from eq_false this,
              show (e = (⟨a, ha⟩ : EvenVar X)) = False from eq_false (Ne.symm this), ite_false]; ring
        · ext o
          have hne : a ≠ o.1 := fun e => by
            have := o.2; rw [← e, ha] at this; exact absurd this (by decide)
          simp [monoIdx, hcount, hne]
      refine ⟨fun h => ?_, fun h => ?_⟩
      · obtain ⟨u, hu⟩ := ih₁ (hiff.mp h)
        refine ⟨u, ?_⟩
        rw [prodGen_cons, hu, mul_smul_comm, hidx]
        rw [show (monoIdx X t) = ((monoIdx X t).1, (monoIdx X t).2) from rfl]
        exact congrArg _ (gen_mul_freeBasis_even ⟨a, ha⟩ _ _)
      · rw [prodGen_cons, ih₂ (fun h' => h (hiff.mpr h')), mul_zero]
    · -- an odd first variable
      by_cases hin : varCount X t a = 0
      · have hiff : OddNodup X (Fin.cons a t : Fin (n + 1) → X.V) ↔ OddNodup X t := by
          constructor
          · intro h w hw; have := h w hw; rw [hcount] at this; omega
          · intro h w hw
            rw [hcount]
            by_cases e : a = w
            · subst e; simp [hin]
            · simpa [e] using h w hw
        have hidx : monoIdx X (Fin.cons a t : Fin (n + 1) → X.V) =
            ((monoIdx X t).1, insert ⟨a, ha⟩ (monoIdx X t).2) := by
          refine Prod.ext ?_ ?_
          · ext e
            have hne : a ≠ e.1 := fun h => by
              have := e.2; rw [← h, ha] at this; exact absurd this (by decide)
            simp [monoIdx, hcount, hne]
          · ext o
            by_cases hao : a = o.1
            · have : (⟨a, ha⟩ : OddVar X) = o := Subtype.ext hao
              subst this
              simp [monoIdx, hcount]
            · have : (⟨a, ha⟩ : OddVar X) ≠ o := fun h => hao (congrArg Subtype.val h)
              simp only [monoIdx, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
                hcount, hao, ite_false, zero_add, Ne.symm this, false_or]
        have hnotin : (⟨a, ha⟩ : OddVar X) ∉ (monoIdx X t).2 := by
          simp [monoIdx, hin]
        refine ⟨fun h => ?_, fun h => ?_⟩
        · obtain ⟨u, hu⟩ := ih₁ (hiff.mp h)
          obtain ⟨u', hu'⟩ := gen_mul_freeBasis_odd_not_mem ⟨a, ha⟩ (monoIdx X t).1 _ hnotin
          refine ⟨u * u', ?_⟩
          rw [prodGen_cons, hu, mul_smul_comm,
            show (monoIdx X t) = ((monoIdx X t).1, (monoIdx X t).2) from rfl, hu', hidx, mul_smul]
        · rw [prodGen_cons, ih₂ (fun h' => h (hiff.mpr h')), mul_zero]
      · have hnot : ¬ OddNodup X (Fin.cons a t : Fin (n + 1) → X.V) := by
          intro h
          have := h a ha
          rw [hcount] at this
          simp only [ite_true] at this
          omega
        refine ⟨fun h => absurd h hnot, fun _ => ?_⟩
        rw [prodGen_cons]
        by_cases ht : OddNodup X t
        · obtain ⟨u, hu⟩ := ih₁ ht
          have hmem : (⟨a, ha⟩ : OddVar X) ∈ (monoIdx X t).2 := by simp [monoIdx, hin]
          rw [hu, mul_smul_comm, show (monoIdx X t) = ((monoIdx X t).1, (monoIdx X t).2) from rfl,
            gen_mul_freeBasis_odd_mem ⟨a, ha⟩ _ _ hmem, smul_zero]
        · rw [ih₂ ht, mul_zero]

/-! ### Counting variables -/

/-- The number of occurrences of `a` in the list of a tuple is the number of positions with value
    `a`. -/
theorem count_ofFn_eq_sum {α : Type} [DecidableEq α] : ∀ {n : ℕ} (f : Fin n → α) (a : α),
    (List.ofFn f).count a = ∑ i, if f i = a then 1 else 0
  | 0, f, a => by simp
  | n + 1, f, a => by
    rw [List.ofFn_succ, List.count_cons, count_ofFn_eq_sum (fun i => f i.succ) a, Fin.sum_univ_succ]
    simp only [beq_iff_eq]
    ring

/-- The number of occurrences of a variable is invariant under permuting the tuple. -/
theorem varCount_perm {n : ℕ} (v : Fin n → X.V) (τ : Equiv.Perm (Fin n)) (w : X.V) :
    varCount X (fun i => v (τ i)) w = varCount X v w :=
  (Equiv.Perm.ofFn_comp_perm τ v).count_eq w

/-- Monotone tuples with the same counts are equal. -/
theorem monotone_eq_of_count {α : Type} [LinearOrder α] {n : ℕ} {f g : Fin n → α} (hf : Monotone f)
    (hg : Monotone g) (h : ∀ a, (List.ofFn f).count a = (List.ofFn g).count a) : f = g :=
  List.ofFn_injective ((List.perm_iff_count.2 h).eq_of_sortedLE (List.sortedLE_ofFn_iff.2 hf)
    (List.sortedLE_ofFn_iff.2 hg))

/-- **Tuples with equal counts differ by a permutation of the positions.** -/
theorem exists_perm_of_varCount {n : ℕ} (v v' : Fin n → X.V)
    (h : ∀ w, varCount X v w = varCount X v' w) : ∃ τ : Equiv.Perm (Fin n), ∀ i, v' i = v (τ⁻¹ i) := by
  set k := Fintype.equivFin X.V
  set f : Fin n → Fin (Fintype.card X.V) := fun i => k (v i)
  set f' : Fin n → Fin (Fintype.card X.V) := fun i => k (v' i)
  have hcnt : ∀ (u : Fin n → X.V) (a : Fin (Fintype.card X.V)),
      (List.ofFn fun i => k (u (Tuple.sort (fun i => k (u i)) i))).count a = varCount X u (k.symm a) := by
    intro u a
    rw [show (fun i => k (u (Tuple.sort (fun i => k (u i)) i))) =
        (fun i => k (u i)) ∘ Tuple.sort (fun i => k (u i)) from rfl,
      ((Equiv.Perm.ofFn_comp_perm _ _).count_eq a)]
    rw [show (List.ofFn fun i => k (u i)) = (List.ofFn u).map k by rw [List.map_ofFn]; rfl]
    conv_lhs => rw [show a = k (k.symm a) by simp]
    rw [List.count_map_of_injective _ _ k.injective]
    rfl
  have heq : f ∘ Tuple.sort f = f' ∘ Tuple.sort f' :=
    monotone_eq_of_count (Tuple.monotone_sort f) (Tuple.monotone_sort f') fun a => by
      have e1 := hcnt v a
      have e2 := hcnt v' a
      simp only [Function.comp_def]
      rw [e1, e2, h]
  refine ⟨Tuple.sort f' * (Tuple.sort f)⁻¹, fun i => ?_⟩
  have := congrFun heq ((Tuple.sort f')⁻¹ i)
  simp only [Function.comp_apply, f, f', Equiv.Perm.inv_def, Equiv.apply_symm_apply] at this
  rw [mul_inv_rev, inv_inv, Equiv.Perm.mul_apply, Equiv.Perm.inv_def]
  exact (k.injective this).symm

/-- Tuples without repeated odd variables with the same basis index have the same counts. -/
theorem varCount_eq_of_monoIdx {n : ℕ} {v v' : Fin n → X.V} (hv : OddNodup X v) (hv' : OddNodup X v')
    (h : monoIdx X v = monoIdx X v') (w : X.V) : varCount X v w = varCount X v' w := by
  rcases deg_eq_zero_or_one X w with hw | hw
  · have := congrArg (fun b : (EvenVar X →₀ ℕ) × Finset (OddVar X) => b.1 ⟨w, hw⟩) h
    simpa [monoIdx] using this
  · have := congrArg (fun b : (EvenVar X →₀ ℕ) × Finset (OddVar X) => (⟨w, hw⟩ : OddVar X) ∈ b.2) h
    simp only [monoIdx, Finset.mem_filter, Finset.mem_univ, true_and, eq_iff_iff] at this
    have h1 := hv w hw
    have h2 := hv' w hw
    by_cases hz : varCount X v w = 0
    · have : varCount X v' w = 0 := by
        by_contra hz'
        exact (this.mpr hz') hz
      omega
    · have := this.mp hz
      omega

/-- A sum over the variables splits into the even and the odd variables. -/
theorem sum_even_add_odd {M : Type} [AddCommMonoid M] (g : X.V → M) :
    ∑ w, g w = (∑ e : EvenVar X, g e.1) + ∑ o : OddVar X, g o.1 := by
  rw [← Fintype.sum_subtype_add_sum_subtype (fun w => X.deg w = 0) g]
  congr 1
  exact Fintype.sum_equiv (Equiv.subtypeEquivRight fun w =>
    ⟨deg_eq_one_of_ne_zero X, fun h h0 => by rw [h0] at h; exact absurd h (by decide)⟩) _ _
    (fun _ => rfl)

/-- **The class multidegree of the basis vector of a tuple** is its count of classes. -/
theorem basisDeg_monoIdx {n : ℕ} (v : Fin n → X.V) (hv : OddNodup X v) :
    basisDeg X (monoIdx X v) = fun c => ∑ i, if X.cls (v i) = c then 1 else 0 := by
  funext c
  have hcnt : ∀ w, varCount X v w = ∑ i, if v i = w then 1 else 0 := fun w => count_ofFn_eq_sum v w
  unfold basisDeg monoIdx
  simp only
  rw [Finsupp.sum_fintype (Finsupp.equivFunOnFinite.symm fun e : EvenVar X => varCount X v e.1)
      (fun (e : EvenVar X) (k : ℕ) => k • (Pi.single (X.cls e.1) 1 : X.C → ℕ))
      (fun _ => zero_smul ℕ _), Pi.add_apply, Finset.sum_apply,
    Finset.sum_apply, Finset.sum_filter]
  simp only [Finsupp.equivFunOnFinite_symm_apply_apply, Pi.smul_apply, Pi.single_apply,
    smul_eq_mul, mul_ite, mul_one, mul_zero]
  have hodd : ∀ o : OddVar X, (if varCount X v o.1 ≠ 0 then (if c = X.cls o.1 then 1 else 0) else 0) =
      if c = X.cls o.1 then varCount X v o.1 else 0 := by
    intro o
    have h1 := hv o.1 o.2
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 h1 with hz | hz <;> by_cases hc : c = X.cls o.1 <;>
      simp [hz, hc]
  simp only [hodd]
  have hrhs : (∑ i, if X.cls (v i) = c then 1 else 0) =
      ∑ w, if c = X.cls w then varCount X v w else 0 := by
    simp only [hcnt]
    have : ∀ w, (if c = X.cls w then ∑ i, (if v i = w then 1 else 0) else 0) =
        ∑ i, if v i = w ∧ X.cls (v i) = c then 1 else 0 := by
      intro w
      split_ifs with hc
      · refine Finset.sum_congr rfl fun i _ => ?_
        by_cases hi : v i = w
        · simp [hi, hc]
        · simp [hi]
      · refine (Finset.sum_eq_zero fun i _ => ?_).symm
        by_cases hi : v i = w
        · subst hi; simp [Ne.symm hc]
        · simp [hi]
    simp only [this]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single (v i)]
    · simp
    · intro b _ hb; simp [Ne.symm hb]
    · simp
  rw [hrhs, sum_even_add_odd]

/-- **Every basis vector is the basis vector of a tuple with sorted classes.** -/
theorem exists_tuple_of_index [LinearOrder X.C] (b : (EvenVar X →₀ ℕ) × Finset (OddVar X)) :
    ∃ n, ∃ v : Fin n → X.V, OddNodup X v ∧ monoIdx X v = b ∧ Monotone fun i => X.cls (v i) := by
  set m : X.V → ℕ := fun w => if h : X.deg w = 0 then b.1 ⟨w, h⟩ else
    if h' : X.deg w = 1 then (if (⟨w, h'⟩ : OddVar X) ∈ b.2 then 1 else 0) else 0 with hm
  set L : List X.V := Finset.univ.toList.flatMap fun w => List.replicate (m w) w
  have hL : ∀ w, L.count w = m w := by
    intro w
    rw [List.count_flatMap, Finset.sum_map_toList]
    rw [Finset.sum_eq_single w]
    · simp
    · intro w' _ hw'; simp [List.count_replicate, hw']
    · simp
  set t : Fin L.length → X.V := L.get
  set s := Tuple.sort fun i => X.cls (t i)
  have hc : ∀ w, varCount X (fun i => t (s i)) w = m w := fun w => by
    rw [varCount_perm t s w]
    unfold varCount
    rw [show List.ofFn t = L from List.ofFn_get L]
    exact hL w
  refine ⟨L.length, fun i => t (s i), ?_, ?_, ?_⟩
  rotate_left 2
  · exact Tuple.monotone_sort (fun i => X.cls (t i))
  · intro w hw
    rw [hc]
    have h10 : ((1 : ZMod 2) = 0) = False := by decide
    simp only [hm, hw, h10, dite_false, dite_true]
    split_ifs <;> omega
  · refine Prod.ext ?_ ?_
    · ext e
      simp [monoIdx, hc, hm, e.2]
    · ext o
      have h10 : ((1 : ZMod 2) = 0) = False := by decide
      simp only [monoIdx, Finset.mem_filter, Finset.mem_univ, true_and, hc, hm, o.2, h10, dite_false,
        dite_true, Subtype.coe_eta]
      split_ifs with ho <;> simp [ho]

end SymPlGH.Algebra.SuperPoly
