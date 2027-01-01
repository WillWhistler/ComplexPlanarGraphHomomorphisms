module

public import SymPlGH.Algebra.Super.CommutantExpectation
public import Mathlib.RingTheory.Adjoin.Basic

/-!
# Graded factorizations and their conditional expectations

Lemma 15.21.

A graded factorization of `End(ℂ^n)` (`Factorization`) is a finite family of graded-simple graded
`*`-subalgebras, pairwise supercommuting, whose ordered products span. For a set `T` of factors the
composite of the expectations onto the graded commutants of the factors outside `T`
(`Factorization.expect`) acts on an ordered product by the normalised traces of the factors outside
`T` (`expect_prod`); it is the trace-preserving conditional expectation onto the algebra generated
by the factors in `T` (`expect_mem`, `expect_fix`, `expect_mul_left`, `expect_mul_right`,
`trace_expect`, `trace_expect_mul`), positive on even positive elements (`expect_posSemidef`), and
`expect T ∘ expect T' = expect (T ∩ T')` (`expect_expect`). The trace of an ordered product is the
product of the normalised traces (`trace_prod`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Algebra.Super

open Matrix
open scoped BigOperators ComplexOrder

variable {n : Type} [Fintype n] [DecidableEq n] {par : n → ZMod 2}

/-- **A graded factorization** of `End(ℂ^n)`: graded-simple graded `*`-subalgebras, pairwise
supercommuting, whose ordered products span. -/
structure Factorization (par : n → ZMod 2) where
  m : ℕ
  factor : Fin m → GradedStarSub par
  simple : ∀ i, GradedSimple (factor i)
  supercommute : ∀ i j, i ≠ j → ∀ x ∈ (factor i).carrier, ∀ y ∈ (factor j).carrier,
    Supercommutes par x y
  span : Submodule.span ℂ {x : Matrix n n ℂ | ∃ f : Fin m → Matrix n n ℂ,
    (∀ i, f i ∈ (factor i).carrier) ∧ x = (List.ofFn f).prod} = ⊤

/-- The normalised trace. -/
def ntr (x : Matrix n n ℂ) : ℂ := x.trace / Fintype.card n

/-- A product of a list of elements of a subalgebra lies in it. -/
theorem list_prod_mem_gC {S : GradedStarSub par} :
    ∀ l : List (Matrix n n ℂ), (∀ x ∈ l, x ∈ gradedCommutant par S.carrier) →
      l.prod ∈ gradedCommutant par S.carrier
  | [], _ => by rw [List.prod_nil]; exact gC_one
  | x :: l, h => by
    rw [List.prod_cons]
    exact gC_mul (h x List.mem_cons_self) (list_prod_mem_gC l fun y hy => h y (List.mem_cons_of_mem _ hy))

/-- The product of a list splits at position `i` into the product before, the `i`-th element and
    the product after. -/
theorem list_prod_split {M : Type} [Monoid M] (l : List M) (i : ℕ) (hi : i < l.length) :
    l.prod = (l.take i).prod * l[i] * (l.drop (i + 1)).prod := by
  conv_lhs => rw [← List.take_append_drop i l, List.drop_eq_getElem_cons hi]
  rw [List.prod_append, List.prod_cons, mul_assoc]

namespace Factorization

variable (F : Factorization par)

/-- The chosen homogeneous orthonormal basis of a factor. -/
def basis (i : Fin F.m) : HomBasis (F.factor i) := Classical.choice (exists_homBasis _)

/-- The expectation onto the graded commutant of the factor `i`. -/
def E (i : Fin F.m) : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ := (F.basis i).cexp

/-- An element of factor `j` lies in the graded commutant of every other factor `i`. -/
theorem mem_gC {i j : Fin F.m} (h : j ≠ i) {x : Matrix n n ℂ} (hx : x ∈ (F.factor j).carrier) :
    x ∈ gradedCommutant par (F.factor i).carrier :=
  fun y hy => F.supercommute j i h x hx y hy

/-- The products of families in the factors. -/
def IsFam (f : Fin F.m → Matrix n n ℂ) : Prop := ∀ i, f i ∈ (F.factor i).carrier

/-- **Splitting an ordered product at a factor.** -/
theorem prod_split (f : Fin F.m → Matrix n n ℂ) (hf : F.IsFam f) (i : Fin F.m) :
    ∃ a b : Matrix n n ℂ, a ∈ gradedCommutant par (F.factor i).carrier ∧
      b ∈ gradedCommutant par (F.factor i).carrier ∧
      (List.ofFn f).prod = a * f i * b ∧
      (List.ofFn (Function.update f i 1)).prod = a * b := by
  have hl : i.val < (List.ofFn f).length := by simp
  have hl' : i.val < (List.ofFn (Function.update f i 1)).length := by simp
  have take_eq : (List.ofFn (Function.update f i 1)).take i = (List.ofFn f).take i := by
    apply List.ext_getElem
    · simp
    · intro j h1 h2
      simp only [List.getElem_take, List.getElem_ofFn]
      rw [Function.update_of_ne]
      intro e
      have : j = i.val := congrArg Fin.val e
      simp at h1
      omega
  have drop_eq : (List.ofFn (Function.update f i 1)).drop (i + 1) = (List.ofFn f).drop (i + 1) := by
    apply List.ext_getElem
    · simp
    · intro j h1 h2
      simp only [List.getElem_drop, List.getElem_ofFn]
      rw [Function.update_of_ne]
      intro e
      have : i.val + 1 + j = i.val := congrArg Fin.val e
      omega
  refine ⟨((List.ofFn f).take i).prod, ((List.ofFn f).drop (i + 1)).prod, ?_, ?_, ?_, ?_⟩
  · apply list_prod_mem_gC
    intro x hx
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hx
    simp only [List.getElem_take, List.getElem_ofFn]
    refine F.mem_gC ?_ (hf _)
    intro e
    have : j = i.val := congrArg Fin.val e
    simp at hj
    omega
  · apply list_prod_mem_gC
    intro x hx
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hx
    simp only [List.getElem_drop, List.getElem_ofFn]
    refine F.mem_gC ?_ (hf _)
    intro e
    have : i.val + 1 + j = i.val := congrArg Fin.val e
    omega
  · rw [list_prod_split _ i hl]
    simp
  · rw [list_prod_split _ i hl', take_eq, drop_eq]
    simp

section Nonempty

variable [Nonempty n]

/-- **The expectation of a factor on an ordered product**: the factor is replaced by its normalised
trace. -/
theorem E_prod (f : Fin F.m → Matrix n n ℂ) (hf : F.IsFam f) (i : Fin F.m) :
    F.E i (List.ofFn f).prod = ntr (f i) • (List.ofFn (Function.update f i 1)).prod := by
  obtain ⟨a, b, ha, hb, h1, h2⟩ := F.prod_split f hf i
  rw [h1, h2, E, (F.basis i).cexp_mul_right _ hb, (F.basis i).cexp_mul_left _ ha,
    HomBasis.cexp_of_mem (F.simple i) (Classical.arbitrary n) (hf i), ntr]
  simp

/-- Replacing one member of an admissible family by the identity keeps it admissible. -/
theorem isFam_update {f : Fin F.m → Matrix n n ℂ} (hf : F.IsFam f) (i : Fin F.m) :
    F.IsFam (Function.update f i 1) := by
  intro j
  by_cases h : j = i
  · subst h; rw [Function.update_self]; exact (F.factor j).carrier.one_mem
  · rw [Function.update_of_ne h]; exact hf j

/-- Two linear maps agreeing on ordered products agree. -/
theorem linearMap_ext {G H : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ}
    (h : ∀ f, F.IsFam f → G (List.ofFn f).prod = H (List.ofFn f).prod) : G = H := by
  apply LinearMap.ext
  intro x
  have hx : x ∈ Submodule.span ℂ {x : Matrix n n ℂ | ∃ f : Fin F.m → Matrix n n ℂ,
      (∀ i, f i ∈ (F.factor i).carrier) ∧ x = (List.ofFn f).prod} := by
    rw [F.span]; trivial
  induction hx using Submodule.span_induction with
  | mem x hx => obtain ⟨f, hf, rfl⟩ := hx; exact h f hf
  | zero => simp
  | add x y _ _ hx hy => rw [map_add, map_add, hx, hy]
  | smul c x _ hx => rw [map_smul, map_smul, hx]

/-- The expectations of the factors commute. -/
theorem E_comm (i j : Fin F.m) : (F.E i).comp (F.E j) = (F.E j).comp (F.E i) := by
  by_cases hij : i = j
  · rw [hij]
  apply F.linearMap_ext
  intro f hf
  simp only [LinearMap.comp_apply]
  rw [F.E_prod f hf j, map_smul, F.E_prod _ (F.isFam_update hf j) i, F.E_prod f hf i, map_smul,
    F.E_prod _ (F.isFam_update hf i) j, smul_smul, smul_smul, Function.update_of_ne hij,
    Function.update_of_ne (Ne.symm hij), Function.update_comm hij, mul_comm]

/-- The family with the factors of the list `l` replaced by the unit. -/
def unitOn (l : List (Fin F.m)) (f : Fin F.m → Matrix n n ℂ) : Fin F.m → Matrix n n ℂ :=
  fun k => if k ∈ l then 1 else f k

/-- The composite of the expectations of the factors in a list. -/
def expectL (l : List (Fin F.m)) : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ :=
  l.foldr (fun i acc => (F.E i).comp acc) LinearMap.id

/-- The iterated expectation over a duplicate-free list `l` maps the ordered product of an
    admissible family `f` to the product of the normalised traces of the members `f i` with `i ∈
    l`, times the ordered product of the family with those members replaced by the identity. -/
theorem expectL_prod : ∀ (l : List (Fin F.m)), l.Nodup → ∀ (f : Fin F.m → Matrix n n ℂ),
    F.IsFam f →
    F.expectL l (List.ofFn f).prod = (l.map fun i => ntr (f i)).prod •
      (List.ofFn (F.unitOn l f)).prod
  | [], _, f, _ => by
    have h : F.unitOn [] f = f := by funext k; simp [unitOn]
    simp [expectL, h]
  | i :: l, hnd, f, hf => by
    have hi : i ∉ l := (List.nodup_cons.1 hnd).1
    have ih := expectL_prod l (List.nodup_cons.1 hnd).2 f hf
    change F.E i (F.expectL l (List.ofFn f).prod) = _
    have hfam : F.IsFam (F.unitOn l f) := by
      intro k; unfold unitOn; split_ifs
      · exact (F.factor k).carrier.one_mem
      · exact hf k
    rw [ih, map_smul, F.E_prod _ hfam i, smul_smul]
    have h1 : F.unitOn l f i = f i := by simp [unitOn, hi]
    have h2 : Function.update (F.unitOn l f) i 1 = F.unitOn (i :: l) f := by
      funext k
      by_cases hk : k = i
      · subst hk; simp [unitOn]
      · rw [Function.update_of_ne hk]; simp [unitOn, hk]
    rw [h1, h2, List.map_cons, List.prod_cons, mul_comm]

/-- The indices outside `T`. -/
def outside (T : Finset (Fin F.m)) : List (Fin F.m) := (List.finRange F.m).filter (· ∉ T)

/-- The list of factor indices outside `T` has no duplicates. -/
theorem outside_nodup (T : Finset (Fin F.m)) : (F.outside T).Nodup :=
  (List.nodup_finRange F.m).filter _

/-- A factor index is outside `T` exactly when it is not in `T`. -/
theorem mem_outside {T : Finset (Fin F.m)} {i : Fin F.m} : i ∈ F.outside T ↔ i ∉ T := by
  simp [outside]

/-- **The conditional expectation onto the factors of `T`.** -/
def expect (T : Finset (Fin F.m)) : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ := F.expectL (F.outside T)

/-- The family keeping the factors of `T`. -/
def keep (T : Finset (Fin F.m)) (f : Fin F.m → Matrix n n ℂ) : Fin F.m → Matrix n n ℂ :=
  fun k => if k ∈ T then f k else 1

/-- The expectation onto the factors in `T` maps the ordered product of an admissible family `f` to
    the product of the normalised traces of the members outside `T`, times the ordered product of
    the family with the members outside `T` replaced by the identity. -/
theorem expect_prod (T : Finset (Fin F.m)) (f : Fin F.m → Matrix n n ℂ) (hf : F.IsFam f) :
    F.expect T (List.ofFn f).prod = (∏ i ∈ Finset.univ.filter (· ∉ T), ntr (f i)) •
      (List.ofFn (F.keep T f)).prod := by
  rw [expect, F.expectL_prod _ (F.outside_nodup T) f hf]
  refine congrArg₂ (· • ·) ?_ ?_
  · rw [outside, ← List.prod_toFinset _ ((List.nodup_finRange F.m).filter _)]
    congr 1
    ext i; simp
  · congr 2
    funext k
    simp only [unitOn, keep, F.mem_outside]
    by_cases hk : k ∈ T <;> simp [hk]

/-- Keeping the members indexed by `T` of an admissible family and replacing the rest by the
    identity gives an admissible family. -/
theorem isFam_keep (T : Finset (Fin F.m)) {f : Fin F.m → Matrix n n ℂ} (hf : F.IsFam f) :
    F.IsFam (F.keep T f) := by
  intro k; unfold keep; split_ifs
  · exact hf k
  · exact (F.factor k).carrier.one_mem

/-- Keeping the members indexed by `T'` and then by `T` keeps the members indexed by `T ∩ T'`. -/
theorem keep_keep (T T' : Finset (Fin F.m)) (f : Fin F.m → Matrix n n ℂ) :
    F.keep T (F.keep T' f) = F.keep (T ∩ T') f := by
  funext k; simp only [keep, Finset.mem_inter]
  by_cases h : k ∈ T <;> by_cases h' : k ∈ T' <;> simp [h, h']

/-- The normalised trace of the identity is one. -/
theorem ntr_one : ntr (1 : Matrix n n ℂ) = 1 := by
  rw [ntr, trace_one, div_self (HomBasis.card_ne_zero' (Classical.arbitrary n))]

/-- **`expect T ∘ expect T' = expect (T ∩ T')`.** -/
theorem expect_expect (T T' : Finset (Fin F.m)) :
    (F.expect T).comp (F.expect T') = F.expect (T ∩ T') := by
  apply F.linearMap_ext
  intro f hf
  simp only [LinearMap.comp_apply]
  rw [F.expect_prod T' f hf, map_smul, F.expect_prod T _ (F.isFam_keep T' hf), smul_smul,
    F.expect_prod _ f hf, F.keep_keep]
  congr 1
  rw [Finset.prod_filter, Finset.prod_filter, Finset.prod_filter, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp only [keep, Finset.mem_inter]
  by_cases h : i ∈ T <;> by_cases h' : i ∈ T' <;> simp [h, h', ntr_one]

/-! ### The algebra of a set of factors -/

/-- The algebra generated by the factors of `T`. -/
def alg (T : Finset (Fin F.m)) : Subalgebra ℂ (Matrix n n ℂ) :=
  Algebra.adjoin ℂ (⋃ i ∈ T, ((F.factor i).carrier : Set (Matrix n n ℂ)))

/-- The algebra generated by a set of factors is monotone in the set. -/
theorem alg_mono {T T' : Finset (Fin F.m)} (h : T ⊆ T') : F.alg T ≤ F.alg T' :=
  Algebra.adjoin_mono (Set.biUnion_subset_biUnion_left (Finset.coe_subset.2 h))

/-- Each factor of a set lies in the algebra of that set. -/
theorem factor_le_alg {T : Finset (Fin F.m)} {i : Fin F.m} (hi : i ∈ T) :
    (F.factor i).carrier ≤ F.alg T := by
  intro x hx
  exact Algebra.subset_adjoin (Set.mem_biUnion hi hx)

/-- The algebra of a factor set lies in the graded commutant of every factor outside the set. -/
theorem alg_le_gC {T : Finset (Fin F.m)} {i : Fin F.m} (hi : i ∉ T) :
    F.alg T ≤ (gradedCommutantSub (F.factor i)).carrier := by
  apply Algebra.adjoin_le
  intro x hx
  obtain ⟨j, hj, hx⟩ := Set.mem_iUnion₂.1 hx
  exact F.mem_gC (fun e => hi (by rw [← e]; exact hj)) hx

/-- The product of a list of elements of the subalgebra of the factors in `T` lies in that
    subalgebra. -/
theorem list_prod_mem_alg (T : Finset (Fin F.m)) :
    ∀ l : List (Matrix n n ℂ), (∀ x ∈ l, x ∈ F.alg T) → l.prod ∈ F.alg T
  | [], _ => by rw [List.prod_nil]; exact (F.alg T).one_mem
  | x :: l, h => by
    rw [List.prod_cons]
    exact (F.alg T).mul_mem (h x List.mem_cons_self)
      (list_prod_mem_alg T l fun y hy => h y (List.mem_cons_of_mem _ hy))

/-- The ordered product of the kept family lies in the subalgebra of the factors in `T`. -/
theorem prod_keep_mem (T : Finset (Fin F.m)) {f : Fin F.m → Matrix n n ℂ} (hf : F.IsFam f) :
    (List.ofFn (F.keep T f)).prod ∈ F.alg T := by
  apply F.list_prod_mem_alg
  intro x hx
  obtain ⟨k, rfl⟩ := List.mem_ofFn.1 hx
  unfold keep; split_ifs with hk
  · exact F.factor_le_alg hk (hf k)
  · exact (F.alg T).one_mem

/-- The conditional expectation onto the algebra of a set of factors takes values in that algebra. -/
theorem expect_mem (T : Finset (Fin F.m)) (x : Matrix n n ℂ) : F.expect T x ∈ F.alg T := by
  have hx : x ∈ Submodule.span ℂ {x : Matrix n n ℂ | ∃ f : Fin F.m → Matrix n n ℂ,
      (∀ i, f i ∈ (F.factor i).carrier) ∧ x = (List.ofFn f).prod} := by
    rw [F.span]; trivial
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨f, hf, rfl⟩ := hx
    rw [F.expect_prod T f hf]
    exact (F.alg T).smul_mem (F.prod_keep_mem T hf) _
  | zero => rw [map_zero]; exact (F.alg T).zero_mem
  | add x y _ _ hx hy => rw [map_add]; exact (F.alg T).add_mem hx hy
  | smul c x _ hx => rw [map_smul]; exact (F.alg T).smul_mem hx c

/-- Properties of the composite along a list of indices outside `T`. -/
theorem expectL_fix (T : Finset (Fin F.m)) : ∀ l : List (Fin F.m), (∀ i ∈ l, i ∉ T) →
    ∀ x ∈ F.alg T, F.expectL l x = x
  | [], _, x, _ => rfl
  | i :: l, h, x, hx => by
    change F.E i (F.expectL l x) = x
    rw [expectL_fix T l (fun j hj => h j (List.mem_cons_of_mem _ hj)) x hx]
    exact HomBasis.cexp_fix (F.simple i) (Classical.arbitrary n)
      (F.alg_le_gC (h i List.mem_cons_self) hx)

/-- The conditional expectation onto the algebra of a set of factors fixes the elements of that
    algebra. -/
theorem expect_fix (T : Finset (Fin F.m)) {x : Matrix n n ℂ} (hx : x ∈ F.alg T) :
    F.expect T x = x :=
  F.expectL_fix T _ (fun _ hi => F.mem_outside.1 hi) x hx

/-- The iterated expectation over factors outside `T` is left linear over the subalgebra of `T`. -/
theorem expectL_mul_left (T : Finset (Fin F.m)) : ∀ l : List (Fin F.m), (∀ i ∈ l, i ∉ T) →
    ∀ (a : Matrix n n ℂ), a ∈ F.alg T → ∀ x, F.expectL l (a * x) = a * F.expectL l x
  | [], _, _, _, _ => rfl
  | i :: l, h, a, ha, x => by
    change F.E i (F.expectL l (a * x)) = a * F.E i (F.expectL l x)
    rw [expectL_mul_left T l (fun j hj => h j (List.mem_cons_of_mem _ hj)) a ha x]
    exact (F.basis i).cexp_mul_left _ (F.alg_le_gC (h i List.mem_cons_self) ha)

/-- The iterated expectation over factors outside `T` is right linear over the subalgebra of `T`. -/
theorem expectL_mul_right (T : Finset (Fin F.m)) : ∀ l : List (Fin F.m), (∀ i ∈ l, i ∉ T) →
    ∀ (a : Matrix n n ℂ), a ∈ F.alg T → ∀ x, F.expectL l (x * a) = F.expectL l x * a
  | [], _, _, _, _ => rfl
  | i :: l, h, a, ha, x => by
    change F.E i (F.expectL l (x * a)) = F.E i (F.expectL l x) * a
    rw [expectL_mul_right T l (fun j hj => h j (List.mem_cons_of_mem _ hj)) a ha x]
    exact (F.basis i).cexp_mul_right _ (F.alg_le_gC (h i List.mem_cons_self) ha)

/-- The expectation onto a factor-set algebra is a left module map over that algebra. -/
theorem expect_mul_left (T : Finset (Fin F.m)) {a : Matrix n n ℂ} (ha : a ∈ F.alg T)
    (x : Matrix n n ℂ) : F.expect T (a * x) = a * F.expect T x :=
  F.expectL_mul_left T _ (fun _ hi => F.mem_outside.1 hi) a ha x

/-- The conditional expectation onto the algebra of a set of factors is right linear over that
    algebra. -/
theorem expect_mul_right (T : Finset (Fin F.m)) {a : Matrix n n ℂ} (ha : a ∈ F.alg T)
    (x : Matrix n n ℂ) : F.expect T (x * a) = F.expect T x * a :=
  F.expectL_mul_right T _ (fun _ hi => F.mem_outside.1 hi) a ha x

/-- The iterated expectation preserves the trace. -/
theorem trace_expectL : ∀ (l : List (Fin F.m)) (x : Matrix n n ℂ),
    (F.expectL l x).trace = x.trace
  | [], _ => rfl
  | i :: l, x => by
    change (F.E i (F.expectL l x)).trace = x.trace
    rw [E, HomBasis.trace_cexp (F.simple i) (Classical.arbitrary n), trace_expectL l x]

/-- The conditional expectation onto the algebra of a set of factors preserves the trace. -/
theorem trace_expect (T : Finset (Fin F.m)) (x : Matrix n n ℂ) :
    (F.expect T x).trace = x.trace := F.trace_expectL _ x

/-- The iterated expectation commutes with the conjugate transpose. -/
theorem expectL_conjTranspose : ∀ (l : List (Fin F.m)) (x : Matrix n n ℂ),
    (F.expectL l x)ᴴ = F.expectL l xᴴ
  | [], _ => rfl
  | i :: l, x => by
    change (F.E i (F.expectL l x))ᴴ = F.E i (F.expectL l xᴴ)
    rw [E, HomBasis.cexp_conjTranspose, expectL_conjTranspose l x]

/-- The conditional expectation onto the algebra of a set of factors commutes with conjugate
    transpose. -/
theorem expect_conjTranspose (T : Finset (Fin F.m)) (x : Matrix n n ℂ) :
    (F.expect T x)ᴴ = F.expect T xᴴ := F.expectL_conjTranspose _ x

/-- The single-factor expectation commutes with the iterated expectation. -/
theorem E_expectL (i : Fin F.m) (l : List (Fin F.m)) (y : Matrix n n ℂ) :
    F.E i (F.expectL l y) = F.expectL l (F.E i y) := by
  induction l with
  | nil => rfl
  | cons j l ih =>
    have h1 : F.expectL (j :: l) y = F.E j (F.expectL l y) := rfl
    have h2 : F.expectL (j :: l) (F.E i y) = F.E j (F.expectL l (F.E i y)) := rfl
    rw [h1, h2, ← ih]
    exact LinearMap.congr_fun (F.E_comm i j) (F.expectL l y)

/-- The iterated expectation is self-adjoint for the trace pairing. -/
theorem trace_expectL_mul : ∀ (l : List (Fin F.m)) (x y : Matrix n n ℂ),
    ((F.expectL l x)ᴴ * y).trace = (xᴴ * F.expectL l y).trace
  | [], _, _ => rfl
  | i :: l, x, y => by
    change ((F.E i (F.expectL l x))ᴴ * y).trace = (xᴴ * F.E i (F.expectL l y)).trace
    rw [E, HomBasis.trace_cexp_mul (F.simple i) (Classical.arbitrary n), ← E,
      ← conjTranspose_conjTranspose (F.E i y), trace_expectL_mul l x, conjTranspose_conjTranspose, F.E_expectL]

/-- The expectation is self-adjoint for the trace form. -/
theorem trace_expect_mul (T : Finset (Fin F.m)) (x y : Matrix n n ℂ) :
    ((F.expect T x)ᴴ * y).trace = (xᴴ * F.expect T y).trace := F.trace_expectL_mul _ x y

/-- The iterated expectation preserves the parity of homogeneous elements. -/
theorem expectL_isHom {q : ZMod 2} : ∀ (l : List (Fin F.m)) {x : Matrix n n ℂ},
    IsHom par q x → IsHom par q (F.expectL l x) := by
  intro l
  induction l with
  | nil => intro x hx; rw [expectL, List.foldr_nil, LinearMap.id_apply]; exact hx
  | cons i l ih =>
    intro x hx
    rw [expectL, List.foldr_cons, LinearMap.comp_apply, ← expectL]
    exact (F.basis i).cexp_isHom (ih hx)

/-- The conditional expectation onto the algebra of a set of factors preserves homogeneity and
    degree. -/
theorem expect_isHom (T : Finset (Fin F.m)) {q : ZMod 2} {x : Matrix n n ℂ} (hx : IsHom par q x) :
    IsHom par q (F.expect T x) := F.expectL_isHom _ hx

/-- The iterated expectation preserves positive semidefiniteness of even elements. -/
theorem expectL_posSemidef : ∀ (l : List (Fin F.m)) {x : Matrix n n ℂ},
    x.PosSemidef → IsHom par 0 x → (F.expectL l x).PosSemidef := by
  intro l
  induction l with
  | nil => intro x hx _; rw [expectL, List.foldr_nil, LinearMap.id_apply]; exact hx
  | cons i l ih =>
    intro x hx he
    rw [expectL, List.foldr_cons, LinearMap.comp_apply, ← expectL]
    exact (F.basis i).cexp_posSemidef (ih hx he) (F.expectL_isHom l he)

/-- The expectation is positive on even positive elements. -/
theorem expect_posSemidef (T : Finset (Fin F.m)) {x : Matrix n n ℂ} (hx : x.PosSemidef)
    (he : IsHom par 0 x) : (F.expect T x).PosSemidef := F.expectL_posSemidef _ hx he

end Nonempty

end Factorization

end SymPlGH.Algebra.Super
