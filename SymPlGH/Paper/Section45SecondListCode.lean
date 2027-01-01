module

public import SymPlGH.Paper.Section45SecondListCheck
public import SymPlGH.Decision.Branch.RelCands

@[expose] public section

attribute [local simp] Function.swap

/-!
# Lemma 45.1(c): the list and its check computed from the code

The list of Lemma 45.1(c) and its check, as functions of the code. A code of the paper consists
of the degree `b` of its field, a basis with its multiplication table and the entries
(Section 39); here the entries are given by a `SheetCode` and the degree `b` is given with it.

* The twin classes are computed by the exact test of proportional rows (`sameB`):
  `secondReps` lists the least colour of each class, `secondIdx` numbers the class of a colour,
  and `secondClasses` is their number `m`.
* `secondOrd c b = n'_tor = lcm(1, …, 2bm²)`; `ω = exp(2πi/n'_tor)` is `ζ^16` for
  `ζ = exp(2πi/(16 n'_tor))`, whose real and imaginary parts are described exactly (`omegaIsos`).
* `secondCodeList c b`: the exponent tables `k` of order `m` below `n'_tor` with `k(0, 0) = 0`
  for which `R = ω^k` is a Hadamard matrix whose first row sum `S` has `|S|² = m`, decided by
  exact arithmetic.
* `secondCheck c b k`: the check, the identity
  `S · H(a'', a) H(a'', a') conj H(a, a') = ∑_α conj R(a'', α) R(a, α) R(a', α)` at the least
  colours of the classes, with `H(a'', a) H(a'', a') conj H(a, a')` read off the entries.

`secondCode_correct` proves that the computed list is the printed list and the computed check is
the printed check, for every `b`; `secondCode_lemma45_1c` is Lemma 45.1(c) with them, at `b` the
degree of the field.
-/

noncomputable section

namespace SymPlGH.Paper.SecondListCode

open scoped BigOperators Matrix ComplexConjugate

/-! ### Classes from a decided twin relation -/

section Classes

variable (same : ℕ → ℕ → Bool) (q : ℕ)

/-- The least colour of each class. -/
def classReps : List ℕ := (List.range q).filter fun x => (List.range x).all fun y => !same y x

/-- The number of the class of a colour among the least colours. -/
def idx (x : ℕ) : ℕ := (classReps same q).findIdx fun y => same y x

variable {same q} {m : ℕ} (cls : Fin q → Fin m)
  (hsame : ∀ x x' : Fin q, same x x' = true ↔ cls x = cls x')

include hsame

theorem mem_classReps {y : ℕ} : y ∈ classReps same q ↔ ∃ hy : y < q, ∀ z (hz : z < y),
    cls ⟨z, lt_trans hz hy⟩ ≠ cls ⟨y, hy⟩ := by
  unfold classReps
  rw [List.mem_filter, List.mem_range, List.all_eq_true]
  constructor
  · rintro ⟨hy, h⟩
    refine ⟨hy, fun z hz e => ?_⟩
    have := h z (List.mem_range.mpr hz)
    rw [(hsame ⟨z, _⟩ ⟨y, hy⟩).mpr e] at this
    exact Bool.false_ne_true (by simp at this)
  · rintro ⟨hy, h⟩
    refine ⟨hy, fun z hz => ?_⟩
    have hz' := List.mem_range.mp hz
    have : same z y = false := by
      by_contra hc
      exact h z hz' ((hsame ⟨z, lt_trans hz' hy⟩ ⟨y, hy⟩).mp (by simpa using hc))
    simp [this]

/-- The least colour of a class. -/
theorem exists_least (hcls : Function.Surjective cls) (a : Fin m) : ∃ y ∈ classReps same q, ∃ hy : y < q, cls ⟨y, hy⟩ = a := by
  classical
  obtain ⟨x, hx⟩ := hcls a
  let S := (Finset.univ.filter fun z : Fin q => cls z = a)
  have hS : S.Nonempty := ⟨x, by simp [S, hx]⟩
  set y := S.min' hS
  have hyS : y ∈ S := S.min'_mem hS
  have hya : cls y = a := (Finset.mem_filter.mp hyS).2
  refine ⟨y.val, (mem_classReps cls hsame).mpr ⟨y.isLt, fun z hz e => ?_⟩, y.isLt, hya⟩
  have hzS : (⟨z, lt_trans hz y.isLt⟩ : Fin q) ∈ S := by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [e]; exact hya
  have := S.min'_le _ hzS
  exact absurd this (not_le.mpr hz)

/-- Two least colours of one class are equal. -/
theorem classReps_eq {y y' : ℕ} (hy : y ∈ classReps same q) (hy' : y' ∈ classReps same q) (hyq : y < q)
    (hyq' : y' < q) (e : cls ⟨y, hyq⟩ = cls ⟨y', hyq'⟩) : y = y' := by
  obtain ⟨_, h⟩ := (mem_classReps cls hsame).mp hy
  obtain ⟨_, h'⟩ := (mem_classReps cls hsame).mp hy'
  rcases lt_trichotomy y y' with lt | eq | gt
  · exact absurd e (h' y lt)
  · exact eq
  · exact absurd e.symm (h y' gt)

theorem rep_lt {y : ℕ} (hy : y ∈ classReps same q) : y < q :=
  ((mem_classReps cls hsame).mp hy).1

theorem idx_lt (hcls : Function.Surjective cls) (x : Fin q) : idx same q x < (classReps same q).length := by
  apply List.findIdx_lt_length_of_exists
  obtain ⟨y, hy, hyq, e⟩ := exists_least cls hsame hcls (cls x)
  exact ⟨y, hy, (hsame ⟨y, hyq⟩ x).mpr e⟩

theorem cls_getElem_idx (hcls : Function.Surjective cls) (x : Fin q) :
    cls ⟨(classReps same q)[idx same q x]'(idx_lt cls hsame hcls x),
      rep_lt cls hsame (List.getElem_mem _)⟩ = cls x :=
  (hsame _ x).mp (List.findIdx_getElem (w := idx_lt cls hsame hcls x))

theorem idx_getElem (i : ℕ) (hi : i < (classReps same q).length) :
    idx same q (classReps same q)[i] = i := by
  unfold idx
  rw [List.findIdx_eq hi]
  have hq := rep_lt cls hsame (List.getElem_mem hi)
  refine ⟨(hsame ⟨_, hq⟩ ⟨_, hq⟩).mpr rfl, fun j hji => ?_⟩
  have hjq := rep_lt cls hsame (List.getElem_mem (lt_trans hji hi))
  by_contra hc
  have e := (hsame ⟨_, hjq⟩ ⟨_, hq⟩).mp (by simpa using hc)
  have := classReps_eq cls hsame (List.getElem_mem _) (List.getElem_mem hi) hjq hq e
  have nd : (classReps same q).Nodup := (List.nodup_range.filter _)
  exact absurd ((List.Nodup.getElem_inj_iff nd).mp this) (Nat.ne_of_lt hji)

/-- **The classes numbered by the least colours**: a bijection of the classes with the
numbers below the length of `classReps`, carrying the class of a colour `x` to `idx x`. -/
def classEquiv (hcls : Function.Surjective cls) : Fin m ≃ Fin (classReps same q).length where
  toFun a := ⟨idx same q ((exists_least cls hsame hcls a).choose), by
    obtain ⟨hy, hyq, -⟩ := (exists_least cls hsame hcls a).choose_spec
    exact idx_lt cls hsame hcls ⟨_, hyq⟩⟩
  invFun i := cls ⟨(classReps same q)[i.val], rep_lt cls hsame (List.getElem_mem i.isLt)⟩
  left_inv a := by
    obtain ⟨hy, hyq, ha⟩ := (exists_least cls hsame hcls a).choose_spec
    have := cls_getElem_idx cls hsame hcls ⟨_, hyq⟩
    simp only at this ⊢
    rw [this, ha]
  right_inv i := by
    apply Fin.ext
    simp only
    obtain ⟨hy, hyq, ha⟩ := (exists_least cls hsame hcls
      (cls ⟨(classReps same q)[i.val], rep_lt cls hsame (List.getElem_mem i.isLt)⟩)).choose_spec
    have e := classReps_eq cls hsame hy (List.getElem_mem i.isLt) hyq
      (rep_lt cls hsame (List.getElem_mem i.isLt)) ha
    rw [e]
    exact idx_getElem cls hsame i.val i.isLt

theorem classEquiv_cls (hcls : Function.Surjective cls) (x : Fin q) : (classEquiv cls hsame hcls (cls x)).val = idx same q x := by
  have h := (classEquiv cls hsame hcls).apply_symm_apply ⟨idx same q x, idx_lt cls hsame hcls x⟩
  have e : (classEquiv cls hsame hcls).symm ⟨idx same q x, idx_lt cls hsame hcls x⟩ = cls x :=
    cls_getElem_idx cls hsame hcls x
  rw [e] at h
  rw [h]

theorem length_classReps (hcls : Function.Surjective cls) : (classReps same q).length = m := by
  simpa using (Fintype.card_congr (classEquiv cls hsame hcls)).symm

end Classes

/-! ### A lift with its classes renumbered -/

section Relabel

open SymPlGH.Assembly

variable {q : ℕ} {D : Fin q → Fin q → ℂ}

/-- The same matrix with the classes of a lift numbered through a bijection. -/
def relabelClasses (L : OrdinaryLift D) {m' : ℕ} (σ : Fin L.order ≃ Fin m') : OrdinaryLift D where
  order := m'
  order_pos := by
    have := Fintype.card_congr σ
    simp only [Fintype.card_fin] at this
    rw [← this]; exact L.order_pos
  rowClass := σ ∘ L.rowClass
  colClass := σ ∘ L.colClass
  rowSize := L.rowSize
  colSize := L.colSize
  rowSize_pos := L.rowSize_pos
  colSize_pos := L.colSize_pos
  row_card := fun a => by
    rw [← L.row_card (σ.symm a)]
    exact Fintype.card_congr (Equiv.subtypeEquivRight fun x => by
      simp only [Function.comp_apply]; exact σ.eq_symm_apply.symm)
  col_card := fun a => by
    rw [← L.col_card (σ.symm a)]
    exact Fintype.card_congr (Equiv.subtypeEquivRight fun x => by
      simp only [Function.comp_apply]; exact σ.eq_symm_apply.symm)
  scale := L.scale
  scale_ne_zero := L.scale_ne_zero
  rowPhase := L.rowPhase
  colPhase := L.colPhase
  core := L.core.submatrix σ.symm σ.symm
  rowPhase_torsion := L.rowPhase_torsion
  colPhase_torsion := L.colPhase_torsion
  core_torsion := fun a b => L.core_torsion _ _
  hadamard := by
    have card : (m' : ℂ) = (L.order : ℂ) := by
      have := Fintype.card_congr σ
      simp only [Fintype.card_fin] at this
      rw [this]
    rw [Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv,
      L.hadamard, card]
    ext i j
    simp [Matrix.one_apply]
  entry := fun x y => by
    simp only [Function.comp_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply]
    exact L.entry x y
  class_eq := by rw [L.class_eq]
  phase_eq := L.phase_eq
  core_symmetric := by
    rw [Matrix.transpose_submatrix, L.core_symmetric]

theorem relabelClasses_core (L : OrdinaryLift D) {m' : ℕ} (σ : Fin L.order ≃ Fin m') (a b : Fin m') :
    (relabelClasses L σ).core a b = L.core (σ.symm a) (σ.symm b) := rfl

theorem relabelClasses_rowClass (L : OrdinaryLift D) {m' : ℕ} (σ : Fin L.order ≃ Fin m') (x : Fin q) :
    (relabelClasses L σ).rowClass x = σ (L.rowClass x) := rfl

end Relabel

/-! ### The list and the check as functions of the code -/

section Code

open SymPlGH.Decision.Run SymPlGH.Decision.RealTest SymPlGH.Decision.Arithmetic
open SymPlGH.Decision.Branch

variable (c : SheetCode) (b : ℕ)

/-- The exact test of twins. -/
def secondSame (x x' : ℕ) : Bool := sameB c.vars c.entry c.rows x x'

/-- The least colours of the classes. -/
def secondReps : List ℕ := classReps (secondSame c) c.rows

/-- The number `m` of the classes. -/
def secondClasses : ℕ := (secondReps c).length

/-- The number of the class of a colour. -/
def secondIdx (x : ℕ) : ℕ := idx (secondSame c) c.rows x

/-- `n'_tor = lcm(1, …, 2bm²)`. -/
def secondOrd : ℕ := torsionExp (b * secondClasses c ^ 2)

/-- The descriptions: those of the code, a zero padding, `Re ζ`, `Im ζ` for
`ζ = exp(2πi/(16 n'_tor))`, so that `ω = ζ^16`. -/
def secondVars : List Iso :=
  c.vars ++ List.replicate (2 * omegaVar c - c.vars.length) zeroIso ++
    [(omegaIsos (16 * secondOrd c b)).1, (omegaIsos (16 * secondOrd c b)).2]

/-- `R(a, α) = ω^{k(a, α)} = ζ^{16 k(a, α)}`. -/
def rNum (k : List (List ℕ)) (a α : ℕ) : NumC := NumC.npow (omegaNum c) (16 * kAt k a α)

/-- The first row sum `S`. -/
def sNum (k : List (List ℕ)) : NumC := sumR (secondClasses c) fun α => rNum c k 0 α

/-- `R Rᴴ = m I`. -/
def hadAtoms (k : List (List ℕ)) : List Atom :=
  (List.range (secondClasses c)).flatMap fun a => (List.range (secondClasses c)).flatMap fun a' =>
    eqAtoms (sumR (secondClasses c) fun α => NumC.mul (rNum c k a α) (NumC.conj (rNum c k a' α)))
      (NumC.ofInt (bif a == a' then (secondClasses c : ℤ) else 0))

/-- `S conj S = m`. -/
def normAtoms (k : List (List ℕ)) : List Atom :=
  eqAtoms (NumC.mul (sNum c k) (NumC.conj (sNum c k))) (NumC.ofInt (secondClasses c))

/-- The least colour of the class `a`. -/
def secondRepAt (a : ℕ) : ℕ := (secondReps c).getD a 0

/-- `H(a'', a) H(a'', a') conj H(a, a')` at colours `x, x', x''` of the classes `a, a', a''`:
`M(x'', x) M(x'', x') conj M(x, x') / (M(x'', x'') M(x, x) conj M(x, x))`. -/
def htNum (x x' x'' : ℕ) : NumC :=
  NumC.mul (NumC.mul (NumC.mul (c.entry x'' x) (c.entry x'' x')) (NumC.conj (c.entry x x')))
    (NumC.inv (NumC.mul (c.entry x'' x'') (NumC.mul (c.entry x x) (NumC.conj (c.entry x x)))))

/-- The identity of the check at the least colours. -/
def triAtoms (k : List (List ℕ)) : List Atom :=
  (List.range (secondClasses c)).flatMap fun a => (List.range (secondClasses c)).flatMap fun a' =>
    (List.range (secondClasses c)).flatMap fun a'' =>
      eqAtoms (NumC.mul (sNum c k) (htNum c (secondRepAt c a) (secondRepAt c a') (secondRepAt c a'')))
        (sumR (secondClasses c) fun α =>
          NumC.mul (NumC.mul (NumC.conj (rNum c k a'' α)) (rNum c k a α)) (rNum c k a' α))

/-- **The list of Lemma 45.1(c), from the code.** -/
def secondCodeList : List (List (List ℕ)) :=
  (relTables (secondClasses c) (secondClasses c) (secondOrd c b)).filter fun k =>
    (kAt k 0 0 == 0) && Spec.decideAt (secondVars c b) (hadAtoms c k ++ normAtoms c k)

instance (c : SheetCode) (b : ℕ) : NeZero (secondOrd c b) := ⟨(torsionExp_pos _).ne'⟩

/-- **The check of Lemma 45.1(c), from the code.** -/
def secondCheck (k : List (List ℕ)) : Bool := Spec.decideAt (secondVars c b) (triAtoms c k)

end Code

/-! ### The numbers of the code at the described reals -/

section Env

open SymPlGH.Decision.Run SymPlGH.Decision.RealTest SymPlGH.Decision.Arithmetic
open SymPlGH.Decision.Branch SymPlGH.Assembly SymPlGH.GHStatement

variable {q : ℕ} {P : Presentation q} {c : SheetCode} {b : ℕ}

/-- **The environment of the descriptions**: reals at which the descriptions of `secondVars`
hold, at which `ω = exp(2πi/n'_tor)` and the entries of the code are the entries of `D`. -/
theorem exists_env (hd : Denotes c (.ordinary P)) :
    ∃ y : ℕ → ℝ, (∀ as, Spec.decideAt (secondVars c b) as = true ↔ ∀ t ∈ as, Atom.Holds y t) ∧
      NumC.val y (omegaNum c) = Complex.exp (2 * Real.pi * Complex.I / (16 * secondOrd c b : ℕ)) ∧
      ∀ x x' : Fin q, NumC.Good y (c.entry x x') ∧
        NumC.val y (c.entry x x') = P.field.complexEmbedding (P.interaction.table x x') := by
  obtain ⟨-, hrows, hcols, L, hL, hent⟩ := hd
  change c.rows = q at hrows
  change c.cols = q at hcols
  set N := 16 * secondOrd c b
  have hN : 16 ≤ N := by have := torsionExp_pos (b * secondClasses c ^ 2); simp only [N, secondOrd]; omega
  set K₀ := omegaVar c
  set len := c.vars.length
  have hlen : L.length = len := (List.Forall₂.length_eq hL).symm
  have hK : K₀ = len + usedBound c := rfl
  have hlenK : len ≤ 2 * K₀ := by omega
  set Lx : List ℝ := List.replicate (2 * K₀ - len) 0 ++
    [Real.cos (2 * Real.pi / N), Real.sin (2 * Real.pi / N)]
  have hpre' : (L ++ List.replicate (2 * K₀ - len) (0 : ℝ)).length = 2 * K₀ := by
    simp [hlen]; omega
  have hcos : envOf (L ++ Lx) (2 * K₀) = Real.cos (2 * Real.pi / N) := by
    simp only [envOf, Lx]
    rw [← List.append_assoc, List.getD_eq_getElem _ _ (by simp [hlen]; omega),
      List.getElem_append_right (by rw [hpre'])]
    simp [hpre']
  have hsin : envOf (L ++ Lx) (2 * K₀ + 1) = Real.sin (2 * Real.pi / N) := by
    simp only [envOf, Lx]
    rw [← List.append_assoc, List.getD_eq_getElem _ _ (by simp [hlen]; omega),
      List.getElem_append_right (by rw [hpre']; omega)]
    simp [hpre']
  have hω : NumC.val (envOf (L ++ Lx)) (omegaNum c) =
      Complex.exp (2 * Real.pi * Complex.I / N) := by
    rw [omegaNum, NumC.val_ofCP, CP.eval_var]
    have e : Complex.exp (2 * Real.pi * Complex.I / N) =
        Complex.exp (((2 * Real.pi / N : ℝ) : ℂ) * Complex.I) := by
      congr 1; push_cast; ring
    rw [e]
    apply Complex.ext
    · simp only [CP.unknown]; rw [hcos, Complex.exp_ofReal_mul_I_re]
    · simp only [CP.unknown]; rw [hsin, Complex.exp_ofReal_mul_I_im]
  have hpad : ∀ a ∈ padAtoms c, Atom.Holds (envOf (L ++ Lx)) a := by
    intro a ha
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 ha
    obtain ⟨hj1, hj2⟩ := List.mem_filter.1 hj
    have hj1 := List.mem_range.1 hj1
    have hj2 : len ≤ j := by simpa using hj2
    rw [holds_zeroC, MPoly.eval_var]
    simp only [envOf, Lx]
    rw [← List.append_assoc, List.getD_eq_getElem _ _ (by simp [hlen]; omega),
      List.getElem_append_left (by rw [hpre']; omega),
      List.getElem_append_right (by rw [hlen]; omega)]
    simp
  have hL' : List.Forall₂ Describes (secondVars c b) (L ++ Lx) := by
    rw [secondVars, List.append_assoc]
    refine List.rel_append hL (List.rel_append (forall₂_replicate zeroIso_describes _) ?_)
    have hdesc := omegaIsos_describe hN
    exact .cons hdesc.1 (.cons hdesc.2 .nil)
  refine ⟨envOf (L ++ Lx), fun as => Spec.decideAt_iff hL' as, hω, fun x x' => ?_⟩
  have e := entry_congr c hlen hpad (x := x) (y := x') (hrows ▸ x.isLt) (hcols ▸ x'.isLt)
  exact ⟨e.2.2 (hent x x').1, e.1.trans (hent x x').2.symm⟩

end Env

/-! ### The atoms at the described reals -/

section Atoms

open SymPlGH.Decision.Run SymPlGH.Decision.RealTest SymPlGH.Decision.Arithmetic
open SymPlGH.Decision.Branch

variable {c : SheetCode} {b : ℕ} (y : ℕ → ℝ) {ω : ℂ} (hω : NumC.val y (omegaNum c) ^ 16 = ω)
  (k : List (List ℕ))

theorem forall_flatMap {α β : Type} (l : List α) (f : α → List β) (p : β → Prop) :
    (∀ t ∈ l.flatMap f, p t) ↔ ∀ x ∈ l, ∀ t ∈ f x, p t := by
  simp only [List.mem_flatMap]
  exact ⟨fun h x hx t ht => h t ⟨x, hx, ht⟩, fun h t ⟨x, hx, ht⟩ => h x hx t ht⟩

include hω

theorem rNum_spec (a α : ℕ) : NumC.Good y (rNum c k a α) ∧
    NumC.val y (rNum c k a α) = ω ^ kAt k a α :=
  ⟨NumC.good_npow _ (NumC.good_ofCP _ _) _, by rw [rNum, NumC.val_npow, pow_mul, hω]⟩

theorem sNum_spec : NumC.Good y (sNum c k) ∧
    NumC.val y (sNum c k) = ∑ α : Fin (secondClasses c), ω ^ kAt k 0 α := by
  obtain ⟨g, v⟩ := sumR_spec y (secondClasses c) (fun α => rNum c k 0 α)
    (fun i _ => (rNum_spec y hω k 0 i).1)
  exact ⟨g, by rw [sNum, v]; exact Finset.sum_congr rfl fun α _ => (rNum_spec y hω k 0 α).2⟩

theorem hadAtoms_iff : (∀ t ∈ hadAtoms c k, Atom.Holds y t) ↔
    ∀ a a' : Fin (secondClasses c), ∑ α : Fin (secondClasses c),
      ω ^ kAt k a α * starRingEnd ℂ (ω ^ kAt k a' α) =
        if a = a' then (secondClasses c : ℂ) else 0 := by
  unfold hadAtoms
  rw [forall_flatMap]
  simp only [forall_flatMap, List.mem_range]
  constructor
  · intro h a a'
    have hs := sumR_spec y (secondClasses c)
      (fun α => NumC.mul (rNum c k a α) (NumC.conj (rNum c k a' α)))
      (fun i _ => NumC.good_mul _ (rNum_spec y hω k a i).1
        (NumC.good_conj _ (rNum_spec y hω k a' i).1))
    have := (holds_eqAtoms y hs.1 (NumC.good_ofInt _ _)).mp (h a a.isLt a' a'.isLt)
    have hsum : ∑ α : Fin (secondClasses c), NumC.val y
        (NumC.mul (rNum c k a α) (NumC.conj (rNum c k a' α))) =
        ∑ α : Fin (secondClasses c), ω ^ kAt k a α * starRingEnd ℂ (ω ^ kAt k a' α) :=
      Finset.sum_congr rfl fun α _ => by
        rw [NumC.val_mul, NumC.val_conj, (rNum_spec y hω k a α).2, (rNum_spec y hω k a' α).2]
    rw [hs.2, NumC.val_ofInt, hsum] at this
    rw [this]
    by_cases e : a = a'
    · subst e; simp
    · have : ((a : ℕ) == (a' : ℕ)) = false := by
        simpa using fun h' => e (Fin.ext h')
      simp [this, e]
  · intro h a ha a' ha'
    have hs := sumR_spec y (secondClasses c)
      (fun α => NumC.mul (rNum c k a α) (NumC.conj (rNum c k a' α)))
      (fun i _ => NumC.good_mul _ (rNum_spec y hω k a i).1
        (NumC.good_conj _ (rNum_spec y hω k a' i).1))
    refine (holds_eqAtoms y hs.1 (NumC.good_ofInt _ _)).mpr ?_
    have h' := h ⟨a, ha⟩ ⟨a', ha'⟩
    have hsum : ∑ α : Fin (secondClasses c), NumC.val y
        (NumC.mul (rNum c k a α) (NumC.conj (rNum c k a' α))) =
        ∑ α : Fin (secondClasses c), ω ^ kAt k a α * starRingEnd ℂ (ω ^ kAt k a' α) :=
      Finset.sum_congr rfl fun α _ => by
        rw [NumC.val_mul, NumC.val_conj, (rNum_spec y hω k a α).2, (rNum_spec y hω k a' α).2]
    rw [hs.2, NumC.val_ofInt, hsum]
    change ∑ α : Fin (secondClasses c), ω ^ kAt k (⟨a, ha⟩ : Fin _) α *
      starRingEnd ℂ (ω ^ kAt k (⟨a', ha'⟩ : Fin _) α) = _
    rw [h']
    by_cases e : a = a'
    · subst e; simp
    · have e' : (⟨a, ha⟩ : Fin _) ≠ ⟨a', ha'⟩ := fun h'' => e (Fin.mk.inj h'')
      simp [e, e']

theorem normAtoms_iff : (∀ t ∈ normAtoms c k, Atom.Holds y t) ↔
    (∑ α : Fin (secondClasses c), ω ^ kAt k 0 α) *
      starRingEnd ℂ (∑ α : Fin (secondClasses c), ω ^ kAt k 0 α) = secondClasses c := by
  have hs := sNum_spec y hω k
  unfold normAtoms
  rw [holds_eqAtoms y (NumC.good_mul _ hs.1 (NumC.good_conj _ hs.1)) (NumC.good_ofInt _ _),
    NumC.val_mul, NumC.val_conj, hs.2, NumC.val_ofInt]
  push_cast; rfl

end Atoms

/-! ### Correctness -/

section Main

open SymPlGH.Decision.Run SymPlGH.Decision.RealTest SymPlGH.Decision.Arithmetic
open SymPlGH.Decision.Branch SymPlGH.Assembly SymPlGH.GHStatement SymPlGH.Hardness.Ordinary
open SymPlGH.Paper.SecondList SymPlGH.Evaluation.Parity PlanarCounting.Statement

theorem conj_eq_inv_of_torsion {z : ℂ} (h : ∃ n, 0 < n ∧ z ^ n = 1) : starRingEnd ℂ z = z⁻¹ := by
  obtain ⟨n, hn, hz⟩ := h
  have hnorm : ‖z‖ = 1 := Complex.norm_eq_one_of_pow_eq_one hz hn.ne'
  rw [Complex.inv_def, Complex.normSq_eq_norm_sq, hnorm]
  simp

variable {q : ℕ} {P : Presentation q}

/-- **The product of three entries of the factor, read off the entries of `D`.** -/
theorem htNum_spec {c : SheetCode} (y : ℕ → ℝ) (L : OrdLift P) (hdiag : ∀ a, L.core a a = 1)
    (vM : ∀ x x' : Fin q, NumC.Good y (c.entry x x') ∧
      NumC.val y (c.entry x x') = P.field.complexEmbedding (P.interaction.table x x'))
    (x x' x'' : Fin q) :
    NumC.Good y (htNum c x x' x'') ∧ NumC.val y (htNum c x x' x'') =
      L.core (L.rowClass x'') (L.rowClass x) * L.core (L.rowClass x'') (L.rowClass x') *
        starRingEnd ℂ (L.core (L.rowClass x) (L.rowClass x')) := by
  set d := fun u v : Fin q => P.field.complexEmbedding (P.interaction.table u v)
  have ent : ∀ u v, d u v = L.scale * L.rowPhase u * L.rowPhase v *
      L.core (L.rowClass u) (L.rowClass v) := fun u v => ord_entry L u v
  have hs := L.scale_ne_zero
  have hθ : ∀ u, L.rowPhase u ≠ 0 := fun u => rowPhase_ne L.toPeriodicLift u
  have hH : ∀ a a', L.core a a' ≠ 0 := fun a a' => core_ne L.toPeriodicLift a a'
  have cθ : ∀ u, starRingEnd ℂ (L.rowPhase u) = (L.rowPhase u)⁻¹ := fun u =>
    conj_eq_inv_of_torsion (L.rowPhase_torsion u)
  have cH : ∀ a a', starRingEnd ℂ (L.core a a') = (L.core a a')⁻¹ := fun a a' =>
    conj_eq_inv_of_torsion (L.core_torsion a a')
  have den : d x'' x'' * (d x x * starRingEnd ℂ (d x x)) ≠ 0 := by
    rw [ent, ent, map_mul, map_mul, map_mul, cθ, hdiag, hdiag, map_one]
    have : starRingEnd ℂ L.scale ≠ 0 := (map_ne_zero _).mpr hs
    field_simp [hθ x, hθ x'', this]
    simp [hs, hθ x'', this]
  have gden : NumC.Good y (NumC.mul (c.entry x'' x'') (NumC.mul (c.entry x x)
      (NumC.conj (c.entry x x)))) :=
    NumC.good_mul _ (vM x'' x'').1 (NumC.good_mul _ (vM x x).1 (NumC.good_conj _ (vM x x).1))
  have vden : NumC.val y (NumC.mul (c.entry x'' x'') (NumC.mul (c.entry x x)
      (NumC.conj (c.entry x x)))) = d x'' x'' * (d x x * starRingEnd ℂ (d x x)) := by
    rw [NumC.val_mul, NumC.val_mul, NumC.val_conj, (vM x'' x'').2, (vM x x).2]
  refine ⟨NumC.good_mul _ (NumC.good_mul _ (NumC.good_mul _ (vM x'' x).1 (vM x'' x').1)
    (NumC.good_conj _ (vM x x').1)) (NumC.good_inv _ (by rw [vden]; exact den)), ?_⟩
  rw [htNum, NumC.val_mul, NumC.val_inv, vden, NumC.val_mul, NumC.val_mul, NumC.val_conj,
    (vM x'' x).2, (vM x'' x').2, (vM x x').2]
  change d x'' x * d x'' x' * starRingEnd ℂ (d x x') * (d x'' x'' * (d x x * starRingEnd ℂ (d x x)))⁻¹ = _
  rw [ent, ent, ent, ent, ent]
  simp only [map_mul, cθ, cH, hdiag, map_one]
  have : starRingEnd ℂ L.scale ≠ 0 := (map_ne_zero _).mpr hs
  field_simp [hθ x, hθ x', hθ x'', hH, this]

/-- **The list and the check computed from the code** (Lemma 45.1(c)). Let `c` be a code of
`D` (the matrix of `P`), with the degree `b` given with it, and `L` a lift of `D` whose factor has
unit diagonal. There is a lift `L'` of `D` with unit diagonal whose classes are numbered as the
code numbers them, with `m = L'.order` classes, such that, for `ω = exp(2πi/n'_tor)`:
the matrices `ω^k`, `k` in the computed list `secondCodeList c b`, are exactly the members of the
list `secondList m n'_tor`; and for each of them the computed check `secondCheck c b k` holds if
and only if the check `PassesSecondList L' (ω^k)` holds. -/
theorem secondCode_correct {c : SheetCode} (hd : Denotes c (.ordinary P)) (L : OrdLift P)
    (hdiag : ∀ a, L.core a a = 1) (b : ℕ) :
    ∃ L' : OrdLift P, (∀ a, L'.core a a = 1) ∧ L'.order = secondClasses c ∧
      (∀ x, (L'.rowClass x : ℕ) = secondIdx c x) ∧
      (∀ R : Matrix (Fin L'.order) (Fin L'.order) ℂ, R ∈ secondList L'.order (secondOrd c b) ↔
        ∃ k ∈ secondCodeList c b, ∀ a α, R a α =
          Complex.exp (2 * Real.pi * Complex.I / (secondOrd c b)) ^ kAt k a α) ∧
      ∀ k ∈ secondCodeList c b, (secondCheck c b k = true ↔
        PassesSecondList L' (Matrix.of fun a α =>
          Complex.exp (2 * Real.pi * Complex.I / (secondOrd c b)) ^ kAt k a α)) := by
  obtain ⟨y, hdec, hζ, vM⟩ := exists_env (b := b) hd
  have hd' := hd
  obtain ⟨-, hrows, -, L0, hL0, hent⟩ := hd'
  change c.rows = q at hrows
  subst hrows
  set N := secondOrd c b
  set ω := Complex.exp (2 * Real.pi * Complex.I / N)
  have hN0 : 0 < N := torsionExp_pos _
  have hω : NumC.val y (omegaNum c) ^ 16 = ω := by
    rw [hζ, ← Complex.exp_nat_mul]
    congr 1
    push_cast
    field_simp
  have : NeZero N := ⟨hN0.ne'⟩
  have hprim : IsPrimitiveRoot ω N := Complex.isPrimitiveRoot_exp N hN0.ne'
  have tw : ∀ x x' : Fin c.rows, secondSame c x x' = true ↔ L.rowClass x = L.rowClass x' :=
    fun x x' => sameB_iff (m := c.rows) (k := c.rows) L.toPeriodicLift hL0
      (fun x j => hent x j) x x'
  have hcls : Function.Surjective L.rowClass := fun a => exists_row_of_class L a
  set σ := classEquiv L.rowClass tw hcls
  set L' := relabelClasses L σ
  have hm : L'.order = secondClasses c := rfl
  have : NeZero L'.order := ⟨L'.order_pos.ne'⟩
  have diag' : ∀ a, L'.core a a = 1 := fun a => hdiag _
  have rowClass' : ∀ x, (L'.rowClass x : ℕ) = secondIdx c x := fun x =>
    classEquiv_cls L.rowClass tw hcls x
  -- the matrices of the tables
  let Rk : List (List ℕ) → Matrix (Fin L'.order) (Fin L'.order) ℂ :=
    fun k => Matrix.of fun a α => ω ^ kAt k a α
  have hadIff : ∀ k, Spec.decideAt (secondVars c b) (hadAtoms c k) = true ↔
      Rk k * (Rk k)ᴴ = (L'.order : ℂ) • (1 : Matrix (Fin L'.order) (Fin L'.order) ℂ) := by
    intro k
    rw [hdec, hadAtoms_iff y hω k]
    change (∀ a a' : Fin L'.order, ∑ α : Fin L'.order,
      ω ^ kAt k a α * starRingEnd ℂ (ω ^ kAt k a' α) = if a = a' then (L'.order : ℂ) else 0) ↔ _
    constructor
    · intro h; ext a a'
      simp only [Rk, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
        Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
        RCLike.star_def]
      exact h a a'
    · intro h a a'
      have := Matrix.ext_iff.mpr h a a'
      simp only [Rk, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
        Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
        RCLike.star_def] at this
      exact this
  have normIff : ∀ k, Spec.decideAt (secondVars c b) (normAtoms c k) = true ↔
      ‖∑ α, Rk k 0 α‖ ^ 2 = L'.order := by
    intro k
    rw [hdec, normAtoms_iff y hω k, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    change _ ↔ ‖∑ α : Fin L'.order, ω ^ kAt k 0 α‖ ^ 2 = (secondClasses c : ℝ)
    norm_cast
  have listIff : ∀ k, k ∈ secondCodeList c b ↔ k ∈ relTables (secondClasses c) (secondClasses c) N ∧
      kAt k 0 0 = 0 ∧ Rk k * (Rk k)ᴴ = (L'.order : ℂ) • (1 : Matrix (Fin L'.order) (Fin L'.order) ℂ) ∧
      ‖∑ α, Rk k 0 α‖ ^ 2 = L'.order := by
    intro k
    unfold secondCodeList
    rw [List.mem_filter, Bool.and_eq_true, beq_iff_eq, Spec.decideAt, ← Spec.decideAt]
    have split : Spec.decideAt (secondVars c b) (hadAtoms c k ++ normAtoms c k) = true ↔
        Spec.decideAt (secondVars c b) (hadAtoms c k) = true ∧
          Spec.decideAt (secondVars c b) (normAtoms c k) = true := by
      rw [hdec, hdec, hdec, List.forall_mem_append]
    rw [split, hadIff, normIff]
  have memList : ∀ k ∈ secondCodeList c b, Rk k ∈ secondList L'.order N := by
    intro k hk
    obtain ⟨-, h0, had, hS⟩ := (listIff k).mp hk
    refine mem_secondList.mpr ⟨fun a α => ?_, had, ?_, hS⟩
    · change (ω ^ kAt k a α) ^ N = 1
      rw [← pow_mul, mul_comm, pow_mul, hprim.pow_eq_one, one_pow]
    · change ω ^ kAt k (0 : Fin L'.order) (0 : Fin L'.order) = 1
      rw [show ((0 : Fin L'.order) : ℕ) = 0 from rfl, h0, pow_zero]
  refine ⟨L', diag', hm, rowClass', fun R => ⟨fun hR => ?_, ?_⟩, fun k hk => ?_⟩
  · -- a member gives a table
    obtain ⟨roots, had, h00, hS⟩ := mem_secondList.mp hR
    have hj : ∀ a α, ∃ j < N, ω ^ j = R a α := fun a α => hprim.eq_pow_of_pow_eq_one (roots a α)
    choose jf hjN hjf using hj
    let kList : List (List ℕ) := (List.range L'.order).map fun a => (List.range L'.order).map fun α =>
      if h : a < L'.order ∧ α < L'.order then jf ⟨a, h.1⟩ ⟨α, h.2⟩ else 0
    have hkAt : ∀ a α : Fin L'.order, kAt kList a α = jf a α := by
      intro a α
      simp [kAt, kList, List.getD_eq_getElem?_getD, a.isLt, α.isLt]
    have hRk : Rk kList = R := by
      ext a α; change ω ^ kAt kList a α = R a α; rw [hkAt, hjf]
    refine ⟨kList, (listIff kList).mpr ⟨?_, ?_, by rw [hRk]; exact had, by rw [hRk]; exact hS⟩,
      fun a α => by rw [← hjf, hkAt]⟩
    · rw [relTables, mem_sectionsL, forall₂_mem_replicate]
      refine ⟨by simp [kList, hm], fun row hrow => ?_⟩
      simp only [kList, List.mem_map, List.mem_range] at hrow
      obtain ⟨a, ha, rfl⟩ := hrow
      rw [mem_sectionsL, forall₂_mem_replicate]
      refine ⟨by simp [hm], fun j hj => ?_⟩
      simp only [List.mem_map, List.mem_range] at hj
      obtain ⟨α, hα, rfl⟩ := hj
      split_ifs
      · exact List.mem_range.mpr (hjN _ _)
      · exact List.mem_range.mpr hN0
    · have e := hkAt 0 0
      have h1 : ω ^ jf 0 0 = 1 := by rw [hjf]; exact h00
      have := (hprim.pow_eq_one_iff_dvd _).mp h1
      have hz : jf 0 0 = 0 := Nat.eq_zero_of_dvd_of_lt this (hjN 0 0)
      rw [show ((0 : Fin L'.order) : ℕ) = 0 from rfl] at e
      rw [e, hz]
  · rintro ⟨k, hk, hR⟩
    have e : R = Rk k := by ext a α; exact hR a α
    rw [e]; exact memList k hk
  · -- the check
    have hR := memList k hk
    rw [passesSecondList_iff L' hR]
    rw [secondCheck, hdec]
    unfold triAtoms
    simp only [forall_flatMap, List.mem_range]
    have hS := sNum_spec y hω k
    have hrep : ∀ a : Fin L'.order, ∃ h : secondRepAt c a < c.rows, L.rowClass ⟨secondRepAt c a, h⟩ = σ.symm a := by
      intro a
      have ha : (a : ℕ) < (secondReps c).length := a.isLt
      have e1 : secondRepAt c a = (secondReps c)[(a : ℕ)] := by
        simp [secondRepAt, List.getD_eq_getElem?_getD, ha]
      have hq : (secondReps c)[(a : ℕ)] < c.rows := rep_lt L.rowClass tw (List.getElem_mem ha)
      refine ⟨e1 ▸ hq, ?_⟩
      have : σ.symm a = L.rowClass ⟨(secondReps c)[(a : ℕ)], hq⟩ := rfl
      rw [this]
      exact congrArg L.rowClass (Fin.ext e1)
    have vtri : ∀ a a' a'' : Fin L'.order,
        NumC.Good y (htNum c (secondRepAt c a) (secondRepAt c a') (secondRepAt c a'')) ∧
        NumC.val y (htNum c (secondRepAt c a) (secondRepAt c a') (secondRepAt c a'')) =
          L'.core a'' a * L'.core a'' a' * starRingEnd ℂ (L'.core a a') := by
      intro a a' a''
      obtain ⟨h1, e1⟩ := hrep a
      obtain ⟨h2, e2⟩ := hrep a'
      obtain ⟨h3, e3⟩ := hrep a''
      have h := htNum_spec y L hdiag vM ⟨_, h1⟩ ⟨_, h2⟩ ⟨_, h3⟩
      rw [e1, e2, e3] at h
      exact h
    have vsum : ∀ a a' a'' : Fin L'.order,
        NumC.Good y (sumR (secondClasses c) fun α =>
          NumC.mul (NumC.mul (NumC.conj (rNum c k a'' α)) (rNum c k a α)) (rNum c k a' α)) ∧
        NumC.val y (sumR (secondClasses c) fun α =>
          NumC.mul (NumC.mul (NumC.conj (rNum c k a'' α)) (rNum c k a α)) (rNum c k a' α)) =
          ∑ α, star (Rk k a'' α) * Rk k a α * Rk k a' α := by
      intro a a' a''
      obtain ⟨g, v⟩ := sumR_spec y (secondClasses c) (fun α =>
        NumC.mul (NumC.mul (NumC.conj (rNum c k a'' α)) (rNum c k a α)) (rNum c k a' α))
        (fun i _ => NumC.good_mul _ (NumC.good_mul _ (NumC.good_conj _ (rNum_spec y hω k a'' i).1)
          (rNum_spec y hω k a i).1) (rNum_spec y hω k a' i).1)
      refine ⟨g, ?_⟩
      rw [v]
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [NumC.val_mul, NumC.val_mul, NumC.val_conj, (rNum_spec y hω k a'' α).2,
        (rNum_spec y hω k a α).2, (rNum_spec y hω k a' α).2]
      rfl
    have Sval : ∑ α, Rk k 0 α = NumC.val y (sNum c k) := by rw [hS.2]; rfl
    constructor
    · intro h a a' a''
      have := (holds_eqAtoms y (NumC.good_mul _ hS.1 (vtri a a' a'').1) (vsum a a' a'').1).mp
        (h a a.isLt a' a'.isLt a'' a''.isLt)
      rw [NumC.val_mul, (vtri a a' a'').2, (vsum a a' a'').2] at this
      rw [Sval]; exact this
    · intro h a ha a' ha' a'' ha''
      refine (holds_eqAtoms y (NumC.good_mul _ hS.1 (vtri ⟨a, ha⟩ ⟨a', ha'⟩ ⟨a'', ha''⟩).1)
        (vsum ⟨a, ha⟩ ⟨a', ha'⟩ ⟨a'', ha''⟩).1).mpr ?_
      rw [NumC.val_mul, (vtri ⟨a, ha⟩ ⟨a', ha'⟩ ⟨a'', ha''⟩).2,
        (vsum ⟨a, ha⟩ ⟨a', ha'⟩ ⟨a'', ha''⟩).2, ← Sval]
      exact h _ _ _

/-- **Lemma 45.1(c) from the code, at the degree of the field.** With `b` the degree of the
field of the code, for a code of the table of a factor `L` with unit diagonal and `m ≥ 2` classes:
after renumbering the classes as computed, every member of the printed list passing the check
gives a sorted problem (when the odd moments vanish), and when `D` has the FRT some table of the
computed list passes the computed check and gives a sheet with the FRT. -/
theorem secondCode_lemma45_1c {c : SheetCode} (hd : Denotes c (.ordinary P)) (L : OrdLift P)
    (hdiag : ∀ a, L.core a a = 1) (h2 : 2 ≤ secondClasses c) :
    ∃ L' : OrdLift P, (∀ a, L'.core a a = 1) ∧ L'.order = secondClasses c ∧
      (∀ x, (L'.rowClass x : ℕ) = secondIdx c x) ∧
      (OddMomentsVanish L' → ∀ k ∈ secondCodeList c P.field.dimension,
        secondCheck c P.field.dimension k = true →
        Nonempty (PeriodicLift (memberB L' (Matrix.of fun a α =>
          Complex.exp (2 * Real.pi * Complex.I / (secondOrd c P.field.dimension)) ^ kAt k a α))) ∧
        ∀ (F : ExactFieldPresentation) (B : Fin q → Fin L'.order → F.K),
          (∀ x α, F.complexEmbedding (B x α) = memberB L' (Matrix.of fun a α =>
            Complex.exp (2 * Real.pi * Complex.I / (secondOrd c P.field.dimension)) ^
              kAt k a α) x α) →
          (EdgeProblem.sorted F B).FRT → (EdgeProblem.ordinary P).FRT) ∧
      ((EdgeProblem.ordinary P).FRT → ∃ k ∈ secondCodeList c P.field.dimension,
        secondCheck c P.field.dimension k = true ∧
        ∃ (F : ExactFieldPresentation) (B : Fin q → Fin L'.order → F.K),
          (∀ x α, F.complexEmbedding (B x α) = memberB L' (Matrix.of fun a α =>
            Complex.exp (2 * Real.pi * Complex.I / (secondOrd c P.field.dimension)) ^
              kAt k a α) x α) ∧
          (EdgeProblem.sorted F B).IsSheet ∧ (EdgeProblem.sorted F B).FRT) := by
  obtain ⟨L', diag', hm, rowClass', hlist, hcheck⟩ := secondCode_correct hd L hdiag P.field.dimension
  have h2' : 2 ≤ L'.order := hm ▸ h2
  refine ⟨L', diag', hm, rowClass', fun hodd k hk hc => ?_, fun frt => ?_⟩
  · exact secondList_sound L' diag' h2' hodd ((hlist _).mpr ⟨k, hk, fun a α => rfl⟩)
      ((hcheck k hk).mp hc)
  · obtain ⟨R, hR, pass, F, B, hB, sheet, frtS⟩ := secondList_complete L' diag' h2' frt
    have hR' : R ∈ secondList L'.order (secondOrd c P.field.dimension) := by
      convert hR using 2
      rw [hm]; rfl
    obtain ⟨k, hk, hRk⟩ := (hlist R).mp hR'
    have hReq : R = Matrix.of fun (a α : Fin L'.order) =>
        Complex.exp (2 * Real.pi * Complex.I / (secondOrd c P.field.dimension)) ^ kAt k a α := by
      ext a α; exact hRk a α
    subst hReq
    exact ⟨k, hk, (hcheck k hk).mpr pass, F, B, hB, sheet, frtS⟩

end Main

end SymPlGH.Paper.SecondListCode
