module

public import SymPlGH.Decision.Run.EmbeddingSearch
public import SymPlGH.Structure.Lift.Tests

/-!
# Exact tests on described numbers

Section 40 (equality and order are tested by binding the unique roots satisfying the
descriptions in a sentence about real numbers, Section 45; the two ranks and every profile are checked by the cross
equations of Section 20).

The numbers the decision procedure handles are fractions of complex
polynomials with integer coefficients in finitely many real variables
(`NumC`): the real and imaginary parts of the selected embedding and any
further described real algebraic numbers (square roots of levels, for
example). Their value at an environment is `NumC.val`. Arithmetic and
conjugation are syntactic and commute with `val` (`val_add`, `val_mul`, …).
Every test is a formula whose truth is the intended relation of the values,
provided the denominators do not vanish:

* `eqAtoms a b`: equality; `zeroAtoms a.1`: vanishing;
* `reLtAtom a b`: order of real parts; `imZeroAtom a`: the value is real;
* `goodF a`: nonvanishing denominator;
* `minorAtoms u v`: all two-by-two minors of two rows vanish;
  `rowsProportional_iff_minors` identifies this with the proportionality
  predicate `SymPlGH.Structure.RowsProportional` of Lemma 18.4 for nonzero rows.

With descriptions of the variables, `decide_described` turns each into a
call of the real solver. Program builders for all operations are at the
end (`Prog.numAdd`, …), each with its `eval` lemma.
-/

@[expose] public section

namespace SymPlGH.Decision.Run

open SymPlGH.Decision.RealTest SymPlGH.Algorithm.Language Expr

namespace CP

/-- `MPoly` of the real part of `p * conj q`. -/
def reMulConj (p q : CP) : MPoly := (CP.mul p (CP.conj q)).1

/-- `MPoly` of the imaginary part of `p * conj q`. -/
def imMulConj (p q : CP) : MPoly := (CP.mul p (CP.conj q)).2

/-- The polynomial `reMulConj p q` evaluates to the real part of `p q̄`. -/
theorem eval_reMulConj (y : ℕ → ℝ) (p q : CP) :
    MPoly.eval y (reMulConj p q) = (p.eval y * starRingEnd ℂ (q.eval y)).re := by
  have := CP.eval_mul y p (CP.conj q)
  rw [CP.eval_conj] at this
  rw [← this]; rfl

end CP

/-- A fraction of two complex polynomials. -/
abbrev NumC := CP × CP

namespace NumC

variable (y : ℕ → ℝ)

/-- The value. -/
noncomputable def val (a : NumC) : ℂ := a.1.eval y / a.2.eval y

/-- The denominator does not vanish. -/
def Good (a : NumC) : Prop := a.2.eval y ≠ 0

/-- A complex polynomial as a fraction. -/
def ofCP (p : CP) : NumC := (p, CP.int 1)

/-- The sum of two described fractions. -/
def add (a b : NumC) : NumC := (CP.add (CP.mul a.1 b.2) (CP.mul b.1 a.2), CP.mul a.2 b.2)
/-- The negation of a described fraction. -/
def neg (a : NumC) : NumC := (CP.neg a.1, a.2)
/-- The difference of two described fractions. -/
def sub (a b : NumC) : NumC := add a (neg b)
/-- The product of two described fractions. -/
def mul (a b : NumC) : NumC := (CP.mul a.1 b.1, CP.mul a.2 b.2)
/-- The complex conjugate of a described fraction. -/
def conj (a : NumC) : NumC := (CP.conj a.1, CP.conj a.2)
/-- The inverse; good when the value is nonzero. -/
def inv (a : NumC) : NumC := (a.2, a.1)

/-- A complex polynomial, as a described number, has its value. -/
@[simp] theorem val_ofCP (p : CP) : val y (ofCP p) = p.eval y := by simp [val, ofCP]

/-- A complex polynomial, as a described number, is well defined. -/
theorem good_ofCP (p : CP) : Good y (ofCP p) := by simp [Good, ofCP]

/-- The value of a sum of well-defined described numbers is the sum of the values. -/
theorem val_add {a b : NumC} (ha : Good y a) (hb : Good y b) :
    val y (add a b) = val y a + val y b := by
  simp only [val, add, CP.eval_add, CP.eval_mul]
  rw [div_add_div _ _ ha hb]
  ring

/-- Sums of well-defined described numbers are well defined. -/
theorem good_add {a b : NumC} (ha : Good y a) (hb : Good y b) : Good y (add a b) := by
  simp only [Good, add, CP.eval_mul]; exact mul_ne_zero ha hb

/-- The value of a negated described number is the negated value. -/
@[simp] theorem val_neg (a : NumC) : val y (neg a) = - val y a := by
  simp [val, neg, neg_div]

/-- The negation of a defined number code is defined. -/
theorem good_neg {a : NumC} (ha : Good y a) : Good y (neg a) := ha

/-- The value of a difference of well-defined described numbers is the difference of the values. -/
theorem val_sub {a b : NumC} (ha : Good y a) (hb : Good y b) :
    val y (sub a b) = val y a - val y b := by
  rw [sub, val_add y ha (good_neg y hb), val_neg, sub_eq_add_neg]

/-- Differences of well-defined described numbers are well defined. -/
theorem good_sub {a b : NumC} (ha : Good y a) (hb : Good y b) : Good y (sub a b) :=
  good_add y ha (good_neg y hb)

/-- The value of a product of described numbers is the product of the values. -/
@[simp] theorem val_mul (a b : NumC) : val y (mul a b) = val y a * val y b := by
  simp [val, mul, mul_div_mul_comm]

/-- Products of well-defined described numbers are well defined. -/
theorem good_mul {a b : NumC} (ha : Good y a) (hb : Good y b) : Good y (mul a b) := by
  simp only [Good, mul, CP.eval_mul]; exact mul_ne_zero ha hb

/-- The value of the conjugate described number is the conjugate value. -/
@[simp] theorem val_conj (a : NumC) : val y (conj a) = starRingEnd ℂ (val y a) := by
  simp [val, conj, map_div₀]

/-- Conjugates of well-defined described numbers are well defined. -/
theorem good_conj {a : NumC} (ha : Good y a) : Good y (conj a) := by
  simpa [Good, conj] using ha

/-- The value of the inverse described number is the inverse value. -/
theorem val_inv (a : NumC) : val y (inv a) = (val y a)⁻¹ := by
  simp [val, inv, inv_div]

/-- The inverse of a described number of nonzero value is well defined. -/
theorem good_inv {a : NumC} (h : val y a ≠ 0) : Good y (inv a) := by
  intro h0
  exact h (by simp only [inv] at h0; simp [val, h0])

end NumC

/-! ### Test atoms -/

/-- `a = b` (cross-multiplied). -/
def eqAtoms (a b : NumC) : List Atom := zeroAtoms (CP.sub (CP.mul a.1 b.2) (CP.mul b.1 a.2))

/-- The equality atoms of two well-defined described numbers hold exactly when their values are
    equal. -/
theorem holds_eqAtoms (y : ℕ → ℝ) {a b : NumC} (ha : NumC.Good y a) (hb : NumC.Good y b) :
    (∀ t ∈ eqAtoms a b, Atom.Holds y t) ↔ NumC.val y a = NumC.val y b := by
  rw [eqAtoms, holds_zeroAtoms, CP.eval_sub, CP.eval_mul, CP.eval_mul, sub_eq_zero,
    NumC.val, NumC.val, div_eq_div_iff ha hb]

/-- `a = 0`. -/
theorem holds_zeroAtoms_val (y : ℕ → ℝ) {a : NumC} (ha : NumC.Good y a) :
    (∀ t ∈ zeroAtoms a.1, Atom.Holds y t) ↔ NumC.val y a = 0 := by
  rw [holds_zeroAtoms, NumC.val, div_eq_zero_iff, or_iff_left ha]

/-- The negative sign condition. -/
def negC : Cond := (true, false, false)

/-- `Re a < Re b`: `Re(a₁ ā₂) |b₂|² < Re(b₁ b̄₂) |a₂|²`. -/
def reLtAtom (a b : NumC) : Atom :=
  (MPoly.sub (MPoly.mul (CP.reMulConj a.1 a.2) (CP.reMulConj b.2 b.2))
    (MPoly.mul (CP.reMulConj b.1 b.2) (CP.reMulConj a.2 a.2)), negC)

/-- `Im a = 0`. -/
def imZeroAtom (a : NumC) : Atom := (CP.imMulConj a.1 a.2, zeroC)

/-- The denominator does not vanish. -/
def goodF (a : NumC) : RFormula := .not (conjF (zeroAtoms a.2))

/-- All two-by-two minors of the rows `u`, `v` vanish. -/
def minorAtoms (u v : List NumC) : List Atom :=
  (List.range u.length).flatMap fun i => (List.range u.length).flatMap fun j =>
    eqAtoms (NumC.mul (u.getD i (CP.int 0, CP.int 1)) (v.getD j (CP.int 0, CP.int 1)))
      (NumC.mul (u.getD j (CP.int 0, CP.int 1)) (v.getD i (CP.int 0, CP.int 1)))

/-- The minor atoms of two lists of well-defined described numbers hold exactly when the
    corresponding vectors are proportional. -/
theorem holds_minorAtoms (y : ℕ → ℝ) (u v : List NumC)
    (hu : ∀ a ∈ u, NumC.Good y a) (hv : ∀ a ∈ v, NumC.Good y a) (hlen : v.length = u.length) :
    (∀ t ∈ minorAtoms u v, Atom.Holds y t) ↔
      ∀ i < u.length, ∀ j < u.length,
        NumC.val y (u.getD i (CP.int 0, CP.int 1)) * NumC.val y (v.getD j (CP.int 0, CP.int 1)) =
          NumC.val y (u.getD j (CP.int 0, CP.int 1)) * NumC.val y (v.getD i (CP.int 0, CP.int 1)) := by
  have gu : ∀ i < u.length, NumC.Good y (u.getD i (CP.int 0, CP.int 1)) := fun i hi => by
    rw [List.getD_eq_getElem _ _ hi]; exact hu _ (List.getElem_mem hi)
  have gv : ∀ i < u.length, NumC.Good y (v.getD i (CP.int 0, CP.int 1)) := fun i hi => by
    rw [List.getD_eq_getElem _ _ (hlen ▸ hi)]; exact hv _ (List.getElem_mem _)
  simp only [minorAtoms, List.mem_flatMap, List.mem_range]
  constructor
  · intro h i hi j hj
    rw [← NumC.val_mul, ← NumC.val_mul]
    exact (holds_eqAtoms y (NumC.good_mul y (gu i hi) (gv j hj))
      (NumC.good_mul y (gu j hj) (gv i hi))).1 fun t ht => h t ⟨i, hi, j, hj, ht⟩
  · rintro h t ⟨i, hi, j, hj, ht⟩
    refine (holds_eqAtoms y (NumC.good_mul y (gu i hi) (gv j hj))
      (NumC.good_mul y (gu j hj) (gv i hi))).2 ?_ t ht
    rw [NumC.val_mul, NumC.val_mul]
    exact h i hi j hj

/-! ### Proportionality by minors -/

/-- Two nonzero rows are proportional iff all their minors vanish. -/
theorem proportional_iff_minors {ι : Type*} (u v : ι → ℂ) (hu : ∃ i, u i ≠ 0)
    (hv : ∃ i, v i ≠ 0) :
    (∃ c : ℂ, c ≠ 0 ∧ ∀ i, u i = c * v i) ↔ ∀ i j, u i * v j = u j * v i := by
  constructor
  · rintro ⟨c, -, h⟩ i j
    rw [h i, h j]; ring
  · intro h
    obtain ⟨k, hk⟩ := hv
    obtain ⟨m, hm⟩ := hu
    refine ⟨u k / v k, ?_, fun i => ?_⟩
    · intro h0
      rw [div_eq_zero_iff, or_iff_left hk] at h0
      have := h m k
      rw [h0, zero_mul] at this
      exact hm (by simpa [hk] using this)
    · have := h i k
      field_simp
      rw [this]

/-- **Proportionality by minors** (Lemma 18.4 and Section 40). -/
theorem rowsProportional_iff_minors {l r : ℕ} (A : Fin l → Fin r → ℂ) (x x' : Fin l)
    (hx : ∃ y, A x y ≠ 0) (hx' : ∃ y, A x' y ≠ 0) :
    SymPlGH.Structure.RowsProportional A x x' ↔ ∀ y y', A x y * A x' y' = A x y' * A x' y :=
  proportional_iff_minors (A x) (A x') hx hx'

/-! ### Programs -/

namespace Prog

open SymPlGH.Decision.RealTest.Prog

/-- Fractions of complex polynomials. -/
abbrev numT : Ty := .prod cpT cpT

example : numT.denote = NumC := rfl

variable {Γ : List Ty}

/-- `CP.add`. -/
def cpAdd (a b : Expr Γ cpT) : Expr Γ cpT := .pair (mpAdd (fst a) (fst b)) (mpAdd (snd a) (snd b))

/-- The program `cpAdd` evaluates to `CP.add (a.eval env) (b.eval env)`. -/
@[simp] theorem eval_cpAdd (env : Env Γ) (a b : Expr Γ cpT) :
    (cpAdd a b).eval env = CP.add (a.eval env) (b.eval env) := rfl

/-- `CP.neg`. -/
def cpNeg (a : Expr Γ cpT) : Expr Γ cpT := .pair (mpNeg (fst a)) (mpNeg (snd a))

/-- The program `cpNeg` evaluates to `CP.neg (a.eval env)`. -/
@[simp] theorem eval_cpNeg (env : Env Γ) (a : Expr Γ cpT) :
    (cpNeg a).eval env = CP.neg (a.eval env) := by simp [cpNeg, CP.neg]

/-- `CP.conj`. -/
def cpConj (a : Expr Γ cpT) : Expr Γ cpT := .pair (fst a) (mpNeg (snd a))

/-- The program `cpConj` evaluates to `CP.conj (a.eval env)`. -/
@[simp] theorem eval_cpConj (env : Env Γ) (a : Expr Γ cpT) :
    (cpConj a).eval env = CP.conj (a.eval env) := by simp [cpConj, CP.conj]

/-- `NumC.add`. -/
def numAddP : Expr [.prod numT numT] numT :=
  .pair (cpAdd (cpMul (fst (fst v0)) (snd (snd v0))) (cpMul (fst (snd v0)) (snd (fst v0))))
    (cpMul (snd (fst v0)) (snd (snd v0)))

/-- The program `numAddP` evaluates to `NumC.add env.1.1 env.1.2`. -/
@[simp] theorem eval_numAddP (env : Env [.prod numT numT]) :
    numAddP.eval env = NumC.add env.1.1 env.1.2 := by
  rw [numAddP, eval_pair, eval_cpAdd, eval_cpMul, eval_cpMul, eval_cpMul]
  rfl

/-- The expression for the sum of two described numbers. -/
def numAdd (a b : Expr Γ numT) : Expr Γ numT := call numAddP (.pair a b)

/-- The program `numAdd` evaluates to `NumC.add (a.eval env) (b.eval env)`. -/
@[simp] theorem eval_numAdd (env : Env Γ) (a b : Expr Γ numT) :
    (numAdd a b).eval env = NumC.add (a.eval env) (b.eval env) := by simp [numAdd]

/-- `NumC.mul`. -/
def numMul (a b : Expr Γ numT) : Expr Γ numT :=
  .pair (cpMul (fst a) (fst b)) (cpMul (snd a) (snd b))

/-- The program `numMul` evaluates to `NumC.mul (a.eval env) (b.eval env)`. -/
@[simp] theorem eval_numMul (env : Env Γ) (a b : Expr Γ numT) :
    (numMul a b).eval env = NumC.mul (a.eval env) (b.eval env) := by simp [numMul, NumC.mul]

/-- `NumC.neg`. -/
def numNeg (a : Expr Γ numT) : Expr Γ numT := .pair (cpNeg (fst a)) (snd a)

/-- The program `numNeg` evaluates to `NumC.neg (a.eval env)`. -/
@[simp] theorem eval_numNeg (env : Env Γ) (a : Expr Γ numT) :
    (numNeg a).eval env = NumC.neg (a.eval env) := by simp [numNeg, NumC.neg]

/-- `NumC.sub`. -/
def numSub (a b : Expr Γ numT) : Expr Γ numT := numAdd a (numNeg b)

/-- The program `numSub` evaluates to `NumC.sub (a.eval env) (b.eval env)`. -/
@[simp] theorem eval_numSub (env : Env Γ) (a b : Expr Γ numT) :
    (numSub a b).eval env = NumC.sub (a.eval env) (b.eval env) := by simp [numSub, NumC.sub]

/-- `NumC.conj`. -/
def numConj (a : Expr Γ numT) : Expr Γ numT := .pair (cpConj (fst a)) (cpConj (snd a))

/-- The program `numConj` evaluates to `NumC.conj (a.eval env)`. -/
@[simp] theorem eval_numConj (env : Env Γ) (a : Expr Γ numT) :
    (numConj a).eval env = NumC.conj (a.eval env) := by simp [numConj, NumC.conj]

/-- `NumC.inv`. -/
def numInv (a : Expr Γ numT) : Expr Γ numT := .pair (snd a) (fst a)

/-- The program `numInv` evaluates to `NumC.inv (a.eval env)`. -/
@[simp] theorem eval_numInv (env : Env Γ) (a : Expr Γ numT) :
    (numInv a).eval env = NumC.inv (a.eval env) := rfl

/-- `eqAtoms`. -/
def eqAtomsE (a b : Expr Γ numT) : Expr Γ (.list atomT) :=
  zeroAtomsE (cpSub (cpMul (fst a) (snd b)) (cpMul (fst b) (snd a)))

/-- The program `eqAtomsE` evaluates to `eqAtoms (a.eval env) (b.eval env)`. -/
@[simp] theorem eval_eqAtomsE (env : Env Γ) (a b : Expr Γ numT) :
    (eqAtomsE a b).eval env = eqAtoms (a.eval env) (b.eval env) := by simp [eqAtomsE, eqAtoms]

/-- `reLtAtom`. -/
def reLtAtomE (a b : Expr Γ numT) : Expr Γ atomT :=
  .pair (mpAdd (mpMul (fst (cpMul (fst a) (cpConj (snd a)))) (fst (cpMul (snd b) (cpConj (snd b)))))
      (mpNeg (mpMul (fst (cpMul (fst b) (cpConj (snd b)))) (fst (cpMul (snd a) (cpConj (snd a)))))))
    (.const negC)

/-- The program `reLtAtomE` evaluates to `reLtAtom (a.eval env) (b.eval env)`. -/
@[simp] theorem eval_reLtAtomE (env : Env Γ) (a b : Expr Γ numT) :
    (reLtAtomE a b).eval env = reLtAtom (a.eval env) (b.eval env) := by
  simp [reLtAtomE, reLtAtom, CP.reMulConj, MPoly.sub]

/-- `imZeroAtom`. -/
def imZeroAtomE (a : Expr Γ numT) : Expr Γ atomT :=
  .pair (snd (cpMul (fst a) (cpConj (snd a)))) (.const zeroC)

/-- The program `imZeroAtomE` evaluates to `imZeroAtom (a.eval env)`. -/
@[simp] theorem eval_imZeroAtomE (env : Env Γ) (a : Expr Γ numT) :
    (imZeroAtomE a).eval env = imZeroAtom (a.eval env) := by
  simp [imZeroAtomE, imZeroAtom, CP.imMulConj]

end Prog

end SymPlGH.Decision.Run
