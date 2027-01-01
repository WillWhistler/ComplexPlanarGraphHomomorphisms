module

public import SymPlGH.Evaluation.Ordinary.Record.Q.QBfQAtoms

/-!
# The phase bit parts of type Q in local phase form

See Lemma 17.27.

On the bit lists of the words (`bitWordList`), with one bit on the letters of two bits and none on the others, a linear
form of the bits of a word is a dot product with a coefficient list (`coefW`, `dot_coefW`), and a linear form modulo
four a sum of the coefficients times the bits (`coefW4`, `dot_coefW4`). So a phase bit part, read in a field with a
square root `ι` of `-1` lying over `i`, has the local phase form (`QLocalForm`) of the local table with the parity row,
the coefficient list of its linear form as attachment row, the constant and the linear coefficients modulo four of its
fourth-root part as exponent, and twice its constant as fixed exponent (`phaseLocal`, `phaseBt_localForm`). This is the
hypothesis `hB` at the unreflected atoms; the reflected atoms have the reflected tables (`QLocalForm.reflect`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.LabelProp

open SymPlGH.Core SymPlGH.Evaluation.Odd.Record Matrix
open scoped BigOperators

variable {n : ℕ} {μ : Fin n → ℕ} (nb : Fin n → ℕ) (bx : ∀ x, Fin (μ x) ≃ (Fin (nb x) → ZMod 2))

/-- The bits as elements of `ZMod 2`. -/
def toZ2 : Fin 2 →+ ZMod 2 where
  toFun a := a
  map_zero' := rfl
  map_add' a b := by fin_cases a <;> fin_cases b <;> rfl

/-- The map from `Fin 2` to `ZMod 2` is multiplicative. -/
theorem toZ2_mul (a b : Fin 2) : toZ2 (a * b) = toZ2 a * toZ2 b := by
  fin_cases a <;> fin_cases b <;> rfl

/-- **The coefficient list of a word**: the coefficient `f k` of the position `k` repeated over the bits there. -/
def coefW (f : ℕ → Fin 2) : List (Fin n) → ℕ → List Bool
  | [], _ => []
  | x :: w, k => List.replicate (nb x) (decide (f k = 1)) ++ coefW f w (k + 1)

/-- Converting the test `a = 1` to `ZMod 2` gives `a`. -/
theorem boolToF2_fin2 (a : Fin 2) : boolToF2 (decide (a = 1)) = a := by
  fin_cases a <;> rfl

/-- The bit list of an index on `x :: w`. -/
theorem bitWordList_cons (x : Fin n) (w : List (Fin n)) (t : Fin (μ x)) (o : WordIdx μ w) :
    bitWordList nb bx (x :: w) (t, o) = (List.finRange (nb x)).map (bx x t) ++ bitWordList nb bx w o := by
  simp only [bitWordList, wordBitList, List.map_append, List.map_map]
  congr 1

/-- The coefficient list of a word has one entry per bit. -/
theorem length_coefW (f : ℕ → Fin 2) : ∀ (w : List (Fin n)) (k : ℕ) (o : WordIdx μ w),
    (coefW nb f w k).length = (bitWordList nb bx w o).length
  | [], _, _ => by simp [coefW, bitWordList, wordBitList]
  | x :: w, k, (t, o) => by
    rw [bitWordList_cons, coefW, List.length_append, List.length_append, length_coefW f w (k + 1) o]
    simp

variable (hnb : ∀ x, nb x = if μ x = 2 then 1 else 0)
  (hbxv : ∀ x (t : Fin (μ x)) (k : Fin (nb x)), bx x t k = fin2 t.val) (hμ : ∀ x, μ x = 1 ∨ μ x = 2)

include hnb hbxv hμ in
/-- **The dot product with a coefficient list is the linear form at the bits of the word.** -/
theorem dot_coefW (f : ℕ → Fin 2) : ∀ (w : List (Fin n)) (k : ℕ) (o : WordIdx μ w),
    listDot (coefW nb f w k) (bitWordList nb bx w o) =
      ∑ p : Fin w.length, toZ2 (f (k + p)) * toZ2 (fin2 (bitAt w p o))
  | [], _, _ => by simp [coefW, bitWordList, wordBitList, listDot]
  | x :: w, k, (t, o) => by
    rw [bitWordList_cons, coefW, listDot_append _ _ _ _ (by simp), dot_coefW f w (k + 1) o]
    erw [Fin.sum_univ_succ]
    congr 1
    · rcases hμ x with h1 | h2
      · have h0 : nb x = 0 := by rw [hnb x]; simp [h1]
        have ht : t.val = 0 := by have := t.isLt; omega
        have hl : (List.finRange (nb x)).map (bx x t) = [] := by
          apply List.eq_nil_of_length_eq_zero
          simp [h0]
        rw [hl]
        have hr : List.replicate (nb x) (decide (f k = 1)) = [] := by simp [h0]
        rw [hr]
        simp [listDot, bitAt, ht, fin2]
      · have h1 : nb x = 1 := by rw [hnb x]; simp [h2]
        have hl : (List.finRange (nb x)).map (bx x t) = List.replicate 1 (toZ2 (fin2 t.val)) := by
          rw [List.eq_replicate_iff]
          refine ⟨by simp [h1], fun b hb => ?_⟩
          obtain ⟨k', _, rfl⟩ := List.mem_map.mp hb
          exact (hbxv x t k').trans rfl
        have hr : List.replicate (nb x) (decide (f k = 1)) = [decide (f k = 1)] := by simp [h1]
        rw [hl, hr]
        simp only [List.replicate, listDot, boolToF2_fin2, add_zero, bitAt]
        rw [← toZ2_mul]
        rfl
    · refine Finset.sum_congr rfl fun p _ => ?_
      rw [show k + 1 + (p : ℕ) = k + (p.succ : ℕ) by simp; omega]
      rfl

/-- **The coefficient list modulo four of a word**: the coefficient `f k` of the position `k` repeated over the bits
there. -/
def coefW4 (f : ℕ → Fin 4) : List (Fin n) → ℕ → List (Fin 4)
  | [], _ => []
  | x :: w, k => List.replicate (nb x) (f k) ++ coefW4 f w (k + 1)

/-- The `Fin 4` coefficient list of a word has one entry per bit. -/
theorem length_coefW4 (f : ℕ → Fin 4) : ∀ (w : List (Fin n)) (k : ℕ) (o : WordIdx μ w),
    (coefW4 nb f w k).length = (bitWordList nb bx w o).length
  | [], _, _ => by simp [coefW4, bitWordList, wordBitList]
  | x :: w, k, (t, o) => by
    rw [bitWordList_cons, coefW4, List.length_append, List.length_append, length_coefW4 f w (k + 1) o]
    simp

/-- The sum of coefficients modulo four times bits. -/
def zipSum (l : List (Fin 4)) (y : List (ZMod 2)) : ZMod 4 :=
  (List.zipWith (fun a b => (a.val : ZMod 4) * z4OfF2 b) l y).sum

/-- The zip sum is additive over concatenation. -/
theorem zipSum_append (l₁ l₂ : List (Fin 4)) (y₁ y₂ : List (ZMod 2)) (h : l₁.length = y₁.length) :
    zipSum (l₁ ++ l₂) (y₁ ++ y₂) = zipSum l₁ y₁ + zipSum l₂ y₂ := by
  simp only [zipSum, List.zipWith_append h, List.sum_append]

include hnb hbxv hμ in
/-- **The sum with a coefficient list modulo four is the linear form modulo four at the bits of the word.** -/
theorem dot_coefW4 (f : ℕ → Fin 4) : ∀ (w : List (Fin n)) (k : ℕ) (o : WordIdx μ w),
    zipSum (coefW4 nb f w k) (bitWordList nb bx w o) =
      ∑ p : Fin w.length, ((f (k + p)).val : ZMod 4) * z4OfF2 (toZ2 (fin2 (bitAt w p o)))
  | [], _, _ => by simp [coefW4, bitWordList, wordBitList, zipSum]
  | x :: w, k, (t, o) => by
    rw [bitWordList_cons, coefW4, zipSum_append _ _ _ _ (by simp), dot_coefW4 f w (k + 1) o]
    erw [Fin.sum_univ_succ]
    congr 1
    · rcases hμ x with h1 | h2
      · have h0 : nb x = 0 := by rw [hnb x]; simp [h1]
        have ht : t.val = 0 := by have := t.isLt; omega
        have hl : (List.finRange (nb x)).map (bx x t) = [] := by
          apply List.eq_nil_of_length_eq_zero
          simp [h0]
        rw [hl]
        have hr : List.replicate (nb x) (f k) = [] := by simp [h0]
        rw [hr]
        simp [zipSum, bitAt, ht, fin2]
      · have h1 : nb x = 1 := by rw [hnb x]; simp [h2]
        have hl : (List.finRange (nb x)).map (bx x t) = List.replicate 1 (toZ2 (fin2 t.val)) := by
          rw [List.eq_replicate_iff]
          refine ⟨by simp [h1], fun b hb => ?_⟩
          obtain ⟨k', _, rfl⟩ := List.mem_map.mp hb
          exact (hbxv x t k').trans rfl
        have hr : List.replicate (nb x) (f k) = [f k] := by simp [h1]
        rw [hl, hr]
        simp [zipSum, bitAt]
    · refine Finset.sum_congr rfl fun p _ => ?_
      rw [show k + 1 + (p : ℕ) = k + (p.succ : ℕ) by simp; omega]
      rfl

/-- **The local table of a phase bit part**: the parity row, the attachment row of its coefficients, its constant
and its linear coefficients modulo four as exponent, and twice its constant as fixed exponent. -/
def phaseLocal (wo wi : List (Fin n)) (lin : Fin wo.length ⊕ Fin wi.length → Fin 4) (ν : Fin 4)
    (att : Fin wo.length ⊕ Fin wi.length → Fin 2) (κ off : Fin 2) : QLocal :=
  ([(coefW nb (posOut (wo := wo) (wi := wi) fun _ => 1) wo 0 ++
      coefW nb (posIn (wo := wo) (wi := wi) fun _ => 1) wi 0, decide (off = 1))],
    coefW nb (posOut att) wo 0 ++ coefW nb (posIn att) wi 0, ν,
    coefW4 nb (posOut lin) wo 0 ++ coefW4 nb (posIn lin) wi 0, [], ⟨2 * κ.val, by omega⟩)

include hnb hbxv hμ in
/-- The attachment dot product as a list dot product. -/
theorem attDot_eq_listDot {wo wi : List (Fin n)} (att : Fin wo.length ⊕ Fin wi.length → Fin 2)
    (o : WordIdx μ wo) (i : WordIdx μ wi) :
    toZ2 (attDot wo wi att (o, i)) = listDot (coefW nb (posOut att) wo 0 ++ coefW nb (posIn att) wi 0)
      (bitWordList nb bx wo o ++ bitWordList nb bx wi i) := by
  rw [listDot_append _ _ _ _ (length_coefW nb bx _ wo 0 o), dot_coefW nb bx hnb hbxv hμ,
    dot_coefW nb bx hnb hbxv hμ]
  unfold attDot
  rw [map_sum, Fintype.sum_sum_type]
  congr 1
  · refine Finset.sum_congr rfl fun p _ => ?_
    rw [toZ2_mul]
    simp [posOut, pairBits]
  · refine Finset.sum_congr rfl fun p _ => ?_
    rw [toZ2_mul]
    simp [posIn, pairBits]

variable {K : Type} [Field K] (κC : K →+* ℂ) (ι : K) (hκι : κC ι = Complex.I)

/-- An exponent modulo four as an element of `ZMod 4`. -/
def fin4Z : Fin 4 →+ ZMod 4 where
  toFun x := (x.val : ZMod 4)
  map_zero' := rfl
  map_add' a b := by revert a b; decide

/-- The map from `Fin 4` to `ZMod 4` is multiplicative. -/
theorem fin4Z_mul (a b : Fin 4) : fin4Z (a * b) = fin4Z a * fin4Z b := by
  revert a b
  decide

include hκι in
/-- **The fourth roots of unity read in the field** through the square root `ι` of `-1` lying over `i`. -/
theorem liftK_iPow (e : Fin 4) : liftK κC (iPow e) = fourthPhase ι (fin4Z e) := by
  have h : iPow e = κC (fourthPhase ι (fin4Z e)) := by
    have hv : (fin4Z e).val = e.val := by revert e; decide
    simp only [fourthPhase, map_pow, hκι, hv, iPow]
  rw [h]
  exact κC.injective (liftK_spec ⟨_, rfl⟩)

/-- Doubling and lifting commute between `Fin 2` and `ZMod 4`. -/
theorem f4_z4 (b : Fin 2) : fin4Z (f4 b) = z4OfF2 (toZ2 b) := by
  fin_cases b <;> rfl

/-- The phase exponent `2 τ (a + κ)` in `ZMod 4`. -/
theorem exp_phase (τ a κ : Fin 2) :
    fin4Z (2 * f4 (τ * (a + κ))) =
      (τ.val : ZMod 4) * (evenLift (toZ2 a) + (((⟨2 * κ.val, by omega⟩ : Fin 4).val : ℕ) : ZMod 4)) := by
  revert τ a κ
  decide

include hnb hbxv hμ in
/-- The linear dot product as a zip sum. -/
theorem linDot_eq_zipSum {wo wi : List (Fin n)} (lin : Fin wo.length ⊕ Fin wi.length → Fin 4)
    (o : WordIdx μ wo) (i : WordIdx μ wi) :
    fin4Z (linDot wo wi lin (o, i)) = zipSum (coefW4 nb (posOut lin) wo 0 ++ coefW4 nb (posIn lin) wi 0)
      (bitWordList nb bx wo o ++ bitWordList nb bx wi i) := by
  rw [zipSum_append _ _ _ _ (length_coefW4 nb bx _ wo 0 o), dot_coefW4 nb bx hnb hbxv hμ,
    dot_coefW4 nb bx hnb hbxv hμ]
  unfold linDot
  rw [map_sum, Fintype.sum_sum_type]
  congr 1
  · refine Finset.sum_congr rfl fun p _ => ?_
    rw [fin4Z_mul, f4_z4]
    simp [posOut, pairBits, fin4Z]
  · refine Finset.sum_congr rfl fun p _ => ?_
    rw [fin4Z_mul, f4_z4]
    simp [posIn, pairBits, fin4Z]

include hnb hbxv hμ hκι in
/-- **A phase bit part has the local phase form of its local table** (Lemma 17.27, Clifford summands): read in the
field, at the twist `τ` it is zero off the parity row and the fourth-root phase of its constant and its linear form
modulo four plus `τ` times twice the attachment term plus twice the constant on it. -/
theorem phaseBt_localForm {wo wi : List (Fin n)} (lin : Fin wo.length ⊕ Fin wi.length → Fin 4) (ν : Fin 4)
    (att : Fin wo.length ⊕ Fin wi.length → Fin 2) (κ off : Fin 2) :
    QLocalForm nb bx ι (fun τ => Matrix.of fun o i => liftK κC (phaseBt wo wi lin ν att κ off τ (o, i)))
      (phaseLocal nb wo wi lin ν att κ off) := by
  intro τ o i
  have hsum : bitSum wo wi (o, i) = attDot wo wi (fun _ => 1) (o, i) := by
    simp [bitSum, attDot]
  have hrows : LocalRowsOK (phaseLocal nb wo wi lin ν att κ off)
      (bitWordList nb bx wo o ++ bitWordList nb bx wi i) ↔ bitSum wo wi (o, i) = off := by
    simp only [LocalRowsOK, phaseLocal, List.mem_singleton, forall_eq, boolToF2_fin2]
    rw [← attDot_eq_listDot nb bx hnb hbxv hμ, hsum]
    exact Iff.rfl
  have hexp : localExp (phaseLocal nb wo wi lin ν att κ off) (bitWordList nb bx wo o ++ bitWordList nb bx wi i) =
      fin4Z ν + fin4Z (linDot wo wi lin (o, i)) := by
    rw [linDot_eq_zipSum nb bx hnb hbxv hμ]
    simp only [localExp, phaseLocal, polyVal, List.map_nil, List.sum_nil, add_zero, zipSum]
    rfl
  have hatt : localAtt (phaseLocal nb wo wi lin ν att κ off) (bitWordList nb bx wo o ++ bitWordList nb bx wi i) =
      toZ2 (attDot wo wi att (o, i)) := by
    rw [localAtt, attDot_eq_listDot nb bx hnb hbxv hμ]
    rfl
  simp only [Matrix.of_apply, phaseBt]
  by_cases hs : bitSum wo wi (o, i) = off
  · simp only [hs, ↓reduceIte, hrows.mpr hs, hexp, hatt]
    rw [sgnOf_eq_iPow, ← iPow_add, liftK_iPow κC ι hκι]
    congr 1
    simp only [localKappa, phaseLocal]
    rw [← exp_phase, map_add, map_add]
    abel
  · have hr : ¬ LocalRowsOK (phaseLocal nb wo wi lin ν att κ off)
        (bitWordList nb bx wo o ++ bitWordList nb bx wi i) := fun h => hs (hrows.mp h)
    simp only [hs, ↓reduceIte, hr, liftK_zero]

end SymPlGH.Evaluation.Ordinary.TypedRecord.LabelProp

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon

open SymPlGH.Decision.Spaces Word SymPlGH.Evaluation.Ordinary SymPlGH.Evaluation.Odd.Record LabelProp
open Matrix

variable {N : ℕ} {W : Type} {Lp : PlanarCounting.Statement.ExactFieldPresentation} {T : TypedRecordTables Lp}
  (ρ : CompiledRoles T N W) (rS : Fin T.letters → Bool) [DecidablePred (QIsX ρ)]
  {J₀ : Type} [Fintype J₀] [DecidableEq J₀] {Kc : KronCoords T.letters J₀} (C : QCoordsK Kc)
  (roleOf : Fin T.signature.coupons → CompiledRole N W) (hcoup : ∀ c, ρ.coupon (roleOf c) = c)
  (uE : RefAtom (withReaders T.signature) → Fin 2 × Fin 2)
  (off : RefAtom (withReaders T.signature) → J₀ → J₀ → Fin 2)
  (nb : Fin T.letters → ℕ) (bx : ∀ x, Fin (C.μx x) ≃ (Fin (nb x) → ZMod 2))
  (hnb : ∀ x, nb x = if C.μx x = 2 then 1 else 0)
  (hbxv : ∀ x (t : Fin (C.μx x)) (k : Fin (nb x)), bx x t k = fin2 t.val) (hμ : ∀ x, C.μx x = 1 ∨ C.μx x = 2)
  {K : Type} [Field K] (κC : K →+* ℂ) (ι : K) (hκι : κC ι = Complex.I)

end SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon
