module

public import SymPlGH.FiniteType.SortedFans
public import SymPlGH.FiniteType.SortedConnect
public import SymPlGH.FiniteType.OrdinaryEncoding

/-!
# The encoding of a sorted sheet by degree-one row words

Lemma 7.6, in sorted mode with the
row shore as the chosen shore `L`, and Section 6 (at distinct marked vertices
the physical tensor is the class tensor pulled back to the physical
colours, multiplied by `∏_v ξ_{x_v}^{deg v}`).

At a mark of degree `k` on the row shore choose `1 ≤ r ≤ h`, `r ≡ k`,
and attach a fan of `r` paths through column vertices (one edge at the
new mark, `h-1` at the old one). At a mark of degree `k` on the column
shore choose `1 ≤ r ≤ h`, `r ≡ -k`, and attach `r` single edges to new
row marks. Close the old marks. All new marks are row marks of degree
one. The old value is read back linearly: a row fan on the constant
word, by Hadamard orthogonality of the row classes
(`sorted_row_fan_sum`); a column fan by pairing its first new mark
against `h-1` parallel copies of the column and fixing the other new
marks, by column orthogonality (`sorted_col_fan_sum`). The left inverse
depends only on the choice of the `r`, so at most `h^m` maps occur, on
words of length at most `h m`.
-/

@[expose] public section

set_option linter.unusedSimpArgs false

noncomputable section

namespace SymPlGH.FiniteType

open PlanarHom SymPlGH SymPlGH.Assembly
open scoped BigOperators Classical

section Helpers

variable {L R : Type} [Fintype L] [Fintype R] {M : Type*} [AddCommMonoid M]

/-- Summing `F` over the states on shore zero gives the sum of `F` over the left states. -/
theorem sum_shore_zero (F : L ⊕ R → M) :
    ∑ X, (if shoreOf X = 0 then F X else 0) = ∑ x : L, F (Sum.inl x) := by
  rw [Fintype.sum_sum_type]
  simp [shoreOf]

/-- Summing `F` over the states on shore one gives the sum of `F` over the right states. -/
theorem sum_shore_one (F : L ⊕ R → M) :
    ∑ X, (if shoreOf X = 1 then F X else 0) = ∑ y : R, F (Sum.inr y) := by
  rw [Fintype.sum_sum_type]
  simp [shoreOf]

omit [Fintype L] [Fintype R] in
/-- Embedding an appended word on the left side is the concatenation of the embedded words. -/
theorem inl_append {b c : ℕ} (v : Fin b → L) (A : Fin c → L) :
    (fun i => (Sum.inl (Fin.append v A i) : L ⊕ R)) =
      Fin.append (fun i => Sum.inl (v i)) (fun i => Sum.inl (A i)) := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp

/-- The last entries of the appended word are read from `A`. -/
theorem back_append' {C : Type*} {a b c N : ℕ} (hN : N = a + (b + c)) (u : Fin a → C)
    (v : Fin b → C) (A : Fin c → C) (l : ℕ) (hl : a + b + l < N) :
    (Fin.append u (Fin.append v A) ∘ Fin.cast hN) ⟨a + b + l, hl⟩ = A ⟨l, by omega⟩ := by
  simp only [Function.comp_apply, append_apply_val, Fin.val_cast]
  have h1 : ¬ (a + b + l < a) := by omega
  have h2 : ¬ (a + b + l - a < b) := by omega
  simp only [h1, h2, dite_false]
  congr 1
  ext
  simp only
  omega

end Helpers

section Sorted

variable {l r : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {B : Fin l → Fin r → K}
  (P : PeriodicLift fun x y => ι (B x y))

/-- The doubled table between a left and a right state is the matrix entry. -/
theorem doubleTable_inl_inr (x : Fin l) (y : Fin r) :
    doubleTable (Matrix.of B) (Sum.inl x) (Sum.inr y) = B x y := rfl

/-- The sorted path value of length `h` between left states `y` and `X` is the sum over `z` of `B y
    z * B X z ^ (h - 1)`. -/
theorem pathS_inl (h : ℕ) (y X : Fin l) :
    pathS (Matrix.of B) h (Sum.inl y) (Sum.inl X) = ∑ z, B y z * B X z ^ (h - 1) := by
  unfold pathS
  rw [sum_shore_one]
  simp [doubleTable]

/-- **One row fan identifies a class** (Lemma 7.6: the map on this
leg is `e_x ↦ q^r e_x^{⊗ r}` by orthogonality). -/
theorem sorted_row_fan_sum (G : Fin l → ℂ) (y0 : Fin l) {r' d : ℕ} (hr : 1 ≤ r')
    (hrd : r' % P.period = d % P.period)
    (htw : ∀ X, P.rowClass X = P.rowClass y0 →
      G X * P.rowPhase y0 ^ d = G y0 * P.rowPhase X ^ d) :
    ∑ X, G X * (ι (pathS (Matrix.of B) P.period (Sum.inl y0) (Sum.inl X))) ^ r' =
      (P.scale ^ P.period * (r : ℂ)) ^ r' * P.rowSize * G y0 := by
  set κ : ℂ := P.scale ^ P.period * (r : ℂ)
  have hp := P.period_pos
  have term : ∀ X, G X * (ι (pathS (Matrix.of B) P.period (Sum.inl y0) (Sum.inl X))) ^ r' =
      (if P.rowClass y0 = P.rowClass X then (1 : ℂ) else 0) * (κ ^ r' * G y0) := by
    intro X
    rw [pathS_inl, sorted_rowPath_value ι P]
    by_cases hX : P.rowClass y0 = P.rowClass X
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hX), mul_one, one_mul]
      have hb0 : P.rowPhase y0 ^ d ≠ 0 :=
        pow_ne_zero _ (ne_zero_of_torsion hp (P.rowPhase_pow_period y0))
      apply mul_right_cancel₀ hb0
      have e1 : P.rowPhase y0 ^ r' = P.rowPhase y0 ^ d :=
        pow_eq_pow_of_mod (P.rowPhase_pow_period y0) hrd
      have e2 : P.rowPhase X ^ d * (P.rowPhase X ^ (P.period - 1)) ^ r' = 1 := by
        rw [← pow_mul, ← pow_eq_pow_of_mod (P.rowPhase_pow_period X) hrd, ← pow_add]
        have : r' + (P.period - 1) * r' = P.period * r' := by
          rw [Nat.sub_mul, one_mul]
          have : r' ≤ P.period * r' := Nat.le_mul_of_pos_left r' hp
          omega
        rw [this, pow_mul, P.rowPhase_pow_period, one_pow]
      have tw := htw X hX.symm
      calc G X * (κ * P.rowPhase y0 * P.rowPhase X ^ (P.period - 1)) ^ r' * P.rowPhase y0 ^ d
          = κ ^ r' * P.rowPhase y0 ^ r' * (P.rowPhase X ^ (P.period - 1)) ^ r' *
              (G X * P.rowPhase y0 ^ d) := by ring
        _ = κ ^ r' * P.rowPhase y0 ^ r' * G y0 *
              (P.rowPhase X ^ d * (P.rowPhase X ^ (P.period - 1)) ^ r') := by rw [tw]; ring
        _ = κ ^ r' * G y0 * P.rowPhase y0 ^ d := by rw [e2, e1]; ring
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hX), mul_zero, zero_pow (by omega), mul_zero,
        zero_mul]
  simp only [term]
  rw [sorted_class_sum P y0 (fun _ => κ ^ r' * G y0) (fun _ _ => rfl)]
  ring

/-- **One column fan is read back by column orthogonality** (Lemma 7.6: this map is `e_y ↦ K(·,y)^{⊗ r}`,
injective by column orthogonality). -/
theorem sorted_col_fan_sum (x0 : Fin l) (G : Fin r → ℂ) (Y0 : Fin r) {r' k : ℕ} (hr : 1 ≤ r')
    (hrk : (r' + k) % P.period = 0)
    (htw : ∀ Y, P.colClass Y = P.colClass Y0 →
      G Y * P.colPhase Y0 ^ k = G Y0 * P.colPhase Y ^ k) :
    ∑ Y, G Y * ι (B x0 Y) ^ (r' - 1) * ι (∑ t, B t Y0 ^ (P.period - 1) * B t Y) =
      P.scale ^ P.period * (l : ℂ) * P.colSize * ι (B x0 Y0) ^ (r' - 1) * G Y0 := by
  have hp := P.period_pos
  obtain ⟨m, rfl⟩ : ∃ m, r' = m + 1 := ⟨r' - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  have hdiv : P.period ∣ m + 1 + k := Nat.dvd_of_mod_eq_zero hrk
  have E4 : P.colPhase Y0 ^ (m + 1 + k) = 1 := by
    obtain ⟨q, hq⟩ := hdiv
    rw [hq, pow_mul, P.colPhase_pow_period, one_pow]
  have E3 : P.colPhase Y0 ^ (P.period - 1) * P.colPhase Y0 = 1 := by
    rw [← pow_succ, Nat.sub_add_cancel hp, P.colPhase_pow_period]
  have term : ∀ Y, G Y * ι (B x0 Y) ^ m * ι (∑ t, B t Y0 ^ (P.period - 1) * B t Y) =
      (if P.colClass Y = P.colClass Y0 then (1 : ℂ) else 0) *
        (P.scale ^ P.period * (l : ℂ) * ι (B x0 Y0) ^ m * G Y0) := by
    intro Y
    rw [sorted_colRead_value ι P]
    by_cases hY : P.colClass Y = P.colClass Y0
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hY.symm), ite_eq_left_of_eq_true _ _ (eq_true hY),
        one_mul, mul_one]
      have E1 := htw Y hY
      have E2 : ι (B x0 Y) * P.colPhase Y0 = ι (B x0 Y0) * P.colPhase Y := by
        rw [P.entry, P.entry, hY]; ring
      have E5 : P.colPhase Y ^ (m + 1 + k) = 1 := by
        obtain ⟨q, hq⟩ := hdiv
        rw [hq, pow_mul, P.colPhase_pow_period, one_pow]
      set S := P.scale ^ P.period * (l : ℂ)
      calc G Y * ι (B x0 Y) ^ m * (S * P.colPhase Y0 ^ (P.period - 1) * P.colPhase Y)
          = G Y * ι (B x0 Y) ^ m * (S * P.colPhase Y0 ^ (P.period - 1) * P.colPhase Y) *
              P.colPhase Y0 ^ (m + 1 + k) := by rw [E4, mul_one]
        _ = (G Y * P.colPhase Y0 ^ k) * (ι (B x0 Y) * P.colPhase Y0) ^ m * (S * P.colPhase Y) *
              (P.colPhase Y0 ^ (P.period - 1) * P.colPhase Y0) := by ring
        _ = (G Y0 * P.colPhase Y ^ k) * (ι (B x0 Y0) * P.colPhase Y) ^ m * (S * P.colPhase Y) *
              1 := by rw [E1, E2, E3]
        _ = S * ι (B x0 Y0) ^ m * G Y0 * P.colPhase Y ^ (m + 1 + k) := by ring
        _ = S * ι (B x0 Y0) ^ m * G Y0 := by rw [E5, mul_one]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false (Ne.symm hY)),
        ite_eq_right_of_eq_false _ _ (eq_false hY)]
      simp
  simp only [term]
  rw [← Finset.sum_mul, Finset.sum_boole]
  have h := P.col_card (P.colClass Y0)
  rw [Fintype.card_subtype] at h
  rw [h]
  ring

/-- Twin covariance at the first mark of a sorted degree tensor. -/
theorem sDeg_first_twin {a b : ℕ} {w : Fin (a + 1 + b) → Fin 2} {d : Fin (a + 1 + b) → ℕ}
    {g : (Fin (a + 1 + b) → Fin l ⊕ Fin r) → K} (hg : g ∈ sDeg (Matrix.of B) (a + 1 + b) w d)
    (u : Fin a → Fin l ⊕ Fin r) (v : Fin b → Fin l ⊕ Fin r) (X X0 : Fin l ⊕ Fin r)
    (hX : sClass ι P X = sClass ι P X0)
    (fits : ∀ i, shoreOf (Fin.append (Fin.cons X0 u) v i) = w i) :
    ι (g (Fin.append (Fin.cons X u) v)) * sPhase ι P X0 ^ d 0 =
      ι (g (Fin.append (Fin.cons X0 u) v)) * sPhase ι P X ^ d 0 := by
  obtain ⟨V, E, _, _, G, -, hdeg, sort, hval⟩ := hg
  have hcl : ∀ i, sClass ι P (Fin.append (Fin.cons X u) v i) =
      sClass ι P (Fin.append (Fin.cons X0 u) v i) := by
    intro i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp only [Fin.append_left]
      refine Fin.cases ?_ (fun k => ?_) j
      · simpa using hX
      · simp
    · simp
  have fits' : ∀ i, shoreOf (Fin.append (Fin.cons X u) v i) = w i := fun i =>
    (shoreOf_eq_of_sClass ι P (hcl i)).trans (fits i)
  rw [hval _ fits', hval _ fits]
  have tw := sorted_twin ι P G (Sum.elim w sort) _ _ hcl
  simp only [hdeg] at tw
  have split : ∀ x : Fin l ⊕ Fin r, (∏ i, sPhase ι P (Fin.append (Fin.cons x u) v i) ^ d i) =
      sPhase ι P x ^ d 0 * ((∏ i : Fin a, sPhase ι P (u i) ^ d (Fin.castAdd b i.succ)) *
        ∏ j : Fin b, sPhase ι P (v j) ^ d (Fin.natAdd (a + 1) j)) := by
    intro x
    rw [Fin.prod_univ_add, Fin.prod_univ_succ]
    simp only [Fin.append_left, Fin.append_right, Fin.cons_zero, Fin.cons_succ]
    rw [mul_assoc]
    rfl
  rw [split, split] at tw
  have hne : ((∏ i : Fin a, sPhase ι P (u i) ^ d (Fin.castAdd b i.succ)) *
      ∏ j : Fin b, sPhase ι P (v j) ^ d (Fin.natAdd (a + 1) j)) ≠ 0 :=
    mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (sPhase_ne_zero ι P _))
      (Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (sPhase_ne_zero ι P _))
  refine mul_right_cancel₀ hne ?_
  linear_combination tw

/-- **One fan at the first mark** of a sorted degree tensor whose last
`b` marks are new row marks of degree one: the new marks are appended,
the old mark is closed. -/
theorem sorted_fan_step (φ : Fin l ⊕ Fin r → Fin l ⊕ Fin r → K) (k : ℕ)
    (step : ∀ {n : ℕ} {w : Fin (n + 1) → Fin 2} {d : Fin (n + 1) → ℕ}
      {f : (Fin (n + 1) → Fin l ⊕ Fin r) → K}, f ∈ sDeg (Matrix.of B) (n + 1) w d →
        (fun p : Fin (n + 2) → Fin l ⊕ Fin r => f (fun i => p (Fin.castSucc i)) *
          φ (p (Fin.last _)) (p 0)) ∈
            sDeg (Matrix.of B) (n + 2) (Fin.snoc (α := fun _ => Fin 2) w 0) (pendDeg k n d))
    {a b : ℕ} {wOld : Fin (a + 1) → Fin 2} {dOld : Fin (a + 1) → ℕ}
    {g : (Fin (a + 1 + b) → Fin l ⊕ Fin r) → K}
    (hg : g ∈ sDeg (Matrix.of B) (a + 1 + b) (Fin.append wOld (fun _ : Fin b => 0))
      (Fin.append dOld (fun _ : Fin b => 1)))
    (r' : ℕ) (hr' : 1 ≤ r') :
    ∃ g3 ∈ sDeg (Matrix.of B) (a + (b + r'))
        (Fin.append (fun i => wOld i.succ) (fun _ : Fin (b + r') => 0))
        (Fin.append (fun i => dOld i.succ) (fun _ : Fin (b + r') => 1)),
      ∀ (u : Fin a → Fin l ⊕ Fin r) (v : Fin b → Fin l ⊕ Fin r) (A : Fin r' → Fin l ⊕ Fin r),
        g3 (Fin.append u (Fin.append v A)) = ∑ X, if shoreOf X = wOld 0 then
          g (Fin.append (Fin.cons X u) v) * ∏ j : Fin r', φ (A j) X else 0 := by
  obtain ⟨r0, rfl⟩ : ∃ r0, r' = r0 + 1 := ⟨r' - 1, by omega⟩
  have h1 := sDeg_cast hg (by omega : a + 1 + b = a + b + 1)
  have h2 := sDeg_iterFan φ k step h1 r0
  have h3 := sDeg_cast h2 (by omega : a + b + r0 + 1 = a + (b + (r0 + 1)))
  refine ⟨_, sDeg_congr h3 ?_ ?_ (fun _ _ => rfl), fun u v A => ?_⟩
  · funext j
    simp only [Function.comp_apply, fanWord, append_apply_val, Fin.val_cast]
    have hj := j.isLt
    by_cases hab : (j : ℕ) < a + b
    · simp only [hab, dite_true]
      by_cases ha : (j : ℕ) < a
      · have : (j : ℕ) + 1 < a + 1 := by omega
        simp only [ha, this, dite_true]
        rfl
      · have : ¬ ((j : ℕ) + 1 < a + 1) := by omega
        simp only [ha, this, dite_false]
    · have ha : ¬ (j : ℕ) < a := by omega
      simp only [hab, ha, dite_false]
  · funext j
    simp only [Function.comp_apply, append_apply_val, Fin.val_cast]
    have hj := j.isLt
    by_cases hab : (j : ℕ) < a + b
    · simp only [hab, dite_true]
      by_cases ha : (j : ℕ) < a
      · have : (j : ℕ) + 1 < a + 1 := by omega
        simp only [ha, this, dite_true]
        rfl
      · have : ¬ ((j : ℕ) + 1 < a + 1) := by omega
        simp only [ha, this, dite_false]
    · have ha : ¬ (j : ℕ) < a := by omega
      simp only [hab, ha, dite_false]
  · have hw0 : (Fin.append wOld (fun _ : Fin b => (0 : Fin 2)) ∘
        Fin.cast (by omega : a + 1 + b = a + b + 1).symm) 0 = wOld 0 := by
      simp only [Function.comp_apply, append_apply_val, Fin.val_cast]
      simp
    show (∑ X, if shoreOf X = _ then _ else 0) = _
    rw [hw0]
    refine Finset.sum_congr rfl fun X _ => ?_
    first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | congr 1
    congr 1
    · rw [front_append (by omega) u v A, cons_append_cast]
    · refine Finset.prod_congr rfl fun j _ => ?_
      rw [back_append' (by omega) u v A j (by omega)]

variable (x0 : Fin l)

/-- A colour read on the row shore (default `x0` on the column shore). -/
def toL (u : Fin l ⊕ Fin r) : Fin l := Sum.elim id (fun _ => x0) u

/-- The read-back block of one fan: constant for a row mark, the summed
colour then `x0` for a column mark. -/
def fanBlock (w0 : Fin 2) (u0 : Fin l ⊕ Fin r) (t0 : Fin l) (n : ℕ) : Fin n → Fin l :=
  if w0 = 0 then fun _ => toL x0 u0 else fun j => if (j : ℕ) = 0 then t0 else x0

/-- The read-back word of all fans. -/
def fillS : (a : ℕ) → (rr : Fin a → ℕ) → (Fin a → Fin 2) → (Fin a → Fin l ⊕ Fin r) →
    (Fin a → Fin l) → Fin (tot a rr) → Fin l
  | 0, _, _, _, _ => Fin.elim0
  | a + 1, rr, w, u, t => Fin.append (fanBlock x0 (w 0) (u 0) (t 0) (rr 0))
      (fillS a (fun i => rr i.succ) (fun i => w i.succ) (fun i => u i.succ) (fun i => t i.succ))

variable (B) in
/-- The weights of the read-back sum: trivial at a row mark, `h-1`
parallel copies of the column at a column mark. -/
def fanWeight (h : ℕ) {a : ℕ} (w : Fin a → Fin 2) (u : Fin a → Fin l ⊕ Fin r)
    (t : Fin a → Fin l) : K :=
  ∏ i, if w i = 0 then (if t i = x0 then 1 else 0)
    else doubleTable (Matrix.of B) (Sum.inl (t i)) (u i) ^ (h - 1)

/-- The constant read back. -/
def fanConstS {a : ℕ} (rr : Fin a → ℕ) (w : Fin a → Fin 2) (u : Fin a → Fin l ⊕ Fin r) : K :=
  ∏ i, if w i = 0 then (∑ z, B x0 z ^ P.period) ^ rr i * (P.rowSize : K)
    else (∑ x, doubleTable (Matrix.of B) (Sum.inl x) (u i) ^ P.period) * (P.colSize : K) *
      doubleTable (Matrix.of B) (Sum.inl x0) (u i) ^ (rr i - 1)

/-- Under `ι`, the row factor of the sorted fan constant equals `(P.scale ^ P.period * r) ^ rr0 *
    P.rowSize`. -/
theorem fanConstS_row {rr0 : ℕ} :
    ι ((∑ z, B x0 z ^ P.period) ^ rr0 * (P.rowSize : K)) =
      (P.scale ^ P.period * (r : ℂ)) ^ rr0 * P.rowSize := by
  simp only [map_mul, map_pow, map_sum, map_natCast, sorted_entry_pow ι P, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- Under `ι`, the column factor of the sorted fan constant equals `P.scale ^ P.period * l *
    P.colSize * ι (B x0 Y0) ^ (rr0 - 1)`. -/
theorem fanConstS_col {rr0 : ℕ} (Y0 : Fin r) :
    ι ((∑ x, doubleTable (Matrix.of B) (Sum.inl x) (Sum.inr Y0) ^ P.period) * (P.colSize : K) *
      doubleTable (Matrix.of B) (Sum.inl x0) (Sum.inr Y0) ^ (rr0 - 1)) =
      P.scale ^ P.period * (l : ℂ) * P.colSize * ι (B x0 Y0) ^ (rr0 - 1) := by
  simp only [doubleTable, Matrix.fromBlocks_apply₁₂, Matrix.of_apply, map_mul, map_pow, map_sum,
    map_natCast, sorted_entry_pow ι P, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  ring

/-- **The sorted encoding recursion**: fans at the first `a` marks, the
last `b` marks being already new row marks. -/
theorem sorted_encodeAux : ∀ (a b : ℕ) (rr : Fin a → ℕ) (wOld : Fin a → Fin 2) (dOld : Fin a → ℕ),
    (∀ i, 1 ≤ rr i) → (∀ i, wOld i = 0 → rr i % P.period = dOld i % P.period) →
    (∀ i, wOld i ≠ 0 → (rr i + dOld i) % P.period = 0) →
    ∀ g ∈ sDeg (Matrix.of B) (a + b) (Fin.append wOld (fun _ : Fin b => 0))
      (Fin.append dOld (fun _ : Fin b => 1)),
    ∃ s ∈ sDeg (Matrix.of B) (b + tot a rr) (fun _ => 0) (fun _ => 1),
      ∀ (u : Fin a → Fin l ⊕ Fin r), (∀ i, shoreOf (u i) = wOld i) → ∀ v : Fin b → Fin l,
        ι (∑ t : Fin a → Fin l, fanWeight B x0 P.period wOld u t *
          s (fun i => Sum.inl (Fin.append v (fillS x0 a rr wOld u t) i))) =
          ι (fanConstS P x0 rr wOld u) * ι (g (Fin.append u (fun i => Sum.inl (v i))))
  | 0, b, rr, wOld, dOld, _, _, _, g, hg => by
    have hs := sDeg_cast hg (by omega : 0 + b = b + 0)
    refine ⟨_, sDeg_congr hs ?_ ?_ (fun _ _ => rfl), fun u _ v => ?_⟩
    · funext i
      simp only [Function.comp_apply, append_apply_val, Fin.val_cast]
      simp
    · funext i
      simp only [Function.comp_apply, append_apply_val, Fin.val_cast]
      simp
    · simp only [fanWeight, fanConstS, Finset.univ_eq_empty, Finset.prod_empty, one_mul,
        Fintype.sum_unique, map_one]
      congr 2
      funext i
      have hi : (i : ℕ) < b := by have := i.isLt; omega
      show Sum.inl (Fin.append v (fillS x0 0 rr wOld u default) (Fin.cast _ i)) =
        Fin.append u (fun i => Sum.inl (v i)) i
      rw [append_apply_val, append_apply_val]
      split_ifs with h1 h2 h2
      all_goals first
        | exact absurd h2 (Nat.not_lt_zero _)
        | rfl
        | exact absurd hi h1
  | a + 1, b, rr, wOld, dOld, hr, hrow, hcol, g, hg => by
    let φ0 : Fin l ⊕ Fin r → Fin l ⊕ Fin r → K :=
      if wOld 0 = 0 then pathS (Matrix.of B) P.period else doubleTable (Matrix.of B)
    have hg' : g ∈ sDeg (Matrix.of B) (a + 1 + b) (Fin.append wOld (fun _ : Fin b => 0))
        (Fin.append dOld (fun _ : Fin b => 1)) := hg
    obtain ⟨g3, hg3, hval3⟩ : ∃ g3 ∈ sDeg (Matrix.of B) (a + (b + rr 0))
        (Fin.append (fun i => wOld i.succ) (fun _ : Fin (b + rr 0) => 0))
        (Fin.append (fun i => dOld i.succ) (fun _ : Fin (b + rr 0) => 1)),
        ∀ (u : Fin a → Fin l ⊕ Fin r) (v : Fin b → Fin l ⊕ Fin r) (A : Fin (rr 0) → Fin l ⊕ Fin r),
          g3 (Fin.append u (Fin.append v A)) = ∑ X, if shoreOf X = wOld 0 then
            g (Fin.append (Fin.cons X u) v) * ∏ j : Fin (rr 0), φ0 (A j) X else 0 := by
      by_cases hw : wOld 0 = 0
      · have e : φ0 = pathS (Matrix.of B) P.period := ite_eq_left hw
        rw [e]
        exact sorted_fan_step (pathS (Matrix.of B) P.period) P.period
          (fun hf => sDeg_pendant P.period hf) hg' (rr 0) (hr 0)
      · have e : φ0 = doubleTable (Matrix.of B) := ite_eq_right hw
        rw [e]
        exact sorted_fan_step (doubleTable (Matrix.of B)) 2 (fun hf => sDeg_spoke hf) hg' (rr 0)
          (hr 0)
    obtain ⟨s', hs', hvalIH⟩ := sorted_encodeAux a (b + rr 0) (fun i => rr i.succ)
      (fun i => wOld i.succ) (fun i => dOld i.succ) (fun i => hr _) (fun i => hrow _)
      (fun i => hcol _) g3 hg3
    have e4 : b + rr 0 + tot a (fun i => rr i.succ) = b + tot (a + 1) rr := by
      simp only [tot]; omega
    have hs := sDeg_cast hs' e4
    refine ⟨_, sDeg_congr hs (by funext i; rfl) (by funext i; rfl) (fun _ _ => rfl),
      fun u hu v => ?_⟩
    have hu' : ∀ i, shoreOf (u (Fin.succ i)) = wOld i.succ := fun i => hu i.succ
    -- the read-back word splits off the first fan
    have e5 : ∀ t : Fin (a + 1) → Fin l,
        (fun i => (Sum.inl (Fin.append v (fillS x0 (a + 1) rr wOld u t) i) : Fin l ⊕ Fin r)) ∘
          Fin.cast e4 = fun i => Sum.inl (Fin.append (Fin.append v
            (fanBlock x0 (wOld 0) (u 0) (t 0) (rr 0)))
              (fillS x0 a (fun i => rr i.succ) (fun i => wOld i.succ) (fun i => u i.succ)
                (fun i => t i.succ)) i) := by
      intro t
      funext i
      simp only [Function.comp_apply]
      rw [Fin.append_assoc]
      rfl
    have hsplit : ∑ t : Fin (a + 1) → Fin l, fanWeight B x0 P.period wOld u t *
        s' ((fun i => (Sum.inl (Fin.append v (fillS x0 (a + 1) rr wOld u t) i) :
          Fin l ⊕ Fin r)) ∘ Fin.cast e4) =
        ∑ t0 : Fin l, (if wOld 0 = 0 then (if t0 = x0 then 1 else 0)
          else doubleTable (Matrix.of B) (Sum.inl t0) (u 0) ^ (P.period - 1)) *
          ∑ t' : Fin a → Fin l, fanWeight B x0 P.period (fun i => wOld i.succ) (fun i => u i.succ) t' *
            s' (fun i => Sum.inl (Fin.append (Fin.append v (fanBlock x0 (wOld 0) (u 0) t0 (rr 0)))
              (fillS x0 a (fun i => rr i.succ) (fun i => wOld i.succ) (fun i => u i.succ) t') i)) := by
      rw [sum_cons]
      refine Finset.sum_congr rfl fun t0 _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun t' _ => ?_
      rw [e5]
      simp only [fanWeight, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
      ring
    show ι (∑ t : Fin (a + 1) → Fin l, fanWeight B x0 P.period wOld u t *
        s' ((fun i => (Sum.inl (Fin.append v (fillS x0 (a + 1) rr wOld u t) i) :
          Fin l ⊕ Fin r)) ∘ Fin.cast e4)) = _
    rw [hsplit, map_sum]
    have hIH : ∀ t0 : Fin l, ι (∑ t' : Fin a → Fin l,
        fanWeight B x0 P.period (fun i => wOld i.succ) (fun i => u i.succ) t' *
          s' (fun i => Sum.inl (Fin.append (Fin.append v (fanBlock x0 (wOld 0) (u 0) t0 (rr 0)))
            (fillS x0 a (fun i => rr i.succ) (fun i => wOld i.succ) (fun i => u i.succ) t') i))) =
        ι (fanConstS P x0 (fun i => rr i.succ) (fun i => wOld i.succ) (fun i => u i.succ)) *
          ∑ X, if shoreOf X = wOld 0 then
            ι (g (Fin.append (Fin.cons X (fun i => u i.succ)) (fun i => Sum.inl (v i)))) *
              ∏ j : Fin (rr 0), ι (φ0 (Sum.inl (fanBlock x0 (wOld 0) (u 0) t0 (rr 0) j)) X) else 0 := by
      intro t0
      rw [hvalIH _ hu', inl_append, hval3, map_sum]
      first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | congr 1
      refine Finset.sum_congr rfl fun X _ => ?_
      split_ifs
      · rw [map_mul, map_prod]
      · rw [map_zero]
    simp only [map_mul, hIH]
    have hcst : fanConstS P x0 rr wOld u =
        (if wOld 0 = 0 then (∑ z, B x0 z ^ P.period) ^ rr 0 * (P.rowSize : K)
          else (∑ x, doubleTable (Matrix.of B) (Sum.inl x) (u 0) ^ P.period) * (P.colSize : K) *
            doubleTable (Matrix.of B) (Sum.inl x0) (u 0) ^ (rr 0 - 1)) *
        fanConstS P x0 (fun i => rr i.succ) (fun i => wOld i.succ) (fun i => u i.succ) := by
      simp only [fanConstS, Fin.prod_univ_succ]
    rw [hcst]
    have hu0 : Fin.cons (u 0) (fun i => u i.succ) = u := Fin.cons_self_tail u
    have hfit0 : ∀ i, shoreOf (Fin.append (Fin.cons (u 0) (fun i => u i.succ))
        (fun i => (Sum.inl (v i) : Fin l ⊕ Fin r)) i) =
          Fin.append wOld (fun _ : Fin b => (0 : Fin 2)) i := by
      intro i
      rw [hu0]
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i
      · rw [Fin.append_left, Fin.append_left]; exact hu j
      · rw [Fin.append_right, Fin.append_right]; rfl
    have hd0 : Fin.append dOld (fun _ : Fin b => 1) (0 : Fin (a + 1 + b)) = dOld 0 := by
      rw [append_apply_val]; simp
    by_cases hw : wOld 0 = 0
    · -- a row mark
      obtain ⟨y0, hy0⟩ : ∃ y0, u 0 = Sum.inl y0 := by
        have := hu 0
        rw [hw] at this
        rcases h : u 0 with y | y
        · exact ⟨y, rfl⟩
        · rw [h] at this; simp [shoreOf] at this
      have eφ : φ0 = pathS (Matrix.of B) P.period := ite_eq_left hw
      have hblk : ∀ t0, fanBlock x0 (wOld 0) (u 0) t0 (rr 0) = fun _ => y0 := by
        intro t0; simp only [fanBlock, hw, ite_true, hy0, toL, Sum.elim_inl, id_eq]
      simp only [hblk, eφ]
      simp only [hw, ite_true, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rw [sum_shore_zero]
      have hsum := sorted_row_fan_sum P
        (fun X => ι (g (Fin.append (Fin.cons (Sum.inl X) (fun i => u i.succ))
          (fun i => (Sum.inl (v i) : Fin l ⊕ Fin r))))) y0 (hr 0) (hrow 0 hw)
        (fun X hX => by
          have := sDeg_first_twin P hg' (fun i => u i.succ) (fun i => Sum.inl (v i))
            (Sum.inl X) (Sum.inl y0) (by simp [sClass, hX]) (by rw [← hy0]; exact hfit0)
          rw [hd0] at this
          exact this)
      simp only [apply_ite (⇑ι), map_one, map_zero, ite_mul, one_mul, zero_mul,
        Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      rw [hsum, map_mul, fanConstS_row P x0, ← hy0, hu0]
      ring
    · -- a column mark
      obtain ⟨Y0, hY0⟩ : ∃ Y0, u 0 = Sum.inr Y0 := by
        have := hu 0
        rcases h : u 0 with y | y
        · rw [h] at this; exact absurd this.symm (by simpa [shoreOf] using hw)
        · exact ⟨y, rfl⟩
      have hw1 : wOld 0 = 1 := by
        have := hu 0; rw [hY0] at this; simpa [shoreOf] using this.symm
      have eφ : φ0 = doubleTable (Matrix.of B) := ite_eq_right hw
      obtain ⟨r0, hr0⟩ : ∃ r0, rr 0 = r0 + 1 := ⟨rr 0 - 1, by have := hr 0; omega⟩
      have hprod : ∀ t0 (X : Fin l ⊕ Fin r), ∏ j : Fin (rr 0),
          ι (doubleTable (Matrix.of B) (Sum.inl (fanBlock x0 (wOld 0) (u 0) t0 (rr 0) j)) X) =
          ι (doubleTable (Matrix.of B) (Sum.inl t0) X) *
            ι (doubleTable (Matrix.of B) (Sum.inl x0) X) ^ r0 := by
        intro t0 X
        have hb : fanBlock x0 (wOld 0) (u 0) t0 (rr 0) =
            fun j : Fin (rr 0) => if (j : ℕ) = 0 then t0 else x0 := by
          simp only [fanBlock, hw, ite_false]
        rw [hb]
        have key : ∀ n (hn : n = r0 + 1), ∏ j : Fin n,
            ι (doubleTable (Matrix.of B) (Sum.inl (if (j : ℕ) = 0 then t0 else x0)) X) =
            ι (doubleTable (Matrix.of B) (Sum.inl t0) X) *
              ι (doubleTable (Matrix.of B) (Sum.inl x0) X) ^ r0 := by
          rintro n rfl
          rw [Fin.prod_univ_succ]
          congr 1
          rw [Finset.prod_congr rfl (fun j _ => ?_ : ∀ j ∈ (Finset.univ : Finset (Fin r0)),
              ι (doubleTable (Matrix.of B) (Sum.inl (if ((Fin.succ j : Fin (r0 + 1)) : ℕ) = 0
                then t0 else x0)) X) = ι (doubleTable (Matrix.of B) (Sum.inl x0) X)),
            Finset.prod_const, Finset.card_univ, Fintype.card_fin]
          have : ((Fin.succ j : Fin (r0 + 1)) : ℕ) ≠ 0 := Nat.succ_ne_zero _
          rw [ite_eq_right_of_eq_false _ _ (eq_false this)]
        exact key _ hr0
      simp only [eφ, hprod]
      simp only [hw, ite_false]
      simp only [hw1]
      have hinner : ∀ t0 : Fin l, ι (doubleTable (Matrix.of B) (Sum.inl t0) (u 0) ^ (P.period - 1)) *
          (ι (fanConstS P x0 (fun i => rr i.succ) (fun i => wOld i.succ) (fun i => u i.succ)) *
            ∑ X, if shoreOf X = 1 then
              ι (g (Fin.append (Fin.cons X (fun i => u i.succ)) (fun i => Sum.inl (v i)))) *
                (ι (doubleTable (Matrix.of B) (Sum.inl t0) X) *
                  ι (doubleTable (Matrix.of B) (Sum.inl x0) X) ^ r0) else 0) =
          ι (fanConstS P x0 (fun i => rr i.succ) (fun i => wOld i.succ) (fun i => u i.succ)) *
            ∑ Y : Fin r, ι (g (Fin.append (Fin.cons (Sum.inr Y) (fun i => u i.succ))
                (fun i => Sum.inl (v i)))) * ι (B x0 Y) ^ r0 *
              ι (B t0 Y0 ^ (P.period - 1) * B t0 Y) := by
        intro t0
        rw [sum_shore_one, hY0, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun Y _ => ?_
        simp only [doubleTable_inl_inr, map_mul, map_pow]
        ring
      rw [Finset.sum_congr rfl fun t0 _ => hinner t0]
      rw [← Finset.mul_sum, Finset.sum_comm]
      have hsum := sorted_col_fan_sum P x0
        (fun Y => ι (g (Fin.append (Fin.cons (Sum.inr Y) (fun i => u i.succ))
          (fun i => (Sum.inl (v i) : Fin l ⊕ Fin r))))) Y0 (hr 0) (hcol 0 hw)
        (fun Y hY => by
          have := sDeg_first_twin P hg' (fun i => u i.succ) (fun i => Sum.inl (v i))
            (Sum.inr Y) (Sum.inr Y0) (by simp [sClass, hY]) (by rw [← hY0]; exact hfit0)
          rw [hd0] at this
          exact this)
      have hre : ∀ Y : Fin r, ∑ t0 : Fin l, ι (g (Fin.append (Fin.cons (Sum.inr Y)
          (fun i => u i.succ)) (fun i => (Sum.inl (v i) : Fin l ⊕ Fin r)))) * ι (B x0 Y) ^ r0 *
            ι (B t0 Y0 ^ (P.period - 1) * B t0 Y) =
          ι (g (Fin.append (Fin.cons (Sum.inr Y) (fun i => u i.succ))
            (fun i => (Sum.inl (v i) : Fin l ⊕ Fin r)))) * ι (B x0 Y) ^ (rr 0 - 1) *
            ι (∑ t, B t Y0 ^ (P.period - 1) * B t Y) := by
        intro Y
        rw [hr0, Nat.add_sub_cancel, map_sum, Finset.mul_sum]
      simp only [hre]
      rw [hsum, hY0, map_mul, fanConstS_col P x0 Y0, ← hY0, hu0]
      ring

/-- The sorted fan constant is nonzero. -/
theorem fanConstS_ne_zero {a : ℕ} (rr : Fin a → ℕ) (w : Fin a → Fin 2)
    (u : Fin a → Fin l ⊕ Fin r) (hu : ∀ i, shoreOf (u i) = w i) :
    fanConstS P x0 rr w u ≠ 0 := by
  have hr : (r : ℂ) ≠ 0 := by
    rw [sorted_card_col ι P]
    exact mul_ne_zero (by exact_mod_cast P.colSize_pos.ne') (by exact_mod_cast P.order_pos.ne')
  have hl : (l : ℂ) ≠ 0 := by
    rw [sorted_card_row ι P]
    exact mul_ne_zero (by exact_mod_cast P.rowSize_pos.ne') (by exact_mod_cast P.order_pos.ne')
  refine Finset.prod_ne_zero_iff.mpr fun i _ => ?_
  by_cases hw : w i = 0
  · rw [ite_eq_left hw]
    intro h0
    have := congrArg ι h0
    rw [fanConstS_row P x0, map_zero] at this
    exact mul_ne_zero (pow_ne_zero _ (mul_ne_zero (pow_ne_zero _ P.scale_ne_zero) hr))
      (by exact_mod_cast P.rowSize_pos.ne') this
  · rw [ite_eq_right hw]
    obtain ⟨Y0, hY0⟩ : ∃ Y0, u i = Sum.inr Y0 := by
      have := hu i
      rcases h : u i with y | y
      · rw [h] at this; exact absurd this.symm (by simpa [shoreOf] using hw)
      · exact ⟨y, rfl⟩
    rw [hY0]
    intro h0
    have := congrArg ι h0
    rw [fanConstS_col P x0 Y0, map_zero] at this
    refine mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ P.scale_ne_zero) hl)
      (by exact_mod_cast P.colSize_pos.ne')) (pow_ne_zero _ (sorted_entry_ne_zero ι P _ _)) this

/-- The left inverse attached to a choice of fan lengths. -/
def sortedInverse {m : ℕ} (word : Fin m → Fin 2) (rr : Fin m → ℕ) :
    ((Fin (0 + tot m rr) → Fin l) → K) →ₗ[K] ((Fin m → Fin l ⊕ Fin r) → K) where
  toFun s u := if ∀ j, shoreOf (u j) = word j then (fanConstS P x0 rr word u)⁻¹ *
    ∑ t, fanWeight B x0 P.period word u t *
      s (Fin.append (Fin.elim0 : Fin 0 → Fin l) (fillS x0 m rr word u t)) else 0
  map_add' s s' := by
    funext u
    simp only [Pi.add_apply]
    split_ifs
    · rw [← mul_add, ← Finset.sum_add_distrib]
      first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | congr 1
      refine Finset.sum_congr rfl fun t _ => ?_
      ring
    · simp
  map_smul' c s := by
    funext u
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs
    · simp only [Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ => ?_
      ring
    · simp

end Sorted

/-- **`SortedEncoding` for every sorted sheet** (Lemma 7.6, encoding
paragraph): at most `h^m` linear maps, on degree-one row words of length
at most `h m`, at every boundary word of shores. -/
theorem sortedEncoding_of_lift {l r : ℕ} {K : Type} [Field K] {ι : K →+* ℂ}
    {B : Fin l → Fin r → K} (P : PeriodicLift fun x y => ι (B x y)) :
    SortedEncoding (Matrix.of B) P.period := by
  intro m word
  have hp := P.period_pos
  have hl : 0 < l := by
    rcases Nat.eq_zero_or_pos l with h | h
    · exfalso
      have h1 := sorted_card_row ι P
      subst h
      have h2 : (P.rowSize : ℂ) * P.order ≠ 0 := mul_ne_zero
        (by exact_mod_cast P.rowSize_pos.ne') (by exact_mod_cast P.order_pos.ne')
      exact h2 (by rw [← h1]; simp)
    · exact h
  let x0 : Fin l := ⟨0, hl⟩
  let rr : Fin (P.period ^ m) → Fin m → ℕ := fun i j => (finFunctionFinEquiv.symm i j : ℕ) + 1
  refine ⟨P.period ^ m, fun i => 0 + tot m (rr i), fun i => sortedInverse P x0 word (rr i),
    le_rfl, fun i => ?_, ?_⟩
  · have := tot_le P.period m (rr i) (fun j => (finFunctionFinEquiv.symm i j).isLt)
    show 0 + tot m (rr i) ≤ P.period * m
    omega
  intro f hf
  obtain ⟨d, hd⟩ := sDeg_of_sortedMarked hf
  let ρ : Fin m → Fin P.period := fun j => if word j = 0 then
    ⟨(d j + P.period - 1) % P.period, Nat.mod_lt _ hp⟩ else ⟨P.period - 1 - d j % P.period, by omega⟩
  refine ⟨finFunctionFinEquiv ρ, ?_⟩
  have hrr : rr (finFunctionFinEquiv ρ) = fun j => (ρ j : ℕ) + 1 := by
    funext j
    simp only [rr, Equiv.symm_apply_apply]
  have hρ0 : ∀ j, word j = 0 → (ρ j : ℕ) = (d j + P.period - 1) % P.period := by
    intro j hj
    simp only [ρ, hj, ite_true]
  have hρ1 : ∀ j, word j ≠ 0 → (ρ j : ℕ) = P.period - 1 - d j % P.period := by
    intro j hj
    simp only [ρ, hj, ite_false]
  have hg : f ∈ sDeg (Matrix.of B) (m + 0) (Fin.append word (fun _ : Fin 0 => 0))
      (Fin.append d (fun _ : Fin 0 => 1)) := by
    refine sDeg_congr hd ?_ ?_ (fun _ _ => rfl)
    · funext j; rw [append_apply_val]; simp
    · funext j; rw [append_apply_val]; simp
  obtain ⟨s0, hs0, hval⟩ := sorted_encodeAux P x0 m 0 (rr (finFunctionFinEquiv ρ)) word d
    (fun j => by simp only [hrr]; omega)
    (fun j hj => by rw [hrr]; simp only; rw [hρ0 j hj]; exact fan_residue hp)
    (fun j hj => by
      rw [hrr]
      simp only
      rw [hρ1 j hj]
      have e : P.period - 1 - d j % P.period + 1 + d j = P.period * (d j / P.period + 1) := by
        have h1 := Nat.div_add_mod (d j) P.period
        have h2 := Nat.mod_lt (d j) hp
        rw [Nat.mul_add, Nat.mul_one]
        omega
      rw [e, Nat.mul_mod_right])
    f hg
  refine ⟨_, sDeg_degreeOne hs0, ?_⟩
  funext u
  show f u = (if ∀ j, shoreOf (u j) = word j then _ else 0)
  by_cases hu : ∀ j, shoreOf (u j) = word j
  · rw [ite_eq_left hu]
    have hv := hval u hu Fin.elim0
    have hx : Fin.append u (fun i => Sum.inl ((Fin.elim0 : Fin 0 → Fin l) i)) = u := by
      funext j; rw [append_apply_val]; simp
    rw [hx, ← map_mul] at hv
    have hc := fanConstS_ne_zero P x0 (rr (finFunctionFinEquiv ρ)) word u hu
    apply mul_left_cancel₀ hc
    rw [← mul_assoc, mul_inv_cancel₀ hc, one_mul]
    exact (ι.injective hv).symm
  · rw [ite_eq_right hu]
    obtain ⟨V, E, _, _, G, -, sort, rfl⟩ := hf
    obtain ⟨j, hj⟩ := not_forall.mp hu
    exact typedBoundaryGraphValue_zero_of_wrongPin _ _ _ _ _ j hj


end SymPlGH.FiniteType
