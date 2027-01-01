module

public import SymPlGH.Evaluation.Odd.Codes.FrobPlaceMul

/-!
# One or two codes in front of a word, crossing its first part (Section 13)

Section 13.

For a family of codes `F` and words `u`, `r`:

* `FrobCodeFamily.crossFwd c u r`: the code `c` in front of `u ++ r` crosses the letters of `u` one by one;
  `crossFwd2 c d u r`: the two codes `c d` in front cross each letter of `u`, `d` first; both read as the move of the
  entries (`read_crossFwd`, `read_crossFwd2`);
* `leftAt_append_right`: at a place of the second part of an appended word, the left multiplication by a code is the
  crossing of the code past the first part followed by the left multiplication of the second part;
* `leftAt2`: the left multiplication by two codes at adjacent places, the later place first; it reads as COPY at the
  two places (`read_leftAt2`); `leftAt2_append_right`, `leftAt2_append_left`;
* `insertAt2`: the slot embedding of two codes at adjacent places; `insertAt2_wordMul`: the slotwise product with it as
  first factor is `leftAt2`;
* `frontCol2`, `placeMul2`: two vectors in front of a word and the left multiplication by them at adjacent places;
  `placeMul2_eq_leftMulM`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Evaluation.Odd.Codes

open CategoryTheory MonoidalCategory Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Structure
open SymPlGH.Record.Direct (copyProduct unitColumn)
open SymPlGH.OrderedCoordinateMatrix (ofEquiv ofEquiv_mul mul_ofEquiv)
open scoped Matrix Kronecker

/-! ### The moves of the entries -/

section Points

variable {σ : Type} (X : σ → Type)

/-- The points of a word with a letter in front of an appended word, the entry of the letter moved after the first
part. -/
def moveFwd (c : σ) : ∀ u r : List σ, wordOf X (c :: (u ++ r)) ≃ wordOf X (u ++ c :: r)
  | [], _ => Equiv.refl _
  | e :: u, r => (swapFirst X c e (u ++ r)).trans ((Equiv.refl (X e)).prodCongr (moveFwd c u r))

/-- Moving a code forward past a word, on coordinates. -/
theorem moveFwd_apply (c : σ) : ∀ (u r : List σ) (a : X c) (x : wordOf X u) (y : wordOf X r),
    moveFwd X c u r ((wordHeadEquiv X c (u ++ r)).symm (a, (wordAppend X u r).symm (x, y))) =
      (wordAppend X u (c :: r)).symm (x, (wordHeadEquiv X c r).symm (a, y))
  | [], _, _, _, _ => rfl
  | _ :: u, r, a, x, y => congrArg (Prod.mk x.1) (moveFwd_apply c u r a x.2 y)

/-- The points of a word with two letters in front of an appended word, the two entries moved after the first
part. -/
def moveFwd2 (c d : σ) : ∀ u r : List σ, wordOf X (c :: d :: (u ++ r)) ≃ wordOf X (u ++ c :: d :: r)
  | [], _ => Equiv.refl _
  | e :: u, r => ((Equiv.refl (X c)).prodCongr (swapFirst X d e (u ++ r))).trans
      ((swapFirst X c e (d :: (u ++ r))).trans ((Equiv.refl (X e)).prodCongr (moveFwd2 c d u r)))

/-- Moving two codes forward past a word, on coordinates. -/
theorem moveFwd2_apply (c d : σ) : ∀ (u r : List σ) (a : X c) (b : X d) (x : wordOf X u) (y : wordOf X r),
    moveFwd2 X c d u r ((wordHeadEquiv X c (d :: (u ++ r))).symm (a, (wordHeadEquiv X d (u ++ r)).symm
      (b, (wordAppend X u r).symm (x, y)))) =
      (wordAppend X u (c :: d :: r)).symm
        (x, (wordHeadEquiv X c (d :: r)).symm (a, (wordHeadEquiv X d r).symm (b, y)))
  | [], _, _, _, _, _ => rfl
  | _ :: u, r, a, b, x, y => congrArg (Prod.mk x.1) (moveFwd2_apply c d u r a b x.2 y)

/-- The point of a word with two letters followed by an appended word, as a point of the appended word. -/
theorem wordAppend_cons2_symm' (c d : σ) (u r : List σ) (a : X c) (b : X d) (x : wordOf X u) (y : wordOf X r) :
    (wordAppend X (c :: d :: u) r).symm ((wordHeadEquiv X c (d :: u)).symm (a, (wordHeadEquiv X d u).symm (b, x)), y) =
      (wordHeadEquiv X c (d :: (u ++ r))).symm
        (a, (wordHeadEquiv X d (u ++ r)).symm (b, (wordAppend X u r).symm (x, y))) :=
  rfl

/-- The point of a word with two letters followed by an appended word, split at the appended word. -/
theorem wordAppend_cons2_symm (c d : σ) (u r : List σ) (a : X c) (b : X d) (x : wordOf X u) (y : wordOf X r) :
    wordAppend X (c :: d :: u) r ((wordHeadEquiv X c (d :: (u ++ r))).symm
      (a, (wordHeadEquiv X d (u ++ r)).symm (b, (wordAppend X u r).symm (x, y)))) =
      ((wordHeadEquiv X c (d :: u)).symm (a, (wordHeadEquiv X d u).symm (b, x)), y) := by
  rw [← wordAppend_cons2_symm', Equiv.apply_symm_apply]

/-- A sum over the coordinates of `c :: w` splits as a sum over the head and the rest. -/
theorem sum_wordOf_cons [∀ s, Fintype (X s)] (c : σ) (w : List σ) (f : wordOf X (c :: w) → ℂ) :
    ∑ m, f m = ∑ a, ∑ x, f ((wordHeadEquiv X c w).symm (a, x)) := by
  rw [← (wordHeadEquiv X c w).symm.sum_comp, Fintype.sum_prod_type]

end Points

namespace FrobCodeFamily

variable {σ : Type} [Fintype σ] [DecidableEq σ] (F : FrobCodeFamily σ)

/-! ### The diagrams -/

/-- **A code in front of an appended word crossing the first part** (Section 13): the crossings of the code with the
letters of the first part, from the first to the last. -/
def crossFwd (c : σ) : ∀ u r : List σ, (⟨c :: (u ++ r)⟩ : F.Diag) ⟶ ⟨u ++ c :: r⟩
  | [], _ => 𝟙 _
  | e :: u, r => F.onFirstTwo (u ++ r) (F.sym c e) ≫ F.onRest e (crossFwd c u r)

/-- **Two codes in front of an appended word crossing the first part**: each letter of the first part is crossed by
the second code, then by the first. -/
def crossFwd2 (c d : σ) : ∀ u r : List σ, (⟨c :: d :: (u ++ r)⟩ : F.Diag) ⟶ ⟨u ++ c :: d :: r⟩
  | [], _ => 𝟙 _
  | e :: u, r => F.onRest c (F.onFirstTwo (u ++ r) (F.sym d e)) ≫ F.onFirstTwo (d :: (u ++ r)) (F.sym c e) ≫
      F.onRest e (crossFwd2 c d u r)

/-- **The left multiplication by two codes at two adjacent places** (Section 13): the code of the later place first,
then the code of the earlier place. -/
def leftAt2 (w : List σ) (q : ℕ) (hq : q + 1 < w.length) (c d : σ) (hc : w.get ⟨q, Nat.lt_of_succ_lt hq⟩ = c)
    (hd : w.get ⟨q + 1, hq⟩ = d) : (⟨c :: d :: w⟩ : F.Diag) ⟶ ⟨w⟩ :=
  F.onRest c (F.leftAt w ⟨q + 1, hq⟩ d hd) ≫ F.leftAt w ⟨q, Nat.lt_of_succ_lt hq⟩ c hc

/-- **The slot embedding of two codes at two adjacent places of a word**: the codes at the places, the units at the
other places. -/
def insertAt2 : ∀ (q : ℕ) (w : List σ) (hq : q + 1 < w.length) (c d : σ),
    w.get ⟨q, Nat.lt_of_succ_lt hq⟩ = c → w.get ⟨q + 1, hq⟩ = d → ((⟨[c, d]⟩ : F.Diag) ⟶ ⟨w⟩)
  | 0, e :: f :: w, _, _, _, hc, hd => hc ▸ hd ▸ (𝟙 (⟨[e, f]⟩ : F.Diag) ⊗ₘ F.wordUnit w)
  | 0, [], hq, _, _, _, _ => absurd hq (by simp)
  | 0, [_], hq, _, _, _, _ => absurd hq (by simp)
  | q + 1, e :: w, hq, c, d, hc, hd => F.unitFront e (insertAt2 q w (Nat.lt_of_succ_lt_succ hq) c d hc hd)
  | _ + 1, [], hq, _, _, _, _ => absurd hq (by simp)

variable {F} (C : F.Coords)

namespace Coords

/-! ### The readings -/

/-- The reading of the forward crossing is a permutation matrix. -/
theorem read_crossFwd (c : σ) : ∀ u r : List σ,
    C.read (c :: (u ++ r)) (u ++ c :: r) (F.crossFwd c u r) = ofEquiv (moveFwd C.X c u r)
  | [], r => (C.read_id (c :: r)).trans SymPlGH.OrderedCoordinateMatrix.ofEquiv_refl.symm
  | e :: u, r => by
      show C.read (c :: e :: (u ++ r)) (e :: (u ++ c :: r))
        (F.onFirstTwo (u ++ r) (F.sym c e) ≫ F.onRest e (F.crossFwd c u r)) = _
      rw [C.read_comp, read_onRest, read_crossFwd c u r, read_sym_first, wordKron_one_ofEquiv,
        SymPlGH.OrderedCoordinateMatrix.ofEquiv_trans]
      exact congrArg ofEquiv (Equiv.ext fun _ => rfl)

/-- The reading of the double forward crossing is a permutation matrix. -/
theorem read_crossFwd2 (c d : σ) : ∀ u r : List σ,
    C.read (c :: d :: (u ++ r)) (u ++ c :: d :: r) (F.crossFwd2 c d u r) = ofEquiv (moveFwd2 C.X c d u r)
  | [], r => (C.read_id (c :: d :: r)).trans SymPlGH.OrderedCoordinateMatrix.ofEquiv_refl.symm
  | e :: u, r => by
      show C.read (c :: d :: e :: (u ++ r)) (e :: (u ++ c :: d :: r))
        (F.onRest c (F.onFirstTwo (u ++ r) (F.sym d e)) ≫ F.onFirstTwo (d :: (u ++ r)) (F.sym c e) ≫
          F.onRest e (F.crossFwd2 c d u r)) = _
      rw [C.read_comp, C.read_comp, read_onRest, read_onRest, read_crossFwd2 c d u r, read_sym_first,
        read_sym_first, wordKron_one_ofEquiv, wordKron_one_ofEquiv, SymPlGH.OrderedCoordinateMatrix.ofEquiv_trans,
        SymPlGH.OrderedCoordinateMatrix.ofEquiv_trans]
      exact congrArg ofEquiv (Equiv.ext fun _ => rfl)

/-- The coordinate at a place of the second part of an appended word is the coordinate of the second part. -/
theorem slotVal_append_right : ∀ (u r : List σ) (j : ℕ) (hj : j < r.length) (hj' : j + u.length < (u ++ r).length)
    (s : σ) (h : r.get ⟨j, hj⟩ = s) (h' : (u ++ r).get ⟨j + u.length, hj'⟩ = s) (a : wordOf C.X u)
    (b : wordOf C.X r), C.slotVal ⟨j + u.length, hj'⟩ h' ((wordAppend C.X u r).symm (a, b)) = C.slotVal ⟨j, hj⟩ h b
  | [], _, _, _, _, _, _, _, _, _ => rfl
  | _ :: u, r, j, hj, hj', s, h, h', a, b =>
    slotVal_append_right u r j hj (by simp only [List.length_append, List.length_cons] at hj' ⊢; omega) s h h'
      a.2 b

/-- **The left multiplication by two codes at adjacent places reads as COPY at the two places.** -/
theorem read_leftAt2 (w : List σ) (q : ℕ) (hq : q + 1 < w.length) (c d : σ)
    (hc : w.get ⟨q, Nat.lt_of_succ_lt hq⟩ = c) (hd : w.get ⟨q + 1, hq⟩ = d) :
    C.read (c :: d :: w) w (F.leftAt2 w q hq c d hc hd) =
      Matrix.of fun z yv => if (wordHeadEquiv C.X d w (wordHeadEquiv C.X c (d :: w) yv).2).2 = z ∧
        (wordHeadEquiv C.X c (d :: w) yv).1 = C.slotVal ⟨q, Nat.lt_of_succ_lt hq⟩ hc z ∧
        (wordHeadEquiv C.X d w (wordHeadEquiv C.X c (d :: w) yv).2).1 = C.slotVal ⟨q + 1, hq⟩ hd z then 1 else 0 := by
  rw [leftAt2, C.read_comp, read_onRest, read_leftAt, read_leftAt]
  ext z yv
  obtain ⟨y₀, y₁, y', rfl⟩ : ∃ (a : C.X c) (b : C.X d) (v : wordOf C.X w),
      yv = (wordHeadEquiv C.X c (d :: w)).symm (a, (wordHeadEquiv C.X d w).symm (b, v)) :=
    ⟨yv.1, yv.2.1, yv.2.2, rfl⟩
  rw [Matrix.mul_apply, Finset.sum_eq_single ((wordHeadEquiv C.X c w).symm (y₀, z))]
  · show (if z = z ∧ y₀ = C.slotVal ⟨q, Nat.lt_of_succ_lt hq⟩ hc z then (1 : ℂ) else 0) *
        ((1 : Matrix (wordOf C.X [c]) (wordOf C.X [c]) ℂ) ((wordOne C.X c).symm y₀) ((wordOne C.X c).symm y₀) *
          (if y' = z ∧ y₁ = C.slotVal ⟨q + 1, hq⟩ hd z then (1 : ℂ) else 0)) =
      if y' = z ∧ y₀ = C.slotVal ⟨q, Nat.lt_of_succ_lt hq⟩ hc z ∧ y₁ = C.slotVal ⟨q + 1, hq⟩ hd z then 1 else 0
    rw [one_wordOne]
    by_cases h1 : y' = z <;> by_cases h2 : y₀ = C.slotVal ⟨q, Nat.lt_of_succ_lt hq⟩ hc z <;>
      by_cases h3 : y₁ = C.slotVal ⟨q + 1, hq⟩ hd z <;> simp [h1, h2, h3]
  · intro m _ hm
    obtain ⟨m₀, m', rfl⟩ : ∃ (a : C.X c) (x : wordOf C.X w), m = (wordHeadEquiv C.X c w).symm (a, x) :=
      ⟨m.1, m.2, rfl⟩
    show (if m' = z ∧ m₀ = C.slotVal ⟨q, Nat.lt_of_succ_lt hq⟩ hc z then (1 : ℂ) else 0) *
        ((1 : Matrix (wordOf C.X [c]) (wordOf C.X [c]) ℂ) ((wordOne C.X c).symm m₀) ((wordOne C.X c).symm y₀) *
          (if y' = m' ∧ y₁ = C.slotVal ⟨q + 1, hq⟩ hd m' then (1 : ℂ) else 0)) = 0
    rw [one_wordOne]
    by_cases h1 : m' = z
    · subst h1
      have h2 : m₀ ≠ y₀ := fun e => hm (by rw [e])
      simp [h2]
    · simp [h1]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- **The slot embedding of two codes at adjacent places reads as the pairs of coordinates at the places.** -/
theorem read_insertAt2 : ∀ (q : ℕ) (w : List σ) (hq : q + 1 < w.length) (c d : σ)
    (hc : w.get ⟨q, Nat.lt_of_succ_lt hq⟩ = c) (hd : w.get ⟨q + 1, hq⟩ = d),
    C.read [c, d] w (F.insertAt2 q w hq c d hc hd) =
      Matrix.of fun z yy => if wordTwo C.X c d yy =
        (C.slotVal ⟨q, Nat.lt_of_succ_lt hq⟩ hc z, C.slotVal ⟨q + 1, hq⟩ hd z) then 1 else 0
  | 0, e :: f :: w, hq, c, d, hc, hd => by
      have he : e = c := hc
      have hf : f = d := hd
      subst he hf
      show C.read ([e, f] ++ []) ([e, f] ++ w) (𝟙 (⟨[e, f]⟩ : F.Diag) ⊗ₘ F.wordUnit w) = _
      rw [C.read_kron, C.read_id, read_wordUnit]
      ext z yy
      obtain ⟨z₀, z₁, z', rfl⟩ : ∃ (a : C.X e) (b : C.X f) (r : wordOf C.X w),
          z = (wordHeadEquiv C.X e (f :: w)).symm (a, (wordHeadEquiv C.X f w).symm (b, r)) :=
        ⟨z.1, z.2.1, z.2.2, rfl⟩
      obtain ⟨y, rfl⟩ : ∃ y, yy = (wordTwo C.X e f).symm y := ⟨_, (Equiv.symm_apply_apply _ _).symm⟩
      show (1 : Matrix (wordOf C.X [e, f]) (wordOf C.X [e, f]) ℂ) ((wordTwo C.X e f).symm (z₀, z₁))
          ((wordTwo C.X e f).symm y) * unitColumn (wordOf C.X w) z' () = if y = (z₀, z₁) then 1 else 0
      rw [one_wordTwo]
      show (if (z₀, z₁) = y then (1 : ℂ) else 0) * 1 = _
      rw [mul_one]
      exact ite_one_zero_congr ⟨Eq.symm, Eq.symm⟩
  | 0, [], hq, _, _, _, _ => absurd hq (by simp)
  | 0, [_], hq, _, _, _, _ => absurd hq (by simp)
  | q + 1, e :: w, hq, c, d, hc, hd => by
      show C.read [c, d] (e :: w) (F.unitFront e (F.insertAt2 q w (Nat.lt_of_succ_lt_succ hq) c d hc hd)) = _
      rw [read_unitFront, C.read_unit, read_insertAt2 q w (Nat.lt_of_succ_lt_succ hq) c d hc hd]
      ext z yy
      obtain ⟨z₀, z', rfl⟩ : ∃ (a : C.X e) (r : wordOf C.X w), z = (wordHeadEquiv C.X e w).symm (a, r) :=
        ⟨z.1, z.2, rfl⟩
      show unitColumn (C.X e) z₀ () * (if wordTwo C.X c d yy = (C.slotVal ⟨q, Nat.lt_of_succ_lt
          (Nat.lt_of_succ_lt_succ hq)⟩ hc z', C.slotVal ⟨q + 1, Nat.lt_of_succ_lt_succ hq⟩ hd z') then (1 : ℂ)
          else 0) = _
      rw [show unitColumn (C.X e) z₀ () = 1 from rfl, one_mul]
      rfl
  | _ + 1, [], hq, _, _, _, _ => absurd hq (by simp)

/-- **The slotwise product with the slot embedding of two codes at adjacent places as the first factor reads as COPY
at the two places.** -/
theorem read_insertAt2_wordMul (w : List σ) (q : ℕ) (hq : q + 1 < w.length) (c d : σ)
    (hc : w.get ⟨q, Nat.lt_of_succ_lt hq⟩ = c) (hd : w.get ⟨q + 1, hq⟩ = d) :
    C.read ([c, d] ++ w) w (F.idRight (F.insertAt2 q w hq c d hc hd) w ≫ F.wordMul w) =
      Matrix.of fun z yv => if (wordAppend C.X [c, d] w yv).2 = z ∧ wordTwo C.X c d (wordAppend C.X [c, d] w yv).1 =
        (C.slotVal ⟨q, Nat.lt_of_succ_lt hq⟩ hc z, C.slotVal ⟨q + 1, hq⟩ hd z) then 1 else 0 := by
  rw [C.read_comp, C.read_idRight, read_insertAt2, C.read_wordMul]
  ext z yv
  rw [Matrix.mul_apply, ← (wordAppend C.X w w).symm.sum_comp, Fintype.sum_prod_type]
  simp only [submatrix_apply, id, Equiv.apply_symm_apply, copyProduct, wordKron, kroneckerMap_apply, of_apply]
  rw [Finset.sum_eq_single z (fun b _ hb => Finset.sum_eq_zero fun b' _ => by simp [hb]) (by simp),
    Finset.sum_eq_single z (fun b _ hb => by simp [hb]) (by simp), one_wordOf_apply']
  simp only [and_self, ite_true, one_mul, ite_zero_mul_ite_zero, mul_one]
  exact ite_one_zero_congr ⟨fun ⟨h1, h2⟩ => ⟨h2.symm, h1⟩, fun ⟨h1, h2⟩ => ⟨h2, h1.symm⟩⟩

include C in
/-- **The slotwise product with the slot embedding of two codes at adjacent places as the first factor is the left
multiplication by the two codes at the places.** -/
theorem insertAt2_wordMul (w : List σ) (q : ℕ) (hq : q + 1 < w.length) (c d : σ)
    (hc : w.get ⟨q, Nat.lt_of_succ_lt hq⟩ = c) (hd : w.get ⟨q + 1, hq⟩ = d) :
    F.idRight (F.insertAt2 q w hq c d hc hd) w ≫ F.wordMul w = F.leftAt2 w q hq c d hc hd :=
  C.read_injective _ _ ((C.read_insertAt2_wordMul w q hq c d hc hd).trans (by
    rw [show C.read ([c, d] ++ w) w (F.leftAt2 w q hq c d hc hd) =
        C.read (c :: d :: w) w (F.leftAt2 w q hq c d hc hd) from rfl, read_leftAt2]
    ext z yv
    obtain ⟨y₁, y₂, v, rfl⟩ : ∃ (a : C.X c) (b : C.X d) (r : wordOf C.X w),
        yv = (wordHeadEquiv C.X c (d :: w)).symm (a, (wordHeadEquiv C.X d w).symm (b, r)) :=
      ⟨yv.1, yv.2.1, yv.2.2, rfl⟩
    simp only [of_apply, wordAppend_double, Equiv.apply_symm_apply, Prod.mk.injEq]))

end Coords

/-! ### The diagram identities -/

/-- **At a place of the second part of an appended word, the left multiplication by a code** is the crossing of the
code past the first part followed by the left multiplication of the second part. -/
theorem leftAt_append_right (u r : List σ) (j : ℕ) (hj : j < r.length) (hj' : j + u.length < (u ++ r).length)
    (s : σ) (h : r.get ⟨j, hj⟩ = s) (h' : (u ++ r).get ⟨j + u.length, hj'⟩ = s) :
    F.leftAt (u ++ r) ⟨j + u.length, hj'⟩ s h' = F.crossFwd s u r ≫ F.idLeft u (F.leftAt r ⟨j, hj⟩ s h) := by
  obtain ⟨C⟩ := F.nonempty_coords
  apply C.read_injective
  rw [C.read_comp, C.read_leftAt, C.read_crossFwd, C.read_idLeft, C.read_leftAt, mul_ofEquiv]
  ext z yv
  obtain ⟨z₁, z₂, rfl⟩ : ∃ (a : wordOf C.X u) (b : wordOf C.X r), z = (wordAppend C.X u r).symm (a, b) :=
    ⟨_, _, ((wordAppend C.X u r).symm_apply_apply z).symm⟩
  obtain ⟨y₀, y₁, y₂, rfl⟩ : ∃ (a : C.X s) (b : wordOf C.X u) (d : wordOf C.X r),
      yv = (wordHeadEquiv C.X s (u ++ r)).symm (a, (wordAppend C.X u r).symm (b, d)) :=
    ⟨yv.1, _, _, Prod.ext rfl ((wordAppend C.X u r).symm_apply_apply yv.2).symm⟩
  rw [submatrix_apply, id_eq, moveFwd_apply, wordKron, submatrix_apply, Equiv.apply_symm_apply,
    Equiv.apply_symm_apply, kroneckerMap_apply]
  simp only [of_apply, Equiv.apply_symm_apply, C.slotVal_append_right u r j hj hj' s h h', Equiv.apply_eq_iff_eq,
    Prod.mk.injEq, Matrix.one_apply, ite_zero_mul_ite_zero, mul_one]
  exact Coords.ite_one_zero_congr ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1.symm, h2, h3⟩, fun ⟨h1, h2, h3⟩ => ⟨⟨h1.symm, h2⟩, h3⟩⟩

/-- **At two adjacent places of the second part of an appended word, the left multiplication by two codes** is the
crossing of the two codes past the first part followed by the left multiplication of the second part. -/
theorem leftAt2_append_right (u r : List σ) (q : ℕ) (hq : q + 1 < r.length)
    (hq' : q + u.length + 1 < (u ++ r).length) (c d : σ) (hc : r.get ⟨q, Nat.lt_of_succ_lt hq⟩ = c)
    (hd : r.get ⟨q + 1, hq⟩ = d) (hc' : (u ++ r).get ⟨q + u.length, Nat.lt_of_succ_lt hq'⟩ = c)
    (hd' : (u ++ r).get ⟨q + u.length + 1, hq'⟩ = d) :
    F.leftAt2 (u ++ r) (q + u.length) hq' c d hc' hd' =
      F.crossFwd2 c d u r ≫ F.idLeft u (F.leftAt2 r q hq c d hc hd) := by
  obtain ⟨C⟩ := F.nonempty_coords
  have hq1 : q + 1 + u.length < (u ++ r).length := by omega
  have hd'' : (u ++ r).get ⟨q + 1 + u.length, hq1⟩ = d :=
    (congrArg (u ++ r).get (Fin.ext (Nat.add_right_comm q 1 u.length))).trans hd'
  have hs1 := C.slotVal_append_right u r q (Nat.lt_of_succ_lt hq) (Nat.lt_of_succ_lt hq') c hc hc'
  have hs2 := C.slotVal_append_right u r (q + 1) hq hq1 d hd hd''
  apply C.read_injective
  rw [C.read_comp, C.read_leftAt2, C.read_crossFwd2, C.read_idLeft, C.read_leftAt2, mul_ofEquiv]
  ext z yv
  obtain ⟨z₁, z₂, rfl⟩ : ∃ (a : wordOf C.X u) (b : wordOf C.X r), z = (wordAppend C.X u r).symm (a, b) :=
    ⟨_, _, ((wordAppend C.X u r).symm_apply_apply z).symm⟩
  obtain ⟨y₀, y₀', y₁, y₂, rfl⟩ : ∃ (a : C.X c) (a' : C.X d) (b : wordOf C.X u) (e : wordOf C.X r),
      yv = (wordHeadEquiv C.X c (d :: (u ++ r))).symm (a, (wordHeadEquiv C.X d (u ++ r)).symm
        (a', (wordAppend C.X u r).symm (b, e))) :=
    ⟨yv.1, yv.2.1, _, _, Prod.ext rfl (Prod.ext rfl ((wordAppend C.X u r).symm_apply_apply yv.2.2).symm)⟩
  rw [submatrix_apply, id_eq, moveFwd2_apply, wordKron, submatrix_apply, Equiv.apply_symm_apply,
    Equiv.apply_symm_apply, kroneckerMap_apply]
  have e2 : C.slotVal ⟨q + u.length + 1, hq'⟩ hd' ((wordAppend C.X u r).symm (z₁, z₂)) =
      C.slotVal ⟨q + 1, hq⟩ hd z₂ := by
    rw [← hs2]
    exact (C.slotVal_eq_iff _ _ _ _ _).2
      (congrArg (entry C.X (u ++ r) _) (Fin.ext (Nat.add_right_comm q u.length 1)))
  simp only [of_apply, Equiv.apply_symm_apply, hs1, e2, Equiv.apply_eq_iff_eq, Prod.mk.injEq, Matrix.one_apply,
    ite_zero_mul_ite_zero, mul_one]
  exact Coords.ite_one_zero_congr ⟨fun ⟨⟨h1, h2⟩, h3, h4⟩ => ⟨h1.symm, h2, h3, h4⟩,
    fun ⟨h1, h2, h3, h4⟩ => ⟨⟨h1.symm, h2⟩, h3, h4⟩⟩

/-- **At two adjacent places of the first part of an appended word, the left multiplication by two codes** is that
of the first part beside the identity of the second. -/
theorem leftAt2_append_left (u r : List σ) (q : ℕ) (hq : q + 1 < u.length) (hq' : q + 1 < (u ++ r).length)
    (c d : σ) (hc : u.get ⟨q, Nat.lt_of_succ_lt hq⟩ = c) (hd : u.get ⟨q + 1, hq⟩ = d)
    (hc' : (u ++ r).get ⟨q, Nat.lt_of_succ_lt hq'⟩ = c) (hd' : (u ++ r).get ⟨q + 1, hq'⟩ = d) :
    F.leftAt2 (u ++ r) q hq' c d hc' hd' = F.idRight (F.leftAt2 u q hq c d hc hd) r := by
  obtain ⟨C⟩ := F.nonempty_coords
  have hs1 := C.slotVal_append_left u r q (Nat.lt_of_succ_lt hq) (Nat.lt_of_succ_lt hq') c hc hc'
  have hs2 := C.slotVal_append_left u r (q + 1) hq hq' d hd hd'
  apply C.read_injective
  rw [C.read_leftAt2, show C.read (c :: d :: (u ++ r)) (u ++ r) (F.idRight (F.leftAt2 u q hq c d hc hd) r) =
    wordKron (C.read (c :: d :: u) u (F.leftAt2 u q hq c d hc hd)) 1 from
      C.read_idRight (F.leftAt2 u q hq c d hc hd) r, C.read_leftAt2]
  ext z yv
  obtain ⟨z₁, z₂, rfl⟩ : ∃ (a : wordOf C.X u) (b : wordOf C.X r), z = (wordAppend C.X u r).symm (a, b) :=
    ⟨_, _, ((wordAppend C.X u r).symm_apply_apply z).symm⟩
  obtain ⟨y₀, y₀', y₁, y₂, rfl⟩ : ∃ (a : C.X c) (a' : C.X d) (b : wordOf C.X u) (e : wordOf C.X r),
      yv = (wordHeadEquiv C.X c (d :: (u ++ r))).symm (a, (wordHeadEquiv C.X d (u ++ r)).symm
        (a', (wordAppend C.X u r).symm (b, e))) :=
    ⟨yv.1, yv.2.1, _, _, Prod.ext rfl (Prod.ext rfl ((wordAppend C.X u r).symm_apply_apply yv.2.2).symm)⟩
  rw [wordKron, submatrix_apply, Equiv.apply_symm_apply, wordAppend_cons2_symm, kroneckerMap_apply]
  simp only [of_apply, Equiv.apply_symm_apply, hs1, hs2, Equiv.apply_eq_iff_eq, Prod.mk.injEq, Matrix.one_apply,
    ite_zero_mul_ite_zero, mul_one]
  exact Coords.ite_one_zero_congr ⟨fun ⟨⟨h1, h2⟩, h3, h4⟩ => ⟨⟨h1, h3, h4⟩, h2.symm⟩,
    fun ⟨⟨h1, h3, h4⟩, h2⟩ => ⟨⟨h1, h2.symm⟩, h3, h4⟩⟩

/-! ### Two vectors in front of a word -/

/-- **Two vectors of codes in front of a word**: the vector at the first two letters beside the identity of the
word. -/
def frontCol2 (c d : σ) (w : List σ) (ζ : (F.code c).H × (F.code d).H → ℂ) :
    Matrix (F.word (c :: d :: w)) (F.word w) ℂ :=
  Matrix.of fun m v => if (wordHeadEquiv _ d w (wordHeadEquiv _ c (d :: w) m).2).2 = v then
    ζ ((wordHeadEquiv _ c (d :: w) m).1, (wordHeadEquiv _ d w (wordHeadEquiv _ c (d :: w) m).2).1) else 0

/-- **The left multiplication of a word by a vector of two codes at two adjacent places.** -/
def placeMul2 (w : List σ) (q : ℕ) (hq : q + 1 < w.length) (c d : σ) (hc : w.get ⟨q, Nat.lt_of_succ_lt hq⟩ = c)
    (hd : w.get ⟨q + 1, hq⟩ = d) (ζ : (F.code c).H × (F.code d).H → ℂ) : Matrix (F.word w) (F.word w) ℂ :=
  mat (F.leftAt2 w q hq c d hc hd) * F.frontCol2 c d w ζ

/-- The entry of the column placing two codes in front of a word is `ζ (a, b)` when the rest of the
    row index equals the column index, and `0` otherwise. -/
theorem frontCol2_apply (c d : σ) (w : List σ) (ζ : (F.code c).H × (F.code d).H → ℂ) (a : (F.code c).H)
    (b : (F.code d).H) (z v : F.word w) :
    F.frontCol2 c d w ζ ((wordHeadEquiv _ c (d :: w)).symm (a, (wordHeadEquiv _ d w).symm (b, z))) v =
      if z = v then ζ (a, b) else 0 := by
  simp only [frontCol2, of_apply, Equiv.apply_symm_apply]

/-- Entries of the placed multiplication of two adjacent codes at position `q`. -/
theorem placeMul2_apply (w : List σ) (q : ℕ) (hq : q + 1 < w.length) (c d : σ)
    (hc : w.get ⟨q, Nat.lt_of_succ_lt hq⟩ = c) (hd : w.get ⟨q + 1, hq⟩ = d) (ζ : (F.code c).H × (F.code d).H → ℂ)
    (z v : F.word w) :
    F.placeMul2 w q hq c d hc hd ζ z v = ∑ a, ∑ b, mat (F.leftAt2 w q hq c d hc hd) z
      ((wordHeadEquiv _ c (d :: w)).symm (a, (wordHeadEquiv _ d w).symm (b, v))) * ζ (a, b) := by
  rw [placeMul2, Matrix.mul_apply, sum_word_cons]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [sum_word_cons]
  simp only [frontCol2_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- The entry of a two-letter diagram extended by the identity on the right is the entry of the
    diagram on the first two letters times the entry of the word projection of `r` on the rest. -/
theorem mat_idRight_two_apply (c d : σ) {u' : List σ} (f : (⟨[c, d]⟩ : F.Diag) ⟶ ⟨u'⟩) (r : List σ)
    (b : F.word u') (y : F.word r) (a : (F.code c).H) (a' : (F.code d).H) (x : F.word r) :
    mat (F.idRight f r) ((wordAppend _ u' r).symm (b, y))
        ((wordHeadEquiv _ c (d :: r)).symm (a, (wordHeadEquiv _ d r).symm (a', x))) =
      mat f b ((wordHeadEquiv _ c [d]).symm (a, (wordHeadEquiv _ d []).symm (a', ()))) * F.wordProj r y x := by
  show (mat f ⊗ₖ F.wordProj r) (wordAppend _ u' r ((wordAppend _ u' r).symm (b, y)))
    ((wordHeadEquiv _ c [d]).symm (a, (wordHeadEquiv _ d []).symm (a', ())), x) = _
  rw [Equiv.apply_symm_apply]
  rfl

/-- **The left multiplication by two codes at adjacent places, through the slot embedding**: the slotwise product
with the slot embedding of the two codes as its first factor. -/
theorem mat_leftAt2_insert_apply (w : List σ) (q : ℕ) (hq : q + 1 < w.length) (c d : σ)
    (hc : w.get ⟨q, Nat.lt_of_succ_lt hq⟩ = c) (hd : w.get ⟨q + 1, hq⟩ = d) (z : F.word w) (a : (F.code c).H)
    (a' : (F.code d).H) (v : F.word w) :
    mat (F.leftAt2 w q hq c d hc hd) z ((wordHeadEquiv _ c (d :: w)).symm (a, (wordHeadEquiv _ d w).symm (a', v))) =
      ∑ b, ∑ y, mat (F.wordMul w) z ((wordAppend _ w w).symm (b, y)) *
        (mat (F.insertAt2 q w hq c d hc hd) b
          ((wordHeadEquiv _ c [d]).symm (a, (wordHeadEquiv _ d []).symm (a', ()))) * F.wordProj w y v) := by
  obtain ⟨C⟩ := F.nonempty_coords
  rw [← C.insertAt2_wordMul w q hq c d hc hd]
  show ∑ m, mat (F.wordMul w) z m * mat (F.idRight (F.insertAt2 q w hq c d hc hd) w) m
    ((wordHeadEquiv _ c (d :: w)).symm (a, (wordHeadEquiv _ d w).symm (a', v))) = _
  rw [sum_word_append F w w]
  simp only [F.mat_idRight_two_apply c d (F.insertAt2 q w hq c d hc hd) w]

/-- A permutation of four sums. -/
theorem sum_comm_four {A A' B Z : Type} [Fintype A] [Fintype A'] [Fintype B] [Fintype Z] (f : A → A' → B → Z → ℂ) :
    ∑ a, ∑ a', ∑ b, ∑ z, f a a' b z = ∑ z, ∑ b, ∑ a, ∑ a', f a a' b z :=
  calc ∑ a, ∑ a', ∑ b, ∑ z, f a a' b z = ∑ a, ∑ z, ∑ b, ∑ a', f a a' b z :=
        Finset.sum_congr rfl fun a _ => sum_comm_three (f a)
    _ = ∑ z, ∑ a, ∑ b, ∑ a', f a a' b z := Finset.sum_comm
    _ = ∑ z, ∑ b, ∑ a, ∑ a', f a a' b z := Finset.sum_congr rfl fun _ _ => Finset.sum_comm

/-- **The left multiplication by two vectors at adjacent places is the left multiplication of the slotwise product of
the word by the slot embedding of the vectors**, on the identity of the word. -/
theorem placeMul2_eq_leftMulM (w : List σ) (q : ℕ) (hq : q + 1 < w.length) (c d : σ)
    (hc : w.get ⟨q, Nat.lt_of_succ_lt hq⟩ = c) (hd : w.get ⟨q + 1, hq⟩ = d) (ζ : (F.code c).H × (F.code d).H → ℂ) :
    F.placeMul2 w q hq c d hc hd ζ = leftMulM (wordPairMul (mat (F.wordMul w)))
      (fun b => ∑ a, ∑ a', mat (F.insertAt2 q w hq c d hc hd) b
        ((wordHeadEquiv _ c [d]).symm (a, (wordHeadEquiv _ d []).symm (a', ()))) * ζ (a, a')) * F.wordProj w := by
  ext z v
  rw [placeMul2_apply, Matrix.mul_apply]
  simp only [mat_leftAt2_insert_apply, leftMulM, wordPairMul, of_apply, submatrix_apply, id, Finset.sum_mul,
    Finset.mul_sum]
  refine (sum_comm_four _).trans ?_
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun b _ =>
    Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun a' _ => ?_
  ring

end FrobCodeFamily

end SymPlGH.Evaluation.Odd.Codes
