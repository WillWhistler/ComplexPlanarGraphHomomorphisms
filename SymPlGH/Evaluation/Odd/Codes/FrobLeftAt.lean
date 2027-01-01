module

public import SymPlGH.Evaluation.Odd.Codes.FrobOpenedMerges

/-!
# The left multiplication of a word algebra by codes at places of the word (Theorem 13.16 and Lemma 13.19)

Section 13 (the factors are multiplied slotwise, interleaved by the symmetries), Lemma 13.19 (moving
`γ_i(d)` from the left to the right of `Y` by `c_Y` equals passing `d` through `Y` and merging it into that same
slot there).

For a family of codes `F` and a word `w`:

* `FrobCodeFamily.leftAt`: a code of the sort of the place `p` of `w`, in front of the word, crosses the letters
  before the place one by one and multiplies the letter at the place; `Coords.read_leftAt`: it reads as COPY at the
  place;
* `Coords.insertAt_wordMul`: the slotwise product of the word with the slot embedding `insertAt` of the code at the
  place as its first factor is `leftAt` (the units at the other places pass the second factor);
* `FrobCodeFamily.insertPair`, `FrobCodeFamily.leftPair`, `Coords.insertPair_wordMul`: the same for two adjacent places
  `q`, `q + 1` of the word, the two codes crossing each earlier letter, the code at `q + 1` first.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Codes

open CategoryTheory MonoidalCategory Matrix SymPlGH.CopyPartition
open SymPlGH.Record.Direct (copyProduct unitColumn)
open SymPlGH.OrderedCoordinateMatrix (ofEquiv mul_ofEquiv)
open scoped Matrix Kronecker

/-- The points of a word with a first letter, as the coordinate of the letter and the point of the later letters. -/
def wordHeadEquiv {σ : Type} (X : σ → Type) (c : σ) (w : List σ) : wordOf X (c :: w) ≃ X c × wordOf X w :=
  Equiv.refl _

namespace FrobCodeFamily

variable {σ : Type} [Fintype σ] [DecidableEq σ] (F : FrobCodeFamily σ)

/-- **The left multiplication by a code at a place of a word** (Section 13): the code in front of the word crosses the
letters before the place one by one and multiplies the letter at the place. -/
def leftAt : ∀ (w : List σ) (p : Fin w.length) (s : σ), w.get p = s → ((⟨s :: w⟩ : F.Diag) ⟶ ⟨w⟩)
  | [], p, _, _ => p.elim0
  | c :: w, ⟨0, _⟩, _, h => h ▸ (F.mul c ⊗ₘ 𝟙 (⟨w⟩ : F.Diag))
  | c :: w, ⟨q + 1, hq⟩, s, h =>
      F.onFirstTwo w (F.sym s c) ≫ F.onRest c (leftAt w ⟨q, Nat.lt_of_succ_lt_succ hq⟩ s h)

/-- **The left multiplication by two codes at two adjacent places of a word**: the two codes in front of the word cross
each letter before the places, the code of the later place first, and multiply the two letters at the places. -/
def leftPair : ∀ (q : ℕ) (w : List σ) (hq : q + 1 < w.length),
    (⟨w.get ⟨q, Nat.lt_of_succ_lt hq⟩ :: w.get ⟨q + 1, hq⟩ :: w⟩ : F.Diag) ⟶ ⟨w⟩
  | 0, c :: d :: w, _ => F.wordMul [c, d] ⊗ₘ 𝟙 (⟨w⟩ : F.Diag)
  | 0, [], hq => absurd hq (by simp)
  | 0, [_], hq => absurd hq (by simp)
  | q + 1, c :: w, hq =>
      (F.onRest (w.get ⟨q, Nat.lt_of_succ_lt (Nat.lt_of_succ_lt_succ hq)⟩)
          (F.onFirstTwo w (F.sym (w.get ⟨q + 1, Nat.lt_of_succ_lt_succ hq⟩) c)) ≫
        F.onFirstTwo (w.get ⟨q + 1, Nat.lt_of_succ_lt_succ hq⟩ :: w)
          (F.sym (w.get ⟨q, Nat.lt_of_succ_lt (Nat.lt_of_succ_lt_succ hq)⟩) c)) ≫
      F.onRest c (leftPair q w (Nat.lt_of_succ_lt_succ hq))
  | _ + 1, [], hq => absurd hq (by simp)

variable {F} (C : F.Coords)

namespace Coords

/-! ### Points of short words -/

section Points

/-- The entry of the identity matrix on a word at `(a, b)` is `1` when `a = b`, and `0` otherwise. -/
theorem one_wordOf_apply' {w : List σ} (a b : wordOf C.X w) :
    (1 : Matrix (wordOf C.X w) (wordOf C.X w) ℂ) a b = if a = b then 1 else 0 :=
  Matrix.one_apply

/-- The entry of the identity matrix on a one-letter word, in letter coordinates `(a, b)`, is `1`
    when `a = b`, and `0` otherwise. -/
theorem one_wordOne (c : σ) (a b : C.X c) :
    (1 : Matrix (wordOf C.X [c]) (wordOf C.X [c]) ℂ) ((wordOne C.X c).symm a) ((wordOne C.X c).symm b) =
      if a = b then 1 else 0 := by
  by_cases h : a = b
  · subst h
    exact (Matrix.one_apply_eq _).trans (by simp)
  · exact (Matrix.one_apply_ne ((wordOne C.X c).symm.injective.ne h)).trans (by simp [h])

/-- The entry of the identity matrix on a two-letter word, in letter coordinates `(a, b)`, is `1`
    when `a = b`, and `0` otherwise. -/
theorem one_wordTwo (c d : σ) (a b : C.X c × C.X d) :
    (1 : Matrix (wordOf C.X [c, d]) (wordOf C.X [c, d]) ℂ) ((wordTwo C.X c d).symm a) ((wordTwo C.X c d).symm b) =
      if a = b then 1 else 0 := by
  by_cases h : a = b
  · subst h
    exact (Matrix.one_apply_eq _).trans (by simp)
  · exact (Matrix.one_apply_ne ((wordTwo C.X c d).symm.injective.ne h)).trans (by simp [h])

/-- The value at the first slot of `c :: w` is the head coordinate. -/
theorem slotVal_head_zero (c : σ) (w : List σ) (hp : 0 < (c :: w).length) (h : (c :: w).get ⟨0, hp⟩ = c)
    (a : C.X c) (r : wordOf C.X w) : C.slotVal ⟨0, hp⟩ h ((wordHeadEquiv C.X c w).symm (a, r)) = a :=
  rfl

/-- The value at slot `q + 1` of `c :: w` is the value at slot `q` of the rest. -/
theorem slotVal_head_succ (c : σ) (w : List σ) (q : ℕ) (hq : q + 1 < (c :: w).length) {s : σ}
    (h : (c :: w).get ⟨q + 1, hq⟩ = s) (a : C.X c) (r : wordOf C.X w) :
    C.slotVal ⟨q + 1, hq⟩ h ((wordHeadEquiv C.X c w).symm (a, r)) = C.slotVal ⟨q, Nat.lt_of_succ_lt_succ hq⟩ h r :=
  rfl

/-- Splitting `c :: d :: w` after two letters gives the two-letter head and the rest. -/
theorem wordAppend_double (c d : σ) (w : List σ) (a : C.X c) (b : C.X d) (r : wordOf C.X w) :
    wordAppend C.X [c, d] w ((wordHeadEquiv C.X c (d :: w)).symm (a, (wordHeadEquiv C.X d w).symm (b, r))) =
      ((wordTwo C.X c d).symm (a, b), r) :=
  rfl

/-- An equality of indicator values from an equivalence of the conditions. -/
theorem ite_one_zero_congr {P Q : Prop} [Decidable P] [Decidable Q] (h : P ↔ Q) :
    (if P then (1 : ℂ) else 0) = if Q then 1 else 0 := by
  by_cases hp : P
  · have hq : Q := h.mp hp
    simp [hp, hq]
  · have hq : ¬ Q := fun hq => hp (h.mpr hq)
    simp [hp, hq]

end Points

/-! ### The readings -/

/-- **The left multiplication by a code at a place reads as COPY at the place.** -/
theorem read_leftAt : ∀ (w : List σ) (p : Fin w.length) (s : σ) (h : w.get p = s),
    C.read (s :: w) w (F.leftAt w p s h) =
      Matrix.of fun z yv => if (wordHeadEquiv C.X s w yv).2 = z ∧ (wordHeadEquiv C.X s w yv).1 = C.slotVal p h z
        then 1 else 0
  | [], p, _, _ => p.elim0
  | c :: w, ⟨0, hp⟩, s, h => by
      have hc : c = s := h
      subst hc
      show C.read ([c, c] ++ w) ([c] ++ w) (F.mul c ⊗ₘ 𝟙 (⟨w⟩ : F.Diag)) = _
      rw [C.read_kron, C.read_mul, C.read_id]
      ext z yv
      obtain ⟨z₀, z', rfl⟩ : ∃ (a : C.X c) (r : wordOf C.X w), z = (wordHeadEquiv C.X c w).symm (a, r) :=
        ⟨z.1, z.2, rfl⟩
      obtain ⟨y, v₀, v', rfl⟩ : ∃ (a : C.X c) (b : C.X c) (r : wordOf C.X w),
          yv = (wordHeadEquiv C.X c (c :: w)).symm (a, (wordHeadEquiv C.X c w).symm (b, r)) :=
        ⟨yv.1, yv.2.1, yv.2.2, rfl⟩
      show copyProduct (C.X c) z₀ (y, v₀) * (1 : Matrix (wordOf C.X w) (wordOf C.X w) ℂ) z' v' = _
      rw [one_wordOf_apply']
      simp only [of_apply, Equiv.apply_symm_apply, Equiv.apply_eq_iff_eq, slotVal_head_zero, copyProduct,
        Prod.mk.injEq, ite_zero_mul_ite_zero, mul_one]
      exact ite_one_zero_congr ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨⟨h2, h3.symm⟩, h1⟩, fun ⟨⟨h2, h3⟩, h1⟩ => ⟨⟨h1, h2⟩, h3.symm⟩⟩
  | c :: w, ⟨q + 1, hq⟩, s, h => by
      show C.read (s :: c :: w) (c :: w)
        (F.onFirstTwo w (F.sym s c) ≫ F.onRest c (F.leftAt w ⟨q, Nat.lt_of_succ_lt_succ hq⟩ s h)) = _
      rw [C.read_comp, read_onRest, read_sym_first, read_leftAt w ⟨q, Nat.lt_of_succ_lt_succ hq⟩ s h, mul_ofEquiv]
      ext z yv
      obtain ⟨z₀, z', rfl⟩ : ∃ (a : C.X c) (r : wordOf C.X w), z = (wordHeadEquiv C.X c w).symm (a, r) :=
        ⟨z.1, z.2, rfl⟩
      obtain ⟨y, v₀, v', rfl⟩ : ∃ (a : C.X s) (b : C.X c) (r : wordOf C.X w),
          yv = (wordHeadEquiv C.X s (c :: w)).symm (a, (wordHeadEquiv C.X c w).symm (b, r)) :=
        ⟨yv.1, yv.2.1, yv.2.2, rfl⟩
      show (1 : Matrix (wordOf C.X [c]) (wordOf C.X [c]) ℂ) ((wordOne C.X c).symm z₀) ((wordOne C.X c).symm v₀) *
          (Matrix.of fun z yv => if (wordHeadEquiv C.X s w yv).2 = z ∧
            (wordHeadEquiv C.X s w yv).1 = C.slotVal ⟨q, Nat.lt_of_succ_lt_succ hq⟩ h z then (1 : ℂ) else 0) z'
            ((wordHeadEquiv C.X s w).symm (y, v')) = _
      rw [one_wordOne]
      simp only [of_apply, Equiv.apply_symm_apply, Equiv.apply_eq_iff_eq, slotVal_head_succ, Prod.mk.injEq,
        ite_zero_mul_ite_zero, one_mul]
      exact ite_one_zero_congr ⟨fun ⟨h1, h2, h3⟩ => ⟨⟨h1.symm, h2⟩, h3⟩, fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1.symm, h2, h3⟩⟩

/-- **The slotwise product with the slot embedding of a code at a place as the first factor reads as COPY at the
place.** -/
theorem read_insertAt_wordMul (w : List σ) (p : Fin w.length) (s : σ) (h : w.get p = s) :
    C.read ([s] ++ w) w (F.idRight (F.insertAt w p s h) w ≫ F.wordMul w) =
      Matrix.of fun z yv => if (wordAppend C.X [s] w yv).2 = z ∧
        wordOne C.X s (wordAppend C.X [s] w yv).1 = C.slotVal p h z then 1 else 0 := by
  rw [C.read_comp, C.read_idRight, read_insertAt, C.read_wordMul]
  ext z yv
  rw [Matrix.mul_apply, ← (wordAppend C.X w w).symm.sum_comp, Fintype.sum_prod_type]
  simp only [submatrix_apply, id, Equiv.apply_symm_apply, copyProduct, wordKron, kroneckerMap_apply, graphMat,
    of_apply]
  rw [Finset.sum_eq_single z (fun b _ hb => Finset.sum_eq_zero fun b' _ => by simp [hb]) (by simp),
    Finset.sum_eq_single z (fun b _ hb => by simp [hb]) (by simp), one_wordOf_apply']
  simp only [and_self, ite_true, one_mul, ite_zero_mul_ite_zero, mul_one]
  exact ite_one_zero_congr ⟨fun ⟨h1, h2⟩ => ⟨h2.symm, h1⟩, fun ⟨h1, h2⟩ => ⟨h2, h1.symm⟩⟩

include C in
/-- **The slotwise product with the slot embedding of a code at a place as the first factor is the left
multiplication by the code at the place** (Theorem 13.16 and Lemma 13.19): the units at the other places pass the
second factor. -/
theorem insertAt_wordMul (w : List σ) (p : Fin w.length) (s : σ) (h : w.get p = s) :
    F.idRight (F.insertAt w p s h) w ≫ F.wordMul w = F.leftAt w p s h :=
  C.read_injective _ _ ((C.read_insertAt_wordMul w p s h).trans (by
    rw [show C.read ([s] ++ w) w (F.leftAt w p s h) = C.read (s :: w) w (F.leftAt w p s h) from rfl,
      read_leftAt]
    rfl))

end Coords

end FrobCodeFamily

end SymPlGH.Evaluation.Odd.Codes
