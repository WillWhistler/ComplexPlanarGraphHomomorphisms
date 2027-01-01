module

public import SymPlGH.Evaluation.Odd.Record.ElemFactsR
public import SymPlGH.Evaluation.Odd.Record.HeightRenew

/-!
# The levels of the words of a representation

Theorem 15.20 and Lemma 15.24.

The bounds of the comb over a representation `ρ` are read at the level `ρ.level U = |ρ.wm.w U| + |U|` of a word `U`
(`PhaseComp.ElemRep.level`): additive along joins, at least the length of the word and of its word under the word
map, at most twice the length of its word under a word map sending pieces to nonempty words, growing along the
prefixes. For this the estimates of the entries of the tables at keys on columns are read at the length of the word,
the budgets lowered from the level by a factor `8` (`Height.FamBounded.of_le_two_mul`,
`Height.OpBounded.of_le_two_mul`, `Height.keyEntries_mkey_of_le`, `Height.keyEntries_hatKey_of_le`); operators of the
cubic budget stay so at higher levels (`Height.OpBounded.of_level_le`); and keys of a level are keys of every higher
level when the numerator bound of the leaves covers the denominator bound times the denominator of the structure
constants (`Height.KeyBounded.of_level_le`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH SymPlGH.Statement
open RecordDatum VerificationData JoinCore JoinProg
open scoped BigOperators

namespace Height

variable {L : ExactFieldPresentation} {R : RecordDatum L}

/-- **A key of a level is a key of every higher level**, when the numerator bound `B₀` of the leaves covers
`D₀ · sDen`: one more level multiplies the denominator by `D₀ sDen` and the numerator by `B₀ T dim² sNum`. -/
theorem KeyBounded.of_level_le {D₀ B₀ T ℓ ℓ' : ℕ} {m n : Type} {X : Matrix m n L.K}
    (h : KeyBounded D₀ B₀ T ℓ X) (hD₀ : 0 < D₀) (hl : 1 ≤ ℓ) (hll : ℓ ≤ ℓ') (hT : 1 ≤ T)
    (hB : D₀ * sDen (recPres L) ≤ B₀) : KeyBounded D₀ B₀ T ℓ' X := by
  induction ℓ', hll using Nat.le_induction with
  | base => exact h
  | succ ℓ' hℓ' ih =>
    have hX0 : 1 ≤ T * ((recPres L).dimension * (recPres L).dimension) * sNum (recPres L) :=
      Nat.mul_pos (Nat.mul_pos hT (Nat.mul_pos (recPres L).dimension_pos (recPres L).dimension_pos))
        (commonNumeratorBound_pos _)
    obtain ⟨j, rfl⟩ : ∃ j, ℓ' = j + 1 := ⟨ℓ' - 1, by omega⟩
    refine (ih.scale (D₀ * sDen (recPres L)) (Nat.mul_pos hD₀ (sDen_pos _))).of_eq_le ?_ ?_
    · simp only [keyDen, Nat.add_sub_cancel, show j + 1 + 1 - 1 = j + 1 by omega]
      ring
    · simp only [keyNum, Nat.add_sub_cancel, show j + 1 + 1 - 1 = j + 1 by omega]
      calc B₀ ^ (j + 1) * (T * ((recPres L).dimension * (recPres L).dimension) * sNum (recPres L)) ^ j *
            (D₀ * sDen (recPres L))
          ≤ B₀ ^ (j + 1) * (T * ((recPres L).dimension * (recPres L).dimension) * sNum (recPres L)) ^ j *
              (B₀ * (T * ((recPres L).dimension * (recPres L).dimension) * sNum (recPres L))) :=
            Nat.mul_le_mul_left _ (hB.trans (Nat.le_mul_of_pos_right _ hX0))
        _ = B₀ ^ (j + 1 + 1) * (T * ((recPres L).dimension * (recPres L).dimension) * sNum (recPres L)) ^ (j + 1) :=
            by ring

/-- **An operator of the cubic budget at a level is one at every higher level.** -/
theorem OpBounded.of_level_le {Ko ℓ ℓ' : ℕ} {m n : Type} {X : Matrix m n L.K} (h : OpBounded Ko ℓ X)
    (hl : ℓ ≤ ℓ') : OpBounded Ko ℓ' X := by
  obtain ⟨D, B, hX, hD, hB⟩ := h
  have hle : 2 ^ (Ko * (ℓ + 1) ^ 3) ≤ 2 ^ (Ko * (ℓ' + 1) ^ 3) :=
    Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.succ_le_succ hl) 3))
  exact ⟨D, B, hX, hD.trans hle, hB.trans hle⟩

/-- **A family bounded at a level is bounded at every level of at least half of it** for eight times the budget. -/
theorem FamBounded.of_le_two_mul {Kf ℓ ℓ' : ℕ} {m k : Type} {n : ℕ} {f : Fin n → Matrix m k L.K}
    (h : FamBounded Kf ℓ f) (hl : ℓ ≤ 2 * ℓ') : FamBounded (8 * Kf) ℓ' f := by
  obtain ⟨D, B, hm, hD0, hD, hB⟩ := h
  have hle : 2 ^ (Kf * ℓ ^ 3) ≤ 2 ^ (8 * Kf * ℓ' ^ 3) := Nat.pow_le_pow_right (by norm_num) (by
    calc Kf * ℓ ^ 3 ≤ Kf * (2 * ℓ') ^ 3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hl 3)
      _ = 8 * Kf * ℓ' ^ 3 := by ring)
  exact ⟨D, B, hm, hD0, hD.trans hle, hB.trans hle⟩

/-- **An operator of the cubic budget at a level is one at every level of at least half of it** for eight times the
budget. -/
theorem OpBounded.of_le_two_mul {Ko ℓ ℓ' : ℕ} {m n : Type} {X : Matrix m n L.K} (h : OpBounded Ko ℓ X)
    (hl : ℓ ≤ 2 * ℓ') : OpBounded (8 * Ko) ℓ' X := by
  obtain ⟨D, B, hX, hD, hB⟩ := h
  have hle : 2 ^ (Ko * (ℓ + 1) ^ 3) ≤ 2 ^ (8 * Ko * (ℓ' + 1) ^ 3) := Nat.pow_le_pow_right (by norm_num) (by
    calc Ko * (ℓ + 1) ^ 3 ≤ Ko * (2 * (ℓ' + 1)) ^ 3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 3)
      _ = 8 * Ko * (ℓ' + 1) ^ 3 := by ring)
  exact ⟨D, B, hX, hD.trans hle, hB.trans hle⟩

/-- **The key of a bounded matrix on a bounded family of a word of between half the level and the level letters has
entries of size `O((ℓ + 1)³)`**: the estimate at the length of the word (`keyEntries_mkey`), the budgets lowered to
it. -/
theorem keyEntries_mkey_of_le {dmax Kf Ko ℓ : ℕ} (hdmax : ∀ a, R.letterDim a ≤ dmax) {w : List (Fin R.letters)}
    (hw : w.length ≤ ℓ) (hw2 : ℓ ≤ 2 * w.length) {n : ℕ}
    (f : Fin n → Matrix (R.Reg × WordIdx R.letterDim w) (R.Reg × Unit) L.K) (hf : FamBounded Kf ℓ f)
    {X : Matrix (R.Reg × WordIdx R.letterDim w) (R.Reg × WordIdx R.letterDim w) L.K} (hX : OpBounded Ko ℓ X) :
    KeyEntries (entryConst L R dmax (8 * Kf) (8 * Ko) * (ℓ + 1) ^ 3) f (mkey R X) :=
  (keyEntries_mkey hdmax rfl f (hf.of_le_two_mul hw2) (hX.of_le_two_mul hw2)).mono
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.succ_le_succ hw) 3))

/-- **The hatted key of a bounded matrix on a bounded right-linear family of a word of between half the level and the
level letters has entries of size `O((ℓ + 1)³)`**: the estimate at the length of the word (`keyEntries_hatKey`), the
budgets lowered to it. -/
theorem keyEntries_hatKey_of_le (laws : R.Laws) {dmax Kf Ko ℓ : ℕ} (hdmax : ∀ a, R.letterDim a ≤ dmax)
    {w : List (Fin R.letters)} (hw : w.length ≤ ℓ) (hw2 : ℓ ≤ 2 * w.length) {n : ℕ}
    (f : Fin n → Matrix (R.Reg × WordIdx R.letterDim w) (R.Reg × Unit) L.K) (hfr : ∀ i, R.RightLinVec laws (f i))
    (hf : FamBounded Kf ℓ f) {X : Matrix (R.Reg × WordIdx R.letterDim w) (R.Reg × WordIdx R.letterDim w) L.K}
    (hX : OpBounded Ko ℓ X) : KeyEntries (hatConst L R dmax (8 * Kf) (8 * Ko) * (ℓ + 1) ^ 3) f (hatKey R laws w X) :=
  (keyEntries_hatKey laws hdmax rfl f hfr (hf.of_le_two_mul hw2) (hX.of_le_two_mul hw2)).mono
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.succ_le_succ hw) 3))

end Height

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

namespace PhaseComp

variable {V : VerShared R laws} {A : PhaseAction V}

namespace ElemRep

/-- **The level of a word under a representation**: the length of its word under the word map plus its length. -/
def level (ρ : ElemRep A) (U : List (Fin V.pieces)) : ℕ := (ρ.wm.w U).length + U.length

variable {ρ : ElemRep A}

/-- The level of a concatenation is the sum of the levels. -/
theorem level_append (U W : List (Fin V.pieces)) : ρ.level (U ++ W) = ρ.level U + ρ.level W := by
  simp only [level, ρ.wm.w_append, List.length_append]
  ring

/-- The level of a word is at least its length. -/
theorem length_le_level (U : List (Fin V.pieces)) : U.length ≤ ρ.level U := Nat.le_add_left _ _

/-- The level of a word is at least the length of its image word. -/
theorem length_wm_le_level (U : List (Fin V.pieces)) : (ρ.wm.w U).length ≤ ρ.level U := Nat.le_add_right _ _

/-- **The level of a word is at most twice the length of its word** when the word map sends every piece to a nonempty
word. -/
theorem level_le_two_mul (hwm : ∀ b : Fin V.pieces, 1 ≤ (ρ.wm.w [b]).length) :
    ∀ U : List (Fin V.pieces), ρ.level U ≤ 2 * (ρ.wm.w U).length
  | [] => by simp only [level, List.length_nil, add_zero]; omega
  | b :: U => by
    have h := level_le_two_mul hwm U
    have hb := hwm b
    have e : ρ.level (b :: U) = ρ.level [b] + ρ.level U := level_append [b] U
    have e' : (ρ.wm.w (b :: U)).length = (ρ.wm.w [b]).length + (ρ.wm.w U).length := by
      rw [show b :: U = [b] ++ U from rfl, ρ.wm.w_append, List.length_append]
    have hb' : ρ.level [b] = (ρ.wm.w [b]).length + 1 := by simp [level]
    omega

/-- Every one-letter word has level at least `1`. -/
theorem one_le_level_single (b : Fin V.pieces) : 1 ≤ ρ.level [b] := by
  simp only [level, List.length_singleton]
  omega

open CombExt (pfx) in
/-- **The levels of the prefixes grow.** -/
theorem level_pfx_le (a : ℕ → Fin V.pieces) {j k : ℕ} (h : j ≤ k) : ρ.level (pfx a j) ≤ ρ.level (pfx a k) := by
  induction k, h using Nat.le_induction with
  | base => exact le_rfl
  | succ k _ ih =>
    show _ ≤ ρ.level (pfx a k ++ [a k])
    rw [level_append]
    omega

end ElemRep

end PhaseComp

end SymPlGH.Evaluation.Odd.Record
