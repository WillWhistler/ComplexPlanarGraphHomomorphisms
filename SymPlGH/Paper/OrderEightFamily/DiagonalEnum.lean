module

public import SymPlGH.Paper.OrderEightFamily.DiagonalCheck

/-!
# The diagonal factor over a fixed core: the enumeration

`diagCheck` runs over the bit vectors `s` and `t` with `s 0 = t 0 = 0`; for each `δ = s + 2 t`
that passes the four tests it asks for group type (a test `gt` supplied with the core) or for a
recorded witness carrying `D K D` to the representative of an orbit. `diagCheck_sound` turns a
successful check into the statement: every such `D K D` of finite type is of group type or
equivalent to one of the recorded representatives.
-/

@[expose] public section

namespace SymPlGH.Paper.OrderEightFamily

open SymPlGH SymPlGH.Paper SymPlGH.Paper.OrderEight
open scoped ComplexConjugate

/-! ### Running over bit vectors -/

/-- `allVec k P` is `true` when `P v` holds for every bit vector `v` of length `k`. -/
def allVec : (k : ℕ) → ((Fin k → ZMod 2) → Bool) → Bool
  | 0, P => P Fin.elim0
  | k + 1, P => allVec k (fun v => P (Fin.cons 0 v)) && allVec k (fun v => P (Fin.cons 1 v))

theorem allVec_spec : ∀ (k : ℕ) (P : (Fin k → ZMod 2) → Bool), allVec k P = true → ∀ v, P v = true
  | 0, P, h, v => by
    have : v = Fin.elim0 := funext fun i => i.elim0
    subst this; exact h
  | k + 1, P, h, v => by
    simp only [allVec, Bool.and_eq_true] at h
    obtain ⟨h0, h1⟩ := h
    have hv : v = Fin.cons (v 0) (Fin.tail v) := (Fin.cons_self_tail v).symm
    have hb : v 0 = 0 ∨ v 0 = 1 := by
      generalize v 0 = b; revert b; decide
    rcases hb with hb | hb
    · rw [hv, hb]; exact allVec_spec k _ h0 _
    · rw [hv, hb]; exact allVec_spec k _ h1 _

theorem bits_of_zmod4 (a : ZMod 4) : ∃ s t : ZMod 2, a = lift s + 2 * lift t := by
  revert a; decide

/-! ### Witnesses -/

/-- A recorded witness: a diagonal `δ` (as a word), the word of the representative of its orbit,
a renumbering `p` of the colours, and whether complex conjugation is used. The representative is
`rep (x, y) = (M (p x, p y) / M (p 0, p 0)) ^ (±1)` for `M = D K D`. -/
structure Witness (n : ℕ) where
  delta : List (ZMod 4)
  word : List (ZMod 4)
  perm : List (Fin n)
  useConj : Bool

/-- The diagonal of a witness. -/
def Witness.δ {n : ℕ} (w : Witness n) (x : Fin n) : ZMod 4 := w.delta.getD x.val 0

/-- The renumbering of a witness. -/
def Witness.p {n : ℕ} [NeZero n] (w : Witness n) (x : Fin n) : Fin n := w.perm.getD x.val 0

/-- The sign of the exponents: `1`, or `-1` with conjugation. -/
def Witness.sign {n : ℕ} (w : Witness n) : ZMod 4 := if w.useConj then -1 else 1

/-- The witness is valid for the core exponents `Kx`. -/
def Witness.Valid {n : ℕ} [NeZero n] (Kx : Fin n → Fin n → ZMod 4) (w : Witness n) : Prop :=
  Function.Injective w.p ∧ ∀ x y, wordExponent n w.word x y =
    w.sign * (dkdExponent Kx w.δ (w.p x) (w.p y) - dkdExponent Kx w.δ (w.p 0) (w.p 0))

instance {n : ℕ} [NeZero n] (Kx : Fin n → Fin n → ZMod 4) (w : Witness n) :
    Decidable (w.Valid Kx) := by unfold Witness.Valid; infer_instance

theorem isFourthRoot_cpow (k : ZMod 4) : IsFourthRoot (cpow k) := by
  fin_cases k <;> simp [IsFourthRoot, cpow, ZMod.val, pow_succ]

theorem Witness.equivalentHere {n : ℕ} [NeZero n] {Kx : Fin n → Fin n → ZMod 4} {w : Witness n}
    (hw : w.Valid Kx) : EquivalentHere (wordMatrix n w.word) (ofExponents (dkdExponent Kx w.δ)) := by
  obtain ⟨hinj, hex⟩ := hw
  have hbij : Function.Bijective w.p := Finite.injective_iff_bijective.mp hinj
  set B := dkdExponent Kx w.δ (w.p 0) (w.p 0)
  refine ⟨Equiv.ofBijective _ hbij, cpow (-(w.sign * B)), w.useConj, ?_, fun x y => ?_⟩
  · exact isFourthRoot_cpow _
  · simp only [wordMatrix, ofExponents, Equiv.ofBijective_apply, twist, hex]
    cases hc : w.useConj
    · simp only [Witness.sign, hc, Bool.false_eq_true, ↓reduceIte, ← cpow_add]
      congr 1; ring
    · simp only [Witness.sign, hc, ↓reduceIte, conj_cpow, ← cpow_add]
      congr 1; ring

/-! ### The check -/

/-- The diagonal from two bit vectors. -/
def deltaOf {n : ℕ} (s t : Fin n → ZMod 2) (x : Fin n) : ZMod 4 := lift (s x) + 2 * lift (t x)

/-- The verdict on one diagonal: group type by `gt`, or a valid recorded witness. -/
def verdict {n : ℕ} [NeZero n] (Kx : Fin n → Fin n → ZMod 4) (g : Bool)
    (W : List (Witness n)) (δ : Fin n → ZMod 4) : Bool :=
  g || W.any fun w => decide (w.delta = List.ofFn δ) && decide (w.Valid Kx)

/-- **The check over a core.** -/
def diagCheck {n : ℕ} [NeZero n] (Kx : Fin n → Fin n → ZMod 4) (gt : (Fin n → ZMod 2) → (Fin n → ZMod 2) → Bool)
    (W : List (Witness n)) : Bool :=
  allVec n fun s => decide (s 0 ≠ 0) || !passSigma Kx (fun x => 2 * lift (s x)) ||
    allVec n fun t => decide (t 0 ≠ 0) || !passDelta Kx (deltaOf s t) || verdict Kx (gt s t) W (deltaOf s t)

theorem lift_zero : lift 0 = 0 := rfl

theorem witness_delta_eq {n : ℕ} {w : Witness n} {δ : Fin n → ZMod 4} (h : w.delta = List.ofFn δ) :
    w.δ = δ := by
  funext x
  simp [Witness.δ, h]

/-- **Soundness of the check.** -/
theorem diagCheck_sound {n : ℕ} [NeZero n] {Kx : Fin n → Fin n → ZMod 4}
    {gt : (Fin n → ZMod 2) → (Fin n → ZMod 2) → Bool} {W : List (Witness n)} (hc : diagCheck Kx gt W = true)
    (hgt : ∀ s t, gt s t = true → IsOfGroupType (ofExponents (dkdExponent Kx (deltaOf s t))))
    (δ : Fin n → ZMod 4) (h0 : δ 0 = 0) (hM : FiniteType (ofExponents (dkdExponent Kx δ))) :
    IsOfGroupType (ofExponents (dkdExponent Kx δ)) ∨
      ∃ w ∈ W, EquivalentHere (ofExponents (dkdExponent Kx δ)) (wordMatrix n w.word) := by
  choose s t hst using fun x => bits_of_zmod4 (δ x)
  have hδ : δ = deltaOf s t := funext hst
  have hs0 : s 0 = 0 ∧ t 0 = 0 := by
    have := hst 0; rw [h0] at this
    revert this; generalize s 0 = a; generalize t 0 = b; revert a b; decide
  rw [hδ] at hM ⊢
  obtain ⟨hσ, hd⟩ := pass_of_finiteType Kx s t hM
  have h1 := allVec_spec n _ hc s
  simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_eq_eq_not, Bool.not_true] at h1
  rcases h1 with (h1 | h1) | h1
  · exact absurd hs0.1 h1
  · rw [hσ] at h1; exact absurd h1 (by decide)
  have h2 := allVec_spec n _ h1 t
  simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_eq_eq_not, Bool.not_true] at h2
  rcases h2 with (h2 | h2) | h2
  · exact absurd hs0.2 h2
  · have hd' : passDelta Kx (deltaOf s t) = true := hd
    rw [hd'] at h2; exact absurd h2 (by decide)
  simp only [verdict, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h2
  rcases h2 with hg | ⟨w, hwW, hwd, hwv⟩
  · exact Or.inl (hgt _ _ hg)
  · refine Or.inr ⟨w, hwW, ?_⟩
    have := Witness.equivalentHere (Kx := Kx) (w := w) hwv
    rw [witness_delta_eq hwd] at this
    exact this.symm

end SymPlGH.Paper.OrderEightFamily
