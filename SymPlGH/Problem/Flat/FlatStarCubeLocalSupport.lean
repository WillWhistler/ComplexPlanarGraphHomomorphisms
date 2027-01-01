module

public import SymPlGH.Problem.Flat.FlatStarCube
public import SymPlGH.Problem.CharacterRowSpan

/-!
# Internal stars of a flat cube side

The span of a cube side is a translate of the span of each
corresponding fixed-colour slice. These equalities keep internal
star outputs on their own side.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open scoped BigOperators Classical ComplexConjugate Matrix

variable {q : ℕ} {G : Type*} [AddCommGroup G] [Finite G]
variable {H : Matrix (Fin q) (Fin q) ℂ}

/-- The universal star is a normalized character pairing. -/
theorem universalStar_eq_characterPairing (H : Matrix (Fin q) (Fin q) ℂ)
    (row : Fin q → G) (column : Fin q → AddChar G ℂ)
    (entry : ∀ i j, H i j = column j (row i)) (a b c : Fin q) :
    universalStar H a b c =
      (q : ℂ)⁻¹ * CharacterRows.pairing H c (CharacterRows.values column (2 • row b - row a)) := by
  simp only [universalStar, CharacterRows.pairing, LinearMap.coe_mk, AddHom.coe_mk, CharacterRows.values]
  first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | congr 1
  refine Finset.sum_congr rfl (fun j _ => ?_)
  simp only [entry, sub_eq_add_neg, AddChar.map_add_eq_mul, AddChar.map_nsmul_eq_pow,
    AddChar.map_neg_eq_conj, Complex.star_def]
  rw [mul_comm (conj (column j (row a)))]

namespace FlatStarCube

/-- Swapping the outer colours of the star swaps the outer sides. -/
def swapOuter (Q : FlatStarCube H) : FlatStarCube H where
  first := Q.last
  middle := Q.middle
  last := Q.first
  middleCard := Q.middleCard.trans Q.lastCard.symm
  lastCard := Q.lastCard.symm
  nontrivial := Q.lastCard.symm ▸ Q.nontrivial
  flat a aIn b bIn c cIn := by
    rw [universalStar_swap_outer H a b c, Q.lastCard]
    exact Q.flat c cIn b bIn a aIn

variable (Q : FlatStarCube H) (row : Fin q → G) (column : Fin q → AddChar G ℂ)
variable (entry : ∀ i j, H i j = column j (row i))
variable (hadamard : H.IsHadamard) (period : ℕ) (odd : Odd period)
variable (torsion : ∀ i j, H i j ^ period = 1)
include row column entry hadamard period odd torsion

open SymPlGH.TwoSorted.CharacterRows in
/-- At each fixed first colour, the shifted squared rows on the
middle side span exactly the rows on the last side. -/
theorem span_doubledMiddle_eq_last (a : Fin q) (aIn : a ∈ Q.first) :
    span column (fun i : {i // i ∈ Q.middle} => -row a + 2 • row i.val) =
      span column (fun i : {i // i ∈ Q.last} => row i.val) := by
  let H₂ : Matrix (Fin q) (Fin q) ℂ := Matrix.of fun i j => H i j ^ 2
  have square : H₂.IsHadamard := hadamard_entrywisePower_of_coprime H hadamard a.isLt.pos
    period 2 odd.pos (Nat.coprime_two_left.mpr odd) torsion
  have powerRead (i : Fin q) : H₂ i = values column (2 • row i) := by
    funext j
    simpa only [H₂, Matrix.of_apply, values, AddChar.map_nsmul_eq_pow] using congrArg (· ^ 2) (entry i j)
  apply shifted_span_eq_of_support column (fun i => 2 • row i) row H₂ H square hadamard
    a.isLt.pos powerRead (fun i => funext (entry i)) Q.middle Q.last
    (Q.middleCard.trans Q.lastCard.symm) (-row a)
  intro b bIn c cOut
  have zero : universalStar H a b c = 0 := by
    by_contra live
    exact cOut (Q.last_supported hadamard period odd.pos torsion aIn bIn live)
  rw [universalStar_eq_characterPairing H row column entry] at zero
  have qLive : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr a.isLt.pos.ne'
  have supported := (mul_eq_zero.mp zero).resolve_left (inv_ne_zero qLive)
  have translation : -row a + 2 • row b = 2 • row b - row a := by abel
  simpa only [translation] using supported

open SymPlGH.TwoSorted.CharacterRows in
private theorem span_negFirst_eq_last (b : Fin q) (bIn : b ∈ Q.middle) :
    span column (fun i : {i // i ∈ Q.first} => 2 • row b + -row i.val) =
      span column (fun i : {i // i ∈ Q.last} => row i.val) := by
  let Hneg := Hᴴᵀ
  have negative : Hneg.IsHadamard := hadamard.conjTranspose.transpose
  have negRead (i : Fin q) : Hneg i = values column (-row i) := by
    funext j
    simp only [Hneg, Matrix.transpose_apply, Matrix.conjTranspose_apply, values, entry, Complex.star_def,
      AddChar.map_neg_eq_conj]
  apply shifted_span_eq_of_support column (fun i => -row i) row Hneg H negative hadamard
    b.isLt.pos negRead (fun i => funext (entry i)) Q.first Q.last Q.lastCard.symm (2 • row b)
  intro a aIn c cOut
  have zero : universalStar H a b c = 0 := by
    by_contra live
    exact cOut (Q.last_supported hadamard period odd.pos torsion aIn bIn live)
  rw [universalStar_eq_characterPairing H row column entry] at zero
  have qLive : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr b.isLt.pos.ne'
  simpa only [sub_eq_add_neg] using (mul_eq_zero.mp zero).resolve_left (inv_ne_zero qLive)

open SymPlGH.TwoSorted.CharacterRows in
/-- The first side contains every output of a star on two of its colours. -/
theorem first_closed_under_stars {a b c : Fin q} (aIn : a ∈ Q.first) (bIn : b ∈ Q.first)
    (live : universalStar H a b c ≠ 0) : c ∈ Q.first := by
  obtain ⟨z, zIn⟩ := Q.last_nonempty
  let double (i : {i // i ∈ Q.middle}) := 2 • row i.val
  let first (i : {i // i ∈ Q.first}) := row i.val
  let last (i : {i // i ∈ Q.last}) := row i.val
  have moveFirst (i : Fin q) (iIn : i ∈ Q.first) (x : G) :
      values column (-row i + x) ∈ span column last ↔ values column x ∈ span column double := by
    unfold last
    rw [← Q.span_doubledMiddle_eq_last row column entry hadamard period odd torsion i iIn]
    exact shifted_mem_span_iff column double (-row i) x
  have moveLast (i : Fin q) (iIn : i ∈ Q.last) (x : G) :
      values column (-row i + x) ∈ span column first ↔ values column x ∈ span column double := by
    have same := Q.swapOuter.span_doubledMiddle_eq_last row column entry hadamard period odd torsion i iIn
    change span column (fun j : {j // j ∈ Q.middle} => -row i + double j) = span column first at same
    rw [← same]
    exact shifted_mem_span_iff column double (-row i) x
  have seed : values column (row b) ∈ span column first := values_mem_span column first ⟨b, bIn⟩
  let x := row z + row b
  have h₁ : values column x ∈ span column double :=
    (moveLast z zIn x).mp (by simpa only [x, neg_add_cancel_left] using seed)
  have h₂ := (moveFirst a aIn x).mpr h₁
  let y := row b + (-row a + x)
  have h₃ : values column y ∈ span column double :=
    (moveFirst b bIn y).mp (by simpa only [y, neg_add_cancel_left] using h₂)
  have h₄ := (moveLast z zIn y).mpr h₃
  have argument : -row z + y = 2 • row b - row a := by dsimp only [x, y]; abel
  rw [argument] at h₄
  by_contra outside
  have zero := pairing_eq_zero_of_mem_span column row H hadamard (fun i => funext (entry i)) Q.first h₄ c outside
  apply live
  rw [universalStar_eq_characterPairing H row column entry, zero, mul_zero]

/-- The last side is likewise closed under its internal stars. -/
theorem last_closed_under_stars {a b c : Fin q} (aIn : a ∈ Q.last) (bIn : b ∈ Q.last)
    (live : universalStar H a b c ≠ 0) : c ∈ Q.last :=
  Q.swapOuter.first_closed_under_stars row column entry hadamard period odd torsion aIn bIn live

open SymPlGH.TwoSorted.CharacterRows in
/-- The middle side is closed. Its doubled row span detects support
because a coprime entrywise square preserves every zero star entry. -/
theorem middle_closed_under_stars {a b c : Fin q} (aIn : a ∈ Q.middle) (bIn : b ∈ Q.middle)
    (live : universalStar H a b c ≠ 0) : c ∈ Q.middle := by
  obtain ⟨z, zIn⟩ := Q.first_nonempty
  let double (i : {i // i ∈ Q.middle}) := 2 • row i.val
  let negative (i : {i // i ∈ Q.first}) := -row i.val
  let last (i : {i // i ∈ Q.last}) := row i.val
  have moveFirst (x : G) : values column (-row z + x) ∈ span column last ↔
      values column x ∈ span column double := by
    unfold last
    rw [← Q.span_doubledMiddle_eq_last row column entry hadamard period odd torsion z zIn]
    exact shifted_mem_span_iff column double (-row z) x
  have moveMiddle (i : Fin q) (iIn : i ∈ Q.middle) (x : G) :
      values column (2 • row i + x) ∈ span column last ↔ values column x ∈ span column negative := by
    unfold last
    rw [← Q.span_negFirst_eq_last row column entry hadamard period odd torsion i iIn]
    exact shifted_mem_span_iff column negative (2 • row i) x
  have seed : values column (2 • row b) ∈ span column double := values_mem_span column double ⟨b, bIn⟩
  have h₁ := moveFirst (2 • row b) |>.mpr seed
  let x := -(2 • row a) + (-row z + 2 • row b)
  have h₂ : values column x ∈ span column negative :=
    (moveMiddle a aIn x).mp (by simpa only [x, add_neg_cancel_left] using h₁)
  have h₃ := (moveMiddle b bIn x).mpr h₂
  let y := row z + (2 • row b + x)
  have h₄ : values column y ∈ span column double :=
    (moveFirst y).mp (by simpa only [y, neg_add_cancel_left] using h₃)
  have argument : y = 2 • (2 • row b) - 2 • row a := by dsimp only [x, y]; abel
  rw [argument] at h₄
  let H₂ : Matrix (Fin q) (Fin q) ℂ := Matrix.of fun i j => H i j ^ 2
  have square : H₂.IsHadamard := hadamard_entrywisePower_of_coprime H hadamard a.isLt.pos
    period 2 odd.pos (Nat.coprime_two_left.mpr odd) torsion
  have powerRead (i j : Fin q) : H₂ i j = column j (2 • row i) := by
    simpa only [H₂, Matrix.of_apply, AddChar.map_nsmul_eq_pow] using congrArg (· ^ 2) (entry i j)
  by_contra outside
  have zero := pairing_eq_zero_of_mem_span column (fun i => 2 • row i) H₂ square
    (fun i => funext (powerRead i)) Q.middle h₄ c outside
  have squareStar : universalStar H₂ a b c = 0 := by
    rw [universalStar_eq_characterPairing H₂ (fun i => 2 • row i) column powerRead, zero, mul_zero]
  exact live ((universalStar_entrywisePower_eq_zero_iff H period 2 odd.pos
    (Nat.coprime_two_left.mpr odd) torsion a b c).mp squareStar)

end FlatStarCube

end SymPlGH.TwoSorted
