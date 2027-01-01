module

public import SymPlGH.Paper.Section14SmallestGadgetTable
public import SymPlGH.Paper.Section14ExamplesFormal
public import SymPlGH.Problem.Native.NativeIndividualCodeInclusion
public import SymPlGH.Core.SplitExpectationCodeAtoms

/-!
# The algebra of a side of the smallest instance is `span{I, X²}`

For the smallest instance `C = (i^{xy})` on `ℤ/4` with the weight `i^{x²}` (Section 14, the paragraph
"The algebras of the sides"): with `E₀ = (I + X²)/2` and `E₁ = (I - X²)/2`, the channel
`Y ↦ E₀ Y E₀ + E₁ Y E₁` is the composite `Φ^* Φ` of the channel of the weight of Step 5 and its
adjoint, and it is a realisable expectation: the series of the two native gadgets of
`Section14SmallestGadgetTable` has the table `4096 (E₀ ⊗ E₀ + E₁ ⊗ E₁)` on the colour wire
(`expectation_mem`). The range of the least expectation lies in its range, the matrices commuting
with `X²`; through the atoms of the code this puts `X²` in the algebra of the side, and with the
inclusion of Lemma 13.7 (`smallest_sideAlgebra_le`),
`C.codeAtoms.code = span{I, X²}` on either shore (`smallest_sideAlgebra_eq`).

The colour wire of a native uniform code model of a shore consists of exactly the colours of that
shore (`onShore_of_model`): a colour of the other shore would give a zero row of the expectation.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Examples14

open SymPlGH.TwoSorted SymPlGH.Paper.EvenWeights SymPlGH.Paper.OrderEight SymPlGH
open SymPlGH.TwoSorted.MarkedRectangularOperator (neutralChannelWord)
open scoped Matrix

local notation "entries" => SymPlGH.ChannelProjection.entries

variable {I : Type} [Fintype I] [DecidableEq I]

/-! ### The colours of the wire -/

/-- **The wire of a native uniform code model consists of colours of its shore**: a colour of the
other shore would give a zero row of the expectation, against `E(I) = I`. -/
theorem onShore_of_model {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} {side : Bool}
    {colour : I ↪ Fin l ⊕ Fin r} {embed : P.field.K →+* ℂ} (C : NativeUniformCodeModel R side colour embed)
    (i : I) : shoreSide (colour i) = side := by
  by_contra off
  obtain ⟨⟨G, s, hs, read⟩, -, identity, -, -⟩ := C.member.1
  have row (q : I × I) : C.expectation (i, i) q = 0 := by
    have e := congrFun (congrFun read (i, i)) q
    simp only [Matrix.map_apply, Matrix.submatrix_apply, Matrix.smul_apply, smul_eq_mul] at e
    have zero : G.table (physicalChannelNumbering colour (i, i)) (physicalChannelNumbering colour q) = 0 :=
      G.table_eq_zero_of_wrong_output _ _ (fun fits => off (fits 0))
    rw [zero, map_zero] at e
    exact (mul_eq_zero.mp e.symm).resolve_left ((map_ne_zero embed).mpr hs)
  have h := congrFun identity (i, i)
  simp only [Matrix.mulVec, dotProduct, row, zero_mul, Finset.sum_const_zero] at h
  exact zero_ne_one (h.trans (Matrix.one_apply_eq (α := ℂ) i))

/-- The colour of a shore as a number in `ℤ/4`. -/
def shoreCoord : Fin 4 ⊕ Fin 4 → ZMod 4 := Sum.elim (fun x => x) (fun x => x)

theorem sideColour_shoreCoord {side : Bool} {x : Fin 4 ⊕ Fin 4} (h : shoreSide x = side) :
    sideColour side (shoreCoord x) = x := by
  cases side <;> rcases x with x | x
  · rfl
  · exact absurd h (by simp [shoreSide])
  · exact absurd h (by simp [shoreSide])
  · rfl

theorem shoreCoord_sideColour (side : Bool) (x : ZMod 4) : shoreCoord (sideColour side x) = x := by
  cases side <;> rfl

theorem sideColour_injective (side : Bool) : Function.Injective (sideColour side) := by
  intro x y h
  rw [← shoreCoord_sideColour side x, h, shoreCoord_sideColour]

/-- A colour wire made of all the colours of one shore and of no other colour. -/
structure ShoreWire (colour : I ↪ Fin 4 ⊕ Fin 4) (side : Bool) : Prop where
  onShore : ∀ i, shoreSide (colour i) = side
  complete : ∀ x, shoreSide x = side → x ∈ Set.range colour

variable {colour : I ↪ Fin 4 ⊕ Fin 4} {side : Bool}

/-- The number of a colour of the wire. -/
def wireCoord (colour : I ↪ Fin 4 ⊕ Fin 4) (i : I) : ZMod 4 := shoreCoord (colour i)

local notation "wc" => wireCoord colour

theorem colour_eq (W : ShoreWire colour side) (i : I) : colour i = sideColour side (wc i) :=
  (sideColour_shoreCoord (W.onShore i)).symm

theorem wireCoord_injective (W : ShoreWire colour side) : Function.Injective (wireCoord colour) := by
  intro i j h
  apply colour.injective
  rw [colour_eq W i, colour_eq W j, h]

theorem wireCoord_bijective (W : ShoreWire colour side) : Function.Bijective (wireCoord colour) := by
  refine ⟨wireCoord_injective W, fun x => ?_⟩
  obtain ⟨i, hi⟩ := W.complete (sideColour side x) (shoreSide_sideColour side x)
  exact ⟨i, by rw [wireCoord, hi, shoreCoord_sideColour]⟩

theorem wireCoord_eq_iff (W : ShoreWire colour side) (i j : I) : wc i = wc j ↔ i = j :=
  (wireCoord_injective W).eq_iff

/-- The colours of the wire numbered by `ℤ/4`. -/
def wireEquiv (W : ShoreWire colour side) : I ≃ ZMod 4 := Equiv.ofBijective _ (wireCoord_bijective W)

theorem sum_wire (W : ShoreWire colour side) (f : ZMod 4 → ℂ) : ∑ i, f (wc i) = ∑ x, f x :=
  Equiv.sum_comp (wireEquiv W) f

theorem sum_pair (W : ShoreWire colour side) (f : ZMod 4 → ZMod 4 → ℂ) :
    ∑ q : I × I, f (wc q.1) (wc q.2) = ∑ e, ∑ e', f e e' := by
  rw [Fintype.sum_prod_type]
  calc ∑ i, ∑ j, f (wc i) (wc j) = ∑ i, ∑ x, f (wc i) x :=
        Finset.sum_congr rfl fun i _ => sum_wire W (f (wc i))
    _ = _ := sum_wire W (fun e => ∑ x, f e x)

theorem shiftColour_sideColour (x : ZMod 4) : shiftColour (sideColour side x) = sideColour side (x + 2) := by
  cases side <;> rfl

/-- The translation `X²` of the wire in the numbers of its colours. -/
theorem wireTranslationTwo_apply (W : ShoreWire colour side) (i j : I) :
    wireTranslationTwo colour i j = if wc j = wc i + 2 then 1 else 0 := by
  unfold wireTranslationTwo
  rw [Matrix.of_apply, colour_eq W i, colour_eq W j]
  simp only [shiftColour_sideColour, (sideColour_injective side).eq_iff]

/-! ### The projections `E₀`, `E₁` and the expectation -/

/-- Twice the entries of `E₀ = (I + X²)/2` (`g = 0`) and `E₁ = (I - X²)/2` (`g = 1`) in the numbers. -/
def eVal (g : Fin 2) (a c : ZMod 4) : ℤ :=
  (if a = c then 1 else 0) + (if g = 0 then 1 else -1) * (if c = a + 2 then 1 else 0)

/-- Twice the entries of the expectation `E₀ ⊗ E₀ + E₁ ⊗ E₁`: `[a = c, b = d] + [c = a + 2, d = b + 2]`. -/
def pInd (a b c d : ZMod 4) : ℕ :=
  (if a = c ∧ b = d then 1 else 0) + (if c = a + 2 ∧ d = b + 2 then 1 else 0)

theorem eVal_mul : ∀ (g h : Fin 2) (a b : ZMod 4),
    ∑ e : ZMod 4, eVal g a e * eVal h e b = if g = h then 2 * eVal g a b else 0 := by decide

theorem eVal_sum : ∀ a b : ZMod 4, eVal 0 a b + eVal 1 a b = 2 * (if a = b then 1 else 0) := by decide

theorem eVal_sub : ∀ a b : ZMod 4, eVal 0 a b - eVal 1 a b = 2 * (if b = a + 2 then 1 else 0) := by decide

theorem eVal_symm : ∀ (g : Fin 2) (a b : ZMod 4), eVal g a b = eVal g b a := by decide

theorem eVal_pInd : ∀ a b c d : ZMod 4,
    eVal 0 a c * eVal 0 b d + eVal 1 a c * eVal 1 b d = 2 * (pInd a b c d : ℤ) := by decide

theorem pInd_mul : ∀ a b c d : ZMod 4,
    ∑ e : ZMod 4, ∑ f : ZMod 4, pInd a b e f * pInd e f c d = 2 * pInd a b c d := by decide

theorem pInd_symm : ∀ a b c d : ZMod 4, pInd a b c d = pInd c d a b := by decide

theorem pInd_identity : ∀ a b : ZMod 4,
    ∑ c : ZMod 4, ∑ d : ZMod 4, pInd a b c d * (if c = d then 1 else 0) = 2 * (if a = b then 1 else 0) := by
  decide

theorem pInd_uniform : ∀ a b : ZMod 4, ∑ c : ZMod 4, ∑ d : ZMod 4, pInd a b c d = 2 := by decide

theorem phiInd_mul : ∀ a b c d : ZMod 4,
    ∑ e : ZMod 4, ∑ f : ZMod 4, phiInd (a + e) (b + f) * phiInd (e + c) (f + d) = 2 * pInd a b c d := by
  decide

variable (colour) in
/-- **The projections `E₀ = (I + X²)/2`** (`g = 0`) **and `E₁ = (I - X²)/2`** (`g = 1`) on the colours
of the wire. -/
def atomE (g : Fin 2) : Matrix I I ℂ := Matrix.of fun i j => (eVal g (wc i) (wc j) : ℂ) / 2

variable (colour) in
/-- The Kraus matrices `E₀`, `E₁` as one factor. -/
def krausE : Matrix (I × I) (Fin 2) ℂ := Matrix.of fun p g => atomE colour g p.2 p.1

variable (colour) in
/-- **The expectation `Y ↦ E₀ Y E₀ + E₁ Y E₁`** on the colour wire. -/
def expectationE : Matrix (I × I) (I × I) ℂ := normalizedGramChannel (krausE colour) 1

theorem star_intCast_div_two (z : ℤ) : star ((z : ℂ) / 2) = (z : ℂ) / 2 := by
  rw [star_div₀, star_intCast, star_ofNat]

theorem star_natCast_div_two (n : ℕ) : star ((n : ℂ) / 2) = (n : ℂ) / 2 := by
  rw [star_div₀, star_natCast, star_ofNat]

theorem expectationE_apply (p q : I × I) :
    expectationE colour p q = (pInd (wc p.1) (wc p.2) (wc q.1) (wc q.2) : ℂ) / 2 := by
  unfold expectationE normalizedGramChannel adjacentChoiOperator
  simp only [Nat.cast_one, inv_one, one_smul, Matrix.of_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply, krausE, atomE, star_intCast_div_two, Fin.sum_univ_two]
  have h := congrArg (fun z : ℤ => (z : ℂ)) (eVal_pInd (wc p.1) (wc p.2) (wc q.1) (wc q.2))
  push_cast at h
  linear_combination h / 4

theorem atomE_mul (W : ShoreWire colour side) (g h : Fin 2) :
    atomE colour g * atomE colour h = if g = h then atomE colour g else 0 := by
  ext i j
  have split : (atomE colour g * atomE colour h) i j =
      (∑ e : ZMod 4, (eVal g (wc i) e : ℂ) * (eVal h e (wc j) : ℂ)) / 4 := by
    rw [Matrix.mul_apply]
    simp only [atomE, Matrix.of_apply]
    rw [sum_wire W (fun e => (eVal g (wc i) e : ℂ) / 2 * ((eVal h e (wc j) : ℂ) / 2)), Finset.sum_div]
    exact Finset.sum_congr rfl fun e _ => by ring
  rw [split]
  by_cases same : g = h
  · subst same
    have k := eVal_mul g g (wc i) (wc j)
    rw [ite_eq_left (rfl : g = g)] at k
    have kc : (∑ e : ZMod 4, (eVal g (wc i) e : ℂ) * (eVal g e (wc j) : ℂ)) = 2 * (eVal g (wc i) (wc j) : ℂ) := by
      exact_mod_cast k
    rw [kc, ite_eq_left (rfl : g = g)]
    simp only [atomE, Matrix.of_apply]
    ring
  · have k := eVal_mul g h (wc i) (wc j)
    rw [ite_eq_right same] at k
    have kc : (∑ e : ZMod 4, (eVal g (wc i) e : ℂ) * (eVal h e (wc j) : ℂ)) = 0 := by
      exact_mod_cast k
    rw [kc, ite_eq_right same, Matrix.zero_apply]
    ring

theorem atomE_conjTranspose (g : Fin 2) : (atomE colour g)ᴴ = atomE colour g := by
  ext i j
  simp only [Matrix.conjTranspose_apply, atomE, Matrix.of_apply, star_intCast_div_two, eVal_symm g (wc j)]

theorem atomE_sub (W : ShoreWire colour side) :
    atomE colour 0 - atomE colour 1 = wireTranslationTwo colour := by
  ext i j
  rw [Matrix.sub_apply, wireTranslationTwo_apply W]
  simp only [atomE, Matrix.of_apply]
  have h := congrArg (fun z : ℤ => (z : ℂ)) (eVal_sub (wc i) (wc j))
  push_cast at h
  split_ifs at h ⊢ <;> linear_combination h / 2

theorem krausE_adjacent (g : Fin 2) : adjacentKraus (krausE colour) g = atomE colour g := by
  ext i j
  rfl

/-- The expectation applied to a matrix: `Y ↦ E₀ Y E₀ + E₁ Y E₁`. -/
theorem expectationE_mulVec (Y : Matrix I I ℂ) :
    expectationE colour *ᵥ entries Y =
      entries (atomE colour 0 * (Y * atomE colour 0) + atomE colour 1 * (Y * atomE colour 1)) := by
  unfold expectationE
  rw [normalizedGramChannel_kraus, Nat.cast_one, inv_one, one_smul, Fin.sum_univ_two]
  simp only [krausE_adjacent, atomE_conjTranspose]

/-- **The matrices fixed by the expectation commute with `X²`.** -/
theorem commute_of_fixed (W : ShoreWire colour side) (Y : Matrix I I ℂ)
    (fixed : expectationE colour *ᵥ entries Y = entries Y) : Commute Y (wireTranslationTwo colour) := by
  rw [expectationE_mulVec] at fixed
  have hY : Y = atomE colour 0 * (Y * atomE colour 0) + atomE colour 1 * (Y * atomE colour 1) := by
    ext i j
    exact (congrFun fixed (i, j)).symm
  have e00 : atomE colour 0 * atomE colour 0 = atomE colour 0 := by
    rw [atomE_mul W]; rfl
  have e01 : atomE colour 0 * atomE colour 1 = 0 := by
    rw [atomE_mul W]; rfl
  have e10 : atomE colour 1 * atomE colour 0 = 0 := by
    rw [atomE_mul W]; rfl
  have e11 : atomE colour 1 * atomE colour 1 = atomE colour 1 := by
    rw [atomE_mul W]; rfl
  set E₀ := atomE colour 0
  set E₁ := atomE colour 1
  set Y' := E₀ * (Y * E₀) + E₁ * (Y * E₁) with hY'
  have r0 : Y' * E₀ = E₀ * (Y * E₀) := by
    rw [hY', Matrix.add_mul, Matrix.mul_assoc, Matrix.mul_assoc, e00, Matrix.mul_assoc E₁,
      Matrix.mul_assoc Y, e10, Matrix.mul_zero, Matrix.mul_zero, add_zero]
  have r1 : Y' * E₁ = E₁ * (Y * E₁) := by
    rw [hY', Matrix.add_mul, Matrix.mul_assoc, Matrix.mul_assoc, e01, Matrix.mul_assoc E₁,
      Matrix.mul_assoc Y, e11, Matrix.mul_zero, Matrix.mul_zero, zero_add]
  have l0 : E₀ * Y' = E₀ * (Y * E₀) := by
    rw [hY', Matrix.mul_add, ← Matrix.mul_assoc, e00, ← Matrix.mul_assoc E₀ E₁, e01, Matrix.zero_mul,
      add_zero]
  have l1 : E₁ * Y' = E₁ * (Y * E₁) := by
    rw [hY', Matrix.mul_add, ← Matrix.mul_assoc, e10, ← Matrix.mul_assoc E₁ E₁, e11, Matrix.zero_mul,
      zero_add]
  rw [← atomE_sub W]
  change Y * (E₀ - E₁) = (E₀ - E₁) * Y
  rw [hY, Matrix.mul_sub, Matrix.sub_mul, r0, r1, l0, l1]

theorem expectationE_hermitian : (expectationE colour).IsHermitian := by
  ext p q
  rw [Matrix.conjTranspose_apply, expectationE_apply, expectationE_apply, star_natCast_div_two,
    pInd_symm]

theorem expectationE_idempotent (W : ShoreWire colour side) : IsIdempotentElem (expectationE colour) := by
  change expectationE colour * expectationE colour = expectationE colour
  ext p r
  rw [Matrix.mul_apply]
  simp only [expectationE_apply]
  have s := sum_pair W (fun e e' => (pInd (wc p.1) (wc p.2) e e' : ℂ) / 2 * ((pInd e e' (wc r.1) (wc r.2) : ℂ) / 2))
  rw [s]
  have key : (∑ e : ZMod 4, ∑ e' : ZMod 4,
      ((pInd (wc p.1) (wc p.2) e e' * pInd e e' (wc r.1) (wc r.2) : ℕ) : ℂ)) =
      ((2 * pInd (wc p.1) (wc p.2) (wc r.1) (wc r.2) : ℕ) : ℂ) := by
    rw [← pInd_mul]; push_cast; rfl
  push_cast at key
  calc ∑ e, ∑ e', (pInd (wc p.1) (wc p.2) e e' : ℂ) / 2 * ((pInd e e' (wc r.1) (wc r.2) : ℂ) / 2)
      = (∑ e, ∑ e', (pInd (wc p.1) (wc p.2) e e' : ℂ) * (pInd e e' (wc r.1) (wc r.2) : ℂ)) / 4 := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun e _ => ?_
        rw [Finset.sum_div]
        exact Finset.sum_congr rfl fun e' _ => by ring
    _ = _ := by rw [key]; ring

theorem one_apply_wire (W : ShoreWire colour side) (i j : I) :
    (1 : Matrix I I ℂ) i j = if wc i = wc j then 1 else 0 := by
  rw [Matrix.one_apply]
  exact if_congr (wireCoord_eq_iff W i j).symm rfl rfl

theorem expectationE_identity (W : ShoreWire colour side) :
    expectationE colour *ᵥ entries (1 : Matrix I I ℂ) = entries 1 := by
  funext p
  simp only [Matrix.mulVec, dotProduct, expectationE_apply]
  change ∑ q : I × I, _ * (1 : Matrix I I ℂ) q.1 q.2 = (1 : Matrix I I ℂ) p.1 p.2
  simp only [one_apply_wire W]
  have s := sum_pair W (fun e e' => (pInd (wc p.1) (wc p.2) e e' : ℂ) / 2 * (if e = e' then 1 else 0))
  rw [s]
  have key : (∑ e : ZMod 4, ∑ e' : ZMod 4,
      ((pInd (wc p.1) (wc p.2) e e' * (if e = e' then 1 else 0) : ℕ) : ℂ)) =
      ((2 * (if wc p.1 = wc p.2 then 1 else 0) : ℕ) : ℂ) := by
    rw [← pInd_identity]; push_cast; rfl
  calc ∑ e, ∑ e', (pInd (wc p.1) (wc p.2) e e' : ℂ) / 2 * (if e = e' then 1 else 0)
      = (∑ e, ∑ e', ((pInd (wc p.1) (wc p.2) e e' * (if e = e' then 1 else 0) : ℕ) : ℂ)) / 2 := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun e _ => ?_
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun e' _ => ?_
        split_ifs <;> push_cast <;> ring
    _ = _ := by
        rw [key]
        split_ifs <;> push_cast <;> ring

theorem expectationE_uniform (W : ShoreWire colour side) :
    expectationE colour *ᵥ (fun _ => 1) = fun _ => 1 := by
  funext p
  simp only [Matrix.mulVec, dotProduct, expectationE_apply, mul_one]
  have s := sum_pair W (fun e e' => (pInd (wc p.1) (wc p.2) e e' : ℂ) / 2)
  rw [s]
  have key : (∑ e : ZMod 4, ∑ e' : ZMod 4, (pInd (wc p.1) (wc p.2) e e' : ℂ)) = 2 := by
    exact_mod_cast pInd_uniform (wc p.1) (wc p.2)
  calc ∑ e, ∑ e', (pInd (wc p.1) (wc p.2) e e' : ℂ) / 2
      = (∑ e, ∑ e', (pInd (wc p.1) (wc p.2) e e' : ℂ)) / 2 := by
        rw [Finset.sum_div]
        exact Finset.sum_congr rfl fun e _ => (Finset.sum_div _ _ _).symm
    _ = 1 := by rw [key]; norm_num

/-! ### The placement: the series of the channel and its adjoint -/

theorem table_channelOperator_wire (W : ShoreWire colour side) (p q : I × I) :
    (channelOperator side).table (physicalChannelNumbering colour p) (physicalChannelNumbering colour q) =
      ((32 * phiInd (wc p.1 + wc q.1) (wc p.2 + wc q.2) : ℕ) : GaussianRat) := by
  have h := table_channelOperator side (wc p.1) (wc p.2) (wc q.1) (wc q.2)
  rw [← colour_eq W, ← colour_eq W, ← colour_eq W, ← colour_eq W] at h
  exact h

theorem table_channelOperatorStar_wire (W : ShoreWire colour side) (p q : I × I) :
    (channelOperatorStar side).table (physicalChannelNumbering colour p) (physicalChannelNumbering colour q) =
      ((32 * phiInd (wc p.1 + wc q.1) (wc p.2 + wc q.2) : ℕ) : GaussianRat) := by
  have h := table_channelOperatorStar side (wc p.1) (wc p.2) (wc q.1) (wc q.2)
  rw [← colour_eq W, ← colour_eq W, ← colour_eq W, ← colour_eq W] at h
  exact h

/-- **The series `Φ^* Φ` reads `4096 (E₀ ⊗ E₀ + E₁ ⊗ E₁)`** on the colour wire. -/
theorem series_read (W : ShoreWire colour side) :
    (((channelOperator side).series (channelOperatorStar side)).table.submatrix
        (physicalChannelNumbering colour) (physicalChannelNumbering colour)).map evenWeightsEmbed =
      evenWeightsEmbed 4096 • expectationE colour := by
  rw [MarkedRectangularOperator.table_series_submatrix _ _ _ _ _
    (physicalChannelNumbering_complete colour W.complete), Matrix.map_mul]
  ext p r
  rw [Matrix.mul_apply, Matrix.smul_apply, expectationE_apply, map_ofNat, smul_eq_mul]
  have hc : ∀ n : ℕ, evenWeightsEmbed (n : GaussianRat) = n := fun n => map_natCast evenWeightsEmbed n
  simp only [Matrix.map_apply, Matrix.submatrix_apply, table_channelOperator_wire W,
    table_channelOperatorStar_wire W, hc]
  have s := sum_pair W (fun e e' => ((32 * phiInd (wc p.1 + e) (wc p.2 + e') : ℕ) : ℂ) *
    ((32 * phiInd (e + wc r.1) (e' + wc r.2) : ℕ) : ℂ))
  rw [s]
  have key : (∑ e : ZMod 4, ∑ e' : ZMod 4,
      ((phiInd (wc p.1 + e) (wc p.2 + e') * phiInd (e + wc r.1) (e' + wc r.2) : ℕ) : ℂ)) =
      ((2 * pInd (wc p.1) (wc p.2) (wc r.1) (wc r.2) : ℕ) : ℂ) := by
    rw [← phiInd_mul]; push_cast; rfl
  calc ∑ e, ∑ e', ((32 * phiInd (wc p.1 + e) (wc p.2 + e') : ℕ) : ℂ) *
        ((32 * phiInd (e + wc r.1) (e' + wc r.2) : ℕ) : ℂ)
      = 1024 * ∑ e, ∑ e', ((phiInd (wc p.1 + e) (wc p.2 + e') * phiInd (e + wc r.1) (e' + wc r.2) : ℕ) : ℂ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun e _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun e' _ => ?_
        push_cast; ring
    _ = _ := by rw [key]; push_cast; ring

/-- **The expectation `Y ↦ E₀ Y E₀ + E₁ Y E₁` is a native anchored expectation** on the colour wire
of either shore: it is placed by the series of the channel of the weight and its adjoint. -/
theorem expectation_mem (W : ShoreWire colour side) :
    expectationE colour ∈ NativeAnchoredChannel.expectationFamily evenWeightsPalette (neutralChannelWord side)
      (physicalChannelNumbering colour) evenWeightsEmbed := by
  refine ⟨⟨⟨(channelOperator side).series (channelOperatorStar side), 4096,
    show (4096 : GaussianRat) ≠ 0 by norm_num, series_read W⟩,
    ⟨Fin 2, inferInstance, krausE colour, 1, Nat.one_pos, rfl⟩, expectationE_identity W, ?_,
    expectationE_uniform W⟩, expectationE_hermitian, expectationE_idempotent W⟩
  rw [(expectationE_hermitian (colour := colour)).eq]
  exact expectationE_identity W

/-! ### The algebra of a side -/

/-- **The algebra of a side of the smallest instance is `span{I, X²}`** (Section 14, the paragraph
"The algebras of the sides"): for the instance `(i^{xy})` on `ℤ/4` with the weights `i^{j x²}`, on
either shore, the span of the atoms of the code of every native uniform code model of a colour wire
covering the shore is the span of the identity and of the translation `X²` by `2`. The inclusion is
Lemma 13.7; the other inclusion comes from the realisable expectation
`Φ^* Φ = E₀ · E₀ + E₁ · E₁` of the channel `Φ` of the weight, whose fixed matrices commute with `X²`. -/
theorem smallest_sideAlgebra_eq [Nonempty I]
    (complete : ∀ x, shoreSide x = side → x ∈ Set.range colour)
    (C : NativeUniformCodeModel evenWeightsPalette side colour evenWeightsEmbed) :
    C.codeAtoms.code = Submodule.span ℂ {(1 : Matrix I I ℂ), wireTranslationTwo colour} := by
  refine le_antisymm (smallest_sideAlgebra_le complete C) ?_
  have W : ShoreWire colour side := ⟨onShore_of_model C, complete⟩
  have member := expectation_mem W
  obtain ⟨D, one, -, -⟩ := NativeAnchoredChannel.exists_uniformSplit colour evenWeightsEmbed complete
    ‹Nonempty I› (evenWeights_finite side) member
  obtain ⟨owner, read⟩ := NativeUniformCodeModel.exists_individualCodeAtomPartition C D member one
  have atom (a : Fin D.blockCount) : D.codeAtom a ∈ C.codeAtoms.code := by
    rw [read a]
    refine Submodule.sum_mem _ fun g _ => ?_
    split_ifs
    · exact C.codeAtoms.atom_mem g
    · exact Submodule.zero_mem _
  have fixed := D.commutantChannel_fixes_of_commutes (wireTranslationTwo colour) (commute_of_fixed W)
  obtain ⟨c, hc⟩ := D.coefficients_of_code_fixed one _ fixed
  have hX : wireTranslationTwo colour ∈ C.codeAtoms.code := by
    rw [hc]
    exact Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (atom a)
  have h1 : (1 : Matrix I I ℂ) ∈ C.codeAtoms.code := by
    rw [← C.codeAtoms.total]
    exact Submodule.sum_mem _ fun a _ => C.codeAtoms.atom_mem a
  rw [Submodule.span_le]
  rintro M (rfl | rfl)
  · exact h1
  · exact hX

end SymPlGH.Paper.Examples14
