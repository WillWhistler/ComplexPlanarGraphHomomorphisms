module

public import SymPlGH.Evaluation.Odd.Fine.CellPositions
public import SymPlGH.Evaluation.Odd.Fine.FrameCentralUnits
public import SymPlGH.Evaluation.Odd.Record.Adjoined.AdjoinedRightPairFrame
public import SymPlGH.Evaluation.Frames.SlotResolutionPositive
public import SymPlGH.Evaluation.Frames.SlotPairings
public import SymPlGH.Evaluation.Odd.Fine.PairOpenedSlots

/-!
# The compressed positions of the last two slots are separated by the slot images (Lemma 15.17 and Section 13)

See Lemma 15.17.

For a slot resolution `R` with compressed product `m`, write `e_c(i)` for the compressed image of the point `c` at the
slot `i` and `pos(c₀, c₁) = e_(c₀)(l) e_(c₁)(r)` for the position of the cell `(l, r)` (`cellPosition`).

* `cellPosition_eq_literal`: for `l < r` the position is the compression `ιᴴ 1_(τ_l = c₀, τ_r = c₁)` of the literal
  indicator of the tuples with the two points at the two slots (the frame product of the points at two slots, the
  earlier first, is their pointwise product, `Codes.FrameChain.frameProd_slotPoints`); so the compression of the
  indicator of the tuples carrying a pair `t` of labels at the last two slots is the position of `t`
  (`compress_cellTup_eq_cellPosition`).
* `leftAction_compSlotImage_cellPosition`, `frobRight_compSlotImage_cellPosition`: the left multiplication by
  `e_c(l)` and the right multiplication by `e_c(r)` keep `pos(c₀, c₁)` when `c = c₀` (resp. `c = c₁`) and kill it
  otherwise. No crossing of the points enters: the two images act on the two ends of the product.
* `cellPosition_ne_zero`: on a full frame, with the two slots of different sorts, every position is nonzero: the
  positions over all pairs of slots sum to the unit, and a slot permutation moves any pair of slots of the two sorts to
  `(l, r)`.
* `Codes.coeff_eq_at_of_sep`, `Codes.coeff_eq_of_sep`: coefficients on vectors separated by two families of operators
  are determined.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Codes

open Matrix

theorem ite_true_of {α : Type*} {p : Prop} [Decidable p] {a b : α} (h : p) : (if p then a else b) = a := by
  simp [h]

theorem ite_false_of {α : Type*} {p : Prop} [Decidable p] {a b : α} (h : ¬p) : (if p then a else b) = b := by
  simp [h]

/-- **Coefficients on separated vectors are determined at a nonzero vector** (generic): if `A z pos t = [z = f₀ t]
pos t`, `B z pos t = [z = f₁ t] pos t`, the pair `(f₀, f₁)` is injective and `pos s ≠ 0`, then
`Σ_t φ t • pos t = Σ_t φ' t • pos t` forces `φ s = φ' s`. -/
theorem coeff_eq_at_of_sep {k : ℕ} {T Z₀ Z₁ : Type} [Fintype T] [DecidableEq T] [DecidableEq Z₀] [DecidableEq Z₁]
    (pos : T → Matrix (Fin k) Unit ℂ) (f₀ : T → Z₀) (f₁ : T → Z₁) (A : Z₀ → Matrix (Fin k) (Fin k) ℂ)
    (B : Z₁ → Matrix (Fin k) (Fin k) ℂ) (hA : ∀ z t, A z * pos t = if z = f₀ t then pos t else 0)
    (hB : ∀ z t, B z * pos t = if z = f₁ t then pos t else 0) (hinj : ∀ s t, f₀ s = f₀ t → f₁ s = f₁ t → s = t)
    (s : T) (hne : pos s ≠ 0) (φ φ' : T → ℂ) (h : ∑ t, φ t • pos t = ∑ t, φ' t • pos t) : φ s = φ' s := by
  have key : ∀ t, B (f₁ s) * (A (f₀ s) * pos t) = if t = s then pos s else 0 := by
    intro t
    rw [hA]
    by_cases h1 : f₀ s = f₀ t
    · rw [ite_true_of h1, hB]
      by_cases h2 : f₁ s = f₁ t
      · have e := hinj s t h1 h2
        subst e
        simp
      · rw [ite_false_of h2, ite_false_of fun e => h2 (by rw [e])]
    · rw [ite_false_of h1, Matrix.mul_zero, ite_false_of fun e => h1 (by rw [e])]
  have hs : ∀ ψ : T → ℂ, B (f₁ s) * (A (f₀ s) * ∑ t, ψ t • pos t) = ψ s • pos s := fun ψ => by
    simp only [Matrix.mul_sum, Matrix.mul_smul, key, smul_ite, smul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true]
  have e := (hs φ).symm.trans ((congrArg (fun v => B (f₁ s) * (A (f₀ s) * v)) h).trans (hs φ'))
  have e2 : (φ s - φ' s) • pos s = 0 := by rw [sub_smul, e, sub_self]
  rcases smul_eq_zero.mp e2 with h0 | h0
  · exact sub_eq_zero.mp h0
  · exact absurd h0 hne

/-- **Coefficients on nonzero separated vectors are determined** (generic). -/
theorem coeff_eq_of_sep {k : ℕ} {T Z₀ Z₁ : Type} [Fintype T] [DecidableEq T] [DecidableEq Z₀] [DecidableEq Z₁]
    (pos : T → Matrix (Fin k) Unit ℂ) (f₀ : T → Z₀) (f₁ : T → Z₁) (A : Z₀ → Matrix (Fin k) (Fin k) ℂ)
    (B : Z₁ → Matrix (Fin k) (Fin k) ℂ) (hA : ∀ z t, A z * pos t = if z = f₀ t then pos t else 0)
    (hB : ∀ z t, B z * pos t = if z = f₁ t then pos t else 0) (hinj : ∀ s t, f₀ s = f₀ t → f₁ s = f₁ t → s = t)
    (hne : ∀ t, pos t ≠ 0) (φ φ' : T → ℂ) (h : ∑ t, φ t • pos t = ∑ t, φ' t • pos t) : φ = φ' :=
  funext fun s => coeff_eq_at_of_sep pos f₀ f₁ A B hA hB hinj s (hne s) φ φ' h

end SymPlGH.Evaluation.Odd.Codes

namespace SymPlGH.Evaluation.Odd.Fine

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd.Structure
open SymPlGH.Evaluation.Odd.Codes (ite_true_of ite_false_of)

section Literal

variable {σ : Type} [Fintype σ] [DecidableEq σ] (F : CodeFamily σ) {N : ℕ} (sort : Fin N → σ)

/-- **The literal column of a point at a slot**: the indicator of the tuples carrying the point at the slot. -/
def slotPtCol (j : Fin N) (c : F.Pt) : Matrix (F.Tup sort) Unit ℂ :=
  Matrix.of fun τ _ => if F.sectorEmb sort τ j = c then 1 else 0

theorem slotPtCol_self (j : Fin N) (a : F.X (sort j)) :
    slotPtCol F sort j ⟨sort j, a⟩ = Matrix.of fun τ _ => Codes.slotPoint F sort j a τ := by
  ext τ u
  simp only [slotPtCol, Codes.slotPoint, Matrix.of_apply, CodeFamily.sectorEmb, Sigma.mk.inj_iff, heq_eq_eq, true_and]

theorem slotPtCol_eq_zero {j : Fin N} {c : F.Pt} (h : c.1 ≠ sort j) : slotPtCol F sort j c = 0 := by
  ext τ u
  simp only [slotPtCol, Matrix.of_apply, Matrix.zero_apply, ite_eq_right_iff, one_ne_zero, imp_false]
  intro e
  exact h (congrArg Sigma.fst e).symm

/-- The left multiplication of the frame by a column, applied to a column, is their frame product. -/
theorem frameLeft_of (u v : F.Tup sort → ℂ) :
    frobeniusLeftAction (F.frameMul sort) (Matrix.of fun τ (_ : Unit) => u τ) * (Matrix.of fun τ (_ : Unit) => v τ) =
      Matrix.of fun z _ => F.frameProd sort u v z := by
  rw [frobeniusLeftAction_mul_eq_columnTensor]
  ext z w
  simp only [Matrix.mul_apply, columnTensor_apply, Matrix.of_apply, CodeFamily.frameProd, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem frobeniusLeftAction_zero_any {X : Type} [Fintype X] [DecidableEq X] (m : Matrix X (X × X) ℂ)
    (v : Matrix X Unit ℂ) : frobeniusLeftAction m 0 * v = 0 := by
  rw [frobeniusLeftAction_mul_eq_columnTensor, columnTensor_zero_fst, Matrix.mul_zero]

/-- **The frame product of the literal columns of two points at two slots, the earlier first**, is the indicator of
the tuples carrying both. -/
theorem frameLeft_slotPtCol {l r : Fin N} (hlr : l < r) (c₀ c₁ : F.Pt) :
    frobeniusLeftAction (F.frameMul sort) (slotPtCol F sort l c₀) * slotPtCol F sort r c₁ =
      Matrix.of fun τ _ => slotPtCol F sort l c₀ τ () * slotPtCol F sort r c₁ τ () := by
  obtain ⟨s₀, a⟩ := c₀
  obtain ⟨s₁, b⟩ := c₁
  by_cases h₀ : s₀ = sort l
  · by_cases h₁ : s₁ = sort r
    · subst h₀ h₁
      rw [slotPtCol_self, slotPtCol_self, frameLeft_of, Codes.FrameChain.frameProd_slotPoints F sort l r hlr a b]
      rfl
    · rw [slotPtCol_eq_zero F sort (c := ⟨s₁, b⟩) h₁, Matrix.mul_zero]
      ext τ u
      simp
  · rw [slotPtCol_eq_zero F sort (c := ⟨s₀, a⟩) h₀, frobeniusLeftAction_zero_any]
    ext τ u
    simp

end Literal

section Positions

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} {n : ℕ} {sort : Fin (n + 2) → σ} {k : ℕ}
  (R : F.SlotResolution sort k)

/-- The compressed image of a point at a slot is the compression of its literal column. -/
theorem compSlotImage_eq_slotPtCol (c : F.Pt) (j : Fin (n + 2)) :
    F.compSlotImage sort R c j = R.ιᴴ * slotPtCol F sort j c := by
  obtain ⟨s, x⟩ := c
  rw [compSlotImage_literal]
  congr 1

/-- **The compressed product of two compressions** is the compression of the frame product. -/
theorem leftAction_compress (u v : Matrix (F.Tup sort) Unit ℂ) :
    frobeniusLeftAction (F.compMulOf sort R.ι) (R.ιᴴ * u) * (R.ιᴴ * v) =
      R.ιᴴ * (frobeniusLeftAction (F.frameMul sort) u * v) := by
  rw [← compress_frameLeft R u]
  have h1 : R.ιᴴ * frobeniusLeftAction (F.frameMul sort) u * R.ι * (R.ιᴴ * v) =
      R.ιᴴ * (frobeniusLeftAction (F.frameMul sort) u * (R.ι * R.ιᴴ)) * v := by
    simp only [Matrix.mul_assoc]
  rw [h1, frameLeft_regular R u, ← Matrix.mul_assoc R.ιᴴ, ← Matrix.mul_assoc R.ιᴴ, R.iso, Matrix.one_mul,
    Matrix.mul_assoc]

/-- **The position of a cell is the compression of the literal indicator of its two points** (Lemma 15.17 and Section 13):
for `l < r`, `e_(c₀)(l) e_(c₁)(r) = ιᴴ 1_(τ_l = c₀, τ_r = c₁)`. -/
theorem cellPosition_eq_literal {l r : Fin (n + 2)} (hlr : l < r) (c₀ c₁ : F.Pt) :
    cellPosition R c₀ c₁ l r =
      R.ιᴴ * Matrix.of fun τ _ => slotPtCol F sort l c₀ τ () * slotPtCol F sort r c₁ τ () := by
  unfold cellPosition
  rw [compSlotImage_eq_slotPtCol, compSlotImage_eq_slotPtCol, leftAction_compress, frameLeft_slotPtCol F sort hlr]

/-- **The compression of the indicator of a pair of labels at the last two slots is the position of the pair.** -/
theorem compress_cellTup_eq_cellPosition (t : F.Tup (lastTwo sort)) :
    (R.ιᴴ * Matrix.of fun τ (_ : Unit) => if cellTup F sort τ = t then (1 : ℂ) else 0) =
      cellPosition R (F.sectorEmb (lastTwo sort) t 0) (F.sectorEmb (lastTwo sort) t 1) (Fin.natAdd n 0)
        (Fin.natAdd n 1) := by
  rw [cellPosition_eq_literal R (by simp [Fin.lt_def])]
  congr 1
  ext τ u
  have iff : cellTup F sort τ = t ↔ F.sectorEmb sort τ (Fin.natAdd n 0) = F.sectorEmb (lastTwo sort) t 0 ∧
      F.sectorEmb sort τ (Fin.natAdd n 1) = F.sectorEmb (lastTwo sort) t 1 := by
    rw [← sectorEmb_cellTup F sort τ 0, ← sectorEmb_cellTup F sort τ 1]
    constructor
    · rintro rfl
      exact ⟨rfl, rfl⟩
    · rintro ⟨h0, h1⟩
      refine F.sectorEmb_injective (lastTwo sort) (funext fun j => ?_)
      fin_cases j
      · exact h0
      · exact h1
  simp only [Matrix.of_apply, slotPtCol]
  by_cases h : cellTup F sort τ = t
  · rw [ite_true_of h, ite_true_of (iff.mp h).1, ite_true_of (iff.mp h).2, mul_one]
  · rw [ite_false_of h]
    by_cases h0 : F.sectorEmb sort τ (Fin.natAdd n 0) = F.sectorEmb (lastTwo sort) t 0
    · rw [ite_true_of h0, ite_false_of fun h1 => h (iff.mpr ⟨h0, h1⟩), mul_zero]
    · rw [ite_false_of h0, zero_mul]

/-- **The left multiplication by the image of a point at the first slot of a cell** keeps the position of the cell
when the point is its first point, and kills it otherwise. -/
theorem leftAction_compSlotImage_cellPosition (c c₀ c₁ : F.Pt) (l r : Fin (n + 2)) :
    frobeniusLeftAction (F.compMulOf sort R.ι) (F.compSlotImage sort R c l) * cellPosition R c₀ c₁ l r =
      if c = c₀ then cellPosition R c₀ c₁ l r else 0 := by
  have laws := R.specialDaggerFrobenius
  have e : frobeniusLeftAction (F.compMulOf sort R.ι) (F.compSlotImage sort R c l) * F.compSlotImage sort R c₀ l =
      if c = c₀ then F.compSlotImage sort R c l else 0 := by
    rw [frobeniusLeftAction_mul_eq_columnTensor, R.compSlotImage_mul_slot]
  unfold cellPosition
  rw [← Matrix.mul_assoc, ← leftAction_leftAction laws, e]
  by_cases h : c = c₀
  · subst h
    rw [ite_true_of rfl, ite_true_of rfl]
  · rw [ite_false_of h, ite_false_of h, frobeniusLeftAction_zero_any]

/-- **The right multiplication by the image of a point at the second slot of a cell** keeps the position of the cell
when the point is its second point, and kills it otherwise. -/
theorem frobRight_compSlotImage_cellPosition (c c₀ c₁ : F.Pt) (l r : Fin (n + 2)) :
    frobRight (F.compMulOf sort R.ι) (F.compSlotImage sort R c r) * cellPosition R c₀ c₁ l r =
      if c = c₁ then cellPosition R c₀ c₁ l r else 0 := by
  have laws := R.specialDaggerFrobenius
  have e : frobRight (F.compMulOf sort R.ι) (F.compSlotImage sort R c r) * F.compSlotImage sort R c₁ r =
      if c = c₁ then F.compSlotImage sort R c₁ r else 0 := by
    rw [← leftAction_mul_eq_frobRight_mul, frobeniusLeftAction_mul_eq_columnTensor, R.compSlotImage_mul_slot]
    by_cases h : c₁ = c
    · subst h
      simp
    · rw [ite_false_of h, ite_false_of (Ne.symm h)]
  unfold cellPosition
  rw [← Matrix.mul_assoc, ← leftAction_mul_frobRight laws, Matrix.mul_assoc, e]
  by_cases h : c = c₁
  · rw [ite_true_of h, ite_true_of h]
  · rw [ite_false_of h, ite_false_of h, Matrix.mul_zero]

theorem swap_sort {a b : Fin (n + 2)} (h : sort a = sort b) (j : Fin (n + 2)) :
    sort (Equiv.swap a b j) = sort j := by
  rw [Equiv.swap_apply_def]
  split_ifs with h1 h2
  · rw [h1, h]
  · rw [h2, h]
  · rfl

theorem unitCol_ne_zero (full : ∀ s, F.slotCount sort s = Fintype.card (F.X s)) : R.unitCol ≠ 0 := by
  intro h0
  have hk := CodeFamily.SlotResolution.pos F R full
  set z : Matrix (Fin k) Unit ℂ := Matrix.of fun i _ => if i = ⟨0, hk⟩ then 1 else 0
  have e := R.mul_unitCol_right z
  rw [h0, columnTensor_zero_snd, Matrix.mul_zero] at e
  have e' := congrFun (congrFun e ⟨0, hk⟩) ()
  simp [z] at e'

/-- **Every position of a cell of two slots of different sorts is nonzero on a full frame** (Lemma 15.17). -/
theorem cellPosition_ne_zero (full : ∀ s, F.slotCount sort s = Fintype.card (F.X s)) {l r : Fin (n + 2)}
    (hs : sort l ≠ sort r) (c₀ c₁ : F.Pt) (h₀ : c₀.1 = sort l) (h₁ : c₁.1 = sort r) :
    cellPosition R c₀ c₁ l r ≠ 0 := by
  have hcard := F.card_pt_of_full sort full
  have hsum : ∑ i, ∑ i', cellPosition R c₀ c₁ i i' = R.unitCol := by
    unfold cellPosition
    simp only [frobeniusLeftAction_mul_eq_columnTensor]
    have hp : ∀ c, ∑ i, F.compSlotImage sort R c i = R.unitCol := fun c => R.sum_compSlotImage_point hcard c
    have hs : ∑ i, ∑ i', F.compMulOf sort R.ι * columnTensor (F.compSlotImage sort R c₀ i)
        (F.compSlotImage sort R c₁ i') = F.compMulOf sort R.ι * columnTensor (∑ i, F.compSlotImage sort R c₀ i)
          (∑ i, F.compSlotImage sort R c₁ i) := by
      rw [columnTensor_sum_left, Matrix.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [columnTensor_sum_right, Matrix.mul_sum]
    rw [hs, hp, hp, R.mul_unitCol_left]
  obtain ⟨i, i', hne⟩ : ∃ i i', cellPosition R c₀ c₁ i i' ≠ 0 := by
    by_contra hc
    apply unitCol_ne_zero R full
    rw [← hsum]
    refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun i' _ => ?_
    by_contra h
    exact hc ⟨i, i', h⟩
  have hi : sort i = sort l := by
    by_contra hc
    apply hne
    unfold cellPosition
    rw [R.compSlotImage_eq_zero (by rw [h₀]; exact fun e => hc e.symm), frobeniusLeftAction_zero_any]
  have hi' : sort i' = sort r := by
    by_contra hc
    apply hne
    unfold cellPosition
    rw [R.compSlotImage_eq_zero (c := c₁) (i := i') (by rw [h₁]; exact fun e => hc e.symm), Matrix.mul_zero]
  have hli' : l ≠ i' := fun e => hs (by rw [e, hi'])
  have hlr : l ≠ r := fun e => hs (by rw [e])
  have hii' : i' ≠ i := fun e => hs (by rw [← hi, ← hi', e])
  have hi'l : i' ≠ l := fun e => hli' e.symm
  let π : Equiv.Perm (Fin (n + 2)) := Equiv.swap i' r * Equiv.swap i l
  have hπ : ∀ j, sort (π j) = sort j := fun j => by
    change sort (Equiv.swap i' r (Equiv.swap i l j)) = sort j
    rw [swap_sort (hi'.trans rfl), swap_sort hi]
  obtain ⟨g, hg⟩ := slotPerm_surjective sort π hπ
  have hπi : π i = l := by
    change Equiv.swap i' r (Equiv.swap i l i) = l
    rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hli' hlr]
  have hπi' : π i' = r := by
    change Equiv.swap i' r (Equiv.swap i l i') = r
    rw [Equiv.swap_apply_of_ne_of_ne hii' hi'l, Equiv.swap_apply_left]
  have hmove := slotAct_cellPosition R g c₀ c₁ i i'
  rw [hg, hπi, hπi'] at hmove
  intro h0
  apply hne
  calc cellPosition R c₀ c₁ i i' = (R.α g)ᴴ * R.α g * cellPosition R c₀ c₁ i i' := by
        rw [slotAct_adj_mul R g, Matrix.one_mul]
    _ = 0 := by rw [Matrix.mul_assoc, hmove, h0, Matrix.mul_zero]

end Positions

end SymPlGH.Evaluation.Odd.Fine
