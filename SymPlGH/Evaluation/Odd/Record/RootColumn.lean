module

public import SymPlGH.Evaluation.Odd.Record.ProbeRow
public import SymPlGH.Evaluation.Odd.Record.LegRoot

/-!
# One column contributes at the root

Lemmas 15.23 and 17.24. The
root weights read `x` through the central expectation: `Σ_s x_s w_s = ζ(E(x) h)` (`rootWeight_sum`). The
reading is a character of the centre (`reading_mul`, `reading_unit`), so it is `1` on exactly one block
projection `z_(c₀)` and `0` on the others (`exists_readingBlock`). The expectation commutes with central
factors, so the root constants of the matrix units of every other block vanish (`rootConst_off`), and the
root reading of every closed right-linear map is read at the single column `c₀` (`readRoot_eq_rootColumn`): the
record (`recordOf_eq_rootColumn`) and the record of a closed expression at lifts (`liftRecord_eq_rootColumn`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped BigOperators Kronecker

variable {L : ExactFieldPresentation} {R : RecordDatum L}

namespace RecordDatum

/-- The averaged element of the root reading is the expectation times the root Lemma 17.24. -/
theorem averaged_eq (laws : R.Laws) (x : R.Reg → L.K) :
    ∑ a, ∑ b, (R.comul *ᵥ R.root) (a,b) • R.prod (R.ev a) (R.prod x (R.ev b)) =
      R.prod (R.centralExpect x) R.root := by
  have hB : ∀ a b, (R.comul *ᵥ R.root) (a, b) = ∑ t, R.copair (a, t) * R.prod (R.ev t) R.root b := by
    intro a b
    simp only [mulVec, dotProduct, R.prod_ev_left, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [← R.copair_right laws a b y, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [R.centralExpect_eq, R.prod_sum_left]
  simp only [R.prod_sum_left, R.prod_smul_left]
  simp only [hB, Finset.sum_smul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => ?_
  simp only [mul_smul]
  rw [← Finset.smul_sum]
  congr 1
  rw [R.prod_assoc laws, R.prod_assoc laws]
  conv_rhs => rw [R.vec_expand (R.prod (R.ev t) R.root)]
  simp only [R.prod_sum_right, R.prod_smul_right]

/-- The reading of a vector. -/
def readOf (x : R.Reg → L.K) : L.K := ∑ i, R.reading i * x i

/-- **The root weights read the expectation** (Lemma 17.24). -/
theorem rootWeight_sum (laws : R.Laws) (x : R.Reg → L.K) :
    ∑ s, x s * R.rootWeight s = R.readOf (R.prod (R.centralExpect x) R.root) := by
  rw [← R.averaged_eq laws x]
  unfold readOf rootWeight
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, R.prod_ev_left, R.prod_ev_right, mulVec, dotProduct,
    Finset.mul_sum, Finset.sum_mul]
  conv_lhs => enter [2, s, 2, i, 2, a, 2, b]; rw [Finset.sum_comm]
  conv_lhs => rw [Finset.sum_comm]
  conv_lhs => enter [2, i]; rw [Finset.sum_comm]
  conv_lhs => enter [2, i, 2, a]; rw [Finset.sum_comm]
  conv_lhs => enter [2, i, 2, a, 2, b]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- The expectation commutes with central factors. -/
theorem centralExpect_prod_central (laws : R.Laws) {z : R.Reg → L.K} (hz : R.IsCentral z) (y : R.Reg → L.K) :
    R.centralExpect (R.prod z y) = R.prod z (R.centralExpect y) := by
  rw [R.centralExpect_eq, R.centralExpect_eq, R.prod_sum_right]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [R.prod_sum_right]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [R.prod_smul_right]
  congr 1
  rw [← R.prod_assoc laws (R.ev p) z y, ← RecordDatum.IsCentral.prod_comm R hz (R.ev p), R.prod_assoc laws,
    R.prod_assoc laws, R.prod_assoc laws (R.ev p) y (R.ev q)]

end RecordDatum

namespace MoritaLines

variable {laws : R.Laws} (M : MoritaLines R laws)

/-- A block unit times a matrix unit of block `b` is the matrix unit when the blocks agree and zero
otherwise. -/
theorem blockUnit_prod_unit (c b : Fin M.blocks) (j : Fin (M.size b)) (k : Fin (M.size b)) :
    R.prod (M.blockUnit c) (M.unit b j k) = if c = b then M.unit b j k else 0 := by
  unfold blockUnit
  rw [R.prod_sum_left]
  simp only [M.unit_mul]
  by_cases h : c = b
  · subst h
    simp only [↓reduceDIte, ↓reduceIte]
    rw [Finset.sum_eq_single j]
    · simp
    · intro m _ hm; simp [hm]
    · simp
  · simp [h]

/-- A matrix unit of block `b` times a block unit is the matrix unit when the blocks agree and zero
otherwise. -/
theorem unit_prod_blockUnit (c b : Fin M.blocks) (j : Fin (M.size b)) (k : Fin (M.size b)) :
    R.prod (M.unit b j k) (M.blockUnit c) = if c = b then M.unit b j k else 0 := by
  unfold blockUnit
  rw [R.prod_sum_right]
  simp only [M.unit_mul]
  by_cases h : c = b
  · subst h
    simp only [↓reduceDIte, ↓reduceIte]
    rw [Finset.sum_eq_single k]
    · simp
    · intro m _ hm; simp [Ne.symm hm]
    · simp
  · simp [h, Ne.symm h]

/-- Every block unit is central. -/
theorem blockUnit_central (c : Fin M.blocks) : R.IsCentral (M.blockUnit c) := by
  refine R.isCentral_of_ev fun y => ?_
  rw [M.expand (R.ev y)]
  simp only [R.prod_sum_left, R.prod_sum_right, R.prod_smul_left, R.prod_smul_right,
    M.blockUnit_prod_unit, M.unit_prod_blockUnit]

/-- Block units are orthogonal idempotents. -/
theorem blockUnit_mul (c c' : Fin M.blocks) :
    R.prod (M.blockUnit c) (M.blockUnit c') = if c = c' then M.blockUnit c else 0 := by
  conv_lhs => rw [show M.blockUnit c' = ∑ j, M.unit c' j j from rfl]
  rw [R.prod_sum_right]
  simp only [M.blockUnit_prod_unit]
  by_cases h : c = c'
  · subst h; simp [blockUnit]
  · simp [h]

/-- The block units sum to the unit. -/
theorem sum_blockUnit : ∑ c, M.blockUnit c = R.unit := M.unit_sum

/-- Reading commutes with finite sums. -/
theorem readOf_sum {ι : Type} (s : Finset ι) (f : ι → R.Reg → L.K) :
    R.readOf (∑ i ∈ s, f i) = ∑ i ∈ s, R.readOf (f i) := by
  unfold RecordDatum.readOf
  simp only [Finset.sum_apply, Finset.mul_sum]
  exact Finset.sum_comm

/-- **The reading is the character of one block** (Lemma 14.34): it is `1` on one block projection and `0`
on the others. -/
theorem exists_readingBlock : ∃ c₀, R.readOf (M.blockUnit c₀) = 1 ∧ ∀ c, c ≠ c₀ → R.readOf (M.blockUnit c) = 0 := by
  have mul : ∀ c c', R.readOf (M.blockUnit c) * R.readOf (M.blockUnit c') =
      if c = c' then R.readOf (M.blockUnit c) else 0 := by
    intro c c'
    unfold RecordDatum.readOf
    rw [← laws.reading_mul _ _ (M.blockUnit_central c) (M.blockUnit_central c'), M.blockUnit_mul]
    split_ifs <;> simp
  have total : ∑ c, R.readOf (M.blockUnit c) = 1 := by
    rw [← readOf_sum, M.sum_blockUnit]
    exact laws.reading_unit
  obtain ⟨c₀, -, hc₀⟩ : ∃ c₀ ∈ Finset.univ, R.readOf (M.blockUnit c₀) ≠ 0 := by
    by_contra hall
    have hall' : ∀ c ∈ Finset.univ, R.readOf (M.blockUnit c) = 0 := fun c hc => by
      by_contra hne
      exact hall ⟨c, hc, hne⟩
    rw [Finset.sum_eq_zero hall'] at total
    exact zero_ne_one total
  have one : R.readOf (M.blockUnit c₀) = 1 := by
    have h := mul c₀ c₀
    simp only [↓reduceIte] at h
    have : R.readOf (M.blockUnit c₀) * (R.readOf (M.blockUnit c₀) - 1) = 0 := by rw [mul_sub, h]; ring
    rcases mul_eq_zero.mp this with h0 | h1
    · exact absurd h0 hc₀
    · exact sub_eq_zero.mp h1
  refine ⟨c₀, one, fun c hc => ?_⟩
  have h := mul c₀ c
  simp only [show ¬ (c₀ = c) from Ne.symm hc, ↓reduceIte, one, one_mul] at h
  exact h

end MoritaLines

namespace WordLines

variable {laws : R.Laws} {M : MoritaLines R laws}

/-- **Only the column of the reading's block contributes at the root** (Lemma 14.34). -/
theorem rootConst_off (laws' : R.Laws) (c₀ : Fin M.blocks) (h₀ : ∀ c, c ≠ c₀ → R.readOf (M.blockUnit c) = 0)
    (c : Fin M.blocks) (hc : c ≠ c₀) (j' j : Fin (M.size c)) : rootConst c j' j = 0 := by
  unfold rootConst
  rw [R.rootWeight_sum laws']
  have he : M.unit c j' j = R.prod (M.blockUnit c) (M.unit c j' j) := by
    rw [M.blockUnit_prod_unit]; simp
  rw [he, R.centralExpect_prod_central laws' (M.blockUnit_central c), R.prod_assoc laws']
  unfold RecordDatum.readOf
  rw [laws'.reading_mul _ _ (M.blockUnit_central c)
    (R.isCentral_prod laws' (R.centralExpect_central laws' _) laws'.root_central)]
  have := h₀ c hc
  unfold RecordDatum.readOf at this
  rw [this, zero_mul]

end WordLines

end SymPlGH.Evaluation.Odd.Record
