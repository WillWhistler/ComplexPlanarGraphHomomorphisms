module

public import SymPlGH.Paper.OddMomentSharp.C.Computable
public import SymPlGH.Paper.OddMomentSharp.C.StableIndex

/-!
# The stable index of Theorem 43.9 as a bound of the pair theorem

`PairStableBound idx` asks, for every pair setup bounded by the integers `(n, p, k, d_G, cnt)`, for an index at most
`idx (n, p, k, d_G, cnt)` that is stable for the length function `dGl n d_G`, the spans being taken on the products
`R̄_i R_j` of all the remainders of the setup, the unit among them. This file proves it for the bound of Lemma 43.8
at the numbers of Theorem 43.9 (`pairStableBound_paperIdx`): at one generator (`n = 1`), no numbering (`k ≤ 1`) and a
generator of dimension at most `p ≥ 1`, the index is at most `ϱ + β = (4 p n_Z)² + β`, with `β` the depth of the tree
on `2 (dim exw)²` variables with the degree bounds `len_(ϱ+j+1)` at the prescribed length `d_G`
(`oddMomentDepth`). Away from these integers the bound is the library's (`libIdx`).

The remainders of the setup are indexed by `Option (Finset Γ × Bool)`: the unit at `none`, and `L^ε P_S` for a set
`S` of generators and `ε ∈ {0, 1}`. At one generator these are five objects, the unit twice (at `none` and at
`(∅, 0)`), against the four remainders of Theorem 43.9 (the empty string and the colour wire, each followed or not by
one further wire). The repeated unit has dimension at most `k ≤ 1`, and each of the five has dimension at most
`p · p²` (`card_rem_le_cube`), so the sum of the dimensions is at most `5 p³ ≤ 4 p n_Z = 8 p³`
(`five_mul_cube_le`): the bound `ϱ ≤ (4 p n_Z)²` holds with the unit counted twice
(`sum_card_ofBimFunctor_le_rhoBound`), and the printed bound needs no change.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.OddMomentSharp

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.CompactOpening SymPlGH.ComplexDagger SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Words
open SymPlGH.Decision.Spaces.Sharp SymPlGH.Decision.Spaces.Pair SymPlGH.Decision.Spaces.Fibres
open SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Compile SymPlGH.Decision.Compile.Bal
open SymPlGH.Algorithm.Language SymPlGH.Decision.Bounded
open SymPlGH.Paper.OddMomentBounds

attribute [local instance] karoubiLinear
attribute [local instance] IdempotentCompletion.monoidal
attribute [local instance] CompactOpening.karoubi_monoidal_preadditive
attribute [local instance] CompactOpening.karoubi_monoidal_linear

universe u v

/-! ### The bound -/

/-- **The depth `β` of the tree of Lemma 43.8 at the numbers of Theorem 43.9**, for a prescribed length `p` and the
order `m`: the largest length of a sequence on `2 (dim exw)²` variables with the degree bounds `len_(ϱ+j+1)`,
`ϱ = (4 m n_Z)²`. -/
def oddMomentDepth (p m : ℕ) : ℕ :=
  treeDepth (2 * exwDim m ^ 2) (fun j => oddMomentLen p (rhoBound m + (j + 1)))

theorem oddMomentDepth_eq (p m : ℕ) : oddMomentDepth p m = oddMomentTreeHeight p m - 1 := rfl

theorem oddMomentβ_eq_oddMomentDepth (T m : ℕ) : oddMomentβ T m = oddMomentDepth (preLen T m) m := rfl

/-- The integers `(n, p, k, d_G, cnt)` of Theorem 43.9: one generator, no numbering, a generator of positive
dimension. -/
def IsPaperSkel (y : SkelInts) : Prop := y.1 = 1 ∧ y.2.2.1 ≤ 1 ∧ 1 ≤ y.2.1

instance : DecidablePred IsPaperSkel := fun y => by unfold IsPaperSkel; infer_instance

/-- **The index `ϱ + β` of Lemma 43.8 at the numbers of Theorem 43.9**: `(4 p n_Z)² + β` for a generator of
dimension `p` and the prescribed length `d_G`. -/
def paperIdxOf (y : SkelInts) : ℕ := rhoBound y.2.1 + oddMomentDepth y.2.2.2.1 y.2.1

/-- **The bound of the stable index of Theorem 43.9**: `ϱ + β` at the integers of the theorem, the library's bound
elsewhere. -/
def paperIdx (y : SkelInts) : ℕ := if IsPaperSkel y then paperIdxOf y else libIdx y

/-- At the integers of Theorem 43.9 the bound is `ϱ + β = (4 m n_Z)² + β`, `β` the height of the tree. -/
theorem paperIdx_eq {T m : ℕ} (hm : 1 ≤ m) (cnt : ℕ) :
    paperIdx (1, m, 1, preLen T m, cnt) = rhoBound m + oddMomentβ T m :=
  ite_eq_left ⟨rfl, le_rfl, hm⟩

/-- The same bound with the first empty level `βpaper = β + 1` of the tree in the place of its depth. -/
def paperIdxβ (y : SkelInts) : ℕ :=
  if IsPaperSkel y then rhoBound y.2.1 + oddMomentTreeHeight y.2.2.2.1 y.2.1 else libIdx y

theorem paperIdxβ_eq {T m : ℕ} (hm : 1 ≤ m) (cnt : ℕ) :
    paperIdxβ (1, m, 1, preLen T m, cnt) = rhoBound m + βpaper T m :=
  ite_eq_left ⟨rfl, le_rfl, hm⟩

theorem paperIdx_le_paperIdxβ (y : SkelInts) : paperIdx y ≤ paperIdxβ y := by
  unfold paperIdx paperIdxβ paperIdxOf
  split_ifs
  · rw [oddMomentDepth_eq]; omega
  · exact le_rfl

/-- A bound of the stable index stays one when it is enlarged. -/
theorem PairStableBound.mono {idx idx' : SkelInts → ℕ} (h : ∀ y, idx y ≤ idx' y)
    (hidx : PairStableBound.{u, v} idx) : PairStableBound.{u, v} idx' := by
  intro C _ _ _ _ _ _ d K _ _ _ F G Λ Zl U Γ _ _ lt sums Pc hPD selfDual n p k hn hk hkp hp hz dG cnt
  obtain ⟨ia, ha, hst⟩ := hidx d G U lt sums Pc hPD selfDual n p k hn hk hkp hp hz dG cnt
  exact ⟨ia, ha.trans (h _), hst⟩

/-! ### The counts at one generator -/

/-- **A remainder at one generator, without a numbering, has dimension at most `p · p²`**: the bound
`max k (n z) · a^n k` at `n ≤ 1`, `k ≤ 1`, `a = p ≥ 1` and `z = p²`. -/
theorem dRm_le_cube {c p k : ℕ} (hc : c ≤ 1) (hk : k ≤ 1) (hp : 1 ≤ p) :
    max k (c * (p * p)) * (p ^ c * k) ≤ p * p * p := by
  have h1 : max k (c * (p * p)) ≤ p * p := by
    refine max_le (hk.trans (Nat.one_le_iff_ne_zero.2 (by positivity))) ?_
    calc c * (p * p) ≤ 1 * (p * p) := Nat.mul_le_mul_right _ hc
      _ = p * p := one_mul _
  have h2 : p ^ c * k ≤ p := by
    calc p ^ c * k ≤ p ^ 1 * 1 := Nat.mul_le_mul (Nat.pow_le_pow_right hp hc) hk
      _ = p := by ring
  calc _ ≤ p * p * p := Nat.mul_le_mul h1 h2

/-- The remainders at one generator are at most five: the unit and `L^ε P_S`. -/
theorem card_option_remIdx_le {Γ : Type} [Fintype Γ] (hn : Fintype.card Γ ≤ 1) :
    Fintype.card (Option (Finset Γ × Bool)) ≤ 5 := by
  rw [Fintype.card_option, Fintype.card_prod, Fintype.card_finset, Fintype.card_bool]
  have : 2 ^ Fintype.card Γ ≤ 2 ^ 1 := Nat.pow_le_pow_right (by omega) hn
  omega

/-- **Five remainders of dimension `p³` fit the bound `4 p n_Z = 8 p³`.** -/
theorem five_mul_cube_le (p : ℕ) : 5 * (p * p * p) ≤ remCount * remDim p := by
  unfold remCount remDim zDim
  have : p * (2 * p ^ 2) = 2 * (p * p * p) := by ring
  rw [this]; omega

section Setup

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}
  {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K} (G : BimFunctor d F)
  {Λ : Type} {Zl : Λ → C} (U : PairSetup d Zl) {Γ : Type} [Fintype Γ] [LinearOrder Γ] (lt : Γ → Λ)
  (sums : HasOrthSums d) (Pc : Γ → C) (selfDual : ∀ p, ExactPairing (Pc p) (Pc p))

/-- **The remainders of a setup with one generator and no numbering, and their duals, have dimension at most
`p³`**, the unit (at `none`) included. -/
theorem card_rem_le_cube {p k : ℕ} (hn : Fintype.card Γ ≤ 1) (hk : F.k ≤ k) (hk1 : k ≤ 1) (hp1 : 1 ≤ p)
    (hp : ∀ q, Fintype.card (G.obj (Pc q)).bim.ι ≤ p) (hz : ∀ l : Λ, Fintype.card (G.obj (Zl l)).bim.ι ≤ p * p)
    (i : Option (Finset Γ × Bool)) :
    Fintype.card (G.ranges.obj (rem (U.remObj lt sums Pc) i)).bim.ι ≤ p * p * p ∧
      Fintype.card (G.ranges.obj (U.dualRem lt sums Pc selfDual i)).bim.ι ≤ p * p * p :=
  ⟨(card_rem_le G U lt sums Pc hz hp hp1 hk i).trans (dRm_le_cube hn hk1 hp1),
    (card_dualRem_le G U lt sums Pc selfDual hz hp hp1 hk i).trans (dRm_le_cube hn hk1 hp1)⟩

/-- **The count `ϱ` of Theorem 43.9 bounds the ranges on all the products of two remainders** (Lemma 43.8): the
sum over all pairs `(i, j)` of remainders, the unit included, of the dimensions `dim R̄_i · dim R_j` of the matrix
representations of `End(R̄_i R_j)` is at most `(4 p n_Z)²`. -/
theorem sum_card_ofBimFunctor_le_rhoBound {p k : ℕ} (hn : Fintype.card Γ ≤ 1) (hk : F.k ≤ k) (hk1 : k ≤ 1)
    (hp1 : 1 ≤ p) (hp : ∀ q, Fintype.card (G.obj (Pc q)).bim.ι ≤ p)
    (hz : ∀ l : Λ, Fintype.card (G.obj (Zl l)).bim.ι ≤ p * p) :
    ∑ t : Option (Finset Γ × Bool) × Option (Finset Γ × Bool),
        Fintype.card (EndMatRep.ofBimFunctor G.ranges
          (U.dualRem lt sums Pc selfDual t.1 ⊗ rem (U.remObj lt sums Pc) t.2)).ι ≤ rhoBound p := by
  classical
  have h := sum_card_le_sq (R := U.remObj lt sums Pc) (dR := U.dualRem lt sums Pc selfDual)
    (fun t => EndMatRep.ofBimFunctor G.ranges (U.dualRem lt sums Pc selfDual t.1 ⊗ rem (U.remObj lt sums Pc) t.2))
    (fun _ => p * p * p) (fun i j => (EndMatRep.card_ofBimFunctor_tensor_le G.ranges _ _).trans
      (Nat.mul_le_mul (card_rem_le_cube G U lt sums Pc selfDual hn hk hk1 hp1 hp hz i).2
        (card_rem_le_cube G U lt sums Pc selfDual hn hk hk1 hp1 hp hz j).1))
  refine h.trans ?_
  rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
  unfold rhoBound
  refine Nat.pow_le_pow_left ?_ 2
  exact (Nat.mul_le_mul_right _ (card_option_remIdx_le hn)).trans (five_mul_cube_le p)

end Setup

/-! ### The bridge -/

/-- The states per letter at one generator with `p²`-dimensional central letters and no numbering fit the
exchangeable wire: `max 1 (2 p⁴ k) ≤ 1 + n_Z + n_Z²`. -/
theorem dP0_le_exwDim {p k : ℕ} (hk : k ≤ 1) : dP0 1 (p * p) k ≤ exwDim p := by
  unfold dP0 dDl exwDim zDim
  refine max_le (by omega) ?_
  have h1 : (1 + 1 * 1) * (p * p * (p * p)) * k ≤ (1 + 1 * 1) * (p * p * (p * p)) * 1 := Nat.mul_le_mul_left _ hk
  have h2 : (2 * p ^ 2) ^ 2 = 4 * (p * p * (p * p)) := by ring
  rw [h2]; omega

/-- **The stable index of Theorem 43.9 is a bound of the pair theorem** (Lemma 43.8 at the numbers
of Theorem 43.9): every pair setup with one generator of dimension at most `p ≥ 1`, central letters
of dimension at most `p²`
and no numbering has, for every prescribed length `d_G`, a stable index at most `(4 p n_Z)² + β` for the length
function `G` of the theorem, on the products of all of its remainders; at other integers the library's bound holds. -/
theorem pairStableBound_paperIdx : PairStableBound.{u, v} paperIdx := by
  intro C _ _ _ _ _ _ d K _ _ _ F G Λ Zl U Γ _ _ lt sums Pc hPD selfDual n p k hn hk hkp hp hz dG cnt
  classical
  by_cases hy : IsPaperSkel (n, p, k, dG, cnt)
  · have he : paperIdx (n, p, k, dG, cnt) = rhoBound p + (oddMomentTreeHeight dG p - 1) := ite_eq_left hy
    rw [he]
    obtain ⟨hn1, hk1, hp1⟩ := hy
    simp only at hn1 hk1 hp1
    subst hn1
    obtain ⟨hD, -, -, hunitk⟩ := pair_dims_le G U lt sums Pc selfDual (n := 1) (a := p) (z := p * p) hn hk hp1
      (Nat.one_le_iff_ne_zero.2 (by positivity)) hp hz
    obtain ⟨J, hJ⟩ := exists_jointRead (U.pairLetters lt sums) (fun X => rangeRowState X (U.rows X.obj.X))
      (range_finiteDimensional d.toComplexDagger U.fin) (U.letter_conjugateCups lt sums) (U.letter_exchanged lt sums)
      (p := dP0 1 (p * p) k) (finrank_states_le_pos G.ranges (U.letter lt sums) hD hunitk)
    have hJk : J.a ≤ 1 := (hJ.trans (finrank_unit_le G.ranges hunitk)).trans (Nat.mul_le_mul hk1 hk1)
    have hP := dP0_le_exwDim (p := p) hk1
    have hK : J.a * (2 * dP0 1 (p * p) k * dP0 1 (p * p) k) ≤ 2 * exwDim p ^ 2 := by
      calc J.a * (2 * dP0 1 (p * p) k * dP0 1 (p * p) k) ≤ 1 * (2 * exwDim p * exwDim p) :=
            Nat.mul_le_mul hJk (Nat.mul_le_mul (Nat.mul_le_mul_left _ hP) hP)
        _ = 2 * exwDim p ^ 2 := by ring
    obtain ⟨a, ha, hQ, hS⟩ := exists_stable_interval_oddMoment (R := U.remObj lt sums Pc)
      (range_finiteDimensional d.toComplexDagger U.fin) (U.dualRem lt sums Pc selfDual) dualD (U.pairD lt sums)
      wlen_dualD J SymPlGH.Tensor.Symmetry.fixedTensorsStatement dG p
      (fun t => EndMatRep.ofBimFunctor G.ranges (U.dualRem lt sums Pc selfDual t.1 ⊗ rem (U.remObj lt sums Pc) t.2))
      (sum_card_ofBimFunctor_le_rhoBound G U lt sums Pc selfDual hn hk hk1 hp1 hp hz)
      (jcoordEmb J.n J.n_le hK) le_rfl
    refine ⟨a, ha, ?_⟩
    unfold StableIndexAt
    rw [dGl_one]
    exact ⟨hQ, hS⟩
  · have he : paperIdx (n, p, k, dG, cnt) = libIdx (n, p, k, dG, cnt) := ite_eq_right hy
    rw [he]
    exact pairStableBound_libIdx d G U lt sums Pc hPD selfDual n p k hn hk hkp hp hz dG cnt

/-- **The stable index of Theorem 43.9 with the first empty level of the tree**: the bound `ϱ + βpaper` of the
statement, `βpaper = β + 1`. -/
theorem pairStableBound_paperIdxβ : PairStableBound.{u, v} paperIdxβ :=
  PairStableBound.mono paperIdx_le_paperIdxβ pairStableBound_paperIdx

/-- **The bounded pair theorem at the stable index of Theorem 43.9** (Theorem 43.9, Lemma 43.8): `PairShapeDataC`
with comparison words of at most `n + 2` letters and the stable index bounded by `ϱ + β` at one generator without a
numbering. -/
theorem pair_shapeDataC_paper : PairShapeDataC.{u, v} (pairNormAtIdx paperIdx) (pairBndAtIdx paperIdx) :=
  pair_shapeDataC_of_stableBound paperIdx pairStableBound_paperIdx

/-! ### Computability -/

section Comp

open SymPlGH.Algorithm

theorem isPaperSkel_primrecPred : PrimrecPred IsPaperSkel := by
  have p1 : Primrec fun y : SkelInts => y.1 := Primrec.fst
  have pp : Primrec fun y : SkelInts => y.2.1 := Primrec.fst.comp Primrec.snd
  have pk : Primrec fun y : SkelInts => y.2.2.1 := Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  exact (Primrec.eq.comp p1 (Primrec.const 1)).and
    ((Primrec.nat_le.comp pk (Primrec.const 1)).and (Primrec.nat_le.comp (Primrec.const 1) pp))

theorem paperIdxOf_computable : Computable paperIdxOf := by
  have pp : Primrec fun y : SkelInts => y.2.1 := Primrec.fst.comp Primrec.snd
  have pd : Primrec fun y : SkelInts => y.2.2.2.1 :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  have ht : Computable fun y : SkelInts => oddMomentTreeHeight y.2.2.2.1 y.2.1 :=
    oddMomentTreeHeight_computable.comp pd.to_comp pp.to_comp
  exact (Primrec.nat_add.to_comp.comp (rhoBound_primrec.comp pp).to_comp
    (Primrec.nat_sub.to_comp.comp ht (Computable.const 1))).of_eq fun y => rfl

/-- **The bound of the stable index of Theorem 43.9 is computable.** -/
theorem paperIdx_computable : Computable paperIdx :=
  (Computable.cond isPaperSkel_primrecPred.decide.to_comp paperIdxOf_computable libIdx_computable).of_eq
    fun y => by unfold paperIdx; by_cases h : IsPaperSkel y <;> simp [h]

end Comp

end SymPlGH.Paper.OddMomentSharp
