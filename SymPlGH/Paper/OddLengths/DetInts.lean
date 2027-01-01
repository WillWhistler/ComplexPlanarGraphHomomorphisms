module

public import SymPlGH.Paper.OddLengths.Realization
public import SymPlGH.Decision.Compile.Bal.OddCol.DetGenAll

/-!
# The integers of the generators at the sum of the corners, at any admissible lengths

The bounds `detGsN`, `detMg`, `detD0`, `detE0` of the library on the generators at the sum of the corners of the
detector setups, with the lengths of the loop calculus as a parameter `Λ : OddLengths`:

* `oddD0WL`, `detDFL`, `detML`, `detMgL`, `detD0L`, `detE0AtL`, `detE0L`, `detGsNL`: the same formulas with
  `oddWL Λ`, `oddWoL Λ`, `oddD0L Λ`, `Λ.side` and `Λ.word` in place of `oddW`, `oddWo`, `oddD0`, `ruleLen` and
  `inStrLen`; computable when `Λ` is valid (`detBoundsL_computable`);
* `exists_detGenAllL`: every map of bounded length at the sum of the corners has a bounded expression in a listed
  family of generators, within these bounds.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Compile.Bal.OddCol

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.CompactOpening SymPlGH.ComplexDagger
open SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Pair SymPlGH.Decision.Spaces.Words
open SymPlGH.Decision.Spaces.Graded SymPlGH.Decision.Loops SymPlGH.Decision.Loops.Cut
open SymPlGH.Decision.Compile.Bal.Graded SymPlGH.Evaluation.Odd.Chains SymPlGH.Tensor.Symmetry
open SymPlGH.Algorithm SymPlGH.Algorithm.Language

attribute [local instance] karoubiLinear
attribute [local instance] IdempotentCompletion.monoidal
attribute [local instance] CompactOpening.karoubi_monoidal_preadditive
attribute [local instance] CompactOpening.karoubi_monoidal_linear

universe u v

variable (Λ : OddLengths)

/-- **The largest total word length of the memberships of a graded realization whose presented objects have
summands of at most `W = oddWL Λ k ℓ a` leaves**, at generators of at most `t` leaves: `oddD0L Λ` with the one
bound `W` in place of the bounds of the wraps, of the objects `B_r` and of the objects `A_Z`: the outside actions and
the second cups `3W + 1`, the wraps of the generators `W t`, the checks (8) `2W + 2W^{Λ.side}`, the overlap
comparisons `2 (1 + redB(oddWoL Λ) W^{oddWoL Λ} W) + W^{oddWoL Λ}` and the range projections of the input letters
`2W + W^{Λ.word}`. -/
def oddD0WL (k ℓ a t : ℕ) : ℕ :=
  max (3 * Loops.Cut.oddWL Λ k ℓ a + 1) (max (Loops.Cut.oddWL Λ k ℓ a * t)
    (max (2 * Loops.Cut.oddWL Λ k ℓ a + 2 * Loops.Cut.oddWL Λ k ℓ a ^ Λ.side k ℓ)
      (max (2 * (1 + Loops.Cut.redB (Loops.Cut.oddWoL Λ k ℓ) *
          (Loops.Cut.oddWL Λ k ℓ a ^ Loops.Cut.oddWoL Λ k ℓ * Loops.Cut.oddWL Λ k ℓ a)) +
          Loops.Cut.oddWL Λ k ℓ a ^ Loops.Cut.oddWoL Λ k ℓ)
        (2 * Loops.Cut.oddWL Λ k ℓ a + Loops.Cut.oddWL Λ k ℓ a ^ Λ.word k ℓ))))

/-- **The word length of the memberships at generators of at most `t` leaves**: the largest of
the fixed bound `dF` of the prescribed pairs, `oddD0WL Λ k ℓ a t` and `oddD0L Λ k ℓ a t`. -/
def detDFL (k ℓ a dF t : ℕ) : ℕ := max dF (max (oddD0WL Λ k ℓ a t) (Loops.Cut.oddD0L Λ k ℓ a t))

/-- **The bound on the stable length at the sum of the corners**: `sumM` at the integers
`(n + k, k (p³ + 1), k)` of the sum, for the word-length function `detDFL Λ k ℓ a dF` of the memberships at the leaves
`m + c` of the generators. -/
def detML (n p k ℓ a dF : ℕ) : ℕ := Bounded.sumM (n + k) (k * (p ^ 3 + 1)) k (detDFL Λ k ℓ a dF) (detC n k)

/-- **The bound on the leaves of the generators at the sum of the corners**: `M + c`. -/
def detMgL (n p k ℓ a dF : ℕ) : ℕ := detML Λ n p k ℓ a dF + detC n k

/-- **The bound on the word length of the memberships at the sum of the corners**: `detDFL Λ` at the leaves
`M + c` of the generators. -/
def detD0L (n p k ℓ a dF : ℕ) : ℕ := detDFL Λ k ℓ a dF (detMgL Λ n p k ℓ a dF)

/-- **The expression bound at the sum of the corners at a stable length `m`**:
`sharpBound` with at most `blockBound (n + k)` blocks on words of at most `e` leaves, the word length
`d₀ = detDFL Λ k ℓ a dF (m + c)`, the dimension bound `pairN` of the Hom spaces between normal words of total symmetric
suffix length `2 + (e + 1) d₀`, and the expression bound `symEsU p₀ m (3 + (e + 1) d₀ + (m + 1))` of the symmetric
maps. -/
def detE0AtL (n p k ℓ a dF m : ℕ) : ℕ :=
  Spaces.Graded.sharpBound (Spaces.Pair.PairSetup.blockBound (n + k)) (detE n k)
    (detDFL Λ k ℓ a dF (m + detC n k))
    (Spaces.Graded.pairN k
      (max (Bounded.pDl (n + k) (k * (p ^ 3 + 1))) (Bounded.pRm (n + k) (k * (p ^ 3 + 1)) k))
      (2 + (detE n k + 1) * detDFL Λ k ℓ a dF (m + detC n k)))
    (Spaces.Graded.symEsU (Bounded.pP0 (n + k) (k * (p ^ 3 + 1)) k) m
      (3 + (detE n k + 1) * detDFL Λ k ℓ a dF (m + detC n k) + (m + 1)))

/-- **The expression bound at the sum of the corners**: the largest `detE0AtL Λ` over the stable lengths `m ≤ M` (the
expression bound of the symmetric maps need not be monotone in `m`). -/
def detE0L (n p k ℓ a dF : ℕ) : ℕ := Bounded.maxEnum .nat (detE0AtL Λ n p k ℓ a dF) (detML Λ n p k ℓ a dF)

/-- **The bound on the number of generators at the sum of the corners**: the swaps and the
passages, the blocks and the maps `b` over at most `pNl n` remainders, the two cups and the listed states, at most
`(k² + 1) p₀^j` of them on each of the right-nested words of length `j ≤ M`. -/
def detGsNL (n p k ℓ a dF : ℕ) : ℕ :=
  6 + 2 * Bounded.pNl n + Bounded.pNl n * (Bounded.pNl n * Spaces.Pair.PairSetup.blockBound (n + k)) +
    Bounded.pNl n * (Bounded.pNl n * Bounded.pNb (n + k) (k * (p ^ 3 + 1)) k) +
    (k * k + 1) * (2 ^ (detML Λ n p k ℓ a dF + 1) * Bounded.pP0 (n + k) (k * (p ^ 3 + 1)) k ^ detML Λ n p k ℓ a dF)


/-! ### Computability -/

section Comp

variable {Λ} (hΛ : Λ.Valid)

include hΛ

theorem oddD0WL_primrec' {α : Type} [Primcodable α] {fk fl fa ft : α → ℕ} (hk : Primrec fk) (hl : Primrec fl)
    (ha : Primrec fa) (ht : Primrec ft) : Primrec fun x => oddD0WL Λ (fk x) (fl x) (fa x) (ft x) := by
  unfold oddD0WL
  have hW := (Loops.Cut.oddWL_primrec' hΛ) hk hl ha
  have hWo := (Loops.Cut.oddWoL_primrec' hΛ) hk hl
  exact Primrec.nat_max.comp (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 3) hW) (Primrec.const 1))
    (Primrec.nat_max.comp (Primrec.nat_mul.comp hW ht)
      (Primrec.nat_max.comp (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) hW)
          (Primrec.nat_mul.comp (Primrec.const 2) (primrec₂_natPow.comp hW ((Loops.Cut.OddLengths.Valid.side_primrec'
              hΛ) hk hl))))
        (Primrec.nat_max.comp (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2)
            (Primrec.nat_add.comp (Primrec.const 1) (Primrec.nat_mul.comp (Loops.Cut.redB_primrec' hWo)
              (Primrec.nat_mul.comp (primrec₂_natPow.comp hW hWo) hW))))
            (primrec₂_natPow.comp hW hWo))
          (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) hW)
            (primrec₂_natPow.comp hW ((Loops.Cut.OddLengths.Valid.word_primrec' hΛ) hk hl))))))

/-- The word-length function `detDFL Λ k ℓ a dF` of the memberships. -/
theorem detDL_primrec : Primrec₂ fun (x : DetInts) (t : ℕ) => detDFL Λ x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2 t := by
  unfold detDFL
  exact (Primrec.nat_max.comp (pr_dF.comp Primrec.fst) (Primrec.nat_max.comp
    ((oddD0WL_primrec' hΛ) (pr_dk.comp Primrec.fst) (pr_dl.comp Primrec.fst) (pr_da.comp Primrec.fst) Primrec.snd)
    ((Loops.Cut.oddD0L_primrec' hΛ) (pr_dk.comp Primrec.fst) (pr_dl.comp Primrec.fst) (pr_da.comp Primrec.fst)
      Primrec.snd))).to₂

/-- The sequence of the stable lengths at the sum. -/
theorem detSeqL_primrec : Primrec₂ fun (x : DetInts) (j : ℕ) =>
    Bounded.sharpSeq (Bounded.sumGl (x.1 + x.2.2.1) (detDFL Λ x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2)
      (detC x.1 x.2.2.1)) j :=
  sharpSeq_primrec₂' (sumGl_primrec' pr_dn' detC_primrec (detDL_primrec hΛ))

/-- **The height of the tree of exponent vectors at the sum is computable**. -/
theorem detTreeL_computable : Computable fun x : DetT.denote =>
    SymPlGH.Decision.Bounds.treeHeight
      (2 * (x.2.2.1 * x.2.2.1 + 1) * Bounded.pP0 (x.1 + x.2.2.1) (x.2.2.1 * (x.2.1 ^ 3 + 1)) x.2.2.1 *
        Bounded.pP0 (x.1 + x.2.2.1) (x.2.2.1 * (x.2.1 ^ 3 + 1)) x.2.2.1)
      (fun j => Bounded.sharpSeq (Bounded.sumGl (x.1 + x.2.2.1) (detDFL Λ x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2)
        (detC x.1 x.2.2.1)) (Bounded.pRQ (x.1 + x.2.2.1) (x.2.2.1 * (x.2.1 ^ 3 + 1)) x.2.2.1 + (j + 1))) := by
  have hp0 := Bounded.pP0_primrec' pr_dn' pr_dp' pr_dk
  have hrq := Bounded.pRQ_primrec' pr_dn' pr_dp' pr_dk
  have hK : Computable fun x : DetT.denote =>
      2 * (x.2.2.1 * x.2.2.1 + 1) * Bounded.pP0 (x.1 + x.2.2.1) (x.2.2.1 * (x.2.1 ^ 3 + 1)) x.2.2.1 *
        Bounded.pP0 (x.1 + x.2.2.1) (x.2.2.1 * (x.2.1 ^ 3 + 1)) x.2.2.1 :=
    (Primrec.nat_mul.comp (Primrec.nat_mul.comp (Primrec.nat_mul.comp (Primrec.const 2)
      (Primrec.nat_add.comp (Primrec.nat_mul.comp pr_dk pr_dk) (Primrec.const 1))) hp0) hp0).to_comp
  have hB : Computable₂ fun (x : DetT.denote) (j : ℕ) =>
      Bounded.sharpSeq (Bounded.sumGl (x.1 + x.2.2.1) (detDFL Λ x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2)
        (detC x.1 x.2.2.1)) (Bounded.pRQ (x.1 + x.2.2.1) (x.2.2.1 * (x.2.1 ^ 3 + 1)) x.2.2.1 + (j + 1)) :=
    ((detSeqL_primrec hΛ).comp Primrec.fst (Primrec.nat_add.comp (hrq.comp Primrec.fst)
      (Primrec.nat_add.comp Primrec.snd (Primrec.const 1)))).to_comp
  exact SymPlGH.Decision.Bounds.treeHeight_computable (σ := DetT) _ _ hK hB

/-- **The bound on the stable length at the sum is computable**. -/
theorem detML_computable :
    Computable fun x : DetInts => detML Λ x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2 := by
  have hA : Computable fun x : DetInts =>
      Bounded.sumA (x.1 + x.2.2.1) (x.2.2.1 * (x.2.1 ^ 3 + 1)) x.2.2.1
        (detDFL Λ x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2) (detC x.1 x.2.2.1) :=
    Primrec.nat_add.to_comp.comp (Bounded.pRQ_primrec' pr_dn' pr_dp' pr_dk).to_comp (detTreeL_computable hΛ)
  exact ((detSeqL_primrec hΛ).to_comp.comp Computable.id hA).of_eq fun _ => rfl

/-! ### The four bounds -/

theorem detMgL_computable :
    Computable fun x : DetInts => detMgL Λ x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2 :=
  (Primrec.nat_add.to_comp.comp (detML_computable hΛ) detC_primrec.to_comp).of_eq fun _ => rfl

theorem detD0L_computable :
    Computable fun x : DetInts => detD0L Λ x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2 :=
  ((detDL_primrec hΛ).to_comp.comp Computable.id (detMgL_computable hΛ)).of_eq fun _ => rfl

/-- The expression bound at a stable length `m` is computable in `((n, p, k, ℓ, a, dF), m)`. -/
theorem detE0AtL_computable : Computable fun y : DetInts × ℕ =>
    detE0AtL Λ y.1.1 y.1.2.1 y.1.2.2.1 y.1.2.2.2.1 y.1.2.2.2.2.1 y.1.2.2.2.2.2 y.2 := by
  have hx : Primrec fun y : DetInts × ℕ => y.1 := Primrec.fst
  have hm : Primrec fun y : DetInts × ℕ => y.2 := Primrec.snd
  have hn' := pr_dn'.comp hx
  have hp' := pr_dp'.comp hx
  have hk := pr_dk.comp hx
  have he := detE_primrec.comp hx
  have hd₀ := (detDL_primrec hΛ).comp hx (Primrec.nat_add.comp hm (detC_primrec.comp hx))
  have hed := Primrec.nat_mul.comp (Primrec.nat_add.comp he (Primrec.const 1)) hd₀
  have hN := pairN_primrec' hk (Primrec.nat_max.comp (Bounded.pDl_primrec' hn' hp' hk)
    (Bounded.pRm_primrec' hn' hp' hk)) (Primrec.nat_add.comp (Primrec.const 2) hed)
  have hL := Primrec.nat_add.comp (Primrec.nat_add.comp (Primrec.const 3) hed)
    (Primrec.nat_add.comp hm (Primrec.const 1))
  have hEs := Spaces.Graded.symEsU_computable.comp ((Bounded.pP0_primrec' hn' hp' hk).to_comp.pair
    (hm.to_comp.pair hL.to_comp))
  exact (sharpBound_primrec.to_comp.comp ((Bounded.blockBound_primrec.comp hn').to_comp.pair
    (he.to_comp.pair (hd₀.to_comp.pair (hN.to_comp.pair hEs))))).of_eq fun _ => rfl

theorem detE0L_computable :
    Computable fun x : DetInts => detE0L Λ x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2 := by
  have h := Bounded.maxEnum_computable (α := DetInts) .nat
    (f := fun x m => detE0AtL Λ x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2 m) (detE0AtL_computable hΛ)
    (detML_computable hΛ)
  exact h.of_eq fun _ => rfl

theorem detGsNL_computable :
    Computable fun x : DetInts => detGsNL Λ x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2 := by
  have hx : Primrec fun y : DetInts × ℕ => y.1 := Primrec.fst
  have hM : Primrec fun y : DetInts × ℕ => y.2 := Primrec.snd
  have hn := pr_dn.comp hx
  have hn' := pr_dn'.comp hx
  have hp' := pr_dp'.comp hx
  have hk := pr_dk.comp hx
  have hNl := Bounded.pNl_primrec' hn hp' hk
  have hNb := Bounded.pNb_primrec' hn' hp' hk
  have hp0 := Bounded.pP0_primrec' hn' hp' hk
  have hbb := Bounded.blockBound_primrec.comp hn'
  have hG : Primrec fun y : DetInts × ℕ =>
      6 + 2 * Bounded.pNl y.1.1 + Bounded.pNl y.1.1 * (Bounded.pNl y.1.1 *
        Spaces.Pair.PairSetup.blockBound (y.1.1 + y.1.2.2.1)) +
      Bounded.pNl y.1.1 * (Bounded.pNl y.1.1 *
        Bounded.pNb (y.1.1 + y.1.2.2.1) (y.1.2.2.1 * (y.1.2.1 ^ 3 + 1)) y.1.2.2.1) +
      (y.1.2.2.1 * y.1.2.2.1 + 1) * (2 ^ (y.2 + 1) *
        Bounded.pP0 (y.1.1 + y.1.2.2.1) (y.1.2.2.1 * (y.1.2.1 ^ 3 + 1)) y.1.2.2.1 ^ y.2) :=
    Primrec.nat_add.comp (Primrec.nat_add.comp (Primrec.nat_add.comp (Primrec.nat_add.comp (Primrec.const 6)
      (Primrec.nat_mul.comp (Primrec.const 2) hNl)) (Primrec.nat_mul.comp hNl (Primrec.nat_mul.comp hNl hbb)))
      (Primrec.nat_mul.comp hNl (Primrec.nat_mul.comp hNl hNb)))
      (Primrec.nat_mul.comp (Primrec.nat_add.comp (Primrec.nat_mul.comp hk hk) (Primrec.const 1))
        (Primrec.nat_mul.comp (primrec₂_natPow.comp (Primrec.const 2) (Primrec.nat_add.comp hM (Primrec.const 1)))
          (primrec₂_natPow.comp hp0 hM)))
  exact (hG.to_comp.comp (Computable.id.pair (detML_computable hΛ))).of_eq fun _ => rfl

/-- **The bounds of the generators at the sum of the corners are computable**: the number of
generators `detGsNL Λ`, their leaves `detMgL Λ`, the word length `detD0L Λ` of the memberships and the expression
bound `detE0L Λ`, as functions of `(n, p, k, ℓ, a, dF)`. -/
theorem detBoundsL_computable :
    Computable (fun x : DetInts => detGsNL Λ x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2) ∧
      Computable (fun x : DetInts => detMgL Λ x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2) ∧
      Computable (fun x : DetInts => detD0L Λ x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2) ∧
      Computable (fun x : DetInts => detE0L Λ x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2) :=
  ⟨(detGsNL_computable hΛ), (detMgL_computable hΛ), (detD0L_computable hΛ), (detE0L_computable hΛ)⟩

end Comp

/-- The word length of the memberships grows with the leaves of the generators. -/
theorem oddD0WL_mono (k ℓ a : ℕ) {t t' : ℕ} (h : t ≤ t') : oddD0WL Λ k ℓ a t ≤ oddD0WL Λ k ℓ a t' := by
  unfold oddD0WL
  exact max_le_max le_rfl (max_le_max (Nat.mul_le_mul_left _ h) le_rfl)

theorem detDFL_mono {k ℓ a dF t t' : ℕ} (h : t ≤ t') : detDFL Λ k ℓ a dF t ≤ detDFL Λ k ℓ a dF t' := by
  unfold detDFL
  exact max_le_max le_rfl (max_le_max ((oddD0WL_mono Λ) k ℓ a h) ((oddD0L_mono Λ) h))

/-- **The word length of the memberships at a uniform presentation bound is the bound of the listed membership maps**:
`oddD0WL Λ` is the word bound `memD0` of the membership maps of a graded table whose presented objects have summands
of at most `oddWL Λ k ℓ a` leaves, whose legal rules have left sides of at most `Λ.side k ℓ` letters and whose input
letters have strings of at most `Λ.word k ℓ` letters. -/
theorem oddD0WL_eq_memD0 (k ℓ a t : ℕ) :
    oddD0WL Λ k ℓ a t = memD0 (Loops.Cut.oddWL Λ k ℓ a) (Λ.side k ℓ) (Λ.word k ℓ) t := rfl

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C} (Od : OddDetectorData d)
  (rows : ∀ X : C, d.toComplexDagger.RowState X) (fin : ∀ X Y : C, FiniteDimensional ℂ (X ⟶ Y))
  (Q : CentralDuals Od.R.tcRangeCentralLetters)
  (sums : ∀ (n : ℕ) (A : Fin n → C), ∃ (X : C) (O : OrthDecomp d X n A), ∀ j x, (Od.Xs x).Natural (O.ι j))
  (Us : UnitSplit (naturalDagger Od.Xs))
  {ι : Type} [Fintype ι] (a : ι → Fin Us.m) [∀ c, Fact (UnitProj (naturalDagger Od.Xs) (Us.o (a c)))]
  (hs : ∀ c, SimpleUnit (tcDagger Od.Xs Od.gens) (tcUnit (Us.o (a c))))
  (hsep : CornerSep fun c => tcUnit (gens := Od.gens) (Us.o (a c)))

/-- **Every map of bounded length at the sum of the corners of the detector setups has a bounded expression in a
listed family of generators**. The word length of the memberships at
generators of at most `t` leaves, `detDFL Λ k ℓ a dF t`, the larger of the fixed bound `dF` of the prescribed pairs
and of the membership lengths `oddD0WL Λ`, `oddD0L Λ`, and the offset `c` of the leaves are fixed first. The bounded
sharp data at the sum (`Bounded.exists_sumGenAll`, through `exists_sumSharp` and `genAll_sharpData_units`) then give a
stable length `m`, generators of at most `mg = m + c` leaves and `d₀ = detDFL Λ k ℓ a dF mg`. The number of
generators, `mg`, `d₀` and the expression size `E₀` are bounded by the computable functions `detGsNL Λ`, `detMgL Λ`,
`detD0L Λ` and `detE0L Λ` of the chain count `n`, the realized sizes `p` and `k`, the cutoff `ℓ`, the chain length `a`
and `dF`. -/
theorem exists_detGenAllL {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K} (G₀ : BimFunctor d F)
    {n p k : ℕ} (hn : Fintype.card Od.Γ ≤ n) (hkF : F.k ≤ k) (hι : Fintype.card ι ≤ k) (hkp : k ≤ p)
    (hw : ∀ c (w : List Od.Γ), Fintype.card ((tcRealization Od G₀).ranges.obj
      (cmpRange (tcUnit (Us.o (a c))) (listObj (fun q => incl (tcDagger Od.Xs Od.gens) (Od.chainTc q).obj) w))).bim.ι ≤
        p ^ w.length * k)
    (ℓ a' dF : ℕ) :
    ∃ (Gs : List (Σ X Y : Word (Bool ⊕ (Finset Od.Γ × Bool)),
        real (gl (detR Od rows fin Q sums Us a hs hsep) (detD Od rows fin Q sums Us a hs hsep)) X ⟶
          real (gl (detR Od rows fin Q sums Us a hs hsep) (detD Od rows fin Q sums Us a hs hsep)) Y))
      (E₀ d₀ mg : ℕ),
      GenAll (DaggerKaroubi.monoidalDagger (symDagger (tcDagger Od.Xs Od.gens) (oSum fun c => tcUnit (Us.o (a c)))))
        (detR Od rows fin Q sums Us a hs hsep) (detD Od rows fin Q sums Us a hs hsep) (listedGens Gs) E₀ d₀ ∧
      (∀ g ∈ Gs, wleaves g.1 + wleaves g.2.1 ≤ mg) ∧ oddD0L Λ k ℓ a' mg ≤ d₀ ∧ oddD0WL Λ k ℓ a' mg ≤ d₀ ∧ dF ≤ d₀ ∧
      Gs.length ≤ detGsNL Λ n p k ℓ a' dF ∧ mg ≤ detMgL Λ n p k ℓ a' dF ∧ d₀ ≤ detD0L Λ n p k ℓ a' dF ∧
        E₀ ≤ detE0L Λ n p k ℓ a' dF ∧
      (haveI : Fact (UnitProj (tcDagger Od.Xs Od.gens) (oSum fun c => tcUnit (gens := Od.gens) (Us.o (a c)))) :=
          ⟨unitProj_oSum (fun _ => Fact.out) fun _ _ hne => hsep.orth hne⟩;
        SumSharpCov (tcDagger Od.Xs Od.gens) (fun c => tcUnit (gens := Od.gens) (Us.o (a c))) hsep
          (tc_finiteDimensional fin) (tc_hasOrthSums sums) (detU Od rows fin Q Us a hs) id (tcChain Od) n p k mg Gs) := by
  classical
  have : Fact (UnitProj (tcDagger Od.Xs Od.gens) (oSum fun c => tcUnit (gens := Od.gens) (Us.o (a c)))) :=
    ⟨unitProj_oSum (fun c => Fact.out) fun _ _ hne => hsep.orth hne⟩
  have hZ : ∀ c x, lact (unitK (tcDagger Od.Xs Od.gens) (tcUnit (gens := Od.gens) (Us.o (a c)))) (Od.R.letter x) =
      ract (unitK (tcDagger Od.Xs Od.gens) (tcUnit (gens := Od.gens) (Us.o (a c)))) (Od.R.letter x) :=
    fun c x => Od.letter_lact x
  have hc : Bounded.pE (n + k) + 4 ≤ detC n k := by unfold detC detE; omega
  -- the generators at the sum, the word length and the offset fixed first
  obtain ⟨m, Gs, hm, hall, hlv, hlen, hAt⟩ := Bounded.exists_sumGenAll (tcDagger Od.Xs Od.gens)
    (fun c => tcUnit (gens := Od.gens) (Us.o (a c))) hsep (tcRowState rows) (tc_finiteDimensional fin)
    (tc_hasOrthSums sums) ((tcRealization Od G₀).ranges.restrictFull
      (SymRange (tcDagger Od.Xs Od.gens) (oSum fun c => tcUnit (gens := Od.gens) (Us.o (a c))))) hZ
    (detU Od rows fin Q Us a hs) id (tcChain Od) Od.pair
    (fun q => (frobeniusConjugate (Od.chainTc q)).exactPairing) hn hkF hι hw
    (fun c => Od.letter_card_leE (tcRealization Od G₀) (hw c) hkp) (detDFL Λ k ℓ a' dF) hc
  -- `mg = m + c`, `d₀ = oddD0L Λ k ℓ a mg`, and the bounds over the stable lengths `m ≤ detML Λ`
  refine ⟨Gs, detE0AtL Λ n p k ℓ a' dF m, detDFL Λ k ℓ a' dF (m + detC n k), m + detC n k, ?_, hlv,
    (le_max_right _ _).trans (le_max_right _ _), (le_max_left _ _).trans (le_max_right _ _), le_max_left _ _, ?_,
    Nat.add_le_add_right hm _, (detDFL_mono Λ) (Nat.add_le_add_right hm _), Bounded.le_maxEnum .nat _ hm,
    ⟨m, _, Nat.le_add_right _ _, hAt, fun g hg => ?_⟩⟩
  · rw [listedGens_eq_mem]
    exact hall
  · refine hlen.trans ?_
    have h1 : 1 ≤ Bounded.pP0 (n + k) (k * (p ^ 3 + 1)) k := le_max_left _ _
    have h2 : 2 ^ (m + 1) * Bounded.pP0 (n + k) (k * (p ^ 3 + 1)) k ^ m ≤
        2 ^ (detML Λ n p k ℓ a' dF + 1) * Bounded.pP0 (n + k) (k * (p ^ 3 + 1)) k ^ detML Λ n p k ℓ a' dF :=
      Nat.mul_le_mul (Nat.pow_le_pow_right (by omega) (Nat.add_le_add_right hm 1)) (Nat.pow_le_pow_right h1 hm)
    have h3 := Nat.mul_le_mul_left (k * k + 1) h2
    unfold detGsNL
    omega
  · have h1 := hlv g hg
    have h2 := wlen_le_wleaves g.1
    have h3 := wlen_le_wleaves g.2.1
    have h4 : m + detC n k ≤ detDFL Λ k ℓ a' dF (m + detC n k) :=
      (Nat.le_mul_of_pos_left (m + detC n k)
        (show 0 < Loops.Cut.wrapLenL Λ k ℓ a' by unfold Loops.Cut.wrapLenL; omega)).trans
        (((le_max_left _ _).trans (le_max_right _ _)).trans ((le_max_right _ _).trans (le_max_right _ _)))
    have h5 : Bounded.pE (n + k) * (Fibres.wlen g.1 + Fibres.wlen g.2.1) ≤
        (Bounded.pE (n + k) + 2) * detDFL Λ k ℓ a' dF (m + detC n k) :=
      Nat.mul_le_mul (Nat.le_add_right _ _) (by omega)
    unfold Bounded.sumGl
    omega

end SymPlGH.Decision.Compile.Bal.OddCol
