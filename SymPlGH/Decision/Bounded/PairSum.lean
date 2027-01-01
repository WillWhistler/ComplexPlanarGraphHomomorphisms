module

public import SymPlGH.Decision.Bounded.PairSumSizes
public import SymPlGH.Decision.Compile.Bal.DetectorBranchEsum

/-!
# The bounded pair theorem at a sum of corners over the full reference (Section 44)

Section 44 (the pair theorem is used over the resulting sum of corners), Theorem 43.9 and Lemma 43.8
(reassembled over the components): `PairShapeDataBEsum pairNormS pairBndS`.

The bounded pair theorem `pair_shapeData_coreN` needs no simple unit, so it applies once in the symmetric ranges of the
sum of the units of a separated family, realized over the reference of the whole category, at the alphabet of the sum:
the central letters `sumLetters` with the cups `sumLetterPair` (exchanged, with both snakes), the remainders `sumRem`
with their duals `sumDualRem`, and the isometric decompositions `sumBlockDecomp` of the products of two remainders, the
flattened decompositions of the corners (`PairSetup.exists_decompositionsLO`) side by side.

**Integers** (Theorem 43.9, `sumInts`). The words of the blocks are those of the corners, of length at most
`2|Γ| + 2 ≤ 2(n + k) + 2`; there are at most `|ι| · blockBound |Γ| ≤ k · blockBound n ≤ blockBound (n + k)` blocks
(`mul_blockBound_le`); the letters and remainders of the sum have the sizes of Theorem 43.9 at `(n + k, k (p³ + 1), k)`
(`card_sumLetter_le`, `card_sumRem_le`, `card_sumDualRem_le`).
-/

@[expose] public section

noncomputable section

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Bounded

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.CompactOpening SymPlGH.ComplexDagger SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Words
open SymPlGH.Decision.Spaces.Sharp SymPlGH.Decision.Spaces.Pair SymPlGH.Decision.Spaces.Fibres
open SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Compile SymPlGH.Decision.Compile.Bal
open SymPlGH.Algorithm.Language SymPlGH.Tensor.Symmetry
open SymPlGH.Decision.Spaces.Pair.PairSetup (blockBound)

attribute [local instance] karoubiLinear
attribute [local instance] IdempotentCompletion.monoidal
attribute [local instance] CompactOpening.karoubi_monoidal_preadditive
attribute [local instance] CompactOpening.karoubi_monoidal_linear
attribute [local instance] Corner.monoidal

universe u v

/-- **`k` copies of the block bound at `n` fit in the block bound at `n + k`.** -/
theorem mul_blockBound_le (n k : ℕ) : k * blockBound n ≤ blockBound (n + k) := by
  unfold blockBound
  have h1 : (2 * (n + 1)) ^ (2 * n) ≤ (2 * (n + k + 1)) ^ (2 * n) := Nat.pow_le_pow_left (by omega) _
  have h2 : k ≤ (2 * (n + k + 1)) ^ (2 * k) :=
    (Nat.lt_two_pow_self).le.trans ((Nat.pow_le_pow_right (by norm_num) (by omega : k ≤ 2 * k)).trans
      (Nat.pow_le_pow_left (by omega) _))
  have h3 : (n + 1) ^ 4 ≤ (n + k + 1) ^ 4 := Nat.pow_le_pow_left (by omega) _
  calc k * ((2 * (n + 1)) ^ (2 * n) * (n + 1) ^ 4)
      ≤ (2 * (n + k + 1)) ^ (2 * k) * ((2 * (n + k + 1)) ^ (2 * n) * (n + k + 1) ^ 4) :=
        Nat.mul_le_mul h2 (Nat.mul_le_mul h1 h3)
    _ = (2 * (n + k + 1)) ^ (2 * (n + k)) * (n + k + 1) ^ 4 := by
      rw [show 2 * (n + k) = 2 * k + 2 * n by ring, pow_add]; ring

/-- **The bounded pair theorem at a sum of corners over the full reference** (Sections 43 and 44;
Theorem 45.2): `PairShapeDataBEsum` with the size bound `pairNormS` and the index bound `pairBndS`. A generator
`q` is included unitarily in the remainder `o_κ P_q o_κ` of `{q}` of each corner. -/
theorem pair_shapeDataBEsum : PairShapeDataBEsum.{u, v} pairNormS pairBndS := by
  intro C _ _ _ _ _ _ d ι _ o _ hsep rows fin sums K _ _ _ F G Λ Zl hZ U Γ _ _ lt Pc hPD selfDual n p k hn hk _ hι
    hw hz
  classical
  have : Fact (UnitProj d (oSum o)) := ⟨unitProj_oSum (fun κ => Fact.out) fun _ _ hne => hsep.orth hne⟩
  refine ⟨fun κ q => ⟨({q}, false),
      (λ_ _).inv ≫ _ ◁ (fullMap (A := incl (Corner.dagger (d := d) (o := o κ)) (cmp (o κ) (Pc q)))
        (B := PairSetup.cword (o κ) Pc [q]) rfl rfl (cmpMap (o κ) (ρ_ (Pc q)).inv) ≫
          eqToHom (congrArg (PairSetup.cword (o κ) Pc) (Finset.sort_singleton _ q).symm)),
      LetterPassages.isUnitary_comp (LetterPassages.isUnitary_leftUnitor_inv _)
        (LetterPassages.isUnitary_whiskerLeft _ (LetterPassages.isUnitary_comp
          (fullMap_unitary rfl rfl (cmpMap_unitary (LetterPassages.isUnitary_rightUnitor_inv _)))
          (isUnitary_eqToHom _)))⟩, ?_⟩
  intro dG cnt litN extraN hs Gs hcw hcnt hhs
  -- the decompositions of the corners (Section 44)
  have hE := fun κ => (U κ).exists_decompositionsLO lt (corner_has_orth_sums sums) Pc (hZ κ) hPD
  choose E hEi hEw hEn using hE
  have hEw' : ∀ κ i l, ∀ x ∈ (E κ).blocks i l, wlen x.2.1 ≤ 2 * (n + k) + 2 :=
    fun κ i l x hx => (hEw κ i l x hx).trans (by omega)
  have hEn' : ∀ i l, ((sumBlockDecomp hsep sums U lt Pc E).blocks i l).length ≤ blockBound (n + k) := fun i l =>
    (sumBlockDecomp_length E (fun κ i l => hEn κ i l) i l).trans ((Nat.mul_le_mul hι (blockBound_mono hn)).trans
      (mul_blockBound_le n k))
  obtain ⟨s₀, A₀, hF, hM⟩ := pair_shapeData_coreN G (n := n + k) (p := k * (p ^ 3 + 1)) (k := k) (by omega) hk
    (sumLetter hsep sums U lt) (sumLetters hsep sums U lt) (sumLetter_conjugateCups hsep sums U lt)
    (sumLetterPair_exchanged hsep sums U lt) (sumRem hsep sums U lt Pc) (sumDualRem hsep sums U lt Pc selfDual)
    (sumPairRem hsep sums U lt Pc selfDual) (sumPairW hsep sums U lt) (sumBlockDecomp hsep sums U lt Pc E)
    (sumBlockDecomp_isometric hEi) (sumBlockDecomp_wlen hEw') hEn'
    (fun X => rangeRowState X (symRowState rows X.obj.X))
    (range_finiteDimensional (symDagger d (oSum o)).toComplexDagger (sym_finiteDimensional fin))
    (card_sumLetter_le hsep G sums U lt hn hι hz) (card_sumRem_le hsep G sums U lt Pc hn hk hι hw hz)
    (card_sumDualRem_le hsep G sums U lt Pc selfDual hn hk hι hw hz) ((card_unit_ranges G).le.trans hk)
    dG cnt litN extraN hs Gs hcw hcnt hhs
  exact ⟨s₀, A₀, { hF with }, hM⟩

end SymPlGH.Decision.Bounded
