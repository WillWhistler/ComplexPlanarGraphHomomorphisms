module

public import SymPlGH.Paper.OddMomentSharp.E.Remainders
public import SymPlGH.Paper.OddMomentSharp.E.CmpCore

/-!
# The bounded pair theorem with the printed counts of Theorem 43.9

`PairShapeDataPrinted pnorm bnd` is `PairShapeDataPaper pnorm bnd` with the comparisons of the proof of Theorem
43.9: every row of blocks of the skeleton, one comparison, ends at at most two remainders and its words have at
most `n + 2` exchangeable letters (`CmpRows`). At one generating wire these are the two standard strings of at most
`n_cmp = 3` exchangeable wires each (`cmpLen_one`). `pairShapeDataPrinted_of_stableBound` proves it at every bound
of the stable index, with the size and index bounds of `pair_shapeDataC_of_stableBound`.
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
open SymPlGH.Decision.Spaces.Pair.PairSetup (blockBound)
open SymPlGH.Algorithm.Language SymPlGH.Decision.Bounded
open SymPlGH.Paper.OddMomentBounds

attribute [local instance] karoubiLinear
attribute [local instance] IdempotentCompletion.monoidal
attribute [local instance] CompactOpening.karoubi_monoidal_preadditive
attribute [local instance] CompactOpening.karoubi_monoidal_linear

universe u v

def PairShapeDataPrinted (pnorm : PairInts → ℕ) (bnd : SkelInts → ℕ) : Prop :=
  ∀ {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
    [MonoidalPreadditive C] [MonoidalLinear ℂ C] (d : MonoidalDagger C)
    {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K}
    (G : BimFunctor d F) {Λ : Type} {Zl : Λ → C} (_ : PairSetup d Zl)
    {Γ : Type} [Fintype Γ] [LinearOrder Γ] (lt : Γ → Λ) (_ : HasOrthSums d) (Pc : Γ → C)
    (_ : PairData d Pc (fun p => Zl (lt p))) (_ : ∀ p, ExactPairing (Pc p) (Pc p))
    (n p k : ℕ), Fintype.card Γ ≤ n → F.k ≤ k → k ≤ p →
    (∀ q, Fintype.card (G.obj (Pc q)).bim.ι ≤ p) →
    (∀ l : Λ, Fintype.card (G.obj (Zl l)).bim.ι ≤ p * p) →
    ∃ (D : Bool → TargetRanges d) (κ : Type) (_ : Fintype κ) (R : κ → TargetRanges d),
      Fintype.card (Option κ) = 2 * 2 ^ Fintype.card Γ ∧
      (∀ q, ∃ (i : κ) (w : incl d (Pc q) ⟶ R i), IsUnitary (DaggerKaroubi.monoidalDagger d) w) ∧
      ∀ (dG cnt litN extraN : ℕ) (hs : List DSlot)
        (Gs : List (Σ X Y : Word (Bool ⊕ κ), real (gl R D) X ⟶ real (gl R D) Y)),
        (∀ g ∈ Gs, (leaves g.1).length + (leaves g.2.1).length ≤ dG) → hs.length + Gs.length ≤ cnt →
        (∀ h ∈ hs, h.Within dG litN) →
        ∃ (s₀ : Shape) (A₀ : ℕ → FM),
          SkelFacts G.ranges R D id_zeroRangeOf (n, p, k, dG, cnt, litN, extraN) bnd hs Gs s₀ A₀ ∧
          s₀.bmaps.length ≤ (Fintype.card (Option κ) * dRm n (max 1 p) (max 1 (p * p)) k) ^ 2 ∧
          CmpRows s₀ (cmpLen n) ∧
          ∀ (tl : List DSlot) (extra : List (List MTok × List MTok)), (∀ h ∈ tl, Boxed h.1 h.2.1 h.2.2.2) →
            tyNorm (.list Prog.slotT) (tl.map DSlot.entry) + tyNorm (.list Prog.extraT) extra ≤ extraN →
            tyNorm Prog.shapeT (s₀.extend tl extra) ≤ pnorm (n, p, k, dG, cnt, litN, extraN) ∧
            SkelModel G.ranges R D id_zeroRangeOf (s₀.extend tl extra).fillUniv (s₀.extendA A₀ tl)

/-- The printed form gives `PairShapeDataPaper`, and so `PairShapeDataC`. -/
theorem PairShapeDataPrinted.toPaper {pnorm : PairInts → ℕ} {bnd : SkelInts → ℕ}
    (h : PairShapeDataPrinted.{u, v} pnorm bnd) : PairShapeDataPaper.{u, v} pnorm bnd := by
  intro C _ _ _ _ _ _ d K _ _ _ F G Λ Zl U Γ _ _ lt sums Pc hPD selfDual n p k hn hk hkp hp hz
  obtain ⟨D, κ, hκ, R, hc, hgen, hS⟩ := h d G U lt sums Pc hPD selfDual n p k hn hk hkp hp hz
  refine ⟨D, κ, hκ, R, hc, hgen, fun dG cnt litN extraN hs Gs hcw hcnt hhs => ?_⟩
  obtain ⟨s₀, A₀, hF, hb, -, hM⟩ := hS dG cnt litN extraN hs Gs hcw hcnt hhs
  exact ⟨s₀, A₀, hF, hb, hM⟩

theorem PairShapeDataPrinted.toC {pnorm : PairInts → ℕ} {bnd : SkelInts → ℕ}
    (h : PairShapeDataPrinted.{u, v} pnorm bnd) : PairShapeDataC.{u, v} pnorm bnd :=
  PairShapeDataPaper.toC h.toPaper

/-- **The bounded pair theorem with the printed counts of Theorem 43.9, from a bound of the stable index** (Theorems 43.9
and 45.2, Lemmas 43.1, 43.2, 43.6, 43.7 and 43.8): `2 · 2^|Γ|` remainders with the empty string once, the maps `b`
of each pair chosen by range, comparisons of at most two standard strings of at most `n + 2` exchangeable wires, the size bound `pairNormAtIdx idx` and the index bound `pairBndAtIdx idx`. -/
theorem pairShapeDataPrinted_of_stableBound (idx : SkelInts → ℕ) (hidx : PairStableBound.{u, v} idx) :
    PairShapeDataPrinted.{u, v} (pairNormAtIdx idx) (pairBndAtIdx idx) := by
  intro C _ _ _ _ _ _ d K _ _ _ F G Λ Zl U Γ _ _ lt sums Pc hPD selfDual n p k hn hk hkp hp hz
  classical
  obtain ⟨E0, hE0, hE0w, hE0n, hE0t⟩ := U.exists_decompositions_tgt lt sums Pc hPD
  have hE0c : CmpCount E0 (cmpLen n) := fun i l => by
    obtain ⟨S, hS⟩ := hE0t i l
    refine ⟨some (S, false), some (S, true), fun x hx => ⟨?_, (hE0w i l x hx).trans (by unfold cmpLen; omega)⟩⟩
    obtain ⟨ε, e⟩ := hS x hx
    cases ε
    · exact Or.inl e
    · exact Or.inr e
  have hu := (emptyRemUnit_isUnitary U lt sums Pc).1
  refine ⟨U.letter lt sums, RemIdx Γ, inferInstance, remObjP U lt sums Pc, card_option_remIdx Γ,
    fun q => ⟨⟨({q}, false), singleton_false_ne q⟩,
      (λ_ _).inv ≫ _ ◁ ((ρ_ _).inv ≫
        eqToHom (congrArg (listObj (fun p => incl d (Pc p))) (Finset.sort_singleton _ q).symm)),
      LetterPassages.isUnitary_comp (LetterPassages.isUnitary_leftUnitor_inv _)
        (LetterPassages.isUnitary_whiskerLeft _ (LetterPassages.isUnitary_comp
          (LetterPassages.isUnitary_rightUnitor_inv _) (isUnitary_eqToHom _)))⟩, ?_⟩
  intro dG cnt litN extraN hs Gs hcw hcnt hhs
  obtain ⟨hD, hR, hdR, hunitk⟩ := pair_dims_le G U lt sums Pc selfDual (n := n) (a := max 1 p)
    (z := max 1 (p * p)) hn hk (le_max_left _ _) (le_max_left _ _)
    (fun q => (hp q).trans (le_max_right _ _)) (fun l => (hz l).trans (le_max_right _ _))
  have hR' : ∀ i, Fintype.card (G.ranges.obj (rem (remObjP U lt sums Pc) i)).bim.ι ≤
      dRm n (max 1 p) (max 1 (p * p)) k := fun i => by
    rw [rem_remObjP]; exact hR _
  have hdR' : ∀ i, Fintype.card (G.ranges.obj (dualRemP U lt sums Pc selfDual i)).bim.ι ≤
      dRm n (max 1 p) (max 1 (p * p)) k := fun i => hdR _
  have hst := hidx d G U lt sums Pc hPD selfDual n p k hn hk hkp hp hz dG cnt
  obtain ⟨ia, hia, hsti⟩ := hst
  obtain ⟨s₀, A₀, hF, hrows, -, hcount, hM⟩ := pair_shapeData_coreCmp G (card_remIdx_add_two_le hn) hk
    (U.letter lt sums) (U.pairLetters lt sums) (U.letter_conjugateCups lt sums) (U.letter_exchanged lt sums)
    (remObjP U lt sums Pc) (dualRemP U lt sums Pc selfDual) (pairRemP U lt sums Pc selfDual) (U.pairD lt sums)
    (restrictDecomp (∅, false) (emptyRemUnit U lt sums Pc) E0) (restrictDecomp_isometric _ _ hu hE0)
    (fun i l x hx => by
      obtain ⟨y, hy, e⟩ := mem_restrictDecomp _ _ hx
      rw [e]; exact (hE0w _ _ y hy).trans (by unfold cmpLen; omega))
    (fun i l => by
      rw [length_restrictDecomp]; exact (hE0n _ _).trans (blockBound_mono hn))
    (cmpLen n) (hE0c.restrict _ _)
    (fun X => rangeRowState X (U.rows X.obj.X)) (range_finiteDimensional d.toComplexDagger U.fin)
    hD hR' hdR' hunitk dG cnt litN extraN hs Gs hcw hcnt hhs (idx (n, p, k, dG, cnt))
    ⟨ia, hia, hsti.restrict (∅, false)⟩
  refine ⟨s₀, A₀, SkelFacts.of_bnd_le hF rfl le_rfl, ?_, hrows, fun tl extra htl hb => hM tl extra htl hb⟩
  refine hcount.trans ?_
  calc ∑ t : Option (RemIdx Γ) × Option (RemIdx Γ),
        Fintype.card (G.ranges.obj (dualRemP U lt sums Pc selfDual t.1 ⊗ rem (remObjP U lt sums Pc) t.2)).bim.ι
      ≤ ∑ _t : Option (RemIdx Γ) × Option (RemIdx Γ),
          dRm n (max 1 p) (max 1 (p * p)) k * dRm n (max 1 p) (max 1 (p * p)) k :=
        Finset.sum_le_sum fun t _ =>
          (card_tensor_obj_le G.ranges _ _).trans (Nat.mul_le_mul (hdR' t.1) (hR' t.2))
    _ = (Fintype.card (Option (RemIdx Γ)) * dRm n (max 1 p) (max 1 (p * p)) k) ^ 2 := by
        rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, Fintype.card_prod]; ring


/-- **The printed bounded pair theorem at the stable index of Theorem 43.9**: `PairShapeDataPrinted` at the bound
`paperIdx` (index `(4 p n_Z)² + β` at the paper's numbers). -/
theorem pairShapeDataPrinted_paperIdx :
    PairShapeDataPrinted.{u, v} (pairNormAtIdx paperIdx) (pairBndAtIdx paperIdx) :=
  pairShapeDataPrinted_of_stableBound paperIdx pairStableBound_paperIdx

/-- `PairShapeDataPrinted` at the bound `paperIdxβ` (index `(4 p n_Z)² + βpaper`). -/
theorem pairShapeDataPrinted_paperIdxβ :
    PairShapeDataPrinted.{u, v} (pairNormAtIdx paperIdxβ) (pairBndAtIdx paperIdxβ) :=
  pairShapeDataPrinted_of_stableBound paperIdxβ pairStableBound_paperIdxβ

end SymPlGH.Paper.OddMomentSharp
