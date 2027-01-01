module

public import SymPlGH.Paper.OddMomentShapesWords
public import SymPlGH.Paper.OddMomentSharp.E.CmpPaper

/-!
# The bounded pair theorem with the dimensions and the strings of its shape

`PairShapeDataWords idx` is the printed bounded pair theorem at a bound `idx` of the stable index
(`PairShapeDataPrinted (pairNormAtIdx idx) (pairBndAtIdx idx)`) together with the numbers of the shape itself: its
numbering has the dimension of the reference, the two exchangeable letters have dimension at most `dDl`, the
remainders at most `dRm`, and the strings of the listed maps and of the symmetric generators have at most
`dM n dG (idx …)` letters (`pairShapeDataWords_of_stableBound`, `pairShapeDataWords_paperIdx`).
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

/-- The dimensions of the numbered letters: the two exchangeable letters first, then the remainders. -/
theorem bimDims_getD_le {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
    [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}
    {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K} (G : BimFunctor d F)
    {κ : Type} [Fintype κ] (R : κ → C) (D : Bool → C) (z : C) {a b : ℕ}
    (hD : ∀ x, Fintype.card (G.obj (D x)).bim.ι ≤ a) (hR : ∀ l, Fintype.card (G.obj (R l)).bim.ι ≤ b)
    (g : ℕ) : (g < 2 → (bimDims G R D z).getD g 0 ≤ a) ∧ (2 ≤ g → (bimDims G R D z).getD g 0 ≤ b) := by
  by_cases hg : g < 2 + Fintype.card κ
  · have e : (bimDims G R D z).getD g 0 = Fintype.card (G.obj (numW R D z g)).bim.ι := by
      simp [bimDims, List.getD_eq_getElem?_getD, hg]
    rw [e]
    unfold numW ldec
    refine ⟨fun h2 => ?_, fun h2 => ?_⟩
    · rcases (show g = 0 ∨ g = 1 by omega) with rfl | rfl
      · exact hD false
      · exact hD true
    · have h0 : g ≠ 0 := by omega
      have h1 : g ≠ 1 := by omega
      have h3 : g - 2 < Fintype.card κ := by omega
      simp only [h0, h1, h3, ite_false, dite_true, Option.elim]
      exact hR _
  · have e : (bimDims G R D z).getD g 0 = 0 := by
      rw [List.getD_eq_default]; simp [bimDims]; omega
    rw [e]; exact ⟨fun _ => Nat.zero_le _, fun _ => Nat.zero_le _⟩

/-- **The bounded pair theorem with the numbers of its shape.** -/
def PairShapeDataWords (idx : SkelInts → ℕ) : Prop :=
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
          SkelFacts G.ranges R D id_zeroRangeOf (n, p, k, dG, cnt, litN, extraN) (pairBndAtIdx idx) hs Gs s₀ A₀ ∧
          s₀.bmaps.length ≤ (Fintype.card (Option κ) * dRm n (max 1 p) (max 1 (p * p)) k) ^ 2 ∧
          CmpRows s₀ (cmpLen n) ∧
          s₀.kdim = F.k ∧ (∀ g < 2, s₀.dim g ≤ dDl n (max 1 (p * p))) ∧
          (∀ g, 2 ≤ g → s₀.dim g ≤ dRm n (max 1 p) (max 1 (p * p)) k) ∧
          (∀ b ∈ s₀.bmaps, tokLen b.2.2.1 ≤ dM n dG (idx (n, p, k, dG, cnt))) ∧
          (∀ g ∈ s₀.symGens, tokLen g.1 ≤ dM n dG (idx (n, p, k, dG, cnt)) ∧
            tokLen g.2.1 ≤ dM n dG (idx (n, p, k, dG, cnt))) ∧
          ∀ (tl : List DSlot) (extra : List (List MTok × List MTok)), (∀ h ∈ tl, Boxed h.1 h.2.1 h.2.2.2) →
            tyNorm (.list Prog.slotT) (tl.map DSlot.entry) + tyNorm (.list Prog.extraT) extra ≤ extraN →
            tyNorm Prog.shapeT (s₀.extend tl extra) ≤ pairNormAtIdx idx (n, p, k, dG, cnt, litN, extraN) ∧
            SkelModel G.ranges R D id_zeroRangeOf (s₀.extend tl extra).fillUniv (s₀.extendA A₀ tl)

theorem pairShapeDataWords_of_stableBound (idx : SkelInts → ℕ) (hidx : PairStableBound.{u, v} idx) :
    PairShapeDataWords.{u, v} idx := by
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
  obtain ⟨s₀, A₀, hF, hrows, -, hcount, hbw, hsw, hM⟩ := pair_shapeData_words G (card_remIdx_add_two_le hn) hk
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
  refine ⟨s₀, A₀, SkelFacts.of_bnd_le hF rfl le_rfl, ?_, hrows, hF.kdim, fun g hg => ?_, fun g hg => ?_,
    hbw, hsw, fun tl extra htl hb => hM tl extra htl hb⟩
  rotate_left
  · rw [Shape.dim, hF.dims]
    exact (bimDims_getD_le G.ranges _ _ _ hD (fun l => hR' (some l)) g).1 hg
  · rw [Shape.dim, hF.dims]
    exact (bimDims_getD_le G.ranges _ _ _ hD (fun l => hR' (some l)) g).2 hg
  refine hcount.trans ?_
  calc ∑ t : Option (RemIdx Γ) × Option (RemIdx Γ),
        Fintype.card (G.ranges.obj (dualRemP U lt sums Pc selfDual t.1 ⊗ rem (remObjP U lt sums Pc) t.2)).bim.ι
      ≤ ∑ _t : Option (RemIdx Γ) × Option (RemIdx Γ),
          dRm n (max 1 p) (max 1 (p * p)) k * dRm n (max 1 p) (max 1 (p * p)) k :=
        Finset.sum_le_sum fun t _ =>
          (card_tensor_obj_le G.ranges _ _).trans (Nat.mul_le_mul (hdR' t.1) (hR' t.2))
    _ = (Fintype.card (Option (RemIdx Γ)) * dRm n (max 1 p) (max 1 (p * p)) k) ^ 2 := by
        rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, Fintype.card_prod]; ring


/-- **The bounded pair theorem with the numbers of its shape at the stable index of Theorem 43.9.** -/
theorem pairShapeDataWords_paperIdx : PairShapeDataWords.{u, v} paperIdx :=
  pairShapeDataWords_of_stableBound paperIdx pairStableBound_paperIdx

end SymPlGH.Paper.OddMomentSharp
