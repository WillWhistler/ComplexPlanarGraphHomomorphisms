module

public import SymPlGH.Paper.OddMomentSharp.E.CmpPaper

/-!
# A shape with its printed numbers from detector data

The counted pair theorem `PairShapeDataPrinted` gives, at detector data within integers `prm`, a valid shape whose
completion has a true sentence, of size at most `pnorm prm`, together with the numbers that the proof of Theorem 43.9
prints for its certificate: `2 · 2^n` remainders, the unit among them (`nrem + 1`); at most
`(2 · 2^n · dRm)²` listed maps; and comparisons whose rows of blocks end at at most two remainders, with words of at
most `n + 2` letters (`detector_shapePrinted`). `ShapeNumbers` collects these numbers of a shape.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.OddMomentSharp

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.CompactOpening SymPlGH.ComplexDagger SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Words
open SymPlGH.Decision.Spaces.Sharp SymPlGH.Decision.Spaces.Pair SymPlGH.Tensor.Symmetry
open SymPlGH.Decision.Spaces.Fibres
open SymPlGH.Decision.Run SymPlGH.Decision.RealTest SymPlGH.Evaluation.Odd.Chains
open SymPlGH.Decision.Compile SymPlGH.Decision.Compile.Bal SymPlGH.Decision.Bounded SymPlGH.Algorithm.Language
open SymPlGH.Decision.Branch

attribute [local instance] karoubiLinear
attribute [local instance] IdempotentCompletion.monoidal
attribute [local instance] CompactOpening.karoubi_monoidal_preadditive
attribute [local instance] CompactOpening.karoubi_monoidal_linear
attribute [local instance] Corner.monoidal

universe u v

/-- **The printed numbers of a shape**: at most `nr` remainders, the unit among them; at most `nb` listed maps;
comparisons whose rows of blocks end at at most two remainders, with words of at most `nc` letters. -/
def ShapeNumbers (s : Shape) (nr nb nc : ℕ) : Prop :=
  s.nrem + 1 ≤ nr ∧ s.bmaps.length ≤ nb ∧ CmpRows s nc

theorem ShapeNumbers.mono {s : Shape} {nr nr' nb nb' nc : ℕ} (h : ShapeNumbers s nr nb nc) (hr : nr ≤ nr')
    (hb : nb ≤ nb') : ShapeNumbers s nr' nb' nc :=
  ⟨h.1.trans hr, h.2.1.trans hb, h.2.2⟩

/-- **A shape with its printed numbers from listed data**: as `shape_of_supply`, from the counted form of the pair
theorem at one setup. -/
theorem shape_of_supply_printed {E : Type u} [Category.{v} E] [MonoidalCategory E] [Preadditive E] [Linear ℂ E]
    [MonoidalPreadditive E] [MonoidalLinear ℂ E] {d : MonoidalDagger E}
    {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K} (G : BimFunctor d F)
    (pnorm : PairInts → ℕ) (bnd : SkelInts → ℕ) (prm : PairInts) (nb nc : ℕ)
    {D : Bool → TargetRanges d} {κ : Type} (hκ : Fintype κ) {Rm : κ → TargetRanges d}
    (hall : ∀ (dG cnt litN extraN : ℕ) (hs : List DSlot)
      (Gs : List (Σ X Y : Word (Bool ⊕ κ), real (gl Rm D) X ⟶ real (gl Rm D) Y)),
      (∀ g ∈ Gs, (leaves g.1).length + (leaves g.2.1).length ≤ dG) → hs.length + Gs.length ≤ cnt →
      (∀ h ∈ hs, h.Within dG litN) →
      ∃ (s₀ : Shape) (A₀ : ℕ → FM),
        SkelFacts G.ranges Rm D id_zeroRangeOf (prm.1, prm.2.1, prm.2.2.1, dG, cnt, litN, extraN) bnd hs Gs s₀ A₀ ∧
        s₀.bmaps.length ≤ nb ∧ CmpRows s₀ nc ∧
        ∀ (tl : List DSlot) (extra : List (List MTok × List MTok)), (∀ h ∈ tl, Boxed h.1 h.2.1 h.2.2.2) →
          tyNorm (.list Prog.slotT) (tl.map DSlot.entry) + tyNorm (.list Prog.extraT) extra ≤ extraN →
          tyNorm Prog.shapeT (s₀.extend tl extra) ≤ pnorm (prm.1, prm.2.1, prm.2.2.1, dG, cnt, litN, extraN) ∧
          SkelModel G.ranges Rm D id_zeroRangeOf (s₀.extend tl extra).fillUniv (s₀.extendA A₀ tl))
    (valid : Shape → Bool) (tests : Shape → List TestSpec) (Env : List ℝ → Prop)
    (hsup : SkelSupply G.ranges Rm D id_zeroRangeOf prm bnd valid tests Env) :
    ∃ s₀ : Shape, tyNorm Prog.shapeT s₀ ≤ pnorm prm ∧ valid s₀.fillUniv = true ∧
      (∀ L, Env L → (s₀.fillUniv.compileV (tests s₀.fillUniv)).Holds (envOf L)) ∧
      ShapeNumbers s₀ (Fintype.card (Option κ)) nb nc := by
  obtain ⟨hd, Gs, hw, hc, hh, hsk⟩ := hsup
  obtain ⟨s₀, A₀, hF, hbm, hcmp, hext⟩ := hall _ _ _ _ hd Gs hw hc hh
  obtain ⟨tl, extra, hbt, hsz, hv, hLits, hExtra, hR⟩ := hsk s₀ A₀ hF
  obtain ⟨hnorm, hbx, ha, hsym, Mo, Da, hD, hch, hT⟩ := hext tl extra hbt hsz
  have hrem : (s₀.extend tl extra).nrem + 1 = Fintype.card (Option κ) := by
    have h1 : (s₀.extend tl extra).nrem = Fintype.card κ := by
      show (s₀.extend tl extra).dims.length - (s₀.extend tl extra).nsym = _
      rw [Shape.dims_extend, Shape.nsym_extend, hF.dims, hF.nsym]
      exact length_bimDims G.ranges Rm D _
    rw [h1, Fintype.card_option]
  refine ⟨s₀.extend tl extra, hnorm, hv, fun L hL =>
    Shape.compileV_of_listed _ _ L hbx (hLits L hL) hExtra ha hsym Mo hD hch
      (replicaAt_of_repSem G.ranges Rm D id_zeroRangeOf Mo hT hR), hrem.le, ?_, ?_⟩
  · rw [Shape.bmaps_extend]; exact hbm
  · intro Rw hRw
    rw [Shape.eblocks_extend] at hRw
    exact hcmp Rw hRw

/-- **A bounded shape with its printed numbers from detector data at a central unit component of `Tc`**: as
`detector_shapeC`, from the counted pair theorem `PairShapeDataPrinted`. -/
theorem detector_shapePrinted (pnorm : PairInts → ℕ) (bnd : SkelInts → ℕ)
    (hB : PairShapeDataPrinted.{max u v, v} pnorm bnd) (prm : PairInts)
    {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
    [MonoidalPreadditive C] [MonoidalLinear ℂ C] (d : MonoidalDagger C)
    (rows : ∀ X : C, d.toComplexDagger.RowState X) (fin : ∀ X Y : C, FiniteDimensional ℂ (X ⟶ Y))
    {Ξ : Type} (Xs : Ξ → DetectorPassage d) (gens : Set (NaturalCat Xs))
    (sums : ∀ (n : ℕ) (A : Fin n → C), ∃ (X : C) (O : OrthDecomp d X n A), ∀ j x, (Xs x).Natural (O.ι j))
    (R : DetectorRanges Xs gens) (Q : CentralDuals R.tcRangeCentralLetters)
    (o : 𝟙_ (NaturalComponent Xs gens) ⟶ 𝟙_ (NaturalComponent Xs gens))
    [Fact (UnitProj (tcDagger Xs gens) o)] (hc : CentralUnit (tcDagger Xs gens) o)
    {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] (F : RefFrobenius K)
    (G : BimFunctor (Corner.dagger (d := tcDagger Xs gens) (o := o)) F)
    {Γ : Type} [Fintype Γ] [LinearOrder Γ] (lt : Γ → Ξ) (Pc : Γ → Corner (tcDagger Xs gens) o)
    (hPD : PairData (Corner.dagger (d := tcDagger Xs gens) (o := o)) Pc (fun p => cmp o (R.letter (lt p))))
    (selfDual : ∀ p, ExactPairing (Pc p) (Pc p))
    (hn : Fintype.card Γ ≤ prm.1) (hk : F.k ≤ prm.2.2.1) (hkp : prm.2.2.1 ≤ prm.2.1)
    (hp : ∀ q, Fintype.card (G.obj (Pc q)).bim.ι ≤ prm.2.1)
    (hz : ∀ x : Ξ, Fintype.card (G.obj (cmp o (R.letter x))).bim.ι ≤ prm.2.1 * prm.2.1)
    (valid : Shape → Bool) (tests : Shape → List TestSpec) (Env : List ℝ → Prop)
    (hbranch : ∀ (D : Bool → TargetRanges (Corner.dagger (d := tcDagger Xs gens) (o := o))) (κ : Type)
      (_ : Fintype κ) (Rm : κ → TargetRanges (Corner.dagger (d := tcDagger Xs gens) (o := o))),
      (∀ p, ∃ (i : κ) (w : incl (Corner.dagger (d := tcDagger Xs gens) (o := o)) (Pc p) ⟶ Rm i),
        IsUnitary (DaggerKaroubi.monoidalDagger (Corner.dagger (d := tcDagger Xs gens) (o := o))) w) →
      SkelSupply G.ranges Rm D id_zeroRangeOf prm bnd valid tests Env) :
    ∃ s₀ : Shape, tyNorm Prog.shapeT s₀ ≤ pnorm prm ∧ valid s₀.fillUniv = true ∧
      (∀ L, Env L → (s₀.fillUniv.compileV (tests s₀.fillUniv)).Holds (envOf L)) ∧
      ShapeNumbers s₀ (2 * 2 ^ Fintype.card Γ)
        ((2 * 2 ^ Fintype.card Γ * dRm prm.1 (max 1 prm.2.1) (max 1 (prm.2.1 * prm.2.1)) prm.2.2.1) ^ 2)
        (cmpLen prm.1) := by
  obtain ⟨D, κ, hκ, Rm, hcard, hP, hall⟩ := hB (C := Corner (tcDagger Xs gens) o) Corner.dagger G
    (detectorPairSetupC R rows fin Q hc) lt (detector_hasOrthSums sums) Pc hPD selfDual _ _ _ hn hk hkp hp hz
  have := shape_of_supply_printed G pnorm bnd prm
    ((Fintype.card (Option κ) * dRm prm.1 (max 1 prm.2.1) (max 1 (prm.2.1 * prm.2.1)) prm.2.2.1) ^ 2)
    (cmpLen prm.1) hκ hall valid tests Env (hbranch D κ hκ Rm hP)
  rw [hcard] at this
  exact this

/-- **Shapes with their printed numbers at every code of a branch** from detector data within integers `params c`:
at every code of the branch denoting a sheet at FRT, a valid shape of size at most `pnorm (params c)` whose completion
has a true sentence, with at most `2 · 2^n` remainders, at most `(2 · 2^n · dRm)²` listed maps and comparisons of at
most `n + 2` letters on at most two remainders, `n = (params c).1`. -/
theorem detector_shapesPrinted {sps : Branch → BranchSpec} (b : Branch)
    (pnorm : PairInts → ℕ) (bnd : SkelInts → ℕ) (params : SheetCode → PairInts)
    (hB : PairShapeDataPrinted.{max u v, v} pnorm bnd)
    (h : ∀ (c : SheetCode) (S : SymPlGH.Assembly.EdgeProblem) (L : List ℝ), branchOf c = b →
      Denotes c S → S.IsSheet → S.FRT → Described c S L → DetectorSupplyC.{u, v} sps b bnd (params c) c L)
    (c : SheetCode) (S : SymPlGH.Assembly.EdgeProblem) (L : List ℝ) (hb : branchOf c = b) (hd : Denotes c S)
    (hS : S.IsSheet) (hF : S.FRT) (hL : Described c S L) :
    ∃ s : Shape, tyNorm Prog.shapeT s ≤ pnorm (params c) ∧ (sps b).valid c s.fillUniv = true ∧
      (s.fillUniv.compileV ((sps b).tests c s.fillUniv)).Holds (envOf L) ∧
      ShapeNumbers s (2 * 2 ^ (params c).1)
        ((2 * 2 ^ (params c).1 * dRm (params c).1 (max 1 (params c).2.1) (max 1 ((params c).2.1 * (params c).2.1))
          (params c).2.2.1) ^ 2) (cmpLen (params c).1) := by
  obtain ⟨C, _, _, _, _, _, _, d, rows, fin, Ξ, Xs, gens, sums, R, Q, o, ho, hc, K, _, _, _, F, G,
    Γ, _, _, lt, Pc, hPD, selfDual, hn, hk, hkp, hp, hz, hbranch⟩ := h c S L hb hd hS hF hL
  obtain ⟨s, hnorm, hv, hh, hnum⟩ := detector_shapePrinted pnorm bnd hB (params c) d rows fin Xs gens sums R Q o hc
    F G lt Pc hPD selfDual hn hk hkp hp hz ((sps b).valid c) ((sps b).tests c) (· = L) hbranch
  have h2 : 2 * 2 ^ Fintype.card Γ ≤ 2 * 2 ^ (params c).1 :=
    Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (by norm_num) hn)
  exact ⟨s, hnorm, hv, hh L rfl, hnum.mono h2 (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ h2) 2)⟩

end SymPlGH.Paper.OddMomentSharp
