module

public import SymPlGH.Paper.OddMomentShapesPair
public import SymPlGH.Paper.OddMomentSharp.E.Numbers

/-!
# Shapes with their printed numbers, dimensions and strings, from detector data

As `detector_shapesPrinted`, from `PairShapeDataWords`: besides the numbers of remainders, listed maps and
comparisons (`ShapeNumbers`), the shape has a numbering of dimension at most the integer `k`, exchangeable letters
and remainders of bounded dimension, and strings of the listed maps and of the further tensors of bounded length
(`ShapeDims`).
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

/-- **The dimensions and the strings of a shape**: a numbering of dimension at most `kd`; the two exchangeable
letters of dimension at most `a`; the remainders of dimension at most `b`; the strings of the listed maps and of the
symmetric generators (the cups and the further tensors) of at most `L` letters. -/
def ShapeDims (s : Shape) (kd a b L : ℕ) : Prop :=
  s.kdim ≤ kd ∧ (∀ g < 2, s.dim g ≤ a) ∧ (∀ g, 2 ≤ g → s.dim g ≤ b) ∧
    (∀ x ∈ s.bmaps, tokLen x.2.2.1 ≤ L) ∧ (∀ x ∈ s.symGens, tokLen x.1 ≤ L ∧ tokLen x.2.1 ≤ L)

theorem ShapeDims.extend {s : Shape} {kd a b L : ℕ} (h : ShapeDims s kd a b L) (tl : List DSlot)
    (extra : List (List MTok × List MTok)) : ShapeDims (s.extend tl extra) kd a b L := h



/-- **A shape with its printed numbers from listed data**, with any property `P` of the skeleton that its
extensions keep. -/
theorem shape_of_supply_words {E : Type u} [Category.{v} E] [MonoidalCategory E] [Preadditive E] [Linear ℂ E]
    [MonoidalPreadditive E] [MonoidalLinear ℂ E] {d : MonoidalDagger E}
    {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K} (G : BimFunctor d F)
    (pnorm : PairInts → ℕ) (bnd : SkelInts → ℕ) (prm : PairInts) (nb nc : ℕ) (P : ℕ → ℕ → Shape → Prop)
    (hP : ∀ (a b : ℕ) (s : Shape) (tl : List DSlot) (extra : List (List MTok × List MTok)), P a b s →
      P a b (s.extend tl extra))
    {D : Bool → TargetRanges d} {κ : Type} (hκ : Fintype κ) {Rm : κ → TargetRanges d}
    (hall : ∀ (dG cnt litN extraN : ℕ) (hs : List DSlot)
      (Gs : List (Σ X Y : Word (Bool ⊕ κ), real (gl Rm D) X ⟶ real (gl Rm D) Y)),
      (∀ g ∈ Gs, (leaves g.1).length + (leaves g.2.1).length ≤ dG) → hs.length + Gs.length ≤ cnt →
      (∀ h ∈ hs, h.Within dG litN) →
      ∃ (s₀ : Shape) (A₀ : ℕ → FM),
        SkelFacts G.ranges Rm D id_zeroRangeOf (prm.1, prm.2.1, prm.2.2.1, dG, cnt, litN, extraN) bnd hs Gs s₀ A₀ ∧
        s₀.bmaps.length ≤ nb ∧ CmpRows s₀ nc ∧ P dG cnt s₀ ∧
        ∀ (tl : List DSlot) (extra : List (List MTok × List MTok)), (∀ h ∈ tl, Boxed h.1 h.2.1 h.2.2.2) →
          tyNorm (.list Prog.slotT) (tl.map DSlot.entry) + tyNorm (.list Prog.extraT) extra ≤ extraN →
          tyNorm Prog.shapeT (s₀.extend tl extra) ≤ pnorm (prm.1, prm.2.1, prm.2.2.1, dG, cnt, litN, extraN) ∧
          SkelModel G.ranges Rm D id_zeroRangeOf (s₀.extend tl extra).fillUniv (s₀.extendA A₀ tl))
    (valid : Shape → Bool) (tests : Shape → List TestSpec) (Env : List ℝ → Prop)
    (hsup : SkelSupply G.ranges Rm D id_zeroRangeOf prm bnd valid tests Env) :
    ∃ s₀ : Shape, tyNorm Prog.shapeT s₀ ≤ pnorm prm ∧ valid s₀.fillUniv = true ∧
      (∀ L, Env L → (s₀.fillUniv.compileV (tests s₀.fillUniv)).Holds (envOf L)) ∧
      ShapeNumbers s₀ (Fintype.card (Option κ)) nb nc ∧ P prm.2.2.2.1 prm.2.2.2.2.1 s₀ := by
  obtain ⟨hd, Gs, hw, hc, hh, hsk⟩ := hsup
  obtain ⟨s₀, A₀, hF, hbm, hcmp, hPs, hext⟩ := hall _ _ _ _ hd Gs hw hc hh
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
      (replicaAt_of_repSem G.ranges Rm D id_zeroRangeOf Mo hT hR), ⟨hrem.le, ?_, ?_⟩, hP _ _ _ _ _ hPs⟩
  · rw [Shape.bmaps_extend]; exact hbm
  · intro Rw hRw
    rw [Shape.eblocks_extend] at hRw
    exact hcmp Rw hRw

/-- **A bounded shape with its printed numbers from detector data at a central unit component of `Tc`**: as
`detector_shapePrinted`, with the dimensions and the strings of the shape (`PairShapeDataWords`). -/
theorem detector_shapeWords (idx : SkelInts → ℕ)
    (hB : PairShapeDataWords.{max u v, v} idx) (prm : PairInts)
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
      SkelSupply G.ranges Rm D id_zeroRangeOf prm (pairBndAtIdx idx) valid tests Env) :
    ∃ s₀ : Shape, tyNorm Prog.shapeT s₀ ≤ pairNormAtIdx idx prm ∧ valid s₀.fillUniv = true ∧
      (∀ L, Env L → (s₀.fillUniv.compileV (tests s₀.fillUniv)).Holds (envOf L)) ∧
      ShapeNumbers s₀ (2 * 2 ^ Fintype.card Γ)
        ((2 * 2 ^ Fintype.card Γ * dRm prm.1 (max 1 prm.2.1) (max 1 (prm.2.1 * prm.2.1)) prm.2.2.1) ^ 2)
        (cmpLen prm.1) ∧
      ShapeDims s₀ prm.2.2.1 (dDl prm.1 (max 1 (prm.2.1 * prm.2.1)))
        (dRm prm.1 (max 1 prm.2.1) (max 1 (prm.2.1 * prm.2.1)) prm.2.2.1) (dM prm.1 prm.2.2.2.1 (idx prm.skel)) := by
  obtain ⟨D, κ, hκ, Rm, hcard, hP, hall⟩ := hB (C := Corner (tcDagger Xs gens) o) Corner.dagger G
    (detectorPairSetupC R rows fin Q hc) lt (detector_hasOrthSums sums) Pc hPD selfDual _ _ _ hn hk hkp hp hz
  have := shape_of_supply_words G (pairNormAtIdx idx) (pairBndAtIdx idx) prm
    ((Fintype.card (Option κ) * dRm prm.1 (max 1 prm.2.1) (max 1 (prm.2.1 * prm.2.1)) prm.2.2.1) ^ 2)
    (cmpLen prm.1) (fun dG cnt s => ShapeDims s prm.2.2.1 (dDl prm.1 (max 1 (prm.2.1 * prm.2.1)))
      (dRm prm.1 (max 1 prm.2.1) (max 1 (prm.2.1 * prm.2.1)) prm.2.2.1)
      (dM prm.1 dG (idx (prm.1, prm.2.1, prm.2.2.1, dG, cnt))))
    (fun _ _ _ _ _ h => h.extend _ _) hκ
    (fun dG cnt litN extraN hs Gs h1 h2 h3 => by
      obtain ⟨s₀, A₀, hF, hb, hcm, hkd, h0, h2', hbw, hsw, hM⟩ := hall dG cnt litN extraN hs Gs h1 h2 h3
      exact ⟨s₀, A₀, hF, hb, hcm, ⟨hkd.le.trans hk, h0, h2', hbw, hsw⟩, hM⟩)
    valid tests Env (hbranch D κ hκ Rm hP)
  rw [hcard] at this
  exact this

/-- **Shapes with their printed numbers at every code of a branch** from detector data within integers `params c`:
at every code of the branch denoting a sheet at FRT, a valid shape of size at most `pnorm (params c)` whose completion
has a true sentence, with at most `2 · 2^n` remainders, at most `(2 · 2^n · dRm)²` listed maps and comparisons of at
most `n + 2` letters on at most two remainders, `n = (params c).1`, and with the dimensions and the strings of
`ShapeDims`. -/
theorem detector_shapesWords {sps : Branch → BranchSpec} (b : Branch)
    (idx : SkelInts → ℕ) (params : SheetCode → PairInts)
    (hB : PairShapeDataWords.{max u v, v} idx)
    (h : ∀ (c : SheetCode) (S : SymPlGH.Assembly.EdgeProblem) (L : List ℝ), branchOf c = b →
      Denotes c S → S.IsSheet → S.FRT → Described c S L → DetectorSupplyC.{u, v} sps b (pairBndAtIdx idx) (params c) c L)
    (c : SheetCode) (S : SymPlGH.Assembly.EdgeProblem) (L : List ℝ) (hb : branchOf c = b) (hd : Denotes c S)
    (hS : S.IsSheet) (hF : S.FRT) (hL : Described c S L) :
    ∃ s : Shape, tyNorm Prog.shapeT s ≤ pairNormAtIdx idx (params c) ∧ (sps b).valid c s.fillUniv = true ∧
      (s.fillUniv.compileV ((sps b).tests c s.fillUniv)).Holds (envOf L) ∧
      ShapeNumbers s (2 * 2 ^ (params c).1)
        ((2 * 2 ^ (params c).1 * dRm (params c).1 (max 1 (params c).2.1) (max 1 ((params c).2.1 * (params c).2.1))
          (params c).2.2.1) ^ 2) (cmpLen (params c).1) ∧
      ShapeDims s (params c).2.2.1 (dDl (params c).1 (max 1 ((params c).2.1 * (params c).2.1)))
        (dRm (params c).1 (max 1 (params c).2.1) (max 1 ((params c).2.1 * (params c).2.1)) (params c).2.2.1)
        (dM (params c).1 (params c).2.2.2.1 (idx (params c).skel)) := by
  obtain ⟨C, _, _, _, _, _, _, d, rows, fin, Ξ, Xs, gens, sums, R, Q, o, ho, hc, K, _, _, _, F, G,
    Γ, _, _, lt, Pc, hPD, selfDual, hn, hk, hkp, hp, hz, hbranch⟩ := h c S L hb hd hS hF hL
  obtain ⟨s, hnorm, hv, hh, hnum, hdims⟩ := detector_shapeWords idx hB (params c) d rows fin Xs gens sums R Q o hc
    F G lt Pc hPD selfDual hn hk hkp hp hz ((sps b).valid c) ((sps b).tests c) (· = L) hbranch
  have h2 : 2 * 2 ^ Fintype.card Γ ≤ 2 * 2 ^ (params c).1 :=
    Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (by norm_num) hn)
  exact ⟨s, hnorm, hv, hh L rfl, hnum.mono h2 (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ h2) 2), hdims⟩

end SymPlGH.Paper.OddMomentSharp
