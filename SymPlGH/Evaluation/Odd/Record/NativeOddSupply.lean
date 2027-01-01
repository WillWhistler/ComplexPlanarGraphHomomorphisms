module

public import SymPlGH.Evaluation.Odd.Record.NativeColumnInputs
public import SymPlGH.Decision.Compile.Bal.OddCol.SumTop
public import SymPlGH.Evaluation.Odd.Record.Notation

/-!
# The supply of the sorted odd branch from the column inputs on the native span (Section 44)

Section 44 (the table with the detectors, the native states, the
sizes) and Section 43.

For lift data on a chain datum `D` and a realization `G₀` of the opened category on a reference algebra of matrices,
read on the native span of the actual class of `D`:

* `nativeOddSupplyAt_of_inputs`: **the supply of the sorted odd branch** (`OddSupplyAt` at the bound `oddGB x`) from
  the facts of `D` that make the column inputs at the native lift detectors (`nativeColumnInputs`), the row states,
  finite spaces of maps, nonzero unit and self-mates of `D`, at most `2q` lifts, a reference of positive dimension at
  most `k`, a certificate with normalized moments and two-power table on at most `x.1` colours, at most `oddLeafN x`
  leaves of the table, and integers that fit the odd column supply: the listed data come from the column inputs
  (`liftListedData_of_inputs`), the supply from the listed data (`nativeOddSupplyAt`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Detectors.Alpha

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains
  SymPlGH.Evaluation.Odd.Chains.BimCat SymPlGH.Evaluation.Odd.Detectors SymPlGH.Decision.Spaces.Pair
  SymPlGH.Decision.Loops.Cut
open SymPlGH.Decision.Compile.Bal.Graded (OddSupplyAt)
open SymPlGH.Decision.Compile.Bal.OddCol (OddLeafRow leafWordD leafLit litQ encVec cupLit sortIota NormMoments
  NormCExp OddFits oddGB oddLeafN liftListedData_of_inputs)
open SymPlGH.Decision.Compile.Bal.OddPal (sortK)
open SymPlGH.Evaluation.Odd.Typed (pinLetters)
open SymPlGH.TwoSorted (Presentation ResiduePalette FramedProductData FramedCyclicPresentation)
open SymPlGH.Decision.ReplicaDatum (MixedReplicaOver)
open scoped TensorProduct Matrix

universe u v

section Native

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C} {act : ActualClass d}
  {D : ChainData d act} {Pk : Type} {S : Pk → D.ProbeSide} [D.FamilyLaws S] (B : FamBridge D S)
  (U : ∀ p, D.UnitRealization (S p)) (hU : ∀ p, (U p).AtPosition)
  {Ξ : Type} [Fintype Ξ] [LinearOrder Ξ] {side : Ξ → Pk} (X : ∀ x, TotalZeroLift (S (side x)))
  (fix : ∀ x, (S (side x)).unitPow (X x).n ≫ (X x).proj = (S (side x)).unitPow (X x).n)
  (hut : ∀ a b, (D.probeWordPassage (S a) (B.real b).word).Transparent ((S b).probe.unit ≫ (B.real b).incl))
  (law : ∀ x, AnchorLaw (X x).wordPassage) (symm : LiftSymm B.real X) (hn : ∀ x, (X x).n = 2)
  (gram : Gram X hn)

open scoped Record.Notation.XN_RuN_etc

set_option hygiene false in
local notation "Lst" => TwistLines.slotLeaves Tl e he (Option (OddLeafRow cc)) (leafWordD cc)
  fun ρ => encVec G₀ D enc (leafWordD cc ρ) (leafLit cc (sortIota cc) ρ)

include B U hU X fix hut law symm hn gram in
/-- **The supply of the sorted odd branch from the column inputs on the native span** (Section 44 and
Theorem 45.2): the column inputs at the native lift detectors from the facts of `D` (`nativeColumnInputs`), the
listed data from the column inputs (`liftListedData_of_inputs`) and the supply from the listed data
(`nativeOddSupplyAt`), at the bound `oddGB x` of the integers `x`. -/
theorem nativeOddSupplyAt_of_inputs (x : SymPlGH.Decision.Compile.Bal.OddInts) (c : SymPlGH.Decision.Run.SheetCode)
    (w : SymPlGH.Decision.Branch.PrimCert) (L : List ℝ) (cc : SymPlGH.Decision.Branch.CycCode) [NeZero cc.2.2.1]
    (hcc : SymPlGH.Decision.Branch.cycOf c w = some cc)
    {ι : Type} [Fintype ι] [DecidableEq ι] {A : StarSubalgebra ℂ (Matrix ι ι ℂ)} {F₀ : RefFrobenius A}
    {G₀ : BimFunctor d F₀} (rows : ∀ Y : C, d.toComplexDagger.RowState Y)
    (fin : ∀ Y Y' : C, FiniteDimensional ℂ (Y ⟶ Y')) (hne : 𝟙 (𝟙_ C) ≠ 0) (mate : SelfMate (d := d) X)
    (hfs : D.FullSupport) (c₀ : Fin D.hL × Fin D.hR)
    (CD₀ : D.ChartData c₀) (pc qc : Fin D.hL × Fin D.hR → Pk) (Ψc : ∀ c', D.SidePsi (S (pc c')) (S (qc c')) c')
    (lifts : ∀ a : Pk, ∃ y : Ξ, side y = a) (kP kQ : Pk)
    (Tl : TwistLines D G₀) [Fintype Tl.Gl] (e : Tl.Gl → A ⊗[ℂ] A)
    (he : ∀ g k, TensorProduct.map LinearMap.id (LinearMap.mulRight ℂ k) (e g) =
      TensorProduct.map (LinearMap.mulLeft ℂ (Tl.aut g k)) LinearMap.id (e g))
    (hsum : ∑ g, e g = 1 ⊗ₜ 1) (enc : ∀ b, Fin (litQ cc) → (G₀.obj (D.letter b)).bim.ι → ℂ)
    (hmix : Tl.RealMixed (lst := Lst))
    (hrule : ∀ (y : Ξ) (T : List Bool) (f : D.wordObj T ⟶ D.wordObj T) (s : ℂ), f ∈ act.actual → s ≠ 0 →
      (s⁻¹ • f) ≫ (s⁻¹ • f) = s⁻¹ • f → WordNatural (X y).wordPassage (s⁻¹ • f))
    {hh : ℕ} (htup : WordPassages.LineTuples (fun y => Tl.wordPassages (lst := Lst) (fun T => (X y).wordPassage T))
      (SymPlGH.Decision.Compile.Bal.oddTableN (SymPlGH.Decision.Compile.Bal.oddTableQ x.1 x.2.1) hh))
    (hhx : hh = x.2.1)
    (hrorth : ∀ b i j (z : A), star (enc b j) ⬝ᵥ ((G₀.obj (D.letter b)).bim.right (MulOpposite.op z) *ᵥ enc b i) =
      if i = j then F₀.τ z else 0)
    (htwist : ∀ g b i, (Tl.twist g b).U *ᵥ enc b i = enc b i)
    (hcup : ∀ b, mat (TwistLines.realCup D G₀ b) *ᵥ unitVec F₀ = ∑ i : Fin (litQ cc), ∑ j : Fin (litQ cc),
      cupLit cc b (i * litQ cc + j) 0 • balancedVec (enc b i) (enc (!b) j))
    (hboxed : ∀ y, SymPlGH.Decision.Compile.Boxed (litQ cc ^ sortK cc y) (litQ cc) (sortIota cc y))
    (hiso : ∀ y, SymPlGH.Decision.Compile.fmul (litQ cc) (litQ cc ^ sortK cc y) (litQ cc)
      (SymPlGH.Decision.Compile.fadj (litQ cc ^ sortK cc y) (litQ cc) (sortIota cc y)) (sortIota cc y) =
        SymPlGH.Decision.Compile.fid (litQ cc))
    {P₀ : Presentation (litQ cc) (litQ cc)} {R₀ : ResiduePalette P₀} (Dr : FramedProductData P₀ R₀)
    (T : SymPlGH.Evaluation.Odd.Typed.ThetaData Dr.residuePalette Dr.presentation.field.complexEmbedding)
    (Mi : SymPlGH.Evaluation.Odd.Typed.ComplexMirror Dr.residuePalette Dr.presentation.field.complexEmbedding)
    (ℓ : SymPlGH.Evaluation.Odd.Typed.Letter Dr.residuePalette) (hℓ : ℓ.1 = false)
    (nat : ∀ w : List Bool, Submodule ℂ ((G₀.obj (D.wordObj w)).bim.ι → ℂ))
    (hnat : ∀ {w w' : List Bool} (B' : D.wordObj w ⟶ D.wordObj w'), B' ∈ act.actual →
      ∀ v ∈ nat w, mat (G₀.map B') *ᵥ v ∈ nat w')
    (hpal : ∀ (g : Tl.Gl) (e' : LineExpr (Tl.lineData _ _ _ (Lst)) g), mat e'.ev *ᵥ unitVec F₀ ∈ nat e'.wd)
    (hchart : ∀ u ∈ nat (List.replicate (2 * 2 ^ (cc.1 + 1)) false),
      ∃ φ ∈ (SymPlGH.Evaluation.Odd.Typed.typedAlphabet Dr.residuePalette
          Dr.presentation.field.complexEmbedding).homSpan .empty (.tensor (.letter ℓ) (.letter ℓ)),
        SymPlGH.Decision.Diagram.flat (C := SymPlGH.Decision.Compile.Bal.OddCol.litC cc) 2 0
          (fun ys _ => star (encVec G₀ D enc (List.replicate (2 * 2 ^ (cc.1 + 1)) false)
            fun r _ => if r = SymPlGH.Decision.Diagram.idx (ys.flatMap (List.replicate (2 ^ (cc.1 + 1)))) then 1
              else 0) ⬝ᵥ u) =
        SymPlGH.Decision.Compile.matFM (dim := fun _ => litQ cc) (X := .empty)
          (Y := (pinLetters T).realization.realize (.tensor (.letter ℓ) (.letter ℓ)))
          ((pinLetters T).realization.chart (.tensor (.letter ℓ) (.letter ℓ)) * φ))
    (q₀ : ℕ) [NeZero q₀] (q₀_eq : q₀ = w.n) {Po : Presentation q₀ q₀} {Ro : ResiduePalette Po}
    (D₀ : FramedProductData Po Ro) {period₀ : ℕ} (C₀ : FramedCyclicPresentation D₀ period₀)
    (raw : C₀.HasFiniteRawType) (N : ℕ) (roots : SymPlGH.Decision.ReplicaDatum.RootsAt D₀.presentation N)
    (even : Even N) (lam : Fin (3 + 1) → ℕ) (detects : SymPlGH.Decision.Arithmetic.DetectsTorsion N lam)
    (coprime : ∀ i, (lam i).Coprime N) (lam_pos : ∀ i, 0 < lam i) (hq : q₀ ^ (3 + 1) = litQ cc)
    (rep : MixedReplicaOver D₀ Dr (fun i => lam (Fin.rev i)) hq)
    (hW : ∀ b, Fintype.card (G₀.obj (D.letter b)).bim.ι ≤
      SymPlGH.Decision.Compile.Bal.oddDimP (SymPlGH.Decision.Compile.Bal.oddTableQ x.1 x.2.1))
    (hp : ∀ y, Fintype.card (G₀.obj (S (side y)).probe.obj).bim.ι ≤
      SymPlGH.Decision.Compile.Bal.oddDimP (SymPlGH.Decision.Compile.Bal.oddTableQ x.1 x.2.1))
    (period_eq : x.2.1 = 2 ^ (cc.1 + 1)) (leaf_len : ∀ ρ, (leafWordD cc ρ).length ≤ x.2.2.1)
    (two_le : 2 ≤ x.2.2.1)
    (hΞ : Fintype.card Ξ ≤ 2 * SymPlGH.Decision.Compile.Bal.oddTableQ x.1 x.2.1)
    (hk : F₀.k ≤ SymPlGH.Decision.Compile.Bal.oddTableK (SymPlGH.Decision.Compile.Bal.oddTableQ x.1 x.2.1))
    (hk0 : 0 < F₀.k) (hmom : NormMoments w) (hwn : w.n ≤ x.1) (hcexp : NormCExp w)
    (hm : Fintype.card (Option (OddLeafRow cc) × Tl.Gl) ≤ oddLeafN x) (hx : OddFits x) :
    OddSupplyAt.{1, v} x (SymPlGH.Decision.Compile.Bal.OddCol.reqLenLib x) (oddGB x) c w L :=
  nativeOddSupplyAt B U hU X fix hut law symm hn gram x (SymPlGH.Decision.Compile.Bal.OddCol.reqLenLib x) (oddGB x) c w L G₀ rows fin hne mate hΞ hk hp
    (liftListedData_of_inputs B.native (RuN) (XN) (HruN) (FixN) (HutN) (LawN) (SymmN) hn (GramN) x c w L
      (G₀.native act) (fun Y => NativeSpan.rowState (rows Y.obj)) (NativeSpan.finiteDimensional fin)
      (native_selfMate X mate)
      (nativeColumnInputs B U hU X fix hut law symm hn gram x c w cc hcc (rows (𝟙_ C)) hfs c₀ CD₀ pc qc Ψc lifts
        kP kQ Tl e he hsum enc hmix hrule htup hhx hrorth htwist hcup hboxed hiso Dr T Mi ℓ hℓ nat hnat hpal hchart
        q₀ q₀_eq D₀ C₀ raw N roots even lam detects coprime lam_pos hq rep hW hp period_eq leaf_len two_le)
      hk hk0 hΞ hmom hwn hcexp hm hx)

end Native

end SymPlGH.Evaluation.Odd.Detectors.Alpha
