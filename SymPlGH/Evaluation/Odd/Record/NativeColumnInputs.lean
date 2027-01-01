module

public import SymPlGH.Evaluation.Odd.Record.NativeWireChart
public import SymPlGH.Evaluation.Odd.Record.NativeWireStates
public import SymPlGH.Evaluation.Odd.Record.NativeEncodings
public import SymPlGH.Evaluation.Odd.Record.Wire.WireFields
public import SymPlGH.Evaluation.Odd.Record.PinLetters
public import SymPlGH.Evaluation.Odd.Detectors.NativeGram
public import SymPlGH.Evaluation.Odd.Detectors.NativeLiftLines
public import SymPlGH.Evaluation.Odd.Chains.NativeUnits
public import SymPlGH.Decision.Loops.Cut.LiftCharts
public import SymPlGH.Evaluation.Odd.Record.Notation

/-!
# The inputs of the odd columns and the supply of the sorted odd branch on the native span (Section 44)

Section 44 (the ambient arrows between products of `W` and `W^v` are the bimodule maps in the linear span
of the native diagrams on the underlying legs; the table with its detectors, the native states and the sizes),
Section 41 and Theorem 45.2.

For lift data on a chain datum `D` (a bridge `B`, realized units `U` cut at positions, total-zero lifts `X` with their
laws) and a realization `G` of the opened category, read on the native span of the actual class of `D`
(`nativeLifts`, `ChainData.nativeUnits`, `FamBridge.native`, `G.native`):

* `nativeColumnInputs`: **the inputs of the odd columns at the lift detectors of the native lifts**, on the words of the
  wires over the native span, from the table, the encodings, the native states and the sizes of `D`: the letters of the
  natural category from the chart data (`liftOddWOfCharts`), the fields of the words of the wires (`WireFields`,
  `WirePassages`) at the native lifts, the slot leaves of the encoded literal states of the leaf rows read on the native
  span, and the odd realization on the native states (`wire_native_corner`, `wire_native_palette`,
  `wire_native_chart`, the typed letters on their pin charts);
* `castRep`: a mixed replica over a framed product datum read on another number of colours; `card_wireLetter`: the
  realized letters of the words of the wires over the native span are the realized letters of `D`;
* `nativeOddSupplyAt`: **the supply of the sorted odd branch at the lift detectors of the native lifts**
  (`oddSupplyAt_of_lift` on the native span), from the row states, finite spaces of maps, nonzero unit, self-mates and
  sizes of `D`, given the listed data at the native lift detectors.

Every field is stated at the data of `D`, so that an instance passes only facts about `D`.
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
open SymPlGH.Decision.Compile.Bal (OddDetectorData card_aAmbientRealization_embedding)
open SymPlGH.Decision.Compile.Bal.Graded (LiftListedData OddSupplyAt oddSupplyAt_of_lift)
open SymPlGH.Decision.Compile.Bal.OddCol (OddColumnInputs OddLeafRow leafWordD leafLit litQ encVec cupLit
  testedPull sortIota)
open SymPlGH.Decision.Compile.Bal.OddPal (sortK)
open SymPlGH.Evaluation.Odd.Typed (pinLetters pinLetters_realize pinLetters_mem FramedAt ThetaData ComplexMirror)
open SymPlGH.TwoSorted (Presentation ResiduePalette FramedProductData FramedCyclicPresentation)
open SymPlGH.Decision.ReplicaDatum (MixedReplicaOver)
open scoped TensorProduct Matrix

universe u v

/-! ### A mixed replica read on another number of colours -/

/-- **A mixed replica over a framed product datum, read on another number of colours** (`FramedAt.cast`). -/
def castRep {q₀ : ℕ} {Po : Presentation q₀ q₀} {Ro : ResiduePalette Po} {D₀ : FramedProductData Po Ro} {d : ℕ}
    {lam : Fin d → ℕ} {q₁ q₂ : ℕ} (h : q₁ = q₂) (X : FramedAt q₁) (hq₁ : q₀ ^ d = q₁) (hq₂ : q₀ ^ d = q₂)
    (rep : MixedReplicaOver D₀ X.D lam hq₁) : MixedReplicaOver D₀ (X.cast h).D lam hq₂ := by
  subst h
  exact rep

section Letters

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C} {act : ActualClass d}
  {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K} {D : ChainData d act}
  {Pk : Type} {S : Pk → D.native.ProbeSide} [D.native.FamilyLaws S] {Ξ : Type} {side : Ξ → Pk}
  (X : ∀ x, TotalZeroLift (S (side x))) (kP kQ : Pk) (G : BimFunctor d F)

/-- **The realized letters of the words of the wires over the native span are the realized letters of `D`.** -/
theorem card_wireLetter (b : Bool) :
    Fintype.card ((aWordsRealization (G.native act) (lobj X)).obj ((wireWordsChainData X kP kQ).letter b)).bim.ι =
      Fintype.card (G.obj (D.letter b)).bim.ι := by
  cases b <;> rfl

end Letters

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
local notation "OdN" => liftDetectorData B.native (RuN) (XN) (HruN) (FixN) (HutN) (LawN) (SymmN) hn (GramN)

/-! ### The supply -/

/-- **The supply of the sorted odd branch at the lift detectors of the native lifts** (Section 44 and
Theorem 45.2): `oddSupplyAt_of_lift` on the native span, from the row states, the finite spaces of maps, the nonzero
unit and the self-mates of the lifts of `D`, at most `2q` lifts, a reference of dimension at most `k` and realized
probes of dimension at most `p`, given the listed data at the lift detectors of the native lifts. -/
theorem nativeOddSupplyAt (x : SymPlGH.Decision.Compile.Bal.OddInts) (dM gB : ℕ) (c : SymPlGH.Decision.Run.SheetCode)
    (w : SymPlGH.Decision.Branch.PrimCert) (L : List ℝ)
    {ι : Type} [Fintype ι] [DecidableEq ι] {A : StarSubalgebra ℂ (Matrix ι ι ℂ)} {F₀ : RefFrobenius A}
    (G₀ : BimFunctor d F₀) (rows : ∀ Y : C, d.toComplexDagger.RowState Y)
    (fin : ∀ Y Y' : C, FiniteDimensional ℂ (Y ⟶ Y')) (hne : 𝟙 (𝟙_ C) ≠ 0) (mate : SelfMate (d := d) X)
    (hΞ : Fintype.card Ξ ≤ 2 * SymPlGH.Decision.Compile.Bal.oddTableQ x.1 x.2.1)
    (hk : F₀.k ≤ SymPlGH.Decision.Compile.Bal.oddTableK (SymPlGH.Decision.Compile.Bal.oddTableQ x.1 x.2.1))
    (hp : ∀ y, Fintype.card (G₀.obj (S (side y)).probe.obj).bim.ι ≤
      SymPlGH.Decision.Compile.Bal.oddDimP (SymPlGH.Decision.Compile.Bal.oddTableQ x.1 x.2.1))
    (hlist : LiftListedData B.native (RuN) (XN) (HruN) (FixN) (HutN) (LawN) (SymmN) hn (GramN) x dM gB c w L
      (G₀.native act) (fun Y => NativeSpan.rowState (rows Y.obj)) (NativeSpan.finiteDimensional fin)
      (native_selfMate X mate)) :
    OddSupplyAt.{1, v} x dM gB c w L :=
  oddSupplyAt_of_lift B.native (RuN) (XN) (HruN) (FixN) (HutN) (LawN) (SymmN) hn (GramN) x dM gB c w L (G₀.native act)
    (fun Y => NativeSpan.rowState (rows Y.obj)) (NativeSpan.finiteDimensional fin) (NativeSpan.unit_ne_zero hne)
    (native_selfMate X mate) hΞ hk hp hlist

/-! ### The column inputs -/

set_option hygiene false in
local notation "Rows" => Option (OddLeafRow cc)

set_option hygiene false in
local notation "Lst" => TwistLines.slotLeaves Tl e he (Option (OddLeafRow cc)) (leafWordD cc)
  fun ρ => encVec G D enc (leafWordD cc ρ) (leafLit cc (sortIota cc) ρ)

set_option hygiene false in
local notation "LstN" => wireLeaves (XN) kP kQ (Tl.native (act := act)) (Tl.nativeLeaves (Lst))

/-- **The inputs of the odd columns at the lift detectors of the native lifts** (Section 44;
the inputs of `OddColumnInputs`), on the words of the wires over the native span:

* the letters of the natural category from the chart data, the full support and the maps `Ψ` of `D` into the product
  of its probe sides;
* the words of the wires over the native span with the embedding into the ambient and its unitaries;
* the slot leaves of the encoded literal states of the leaf rows, read on the native span; the products of two
  expressions on one line, the projection rule, the tuple bound and the cups from those of `D`;
* the encodings of `D` read on the native span, the encodings of the sorts, and the leaf sums;
* the typed letters of a framed product datum on their pin charts, with the native states of `D` (carried along by
  the actual maps of `D`, containing the columns of the table, and decoded on the tested word as typed states);
* the replica of the cyclic datum, the sizes of the letters and probes of `D`, and the integers. -/
def nativeColumnInputs (x : SymPlGH.Decision.Compile.Bal.OddInts) (c : SymPlGH.Decision.Run.SheetCode)
    (w : SymPlGH.Decision.Branch.PrimCert) (cc : SymPlGH.Decision.Branch.CycCode) [NeZero cc.2.2.1]
    (hcc : SymPlGH.Decision.Branch.cycOf c w = some cc)
    (τ : d.toComplexDagger.RowState (𝟙_ C)) (hfs : D.FullSupport) (c₀ : Fin D.hL × Fin D.hR)
    (CD₀ : D.ChartData c₀) (pc qc : Fin D.hL × Fin D.hR → Pk) (Ψc : ∀ c', D.SidePsi (S (pc c')) (S (qc c')) c')
    (lifts : ∀ a : Pk, ∃ y : Ξ, side y = a) (kP kQ : Pk)
    {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K} {G : BimFunctor d F}
    (Tl : TwistLines D G) [Fintype Tl.Gl] (e : Tl.Gl → K ⊗[ℂ] K)
    (he : ∀ g k, TensorProduct.map LinearMap.id (LinearMap.mulRight ℂ k) (e g) =
      TensorProduct.map (LinearMap.mulLeft ℂ (Tl.aut g k)) LinearMap.id (e g))
    (hsum : ∑ g, e g = 1 ⊗ₜ 1) (enc : ∀ b, Fin (litQ cc) → (G.obj (D.letter b)).bim.ι → ℂ)
    (hmix : Tl.RealMixed (lst := Lst))
    (hrule : ∀ (y : Ξ) (T : List Bool) (A : D.wordObj T ⟶ D.wordObj T) (s : ℂ), A ∈ act.actual → s ≠ 0 →
      (s⁻¹ • A) ≫ (s⁻¹ • A) = s⁻¹ • A → WordNatural (X y).wordPassage (s⁻¹ • A))
    {hh : ℕ} (htup : WordPassages.LineTuples (fun y => Tl.wordPassages (lst := Lst) (fun T => (X y).wordPassage T))
      (SymPlGH.Decision.Compile.Bal.oddTableN (SymPlGH.Decision.Compile.Bal.oddTableQ x.1 x.2.1) hh))
    (hhx : hh = x.2.1)
    (hrorth : ∀ b i j (z : K), star (enc b j) ⬝ᵥ ((G.obj (D.letter b)).bim.right (MulOpposite.op z) *ᵥ enc b i) =
      if i = j then F.τ z else 0)
    (htwist : ∀ g b i, (Tl.twist g b).U *ᵥ enc b i = enc b i)
    (hcup : ∀ b, mat (TwistLines.realCup D G b) *ᵥ unitVec F = ∑ i : Fin (litQ cc), ∑ j : Fin (litQ cc),
      cupLit cc b (i * litQ cc + j) 0 • balancedVec (enc b i) (enc (!b) j))
    (hboxed : ∀ y, SymPlGH.Decision.Compile.Boxed (litQ cc ^ sortK cc y) (litQ cc) (sortIota cc y))
    (hiso : ∀ y, SymPlGH.Decision.Compile.fmul (litQ cc) (litQ cc ^ sortK cc y) (litQ cc)
      (SymPlGH.Decision.Compile.fadj (litQ cc ^ sortK cc y) (litQ cc) (sortIota cc y)) (sortIota cc y) =
        SymPlGH.Decision.Compile.fid (litQ cc))
    {P₀ : Presentation (litQ cc) (litQ cc)} {R₀ : ResiduePalette P₀} (Dr : FramedProductData P₀ R₀)
    (T : SymPlGH.Evaluation.Odd.Typed.ThetaData Dr.residuePalette Dr.presentation.field.complexEmbedding)
    (Mi : SymPlGH.Evaluation.Odd.Typed.ComplexMirror Dr.residuePalette Dr.presentation.field.complexEmbedding)
    (ℓ : SymPlGH.Evaluation.Odd.Typed.Letter Dr.residuePalette) (hℓ : ℓ.1 = false)
    (nat : ∀ w : List Bool, Submodule ℂ ((G.obj (D.wordObj w)).bim.ι → ℂ))
    (hnat : ∀ {w w' : List Bool} (B' : D.wordObj w ⟶ D.wordObj w'), B' ∈ act.actual →
      ∀ v ∈ nat w, mat (G.map B') *ᵥ v ∈ nat w')
    (hpal : ∀ (g : Tl.Gl) (e' : LineExpr (Tl.lineData _ _ _ (Lst)) g), mat e'.ev *ᵥ unitVec F ∈ nat e'.wd)
    (hchart : ∀ u ∈ nat (List.replicate (2 * 2 ^ (cc.1 + 1)) false),
      ∃ φ ∈ (SymPlGH.Evaluation.Odd.Typed.typedAlphabet Dr.residuePalette
          Dr.presentation.field.complexEmbedding).homSpan .empty (.tensor (.letter ℓ) (.letter ℓ)),
        SymPlGH.Decision.Diagram.flat (C := SymPlGH.Decision.Compile.Bal.OddCol.litC cc) 2 0
          (fun ys _ => star (encVec G D enc (List.replicate (2 * 2 ^ (cc.1 + 1)) false)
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
    (hW : ∀ b, Fintype.card (G.obj (D.letter b)).bim.ι ≤
      SymPlGH.Decision.Compile.Bal.oddDimP (SymPlGH.Decision.Compile.Bal.oddTableQ x.1 x.2.1))
    (hp : ∀ y, Fintype.card (G.obj (S (side y)).probe.obj).bim.ι ≤
      SymPlGH.Decision.Compile.Bal.oddDimP (SymPlGH.Decision.Compile.Bal.oddTableQ x.1 x.2.1))
    (period_eq : x.2.1 = 2 ^ (cc.1 + 1)) (leaf_len : ∀ ρ, (leafWordD cc ρ).length ≤ x.2.2.1)
    (two_le : 2 ≤ x.2.2.1) :
    OddColumnInputs x c w (OdN) (aAmbientRealization (G.native act) (lobj (XN))) where
  cc := cc
  cc_eq := hcc
  hL := D.hL
  hR := D.hR
  W := liftOddWOfCharts B.native (RuN) (XN) (HruN) (FixN) (HutN) (LawN) (SymmN) hn (GramN)
    (NativeSpan.rowState τ) (ChainData.native_fullSupport hfs) c₀ CD₀.native pc qc
    (fun c' => ChainData.nativePsi (Ψc c')) lifts
  Cw := AWords (lobj (XN))
  dw := AWords.dagger (NativeSpan.dagger act) (lobj (XN))
  Gw := aWordsRealization (G.native act) (lobj (XN))
  E := Mat_.embedding (AWords (lobj (XN)))
  dagE := wireWords_dagE (XN)
  μE_natural := wireWords_μE_natural B.native.real (RuN) (XN) (HruN) (FixN) (HutN) (LawN)
  εE_natural := wireWords_εE_natural B.native.real (RuN) (XN) (HruN) (FixN) (HutN) (LawN)
  ψ := (aWordsRealization (G.native act) (lobj (XN))).envelopeEmbeddingIso
  ψ_unitary := (aWordsRealization (G.native act) (lobj (XN))).envelopeEmbeddingIso_unitary
  ψ_natural f := (aWordsRealization (G.native act) (lobj (XN))).envelopeEmbeddingIso_natural f
  ψ_μ := (aWordsRealization (G.native act) (lobj (XN))).envelopeEmbeddingIso_μ
  ψ_ε := (aWordsRealization (G.native act) (lobj (XN))).envelopeEmbeddingIso_ε
  act := (aWordsAct (NativeSpan.nativeAct act) (lobj (XN))).scaleClosure
  D := wireWordsChainData (XN) kP kQ
  letter_eq := wireWords_letter_eq B.native.real (RuN) (XN) (HruN) (FixN) (HutN) (LawN) kP kQ
  Tl := (Tl.native (act := act)).toWireWords (XN) kP kQ
  m := Fintype.card (Option (OddLeafRow cc) × Tl.Gl)
  grp := TwistLines.slotLeafRow Tl (Option (OddLeafRow cc))
  ll := TwistLines.slotLeafLine Tl (Option (OddLeafRow cc))
  lst := LstN
  amb := wireWords_amb (XN) kP kQ (Tl.native (act := act)) (Tl.native_realMixed hmix)
  rule := wireWords_rule B.native.real (RuN) (XN) (HruN) (FixN) (HutN) (LawN) kP kQ (native_projRule X hrule)
  tup := hhx ▸ wireWords_tup B.native.real (RuN) (XN) (HruN) (FixN) kP kQ (HutN) (LawN) (Tl.native (act := act))
    (Tl.nativeLeaves (Lst)) (Tl.native_lineTuples_lifts X htup)
  cup_natural := wireWords_cup_natural B.native.real (RuN) (XN) (HruN) (FixN) (HutN) (LawN) kP kQ
  enc := wireEnc (XN) kP kQ (G.native act) (nativeEnc enc)
  enc_rorth := wireEnc_rorth (XN) kP kQ (G.native act) (nativeEnc enc) (nativeEnc_rorth enc hrorth)
  cup_val := wireEnc_cup_val (XN) kP kQ (G.native act) (nativeEnc enc)
    (fun b i j => cupLit cc b (i * litQ cc + j) 0) (native_cupVal enc _ hcup)
  twist_fix := wireEnc_twist_fix (XN) kP kQ (G.native act) (Tl.native (act := act)) (nativeEnc enc)
    (nativeEnc_twist_fix Tl enc htwist)
  iota := sortIota cc
  iota_boxed := hboxed
  iota_iso := hiso
  leaf_sum := native_leaf_sum (XN) kP kQ Tl e he hsum (Option (OddLeafRow cc)) (leafWordD cc)
    (leafLit cc (sortIota cc)) enc
  P₀ := P₀
  R₀ := R₀
  Dr := Dr
  Λ := SymPlGH.Evaluation.Odd.Typed.Letter Dr.residuePalette
  Al := SymPlGH.Evaluation.Odd.Typed.typedAlphabet Dr.residuePalette Dr.presentation.field.complexEmbedding
  Bk := pinLetters T
  Y := .tensor (.letter ℓ) (.letter ℓ)
  ℓ := ℓ
  ℓ' := ℓ
  hℓ := hℓ
  hℓ' := hℓ
  mem := pinLetters_mem T
  natStates := wireStates (XN) kP kQ (G.native act) (nativeStates nat)
  fib :=
    { corner := wire_native_corner (XN) kP kQ nat hnat (OdN)
      palette := wire_native_palette (XN) kP kQ Tl (Lst) nat hpal
      word := pinLetters_realize T _
      chart := wire_native_chart (XN) kP kQ cc (pinLetters T) (.tensor (.letter ℓ) (.letter ℓ)) enc nat hchart }
  q₀ := q₀
  q₀_eq := q₀_eq
  Po := Po
  Ro := Ro
  D₀ := D₀
  period₀ := period₀
  C₀ := C₀
  raw := raw
  N := N
  roots := roots
  even := even
  lam := lam
  detects := detects
  coprime := coprime
  lam_pos := lam_pos
  hq := hq
  rep := rep
  theta := T
  mirror := Mi
  card_letter b := (card_wireLetter (XN) kP kQ G b).trans_le (hW b)
  card_chain p := (card_aAmbientRealization_embedding (G.native act) (lobj (XN))
    (FreeMonoidalCategory.of (Sum.inr (Sum.inl (side p))))).trans_le (hp p)
  period_eq := period_eq
  leaf_len := leaf_len
  two_le := two_le

end Native

end SymPlGH.Evaluation.Odd.Detectors.Alpha
