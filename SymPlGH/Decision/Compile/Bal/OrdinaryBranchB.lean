module

public import SymPlGH.Decision.Compile.Bal.DetectorBranchB
public import SymPlGH.Decision.Spaces.Pair.StrandData
public import SymPlGH.Decision.Spaces.Pair.RangeDuals
public import SymPlGH.Algorithm.Basic
public import SymPlGH.Algorithm.PrimrecFactorial

/-!
# Bounded completeness of the ordinary branch with a nonzero odd moment

See Section 43.

**Sizes** (Theorem 43.9). From the even period `l` of Section 43, an upper bound `q` on the order of the replicated
core, the leaf length `w` of Theorem 43.9, and the number `cnt`, literal size `litN` and identity size `extraN`
of the listed constants, generators and identities of the shape, `ordParams` gives the integers of
Theorem 43.9 for the pair criterion with the single self-dual generator `P = F(A)`:
* `n = 1` generator;
* reference dimension `k = q!`, at least the dimension of the pointed regular frame of the replicated
  code, the number of its pointed regular lists (Lemma 13.28 and Theorem 43.9: the regular frame has dimension at
  most `k = q!`);
* bimodule dimension `p = k · max 1 q`, at least the dimension `k q` of the opened strand `P = F(A)`
  over the frame (Theorem 43.9: one generator `P` of dimension at most `p = kq`);
* word length `dG = 3 u` with `u = 2 ^ N · w` and `N = 3 ^ (l · q⁴)`, at least the tuple bound
  `3 ^ (φ(l) q⁴)` of Lemma 42.3 since `φ(l) ≤ l`.

**Completeness** (`ordinary_branchCompleteB`). At FRT the branch supplies an ambient with orthogonal
sums natural for the passage of the strand, the detector data of Section 43 (`StrandDetectorData`: an
opened strand on a unit component with its position group and its opened self-exchange as a passage), an
ambient self-duality of the detector objects (`AmbientDuals`, giving the conjugate detectors by
`AmbientDuals.centralDuals`), a simple unit `o` of `Tc`, a realization of the corner in bimodules, and the
row data of Theorem 43.4. The detectors, their ranges, the pair data (`StrandDetectorData.pairData`), the
self-duality (`componentSelfDual`) and the bound on the realized central letters
(`StrandDetectorData.letter_card_le`) are derived, and `detector_branchCompleteB` concludes with size
`pnorm (ordParams …)`.
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Compile.Bal

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.CompactOpening SymPlGH.ComplexDagger SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Words
open SymPlGH.Decision.Spaces.Sharp SymPlGH.Decision.Spaces.Pair SymPlGH.Tensor.Symmetry
open SymPlGH.Decision.Spaces.Fibres SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Symmetric
open SymPlGH.Decision.Run SymPlGH.Decision.RealTest SymPlGH.Evaluation.Odd.Chains
open SymPlGH.Decision.Compile SymPlGH.Decision.Bounded SymPlGH.Algorithm.Language SymPlGH.Decision.Branch

attribute [local instance] karoubiLinear
attribute [local instance] IdempotentCompletion.monoidal
attribute [local instance] CompactOpening.karoubi_monoidal_preadditive
attribute [local instance] CompactOpening.karoubi_monoidal_linear
attribute [local instance] Corner.monoidal

universe u v

/-! ### Sizes -/

/-- The integers `(l, q, w, cnt, litN, extraN)` of the ordinary branch read from a code. -/
abbrev OrdInts := ℕ × ℕ × ℕ × ℕ × ℕ × ℕ

/-- Reference dimension `k = q!`: the pointed regular frame of the replicated code has at most `q!`
pointed regular lists (Lemma 13.28 and Theorem 43.9). -/
def ordDimK (q : ℕ) : ℕ := q.factorial

/-- Length bound `max 1 q` of the opened strand over the frame: the strand has at most `q` coordinates
(Theorem 43.9: the code has at most `q` points). -/
def ordLenB (q : ℕ) : ℕ := max 1 q

/-- Bimodule dimension `p = k · ordLenB q` (Theorem 43.9). -/
def ordDimP (q : ℕ) : ℕ := ordDimK q * ordLenB q

/-- Tuple bound `N = 3 ^ (l q⁴)` (Theorem 43.9 and Lemma 42.3, `φ(l) ≤ l`). -/
def ordTuples (l q : ℕ) : ℕ := 3 ^ (l * q ^ 4)

/-- Word length `d = 3 u` with `u = 2 ^ N w` (Theorem 43.9: `d = 3u` bounds the total input and output
lengths). -/
def ordWordLen (l q w : ℕ) : ℕ := 3 * (2 ^ ordTuples l q * w)

/-- **The integers of the bound of Theorem 43.9 for the ordinary branch**. -/
def ordParams (x : OrdInts) : PairInts :=
  (1, ordDimP x.2.1, ordDimK x.2.1, ordWordLen x.1 x.2.1 x.2.2.1, x.2.2.2.1, x.2.2.2.2.1, x.2.2.2.2.2)

/-- The reference dimension `ordDimK q` of the ordinary branch is at most `ordDimP q`. -/
theorem ordDimK_le_ordDimP (q : ℕ) : ordDimK q ≤ ordDimP q :=
  Nat.le_mul_of_pos_right _ (lt_of_lt_of_le Nat.one_pos (le_max_left 1 q))

/-- The function `ordDimK` is primitive recursive. -/
theorem ordDimK_primrec : Primrec ordDimK :=
  SymPlGH.Algorithm.primrec_factorial.of_eq fun _ => rfl

/-- The function `ordParams` is primitive recursive. -/
theorem ordParams_primrec : Primrec ordParams := by
  have hpow := SymPlGH.Algorithm.primrec₂_natPow
  have hq : Primrec fun x : OrdInts => x.2.1 := Primrec.fst.comp Primrec.snd
  have hl : Primrec fun x : OrdInts => x.1 := Primrec.fst
  have hw : Primrec fun x : OrdInts => x.2.2.1 := Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have hk : Primrec fun x : OrdInts => ordDimK x.2.1 := ordDimK_primrec.comp hq
  have hp : Primrec fun x : OrdInts => ordDimP x.2.1 :=
    Primrec.nat_mul.comp hk (Primrec.nat_max.comp (Primrec.const 1) hq)
  have hN : Primrec fun x : OrdInts => ordTuples x.1 x.2.1 :=
    hpow.comp (Primrec.const 3) (Primrec.nat_mul.comp hl (hpow.comp hq (Primrec.const 4)))
  have hd : Primrec fun x : OrdInts => ordWordLen x.1 x.2.1 x.2.2.1 :=
    Primrec.nat_mul.comp (Primrec.const 3) (Primrec.nat_mul.comp (hpow.comp (Primrec.const 2) hN) hw)
  have hrest : Primrec fun x : OrdInts => x.2.2.2 := Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
  exact Primrec.pair (Primrec.const 1) (Primrec.pair hp (Primrec.pair hk (Primrec.pair hd hrest)))

/-- The size bound of the ordinary branch: `pnorm` at the integers of `ordParams`. -/
def ordSize (pnorm : PairInts → ℕ) (ints : SheetCode → OrdInts) (c : SheetCode) : ℕ :=
  pnorm (ordParams (ints c))

/-- `ordSize` is computable in its arguments. -/
theorem ordSize_computable {pnorm : PairInts → ℕ} (hpnorm : Computable pnorm)
    {ints : SheetCode → OrdInts} (hints : Computable ints) : Computable (ordSize pnorm ints) :=
  hpnorm.comp (ordParams_primrec.to_comp.comp hints)

/-! ### Completeness -/

/-- **The listed data of the ordinary branch at a realized corner** (Section 43): at every
unitary inclusion of the compressed strand in a range, the data the branch lists on every skeleton within
the integers `ordParams ns` (`SkelSupply`): declared slots and generators, and at every skeleton appended
slots and further identities making the branch valid with its literals at `L`, its identities and its linear
tests at the bimodule readings. -/
def OrdListData (sps : Branch → BranchSpec) (c : SheetCode) (L : List ℝ) (ns : OrdInts)
    (bnd : SkelInts → ℕ)
    {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
    [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C} (Sd : StrandDetectorData d)
    (o : 𝟙_ (NaturalComponent Sd.Xs Sd.gens) ⟶ 𝟙_ (NaturalComponent Sd.Xs Sd.gens))
    [Fact (UnitProj (tcDagger Sd.Xs Sd.gens) o)]
    {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K}
    (G : BimFunctor (Corner.dagger (d := tcDagger Sd.Xs Sd.gens) (o := o)) F) : Prop :=
  ∀ (D : Bool → TargetRanges (Corner.dagger (d := tcDagger Sd.Xs Sd.gens) (o := o))) (κ : Type)
    (_ : Fintype κ) (Rm : κ → TargetRanges (Corner.dagger (d := tcDagger Sd.Xs Sd.gens) (o := o))),
    (∃ (i : κ) (w : incl (Corner.dagger (d := tcDagger Sd.Xs Sd.gens) (o := o))
        (cmp o (incl (tcDagger Sd.Xs Sd.gens) Sd.A.obj)) ⟶ Rm i),
      IsUnitary (DaggerKaroubi.monoidalDagger (Corner.dagger (d := tcDagger Sd.Xs Sd.gens) (o := o))) w) →
    SkelSupply G.ranges Rm D id_zeroRangeOf (ordParams ns) bnd ((sps .ordinaryOdd).valid c)
      ((sps .ordinaryOdd).tests c) (· = L)

/-- **The realization and row data of the ordinary branch at an ambient** (Section 43): a
realization `G` of the corner of `Tc` at the simple unit `o` in bimodules over a reference Frobenius
algebra `F`, with the dimension bounds of `ns`, and the listed data at `G` (`OrdListData`). -/
def OrdRowData (sps : Branch → BranchSpec) (c : SheetCode) (L : List ℝ) (ns : OrdInts)
    (bnd : SkelInts → ℕ)
    {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
    [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C} (Sd : StrandDetectorData d)
    (o : 𝟙_ (NaturalComponent Sd.Xs Sd.gens) ⟶ 𝟙_ (NaturalComponent Sd.Xs Sd.gens))
    [Fact (UnitProj (tcDagger Sd.Xs Sd.gens) o)] : Prop :=
  ∃ (K : Type) (_ : Ring K) (_ : Algebra ℂ K) (_ : StarRing K) (F : RefFrobenius K)
    (G : BimFunctor (Corner.dagger (d := tcDagger Sd.Xs Sd.gens) (o := o)) F),
    F.k ≤ ordDimK ns.2.1 ∧
    Fintype.card (G.obj (cmp o (incl (tcDagger Sd.Xs Sd.gens) Sd.A.obj))).bim.ι ≤ ordDimP ns.2.1 ∧
    OrdListData sps c L ns bnd Sd o G

/-- **Bounded completeness of the ordinary branch with a nonzero odd moment**
(Theorems 43.9 and 45.2): the size is `pnorm`
at `ordParams (ints c)`; the inputs at FRT are the detector data of Section 43
with the opened strand as the single self-dual generator, and the row data of Theorem 43.4. -/
theorem ordinary_branchCompleteB {sps : Branch → BranchSpec} {spec : Branch → BoundedSpec}
    (pnorm : PairInts → ℕ) (bnd : SkelInts → ℕ) (hpnorm : Computable pnorm) (ints : SheetCode → OrdInts)
    (hints : Computable ints)
    (he : spec .ordinaryOdd = ofBranchSpec (sps .ordinaryOdd) (ordSize pnorm ints)
      (ordSize_computable hpnorm hints))
    (hB : PairShapeDataB.{max u v, v} pnorm bnd)
    (h : ∀ (c : SheetCode) (S : SymPlGH.Assembly.EdgeProblem) (L : List ℝ), branchOf c = .ordinaryOdd →
      Denotes c S → S.IsSheet → S.FRT → Described c S L →
      ∃ (C : Type u) (_ : Category.{v} C) (_ : MonoidalCategory C) (_ : Preadditive C)
        (_ : Linear ℂ C) (_ : MonoidalPreadditive C) (_ : MonoidalLinear ℂ C) (d : MonoidalDagger C)
        (_ : ∀ X : C, d.toComplexDagger.RowState X) (_ : ∀ X Y : C, FiniteDimensional ℂ (X ⟶ Y))
        (Sd : StrandDetectorData d)
        (_ : ∀ (n : ℕ) (A : Fin n → C), ∃ (X : C) (O : OrthDecomp d X n A), ∀ j, Sd.P.Natural (O.ι j))
        (_ : Sd.R.AmbientDuals id)
        (o : 𝟙_ (NaturalComponent Sd.Xs Sd.gens) ⟶ 𝟙_ (NaturalComponent Sd.Xs Sd.gens))
        (_ : Fact (UnitProj (tcDagger Sd.Xs Sd.gens) o)) (_ : SimpleUnit (tcDagger Sd.Xs Sd.gens) o),
        OrdRowData sps c L (ints c) bnd Sd o) :
    BranchCompleteB spec .ordinaryOdd := by
  refine detector_branchCompleteB (sps := sps) .ordinaryOdd pnorm bnd (fun c => ordParams (ints c))
    (ordSize_computable hpnorm hints) he hB fun c S L hb hd hS hF hL => ?_
  obtain ⟨C, _, _, _, _, _, _, d, rows, fin, Sd, sums, Q, o, ho, hs, K, _, _, _, F, G, hk, hdim, hrows⟩ :=
    h c S L hb hd hS hF hL
  refine ⟨C, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    d, rows, fin, Bool, Sd.Xs, Sd.gens, fun n A => ?_, Sd.R, Q.centralDuals, o, ho, hs, K, inferInstance, inferInstance,
    inferInstance, F, G, Unit, inferInstance, inferInstance, fun _ => true,
    fun _ => cmp o (incl (tcDagger Sd.Xs Sd.gens) Sd.A.obj), Sd.pairData,
    fun _ => componentSelfDual Sd.K.A Sd.hm' Sd.hu' Sd.hT, ?_, hk, ordDimK_le_ordDimP _, fun _ => hdim,
    Sd.letter_card_le G hdim, fun D κ hκ Rm hP => hrows D κ hκ Rm (hP ())⟩
  · obtain ⟨X, O, hO⟩ := sums n A
    exact ⟨X, O, fun j => strandXs_natural Sd.P (hO j)⟩
  · simp [ordParams]

end SymPlGH.Decision.Compile.Bal
