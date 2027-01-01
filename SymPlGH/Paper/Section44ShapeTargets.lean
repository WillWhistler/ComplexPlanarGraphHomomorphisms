module

public import SymPlGH.Paper.Section44SupplyAtLength
public import SymPlGH.Paper.Section44PrintedRowsSplit
public import SymPlGH.Paper.PlainLengths.DetInts
public import SymPlGH.Paper.PlainLengths.Supply
public import SymPlGH.Paper.Section44WithinVB1Skel
public import SymPlGH.Paper.Section44WrapDims

/-!
# The statements of the shape side of Theorem 44.4 at the printed integers

Two statements, at the order `n` and the period `ℓ` of Section 44.1, with the sum of the corners
of Step 2 (the orthogonal sums over the corners of the letters and restricted remainders):

* `SumGenAllPrinted`: Step 5 at the sum of the corners. The stable interval for the function `G`
  of row 25 is found at an index `ia ≤ printedIdx n ℓ`; at its length `len_ia`, every map between
  words of at most `max {l_fix, l_cj (len_ia + 2 n_cmp + 6)}` leaves has a bounded expression in a
  listed family of generators of at most `len_ia + 2 n_cmp + 6` leaves each.
* `SharpCover`: the listed generators are those of the sharp data of Step 5 at the stable index.
* `OddShapeSumPrinted`: the shape of the sorted odd certificate from listed data at that stable
  length (`SkelSupplyQW`): a valid shape whose completed sentence with the requests of its grading part
  holds, with the property `Q` of the listed data and within the printed rows on the plain calculus
  (`PrintedRowsS`).

The bounds of the generators and of the skeleton are the computable functions below.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.PrintedRows

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.CompactOpening SymPlGH.ComplexDagger
open SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Pair SymPlGH.Decision.Spaces.Words
open SymPlGH.Decision.Spaces.Graded SymPlGH.Decision.Spaces.Fibres
open SymPlGH.Evaluation.Odd.Chains SymPlGH.Tensor.Symmetry SymPlGH.Evaluation.Odd.Structure
open SymPlGH.Decision.Compile SymPlGH.Decision.Compile.Bal SymPlGH.Decision.Compile.Bal.OddCol
open SymPlGH.Decision.Run SymPlGH.Decision.RealTest SymPlGH.Decision.Bounded SymPlGH.Algorithm.Language
open SymPlGH.Paper.OddMomentSharp SymPlGH.Decision.Branch SymPlGH.Decision.Loops.Cut
open SymPlGH.Decision.Compile.Bal.Graded SymPlGH.Decision.Spaces.Sharp

attribute [local instance] karoubiLinear
attribute [local instance] IdempotentCompletion.monoidal
attribute [local instance] CompactOpening.karoubi_monoidal_preadditive
attribute [local instance] CompactOpening.karoubi_monoidal_linear
attribute [local instance] Corner.monoidal

/-! ### The bounds -/

/-- The comparisons of a product of two remainders: `2^{2n′}` standard strings (VB3). -/
def cmpTermsP (n : ℕ) : ℕ := 2 ^ (2 * nPrime n)

/-- The further tensors on strings of at most `m` exchangeable wires, with the two cups:
`2 + ν_num Σ_{j ≤ m} (2 (ν_num + n_Z + n_Z²))^j` (VB4). -/
def symCountP (n m : ℕ) : ℕ := 2 + nuNum n * ∑ j ∈ Finset.range (m + 1), (2 * dEx n) ^ j

/-- **The number of the generators at the stable length `m`**: the swaps and passages of the two
exchangeable letters, the comparisons, the listed maps (at most `(n_P^{2n′} n_Z)²` for each pair of
remainders, the unit included) and the symmetric generators. -/
def genCountP (n m : ℕ) : ℕ :=
  4 + 2 * nRem n + (nRem n + 1) * (nRem n * cmpTermsP n) + (nRem n + 1) * ((nRem n + 1) * dRem n ^ 2) +
    symCountP n m

/-- **The size of the expressions at the stable length `m`**, for maps between words of at most
`d₀ = memWires n ℓ m` leaves. -/
def genSizeP (n ℓ m : ℕ) : ℕ :=
  sharpBound (cmpTermsP n) (nCmp n) (memWires n ℓ m)
    (pairN (nuNum n) (max (dEx n) (dRem n)) (nCmp n * memWires n ℓ m))
    (symEsU (dEx n) m (3 + (nCmp n + 1) * memWires n ℓ m + (m + 1)))

/-- The bound on all the dimensions of the letters, the remainders and the reference. -/
def dimP (n : ℕ) : ℕ := nuNum n + dEx n + dRem n + 1

/-- The bound on the leaves of the words of the skeleton, at the leaves `d_G` of the given generators. -/
def leavesP (n ℓ dG : ℕ) : ℕ := lenListed n ℓ + nCmp n + dG + 4

/-- The bound on the number of the slots of the skeleton, at `cnt` declared slots and generators. -/
def slotsP (n ℓ cnt : ℕ) : ℕ :=
  cnt + 4 + 2 * pNl (2 * nPrime n) + (pNl (2 * nPrime n) + 1) * ((pNl (2 * nPrime n) + 1) * nRk n) +
    pNl (2 * nPrime n) * (pNl (2 * nPrime n) * cmpTermsP n) + symCountP n (lenListed n ℓ) +
    2 * ((pNl (2 * nPrime n) + 1) * nuNum n)

/-- The bound on the numbers of the skeleton without its queries. -/
def skelB0P (n ℓ dG cnt : ℕ) : ℕ :=
  dimP n ^ leavesP n ℓ dG + slotsP n ℓ cnt + 2 * leavesP n ℓ dG + 4 + pNl (2 * nPrime n) + 2 + nuNum n +
    cmpTermsP n + dimP n

/-- **The index bound of the skeleton at the printed integers**, its queries included. -/
def pairBndPrinted (n ℓ : ℕ) (y : SkelInts) : ℕ :=
  skelB0P n ℓ y.2.2.2.1 y.2.2.2.2 + qBound 2 (hLeaves (skelB0P n ℓ y.2.2.2.1 y.2.2.2.2))

/-- **The size bound of the shapes at the printed integers.** -/
def pairNormPrinted (n ℓ : ℕ) (x : PairInts) : ℕ :=
  shapeNorm ⟨pairBndPrinted n ℓ x.skel, x.2.2.2.2.2.1, x.2.2.2.2.2.2⟩

universe u v

/-! ### The sharp data of the listed generators -/

section Cover

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}
  {ι : Type} [Fintype ι] {o : ι → (𝟙_ C ⟶ 𝟙_ C)} [∀ κ, Fact (UnitProj d (o κ))] (hsep : CornerSep o)
  [Fact (UnitProj d (oSum o))] (fin : ∀ X Y : C, FiniteDimensional ℂ (X ⟶ Y)) (sums : HasOrthSums d)
  {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K}
  (G : BimFunctor (symDagger d (oSum o)) F) {Λ : Type} {Zl : Λ → TargetRanges d}
  (U : ∀ κ, PairSetup (Corner.dagger (d := d) (o := o κ)) (fun l => cmp (o κ) (Zl l)))
  {Γ : Type} [Fintype Γ] [LinearOrder Γ] (lt : Γ → Λ) (Pc : Γ → TargetRanges d)
  (selfDual : ∀ p, ExactPairing (Pc p) (Pc p))

/-- **The listed generators are the generators of the sharp data of Step 5 at the stable index `ia`**
(Theorem 44.4, Steps 2 and 5; Section 44.2): summed decompositions `E` of at most `2^{|Γ|}` blocks on words of at
most `|Γ| + 2` letters, each block ending at one of two remainders, and maps `b` at `m = len_ia` with at most
the dimension of `dR i ⊗ R j` many on each pair, on canonical words of at most `m` letters, passing the append
checks of the symmetric spaces at `m`, with all spaces `H` full up to `G(m)` (row 25); `Gs` is the list of the
swaps, the passages, the blocks of the normal form of `E`, the maps `b` and the symmetric generators at `m`. -/
def SharpCover (n ℓ ia : ℕ)
    (Gs : List (Σ X Y : Word (Bool ⊕ (Finset Γ × Bool)),
      real (gl (sumRem hsep sums U lt Pc) (sumLetter hsep sums U lt)) X ⟶
        real (gl (sumRem hsep sums U lt Pc) (sumLetter hsep sums U lt)) Y)) : Prop :=
  ∃ (E : Decompositions (Finset Γ × Bool) Bool (sumRem hsep sums U lt Pc) (sumLetter hsep sums U lt))
    (bs : RemainderMaps (Finset Γ × Bool) Bool (sumRem hsep sums U lt Pc) (sumLetter hsep sums U lt))
    (hbs : ∀ i j, Finite (bs.idx i j)),
    E.Isometric (DaggerKaroubi.monoidalDagger (symDagger d (oSum o))) ∧
    (∀ i l, (E.blocks i l).length ≤ 2 ^ Fintype.card Γ) ∧
    (∀ i l, ∀ x ∈ E.blocks i l, wlen x.2.1 ≤ Fintype.card Γ + 2) ∧
    (∀ i l, ∃ k₁ k₂ : Option (Finset Γ × Bool), ∀ x ∈ E.blocks i l, x.1 = k₁ ∨ x.1 = k₂) ∧
    (∀ i j, Nat.card (bs.idx i j) ≤
      Fintype.card (G.ranges.obj (sumDualRem hsep sums U lt Pc selfDual i ⊗ rem (sumRem hsep sums U lt Pc) j)).bim.ι) ∧
    (∀ i j (x : bs.idx i j), ∃ l : List Bool, bs.word x = canonL l ∧ l.length ≤ lenSeq n ℓ ia) ∧
    (∀ i j (x : bs.idx i j), wlen (bs.word x) ≤ lenSeq n ℓ ia) ∧
    AppendChecks (stSpaces (d := DaggerKaroubi.monoidalDagger (symDagger d (oSum o)))
        (range_finiteDimensional (symDagger d (oSum o)).toComplexDagger (sym_finiteDimensional fin))
        (sumLetterPair hsep sums U lt).r (sumLetterPair hsep sums U lt).s (lenSeq n ℓ ia)) bs
      (centralPassages (sumRem hsep sums U lt Pc) (sumLetters hsep sums U lt)) E.normal
      (listGens (stGens (range_finiteDimensional (symDagger d (oSum o)).toComplexDagger (sym_finiteDimensional fin))
        (sumLetterPair hsep sums U lt).r (sumLetterPair hsep sums U lt).s (lenSeq n ℓ ia))) ∧
    (∀ g ∈ stGens (range_finiteDimensional (symDagger d (oSum o)).toComplexDagger (sym_finiteDimensional fin))
        (sumLetterPair hsep sums U lt).r (sumLetterPair hsep sums U lt).s (lenSeq n ℓ ia),
      g.2.2 ∈ (stSpaces (d := DaggerKaroubi.monoidalDagger (symDagger d (oSum o)))
        (range_finiteDimensional (symDagger d (oSum o)).toComplexDagger (sym_finiteDimensional fin))
        (sumLetterPair hsep sums U lt).r (sumLetterPair hsep sums U lt).s (lenSeq n ℓ ia)).S g.1 g.2.1) ∧
    (∀ i U' j V, Fibres.wlen U' + Fibres.wlen V ≤ gFun n ℓ (lenSeq n ℓ ia) →
      H (stSpaces (d := DaggerKaroubi.monoidalDagger (symDagger d (oSum o)))
        (range_finiteDimensional (symDagger d (oSum o)).toComplexDagger (sym_finiteDimensional fin))
        (sumLetterPair hsep sums U lt).r (sumLetterPair hsep sums U lt).s (lenSeq n ℓ ia)) bs i U' j V = ⊤) ∧
    Gs = sharpList (centralPassages (sumRem hsep sums U lt Pc) (sumLetters hsep sums U lt)) E.normal bs
      (stGens (range_finiteDimensional (symDagger d (oSum o)).toComplexDagger (sym_finiteDimensional fin))
        (sumLetterPair hsep sums U lt).r (sumLetterPair hsep sums U lt).s (lenSeq n ℓ ia))
      [true, false] Finset.univ.toList (lidxOf bs hbs)

end Cover

/-! ### Step 5 at the sum of the corners -/

/-- **Bounded expressions at the stable length of Step 5, at the sum of the corners of the
detector setups** (Theorem 44.4, Step 5; Lemmas 43.1 and 44.stable): for at most `2n′`
generating wires, a reference of dimension `0 < F.k ≤ ν_num`, at most `ν_num` corners and generating
wires of dimension at most `n_P` in the realization of `T_c`, some index `ia ≤ printedIdx n ℓ` is
stable for `gFun n ℓ` on the products of the duals of the remainders and the remainders of the sum,
and at `m = len_ia` a listed family of at most `genCountP n m` generators of at most
`m + 2 n_cmp + 6` leaves each expresses every map between words of at most `memWires n ℓ m` leaves
within `genSizeP n ℓ m`; the family is that of the sharp data at the stable index (`SharpCover`). -/
def SumGenAllPrinted : Prop :=
  ∀ {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
    [MonoidalPreadditive C] [MonoidalLinear ℂ C] (d : MonoidalDagger C) (Od : OddDetectorData d)
    (rows : ∀ X : C, d.toComplexDagger.RowState X) (fin : ∀ X Y : C, FiniteDimensional ℂ (X ⟶ Y))
    (Q : CentralDuals Od.R.tcRangeCentralLetters)
    (sums : ∀ (n : ℕ) (A : Fin n → C), ∃ (X : C) (O : OrthDecomp d X n A), ∀ j x, (Od.Xs x).Natural (O.ι j))
    (Us : UnitSplit (naturalDagger Od.Xs))
    {ι : Type} [Fintype ι] (a : ι → Fin Us.m) [∀ c, Fact (UnitProj (naturalDagger Od.Xs) (Us.o (a c)))]
    (hs : ∀ c, SimpleUnit (tcDagger Od.Xs Od.gens) (tcUnit (Us.o (a c))))
    (hsep : CornerSep fun c => tcUnit (gens := Od.gens) (Us.o (a c)))
    {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K} (G₀ : BimFunctor d F) (n ℓ : ℕ),
    0 < n → Fintype.card Od.Γ ≤ 2 * nPrime n → 0 < F.k → F.k ≤ nuNum n → Fintype.card ι ≤ nuNum n →
    (∀ q, Fintype.card ((tcRealization Od G₀).ranges.obj
      (incl (tcDagger Od.Xs Od.gens) (Od.chainTc q).obj)).bim.ι ≤ nP n) →
    letI : Fact (UnitProj (tcDagger Od.Xs Od.gens) (oSum fun c => tcUnit (gens := Od.gens) (Us.o (a c)))) :=
      ⟨unitProj_oSum (fun _ => Fact.out) fun _ _ hne => hsep.orth hne⟩
    ∃ ia, ia ≤ printedIdx n ℓ ∧
      StableIndexAt (DaggerKaroubi.monoidalDagger
          (symDagger (tcDagger Od.Xs Od.gens) (oSum fun c => tcUnit (gens := Od.gens) (Us.o (a c)))))
        (range_finiteDimensional
          (symDagger (tcDagger Od.Xs Od.gens) (oSum fun c => tcUnit (gens := Od.gens) (Us.o (a c)))).toComplexDagger
          (sym_finiteDimensional (tc_finiteDimensional fin)))
        (sumDualRem hsep (tc_hasOrthSums sums) (detU Od rows fin Q Us a hs) id (tcChain Od)
          (fun q => (frobeniusConjugate (Od.chainTc q)).exactPairing))
        (detR Od rows fin Q sums Us a hs hsep)
        (sumLetterPair hsep (tc_hasOrthSums sums) (detU Od rows fin Q Us a hs) id).r
        (sumLetterPair hsep (tc_hasOrthSums sums) (detU Od rows fin Q Us a hs) id).s (gFun n ℓ) ia ∧
      ∃ (Gs : List (Σ X Y : Word (Bool ⊕ (Finset Od.Γ × Bool)),
          real (gl (detR Od rows fin Q sums Us a hs hsep) (detD Od rows fin Q sums Us a hs hsep)) X ⟶
            real (gl (detR Od rows fin Q sums Us a hs hsep) (detD Od rows fin Q sums Us a hs hsep)) Y))
        (E₀ : ℕ),
        GenAll (DaggerKaroubi.monoidalDagger
            (symDagger (tcDagger Od.Xs Od.gens) (oSum fun c => tcUnit (gens := Od.gens) (Us.o (a c)))))
          (detR Od rows fin Q sums Us a hs hsep) (detD Od rows fin Q sums Us a hs hsep) (listedGens Gs) E₀
          (memWires n ℓ (lenSeq n ℓ ia)) ∧
        (∀ g ∈ Gs, wleaves g.1 + wleaves g.2.1 ≤ lenSeq n ℓ ia + 2 * nCmp n + 6) ∧
        Gs.length ≤ genCountP n (lenSeq n ℓ ia) ∧ E₀ ≤ genSizeP n ℓ (lenSeq n ℓ ia) ∧
        SharpCover hsep (tc_finiteDimensional fin) (tc_hasOrthSums sums)
          ((tcRealization Od G₀).ranges.restrictFull
            (SymRange (tcDagger Od.Xs Od.gens) (oSum fun c => tcUnit (gens := Od.gens) (Us.o (a c)))))
          (detU Od rows fin Q Us a hs) id (tcChain Od) (fun q => (frobeniusConjugate (Od.chainTc q)).exactPairing)
          n ℓ ia Gs

/-! ### The shape -/

/-- **The listed data of a completed shape at matrices `A`** (Section 44.2): the matrices in their boxes, with the
literals of `Env`, the further identities, the action checks and the checks of the symmetry, a model in which data
read from the shape pass the listed checks and the linear tests `ts`, and the requests of the grading part `g`. -/
def ListedAt (s : Shape) (A : ℕ → FM) (ts : List TestSpec) (g : GPart) (Env : List ℝ → Prop) : Prop :=
  (∀ k, Boxed (s.rows k) (s.cols k) (A k)) ∧ (∀ L, Env L → s.Lits L A) ∧ s.Extra A ∧ s.ActionChecks A ∧
    s.SymChecks A ∧ (∃ (M : Model s A) (Dt : M.WData), Dt.Matches ∧ M.ListedChecksAt Dt ∧ M.ReplicaAt ts) ∧
    TabSem s A g

/-- **The shape of the sorted odd certificate within the printed rows on the plain calculus, from
listed data at the stable length of Step 5** (Theorem 44.4, Steps 1, 2 and 5; Section 44.2; rows 13a, 15, 16, 22,
26, (VB3), (VB4)): for detector data at a separated family of at most `ν_num` simple units `o_κ` of `T_c`,
a realization `G` of `T_c` with a reference of dimension `0 < F.k ≤ ν_num` and generating wires of
dimension at most `n_P`, at most `2n′` generating wires, and the listed data of the branch at the
stable length (`SkelSupplyQW`, at the index bound `pairBndPrinted n ℓ`, with the requests of the grading part `gp`
at the membership length `max {l_fix, l_cj (len_{n_rk + β} + 2 n_cmp + 6)}` of row 22, for generators of the sharp
data at the stable index, `SharpCover`), some valid shape of size at most `pairNormPrinted n ℓ (prm ia)` has the
property `Qs`, a true completed sentence with the requests of its grading part at every chain pinning `ζ`, its
completion is within `PrintedRowsS n ℓ`, and it extends a skeleton with the tables of (VB1), whose generators of the whole category are those of its plain
calculus (`CatSharp`, the listed data having their property for such completions), and whose queries are all
pairs of words up to some depth, without lists of coefficients; its completion has the listed data at some matrices
(`ListedAt`), with the data of the recorded dimensions of its presented conjugates there (`WrapDimData`), at slots no
larger than slots of the shape. -/
def OddShapeSumPrinted : Prop :=
  ∀ {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
    [MonoidalPreadditive C] [MonoidalLinear ℂ C] (d : MonoidalDagger C)
    (rows : ∀ X : C, d.toComplexDagger.RowState X) (fin : ∀ X Y : C, FiniteDimensional ℂ (X ⟶ Y))
    (Od : OddDetectorData d)
    (sums : ∀ (n : ℕ) (A : Fin n → C), ∃ (X : C) (O : OrthDecomp d X n A), ∀ j x, (Od.Xs x).Natural (O.ι j))
    (Q : CentralDuals Od.R.tcRangeCentralLetters)
    {ι : Type} [Fintype ι] (o : ι → (𝟙_ (NaturalComponent Od.Xs Od.gens) ⟶ 𝟙_ (NaturalComponent Od.Xs Od.gens)))
    [∀ κ, Fact (UnitProj (tcDagger Od.Xs Od.gens) (o κ))] (hs : ∀ κ, SimpleUnit (tcDagger Od.Xs Od.gens) (o κ))
    (hsep : CornerSep o)
    {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] (F : RefFrobenius K)
    (G : BimFunctor (tcDagger Od.Xs Od.gens) F) (n ℓ : ℕ) (prm : ℕ → PairInts) (Qs : Shape → Prop)
    (rv : Shape → Bool) (tests : Shape → List TestSpec) (gp : Shape → GPart) (t : ℕ) (L : List ℝ),
    0 < n → Fintype.card Od.Γ ≤ 2 * nPrime n → 0 < F.k → F.k ≤ nuNum n → Fintype.card ι ≤ nuNum n →
    (∀ p, Fintype.card (G.ranges.obj (incl (tcDagger Od.Xs Od.gens) (Od.chainTc p).obj)).bim.ι ≤ nP n) →
    letI : Fact (UnitProj (tcDagger Od.Xs Od.gens) (oSum o)) :=
      ⟨unitProj_oSum (fun _ => Fact.out) fun _ _ hne => hsep.orth hne⟩
    ((∀ κ p, ∃ (i : Finset Od.Γ × Bool) (w : incl (Corner.dagger (d := tcDagger Od.Xs Od.gens) (o := o κ))
          (cmp (o κ) (incl (tcDagger Od.Xs Od.gens) (Od.chainTc p).obj)) ⟶
            (detectorPairSetup Od.R rows fin Q (hs κ)).remObjO id (detector_hasOrthSums sums)
              (fun p => incl (tcDagger Od.Xs Od.gens) (Od.chainTc p).obj) i),
        IsUnitary (DaggerKaroubi.monoidalDagger (Corner.dagger (d := tcDagger Od.Xs Od.gens) (o := o κ))) w) →
      SkelSupplyQW (G.ranges.restrictFull (SymRange (tcDagger Od.Xs Od.gens) (oSum o))).ranges
        (sumRem hsep (tc_hasOrthSums sums) (fun κ => detectorPairSetup Od.R rows fin Q (hs κ)) id
          (fun p => incl (tcDagger Od.Xs Od.gens) (Od.chainTc p).obj))
        (sumLetter hsep (tc_hasOrthSums sums) (fun κ => detectorPairSetup Od.R rows fin Q (hs κ)) id)
        id_zeroRangeOf
        (range_finiteDimensional (symDagger (tcDagger Od.Xs Od.gens) (oSum o)).toComplexDagger
          (sym_finiteDimensional (tc_finiteDimensional fin)))
        (sumDualRem hsep (tc_hasOrthSums sums) (fun κ => detectorPairSetup Od.R rows fin Q (hs κ)) id
          (fun p => incl (tcDagger Od.Xs Od.gens) (Od.chainTc p).obj)
          (fun p => (frobeniusConjugate (Od.chainTc p)).exactPairing))
        (sumLetterPair hsep (tc_hasOrthSums sums) (fun κ => detectorPairSetup Od.R rows fin Q (hs κ)) id).r
        (sumLetterPair hsep (tc_hasOrthSums sums) (fun κ => detectorPairSetup Od.R rows fin Q (hs κ)) id).s
        n ℓ prm (memWires n ℓ (lenListed n ℓ)) (pairBndPrinted n ℓ) rv tests gp (ZetaEnv t L)
        (fun s => CatSharp s → Qs s)
        (fun ia Gs => SharpCover hsep (tc_finiteDimensional fin) (tc_hasOrthSums sums)
          (G.ranges.restrictFull (SymRange (tcDagger Od.Xs Od.gens) (oSum o)))
          (fun κ => detectorPairSetup Od.R rows fin Q (hs κ)) id
          (fun p => incl (tcDagger Od.Xs Od.gens) (Od.chainTc p).obj)
          (fun p => (frobeniusConjugate (Od.chainTc p)).exactPairing) n ℓ ia Gs)) →
    ∃ (s : Shape) (ia : ℕ), ia ≤ printedIdx n ℓ ∧ tyNorm Prog.shapeT s ≤ pairNormPrinted n ℓ (prm ia) ∧
      rv s.fillUniv = true ∧
      (∀ Lz : List ℝ, Lz.length = zetaVars t → NumC.val (envOf (Lz ++ L)) (zetaN t) = zetaTwo t →
        (s.fillUniv.compileVT (tests s.fillUniv) (gp s.fillUniv)).Holds (envOf (Lz ++ L))) ∧
      Qs s ∧ PrintedRowsS n ℓ s.fillUniv ∧
      ∃ (s₀ : Shape) (tl : List DSlot) (extra : List (List MTok × List MTok)), s = s₀.extend tl extra ∧
        SkelTables s₀ ∧ CatSharp s₀ ∧ s₀.nsym = 2 ∧ (∃ D, s₀.queries = allQ 2 D) ∧ (∀ e ∈ s₀.queries, e.2.2 = []) ∧
        ∃ A : ℕ → FM, ListedAt s.fillUniv A (tests s.fillUniv) (gp s.fillUniv) (ZetaEnv t L) ∧
          ∃ vs : List DSlot, WrapDimData s.fillUniv A (gp s.fillUniv) vs ∧
            ∀ v ∈ vs, v.2.1 ≤ v.1 ∧ ∃ m ∈ s.mats, v.1 ≤ m.2.1

end SymPlGH.Paper.PrintedRows
