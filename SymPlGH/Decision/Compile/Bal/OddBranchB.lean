module

public import SymPlGH.Decision.Compile.Bal.DetectorBranchB
public import SymPlGH.Decision.Compile.Bal.OddRows
public import SymPlGH.Decision.Spaces.Pair.StrandData
public import SymPlGH.Decision.Spaces.Pair.CornerPair
public import SymPlGH.Decision.Spaces.Pair.NaturalFrobenius
public import SymPlGH.Algorithm.Basic
public import SymPlGH.Decision.Branch.PrimZetaF
public import SymPlGH.Decision.Spaces.Pair.CornerRemainders
public import SymPlGH.Decision.Loops.Cut.OddArith
public import SymPlGH.Decision.Bounded.DetArith

/-!
# The shape of a certificate of the sorted branch with an odd nonzero tag

Section 44, Theorems 43.9 and 45.2; Lemma 43.6; Section 44.

**The detector data** (`OddDetectorData`, Section 44). The full chains `P` (one per chain, both shores
and all positions), each a special dagger Frobenius algebra of the ambient (Section 15), with one
detector `X_P` per chain (8.1: the lift of the total-zero summand of `D D`, `D` the matching fine probe;
Lemma 15.16), such that:
* the product and unit of every chain are natural for every detector (Section 15);
* the detector ranges hold (8.1 with Lemma 15.16: `DetectorRanges`), the generators being the chains;
* every detector range is included isometrically in `P P` of its chain (each detector is the range of a
  projection on `P P`);
* the chains in `Tc` with the detector ranges carry the pair data of Lemma 43.6, reorderings and half-braidings
  (Section 44);
* the old positions `z_c` (Section 44) are natural for every detector, and every chain is diagonal at them
  (Section 15).

**Sizes** (Section 44). From `q_in`, `h`, `w` (`oddTableQ`, `oddTableK`, `oddTableP`,
`oddTableU`) and the counts of the listed data: at most `2q` chains, reference dimension `k`, chain dimension
`max k p`, and the word length `oddQLen`. Its first part `oddQLen₀` is the larger of the length `5 (3u + 4) + 2h` of
the tested words (Theorem 43.9 with `d = 5 (3u + 4)`, and the tested word of length `2h`) and the
total word length `ansD0`
of the summands of the answer tests of the decoding through the bridges (Section 44), so that the queries of the
tested spaces of the decoding are listed. `oddQLen` is the largest of `oddQLen₀`, the dimension `q^(h + 3)` of the
declared slots and the bound `detMg` on the leaves of the generators at the sum of the corners of the detector setups
(Lemma 43.8), at prescribed pairs of total word length at most `2 oddQLen₀` (Theorem 44.4).

**The shape** (`oddShape_exists`): from an ambient with orthogonal sums natural for the detectors, the
detector data, the conjugates of the detector ranges (Section 44), a simple unit `o` of `Tc`, a realization of
the corner in bimodules bounding every chain word restricted to `o` as a whole, and the row data, a shape skeleton
of bounded norm whose completion passes the row checks and whose sentence holds at every chain pinning `ζ`. The
pair data stay uncut in `Tc` and no chain is commuted with `o` (Section 44); the self-duality of the chains in `Tc`
(`frobeniusConjugate`) and the bound on the restricted detector ranges (`letter_card_le`, from the restricted word
`o P P o`) are derived, and `detector_shapeBo` concludes. This is the shape component of a certificate of the
graded specification of the branch (`Graded.gSpec_completeB`).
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
open SymPlGH.Evaluation.Odd.Structure

attribute [local instance] karoubiLinear
attribute [local instance] IdempotentCompletion.monoidal
attribute [local instance] CompactOpening.karoubi_monoidal_preadditive
attribute [local instance] CompactOpening.karoubi_monoidal_linear
attribute [local instance] Corner.monoidal

universe u v

/-! ### The detector data -/

section Data

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]

/-- The chains as generators of the natural category. -/
def chainGensOf {d : MonoidalDagger C} {Γ : Type} (Xs : Γ → DetectorPassage d)
    (chain : Γ → FrobeniusAlgebra d) : Set (NaturalCat Xs) :=
  Set.range fun p => (⟨(chain p).obj⟩ : NaturalCat Xs)

/-- The object of the chain at every index lies among the chain generators. -/
theorem chain_mem {d : MonoidalDagger C} {Γ : Type} (Xs : Γ → DetectorPassage d)
    (chain : Γ → FrobeniusAlgebra d) (p : Γ) :
    (⟨(chain p).obj⟩ : NaturalCat Xs) ∈ chainGensOf Xs chain := ⟨p, rfl⟩

variable (d : MonoidalDagger C) in
/-- **The detector data of the odd cyclic branch** (Section 44). -/
structure OddDetectorData where
  Γ : Type
  [fin : Fintype Γ]
  [ord : LinearOrder Γ]
  /-- The detector of each chain (Sections 15 and 44). -/
  Xs : Γ → DetectorPassage d
  /-- The full chains (Sections 15 and 44). -/
  chain : Γ → FrobeniusAlgebra d
  /-- Section 15: the product of every chain is natural for every detector. -/
  hm : ∀ p x, (Xs x).Natural (chain p).mul
  /-- Section 15: the unit of every chain is natural for every detector. -/
  hu : ∀ p x, (Xs x).Natural (chain p).unit
  /-- 8.1 with Lemma 15.16: the detector ranges. -/
  R : DetectorRanges Xs (chainGensOf Xs chain)
  /-- 8.1: the detector range of a chain lies isometrically in `P P`. -/
  ι : ∀ p, R.letter p ⟶ incl (tcDagger Xs (chainGensOf Xs chain))
      (strandTc (chain p) (hm p) (hu p) (TcProp.gen (chain_mem Xs chain p))).obj ⊗
    incl (tcDagger Xs (chainGensOf Xs chain)) (strandTc (chain p) (hm p) (hu p) (TcProp.gen (chain_mem Xs chain p))).obj
  iso : ∀ p, ι p ≫ (DaggerKaroubi.monoidalDagger (tcDagger Xs (chainGensOf Xs chain))).adjoint (ι p) = 𝟙 _
  /-- Section 44: the pair data of Lemma 43.6 for the chains with the detector ranges in `Tc`. -/
  pair : PairData (DaggerKaroubi.monoidalDagger (tcDagger Xs (chainGensOf Xs chain)))
    (fun p => incl (tcDagger Xs (chainGensOf Xs chain))
      (strandTc (chain p) (hm p) (hu p) (TcProp.gen (chain_mem Xs chain p))).obj) R.letter
  /-- Theorem 44.3 and Section 44: the old positions, with their projections `z_c` (Lemma 15.21),
  natural for every detector. -/
  Pos : Type
  z : Pos → (𝟙_ C ⟶ 𝟙_ C)
  z_natural : ∀ c x, (Xs x).Natural (z c)
  /-- Section 15: every chain is diagonal at the old positions. -/
  chain_pass : ∀ p c, lact (z c) (chain p).obj = ract (z c) (chain p).obj

namespace OddDetectorData

variable {d : MonoidalDagger C} (D : OddDetectorData d)

attribute [instance] OddDetectorData.fin OddDetectorData.ord

/-- The generators: the chains. -/
abbrev gens : Set (NaturalCat D.Xs) := chainGensOf D.Xs D.chain

/-- A chain as a Frobenius algebra of `Tc`. -/
abbrev chainTc (p : D.Γ) : FrobeniusAlgebra (tcDagger D.Xs D.gens) :=
  strandTc (D.chain p) (D.hm p) (D.hu p) (TcProp.gen (chain_mem D.Xs D.chain p))

/-- An old position as an endomorphism of the unit of the natural category. -/
def zN (c : D.Pos) : 𝟙_ (NaturalCat D.Xs) ⟶ 𝟙_ (NaturalCat D.Xs) := ⟨D.z c, D.z_natural c⟩

variable {o : 𝟙_ (NaturalComponent D.Xs D.gens) ⟶ 𝟙_ (NaturalComponent D.Xs D.gens)}
  [Fact (UnitProj (tcDagger D.Xs D.gens) o)]

/-- `o` acts equally on both sides of every detector range: the ranges are central. -/
theorem letter_lact (x : D.Γ) :
    lact (unitK (tcDagger D.Xs D.gens) o) (D.R.letter x) =
      ract (unitK (tcDagger D.Xs D.gens) o) (D.R.letter x) :=
  lact_eq_ract (unitK (tcDagger D.Xs D.gens) o) (fun Y => D.R.tcRangeCentralLetters.hb x Y)
    (D.R.tcRangeCentralLetters.natural x (unitK (tcDagger D.Xs D.gens) o)) (D.R.tcRangeCentralLetters.unit x)

/-- **The restricted detector ranges are realized within the restricted words `o P P o`** (Theorem 43.9 and Section 44):
`ι` includes the detector range isometrically in `P P`, and the compression of an isometry is an isometry. -/
theorem letter_card_le {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K}
    (G : BimFunctor (Corner.dagger (d := tcDagger D.Xs D.gens) (o := o)) F) {p k : ℕ}
    (hw : ∀ w : List D.Γ, Fintype.card (G.obj (cmp o (listObj (fun q => incl (tcDagger D.Xs D.gens)
      (D.chainTc q).obj) w))).bim.ι ≤ p ^ w.length * k)
    (hkp : k ≤ p) : ∀ x, Fintype.card (G.obj (cmp o (D.R.letter x))).bim.ι ≤ p ^ 3 := fun x => by
  have hj : IsIsometry (DaggerKaroubi.monoidalDagger (tcDagger D.Xs D.gens))
      (D.ι x ≫ _ ◁ (ρ_ (incl (tcDagger D.Xs D.gens) (D.chainTc x).obj)).inv) :=
    IsIsometry.comp (D.iso x) (IsIsometry.whiskerLeft _
      (IsIsometry.of_unitary (LetterPassages.isUnitary_rightUnitor_inv _)))
  refine (card_le_of_isometry G (cmpMap o (D.ι x ≫ _ ◁ (ρ_ (incl (tcDagger D.Xs D.gens) (D.chainTc x).obj)).inv))
    (cmpMap_isometry hj)).trans ((hw [x, x]).trans ?_)
  calc p ^ [x, x].length * k ≤ p ^ 2 * p := Nat.mul_le_mul_left _ hkp
    _ = p ^ 3 := by ring

end OddDetectorData

end Data

/-! ### Sizes -/

/-- The integers `(q_in, h, w, cnt, litN, extraN)` of the odd branch read from a code. -/
abbrev OddInts := ℕ × ℕ × ℕ × ℕ × ℕ × ℕ

/-- The chain dimension bound `max k p` (Theorem 44.4). -/
def oddDimP (q : ℕ) : ℕ := max (oddTableK q) (oddTableP q)

/-- The word length `5 (3u + 4)` of Theorem 43.9 (Theorem 44.4). -/
def oddWordLen (q h w : ℕ) : ℕ := 5 * (3 * oddTableU q h w + 4)

/-- **The word length of the decoding of the odd branch** (Section 44): the larger of
the length `5 (3u + 4) + 2h` of the tested words and the total word length `ansD0` of the summands of the answer tests
at the reference dimension `k`, relators of length at most `ℓ = max 4 ((5 (3u + 4) + 2) (2k - 1))` (the cut paths
of Theorem 44.3 through the bridges), and alphabet letters of chain length at most `4q + 4`. -/
def oddQLen₀ (x : OddInts) : ℕ :=
  max (oddWordLen (oddTableQ x.1 x.2.1) x.2.1 x.2.2.1 + 2 * x.2.1)
    (Loops.Cut.ansD0 (oddTableK (oddTableQ x.1 x.2.1))
      (max 4 ((oddWordLen (oddTableQ x.1 x.2.1) x.2.1 x.2.2.1 + 2) * (2 * oddTableK (oddTableQ x.1 x.2.1) - 1)))
      (4 * oddTableQ x.1 x.2.1 + 4) (oddWordLen (oddTableQ x.1 x.2.1) x.2.1 x.2.2.1 + 2 * x.2.1))

/-- **The word length of the odd branch** (Theorem 44.4, Lemma 43.8): the largest of `oddQLen₀`, the
dimension `q^(h + 3)` bounding the rows and columns of the declared slots (the palette states and the encodings of the
sorts, Theorem 44.2), and the bound `detMg` of Lemma 43.8 on the leaves of the generators at the sum of the corners of
the detector setups, at `2q` chains of dimension at most `p`, reference dimension `k`, relators of length at most `ℓ`,
alphabet letters of chain length at most `4q + 4` and prescribed pairs of total word length at most `2 oddQLen₀`
(Theorem 44.4: `d₀` is the largest total word length over the listed pairs, in place of `d` in
Lemma 43.8). It bounds the
leaves of the words of the generators and the sizes of the declared slots. -/
def oddQLen (x : OddInts) : ℕ :=
  max (max (oddQLen₀ x) (oddTableQ x.1 x.2.1 ^ (x.2.1 + 3)))
    (OddCol.detMg (2 * oddTableQ x.1 x.2.1) (oddDimP (oddTableQ x.1 x.2.1)) (oddTableK (oddTableQ x.1 x.2.1))
      (max 4 ((oddWordLen (oddTableQ x.1 x.2.1) x.2.1 x.2.2.1 + 2) * (2 * oddTableK (oddTableQ x.1 x.2.1) - 1)))
      (4 * oddTableQ x.1 x.2.1 + 4) (2 * oddQLen₀ x))

/-- **The integers of Theorem 43.9 for the odd branch** (Section 44): at most `2q` chains with
`q = q_in^4`, and the word length `oddQLen`. -/
def oddParams (x : OddInts) : PairInts :=
  (2 * oddTableQ x.1 x.2.1, oddDimP (oddTableQ x.1 x.2.1), oddTableK (oddTableQ x.1 x.2.1),
    oddQLen x, x.2.2.2.1, x.2.2.2.2.1, x.2.2.2.2.2)

/-- The summands of the answer tests of the decoding are within the word length of the decoding. -/
theorem ansD0_le_oddQLen₀ (x : OddInts) :
    Loops.Cut.ansD0 (oddTableK (oddTableQ x.1 x.2.1))
      (max 4 ((oddWordLen (oddTableQ x.1 x.2.1) x.2.1 x.2.2.1 + 2) * (2 * oddTableK (oddTableQ x.1 x.2.1) - 1)))
      (4 * oddTableQ x.1 x.2.1 + 4) (oddWordLen (oddTableQ x.1 x.2.1) x.2.1 x.2.2.1 + 2 * x.2.1) ≤ oddQLen₀ x :=
  le_max_right _ _

/-- The query length `oddQLen₀` is at most `oddQLen`. -/
theorem oddQLen₀_le_oddQLen (x : OddInts) : oddQLen₀ x ≤ oddQLen x :=
  (le_max_left _ _).trans (le_max_left _ _)

/-- The rows and columns of the declared slots are within the word length of the odd branch. -/
theorem declDim_le_oddQLen (x : OddInts) : oddTableQ x.1 x.2.1 ^ (x.2.1 + 3) ≤ oddQLen x :=
  (le_max_right _ _).trans (le_max_left _ _)

/-- The leaves of the generators at the sum of the corners are within the word length of the odd branch. -/
theorem detMg_le_oddQLen (x : OddInts) :
    OddCol.detMg (2 * oddTableQ x.1 x.2.1) (oddDimP (oddTableQ x.1 x.2.1)) (oddTableK (oddTableQ x.1 x.2.1))
      (max 4 ((oddWordLen (oddTableQ x.1 x.2.1) x.2.1 x.2.2.1 + 2) * (2 * oddTableK (oddTableQ x.1 x.2.1) - 1)))
      (4 * oddTableQ x.1 x.2.1 + 4) (2 * oddQLen₀ x) ≤ oddQLen x :=
  le_max_right _ _

section Comp

/-- `oddWordLen` is primitive recursive as a function of the tuple of its arguments. -/
theorem oddWordLen_primrec : Primrec fun p : ℕ × ℕ × ℕ => oddWordLen p.1 p.2.1 p.2.2 :=
  (Primrec.nat_mul.comp (Primrec.const 5)
    (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 3) oddTableU_primrec) (Primrec.const 4))).of_eq
    fun _ => rfl

variable {α : Type} [Primcodable α] {f : α → OddInts}

/-- `oddTableQ` is primitive recursive in its arguments. -/
theorem oddTableQ_primrec' (hf : Primrec f) : Primrec fun a => oddTableQ (f a).1 (f a).2.1 :=
  (SymPlGH.Algorithm.primrec₂_natPow.comp (Primrec.fst.comp hf) (Primrec.const 4)).of_eq fun _ => rfl

/-- `oddWordLen` is primitive recursive in its arguments. -/
theorem oddWordLen_primrec' (hf : Primrec f) :
    Primrec fun a => oddWordLen (oddTableQ (f a).1 (f a).2.1) (f a).2.1 (f a).2.2.1 :=
  (oddWordLen_primrec.comp (Primrec.pair (oddTableQ_primrec' hf) (Primrec.pair (Primrec.fst.comp
    (Primrec.snd.comp hf)) (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp hf)))))).of_eq fun _ => rfl

/-- The relator length `ℓ = max 4 ((5 (3u + 4) + 2) (2k - 1))` is primitive recursive in the integers. -/
theorem oddRelLen_primrec' (hf : Primrec f) :
    Primrec fun a => max 4 ((oddWordLen (oddTableQ (f a).1 (f a).2.1) (f a).2.1 (f a).2.2.1 + 2) *
      (2 * oddTableK (oddTableQ (f a).1 (f a).2.1) - 1)) :=
  (Primrec.nat_max.comp (Primrec.const 4) (Primrec.nat_mul.comp (Primrec.nat_add.comp (oddWordLen_primrec' hf)
    (Primrec.const 2)) (Primrec.nat_sub.comp (Primrec.nat_mul.comp (Primrec.const 2)
      (oddTableK_primrec.comp (oddTableQ_primrec' hf))) (Primrec.const 1)))).of_eq fun _ => rfl

/-- The function `oddQLen₀` is primitive recursive. -/
theorem oddQLen₀_primrec : Primrec oddQLen₀ := by
  have hq := oddTableQ_primrec' (f := fun x : OddInts => x) Primrec.id
  have hd := Primrec.nat_add.comp (oddWordLen_primrec' (f := fun x : OddInts => x) Primrec.id)
    (Primrec.nat_mul.comp (Primrec.const 2) (Primrec.fst.comp Primrec.snd))
  exact (Primrec.nat_max.comp hd (Loops.Cut.ansD0_primrec' (oddTableK_primrec.comp hq)
    (oddRelLen_primrec' (f := fun x : OddInts => x) Primrec.id)
    (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 4) hq) (Primrec.const 4)) hd)).of_eq fun _ => rfl

/-- **The word length of the odd branch is computable** (the bound `detMg` is computable, Lemma 43.8). -/
theorem oddQLen_computable : Computable oddQLen := by
  have hq := oddTableQ_primrec' (f := fun x : OddInts => x) Primrec.id
  have hk := oddTableK_primrec.comp hq
  have hdecl := SymPlGH.Algorithm.primrec₂_natPow.comp hq
    (Primrec.nat_add.comp (Primrec.fst.comp Primrec.snd) (Primrec.const 3))
  have hdet := OddCol.detMg_computable.comp (Primrec.pair (Primrec.nat_mul.comp (Primrec.const 2) hq)
    (Primrec.pair (Primrec.nat_max.comp hk (oddTableP_primrec.comp hq)) (Primrec.pair hk
      (Primrec.pair (oddRelLen_primrec' (f := fun x : OddInts => x) Primrec.id)
        (Primrec.pair (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 4) hq) (Primrec.const 4))
          (Primrec.nat_mul.comp (Primrec.const 2) oddQLen₀_primrec)))))).to_comp
  exact (Primrec.nat_max.to_comp.comp (Primrec.nat_max.comp oddQLen₀_primrec hdecl).to_comp hdet).of_eq
    fun _ => rfl

/-- **The integers of the odd branch are computable.** -/
theorem oddParams_computable : Computable oddParams := by
  have hq := oddTableQ_primrec' (f := fun x : OddInts => x) Primrec.id
  have hk := oddTableK_primrec.comp hq
  have hrest : Primrec fun x : OddInts => x.2.2.2 := Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
  exact (Computable.pair (Primrec.nat_mul.comp (Primrec.const 2) hq).to_comp
    (Computable.pair (Primrec.nat_max.comp hk (oddTableP_primrec.comp hq)).to_comp
      (Computable.pair hk.to_comp (Computable.pair oddQLen_computable hrest.to_comp)))).of_eq fun _ => rfl

end Comp

/-- The size bound of the odd branch: `pnorm` at the integers of `oddParams`. -/
def oddSize (pnorm : PairInts → ℕ) (ints : SheetCode → OddInts) (c : SheetCode) : ℕ :=
  pnorm (oddParams (ints c))

/-- `oddSize` is computable in its arguments. -/
theorem oddSize_computable {pnorm : PairInts → ℕ} (hpnorm : Computable pnorm)
    {ints : SheetCode → OddInts} (hints : Computable ints) : Computable (oddSize pnorm ints) :=
  hpnorm.comp (oddParams_computable.comp hints)

/-! ### The shape of a certificate -/

/-- The environments `Lz ++ L` at which the chain `Lz` pins `ζ = exp(2πi/2^t)`. -/
def ZetaEnv (t : ℕ) (L : List ℝ) (L' : List ℝ) : Prop :=
  ∃ Lz : List ℝ, Lz.length = zetaVars t ∧ NumC.val (envOf (Lz ++ L)) (zetaN t) = zetaTwo t ∧ L' = Lz ++ L

end SymPlGH.Decision.Compile.Bal
