module

public import SymPlGH.Decision.Bounded.PairSum
public import SymPlGH.Decision.Bounded.PairSkel

/-!
# The bounded pair theorem at a sum of corners at given sharp data (Section 44)

Section 44 (the pair theorem used over the resulting sum of corners) with Section 44.2 and Theorem 44.4,
completeness direction. The generators of the whole category of a certificate of the sorted odd branch are the
generators of one choice of bounded sharp data at the sum of the corners (`exists_sumGenAll`). The skeleton of the
bounded pair theorem is built from the same choice, so every generator of its plain calculus is read by a generator
of the whole category (`SkelCover`).

* `SumSharpAt … m L Gs`: `Gs` lists the generators of bounded sharp data at the sum of the corners at the stable
  length `m`, whose spaces `H` are full up to the length `L`;
* `SumSharpCov … dG Gs`: such data at a stable length `m ≤ dG` and a length `L` covering the encodings of `Gs`;
* `PairShapeDataBEsumT pnorm bnd`: `PairShapeDataBEsum` for the generators of such data, with the reading of the
  generators of the plain calculus (`SkelCover`);
* `pairNormST`, `pairBndST`: the size and index bounds at the sum with queries up to `dM` letters;
* `pair_shapeDataBEsumT`: `PairShapeDataBEsumT pairNormST pairBndST`.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Compile.Bal

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.CompactOpening SymPlGH.ComplexDagger SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Words
open SymPlGH.Decision.Spaces.Sharp SymPlGH.Decision.Spaces.Pair SymPlGH.Decision.Spaces.Fibres
open SymPlGH.Decision.Spaces.Graded SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Compile
open SymPlGH.Decision.Bounded SymPlGH.Algorithm.Language SymPlGH.Tensor.Symmetry
open SymPlGH.Decision.Spaces.Pair.PairSetup (blockBound)

attribute [local instance] karoubiLinear
attribute [local instance] IdempotentCompletion.monoidal
attribute [local instance] CompactOpening.karoubi_monoidal_preadditive
attribute [local instance] CompactOpening.karoubi_monoidal_linear
attribute [local instance] Corner.monoidal

universe u v

section Cover

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] (d : MonoidalDagger C)
  {ι : Type} [Fintype ι] (o : ι → (𝟙_ C ⟶ 𝟙_ C)) [∀ κ, Fact (UnitProj d (o κ))] (hsep : CornerSep o)
  [Fact (UnitProj d (oSum o))] (fin : ∀ X Y : C, FiniteDimensional ℂ (X ⟶ Y)) (sums : HasOrthSums d)
  {Λ : Type} {Zl : Λ → TargetRanges d}
  (U : ∀ κ, PairSetup (Corner.dagger (d := d) (o := o κ)) (fun l => cmp (o κ) (Zl l)))
  {Γ : Type} [Fintype Γ] [LinearOrder Γ] (lt : Γ → Λ) (Pc : Γ → TargetRanges d)

/-- **The generators of bounded sharp data at a sum of corners** (Lemma 43.7, Section 44): `Gs` is the list
`sharpList` of the swaps, the passages, the blocks, the maps `b` and the cups and states at the stable length `m` of
sharp data at the sum, with at most `blockBound (n + k)` blocks on normal words of at most `Bounded.pE (n + k)` letters, at most
`pNb` maps `b` on canonical words of at most `m` letters for each pair of remainders, passing the append checks, with
all spaces `H` full up to the length `L`. -/
def SumSharpAt (n p k m L : ℕ)
    (Gs : List (Σ X Y : Word (Bool ⊕ (Finset Γ × Bool)),
      real (gl (sumRem hsep sums U lt Pc) (sumLetter hsep sums U lt)) X ⟶
        real (gl (sumRem hsep sums U lt Pc) (sumLetter hsep sums U lt)) Y)) : Prop :=
  ∃ (E : Decompositions (Finset Γ × Bool) Bool (sumRem hsep sums U lt Pc) (sumLetter hsep sums U lt))
    (bs : RemainderMaps (Finset Γ × Bool) Bool (sumRem hsep sums U lt Pc) (sumLetter hsep sums U lt))
    (hfin : ∀ i j, Finite (bs.idx i j)),
    (∀ i l, (E.blocks i l).length ≤ blockBound (n + k)) ∧
    (∀ i l, ∀ x ∈ E.blocks i l, Fibres.wlen x.2.1 ≤ Bounded.pE (n + k)) ∧
    (∀ i l, ∀ x ∈ E.blocks i l, nlv x.2.1 ≤ Bounded.pE (n + k) + 1) ∧
    (∀ i j, Nat.card (bs.idx i j) ≤ Bounded.pNb (n + k) (k * (p ^ 3 + 1)) k) ∧
    (∀ i j (x : bs.idx i j), ∃ l : List Bool, bs.word x = canonL l ∧ l.length ≤ m) ∧
    AppendChecks (stSpaces (d := DaggerKaroubi.monoidalDagger (symDagger d (oSum o)))
        (range_finiteDimensional (symDagger d (oSum o)).toComplexDagger (sym_finiteDimensional fin))
        (sumLetterPair hsep sums U lt).r (sumLetterPair hsep sums U lt).s m) bs
      (centralPassages (sumRem hsep sums U lt Pc) (sumLetters hsep sums U lt)) E
      (listGens (stGens (range_finiteDimensional (symDagger d (oSum o)).toComplexDagger (sym_finiteDimensional fin))
        (sumLetterPair hsep sums U lt).r (sumLetterPair hsep sums U lt).s m)) ∧
    (∀ g ∈ stGens (range_finiteDimensional (symDagger d (oSum o)).toComplexDagger (sym_finiteDimensional fin))
        (sumLetterPair hsep sums U lt).r (sumLetterPair hsep sums U lt).s m,
      g.2.2 ∈ (stSpaces (d := DaggerKaroubi.monoidalDagger (symDagger d (oSum o)))
        (range_finiteDimensional (symDagger d (oSum o)).toComplexDagger (sym_finiteDimensional fin))
        (sumLetterPair hsep sums U lt).r (sumLetterPair hsep sums U lt).s m).S g.1 g.2.1) ∧
    (∀ i U' j V, Fibres.wlen U' + Fibres.wlen V ≤ L →
      H (stSpaces (d := DaggerKaroubi.monoidalDagger (symDagger d (oSum o)))
        (range_finiteDimensional (symDagger d (oSum o)).toComplexDagger (sym_finiteDimensional fin))
        (sumLetterPair hsep sums U lt).r (sumLetterPair hsep sums U lt).s m) bs i U' j V = ⊤) ∧
    Gs = sharpList (centralPassages (sumRem hsep sums U lt Pc) (sumLetters hsep sums U lt)) E bs
      (stGens (range_finiteDimensional (symDagger d (oSum o)).toComplexDagger (sym_finiteDimensional fin))
        (sumLetterPair hsep sums U lt).r (sumLetterPair hsep sums U lt).s m)
      [true, false] Finset.univ.toList (lidxOf bs hfin)

/-- **The generators of bounded sharp data at a sum of corners within `dG`** (Section 44.2): `SumSharpAt` at a
stable length `m ≤ dG` and a length `L` with `Bounded.pE (n + k) (|X| + |Y|) ≤ L` for every listed generator `X → Y`. -/
def SumSharpCov (n p k dG : ℕ)
    (Gs : List (Σ X Y : Word (Bool ⊕ (Finset Γ × Bool)),
      real (gl (sumRem hsep sums U lt Pc) (sumLetter hsep sums U lt)) X ⟶
        real (gl (sumRem hsep sums U lt Pc) (sumLetter hsep sums U lt)) Y)) : Prop :=
  ∃ m L : ℕ, m ≤ dG ∧ SumSharpAt d o hsep fin sums U lt Pc n p k m L Gs ∧
    ∀ g ∈ Gs, Bounded.pE (n + k) * (Fibres.wlen g.1 + Fibres.wlen g.2.1) ≤ L

variable {d o hsep fin sums U lt Pc} in
/-- The generators of sharp data within `dG` are within every larger `dG'`. -/
theorem SumSharpCov.mono {n p k dG dG' : ℕ}
    {Gs : List (Σ X Y : Word (Bool ⊕ (Finset Γ × Bool)),
      real (gl (sumRem hsep sums U lt Pc) (sumLetter hsep sums U lt)) X ⟶
        real (gl (sumRem hsep sums U lt Pc) (sumLetter hsep sums U lt)) Y)}
    (h : SumSharpCov d o hsep fin sums U lt Pc n p k dG Gs) (hd : dG ≤ dG') :
    SumSharpCov d o hsep fin sums U lt Pc n p k dG' Gs :=
  let ⟨m, L, hm, hA, hG⟩ := h
  ⟨m, L, hm.trans hd, hA, hG⟩

end Cover

/-- **Bounded sharp shapes at a sum of corners at given sharp data, over the full reference** (Sections 43, 44 and
44.2; Theorem 45.2): `PairShapeDataBEsum`, where the generators `Gs` of the whole category are the generators of
bounded sharp data at the sum within `dG` (`SumSharpCov`), every generator of the plain calculus of the skeleton is
read by a generator of the whole category (`SkelCover`), and for a membership length `dM` the queries of the skeleton
contain those of the block tests of every layout whose words have at most `dM` letters (`QueriesUpTo`), with the size
and index bounds at `dM`. -/
def PairShapeDataBEsumT (pnorm : ℕ → PairInts → ℕ) (bnd : ℕ → SkelInts → ℕ) : Prop :=
  ∀ {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
    [MonoidalPreadditive C] [MonoidalLinear ℂ C] (d : MonoidalDagger C)
    {ι : Type} [Fintype ι] (o : ι → (𝟙_ C ⟶ 𝟙_ C)) [∀ κ, Fact (UnitProj d (o κ))] (hsep : CornerSep o)
    [Fact (UnitProj d (oSum o))] (_ : ∀ X : C, d.toComplexDagger.RowState X) (fin : ∀ X Y : C, FiniteDimensional ℂ (X ⟶ Y))
    (sums : HasOrthSums d)
    {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K} (G : BimFunctor (symDagger d (oSum o)) F)
    {Λ : Type} {Zl : Λ → TargetRanges d}
    (_ : ∀ κ l, lact (unitK d (o κ)) (Zl l) = ract (unitK d (o κ)) (Zl l))
    (U : ∀ κ, PairSetup (Corner.dagger (d := d) (o := o κ)) (fun l => cmp (o κ) (Zl l)))
    {Γ : Type} [Fintype Γ] [LinearOrder Γ] (lt : Γ → Λ)
    (Pc : Γ → TargetRanges d) (_ : PairData (DaggerKaroubi.monoidalDagger d) Pc (fun p => Zl (lt p)))
    (_ : ∀ p, ExactPairing (Pc p) (Pc p)) (n p k : ℕ),
    Fintype.card Γ ≤ n → F.k ≤ k → k ≤ p → Fintype.card ι ≤ k →
    (∀ κ (w : List Γ), Fintype.card (G.obj (cornerS o hsep κ (cmp (o κ) (listObj Pc w)))).bim.ι ≤
      p ^ w.length * k) →
    (∀ κ (l : Λ), Fintype.card (G.obj (cornerS o hsep κ (cmp (o κ) (Zl l)))).bim.ι ≤ p ^ 3) →
      (∀ κ q, ∃ (i : Finset Γ × Bool) (w : incl (Corner.dagger (d := d) (o := o κ)) (cmp (o κ) (Pc q)) ⟶
          (U κ).remObjO lt (corner_has_orth_sums sums) Pc i),
        IsUnitary (DaggerKaroubi.monoidalDagger (Corner.dagger (d := d) (o := o κ))) w) ∧
      ∀ (dM dG cnt litN extraN : ℕ) (hs : List DSlot)
        (Gs : List (Σ X Y : Word (Bool ⊕ (Finset Γ × Bool)),
          real (gl (sumRem hsep sums U lt Pc) (sumLetter hsep sums U lt)) X ⟶
            real (gl (sumRem hsep sums U lt Pc) (sumLetter hsep sums U lt)) Y)),
        SumSharpCov d o hsep fin sums U lt Pc n p k dG Gs →
        (∀ g ∈ Gs, (leaves g.1).length + (leaves g.2.1).length ≤ dG) → hs.length + Gs.length ≤ cnt →
        (∀ h ∈ hs, h.Within dG litN) →
        ∃ (s₀ : Shape) (A₀ : ℕ → FM),
          SkelFacts G.ranges (sumRem hsep sums U lt Pc) (sumLetter hsep sums U lt) id_zeroRangeOf
            (n, p, k, dG, cnt, litN, extraN) (bnd dM) hs Gs s₀ A₀ ∧ SkelCover s₀ A₀ ∧ QueriesUpTo s₀ dM ∧
          ∀ (tl : List DSlot) (extra : List (List MTok × List MTok)), (∀ h ∈ tl, Boxed h.1 h.2.1 h.2.2.2) →
            tyNorm (.list Prog.slotT) (tl.map DSlot.entry) + tyNorm (.list Prog.extraT) extra ≤ extraN →
            tyNorm Prog.shapeT (s₀.extend tl extra) ≤ pnorm dM (n, p, k, dG, cnt, litN, extraN) ∧
            SkelModel G.ranges (sumRem hsep sums U lt Pc) (sumLetter hsep sums U lt) id_zeroRangeOf
              (s₀.extend tl extra).fillUniv (s₀.extendA A₀ tl)

end SymPlGH.Decision.Compile.Bal

namespace SymPlGH.Decision.Bounded

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.CompactOpening SymPlGH.ComplexDagger SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Words
open SymPlGH.Decision.Spaces.Sharp SymPlGH.Decision.Spaces.Pair SymPlGH.Decision.Spaces.Fibres
open SymPlGH.Decision.Spaces.Graded SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Compile
open SymPlGH.Decision.Compile.Bal SymPlGH.Algorithm.Language SymPlGH.Tensor.Symmetry
open SymPlGH.Decision.Spaces.Pair.PairSetup (blockBound)

attribute [local instance] karoubiLinear
attribute [local instance] IdempotentCompletion.monoidal
attribute [local instance] CompactOpening.karoubi_monoidal_preadditive
attribute [local instance] CompactOpening.karoubi_monoidal_linear
attribute [local instance] Corner.monoidal

universe u v

/-- **The size bound at a sum of corners with queries up to `dM` letters**: `pairNormT dM` at `sumInts`. -/
def pairNormST (dM : ℕ) (x : PairInts) : ℕ := pairNormT dM (sumInts x)

/-- **The index bound at a sum of corners with queries up to `dM` letters**: `pairBndT dM` at
`(n + k, k (p³ + 1), k, dG, cnt)`. -/
def pairBndST (dM : ℕ) (x : SkelInts) : ℕ := pairBndT dM (x.1 + x.2.2.1, x.2.2.1 * (x.2.1 ^ 3 + 1), x.2.2)

/-- The size bound `pairNormST` is computable in the length `dM` and the integers. -/
theorem pairNormST_computable : Computable fun y : ℕ × PairInts => pairNormST y.1 y.2 :=
  (pairNormT_computable.comp (Computable.fst.pair (sumInts_primrec.to_comp.comp Computable.snd))).of_eq fun _ => rfl

/-- The index bound `pairBndST` is computable in the length `dM` and the integers. -/
theorem pairBndST_computable : Computable fun y : ℕ × SkelInts => pairBndST y.1 y.2 := by
  have hk : Primrec fun x : SkelInts => x.2.2.1 := Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have hp : Primrec fun x : SkelInts => x.2.1 := Primrec.fst.comp Primrec.snd
  have h : Primrec fun x : SkelInts => ((x.1 + x.2.2.1, x.2.2.1 * (x.2.1 ^ 3 + 1), x.2.2) : SkelInts) :=
    Primrec.pair (Primrec.nat_add.comp Primrec.fst hk)
      (Primrec.pair (Primrec.nat_mul.comp hk (Primrec.nat_add.comp
        (SymPlGH.Algorithm.primrec₂_natPow.comp hp (Primrec.const 3)) (Primrec.const 1)))
        (Primrec.snd.comp Primrec.snd))
  exact (pairBndT_computable.comp (Computable.fst.pair (h.to_comp.comp Computable.snd))).of_eq fun _ => rfl

/-- **The bounded pair theorem at a sum of corners at given sharp data** (Sections 43, 44 and 44.2; Theorem 45.2):
`PairShapeDataBEsumT` with the size bounds `pairNormST` and the index bounds `pairBndST`. The skeleton is that of
`pair_shapeData_coreExt` at the sharp data of the generators, at the integers `(n + k, k (p³ + 1), k)` of the sum. -/
theorem pair_shapeDataBEsumT : PairShapeDataBEsumT.{u, v} pairNormST pairBndST := by
  intro C _ _ _ _ _ _ d ι _ o _ hsep _ rows fin sums K _ _ _ F G Λ Zl hZ U Γ _ _ lt Pc hPD selfDual n p k hn hk _ hι
    hw hz
  classical
  refine ⟨fun κ q => ⟨({q}, false),
      (λ_ _).inv ≫ _ ◁ (fullMap (A := incl (Corner.dagger (d := d) (o := o κ)) (cmp (o κ) (Pc q)))
        (B := PairSetup.cword (o κ) Pc [q]) rfl rfl (cmpMap (o κ) (ρ_ (Pc q)).inv) ≫
          eqToHom (congrArg (PairSetup.cword (o κ) Pc) (Finset.sort_singleton _ q).symm)),
      LetterPassages.isUnitary_comp (LetterPassages.isUnitary_leftUnitor_inv _)
        (LetterPassages.isUnitary_whiskerLeft _ (LetterPassages.isUnitary_comp
          (fullMap_unitary rfl rfl (cmpMap_unitary (LetterPassages.isUnitary_rightUnitor_inv _)))
          (isUnitary_eqToHom _)))⟩, ?_⟩
  intro dM dG cnt litN extraN hs Gs hcov hcw hcnt hhs
  obtain ⟨m, L, hmd, ⟨E, bs, hfin, hEn, hEl, hEv, hNb, hcan, hA, hsg, hH, rfl⟩, hG⟩ := hcov
  obtain ⟨s₀, A₀, hF, hQ, hC, hM⟩ := pair_shapeData_coreExt G (n := n + k) (p := k * (p ^ 3 + 1)) (k := k) (by omega) hk
    (sumLetter hsep sums U lt) (sumLetters hsep sums U lt) (sumLetter_conjugateCups hsep sums U lt)
    (sumLetterPair_exchanged hsep sums U lt) (sumRem hsep sums U lt Pc)
    (range_finiteDimensional (symDagger d (oSum o)).toComplexDagger (sym_finiteDimensional fin))
    (card_sumLetter_le hsep G sums U lt hn hι hz) (card_sumRem_le hsep G sums U lt Pc hn hk hι hw hz)
    ((card_unit_ranges G).le.trans hk) E bs hfin m L hEn hEl hEv hNb hcan hA hsg hH
    dM dG cnt litN extraN (hmd.trans (le_pM _ _ _ _)) hs _ hcw hcnt hhs hG
  exact ⟨s₀, A₀, { hF with }, hC fun g hg => hg, hQ, hM⟩

end SymPlGH.Decision.Bounded
