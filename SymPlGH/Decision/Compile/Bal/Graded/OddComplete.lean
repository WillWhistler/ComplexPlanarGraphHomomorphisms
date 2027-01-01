module

public import SymPlGH.Decision.Compile.Bal.Graded.OddSound
public import SymPlGH.Decision.Compile.Bal.Graded.PrimBound
public import SymPlGH.Decision.Compile.Bal.OddBranchEsumT
public import SymPlGH.Decision.Bounded.PairSum

/-!
# Bounded completeness of the sorted odd branch from the supply at a sum of corners

See Section 44. A
certificate of the sorted odd branch is a shape, a grading part and a certificate of Lemma 45.1. At a code of the
branch denoting a sheet of finite raw type, with a certificate `w` of Lemma 45.1 among the computed candidates:

* `OddSupplyAt x dM gB c w L`: detector data with a separated family of simple units `o_κ` of `Tc` (one in each
  component of the natural category, Section 44; at most `k` of them) and a realization of `Tc` over the reference of
  the whole category within the integers `x` of the code, a grading part `g` without requests of size at most `gB`, and
  the data the branch lists with requests on every skeleton of the alphabet of the sum of the corners listing the
  queries of the layouts with words of at most `dM` codes (`SkelSupplyT` at `sumRem`, `sumLetter`), whose listed
  generators are the generators of bounded sharp data at the sum (`SumSharpCov`), with the checks
  `oddRV oddMoreW c w · (fillReq · g)`, `gpOK · (fillReq · g)` and `plainGensListed`, the tests
  `oddTests c w · (fillReq · g)` and the requests of `fillReq · g`, at the environments where a chain pins `ζ`;
* `oddGSpec_completeB_of_supply`: if the supply holds at a candidate passing the full check at every such code
  (Theorem 45.2 needs one certificate), the branch is complete for the bounded
  specification `oddGSpec oddMoreW` with the size bound `oddCSize ints dM gB` (the bounded pair theorem at a sum of
  corners with the generators of bounded sharp data, `pair_shapeDataBEsumT`, gives the shape, `oddShape_existsE_sumT`);
* `sortedOdd_soundComplete_of_supply`: the same specification is sound given Lemma 45.1, so the supply gives both
  inputs of the sorted odd branch at the frontier.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace SymPlGH.Decision.Compile.Bal.Graded

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.CompactOpening SymPlGH.ComplexDagger SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Words
open SymPlGH.Decision.Spaces.Sharp SymPlGH.Decision.Spaces.Pair SymPlGH.Tensor.Symmetry
open SymPlGH.Decision.Spaces.Fibres
open SymPlGH.Decision.Run SymPlGH.Decision.RealTest SymPlGH.Evaluation.Odd.Chains
open SymPlGH.Decision.Compile SymPlGH.Decision.Bounded SymPlGH.Algorithm.Language SymPlGH.Decision.Branch
open SymPlGH.Decision.Compile.Bal SymPlGH.Assembly

attribute [local instance] karoubiLinear
attribute [local instance] IdempotentCompletion.monoidal
attribute [local instance] CompactOpening.karoubi_monoidal_preadditive
attribute [local instance] CompactOpening.karoubi_monoidal_linear
attribute [local instance] Corner.monoidal

universe u v

/-- **The supply of the sorted odd branch at a code** (Sections 43 and 44):
detector data with the conjugates of the detector ranges, a separated family `o` of simple units of `Tc` (no object of
`Tc` with a nonzero part between two of them, Section 44) of at most `k` corners, a realization `G` of `Tc` within
the integers `x` (its reference of dimension at most `k`, every chain word restricted to each `o_κ` as a whole of
dimension at most `p^|w| k`), a grading part `g` of size at most `gB`, and the data the branch lists on every skeleton
of the alphabet of the sum of the corners — the orthogonal sums over the corners of the letters and restricted
remainders of the pair setups of the corners, in the symmetric ranges of the sum of the units, realized by the
restriction of `G` to them — with the checks of the branch and of the grading part at `g` and the tests at `g`, when
every chain restricted to each corner lies unitarily in a restricted remainder of that corner. -/
def OddSupplyAt (x : OddInts) (dM gB : ℕ) (c : SheetCode) (w : PrimCert) (L : List ℝ) : Prop :=
  ∃ (C : Type u) (_ : Category.{v} C) (_ : MonoidalCategory C) (_ : Preadditive C) (_ : Linear ℂ C)
    (_ : MonoidalPreadditive C) (_ : MonoidalLinear ℂ C) (d : MonoidalDagger C)
    (rows : ∀ X : C, d.toComplexDagger.RowState X) (fin : ∀ X Y : C, FiniteDimensional ℂ (X ⟶ Y))
    (Od : OddDetectorData d)
    (sums : ∀ (n : ℕ) (A : Fin n → C), ∃ (X : C) (O : OrthDecomp d X n A), ∀ j x, (Od.Xs x).Natural (O.ι j))
    (Q : CentralDuals Od.R.tcRangeCentralLetters)
    (ι : Type) (_ : Fintype ι) (o : ι → (𝟙_ (NaturalComponent Od.Xs Od.gens) ⟶ 𝟙_ (NaturalComponent Od.Xs Od.gens)))
    (_ : ∀ κ, Fact (UnitProj (tcDagger Od.Xs Od.gens) (o κ))) (hs : ∀ κ, SimpleUnit (tcDagger Od.Xs Od.gens) (o κ))
    (hsep : CornerSep o)
    (K : Type) (_ : Ring K) (_ : Algebra ℂ K) (_ : StarRing K) (F : RefFrobenius K)
    (G : BimFunctor (tcDagger Od.Xs Od.gens) F) (g : GPart),
    tyNorm gPartT g ≤ gB ∧ Fintype.card Od.Γ ≤ 2 * oddTableQ x.1 x.2.1 ∧
    F.k ≤ oddTableK (oddTableQ x.1 x.2.1) ∧ Fintype.card ι ≤ oddTableK (oddTableQ x.1 x.2.1) ∧
    (∀ κ (w : List Od.Γ), Fintype.card (G.ranges.obj (cmpRange (o κ) (listObj (fun p => incl
      (tcDagger Od.Xs Od.gens) (Od.chainTc p).obj) w))).bim.ι ≤
        oddDimP (oddTableQ x.1 x.2.1) ^ w.length * oddTableK (oddTableQ x.1 x.2.1)) ∧
    ((∀ κ p, ∃ (i : Finset Od.Γ × Bool) (w' : incl (Corner.dagger (d := tcDagger Od.Xs Od.gens) (o := o κ))
          (cmp (o κ) (incl (tcDagger Od.Xs Od.gens) (Od.chainTc p).obj)) ⟶
            (detectorPairSetup Od.R rows fin Q (hs κ)).remObjO id (detector_hasOrthSums sums)
              (fun p => incl (tcDagger Od.Xs Od.gens) (Od.chainTc p).obj) i),
        IsUnitary (DaggerKaroubi.monoidalDagger (Corner.dagger (d := tcDagger Od.Xs Od.gens) (o := o κ))) w') →
      haveI : Fact (UnitProj (tcDagger Od.Xs Od.gens) (oSum o)) :=
        ⟨unitProj_oSum (fun _ => Fact.out) fun _ _ hne => hsep.orth hne⟩
      SkelSupplyT (G.ranges.restrictFull (SymRange (tcDagger Od.Xs Od.gens) (oSum o))).ranges
        (sumRem hsep (tc_hasOrthSums sums) (fun κ => detectorPairSetup Od.R rows fin Q (hs κ)) id
          (fun p => incl (tcDagger Od.Xs Od.gens) (Od.chainTc p).obj))
        (sumLetter hsep (tc_hasOrthSums sums) (fun κ => detectorPairSetup Od.R rows fin Q (hs κ)) id)
        id_zeroRangeOf (oddParams x) dM (pairBndST dM)
        (fun s => oddRV oddMoreW c w s (fillReq s g) && gpOK s (fillReq s g) && s.plainGensListed)
        (fun s => oddTests c w s (fillReq s g)) (fun s => fillReq s g) (ZetaEnv (tOf c w) L)
        (fun dG Gs => SumSharpCov (tcDagger Od.Xs Od.gens) o hsep (tc_finiteDimensional fin) (tc_hasOrthSums sums)
          (fun κ => detectorPairSetup Od.R rows fin Q (hs κ)) id
          (fun p => incl (tcDagger Od.Xs Od.gens) (Od.chainTc p).obj)
          (oddParams x).1 (oddParams x).2.1 (oddParams x).2.2.1 dG Gs))

/-- **The size bound of the sorted odd branch**: the shape at the integers of the code and the query word bound, the
grading part and the certificate of Lemma 45.1. -/
def oddCSize (ints : SheetCode → OddInts) (dM gB : SheetCode → ℕ) (c : SheetCode) : ℕ :=
  pairNormST (dM c) (oddParams (ints c)) + gB c + primSize c

/-- `oddCSize` is computable in its arguments. -/

theorem oddCSize_computable {ints : SheetCode → OddInts} (hints : Computable ints) {dM : SheetCode → ℕ}
    (hdM : Computable dM) {gB : SheetCode → ℕ} (hgB : Computable gB) : Computable (oddCSize ints dM gB) := by
  have h0 : Computable fun c => (dM c, oddParams (ints c)) := hdM.pair (oddParams_computable.comp hints)
  have h1 := pairNormST_computable.comp h0
  refine (Primrec.nat_add.to_comp.comp (Primrec.nat_add.to_comp.comp h1 hgB) primSize_computable).of_eq fun c => ?_
  simp only [Function.comp_apply, oddCSize]

/-- **Bounded completeness of the sorted odd branch from the supply at a candidate** (Section 44 and
Theorem 44.4): if at every code of the branch denoting a sheet of finite raw type the supply of the branch holds, within
the integers `ints c`, the query word bound `dM c` and the bound `gB c`, at some candidate of Lemma 45.1 passing the
full check, the branch is complete for `oddGSpec oddMoreW` with the size bound `oddCSize ints dM gB`. -/
theorem oddGSpec_completeB_of_supply {ints : SheetCode → OddInts} (hints : Computable ints) {dM : SheetCode → ℕ}
    (hdM : Computable dM) {gB : SheetCode → ℕ} (hgB : Computable gB) (spec : Compile.Bal.Branch → BoundedSpec)
    (he : spec Compile.Bal.Branch.sortedOdd =
      oddGSpec oddMoreW oddMoreW_computable (oddCSize ints dM gB) (oddCSize_computable hints hdM hgB))
    (h : ∀ (c : SheetCode) (S : EdgeProblem) (L : List ℝ),
      branchOf c = Compile.Bal.Branch.sortedOdd → Denotes c S → S.IsSheet → S.FRT → Described c S L →
        ∃ w ∈ primCands c, primaryCertFull c w = true ∧ OddSupplyAt.{u, v} (ints c) (dM c) (gB c) c w L) :
    BranchCompleteB spec Compile.Bal.Branch.sortedOdd := by
  refine gSpec_completeB_of spec he primSize (fun c => pairNormST (dM c) (oddParams (ints c)) + gB c)
    (fun _ => le_rfl) ?_
  intro c S L hb hd hS hf hL
  obtain ⟨w, hwc, hw1, C, _, _, _, _, _, _, d, rows, fin, Od, sums, Q, ι, _, o, _, hs, hsep, K, _, _, _, F, G, g, hg,
    hn, hk, hι, hw, hbr⟩ := h c S L hb hd hS hf hL
  obtain ⟨s, hnorm, hv, hsent⟩ := oddShape_existsE_sumT pairNormST pairBndST pair_shapeDataBEsumT (ints c) (dM c) d
    rows fin Od sums Q o hs hsep F G hn hk hι hw _ _ _ (tOf c w) L hbr
  simp only [Bool.and_eq_true] at hv
  refine ⟨w, le_primSize hwc, hw1, cycOf_complete c w, s, g, ?_, hv.1.1, hv.1.2, hv.2, hsent⟩
  have hs' : tyNorm Prog.shapeT s ≤ pairNormST (dM c) (oddParams (ints c)) := hnorm
  omega

/-- **The sorted odd branch is sound and complete for one specification** (Theorem 45.2): with the supply at a
candidate at every code, the specification `oddGSpec oddMoreW` with the size bound `oddCSize ints dM gB` is sound given
Lemma 45.1 (`oddGSpec_soundBP`) and complete with its bound (`oddGSpec_completeB_of_supply`): the two inputs of the
sorted odd branch at the frontier (`statements_of_frontier`). -/
theorem sortedOdd_soundComplete_of_supply {ints : SheetCode → OddInts} (hints : Computable ints)
    {dM : SheetCode → ℕ} (hdM : Computable dM) {gB : SheetCode → ℕ} (hgB : Computable gB)
    (h : ∀ (c : SheetCode) (S : EdgeProblem) (L : List ℝ),
      branchOf c = Compile.Bal.Branch.sortedOdd → Denotes c S → S.IsSheet → S.FRT → Described c S L →
        ∃ w ∈ primCands c, primaryCertFull c w = true ∧ OddSupplyAt.{u, v} (ints c) (dM c) (gB c) c w L) :
    BranchSoundBP (fun _ => oddGSpec oddMoreW oddMoreW_computable (oddCSize ints dM gB)
        (oddCSize_computable hints hdM hgB)) Compile.Bal.Branch.sortedOdd ∧
      BranchCompleteB
        (fun _ => oddGSpec oddMoreW oddMoreW_computable (oddCSize ints dM gB) (oddCSize_computable hints hdM hgB))
        Compile.Bal.Branch.sortedOdd :=
  ⟨oddGSpec_soundBP _ _ _ rfl, oddGSpec_completeB_of_supply hints hdM hgB _ rfl h⟩

end SymPlGH.Decision.Compile.Bal.Graded
