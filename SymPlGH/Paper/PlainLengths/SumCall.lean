module

public import SymPlGH.Paper.PlainLengths.Realization
public import SymPlGH.Paper.PlainLengths.Mem
public import SymPlGH.Paper.OddLengths.AlphabetPaper
public import SymPlGH.Decision.Compile.Bal.OddCol.SumCall

/-!
# The graded realization at the sum of the corners of the detector setups, in plain wires

`exists_detGRP`: the graded realization of the library at the sum of the corners of the detector setups
(`exists_detGR`), from generating loops of at most `2k (k² + k² ℓ)` arrows, with the bounds `oddNSL Λ.toOddLengths`,
`oddWP Λ.toOddLengths`, `oddWoL Λ.toOddLengths`, `oddDmSL Λ.toOddLengths` and reduced grade words of at most `Λ.word k
ℓ` letters, for valid lengths `Λ`.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Compile.Bal.OddCol

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.CompactOpening SymPlGH.ComplexDagger
open SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Pair SymPlGH.Decision.Spaces.Words
open SymPlGH.Decision.Spaces.Graded SymPlGH.Decision.Loops SymPlGH.Decision.Loops.Cut SymPlGH.Tensor.Symmetry
open SymPlGH.Evaluation.Odd.Chains
open SymPlGH.Decision.Compile.Bal.Graded (LeavesLe)

attribute [local instance] karoubiLinear
attribute [local instance] IdempotentCompletion.monoidal
attribute [local instance] CompactOpening.karoubi_monoidal_preadditive
attribute [local instance] CompactOpening.karoubi_monoidal_linear
attribute [local instance] Corner.monoidal

universe u v

variable {Λ : PlainLengths} (hΛ : Λ.Valid) (hMem : Λ.MemValid)
include hΛ hMem

section Call

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C} (Od : OddDetectorData d)
  (rows : ∀ X : C, d.toComplexDagger.RowState X) (fin : ∀ X Y : C, FiniteDimensional ℂ (X ⟶ Y))
  (Q : CentralDuals Od.R.tcRangeCentralLetters)
  (sums : ∀ (n : ℕ) (A : Fin n → C), ∃ (X : C) (O : OrthDecomp d X n A), ∀ j x, (Od.Xs x).Natural (O.ι j))
  {hL hR : ℕ} (W : OddW Od hL hR) (Us : UnitSplit (naturalDagger Od.Xs)) (ℓ : ℕ)
  (τ : (naturalDagger Od.Xs).toComplexDagger.RowState (𝟙_ (NaturalCat Od.Xs)))
  {ι : Type} [Fintype ι] (a : ι → Fin Us.m) [∀ c, Fact (UnitProj (naturalDagger Od.Xs) (Us.o (a c)))]
  (hs : ∀ c, SimpleUnit (tcDagger Od.Xs Od.gens) (tcUnit (Us.o (a c))))
  (hsep : CornerSep fun c => tcUnit (gens := Od.gens) (Us.o (a c)))

include τ in
set_option maxHeartbeats 1600000 in
/-- **The graded realization at the sum of the corners of the detector setups**: GRD
form at the actual graph of the letters `W` at the cutoff `ℓ`, with the alphabets of the pair setups of the detector
ranges at the corners (chain length at most `a' ≥ 2q + 2`, `alphabetCL_detector_le`; normal columns,
`normalColumns_corner`), the moved letters and remainders of the sum decomposed over the corners, and every map of
bounded length with a bounded expression in the listed generators `Gs` of the sum. -/
theorem exists_detGRP {k : ℕ} (hk : Us.m ≤ k) (hm : 0 < Us.m) (hℓ : 4 ≤ ℓ) {a' : ℕ} {q : ℕ} (hq : 1 ≤ q)
    (hΓq : Fintype.card Od.Γ ≤ 2 * q) (ha' : 2 * q + 2 ≤ a')
    (Gs : ∀ X Y : Word (Bool ⊕ (Finset Od.Γ × Bool)),
      Set (real (gl (detR Od rows fin Q sums Us a hs hsep) (detD Od rows fin Q sums Us a hs hsep)) X ⟶
        real (gl (detR Od rows fin Q sums Us a hs hsep) (detD Od rows fin Q sums Us a hs hsep)) Y))
    {E₀ d₀ mg : ℕ}
    (hall : GenAll (DaggerKaroubi.monoidalDagger (symDagger (tcDagger Od.Xs Od.gens)
      (oSum fun c => tcUnit (Us.o (a c))))) (detR Od rows fin Q sums Us a hs hsep)
        (detD Od rows fin Q sums Us a hs hsep) Gs E₀ d₀)
    (hG : ∀ X Y, ∀ f ∈ Gs X Y, wleaves X + wleaves Y ≤ mg)
    (hd : oddD0P Λ.toOddLengths k ℓ a' mg ≤ d₀)
    {J : Type} [Fintype J] {nI : ℕ} (hJ : Fintype.card J ≤ nI) (cJ : J → ι) (Xz : J → List (Tok Us.m Od.Γ))
    (hXz : ∀ y, (oddSetting (g := W.toLetterData.graph Us ℓ) Od Us.m Us.o (fun i => (Us.simple i).proj) Us.orth
      Us.sum (W.toLetterData.cls Us) W.z W.z_proj (W.toLetterData.o_le Us) W.U).FitsFrom (a (cJ y)) (a (cJ y))
        (Xz y))
    (hXzl : ∀ y, (Xz y).length ≤ 2 * k + 1)
    {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {Fr : RefFrobenius K} (Gn : BimFunctor (naturalDagger Od.Xs) Fr)
    {p kr c : ℕ} (hU : ∀ u, Fintype.card (Gn.obj (W.U u)).bim.ι ≤ p)
    (hC : ∀ q, Fintype.card (Gn.obj (Od.chainTc q).obj.obj).bim.ι ≤ p) (hkr : Fr.k ≤ kr)
    (hcc : ∀ l, Fintype.card ((Gn.ranges.restrictFull (SymRange (naturalDagger Od.Xs)
      (oSum fun c => tcUnit (gens := Od.gens) (Us.o (a c))).hom)).ranges.obj
        (gl (fun x => symMove (oSum fun c => tcUnit (Us.o (a c))) (detR Od rows fin Q sums Us a hs hsep x))
          (fun b => symMove (oSum fun c => tcUnit (Us.o (a c))) (detD Od rows fin Q sums Us a hs hsep b)) l)).bim.ι ≤
        c) :
    ∃ fac : ι → List ℕ, (∀ c, (fac c).length ≤ k ^ 2) ∧
      (∀ c, ∀ f ∈ fac c, f ≤ LoopGraph.facBound k ℓ) ∧
      ∃ GR : GradedRealization (DaggerKaroubi.monoidalDagger (symDagger (naturalDagger Od.Xs)
          (oSum fun c => tcUnit (gens := Od.gens) (Us.o (a c))).hom))
          (fun x => symMove (oSum fun c => tcUnit (Us.o (a c))) (detR Od rows fin Q sums Us a hs hsep x))
          (fun b => symMove (oSum fun c => tcUnit (Us.o (a c))) (detD Od rows fin Q sums Us a hs hsep b))
          (symMoveGens (oSum fun c => tcUnit (Us.o (a c))) (detR Od rows fin Q sums Us a hs hsep)
            (detD Od rows fin Q sums Us a hs hsep) Gs)
          (Gn.ranges.restrictFull (SymRange (naturalDagger Od.Xs)
            (oSum fun c => tcUnit (gens := Od.gens) (Us.o (a c))).hom)).ranges
          (sumFac fac) (oddNSL Λ.toOddLengths nI (Fintype.card Od.Γ) k ℓ a' p kr c) (oddWP Λ.toOddLengths k ℓ a')
              (oddWoL Λ.toOddLengths k ℓ) E₀
          (oddDmSL Λ.toOddLengths k ℓ p kr),
        GR.brg = none ∧ (∀ x, Nonempty (GR.gc.ltr x).W.unit.ι) ∧ (∀ x l, Nonempty ((GR.gc.ltr x).W.letter l).ι) ∧
          (∀ r h, Nonempty (GR.gc.Rs.B r h).ι) ∧ (∀ z', Nonempty (GR.inp.A z').ι) ∧
          ∃ e : GR.inp.ι ≃ J, (∀ z', GR.inp.Z z' =
          flatSAt (o := fun c => Us.o (a c)) (oSum fun c => tcUnit (gens := Od.gens) (Us.o (a c))).hom
            (symRange_tcSum (sum_orth Od Us.o a hsep)) (cJ (e z'))
            (incl (Corner.dagger (d := naturalDagger Od.Xs) (o := Us.o (a (cJ (e z')))))
              ((oddSetting (g := W.toLetterData.graph Us ℓ) Od Us.m Us.o (fun i => (Us.simple i).proj) Us.orth
                Us.sum (W.toLetterData.cls Us) W.z W.z_proj (W.toLetterData.o_le Us) W.U).inCorner
                (a (cJ (e z'))) (Xz (e z')) (hXz (e z')))) ∧ (GR.inp.v z').length ≤ Λ.word k ℓ) ∧
          ∃ (T : ∀ c : ι, LoopGraph.SpanTree (W.toLetterData.graph Us ℓ) (W.toLetterData.cls Us (a c)))
            (G : ι → (Fin (W.toLetterData.graph Us ℓ).nv × (W.toLetterData.graph Us ℓ).Pos → ℤ) →
              Fin GR.gc.Φ.n → ℤ),
            (∀ c v, (T c).InL v → ∀ i, G c v i % (GR.gc.Φ.ord i : ℤ) = 0) ∧
            (∀ c v v' i, (G c (fun x => v x + v' x) i - (G c v i + G c v' i)) % (GR.gc.Φ.ord i : ℤ) = 0) ∧
            (∀ z', GR.inp.v z' = normStr GR.gc.Φ (G (cJ (e z')) ((T (cJ (e z'))).cnt
              (edgeStr (oddSetting (g := W.toLetterData.graph Us ℓ) Od Us.m Us.o (fun i => (Us.simple i).proj)
                Us.orth Us.sum (W.toLetterData.cls Us) W.z W.z_proj (W.toLetterData.o_le Us) W.U).lab
                  (Xz (e z')))))) ∧
          (∀ x, LeavesLe (wrapLenP Λ.toOddLengths k ℓ a') (GR.gc.ltr x).W.unit.obj) ∧
          (∀ x l, LeavesLe (wrapLenP Λ.toOddLengths k ℓ a') ((GR.gc.ltr x).W.letter l).obj) ∧
          (∀ r h, LeavesLe (Λ.relCL k ℓ + 1) (GR.gc.Rs.B r h)) ∧ (∀ z', LeavesLe (Λ.carCL k ℓ + 1) (GR.inp.A z')) := by
  have hℓ2 : 2 ≤ ℓ := by omega
  obtain ⟨hnv, -, hrel⟩ := W.bounds Us ℓ hm hk
  have hG' : ∀ X Y, ∀ f ∈ symMoveGens (oSum fun c => tcUnit (Us.o (a c))) (detR Od rows fin Q sums Us a hs hsep)
      (detD Od rows fin Q sums Us a hs hsep) Gs X Y, wleaves X + wleaves Y ≤ mg := by
    rintro X Y f ⟨g, hg, -⟩
    exact hG X Y g hg
  exact (oddGradedRealizationSumP Λ.toOddLengths) Od (W.cutFacts Us ℓ τ hk hℓ2) (natural_hasOrthSums Od.Xs sums)
      Od.pair a
    (sum_orth Od Us.o a hsep)
    (fun c => (detU Od rows fin Q Us a hs c).letter id (corner_has_orth_sums (tc_hasOrthSums sums)))
    (fun c => (detU Od rows fin Q Us a hs c).remObjO id (corner_has_orth_sums (tc_hasOrthSums sums)) (tcChain Od))
    _ _ _ Gn hΛ (W.loopLetterFacts Us ℓ τ hk hℓ2) (W.checks Us ℓ τ hm hℓ) hnv hrel (by omega)
    (fun c => (alphabetCL_detector_le Od (tcUnit (Us.o (a c))) rows fin Q (hs c)
      (corner_has_orth_sums (tc_hasOrthSums sums)) hq hΓq).mono ha')
    (fun c => normalColumns_corner Od (tcUnit (Us.o (a c))) (detU Od rows fin Q Us a hs c) id
      (corner_has_orth_sums (tc_hasOrthSums sums)) (fun l => Od.letter_lact l))
    (card_cornerRemainders Od).le
    (sumLetterDecompN Od Us.o a hsep (tc_hasOrthSums sums) (detU Od rows fin Q Us a hs) id)
    (sumRemDecompN Od Us.o a hsep (tc_hasOrthSums sums) (detU Od rows fin Q Us a hs) id (tcChain Od))
    (genAll_symMove _ hall) hG' hd hJ cJ Xz hXz hXzl hU hC hkr hcc

end Call

end SymPlGH.Decision.Compile.Bal.OddCol
