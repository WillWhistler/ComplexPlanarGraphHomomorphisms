module

public import SymPlGH.Decision.Loops.Cut.OddGraded
public import SymPlGH.Decision.Loops.Cut.DetectorAlphabet
public import SymPlGH.Decision.Compile.Bal.Graded.OddSupplyLift
public import SymPlGH.Decision.Compile.Bal.OddCol.CompSep
public import SymPlGH.Decision.Compile.Bal.OddCol.CutProd

/-!
# The graded realization at the sum of the corners of the detector setups (Section 44)

Section 44 (a partition of `1_K` into nonzero orthogonal central projections `e_i`, grouped into
components, with a chosen `o` in each, at the sum of the corners) with Theorem 44.4 (the
alphabet of each corner, every letter of which, the duals included, has chain length at most `a`) at the pair setups
of the detector ranges at a family of simple units `o_c = tcUnit (oN (a c))` of `T_c`, separated in `T_c`:

* `sum_orth`: the units of the family are orthogonal in the natural category;
* `sumLetterDecompN`, `sumRemDecompN`: the moved letters and remainders of the sum are the orthogonal sums of the
  flattened moved letters and remainders of the corners (the hypotheses `OD`, `OR` of
  `oddGradedRealizationSum`).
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

attribute [local instance] karoubiLinear
attribute [local instance] IdempotentCompletion.monoidal
attribute [local instance] CompactOpening.karoubi_monoidal_preadditive
attribute [local instance] CompactOpening.karoubi_monoidal_linear
attribute [local instance] Corner.monoidal

universe u v

section Decomp

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C} (Od : OddDetectorData d)
  {m : ℕ} (oN : Fin m → (𝟙_ (NaturalCat Od.Xs) ⟶ 𝟙_ (NaturalCat Od.Xs)))
  {ι : Type} [Fintype ι] (a : ι → Fin m) [∀ c, Fact (UnitProj (naturalDagger Od.Xs) (oN (a c)))]
  (hsep : CornerSep fun c => tcUnit (gens := Od.gens) (oN (a c)))

include hsep in
/-- **The units of a family separated in `T_c` are orthogonal in the natural category.** -/
theorem sum_orth : ∀ c c', c ≠ c' → oN (a c) ≫ oN (a c') = 0 := fun _ _ hne =>
  congrArg (fun f : 𝟙_ (NaturalComponent Od.Xs Od.gens) ⟶ 𝟙_ _ => f.hom) (hsep.orth hne)

variable (sums : HasOrthSums (tcDagger Od.Xs Od.gens)) {Λ : Type} {Zl : Λ → TargetRanges (tcDagger Od.Xs Od.gens)}
  (U : ∀ c, PairSetup (Corner.dagger (d := tcDagger Od.Xs Od.gens) (o := tcUnit (oN (a c))))
    (fun l => cmp (tcUnit (oN (a c))) (Zl l)))
  {Γ : Type} [Fintype Γ] (lt : Γ → Λ)

/-- **The moved letters of the sum are the orthogonal sums of the flattened moved letters of the corners** (the
hypothesis `OD` of `oddGradedRealizationSum`). -/
def sumLetterDecompN (b : Bool) :
    OrthDecomp (DaggerKaroubi.monoidalDagger (symDagger (naturalDagger Od.Xs)
      (oSum fun c => tcUnit (gens := Od.gens) (oN (a c))).hom))
      (symMove (oSum fun c => tcUnit (gens := Od.gens) (oN (a c))) (sumLetter hsep sums U lt b))
      (Fintype.card ι)
      fun j => flatSAt (o := fun c => oN (a c)) (oSum fun c => tcUnit (gens := Od.gens) (oN (a c))).hom
        (symRange_tcSum (sum_orth Od oN a hsep)) (cornerEnum ι j)
        (aD Od (a (cornerEnum ι j)) ((U (cornerEnum ι j)).letter lt (corner_has_orth_sums sums)) b) :=
  OrthDecomp.symMove (oSum fun c => tcUnit (gens := Od.gens) (oN (a c)))
    (cornerSumDecomp (fun c => tcUnit (gens := Od.gens) (oN (a c))) sums _)

variable [LinearOrder Γ] (Pc : Γ → TargetRanges (tcDagger Od.Xs Od.gens))

/-- **The moved remainders of the sum are the orthogonal sums of the flattened moved remainders of the corners** (the
hypothesis `OR` of `oddGradedRealizationSum`). -/
def sumRemDecompN (x : Finset Γ × Bool) :
    OrthDecomp (DaggerKaroubi.monoidalDagger (symDagger (naturalDagger Od.Xs)
      (oSum fun c => tcUnit (gens := Od.gens) (oN (a c))).hom))
      (symMove (oSum fun c => tcUnit (gens := Od.gens) (oN (a c))) (sumRem hsep sums U lt Pc x))
      (Fintype.card ι)
      fun j => flatSAt (o := fun c => oN (a c)) (oSum fun c => tcUnit (gens := Od.gens) (oN (a c))).hom
        (symRange_tcSum (sum_orth Od oN a hsep)) (cornerEnum ι j)
        (aR Od (a (cornerEnum ι j)) ((U (cornerEnum ι j)).remObjO lt (corner_has_orth_sums sums) Pc) x) :=
  OrthDecomp.symMove (oSum fun c => tcUnit (gens := Od.gens) (oN (a c)))
    (cornerSumDecomp (fun c => tcUnit (gens := Od.gens) (oN (a c))) sums _)

end Decomp

/-! ### The graded realization at the detector setups -/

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

/-- The pair setups of the detector ranges at the corners of the family. -/
abbrev detU (c : ι) := detectorPairSetup Od.R rows fin Q (hs c)

/-- **The letters of the sum of the corners of the detector setups.** -/
abbrev detD : Bool → TargetRanges (symDagger (tcDagger Od.Xs Od.gens) (oSum fun c => tcUnit (Us.o (a c)))) :=
  sumLetter hsep (tc_hasOrthSums sums) (detU Od rows fin Q Us a hs) id

/-- **The restricted remainders of the sum of the corners of the detector setups.** -/
abbrev detR : Finset Od.Γ × Bool → TargetRanges (symDagger (tcDagger Od.Xs Od.gens)
    (oSum fun c => tcUnit (Us.o (a c)))) :=
  sumRem hsep (tc_hasOrthSums sums) (detU Od rows fin Q Us a hs) id (tcChain Od)

include τ in
set_option maxHeartbeats 1600000 in
/-- **The graded realization at the sum of the corners of the detector setups** (Section 44 and Theorem 44.4): GRD
form at the actual graph of the letters `W` at the cutoff `ℓ`, with the alphabets of the pair setups of the detector
ranges at the corners (chain length at most `a' ≥ |Γ| + 4`, `alphabetCL_detector`; normal columns,
`normalColumns_corner`), the moved letters and remainders of the sum decomposed over the corners, and every map of
bounded length with a bounded expression in the listed generators `Gs` of the sum. -/
theorem exists_detGR {k : ℕ} (hk : Us.m ≤ k) (hm : 0 < Us.m) (hℓ : 4 ≤ ℓ) {a' : ℕ} (ha' : Fintype.card Od.Γ + 4 ≤ a')
    (Gs : ∀ X Y : Word (Bool ⊕ (Finset Od.Γ × Bool)),
      Set (real (gl (detR Od rows fin Q sums Us a hs hsep) (detD Od rows fin Q sums Us a hs hsep)) X ⟶
        real (gl (detR Od rows fin Q sums Us a hs hsep) (detD Od rows fin Q sums Us a hs hsep)) Y))
    {E₀ d₀ mg : ℕ}
    (hall : GenAll (DaggerKaroubi.monoidalDagger (symDagger (tcDagger Od.Xs Od.gens)
      (oSum fun c => tcUnit (Us.o (a c))))) (detR Od rows fin Q sums Us a hs hsep)
        (detD Od rows fin Q sums Us a hs hsep) Gs E₀ d₀)
    (hG : ∀ X Y, ∀ f ∈ Gs X Y, wleaves X + wleaves Y ≤ mg)
    (hd : oddD0 k ℓ a' mg ≤ d₀)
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
          (sumFac fac) (oddNS nI (Fintype.card Od.Γ) k ℓ a' p kr c) (oddW k ℓ a') (oddWo k ℓ) E₀
          (oddDmS k ℓ p kr),
        GR.brg = none ∧ (∀ x, Nonempty (GR.gc.ltr x).W.unit.ι) ∧ (∀ x l, Nonempty ((GR.gc.ltr x).W.letter l).ι) ∧
          (∀ r h, Nonempty (GR.gc.Rs.B r h).ι) ∧ (∀ z', Nonempty (GR.inp.A z').ι) ∧
          ∃ e : GR.inp.ι ≃ J, (∀ z', GR.inp.Z z' =
          flatSAt (o := fun c => Us.o (a c)) (oSum fun c => tcUnit (gens := Od.gens) (Us.o (a c))).hom
            (symRange_tcSum (sum_orth Od Us.o a hsep)) (cJ (e z'))
            (incl (Corner.dagger (d := naturalDagger Od.Xs) (o := Us.o (a (cJ (e z')))))
              ((oddSetting (g := W.toLetterData.graph Us ℓ) Od Us.m Us.o (fun i => (Us.simple i).proj) Us.orth
                Us.sum (W.toLetterData.cls Us) W.z W.z_proj (W.toLetterData.o_le Us) W.U).inCorner
                (a (cJ (e z'))) (Xz (e z')) (hXz (e z')))) ∧ (GR.inp.v z').length ≤ inStrLen k ℓ) ∧
          ∃ (T : ∀ c : ι, LoopGraph.SpanTree (W.toLetterData.graph Us ℓ) (W.toLetterData.cls Us (a c)))
            (G : ι → (Fin (W.toLetterData.graph Us ℓ).nv × (W.toLetterData.graph Us ℓ).Pos → ℤ) →
              Fin GR.gc.Φ.n → ℤ),
            (∀ c v, (T c).InL v → ∀ i, G c v i % (GR.gc.Φ.ord i : ℤ) = 0) ∧
            (∀ c v v' i, (G c (fun x => v x + v' x) i - (G c v i + G c v' i)) % (GR.gc.Φ.ord i : ℤ) = 0) ∧
            ∀ z', GR.inp.v z' = normStr GR.gc.Φ (G (cJ (e z')) ((T (cJ (e z'))).cnt
              (edgeStr (oddSetting (g := W.toLetterData.graph Us ℓ) Od Us.m Us.o (fun i => (Us.simple i).proj)
                Us.orth Us.sum (W.toLetterData.cls Us) W.z W.z_proj (W.toLetterData.o_le Us) W.U).lab
                  (Xz (e z'))))) := by
  have hℓ2 : 2 ≤ ℓ := by omega
  obtain ⟨hnv, -, hrel⟩ := W.bounds Us ℓ hm hk
  have hG' : ∀ X Y, ∀ f ∈ symMoveGens (oSum fun c => tcUnit (Us.o (a c))) (detR Od rows fin Q sums Us a hs hsep)
      (detD Od rows fin Q sums Us a hs hsep) Gs X Y, wleaves X + wleaves Y ≤ mg := by
    rintro X Y f ⟨g, hg, -⟩
    exact hG X Y g hg
  exact oddGradedRealizationSum Od (W.cutFacts Us ℓ τ hk hℓ2) (natural_hasOrthSums Od.Xs sums) Od.pair a
    (sum_orth Od Us.o a hsep)
    (fun c => (detU Od rows fin Q Us a hs c).letter id (corner_has_orth_sums (tc_hasOrthSums sums)))
    (fun c => (detU Od rows fin Q Us a hs c).remObjO id (corner_has_orth_sums (tc_hasOrthSums sums)) (tcChain Od))
    _ _ _ Gn (W.loopLetterFacts Us ℓ τ hk hℓ2) (W.checks Us ℓ τ hm hℓ) hnv hrel
    (fun c => (alphabetCL_detector Od (tcUnit (Us.o (a c))) rows fin Q (hs c)
      (corner_has_orth_sums (tc_hasOrthSums sums))).mono ha')
    (fun c => normalColumns_corner Od (tcUnit (Us.o (a c))) (detU Od rows fin Q Us a hs c) id
      (corner_has_orth_sums (tc_hasOrthSums sums)) (fun l => Od.letter_lact l))
    (card_cornerRemainders Od).le
    (sumLetterDecompN Od Us.o a hsep (tc_hasOrthSums sums) (detU Od rows fin Q Us a hs) id)
    (sumRemDecompN Od Us.o a hsep (tc_hasOrthSums sums) (detU Od rows fin Q Us a hs) id (tcChain Od))
    (genAll_symMove _ hall) hG' hd hJ cJ Xz hXz hXzl hU hC hkr hcc

end Call

/-! ### The family of chosen units -/

section Family

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C} {Ξ : Type} {Xs : Ξ → DetectorPassage d}
  {gens : Set (NaturalCat Xs)}

/-- **A simple unit of the natural category is a simple unit of `T_c`**: the unit of `T_c` is that of the natural
category, with the same endomorphisms. -/
theorem simpleUnit_tcUnit {u : 𝟙_ (NaturalCat Xs) ⟶ 𝟙_ (NaturalCat Xs)} (h : SimpleUnit (naturalDagger Xs) u) :
    SimpleUnit (tcDagger Xs gens) (tcUnit (gens := gens) u) where
  proj := ⟨ObjectProperty.hom_ext _ h.proj.idem, ObjectProperty.hom_ext _ h.proj.sa⟩
  ne_zero := fun h0 => h.ne_zero (congrArg (fun f : 𝟙_ (NaturalComponent Xs gens) ⟶ 𝟙_ _ => f.hom) h0)
  minimal f := by
    obtain ⟨c, hc⟩ := h.minimal f.hom
    exact ⟨c, ObjectProperty.hom_ext _ hc⟩

end Family

section Organizers

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}
  {Od : OddDetectorData d} {hL hR : ℕ} (W : OddW Od hL hR) (Us : UnitSplit (naturalDagger Od.Xs))
  (org : Fin Us.m → Fin Us.m)

/-- **The units of the organizers of the components are separated in `T_c`**: two distinct organizers are in
different components of the graph of nonzero cut letters and cut chains. -/
theorem cornerSep_organizers (hcomp : ∀ a b, (fullGraph W.toLetterData Us).Reachable a b → org a = org b) :
    CornerSep (fun c : {i // org i = i} => tcUnit (gens := Od.gens) (Us.o c.1)) :=
  cornerSep_tcUnit W Us (fun c : {i // org i = i} => c.1) fun c c' hne hr =>
    hne (Subtype.ext (c.2.symm.trans ((hcomp _ _ hr).trans c'.2)))

end Organizers

/-! ### The cut letters of the corner as input letters -/

section CutInputs

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}
  {Od : OddDetectorData d} {hL hR : ℕ} (W : OddW Od hL hR) (Us : UnitSplit (naturalDagger Od.Xs))
  (τ : (naturalDagger Od.Xs).toComplexDagger.RowState (𝟙_ (NaturalCat Od.Xs)))
  (org : Fin Us.m → Fin Us.m) (horg : ∀ a, (fullGraph W.toLetterData Us).Reachable a (org a))
  (hfix : ∀ a, org (org a) = org a)

/-- **The organizer of the component of a cut letter**: the chosen unit of its left end. -/
def cutOrg (t : Cut.CL (cutBr W.toLetterData Us τ org horg hfix)) : {i // org i = i} :=
  ⟨org (clEnds W.toLetterData Us τ org horg hfix t).1, hfix _⟩

/-- **The cut path of a nonzero cut letter fits at its organizer in the setting of the actual graph** (Section 44: the
nonzero occurrences match their labels). -/
theorem toksOf_fits_actual (hcomp : ∀ a b, (fullGraph W.toLetterData Us).Reachable a b → org a = org b) (ℓ : ℕ)
    (t : {t : Cut.CL (cutBr W.toLetterData Us τ org horg hfix) // NZc W.toLetterData Us τ org horg hfix t}) :
    (oddSetting (g := W.toLetterData.graph Us ℓ) Od Us.m Us.o (fun i => (Us.simple i).proj) Us.orth Us.sum
      (W.toLetterData.cls Us) W.z W.z_proj (W.toLetterData.o_le Us) W.U).FitsFrom
        (cutOrg W Us τ org horg hfix t.1).1 (cutOrg W Us τ org horg hfix t.1).1
        (toksOf W.toLetterData Us τ org horg hfix t.1) := by
  obtain ⟨h1, h2, -⟩ := toksOf_fits W.toLetterData Us τ org horg hfix hcomp t.1 t.2
  exact W.toLetterData.fits_of_join Us τ (W.toLetterData.rels Us ℓ) _ h1 h2

/-- The cut path of a cut letter has at most `2k + 1` occurrences when there are at most `k` simple units. -/
theorem toksOf_length_le {k : ℕ} (hk : Us.m ≤ k) (t : Cut.CL (cutBr W.toLetterData Us τ org horg hfix)) :
    (toksOf W.toLetterData Us τ org horg hfix t).length ≤ 2 * k + 1 :=
  (toksOf_length W.toLetterData Us τ org horg hfix t).trans (by omega)

end CutInputs

end SymPlGH.Decision.Compile.Bal.OddCol
