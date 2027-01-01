module

public import SymPlGH.Paper.Section15StepsStringPassagesProofAssembly
public import SymPlGH.Paper.Section15StepsOneSideDuals
public import SymPlGH.Paper.Section15StepsLiftsFinePasses39Host
public import SymPlGH.Paper.Section15StepsHostPaddedProduct
public import SymPlGH.Paper.Section15StepsHostPaddingBijection
public import SymPlGH.Paper.Section15StepsAssemblyConcreteRealisations
public import SymPlGH.Paper.Section15StepsLiftsUnique
public import SymPlGH.Paper.Section15StepsLiftsPassagesConcrete
public import SymPlGH.Paper.Section15StepsLiftsCrossRealisableSorts
public import SymPlGH.Paper.Section15StepsDoubled
public import SymPlGH.Paper.Section15StepsDoubledPlace
public import SymPlGH.Paper.Section15StepsDoubledLiftedChart

/-!
# Lemmas 15.38, 15.43, 15.46, 15.47 and 15.61, each as one statement

Each theorem states the clauses of the printed lemma in their printed order, at the matrices of the shores, and is
assembled from the declarations that prove the clauses one by one.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Fine SymPlGH.Paper.Section15Steps
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (M : pair.ShoreMatrices C finite S.charts)
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ M.X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ M.X.palette.rightOrder}
  (lxfer : LocalToFine D period M.X hl hr) (xfer : FineToLocal D period M.X hl hr)
  (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
    D.presentation.field.complexEmbedding root = balancedCopyScale n)
  (conj : D.presentation.field.K →+* D.presentation.field.K)
  (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
  (positive : 0 < q) (d : FineCodeData M.X S.charts.right S.charts.left)

/-! ### Lemma 15.38 -/

include lxfer xfer roots conj keep positive in
/-- **Lemma 15.38** ((7g) Strings), all clauses: for `k = N + 1` numbers and a number `r`, the passages `c_T` of the
fine classes of rows through the strings returning to the place, with clauses (i) to (iii), the junction at the place,
the seeds and the host; and the duals: every string returning to the place, and every product of such strings and of
their duals, is a wire that the fine classes of rows pass as Lemma 15.31 requires, with the product of the seeds and of
their conjugates as its transparent vector. -/
theorem lemma_15_38 (N : ℕ) (r : Fin (N + 1)) :
    -- (i) to (iii), the junction at the place, the seeds and the host
    Corner.stringPassages_statement M (N + 1) r d (Corner.transferPass M (N + 1) r) ∧
    -- the duals
    ∀ w : Corner.StringWord,
      SymPlGH.Paper.StepsDualYB.IsPassage (Corner.StringWord.wire M lxfer xfer roots conj keep positive d N r w).pass ∧
        (Corner.StringWord.wire M lxfer xfer roots conj keep positive d N r w).vec =
          Corner.StringWord.seed M lxfer xfer roots conj keep positive d N r w ∧
        Corner.StringWord.seed M lxfer xfer roots conj keep positive d N r w ≠ 0 ∧
        Transparent (Corner.StringWord.wire M lxfer xfer roots conj keep positive d N r w).pass
          (Corner.StringWord.seed M lxfer xfer roots conj keep positive d N r w) ∧
        (∀ x : fineWire d false → ℂ,
          successiveCarrierPassage (Corner.StringWord.wire M lxfer xfer roots conj keep positive d N r w).pass
            (SymPlGH.Paper.StepsDualYB.mate (Corner.StringWord.wire M lxfer xfer roots conj keep positive d N r w).pass) *ᵥ
              (fun t => x t.1 * (if t.2.1 = t.2.2 then 1 else 0)) =
            fun t => (if t.1.1 = t.1.2 then 1 else 0) * x t.2) :=
  ⟨Corner.stringPassages M xfer roots conj keep positive d N r,
    fun w => Corner.duals M lxfer xfer roots conj keep positive d N r w⟩

/-! ### Lemma 15.43 -/

include xfer roots conj keep positive in
/-- **Lemma 15.43** ((8b) The host, and the object on the other side of a leg), all clauses, at every place `c` of a
list of numbers of both kinds: (i) the product of the host and its two actions on the padded strings commute with the
passages of the fine classes; (ii) `ev ev^* = λ₀ > 0`, and `T⁺ ⊗_𝖤 T'⁺ ≅ (T T')⁺`; (iii) padding is a bijection from
the maps of strings that commute with the two actions of `𝒩` onto the maps of padded strings that commute with the two
actions of the host; (iv) every object of grade zero and every string of the wires has its lift, and the passage of a
lift through a string is unique. -/
theorem lemma_15_43 :
    -- (i)
    (∀ {N : ℕ} (sort : Fin (N + 1) → Bool) {pc : (shoreFamily M).Tup sort → ℂ} (hpc : IsPlace M sort pc),
      FineHost M d sort pc (fun T => Corner.bothSidesPasses M xfer roots conj keep positive d sort hpc (padded T))) ∧
    -- (ii)
    (∀ {N : ℕ} {sort : Fin N → Bool} {pc : CodeFamily.Tup (shoreFamily M) sort → ℂ} (hpc : IsPlace M sort pc)
      (T T' : List Bool),
      ∃ lam : ℝ, 0 < lam ∧
        legCap (shoreKindCharts M) sort pc * (legCap (shoreKindCharts M) sort pc)ᴴ = (lam : ℂ) • 1 ∧
        junctionConcat M sort pc T T' * (junctionConcat M sort pc T T')ᴴ =
          (lam : ℂ) • returning (shoreKindCharts M) sort pc (padded (T ++ T')) ∧
        junctionConcat M sort pc T T' * hostDiff M sort pc T T' = 0 ∧
        ∀ v : (CodeFamily.Tup (shoreFamily M) sort × strType q (padded T)) ×
            (CodeFamily.Tup (shoreFamily M) sort × strType q (padded T')) → ℂ,
          ((junctionConcat M sort pc T T')ᴴ * junctionConcat M sort pc T T') *ᵥ v = (lam : ℂ) • v ↔
            ((returning (shoreKindCharts M) sort pc (padded T) ⊗ₖ
                returning (shoreKindCharts M) sort pc (padded T')) *ᵥ v = v ∧
              (hostDiff M sort pc T T')ᴴ *ᵥ v = 0)) ∧
    -- (iii)
    (∀ {N : ℕ} {sort : Fin N → Bool} {pc : CodeFamily.Tup (shoreFamily M) sort → ℂ} (hpc : IsPlace M sort pc)
      (T₁ T₂ : List Bool),
      Function.Bijective (fun f : {f : Matrix (CodeFamily.Tup (shoreFamily M) sort × strType q T₂)
          (CodeFamily.Tup (shoreFamily M) sort × strType q T₁) ℂ // NBimodMap M sort T₁ T₂ f} =>
        (⟨padMap (shoreKindCharts M) sort pc f.1, padMap_hostBimod M sort pc hpc f.2⟩ :
          {F : Matrix (CodeFamily.Tup (shoreFamily M) sort × strType q (padded T₂))
            (CodeFamily.Tup (shoreFamily M) sort × strType q (padded T₁)) ℂ // HostBimodMap M sort pc T₁ T₂ F}))) ∧
    -- (iv), the lifts
    (∀ {N : ℕ} {sort : Fin (N + 1) → Bool} {pc : (shoreFamily M).Tup sort → ℂ} (hpc : IsPlace M sort pc),
      (∀ X : GradeZeroRange M d sort pc (fun T => Corner.bothSidesFP M xfer roots conj keep positive d sort hpc (padded T)),
        Nonempty (Lifted X)) ∧
      ∀ L : List FineLetter, Nonempty (LiftedString (M := M) (d := d) (sort := sort) (pc := pc)
        (FP := fun T => Corner.bothSidesFP M xfer roots conj keep positive d sort hpc (padded T)) L)) ∧
    -- (iv), the passage of a lift through a string is unique
    (∀ {N : ℕ} {sort : Fin N → Bool} {lnum rnum : Fin N} (hlnum : sort lnum = false) (hrnum : sort rnum = true)
      {a : (outerCodeFamily _ _ M.hL M.hR).X (sort lnum)} {b : (outerCodeFamily _ _ M.hL M.hR).X (sort rnum)}
      (ha : HEq a S.charts.left.referenceClass) (hb : HEq b S.charts.right.referenceClass) {Xo : Type} [Fintype Xo]
      [DecidableEq Xo]
      {cX : ∀ T : List Bool, Matrix ((CodeFamily.Tup (outerCodeFamily _ _ M.hL M.hR) sort × strType q (padded T)) × Xo)
        (Xo × (CodeFamily.Tup (outerCodeFamily _ _ M.hL M.hR) sort × strType q (padded T))) ℂ}
      (Y : PlaceLift (M := M) (sort := sort) (pc := place (outerCodeFamily _ _ M.hL M.hR) sort lnum rnum a b) Xo cX),
      liftPassage_statement Y.Λ) :=
  ⟨fun sort _ hpc => Corner.finePasses39_host M xfer roots conj keep positive d
      (Corner.bothSides_capConcat_rows M xfer roots conj keep positive)
      (Corner.bothSides_capConcat_cols M xfer roots conj keep positive) sort hpc,
    Corner.padProduct M,
    Corner.paddingBijective M,
    fun hpc => Corner.bothSides_lifts_exist M xfer roots conj keep positive d
      (Corner.bothSides_capConcat_rows M xfer roots conj keep positive)
      (Corner.bothSides_capConcat_cols M xfer roots conj keep positive) hpc,
    liftPassage_statement_shore M⟩

/-! ### Lemma 15.46 -/

include lxfer xfer roots conj keep positive in
/-- **Lemma 15.46** ((10b) Realisations), all clauses, at every place `c` of a list of numbers of both kinds: the
readouts of the strings with their scales; for the lift of every object of grade zero, the realisation is that of its
string read through the inclusion, a realisation of the lifted unit that carries every lifted vector of the unit to a
positive multiple of the realised unit `𝗎_c`; the lifts of grade zero pass the realised units unchanged; and the
realisations are realisable, with the passages of the lift of every string and of every object of grade zero, read
through its realisation, realisable. -/
theorem lemma_15_46 {N : ℕ} {sort : Fin (N + 1) → Bool} {pc : (shoreFamily M).Tup sort → ℂ} (hpc : IsPlace M sort pc) :
    -- the realisations, their units and the passing of the realised units
    (StringReadout (Corner.bothSidesFP M xfer roots conj keep positive d sort hpc)
        (placeReadout M d sort pc (Corner.bothSidesFP M xfer roots conj keep positive d sort hpc)) (placeScale pair) ∧
      (∀ {X : GradeZeroRange M d sort pc (fun T => Corner.bothSidesFP M xfer roots conj keep positive d sort hpc (padded T))}
        (Y : Lifted X) (Yw : LiftedString (M := M) (d := d) (sort := sort) (pc := pc)
          (FP := fun T => Corner.bothSidesFP M xfer roots conj keep positive d sort hpc (padded T)) X.word)
        (il : Matrix Yw.Λ.L Y.Λ.L ℂ), IsLiftOf Y Yw X.incl il →
        realOf (placeReadout M d sort pc (Corner.bothSidesFP M xfer roots conj keep positive d sort hpc)) Y =
            realOfString (placeReadout M d sort pc (Corner.bothSidesFP M xfer roots conj keep positive d sort hpc)) Yw *
              il ∧
          IsUnitRealisation Y (X.inclᴴ *ᵥ fun _ => 1) (wordLen X.word)
            (realOf (placeReadout M d sort pc (Corner.bothSidesFP M xfer roots conj keep positive d sort hpc)) Y)
            (placeScale pair X.word) ∧
          ((((X.incl * X.inclᴴ) *ᵥ fun _ => 1) = fun _ => 1) →
            ∀ u : Matrix Y.Λ.L ((shoreFamily M).Tup sort) ℂ, IsLiftedVector Y (X.inclᴴ *ᵥ fun _ => 1) u →
              ∃ c : ℝ, 0 < c ∧
                realOf (placeReadout M d sort pc (Corner.bothSidesFP M xfer roots conj keep positive d sort hpc)) Y * u =
                  (c : ℂ) • realUnitPow M sort pc (wordLen X.word))) ∧
      realUnit_passed_statement M xfer roots conj keep positive d sort pc) ∧
    -- the realisations are realisable
    (StringReadout (Corner.bothSidesFP M xfer roots conj keep positive d sort hpc)
        (placeReadout M d sort pc (Corner.bothSidesFP M xfer roots conj keep positive d sort hpc)) (placeScale pair) ∧
      (∀ L : List FineLetter,
        ((((shoreKindCharts M).listChart sort).tensor ((shoreKindCharts M).legString [false])).tensor
            ((stringWC M (d := d) L).tensor
              (((shoreKindCharts M).listChart sort).tensor ((shoreKindCharts M).legString [true])))).Realisable
          (((shoreKindCharts M).listChart sort).tensor ((shoreKindCharts M).legString (realPow (wordLen L))))
          (placeReadout M d sort pc (Corner.bothSidesFP M xfer roots conj keep positive d sort hpc) L)) ∧
      (∀ (L : List FineLetter) (Yw : LiftedString (M := M) (d := d) (sort := sort) (pc := pc)
          (FP := fun T => Corner.bothSidesFP M xfer roots conj keep positive d sort hpc (padded T)) L),
        PassagesRealised Yw (wordLen L)
          (realOfString (placeReadout M d sort pc (Corner.bothSidesFP M xfer roots conj keep positive d sort hpc)) Yw)
          (placeScale pair L)) ∧
      ∀ (X : GradeZeroRange M d sort pc (fun T => Corner.bothSidesFP M xfer roots conj keep positive d sort hpc (padded T)))
        (Y : Lifted X), PassagesRealised Y (wordLen X.word)
          (realOf (placeReadout M d sort pc (Corner.bothSidesFP M xfer roots conj keep positive d sort hpc)) Y)
          (placeScale pair X.word)) :=
  ⟨Corner.bothSides_realisations M lxfer xfer roots conj keep positive d hpc,
    Corner.bothSides_realisations_realisable_sort M xfer roots conj keep positive d hpc⟩

/-! ### Lemma 15.47 -/

include lxfer xfer roots conj keep positive in
/-- **Lemma 15.47** ((10c) The passage of one lift through another), both sentences, at places `c`, `c'` of a list of
numbers of both kinds: for objects of grade zero lifted at `c` and at `c'`, the compression `c_{X,Y}` is a realisable
unitary that commutes with the two actions and carries both lifted units across; and for the lift `P` of a single
wire, the same formula gives a unitary `u_{Y,P}` that respects the lifted product and the lifted unit of `P`. -/
theorem lemma_15_47 {N : ℕ} {sort : Fin (N + 1) → Bool} {pc pc' : (shoreFamily M).Tup sort → ℂ}
    (hpc : IsPlace M sort pc) (hpc' : IsPlace M sort pc') :
    -- the first sentence
    (∀ {X : GradeZeroRange M d sort pc (fun T => Corner.bothSidesFP M xfer roots conj keep positive d sort hpc (padded T))}
      {X' : GradeZeroRange M d sort pc' (fun T => Corner.bothSidesFP M xfer roots conj keep positive d sort hpc' (padded T))}
      (Y₁ : Lifted X) (Y₂ : Lifted X'),
      (IsUnitRealisation Y₂ (X'.inclᴴ *ᵥ fun _ => 1) (wordLen X'.word)
          (realOf (placeReadout M d sort pc' (Corner.bothSidesFP M xfer roots conj keep positive d sort hpc')) Y₂)
          (placeScale pair X'.word) ∧
        liftCross_statement Y₁ Y₂ (wordLen X'.word)
          (realOf (placeReadout M d sort pc' (Corner.bothSidesFP M xfer roots conj keep positive d sort hpc')) Y₂)
          (placeScale pair X'.word)) ∧
      (shoreKindCharts M).Realisable sort (realPow (wordLen X.word) ++ realPow (wordLen X'.word))
        (realPow (wordLen X'.word) ++ realPow (wordLen X.word))
        (liftCrossRealised Y₁ Y₂ (wordLen X'.word)
          (realOf (placeReadout M d sort pc' (Corner.bothSidesFP M xfer roots conj keep positive d sort hpc')) Y₂)
          (placeScale pair X'.word) (wordLen X.word)
          (realOf (placeReadout M d sort pc (Corner.bothSidesFP M xfer roots conj keep positive d sort hpc)) Y₁)
          (placeScale pair X.word))) ∧
    -- the second sentence
    (∀ {X' : GradeZeroRange M d sort pc' (fun T => Corner.bothSidesFP M xfer roots conj keep positive d sort hpc' (padded T))}
      (Y : Lifted X') (b : Bool)
      (Pw : LiftedString (M := M) (d := d) (sort := sort) (pc := pc)
        (FP := fun T => Corner.bothSidesFP M xfer roots conj keep positive d sort hpc (padded T)) [(b, false)])
      (P2 : LiftedString (M := M) (d := d) (sort := sort) (pc := pc)
        (FP := fun T => Corner.bothSidesFP M xfer roots conj keep positive d sort hpc (padded T))
        [(b, false), (b, false)])
      (U : Matrix (Pw.Λ.L × Pw.Λ.L) P2.Λ.L ℂ) (μl : Matrix Pw.Λ.L P2.Λ.L ℂ)
      (ul : Matrix Pw.Λ.L ((shoreFamily M).Tup sort) ℂ) (lam : ℂ) (ν : ℝ),
      liftCross_single_statement Y b Pw P2 U μl ul
        (realOfString
          (stringJ M d sort pc (fun T => Corner.bothSidesFP M xfer roots conj keep positive d sort hpc (padded T)) lam)
          Pw) ν) :=
  ⟨fun Y₁ Y₂ => Corner.bothSides_liftCross_full M lxfer xfer roots conj keep positive d hpc hpc' Y₁ Y₂,
    fun Y b Pw P2 U μl ul lam ν =>
      Corner.bothSides_liftCross_single M lxfer xfer roots conj keep positive d hpc hpc' Y b Pw P2 U μl ul lam ν⟩

/-! ### Lemma 15.61 -/

include lxfer xfer roots conj keep positive in
/-- **Lemma 15.61** (Step 1: the doubled wire at a place, in terms of the fine classes), all clauses: the chart `χ` is a
unitary from `F_R ⊗ F_L` onto the algebra `𝖢` that carries the product `m` to `f^{-1/2}` times the product of
matrices; with the numbering of the coarse classes adjoined, the doubled wire at every place is `p_c 𝒩 ⊗ 𝖢`, and
`(Vᵛ V)^c = p_c 𝒩 ⊗ 𝖢̄`; and the chart, read as a map from the part at `c` of the product of the lifts of `F_R` and
`F_L`, is a realisable unitary that commutes with the two actions and with the passages of the lifts of grade zero. -/
theorem lemma_15_61 :
    -- the chart `χ`
    (∀ {q' : ℕ} {P' : Presentation q' q'} {R' : ResiduePalette P'} (pair' : OddSupportPair R')
      (X : DoubleHadamardCharts P' pair'.rightSupport pair'.leftSupport) (had : (core P').IsHadamard),
      (∀ i x z, fineLeftOuter X.right X.left i x z = if x = z ∧ (X.left.column x).1 = i then 1 else 0) ∧
      (∀ j x z, fineRightOuter X.right X.left j x z = ((q' : ℕ) : ℂ)⁻¹ *
        ∑ j' ∈ Finset.univ.filter (fun j' => (X.right.column j').1 = j), core P' x j' * star (core P' z j')) ∧
      (∀ c, fineClassPair X.right X.left c = fineLeftOuter X.right X.left c.1 * fineRightOuter X.right X.left c.2) ∧
      (∀ c, (fineClassPair X.right X.left c)ᴴ = fineClassPair X.right X.left c) ∧
      (∀ c c', fineClassPair X.right X.left c * fineClassPair X.right X.left c' =
        if c = c' then fineClassPair X.right X.left c else 0) ∧
      ∑ c, fineClassPair X.right X.left c = 1 ∧
      (∀ Y, Y ∈ doubledAlgebra X.right X.left ↔
        ∑ c, fineClassPair X.right X.left c * Y * fineClassPair X.right X.left c = Y) ∧
      (∀ ψ φ, doubledChart X.right X.left (Matrix.of fun u (_ : Unit) => if u = (ψ, φ) then 1 else 0) =
        ((Real.sqrt (fnum pair'.rightSupport pair'.leftSupport) : ℝ) : ℂ) •
          (fineColumnCorner X.left ψ * fineRowCorner X.right φ)) ∧
      (∀ w v, ((doubledChart X.right X.left w)ᴴ * doubledChart X.right X.left v).trace = (wᴴ * v) () ()) ∧
      (∀ Y, Y ∈ doubledAlgebra X.right X.left ↔ ∃ w, doubledChart X.right X.left w = Y) ∧
      (∀ w v, doubledChart X.right X.left (doubledProd X.right X.left w v) =
        (((Real.sqrt (fnum pair'.rightSupport pair'.leftSupport))⁻¹ : ℝ) : ℂ) •
          (doubledChart X.right X.left w * doubledChart X.right X.left v)) ∧
      (∀ u v w, doubledProd X.right X.left (doubledProd X.right X.left u v) w =
        doubledProd X.right X.left u (doubledProd X.right X.left v w)) ∧
      (∀ v, doubledProd X.right X.left doubledUnit v = v ∧ doubledProd X.right X.left v doubledUnit = v) ∧
      doubledChart X.right X.left doubledUnit =
        ((Real.sqrt (fnum pair'.rightSupport pair'.leftSupport) : ℝ) : ℂ) • (1 : Matrix (Fin q') (Fin q') ℂ) ∧
      ((doubledUnit (S := pair'.rightSupport) (T := pair'.leftSupport))ᴴ *
        doubledUnit (S := pair'.rightSupport) (T := pair'.leftSupport)) () () =
        (pair'.rightSupport.card : ℂ) * pair'.leftSupport.card ∧
      0 < fnum pair'.rightSupport pair'.leftSupport ∧
      (∀ (Xf : SupportFinePalette (core P') pair'.rightSupport pair'.leftSupport)
        (d' : Fine.FineCodeData Xf X.right X.left), finePass d' false true = fineTwist X.right X.left)) ∧
    -- the doubled wire at a place, with the numbering adjoined
    (∀ {n : ℕ} (sort : Fin (n + 2) → Bool) {k : ℕ}
      (R : (outerCodeFamily _ _ M.hL M.hR).SlotResolution sort k) (lnum rnum : Fin (n + 2))
      (hlnum : sort lnum = false) (hrnum : sort rnum = true) (a : (outerCodeFamily _ _ M.hL M.hR).X (sort lnum))
      (b : (outerCodeFamily _ _ M.hL M.hR).X (sort rnum)) (ha : HEq a S.charts.left.referenceClass)
      (hb : HEq b S.charts.right.referenceClass),
      (R.ιᴴ ⊗ₖ (1 : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ)) *
          returnProj (outerCodeFamily _ _ M.hL M.hR) sort (M.L1.tensor M.Lv) (place _ sort lnum rnum a b) *
          (R.ι ⊗ₖ (1 : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ)) =
        (R.ιᴴ * listLeft (outerCodeFamily _ _ M.hL M.hR) sort (place _ sort lnum rnum a b) * R.ι) ⊗ₖ
          classPairSuper S.charts ∧
      (R.ιᴴ ⊗ₖ (1 : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ)) *
          returnProj (outerCodeFamily _ _ M.hL M.hR) sort (M.Lv.tensor M.L1) (place _ sort lnum rnum a b) *
          (R.ι ⊗ₖ (1 : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ)) =
        (R.ιᴴ * listLeft (outerCodeFamily _ _ M.hL M.hR) sort (place _ sort lnum rnum a b) * R.ι) ⊗ₖ
          classPairSuperBar S.charts) ∧
    -- the chart from the lifts
    (∀ {N : ℕ} {sort : Fin (N + 1) → Bool} {pc pc' : (shoreFamily M).Tup sort → ℂ} (hpc : IsPlace M sort pc)
      (hpc' : IsPlace M sort pc')
      (PR : LiftedString (M := M) (d := d) (sort := sort) (pc := pc)
        (FP := fun T => Corner.bothSidesFP M xfer roots conj keep positive d sort hpc (padded T)) [(true, false)])
      (PL : LiftedString (M := M) (d := d) (sort := sort) (pc := pc)
        (FP := fun T => Corner.bothSidesFP M xfer roots conj keep positive d sort hpc (padded T)) [(false, false)])
      (Z : LiftedString (M := M) (d := d) (sort := sort) (pc := pc)
        (FP := fun T => Corner.bothSidesFP M xfer roots conj keep positive d sort hpc (padded T)) chartWord)
      (U : Matrix (PR.Λ.L × PL.Λ.L) Z.Λ.L ℂ)
      (hU : IsProductLift PR PL Z (stringJuxt d [(true, false)] [(false, false)]) U),
      ∃ W : Matrix Z.Λ.L ((shoreFamily M).Tup sort × stringWire d chartWord) ℂ,
        (Wᴴ * W = listLeft (shoreFamily M) sort pc ⊗ₖ (1 : Matrix (stringWire d chartWord) _ ℂ) ∧
          W * Wᴴ = Z.Λ.bim.l pc ∧
          (∀ η, W * (listLeft (shoreFamily M) sort η ⊗ₖ (1 : Matrix (stringWire d chartWord) _ ℂ)) =
            Z.Λ.bim.l η * W) ∧
          (∀ η, Z.Λ.bim.r η * W = W * adjRight (shoreFamily M) sort (wordCarrier M d chartWord) η) ∧
          ∀ T : List Bool,
            Z.R T * (balanceWith sort Z.Λ.bim.r (adjLeft (Y := strType q T) (shoreFamily M) sort) *
                ((W * Matrix.of fun (p : (shoreFamily M).Tup sort × stringWire d chartWord) (x : stringWire d chartWord) =>
                  pc p.1 * if p.2 = x then (1 : ℂ) else 0) ⊗ₖ
                  (1 : Matrix ((shoreFamily M).Tup sort × strType q T) ((shoreFamily M).Tup sort × strType q T) ℂ))) *
              ((1 : Matrix (stringWire d chartWord) (stringWire d chartWord) ℂ) ⊗ₖ
                returning (shoreKindCharts M) sort pc T) =
            balanceWith sort (adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier T)) Z.Λ.bim.l *
                ((1 : Matrix ((shoreFamily M).Tup sort × strType q T) ((shoreFamily M).Tup sort × strType q T) ℂ) ⊗ₖ
                  (W * Matrix.of fun (p : (shoreFamily M).Tup sort × stringWire d chartWord)
                    (x : stringWire d chartWord) => pc p.1 * if p.2 = x then (1 : ℂ) else 0)) *
              SymPlGH.Paper.Section15Steps.stringPass d
                (finePassOf (Corner.bothSidesFP M xfer roots conj keep positive d sort hpc T)) chartWord *
              ((1 : Matrix (stringWire d chartWord) (stringWire d chartWord) ℂ) ⊗ₖ
                returning (shoreKindCharts M) sort pc T)) ∧
        (Corner.liftedChart M d W U)ᴴ * Corner.liftedChart M d W U =
          (PR.Λ.bim.l pc ⊗ₖ (1 : Matrix PL.Λ.L PL.Λ.L ℂ)) * balanceWith sort PR.Λ.bim.r PL.Λ.bim.l ∧
        Corner.liftedChart M d W U * (Corner.liftedChart M d W U)ᴴ = returning (shoreKindCharts M) sort pc [true, false] ∧
        (∀ η, Corner.liftedChart M d W U * (PR.Λ.bim.l η ⊗ₖ (1 : Matrix PL.Λ.L PL.Λ.L ℂ)) =
            adjLeft (shoreFamily M) sort η * Corner.liftedChart M d W U ∧
          Corner.liftedChart M d W U * ((1 : Matrix PR.Λ.L PR.Λ.L ℂ) ⊗ₖ PL.Λ.bim.r η) =
            adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier [true, false]) η * Corner.liftedChart M d W U) ∧
        (shoreKindCharts M).Realisable sort (realPow (wordLen chartWord)) [true, false]
          (((placeScale pair chartWord : ℝ) : ℂ)⁻¹ • (Corner.liftedChart M d W U * U *
            (realOfString (placeReadout M d sort pc (Corner.bothSidesFP M xfer roots conj keep positive d sort hpc)) Z)ᴴ)) ∧
        ∀ (X' : GradeZeroRange M d sort pc' (fun T => Corner.bothSidesFP M xfer roots conj keep positive d sort hpc' (padded T)))
          (Y' : Lifted X'),
          Y'.R [true, false] * ((1 : Matrix Y'.Λ.L Y'.Λ.L ℂ) ⊗ₖ Corner.liftedChart M d W U) =
            (Corner.liftedChart M d W U ⊗ₖ (1 : Matrix Y'.Λ.L Y'.Λ.L ℂ)) *
              ((U ⊗ₖ (1 : Matrix Y'.Λ.L Y'.Λ.L ℂ)) *
                liftCross Y' Z (wordLen chartWord)
                  (realOfString (placeReadout M d sort pc (Corner.bothSidesFP M xfer roots conj keep positive d sort hpc)) Z)
                  (placeScale pair chartWord) *
                ((1 : Matrix Y'.Λ.L Y'.Λ.L ℂ) ⊗ₖ Uᴴ))) :=
  ⟨doubledWire_chart, doubledWire_at_place_numbering M,
    Corner.bothSides_liftedChart M lxfer xfer roots conj keep positive d⟩

end SymPlGH.Paper.Section15Steps
