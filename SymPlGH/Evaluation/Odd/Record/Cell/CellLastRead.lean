module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellLastPairCentre
public import SymPlGH.Evaluation.Odd.Record.Cell.CellPairRead
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellJ.Notation

/-!
# The reading at the cell of the maps over the alphabet of the two vacuum lifts (Lemma 15.17 of the base change)

Lemma 15.17 (the realisation of a lift `X` at the first pair of slots of `K` is `X^1 := F_B(U X)`; `F_R(X_)` is the
direct sum over the position pairs `c` of the transported `X^c`; every structural map at the matching cut lifts to
the transported objects and bundles over one old slot), Section 15 (a supported actual map is the restriction of an
actual map to the ranges of actual orthogonal projections at its two ends), Lemma 15.16 (the anchored realizations).

* `ReadWords.extHom`: a map of words with projection letters transported to the base words, `J_u^* f J_w`; it takes
  composites to composites and adjoints to adjoints (`extHom_comp`, `extHom_adjoint`), and supported actual maps to
  actual maps (`extHom_actual`);
* `Realized.realize_comp`, `Realized.realize_adjoint`: the realization of the maps of words over a realized alphabet
  takes composites to composites and adjoints to adjoints;
* at an outer opening whose last two slots carry the cell `c₀ = (l₀, r₀)` (`cell_lastTwo`), over the realized alphabet
  of the two vacuum lifts of the cell, `cellLastRead`: **the reading at the cell** of a map of words over the alphabet,
  the reading at the last two slots (`Fine.pairRead`) of its realization transported to the base words
  (`cellLastBase`). With a unitary corner it takes composites of actual maps to products and adjoints to adjoints
  (`cellLastRead_comp`, `cellLastRead_adjoint`); an actual map reads, on the pairs of outer points, as a member
  between the openings of the palette words of the base words (`cellLastRead_mem`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

/-! ### The transport of a map of words with projection letters to the base words -/

namespace SymPlGH.Evaluation.Odd.Chains.ReadWords

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Structure SymPlGH.Decision.Spaces

variable {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K}
  {L₀ : Type} {read₀ : L₀ → BimCat F}
  {act₀ : ActualClass (dagger read₀ (BimCat.bimMonoidalDagger (F := F)))}
  {L : Type} {B : L → BimCat F} {β : L → Word L₀}

/-- **The transport of a map of words with projection letters to their base words**: `J_u^* f J_w` for the
isometries `J` of the words into their base words. -/
def extHom (j : ∀ a, B a ⟶ Words.real read₀ (β a)) {u w : Words (extRead act₀ B)} (f : u ⟶ w) :
    @Quiver.Hom (Words read₀) _ (baseWord (Sum.elim β ProjLetter.base) u)
      (baseWord (Sum.elim β ProjLetter.base) w) :=
  InducedCategory.homMk ((BimCat.bimMonoidalDagger (F := F)).adjoint (extJ j u) ≫ f.hom ≫ extJ j w)

variable {j : ∀ a, B a ⟶ Words.real read₀ (β a)}
  (hj : ∀ a, j a ≫ (BimCat.bimMonoidalDagger (F := F)).adjoint (j a) = 𝟙 _)

include hj in
/-- The transport takes composites to composites. -/
theorem extHom_comp {u v w : Words (extRead act₀ B)} (f : u ⟶ v) (g : v ⟶ w) :
    extHom j (f ≫ g) = extHom j f ≫ extHom j g := by
  apply InducedCategory.hom_ext
  change (BimCat.bimMonoidalDagger (F := F)).adjoint (extJ j u) ≫ (f.hom ≫ g.hom) ≫ extJ j w =
    ((BimCat.bimMonoidalDagger (F := F)).adjoint (extJ j u) ≫ f.hom ≫ extJ j v) ≫
      ((BimCat.bimMonoidalDagger (F := F)).adjoint (extJ j v) ≫ g.hom ≫ extJ j w)
  simp only [Category.assoc]
  rw [reassoc_of% (extJ_iso hj v)]

/-- The transport takes adjoints to adjoints. -/
theorem extHom_adjoint {u w : Words (extRead act₀ B)} (f : u ⟶ w) :
    (dagger read₀ (BimCat.bimMonoidalDagger (F := F))).adjoint (extHom j f) =
      extHom j ((dagger (extRead act₀ B) (BimCat.bimMonoidalDagger (F := F))).adjoint f) := by
  apply InducedCategory.hom_ext
  change (BimCat.bimMonoidalDagger (F := F)).adjoint
      ((BimCat.bimMonoidalDagger (F := F)).adjoint (extJ j u) ≫ f.hom ≫ extJ j w) =
    (BimCat.bimMonoidalDagger (F := F)).adjoint (extJ j w) ≫
      (BimCat.bimMonoidalDagger (F := F)).adjoint f.hom ≫ extJ j u
  rw [(BimCat.bimMonoidalDagger (F := F)).adjoint_comp, (BimCat.bimMonoidalDagger (F := F)).adjoint_comp,
    (BimCat.bimMonoidalDagger (F := F)).adjoint_adjoint, Category.assoc]

variable (hp : ∀ a, (InducedCategory.homMk ((BimCat.bimMonoidalDagger (F := F)).adjoint (j a) ≫ j a) :
    @Quiver.Hom (Words read₀) _ (β a) (β a)) ∈ act₀.actual)

/-- **The transport of a supported actual map is actual** (for Lemma 15.17): it is `P_u g P_w` for
an actual `g` and the actual
range projections `P` of the words. -/
theorem extHom_actual {u w : Words (extRead act₀ B)} (f : u ⟶ w) (hf : f ∈ (extAct B β j hj hp).actual) :
    extHom j f ∈ act₀.actual := by
  obtain ⟨g, hg, e⟩ := hf
  have hu := liftJ_proj act₀ (jSum_proj hp projJ_proj) u
  have hw := liftJ_proj act₀ (jSum_proj hp projJ_proj) w
  have h : extHom j f =
      InducedCategory.homMk ((BimCat.bimMonoidalDagger (F := F)).adjoint (extJ j u) ≫ extJ j u) ≫ g ≫
        InducedCategory.homMk ((BimCat.bimMonoidalDagger (F := F)).adjoint (extJ j w) ≫ extJ j w) := by
    apply InducedCategory.hom_ext
    change (BimCat.bimMonoidalDagger (F := F)).adjoint (extJ j u) ≫ f.hom ≫ extJ j w =
      ((BimCat.bimMonoidalDagger (F := F)).adjoint (extJ j u) ≫ extJ j u) ≫ g.hom ≫
        (BimCat.bimMonoidalDagger (F := F)).adjoint (extJ j w) ≫ extJ j w
    rw [e]
    simp only [Category.assoc]
  rw [h]
  exact act₀.comp_mem hu (act₀.comp_mem hg hw)

end SymPlGH.Evaluation.Odd.Chains.ReadWords

/-! ### The realization of maps of words over a realized alphabet -/

namespace SymPlGH.Evaluation.Odd.Detectors.Alpha.Realized

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains

variable {C : Type*} [Category C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C} {act : ActualClass d}
  {D : ChainData d act} {L : Type} (A : Realized D L)

/-- The realization takes composites to composites. -/
theorem realize_comp {U V W : FreeMonoidalCategory L} (g : aread A.obj U ⟶ aread A.obj V)
    (h : aread A.obj V ⟶ aread A.obj W) : A.realize (g ≫ h) = A.realize g ≫ A.realize h := by
  unfold realize
  simp only [Category.assoc]
  rw [reassoc_of% (A.rincl_iso V)]

/-- The realization takes adjoints to adjoints. -/
theorem realize_adjoint {U V : FreeMonoidalCategory L} (g : aread A.obj U ⟶ aread A.obj V) :
    d.adjoint (A.realize g) = A.realize (d.adjoint g) := by
  unfold realize
  rw [d.adjoint_comp, d.adjoint_comp, d.adjoint_adjoint, Category.assoc]

end SymPlGH.Evaluation.Odd.Detectors.Alpha.Realized

/-! ### The reading at the cell -/

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors
open scoped Kronecker

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (M : pair.ShoreMatrices C finite S.charts)
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ M.X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ M.X.palette.rightOrder}
  (xfer : FineToLocal D period M.X hl hr)
  (O : OuterOpening S.outer) {r : ℕ} {V : Matrix (Fin O.k) (Fin r) ℂ}
  (hV : CornerData O.res.refAlg V) (hp : V * Vᴴ ∈ O.res.refAlg)
  (pDL : CPass O.res V M.DL) (pAR : CPass O.res V M.AR) (pL1 : CPass O.res V M.L1)
  (pLv : CPass O.res V M.Lv) (pAL : CPass O.res V M.AL) (pR1 : CPass O.res V M.R1)
  (pRv : CPass O.res V M.Rv) (pDR : CPass O.res V M.DR) (positive : 0 < q)
  (conj : D.presentation.field.K →+* D.presentation.field.K)
  (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
  (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
    D.presentation.field.complexEmbedding root = balancedCopyScale n)
  (d : FineCodeData M.X S.charts.right S.charts.left)
  (l₀ : Fin (M.outerFamily.slotCount O.sort false))
  (hl₀ : M.outerFamily.slotAt O.sort false l₀ = Fin.castSucc (Fin.last O.n))
  (r₀ : Fin (M.outerFamily.slotCount O.sort true))
  (hr₀ : M.outerFamily.slotAt O.sort true r₀ = Fin.last (O.n + 1))
  (hw : M.w ∈ (FramedCyclicPresentation.localPalette D period).currentCodeMapBank
      (shores (.empty : Word (Letter (FramedCyclicPresentation.localPalette D period))))
      (shores (leftWord D period 1))
      (currents (.empty : Word (Letter (FramedCyclicPresentation.localPalette D period))))
      (currents (leftWord D period 1)) (SymPlGH.Record.Direct.emptyChart q) (wordPinChart (leftWord D period 1)))

include M l₀ hl₀ r₀ hr₀ in
/-- **The last two slots carry the cell**: the slot before the last has the sort `false` of `l₀`, the last slot the
sort `true` of `r₀`. -/
theorem cell_lastTwo : Fine.lastTwo O.sort = ![false, true] := by
  funext i
  fin_cases i
  · exact (Fine.lastTwo_zero O.sort).trans (cell_sortL M O l₀ hl₀)
  · exact (Fine.lastTwo_one O.sort).trans (cell_sortR M O r₀ hr₀)

open scoped Notation.ExtC RNatCell.Notation.Rng RNatCell.Notation.EDagC RNatCell.Notation.EActC RNatCell.Notation.LObj
  RNatCell.Notation.Alph RNatCell.Notation.BB_3 RNatCell.Notation.BD

/-- **The base word of a word over the alphabet of the cell**: the base word of its realization in the words in `W`
and `Wᵛ`. -/
abbrev cellLastBase (U : FreeMonoidalCategory (Bool ⊕ (Bool ⊕ Bool))) :=
  ReadWords.baseWord (Sum.elim (fun a => ((Rng) a).base) ReadWords.ProjLetter.base) ((ExtC).wordObj ((Alph).rword U))

/-- **The reading at the cell of a map of words over the alphabet of the two vacuum lifts** (Lemma 15.17 of the
base change: the realization at the last pair of slots): the reading at the last two slots of its realization in the
words in `W` and `Wᵛ`, transported to the base words. -/
noncomputable def cellLastRead {U W : Detectors.Alpha.AWords (LObj)} (g : U ⟶ W) :=
  Fine.pairRead O.res hV hp _ _ (BB) (ReadWords.extHom (fun a => ((Rng) a).j) ((Alph).realize g.hom))

set_option maxHeartbeats 500000 in
/-- **The reading at the cell takes composites of actual maps to products** (Lemma 15.17 of the base change), for a
unitary corner. -/
theorem cellLastRead_comp (h_vv : V * Vᴴ = 1) {U U' W : Detectors.Alpha.AWords (LObj)} {g : U ⟶ U'} {h : U' ⟶ W}
    (hg : g.hom ∈ (EActC).actual) (hh : h.hom ∈ (EActC).actual) :
    cellLastRead M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw (g ≫ h) =
      cellLastRead M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw h *
        cellLastRead M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw g := by
  have hne : Fine.lastTwo O.sort 0 ≠ Fine.lastTwo O.sort 1 := by
    rw [cell_lastTwo M O l₀ hl₀ r₀ hr₀]
    decide
  have e : (Alph).realize (g ≫ h).hom = (Alph).realize g.hom ≫ (Alph).realize h.hom :=
    Detectors.Alpha.Realized.realize_comp (Alph) g.hom h.hom
  unfold cellLastRead
  rw [e, ReadWords.extHom_comp (fun a => ((Rng) a).iso)]
  exact Fine.pairRead_comp (fun s => (O.full s).le) hne h_vv
    (ReadWords.extHom_actual (fun a => ((Rng) a).iso) (fun a => ((Rng) a).proj) _
      (Detectors.Alpha.DetectorFamily.realize_actual (A := Alph) hg))
    (ReadWords.extHom_actual (fun a => ((Rng) a).iso) (fun a => ((Rng) a).proj) _
      (Detectors.Alpha.DetectorFamily.realize_actual (A := Alph) hh))

set_option maxHeartbeats 300000 in
/-- **The reading at the cell takes the adjoint of an actual map to the adjoint**, for a unitary corner. -/
theorem cellLastRead_adjoint (h_vv : V * Vᴴ = 1) {U W : Detectors.Alpha.AWords (LObj)} {g : U ⟶ W}
    (hg : g.hom ∈ (EActC).actual) :
    cellLastRead M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw
        ((Detectors.Alpha.AWords.dagger (EDagC) (LObj)).adjoint g) =
      (cellLastRead M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw g)ᴴ := by
  have hne : Fine.lastTwo O.sort 0 ≠ Fine.lastTwo O.sort 1 := by
    rw [cell_lastTwo M O l₀ hl₀ r₀ hr₀]
    decide
  have e : (Alph).realize ((Detectors.Alpha.AWords.dagger (EDagC) (LObj)).adjoint g).hom =
      (EDagC).adjoint ((Alph).realize g.hom) :=
    (Detectors.Alpha.Realized.realize_adjoint (Alph) g.hom).symm
  unfold cellLastRead
  rw [e, ← ReadWords.extHom_adjoint]
  exact Fine.pairRead_adjoint (fun s => (O.full s).le) hne h_vv
    (ReadWords.extHom_actual (fun a => ((Rng) a).iso) (fun a => ((Rng) a).proj) _
      (Detectors.Alpha.DetectorFamily.realize_actual (A := Alph) hg))

/-- **An actual map reads at the cell as a member between the openings of the palette words** (Lemma 15.17 of the
base change and (d)), on the pairs of outer points: its bundle at the cell is placed on the openings of palette
words. -/
theorem cellLastRead_mem {U W : Detectors.Alpha.AWords (LObj)} {g : U ⟶ W} (hg : g.hom ∈ (EActC).actual) :
    (cellLastRead M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw
        g).submatrix ((pairTupEquivAt (cell_lastTwo M O l₀ hl₀ r₀ hr₀)).prodCongr (Equiv.refl _))
        ((pairTupEquivAt (cell_lastTwo M O l₀ hl₀ r₀ hr₀)).prodCongr (Equiv.refl _)) ∈
      (FramedCyclicPresentation.localPalette D period).currentCodeMapBank
        (shores (openedWord D period ((BD).palWord
          (cellLastBase M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw U))))
        (shores (openedWord D period ((BD).palWord
          (cellLastBase M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw W))))
        (currents (openedWord D period ((BD).palWord
          (cellLastBase M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw U))))
        (currents (openedWord D period ((BD).palWord
          (cellLastBase M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw W))))
        (openedChart S ((BD).palWord
            (cellLastBase M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw U))
          ((BD).palWordChart
            (cellLastBase M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw
              U)))
        (openedChart S ((BD).palWord
            (cellLastBase M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw W))
          ((BD).palWordChart
            (cellLastBase M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw
              W))) :=
  pairRead_opened M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots
    (cell_lastTwo M O l₀ hl₀ r₀ hr₀)
    (ReadWords.extHom_actual (fun a => ((Rng) a).iso) (fun a => ((Rng) a).proj) _
      (Detectors.Alpha.DetectorFamily.realize_actual (A := Alph) hg))

end SymPlGH.Evaluation.Odd.Record
