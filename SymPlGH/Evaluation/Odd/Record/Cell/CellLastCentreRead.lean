module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellLastRead
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The centre of the twisted vacuum on the corner of the cell, read at the cell (Lemma 15.17)

Lemma 15.17 (F_R(X_) is the direct sum over the position pairs c of the transported X^c),
Lemma 15.16 (a unique unitary `K`-bimodule map `C : P Q -> Q P` with `e`-corner `e F(tau)`),
Lemma 15.17 (the projection onto the crossed-central part, made of the separability tensor,
the two actions and the passage), Lemma 15.16 (the vacua with the products `s^(1/2) m` and the units
`η / s^(1/2)`).

The joint crossing of two probes is actual on the corner of the position `e` of the cell only, so the projection onto
the centre of the twisted vacuum at the cell is read on that corner:

* `CornerActual act e f`: a map whose cut by the left action of a projection `e` of the unit is actual. It contains the
  actual maps and is closed under composition, whiskering (on the left by objects commuting with `e`), adjoints and the
  scalars closing the class (`CornerActual.of_actual`, `comp`, `whiskerRight`, `whiskerLeft`, `adjoint`, `smul`); the
  separability projection formed with a crossing is actual on the corner when its inputs are (`CornerActual.sepMorW`);
  the cut of an idempotent by an idempotent of the unit is idempotent (`CornerActual.lact_comp_idem`);
* `sepMorW_eq_smul`: the separability projection of multiples of a product and a unit (from `sepMorW_smul_smul`);
  `tensorHom_eq_smul`: the tensor product of multiples of two maps; `RangeClosure.scale_cube`: for a split algebra
  (the product `k m`, the unit `k' η`) the scale `k' k̄ k k` of its separability projection is the inverse of the scale
  of the closure;
* `Alpha.aWordsAct act`: the maps of the words over an alphabet whose underlying map is actual;
  `Alpha.ALetters.word_actual`: the cabled passage through a word of actual passages through the letters is actual;
* `Alpha.liftVacua_centre_cornerActual`: for the two vacua of lifts twisted by a crossing of the probes with actual
  corner, the projection onto the centre of the twisted host is actual on the corner up to the product of the inverse
  scales of the two vacua (the products of the vacua are `c^(-1/2) m`, their units `c^(1/2) η`);
* at the cell: `cellLastCentreE`, the projection onto the centre cut by the position `e = z^L_{l₀} z^R_{r₀}` of the
  cell, actual (`cellLastCentreE_actual`) and idempotent (`cellLastCentreE_idem`); `cellLastCentreRead`, its reading at
  the cell, idempotent for a unitary corner (`cellLastCentreRead_idem`) and a member between the openings of the palette
  words (`cellLastCentreRead_mem`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

/-! ### Maps actual on the corner of a projection of the unit -/

namespace SymPlGH.Evaluation.Odd.Chains

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Structure SymPlGH.Decision.Spaces.Pair

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}

/-- **A map actual on the corner of a projection `e` of the unit** (Lemma 15.16: the joint crossing has the actual
`e`-corner): its cut by the left action of `e` is actual. -/
def CornerActual (act : ActualClass d) (e : 𝟙_ C ⟶ 𝟙_ C) {X Y : C} (f : X ⟶ Y) : Prop :=
  lact e X ≫ f ∈ act.actual

namespace CornerActual

variable {act : ActualClass d} {e : 𝟙_ C ⟶ 𝟙_ C}

/-- The left action of an actual projection of the unit is actual. -/
theorem lact_mem (he : e ∈ act.actual) (X : C) : lact e X ∈ act.actual := by
  unfold lact
  exact act.comp_mem (ChainData.leftUnitor_inv_actual (act := act) X)
    (act.comp_mem (act.whiskerRight_mem X he) (act.leftUnitor_mem X))

/-- An actual map is actual on the corner. -/
theorem of_actual (he : e ∈ act.actual) {X Y : C} {f : X ⟶ Y} (hf : f ∈ act.actual) : CornerActual act e f :=
  act.comp_mem (lact_mem he X) hf

/-- **Maps actual on the corner of an idempotent compose.** -/
theorem comp (hidem : e ≫ e = e) {X Y Z : C} {f : X ⟶ Y} {g : Y ⟶ Z} (hf : CornerActual act e f)
    (hg : CornerActual act e g) : CornerActual act e (f ≫ g) := by
  have h : (lact e X ≫ f) ≫ (lact e Y ≫ g) = lact e X ≫ f ≫ g := by
    rw [Category.assoc, ← Category.assoc f, ← lact_natural e f, Category.assoc, ← Category.assoc (lact e X),
      CornerCross.lact_idem e hidem]
  unfold CornerActual
  rw [← h]
  exact act.comp_mem hf hg

/-- A map actual on the corner, whiskered on the right, is actual on the corner. -/
theorem whiskerRight {X Y : C} {f : X ⟶ Y} (hf : CornerActual act e f) (Z : C) : CornerActual act e (f ▷ Z) := by
  unfold CornerActual at hf ⊢
  rw [lact_tensor, ← comp_whiskerRight]
  exact act.whiskerRight_mem Z hf

/-- A map actual on the corner, whiskered on the left by an object commuting with `e`, is actual on the corner. -/
theorem whiskerLeft {Z : C} (hZ : lact e Z = ract e Z) {X Y : C} {f : X ⟶ Y} (hf : CornerActual act e f) :
    CornerActual act e (Z ◁ f) := by
  unfold CornerActual at hf ⊢
  rw [← CornerCross.whiskerLeft_lact_of_comm e hZ X, ← MonoidalCategory.whiskerLeft_comp]
  exact act.whiskerLeft_mem Z hf

/-- The adjoint of a map actual on the corner of a self-adjoint projection is actual on the corner. -/
theorem adjoint (hsa : d.adjoint e = e) {X Y : C} {f : X ⟶ Y} (hf : CornerActual act e f) :
    CornerActual act e (d.adjoint f) := by
  unfold CornerActual at hf ⊢
  have h : lact e Y ≫ d.adjoint f = d.adjoint (lact e X ≫ f) := by
    rw [d.adjoint_comp, CornerCross.adjoint_lact e hsa, lact_natural]
  rw [h]
  exact act.adjoint_mem hf

/-- A map actual on the corner, multiplied by a scalar closing the class, is actual on the corner. -/
theorem smul {c : ℂ} (hc : ∀ {X Y : C} {g : X ⟶ Y}, g ∈ act.actual → c • g ∈ act.actual) {X Y : C} {f : X ⟶ Y}
    (hf : CornerActual act e f) : CornerActual act e (c • f) := by
  unfold CornerActual at hf ⊢
  rw [Linear.comp_smul]
  exact hc hf

/-- **The separability projection formed with a crossing is actual on the corner** (Lemma 15.17), when the product, the
unit and the crossing are and the object commutes with `e`. -/
theorem sepMorW (he : e ∈ act.actual) (hidem : e ≫ e = e) (hsa : d.adjoint e = e) {X : C}
    (hX : lact e X = ract e X) {m : X ⊗ X ⟶ X} {η : 𝟙_ C ⟶ X} {c : X ⊗ X ⟶ X ⊗ X}
    (hm : CornerActual act e m) (hη : CornerActual act e η) (hc : CornerActual act e c) :
    CornerActual act e (SymPlGH.Evaluation.Symmetric.sepMorW d m η c) :=
  (of_actual he (ChainData.leftUnitor_inv_actual (act := act) X)).comp hidem
    (((hη.comp hidem (hm.adjoint hsa)).whiskerRight X).comp hidem
      ((of_actual he (act.associator_mem X X X)).comp hidem
        (((hc.comp hidem hm).whiskerLeft hX).comp hidem hm)))

end CornerActual

/-- The tensor product of two multiples of maps, from the two equations. -/
theorem tensorHom_eq_smul {a b : ℂ} {X Y X' Y' : C} {f f₀ : X ⟶ Y} {g g₀ : X' ⟶ Y'} (hf : f = a • f₀)
    (hg : g = b • g₀) : f ⊗ₘ g = (a * b) • (f₀ ⊗ₘ g₀) := by
  rw [hf, hg, Record.smul_tensorHom_smul]

/-- The separability projection of multiples of a product and a unit, from the two equations. -/
theorem sepMorW_eq_smul {a b : ℂ} {X : C} {m m₀ : X ⊗ X ⟶ X} {η η₀ : 𝟙_ C ⟶ X} (c : X ⊗ X ⟶ X ⊗ X)
    (hm : m = a • m₀) (hη : η = b • η₀) :
    SymPlGH.Evaluation.Symmetric.sepMorW d m η c =
      (b * (starRingEnd ℂ) a * a * a) • SymPlGH.Evaluation.Symmetric.sepMorW d m₀ η₀ c := by
  rw [hm, hη, sepMorW_smul_smul]

end SymPlGH.Evaluation.Odd.Chains

/-! ### The scales of a closed range -/

namespace SymPlGH.Evaluation.Odd.Structure.RangeClosure

open CategoryTheory MonoidalCategory

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}
  {A : FrobeniusAlgebra d} {P : A.obj ⟶ A.obj} {c : ℝ}

/-- **The scale of the separability projection of a split algebra** (Lemma 15.17): the unit scale times the cube of
the product scale is the inverse of the scale of the closure. -/
theorem scale_cube (h : RangeClosure A P c) : k' c * (starRingEnd ℂ) (k c) * k c * k c = ((c : ℂ))⁻¹ := by
  have h1 := h.k_mul_k'
  have h2 := h.k_sq_mul_c
  have hconj : (starRingEnd ℂ) (k c) = k c := Complex.conj_ofReal _
  rw [hconj]
  apply eq_inv_of_mul_eq_one_left
  calc k' c * k c * k c * k c * (c : ℂ) = (k c * k' c) * (k c * k c * (c : ℂ)) := by ring
    _ = 1 := by rw [h1, h2, one_mul]

end SymPlGH.Evaluation.Odd.Structure.RangeClosure

/-! ### The words over an alphabet and the vacua of lifts on the corner -/

namespace SymPlGH.Evaluation.Odd.Detectors.Alpha

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains
  SymPlGH.Decision.Spaces.Pair

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C} {act : ActualClass d}

variable (act) in
/-- **The actual maps of the words over an alphabet**: the maps whose underlying map is actual. -/
def aWordsAct {L : Type} (f : L → C) : ActualClass (AWords.dagger d f) where
  actual {X Y} := {g : X ⟶ Y | g.hom ∈ act.actual}
  id_mem _ := act.id_mem _
  comp_mem hf hg := act.comp_mem hf hg
  whiskerLeft_mem _ _ _ _ hf := act.whiskerLeft_mem _ hf
  whiskerRight_mem _ hf := act.whiskerRight_mem _ hf
  adjoint_mem hf := act.adjoint_mem hf
  associator_mem _ _ _ := act.associator_mem _ _ _
  leftUnitor_mem _ := act.leftUnitor_mem _
  rightUnitor_mem _ := act.rightUnitor_mem _

/-- **The cabled passage through a word of actual passages through the letters is actual.** -/
theorem ALetters.word_actual {L : Type} {f : L → C} {X : C} (p : ALetters d f X)
    (hp : ∀ l, (p l).map ∈ act.actual) : ∀ w, (p.word w).map ∈ act.actual
  | .of l => hp l
  | .unit => act.comp_mem (act.rightUnitor_mem X) (ChainData.leftUnitor_inv_actual (act := act) X)
  | .tensor A B => Detectors.cable_actual (ALetters.word_actual p hp A) (ALetters.word_actual p hp B)

section TwistCorner

variable {D : ChainData d act} {Pk : Type} {S : Pk → D.ProbeSide} [D.FamilyLaws S]
  (real : ∀ b, ProbeRealization D (S b)) (ru : ∀ b, (S b).probe.obj ⟶ 𝟙_ C)
  {side : Bool → Pk} (X : ∀ x, TotalZeroLift (S (side x)))
  (hru : ∀ b, (S b).probe.unit ≫ ru b = 𝟙 _)
  (fix : ∀ x, (S (side x)).unitPow (X x).n ≫ (X x).proj = (S (side x)).unitPow (X x).n)
  (hut : ∀ a b, (D.probeWordPassage (S a) (real b).word).Transparent ((S b).probe.unit ≫ (real b).incl))
  (law : ∀ x, AnchorLaw (X x).wordPassage) (V : ∀ x, LiftVacuum X x)
  {t : (S (side false)).probe.obj ⊗ (S (side true)).probe.obj ⟶ (S (side true)).probe.obj ⊗ (S (side false)).probe.obj}

end TwistCorner

end SymPlGH.Evaluation.Odd.Detectors.Alpha

/-! ### The centre on the corner of the cell -/

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors
open SymPlGH.Evaluation.Symmetric (sepMorW)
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

open scoped RNatCell.Notation.EActC

include M l₀ hl₀ r₀ hr₀ hw in
/-- **A positive integer keeps a supported actual map at the cell actual** (Lemma 13.19: a nonzero scalar of the field
keeps a member opened). -/
theorem cellExtAct_natCast (n : ℕ) (hn : n ≠ 0)
    {Y Z : ReadWords.Words (ReadWords.extRead (cellOpenedAct M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive
      conj keep roots C finite) (pairPreCell M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR l₀ r₀).toShores.read)}
    {g : Y ⟶ Z} (hg : g ∈ (EActC).actual) : (n : ℂ) • g ∈ (EActC).actual := by
  obtain ⟨g₀, hg₀, e⟩ := hg
  have ht : (n : D.presentation.field.K) ≠ 0 := fun h => hn (by
    have h' := congrArg D.presentation.field.complexEmbedding h
    rw [map_natCast, map_zero] at h'
    exact_mod_cast h')
  have hs := (jointBase_cellOpenedAct M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots
    (C := C) (finite := finite)).smul ht hg₀
  rw [map_natCast] at hs
  refine ⟨(n : ℂ) • g₀, hs, ?_⟩
  rw [ReadWords.smul_hom, ReadWords.smul_hom, e]
  simp only [Linear.smul_comp, Linear.comp_smul]

variable (vacLaw : ∀ x, Detectors.Alpha.AnchorLaw
    ((cellVacLift M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw
      x).wordPassage))
  {r' : ℕ} {Ve : Matrix (Fin r) (Fin r') ℂ} (hVe : CornerData (cornerAlg hV) Ve)
  (hpe : Ve * Veᴴ ∈ cornerAlg hV) (hVz : Ve * Veᴴ = (M.cellPos O hV (l₀, r₀) : Matrix (Fin r) (Fin r) ℂ))
  (symm : Detectors.Alpha.LiftSymm
    (D := cellExt M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw)
    (S := (cellExt M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw).side)
    (side := id)
    (fun k => (cellUnitReal M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw
      k).toReal)
    (cellVacLift M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw))

open scoped RNatCell.Notation.LObj RNatCell.Notation.XC_2 RNatCell.Notation.Host RNatCell.Notation.Centre

set_option hygiene false in
local notation "PosA" => (InducedCategory.homMk (XC).e :
  𝟙_ (Detectors.Alpha.AWords (LObj)) ⟶ 𝟙_ (Detectors.Alpha.AWords (LObj)))

/-- **The projection onto the centre of the twisted vacuum on the corner of the cell** (Lemma 15.17): the
projection onto the centre cut by the position `e = z^L_{l₀} z^R_{r₀}` of the cell. -/
noncomputable def cellLastCentreE : (Host).obj ⟶ (Host).obj :=
  lact (PosA) (Host).obj ≫ (Centre)

set_option hygiene false in
local notation "CentreE" => cellLastCentreE M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀
  hl₀ r₀ hr₀ hw vacLaw hVe hpe hVz symm

/-- **The reading at the cell of the projection onto the centre on the corner of the cell** (Lemma 15.17):
the projection onto the bundle of the centre at the position pair of the cell. -/
noncomputable def cellLastCentreRead :=
  cellLastRead M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw (CentreE)

set_option hygiene false in
local notation "CRead" => cellLastCentreRead M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d
  l₀ hl₀ r₀ hr₀ hw vacLaw hVe hpe hVz symm

open scoped RNatCell.Notation.BD

set_option hygiene false in
local notation "HB" => cellLastBase M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀
  hr₀ hw (Host).obj

end SymPlGH.Evaluation.Odd.Record
