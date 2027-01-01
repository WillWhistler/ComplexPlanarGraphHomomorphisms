module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellStrandWire
public import SymPlGH.Evaluation.Odd.Record.R.RNatCell
public import SymPlGH.Evaluation.Odd.Structure.RangeCollapse
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellJ.Notation

/-!
# The whole host of the cell as a range vacuum with one block dimension (Lemmas 15.16 and 15.17)

Lemma 15.16 (the twisted vacuum, its self-passage, the components of the unit),
Lemma 15.17 (the projection onto the centre is self-adjoint and `m (1 ⊗ Z) m^* = d_B⁻¹ 1_B`).

* For the components of the identity with their range vacua and one block dimension (`Detectors.Alpha.LiftCentres`
  at `e = 1`): the column `m^* (1 ⊗ Z) m` is `d_B⁻¹` (`LiftCentres.column_one`, from `LiftCentres.lact_column` at the
  identity), and the projection onto the centre is self-adjoint (`LiftCentres.centre_adjoint_one`, from
  `LiftCentres.cutCentre_adjoint` at the identity). So the twisted host with its self-passage is a vacuum with its
  centre projection (`LiftCentres.wholeCentre`), a range vacuum at the projection `1` (`LiftCentres.wholeRange`).
* At the cell of the last pair of slots: the components of the identity exist (`cellHost_nonempty_centresOne`, with
  the closures `cellLast_cutCupClosures`), and the uncut host of the cell is a range vacuum (`cellHostRange`) with the
  projection `1`, the product, the unit and the self-passage of the host, and one block dimension
  (`cellHostRange_e`, `cellHostRange_mul`, `cellHostRange_unit`, `cellHostRange_self`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

/-! ### The whole host from the components of the identity -/

namespace SymPlGH.Evaluation.Odd.Detectors.Alpha

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains
  SymPlGH.Decision.Spaces.Pair
open SymPlGH.Evaluation.Symmetric (sepMorW)

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C} {act : ActualClass d}

variable {D : ChainData d act} {Pk : Type} {S : Pk → D.ProbeSide} [D.FamilyLaws S]
  {real : ∀ b, ProbeRealization D (S b)} {ru : ∀ b, (S b).probe.obj ⟶ 𝟙_ C}
  {side : Bool → Pk} {X : ∀ x, TotalZeroLift (S (side x))}
  {hru : ∀ b, (S b).probe.unit ≫ ru b = 𝟙 _}
  {fix : ∀ x, (S (side x)).unitPow (X x).n ≫ (X x).proj = (S (side x)).unitPow (X x).n}
  {hut : ∀ a b, (D.probeWordPassage (S a) (real b).word).Transparent ((S b).probe.unit ≫ (real b).incl)}
  {law : ∀ x, AnchorLaw (X x).wordPassage} {V : ∀ x, LiftVacuum X x} {symm : LiftSymm real X}

namespace LiftCentres

variable (L : LiftCentres real ru X hru fix hut law V symm (𝟙 _))

/-- **The column of the whole host is `d_B⁻¹`** (Lemma 15.17: `m (1 ⊗ Z) m^* = d_B⁻¹`): the column acts by `d_B⁻¹` on
the cut by the identity (`LiftCentres.lact_column`). -/
theorem column_one : liftColumn real ru X hru fix hut law V symm = ((L.dB : ℂ))⁻¹ • 𝟙 _ := by
  have h1 : lact (𝟙 (𝟙_ (AWords (lobj X)))) (liftHost real ru X hru fix hut law V symm).obj = 𝟙 _ := by
    simp [lact]
  have h := L.lact_column
  rw [h1, Category.id_comp] at h
  exact h

include L in
/-- **The projection onto the centre of the whole host is self-adjoint** (Lemma 15.17): the cut of the centre
projection by the identity is self-adjoint (`LiftCentres.cutCentre_adjoint`). -/
theorem centre_adjoint_one :
    (AWords.dagger d (lobj X)).adjoint
        (sepMorW (AWords.dagger d (lobj X)) (liftHost real ru X hru fix hut law V symm).mul
          (liftHost real ru X hru fix hut law V symm).unit (liftHost real ru X hru fix hut law V symm).self.map) =
      sepMorW (AWords.dagger d (lobj X)) (liftHost real ru X hru fix hut law V symm).mul
        (liftHost real ru X hru fix hut law V symm).unit (liftHost real ru X hru fix hut law V symm).self.map := by
  have h1 : lact (𝟙 (𝟙_ (AWords (lobj X)))) (liftHost real ru X hru fix hut law V symm).obj = 𝟙 _ := by
    simp [lact]
  have h := L.cutCentre_adjoint
  rw [VacuumPassage.cutCentre_eq, h1, Category.id_comp] at h
  exact h

/-- **The twisted host with its self-passage as a vacuum with its centre projection** (Lemma 15.16,
Lemma 15.17): the block dimension of the components, the centre projection self-adjoint and the column
`d_B⁻¹`. -/
def wholeCentre : VacuumCentre (AWords.dagger d (lobj X)) where
  toVacuumPassage := liftHost real ru X hru fix hut law V symm
  dB := L.dB
  dB_pos := by exact_mod_cast L.dB_pos
  centre_adjoint := L.centre_adjoint_one
  centre_column := by
    have h := L.column_one
    rw [Complex.ofReal_natCast]
    exact h

/-- **The twisted host as a range vacuum at the projection `1`.** -/
abbrev wholeRange : RangeCentre (AWords.dagger d (lobj X)) (liftHost real ru X hru fix hut law V symm).obj :=
  L.wholeCentre.toRangeCentre

end LiftCentres

end SymPlGH.Evaluation.Odd.Detectors.Alpha

/-! ### At the cell of the last pair of slots -/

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
  (vacLaw : ∀ x, Detectors.Alpha.AnchorLaw
    ((cellVacLift M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw
      x).wordPassage))
  (symm : Detectors.Alpha.LiftSymm
    (D := cellExt M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw)
    (S := (cellExt M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw).side)
    (side := id)
    (fun k => (cellUnitReal M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw
      k).toReal)
    (cellVacLift M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw))

open scoped Notation.ExtC RNatCell.Notation.Corec RNatCell.Notation.EDagC Notation.Lifts_cellJ Notation.UReal_cellJ Notation.Fix_cellJ
  Notation.Hut_cellJ Notation.Vac RNatCell.Notation.LObj RNatCell.Notation.AW Notation.Strand_2 RNatCell.Notation.BraidedN
  RNatCell.Notation.HostN

/-- **The components of the identity of the cell with their range vacua and one block dimension
exist** (for Lemma 15.17): `Detectors.Alpha.nonempty_liftCentres` at the identity, a natural
projection, with the closures
`cellLast_cutCupClosures`. -/
theorem cellHost_nonempty_centresOne :
    Nonempty (Detectors.Alpha.LiftCentres (D := ExtC) (S := (ExtC).side) (side := id) (fun k => ((UReal) k).toReal)
      (fun k => ((UReal) k).retract) (Lifts) (fun k => ((UReal) k).unit_retract) (Fix) (Hut) vacLaw (Vac) symm
      (𝟙 _)) :=
  Detectors.Alpha.nonempty_liftCentres (D := ExtC) (S := (ExtC).side) (side := id) (fun k => ((UReal) k).toReal)
    (fun k => ((UReal) k).retract) (Lifts) (fun k => ((UReal) k).unit_retract) (Fix) (Hut) vacLaw (Vac) symm
    (fun Y => ReadWords.wordRows _ Y) (fun Y Z => ReadWords.word_finiteDimensional _ Y Z) (ExtC).finite
    (fun hg => cellLast_scale_actual M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀
      r₀ hr₀ hw hg)
    (𝟙 _) ⟨Category.comp_id _, (AW).adjoint_id _⟩ (fun _ => DetectorPassage.natural_id _)
    (fun _ hproj hnat hmin => cellLast_cutCupClosures M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj
      keep roots d l₀ hl₀ r₀ hr₀ hw vacLaw hproj hnat hmin)

/-- **A choice of the components of the identity of the cell.** -/
noncomputable def cellHostCentresOne :=
  Classical.choice (cellHost_nonempty_centresOne M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep
    roots d l₀ hl₀ r₀ hr₀ hw vacLaw symm)

open scoped RNatCell.Notation.CentresOne

/-- **The uncut host of the cell as a range vacuum at the projection `1`** (Lemmas 15.16 and 15.17): the
product, the unit and the self-passage of the host, the block dimension of the components, the projection onto the
centre self-adjoint and the column `d_B⁻¹`. -/
noncomputable abbrev cellHostRange : Structure.RangeCentre (AW) (HostN).obj :=
  (CentresOne).wholeRange

open scoped RNatCell.Notation.HostR

/-- The projection of the host range of the cell is the identity. -/
theorem cellHostRange_e : (HostR).e = 𝟙 _ := rfl

/-- The self-map of the host range of the cell is that of the native host. -/
theorem cellHostRange_self : (HostR).self = (HostN).self.map := rfl

end SymPlGH.Evaluation.Odd.Record
