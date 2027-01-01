module

public import SymPlGH.Evaluation.Odd.Record.CellCentre.CellCentreBundlePass
public import SymPlGH.Evaluation.Odd.Record.CellCentre.CellCentreOldProducer
public import SymPlGH.Evaluation.Odd.Record.Cell.CellBlockRoot
public import SymPlGH.Evaluation.Odd.Record.CellCentre.CellCentreIdemCell
public import SymPlGH.Evaluation.Odd.Record.CellCentre.CellCentreCopyOrth
public import SymPlGH.Evaluation.Odd.Record.CellCentre.CellCentreBundle
public import SymPlGH.Evaluation.Odd.Record.CellCentre.CellCentreField
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellCentre.Notation

/-!
# The copies of the centre at the uncut host are orthogonal idempotents (Lemma 15.17)

See Lemma 15.17.

`RNatCell.centreCopy_prod_cell`: for the product of the realized uncut host, `μ (c_i ⊗ c_j) = δ_ij c_i` for the
copies of the centre scaled by the block root, from their idempotence (`centreCopy_idem_cell`) and their
orthogonality (`centreCopy_orth` with `centreCopy_hbundle`), for the product of the code of the centre lifted to the
field of the record from its entries (`centreEntries_m`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Codes SymPlGH.OrderedCoordinateMatrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker

namespace RNatCell

open SymPlGH.Even.Record
open SymPlGH.Evaluation.Symmetric (sepMorW)

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)
  (N : FrobNewCodes S) {Cd : N.family.Coords} {k' : ℕ} (R' : Cd.FrameResolution k')
  {pts : ∀ c, SortPoints R'.toSlotFrame (N.letterSort c)} {rdr : ∀ c, ResolvedReader (pts c) (Fin q)}
  (X : ResolvedChargedData D period R'.toSlotFrame (R'.carrierLetters N.charged) N.letterSort
    (pointReaders R'.toSlotFrame pts rdr))
  (E : X.ExtendedReaders)
  (hK : MatOverL X.L (FrameChain.frameChainOf S.outer N.G N.mixed Cd Y.O R').K) (hO : MatOverL X.L Y.O.res.ι)

open scoped Notation.Rn Notation.RLaws Notation.Cfc Notation.YB Notation.RngY Notation.ExtCY_2 Notation.WAY
  Notation.LObjY Notation.AlphY Notation.EActY Notation.CTY Notation.CBaseY Notation.EDagY Notation.EWY Notation.Rb_3
  Notation.lawsb_3 Notation.ExtY Notation.LiftsY_2 Notation.URealY_2 Notation.FixY_2 Notation.HutY_2 Notation.VacY
  Notation.HostY Notation.Mul₀Y_3 Notation.Unit₀Y_3 Notation.HRY Notation.AWdY Notation.Aq Notation.AA Notation.AWd
  Notation.WH_UH_etc Notation.saH Notation.sbH Notation.CentresOneY Notation.ZW_cZ

/-- **The copies of the centre at the uncut host are orthogonal idempotents** (Lemma 15.17): for the
product of the realized uncut host, `μ (c_i ⊗ c_j) = c_i` if `i = j` and `0` otherwise. -/
theorem centreCopy_prod_cell (hE : ∀ z ∈ centreEntries Y Cd, z ∈ X.L.complexEmbedding.range)
    {zs : N.τ} {hZ : N.G.code zs = (ZW).codeR} (hF : CentreCopyField Y N R' (ZW) zs hZ X)
    (hc : ∀ i, (Rn).OBimod (RLaws) ((cZ) i)) (i j : Fin (Fintype.card (Cd.X (Sum.inr zs)))) :
    RecordDatum.ocomp (RLaws) (cellHostMul Y N R' X E hK hO (WH))
      (RecordDatum.otensor (RLaws) ((cZ) i) ((cZ) j)) = if i = j then (cZ) i else 0 := by
  have hm := centreEntries_m hE
  let mL : (ZW).codeR.H → (ZW).codeR.H → (ZW).codeR.H → X.L.K := fun j h h₂ => (hm j (h, h₂)).choose
  have hmL : ∀ j h h₂, X.L.complexEmbedding (mL j h h₂) = (ZW).codeR.m j (h, h₂) := fun j h h₂ =>
    (hm j (h, h₂)).choose_spec
  have hroot := cellBlockRoot_spec Y X
  split_ifs with hij
  · subst hij
    have a := centreCopy_idem_cell (hF := hF) (root := cellBlockRoot Y X) (hroot := hroot) (i := i) (hc := hc i)
      (mL := mL) (hmL := hmL)
    exact a
  · have hr : cellBlockRoot Y X ≠ 0 := fun h0 => by
      have hp : (0 : ℝ) < (hostDB Y : ℝ) := Nat.cast_pos.mpr (CentresOneY).dB_pos
      rw [h0, map_zero] at hroot
      exact (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hp).ne') hroot.symm
    have hbundle := centreCopy_hbundle (E := E) (hK := hK) (hO := hO) (hF := hF) (root := cellBlockRoot Y X)
      (hroot := hroot) (mL := mL) (hmL := hmL)
    have a := centreCopy_orth (hF := hF) (i := i) (root := cellBlockRoot Y X) (hroot := hr) (hc := hc i)
      (hij := hij) (mul := cellHostMul Y N R' X E hK hO (WH)) (mL := mL) (hmL := hmL) (hbundle := hbundle)
    exact a

end RNatCell

end SymPlGH.Evaluation.Odd.Record
