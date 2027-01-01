module

public import SymPlGH.Evaluation.Odd.Record.CellHost.CellHostCoherence
public import SymPlGH.Evaluation.Odd.Record.CellHost.CellHostBimod
public import SymPlGH.Evaluation.Odd.Record.VacuumCutForms
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The realized host of the cell as a host of opened maps (Lemma 15.17)

Lemma 15.17.

When the realized transports of the projection, the product and the unit of a code on a word are natural for the
passages through the words of the wire (`CellNatural`), the realized projection, product and unit are opened bimodule
maps (`obimod_cellHostE`, `obimod_cellHostMul`, `obimod_cellHostUnit`; the product in the coordinates of the
juxtaposed record words is a cast of a realization, `cellHostMul_eq_ocast`), and with the laws of the realized host
they satisfy the laws of a host of opened maps (`cellHost_openedHostLaws`), so at every slot twist as well
(`OpenedHostLaws.twist`).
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
  Notation.LObjY Notation.AlphY Notation.EActY Notation.CTY Notation.CBaseY Notation.EDagY Notation.EWY Notation.cw

variable {U : Detectors.Alpha.AWords (LObjY)} {e : U ⟶ U} {mu : U ⊗ U ⟶ U}
  {u : 𝟙_ (Detectors.Alpha.AWords (LObjY)) ⟶ U} (K : CellWordCode Y U e mu u)

/-- **The unscaled realized product in the coordinates of the juxtaposed record words** is the realization of the
unscaled product along the identification of the record words. -/
theorem realNatAt_mul_eq_ocast :
    realNatAt Y N R' X E hK hO mu (CellWordCode.hmu K)
        ((RecordDatum.appendIdx (cellWordEquiv Y N R' X E U) (cellWordEquiv Y N R' X E U)).trans
          ((WAY) ((AlphY).rword U) ((AlphY).rword U)).symm) (cellWordEquiv Y N R' X E U) =
      RecordDatum.ocast (Rn) (List.map_append (f := cw) (l₁ := (AlphY).rword U) (l₂ := (AlphY).rword U)) rfl
        (realNat Y N R' X E hK hO mu (CellWordCode.hmu K)) := by
  have h1 := ocast_realNatAt Y N R' X E hK hO mu (CellWordCode.hmu K)
    (List.map_append (f := cw) (l₁ := (AlphY).rword U) (l₂ := (AlphY).rword U)) rfl
    (cellWordEquiv Y N R' X E (U ⊗ U)) (cellWordEquiv Y N R' X E U)
  have h2 := appendIdx_cellWordEquiv Y N R' X E U U
  unfold realNatAt at h1 ⊢
  unfold realNat realMat
  refine (RecordDatum.recordWordRealizeAtL_congr (RLaws) (Cfc) (realize_hm N R' X E) hK
    (oldUnitCol_overL Y N R' X hO) h2 (Equiv.ext fun _ => rfl) rfl _ _).trans h1.symm

/-- The realized projection is an opened bimodule map. -/
theorem obimod_cellHostE (hN : CellNatural Y N R' X E e) : (Rn).OBimod (RLaws) (cellHostE Y N R' X E hK hO K) :=
  obimod_realNat Y N R' X E hK hO (CellWordCode.he K) hN

/-- The realized product is an opened bimodule map. -/
theorem obimod_cellHostMul (hN : CellNatural Y N R' X E mu) :
    (Rn).OBimod (RLaws) (cellHostMul Y N R' X E hK hO K) :=
  obimod_smul _ ((congrArg (fun f => (Rn).OBimod (RLaws) f) (realNatAt_mul_eq_ocast Y N R' X E hK hO K)).mpr
    (RecordDatum.obimod_ocast _ _ (obimod_realNat Y N R' X E hK hO (CellWordCode.hmu K) hN)))

/-- The realized unit is an opened bimodule map. -/
theorem obimod_cellHostUnit (hN : CellNatural Y N R' X E u) :
    (Rn).OBimod (RLaws) (cellHostUnit Y N R' X E hK hO K) :=
  obimod_smul _ (obimod_realNat Y N R' X E hK hO (CellWordCode.hu K) hN)

/-- **The realized host of a code on a word is a host of opened maps** (Lemma 15.17), when the realized transports
of its projection, product and unit are natural for the passages through the words of the wire. -/
theorem cellHost_openedHostLaws (hNe : CellNatural Y N R' X E e) (hNm : CellNatural Y N R' X E mu)
    (hNu : CellNatural Y N R' X E u) :
    RecordDatum.OpenedHostLaws (RLaws) (cellHostE Y N R' X E hK hO K) (cellHostMul Y N R' X E hK hO K)
      (cellHostUnit Y N R' X E hK hO K) where
  obimod_e := obimod_cellHostE Y N R' X E hK hO K hNe
  obimod_mul := obimod_cellHostMul Y N R' X E hK hO K hNm
  obimod_unit := obimod_cellHostUnit Y N R' X E hK hO K hNu
  e_idem := cellHostE_idem Y N R' X E hK hO K
  e_adj := cellHostE_adj Y N R' X E hK hO K
  e_mul := cellHostE_mul Y N R' X E hK hO K
  mul_ee := cellHostMul_tensorE Y N R' X E hK hO K
  e_unit := cellHostE_unit Y N R' X E hK hO K
  mul_assoc := cellHost_assoc Y N R' X E hK hO K
  unit_mul := cellHost_unit_mul Y N R' X E hK hO K
  mul_unit := cellHost_mul_unit Y N R' X E hK hO K
  special := cellHost_special Y N R' X E hK hO K
  frobenius := cellHost_frobenius Y N R' X E hK hO K

end RNatCell

end SymPlGH.Evaluation.Odd.Record
