module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellWholeFusedPinned
public import SymPlGH.Evaluation.Odd.Record.Cell.CellLegsActDef
public import SymPlGH.Evaluation.Odd.Record.Cell.CellRealNatCrossed
public import SymPlGH.Util.KernelRefl
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The twisted realized legs of a chart read on the twisted pins (Lemmas 13.27 and 15.17)

Lemmas 13.27 and 15.17.

For a chart `χ : H → W Wᵛ` of the cell, the right leg moved to `d = Wᵛ` (`RNatCell.cellLegRW`) and the left leg moved
to `dᵛ = W` (`RNatCell.cellLegLW`) are actual. Realized and twisted by a slot permutation `k` of the bend datum with
the wire, they are opened maps `f : d x → d` (`RNatCell.legRWO`) and `g : y dᵛ → dᵛ` (`RNatCell.legLWO`) on the record
words `x = y` of `H`; they are opened bimodule maps when the legs are natural for the passages of the extra words
(`RNatCell.obimod_legRWO`, `RNatCell.obimod_legLWO`). Their tensor product is read on the twisted pins:
`U(f ⊗ g) = Σ_s R'(α_k K p_s) ⊗ P_s` with `P_s` the pinned readings of the cell map `cellLegRW χ ⊗ cellLegLW χ`
(`RNatCell.unitValC_legsTwist_pins`), as the whole turned action is (`RNatCell.cellWireCell_wholeFusedLact_pins`).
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

open scoped Notation.LObjY Notation.EActY Notation.Rn Notation.RLaws Notation.Rb_3 Notation.lawsb_3 Notation.Cfc
  Notation.wT Notation.wF

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

/-- **The right leg of an actual chart moved to `d` is actual.** -/
theorem cellLegRW_actual {H : Detectors.Alpha.AWords (LObjY)} {χ : H ⟶ cellW Y ⊗ cellWv Y}
    (hχ : χ.hom ∈ (EActY).actual) : (Y.cellLegRW χ).hom ∈ (EActY).actual :=
  (EActY).comp_mem ((EActY).whiskerRight_mem _
    ((EActY).rightUnitor_mem (Detectors.Alpha.aread (LObjY) (cellWv Y))))
    ((EActY).comp_mem (cellLegR_actual Y hχ)
      (ActualClass.rightUnitor_inv_mem (act := EActY) (Detectors.Alpha.aread (LObjY) (cellWv Y))))

/-- **The left leg of an actual chart moved to `dᵛ` is actual.** -/
theorem cellLegLW_actual {H : Detectors.Alpha.AWords (LObjY)} {χ : H ⟶ cellW Y ⊗ cellWv Y}
    (hχ : χ.hom ∈ (EActY).actual) : (Y.cellLegLW χ).hom ∈ (EActY).actual :=
  (EActY).comp_mem ((EActY).whiskerLeft_mem _
    ((EActY).rightUnitor_mem (Detectors.Alpha.aread (LObjY) (cellW Y))))
    ((EActY).comp_mem (cellLegL_actual Y hχ)
      (ActualClass.rightUnitor_inv_mem (act := EActY) (Detectors.Alpha.aread (LObjY) (cellW Y))))

variable (N : FrobNewCodes S) {Cd : N.family.Coords} {k' : ℕ} (R' : Cd.FrameResolution k')
  {pts : ∀ c, SortPoints R'.toSlotFrame (N.letterSort c)} {rdr : ∀ c, ResolvedReader (pts c) (Fin q)}
  (X : ResolvedChargedData D period R'.toSlotFrame (R'.carrierLetters N.charged) N.letterSort
    (pointReaders R'.toSlotFrame pts rdr))
  (E : X.ExtendedReaders)
  (hK : MatOverL X.L (FrameChain.frameChainOf S.outer N.G N.mixed Cd Y.O R').K) (hO : MatOverL X.L Y.O.res.ι)

/-- **The twisted realized right leg** `f : d x → d`: the right leg of `χ` moved to `d`, realized and twisted by the
slot permutation `k`, on the record words `[d] ++ x` and `[d]` of `Wᵛ ⊗ H` and `Wᵛ`. -/
def legRWO (k : (Rb).Perms) {H : Detectors.Alpha.AWords (LObjY)} (χ : H ⟶ cellW Y ⊗ cellWv Y)
    (hχ : χ.hom ∈ (EActY).actual) {d : Fin (Rb).letters} {x : List (Fin (Rb).letters)}
    (hd : cellWord Y N R' X E (wT) = [d]) (hx : cellWord Y N R' X E H = x) : (Rb).OMap ([d] ++ x) [d] :=
  RecordDatum.ocast (Rb) ((cellWord_tensor Y N R' X E (wT) H).symm.trans (congrArg₂ (· ++ ·) hd hx)) hd
    (RecordDatum.otwist (lawsb) k (realNat Y N R' X E hK hO (Y.cellLegRW χ) (cellLegRW_actual Y hχ)))

/-- **The twisted realized left leg** `g : y dᵛ → dᵛ`: the left leg of `χ` moved to `dᵛ`, realized and twisted by the
slot permutation `k`, on the record words `y ++ [dᵛ]` and `[dᵛ]` of `H ⊗ W` and `W`. -/
def legLWO (k : (Rb).Perms) {H : Detectors.Alpha.AWords (LObjY)} (χ : H ⟶ cellW Y ⊗ cellWv Y)
    (hχ : χ.hom ∈ (EActY).actual) {e : Fin (Rb).letters} {y : List (Fin (Rb).letters)}
    (he : cellWord Y N R' X E (wF) = [e]) (hy : cellWord Y N R' X E H = y) : (Rb).OMap (y ++ [e]) [e] :=
  RecordDatum.ocast (Rb) ((cellWord_tensor Y N R' X E H (wF)).symm.trans (congrArg₂ (· ++ ·) hy he)) he
    (RecordDatum.otwist (lawsb) k (realNat Y N R' X E hK hO (Y.cellLegLW χ) (cellLegLW_actual Y hχ)))

/-- **The twisted realized right leg is an opened bimodule map** when the right leg is natural for the passages of
the extra words. -/
theorem obimod_legRWO (k : (Rb).Perms) {H : Detectors.Alpha.AWords (LObjY)} {χ : H ⟶ cellW Y ⊗ cellWv Y}
    (hχ : χ.hom ∈ (EActY).actual) {d : Fin (Rb).letters} {x : List (Fin (Rb).letters)}
    (hd : cellWord Y N R' X E (wT) = [d]) (hx : cellWord Y N R' X E H = x)
    (hN : CellNatural Y N R' X E (Y.cellLegRW χ)) :
    (Rb).OBimod (lawsb) (legRWO Y N R' X E hK hO k χ hχ hd hx) :=
  RecordDatum.obimod_ocast _ _ (RecordDatum.obimod_otwist (lawsb) k
    (obimod_realNat Y N R' X E hK hO (cellLegRW_actual Y hχ) hN))

/-- **The twisted realized left leg is an opened bimodule map** when the left leg is natural for the passages of the
extra words. -/
theorem obimod_legLWO (k : (Rb).Perms) {H : Detectors.Alpha.AWords (LObjY)} {χ : H ⟶ cellW Y ⊗ cellWv Y}
    (hχ : χ.hom ∈ (EActY).actual) {e : Fin (Rb).letters} {y : List (Fin (Rb).letters)}
    (he : cellWord Y N R' X E (wF) = [e]) (hy : cellWord Y N R' X E H = y)
    (hN : CellNatural Y N R' X E (Y.cellLegLW χ)) :
    (Rb).OBimod (lawsb) (legLWO Y N R' X E hK hO k χ hχ he hy) :=
  RecordDatum.obimod_ocast _ _ (RecordDatum.obimod_otwist (lawsb) k
    (obimod_realNat Y N R' X E hK hO (cellLegLW_actual Y hχ) hN))

/-- **The twisted realized legs are read on the twisted pins** (Lemmas 13.27 and 15.17):
`U(f ⊗ g) = Σ_s R'(α_k K p_s) ⊗ P_s`, `P_s` the pinned readings at `s` of the cell map `cellLegRW χ ⊗ cellLegLW χ`,
read on the record words along the identifications `hv`, `hu`. -/
theorem unitValC_legsTwist_pins (k : (Rb).Perms) {H : Detectors.Alpha.AWords (LObjY)} {χ : H ⟶ cellW Y ⊗ cellWv Y}
    (hχ : χ.hom ∈ (EActY).actual) {d e : Fin (Rb).letters} {x y : List (Fin (Rb).letters)}
    (hd : cellWord Y N R' X E (wT) = [d]) (hx : cellWord Y N R' X E H = x)
    (he : cellWord Y N R' X E (wF) = [e]) (hy : cellWord Y N R' X E H = y)
    (hu : ([d] ++ x) ++ (y ++ [e]) = cellWord Y N R' X E ((wT ⊗ H) ⊗ (H ⊗ wF)))
    (hv : [d] ++ [e] = cellWord Y N R' X E (wT ⊗ wF)) :
    (Rb).unitValC (lawsb) (RecordDatum.otensor (lawsb) (legRWO Y N R' X E hK hO k χ hχ hd hx)
        (legLWO Y N R' X E hK hO k χ hχ he hy)) =
      ∑ s : oneSlotPt S, rightMulM (Cd.compMul R'.ι) (((Rb).slotAction k).map X.L.complexEmbedding *ᵥ
          fun t => ((Cfc).K * pairPinCol Y.O.res (cellPairEquiv Y s)) t ()) ⊗ₖ
        ((Matrix.of fun z w => pairReadAll Y (Y.cellLegRW χ ⊗ₘ Y.cellLegLW χ) (s, z) (s, w)).submatrix
          (cellWordEquiv Y N R' X E (wT ⊗ wF)) (cellWordEquiv Y N R' X E ((wT ⊗ H) ⊗ (H ⊗ wF)))).submatrix
          (Equiv.cast (congrArg (WordIdx (Rb).letterDim) hv)) (Equiv.cast (congrArg (WordIdx (Rb).letterDim) hu)) := by
  have hR := cellLegRW_actual Y hχ
  have hL := cellLegLW_actual Y hχ
  have hRL := actual_tensorHom_cell Y hR hL
  have hGv := RecordDatum.unitValC_otwist_pins (laws := lawsb) k
    (realNat Y N R' X E hK hO (Y.cellLegRW χ ⊗ₘ Y.cellLegLW χ) hRL) (realize_hm N R' X E) _ _
    (unitValC_realNat_eq_sum_pairReadAll Y N R' X E hK hO hRL)
  have et := realNat_tensorHom Y N R' X E hK hO hR hL
  have h1 : HEq (RecordDatum.otensor (lawsb) (legRWO Y N R' X E hK hO k χ hχ hd hx)
      (legLWO Y N R' X E hK hO k χ hχ he hy))
      (RecordDatum.otensor (lawsb)
        (RecordDatum.otwist (lawsb) k (realNat Y N R' X E hK hO (Y.cellLegRW χ) hR))
        (RecordDatum.otwist (lawsb) k (realNat Y N R' X E hK hO (Y.cellLegLW χ) hL))) :=
    RecordDatum.heq_otensor_congr (laws := lawsb)
      ((cellWord_tensor Y N R' X E (wT) H).symm.trans (congrArg₂ (· ++ ·) hd hx)).symm hd.symm
      ((cellWord_tensor Y N R' X E H (wF)).symm.trans (congrArg₂ (· ++ ·) hy he)).symm he.symm
      (RecordDatum.heq_ocast (R := Rb) _ _ _) (RecordDatum.heq_ocast (R := Rb) _ _ _)
  have h2 := (RecordDatum.otwist_otensor (laws := lawsb) k
    (realNat Y N R' X E hK hO (Y.cellLegRW χ) hR) (realNat Y N R' X E hK hO (Y.cellLegLW χ) hL)).symm
  have h3 := RecordDatum.WholeLifts.heq_otwist_ocast (laws := lawsb) (g := k)
    (cellWord_tensor Y N R' X E (wT ⊗ H) (H ⊗ wF))
    (cellWord_tensor Y N R' X E (wT) (wF)) (RecordDatum.otensor (lawsb)
      (realNat Y N R' X E hK hO (Y.cellLegRW χ) hR) (realNat Y N R' X E hK hO (Y.cellLegLW χ) hL))
  have h4 : HEq (RecordDatum.otwist (lawsb) k (RecordDatum.ocast (Rb) (cellWord_tensor Y N R' X E (wT ⊗ H) (H ⊗ wF))
      (cellWord_tensor Y N R' X E (wT) (wF)) (RecordDatum.otensor (lawsb)
        (realNat Y N R' X E hK hO (Y.cellLegRW χ) hR) (realNat Y N R' X E hK hO (Y.cellLegLW χ) hL))))
      (RecordDatum.otwist (lawsb) k (realNat Y N R' X E hK hO (Y.cellLegRW χ ⊗ₘ Y.cellLegLW χ) hRL)) :=
    heq_of_eq (congrArg (RecordDatum.otwist (lawsb) k) et.symm)
  exact RecordDatum.unitValC_pins_of_heq (lawsb) hu hv (h1.trans ((heq_of_eq h2).trans (h3.trans h4))) _ _ hGv

open scoped Notation.Rj Notation.lawsJ

set_option hygiene false in
local notation "dJ" => ((Rj).dual (RecordDatum.wire (R := X.fusedDatum E) : Fin (Rj).letters) : Fin (Rj).letters)

end RNatCell

end SymPlGH.Evaluation.Odd.Record
