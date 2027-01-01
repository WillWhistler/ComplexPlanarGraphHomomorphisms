module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellRealNatCrossed
public import SymPlGH.Evaluation.Odd.Record.CellHost.CellHostSelf
public import SymPlGH.Evaluation.Odd.Record.CellHost.CellHostCode
public import SymPlGH.Evaluation.Odd.Chains.WirePairSelfMul
public import SymPlGH.Evaluation.Odd.Chains.StrandsSelfTwist
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The braided-opposite product of the realized host at the base pair is a scaled crossed product
(Lemmas 15.16 and 15.17, Lemma 15.17)

Lemmas 15.16 and 15.17, Lemma 15.17.

At the base pair of the cell, the product of the realized uncut host after its crossing with itself is
`a · ρ(S ≫ m₀)`, `S` the self-passage of the host and `m₀` its unscaled product (`cellHostMul_comp_cross₀`). On the
words over the alphabet, `S ≫ m₀` is the crossed product, through the native twist of the two vacua, of the
self-passages of the vacua followed by their unscaled products (`hostSelfMul₀_crossed`). Its realization is the crossed
product of opened maps of the realizations, the realized identities of the vacua being projections absorbed by the
realizations (`heq_realNat_crossedMul`, `ocrossedMul_of_absorb`). Hence `RNatCell.cellHost_crossedLaw_base`: **the
braided-opposite product of the realized host is `ξ` times the crossed product of `c₁ ρ(c_tt ≫ m_t)` and
`c₂ ρ(c_ff ≫ m_f)` through the realized native twist**, whenever `ξ c₁ c₂ = a`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Codes SymPlGH.OrderedCoordinateMatrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker

namespace RecordDatum

/-- **A crossed host law with scaled products**: when the product after the self-crossing is `A` times the crossed
product of `m₁` and `m₂`, and `ξ c₁ c₂ = A`, the law holds with `ξ` for `c₁ m₁` and `c₂ m₂`. -/
theorem oCrossedHostLaw_smul {L : ExactFieldPresentation} {R : RecordDatum L} (laws : R.Laws)
    {a b h : List (Fin R.letters)} (hH : h = a ++ b) {ξ c₁ c₂ A : L.K} (hξ : ξ * (c₁ * c₂) = A) {e : R.OMap h h}
    {mul : R.OMap (h ++ h) h} {pass : ∀ c, R.OMap (h ++ [c]) ([c] ++ h)} {κ : R.OMap (b ++ a) (a ++ b)}
    {m₁ : R.OMap (a ++ a) a} {m₂ : R.OMap (b ++ b) b}
    (H : ocomp laws mul (vcrossOf laws e e pass) =
      A • ocast R (show (a ++ b) ++ (a ++ b) = h ++ h by rw [hH]) hH.symm (ocrossedMul laws κ m₁ m₂)) :
    OCrossedHostLaw laws hH ξ e mul pass κ (c₁ • m₁) (c₂ • m₂) := by
  unfold OCrossedHostLaw
  rw [ocrossedMul_smul, ocast_smul, smul_smul, hξ]
  exact H

end RecordDatum

namespace RNatCell

open SymPlGH.Even.Record
open SymPlGH.Evaluation.Odd.Detectors.Alpha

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

open scoped Notation.Rn Notation.RLaws Notation.cw Notation.YB Notation.LObjY Notation.AlphY Notation.EActY Notation.CTY
  Notation.CBaseY Notation.ExtCY_2 Notation.EDagY Notation.RngY Notation.WAY Notation.HostY Notation.VacY Notation.ExtY
  Notation.LiftsY_2 Notation.URealY_2 Notation.FixY_2 Notation.HutY_2 Notation.Mul₀Y_3 Notation.Unit₀Y_3
  Notation.HtY_HfY_etc Notation.BraidedY Notation.PassY Notation.HRY Notation.WH_UH_etc Notation.Ut_Uf Notation.κY
  Notation.mulY

/-- **The native twist of the two vacua of the host**, on the words over the alphabet of the cell. -/
def cellHostNativeTwist : (Uf) ⊗ (Ut) ⟶ (Ut) ⊗ (Uf) := κY

/-- **The self-passage of the vacuum `b` followed by its unscaled product**, on the words over the alphabet of the
cell. -/
def cellHostBlockSelfMul (b : Bool) : ((VacY) b).alg.obj ⊗ ((VacY) b).alg.obj ⟶ ((VacY) b).alg.obj := MbY b

/-- **The self-passage of the host followed by the native twist is the twist followed by the self-passages of the two
vacua**, on the realized words (Lemmas 15.16 and 15.17). -/
theorem hostSelf_twist_realized :
    ((HostY).self.map).hom ≫ SymPlGH.Evaluation.Odd.Fine.twist HtY HfY ((κY).hom) =
      SymPlGH.Evaluation.Odd.Fine.twist HtY HfY ((κY).hom) ≫
        (((BraidedY).pass true ((VacY) true).alg.obj).hom ⊗ₘ ((BraidedY).pass false ((VacY) false).alg.obj).hom) := by
  have h := (BraidedY).toStrandPassages.hostPass_twist
    (cellLastStrandsSymm Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
      (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
      (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
      (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
      Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw Y.vacLaw Y.symm true false)
  have h2 := congrArg InducedCategory.Hom.hom h
  exact h2

/-- **The self-passage of the host followed by its unscaled product is the crossed product of the vacua** through the
native twist, on the words over the alphabet of the cell (Lemmas 15.16 and 15.17, Lemma 15.17). -/
theorem hostSelfMul₀_crossed :
    (HostY).self.map ≫ Mul₀Y = Chains.crossedMul (cellHostNativeTwist Y) (cellHostBlockSelfMul Y true)
      (cellHostBlockSelfMul Y false) := by
  have h := Chains.selfMul_eq_crossedMul ((κY).hom) (mulY true).hom (mulY false).hom (hostSelf_twist_realized Y)
  exact InducedCategory.hom_ext h

variable {Pi : Detectors.Alpha.aread (AlphY).obj (UH) ⟶ Detectors.Alpha.aread (AlphY).obj (UH)}
  (Pp : LetterPasses (AlphY) (UH) (HRY).e.hom Pi (Mul₀Y).hom (Unit₀Y).hom)

/-- The coordinates of the juxtaposed record words of the host are those of the record word of the tensor
product. -/
theorem cellHost_AH_cwOf : AH = cwOf Y N R' X E (cellWord_tensor Y N R' X E (UH) (UH)) :=
  appendIdx_cellWordEquiv Y N R' X E (UH) (UH)

/-- The coordinates of a record word along the reflexive identification are its coordinates. -/
theorem cwOf_refl_coords (U : Detectors.Alpha.AWords (LObjY)) :
    cwOf Y N R' X E (rfl : cellWord Y N R' X E U = cellWord Y N R' X E U) = cellWordEquiv Y N R' X E U :=
  Equiv.ext fun _ => rfl

include Pp in
/-- **The product of the realized host after its crossing with itself** at the base pair is `a` times the realization
of the self-passage followed by the unscaled product (Lemma 15.16). -/
theorem cellHostMul_comp_cross₀ (hSself : hostSelfCab Y Pp = (HRY).self)
    (pass : ∀ c, (Rn).OMap (cellHostWord Y N R' X E (UH) ++ [c]) ([c] ++ cellHostWord Y N R' X E (UH)))
    (hpass : ∀ b, pass (cw b) = cellHostWirePass Y N R' X E hK hO (WH) Pp b)
    (hs : ((HostY).self.map ≫ Mul₀Y).hom ∈ (EActY).actual) :
    RecordDatum.ocomp (RLaws) (cellHostMul Y N R' X E hK hO (WH))
        (RecordDatum.vcrossOf (RLaws) (cellHostE Y N R' X E hK hO (WH)) (cellHostE Y N R' X E hK hO (WH)) pass) =
      X.ι (WH).a_field.choose • RecordDatum.ocast (Rn) (cellWord_tensor Y N R' X E (UH) (UH)).symm rfl
        (realNat Y N R' X E hK hO ((HostY).self.map ≫ Mul₀Y) hs) := by
  have hself : (HostY).self.map.hom ∈ (EActY).actual := by
    exact (congrArg (fun f => f.hom ∈ (EActY).actual) (hSself.trans (selfHRY))).mp
      (hostSelfCab_actual Y (WH) Pp)
  have hSX : ((HRY).e ⊗ₘ (HRY).e) ≫ hostSelfCab Y Pp ≫ ((HRY).e ⊗ₘ (HRY).e) = (HostY).self.map := by
    refine (congrArg (fun S => ((HRY).e ⊗ₘ (HRY).e) ≫ S ≫ ((HRY).e ⊗ₘ (HRY).e))
      (hSself.trans (selfHRY))).trans ?_
    refine (congrArg (fun t => (t ⊗ₘ t) ≫ (HostY).self.map ≫ (t ⊗ₘ t)) (eHRY)).trans ?_
    refine (congrArg (fun t => t ≫ (HostY).self.map ≫ t) (MonoidalCategory.id_tensorHom_id (UH) (UH))).trans ?_
    exact (Category.id_comp _).trans (Category.comp_id _)
  have e0 := vcrossOf_cellHostE Y N R' X E hK hO (WH) Pp pass hpass
  have e2 := realNatAt_congr Y N R' X E hK hO hSX
    ((EActY).comp_mem (actual_tensorHom_cell Y (CellWordCode.he (WH)) (CellWordCode.he (WH)))
      ((EActY).comp_mem (hostSelfCab_actual Y (WH) Pp)
        (actual_tensorHom_cell Y (CellWordCode.he (WH)) (CellWordCode.he (WH))))) hself (AH) (AH)
  have e3 := ocomp_realNatAt Y N R' X E hK hO hself (CellWordCode.hmu (WH)) (AH) (AH)
    (cellWordEquiv Y N R' X E (UH))
  have e4 := (congrArg₂ (realNatAt Y N R' X E hK hO ((HostY).self.map ≫ Mul₀Y) hs) (cellHost_AH_cwOf Y N R' X E)
    (cwOf_refl_coords Y N R' X E (UH)).symm).trans
    (realNatAt_cwOf Y N R' X E hK hO _ hs (cellWord_tensor Y N R' X E (UH) (UH)) rfl)
  exact (congrArg (RecordDatum.ocomp (RLaws) (cellHostMul Y N R' X E hK hO (WH))) (e0.trans e2)).trans
    ((ocomp_smul_left _ _ _).trans (congrArg (X.ι (WH).a_field.choose • ·) (e3.trans e4)))

include Pp in
/-- **The braided-opposite product of the realized host at the base pair is a scaled crossed product**
(Lemmas 15.16 and 15.17, Lemma 15.17): when the record words of the two vacua are `[d, dᵛ, d, dᵛ]`,
the realizations of the native twist, of the self-passages of the vacua followed by their unscaled products and of
the identities of the vacua are natural, and `ξ c₁ c₂ = a`, the product of the host after its crossing with itself
is `ξ` times the crossed product, through the realized native twist, of `c₁` and `c₂` times the realized
self-passages of the vacua followed by their unscaled products. -/
theorem cellHost_crossedLaw_base (hSself : hostSelfCab Y Pp = (HRY).self)
    (pass : ∀ c, (Rn).OMap (cellHostWord Y N R' X E (UH) ++ [c]) ([c] ++ cellHostWord Y N R' X E (UH)))
    (hpass : ∀ b, pass (cw b) = cellHostWirePass Y N R' X E hK hO (WH) Pp b) {d : Fin (Rn).letters}
    (hHt : cellWord Y N R' X E (Ut) = [d, (Rn).dual d, d, (Rn).dual d])
    (hHf : cellWord Y N R' X E (Uf) = [d, (Rn).dual d, d, (Rn).dual d])
    (hH : cellHostWord Y N R' X E (UH) = [d, (Rn).dual d, d, (Rn).dual d, d, (Rn).dual d, d, (Rn).dual d])
    (hκ : (cellHostNativeTwist Y).hom ∈ (EActY).actual) (ht : (cellHostBlockSelfMul Y true).hom ∈ (EActY).actual)
    (hf : (cellHostBlockSelfMul Y false).hom ∈ (EActY).actual) (hNκ : CellNatural Y N R' X E (cellHostNativeTwist Y))
    (hNt : CellNatural Y N R' X E (cellHostBlockSelfMul Y true))
    (hNf : CellNatural Y N R' X E (cellHostBlockSelfMul Y false))
    (hN1 : ∀ b, CellNatural Y N R' X E (𝟙 ((VacY) b).alg.obj)) (ξ c₁ c₂ : X.L.K)
    (hξ : ξ * (c₁ * c₂) = X.ι (WH).a_field.choose) :
    RecordDatum.OCrossedHostLaw (RLaws) (a := [d, (Rn).dual d, d, (Rn).dual d])
      (b := [d, (Rn).dual d, d, (Rn).dual d]) hH ξ (cellHostE Y N R' X E hK hO (WH))
      (cellHostMul Y N R' X E hK hO (WH)) pass
      (RecordDatum.ocast (Rn) ((cellWord_tensor Y N R' X E (Uf) (Ut)).symm.trans (congrArg₂ (· ++ ·) hHf hHt))
        ((cellWord_tensor Y N R' X E (Ut) (Uf)).symm.trans (congrArg₂ (· ++ ·) hHt hHf))
        (realNat Y N R' X E hK hO (cellHostNativeTwist Y) hκ))
      (c₁ • RecordDatum.ocast (Rn)
        ((cellWord_tensor Y N R' X E (Ut) (Ut)).symm.trans (congrArg₂ (· ++ ·) hHt hHt)) hHt
        (realNat Y N R' X E hK hO (cellHostBlockSelfMul Y true) ht))
      (c₂ • RecordDatum.ocast (Rn)
        ((cellWord_tensor Y N R' X E (Uf) (Uf)).symm.trans (congrArg₂ (· ++ ·) hHf hHf)) hHf
        (realNat Y N R' X E hK hO (cellHostBlockSelfMul Y false) hf)) := by
  have hself : (HostY).self.map.hom ∈ (EActY).actual := by
    exact (congrArg (fun f => f.hom ∈ (EActY).actual) (hSself.trans (selfHRY))).mp
      (hostSelfCab_actual Y (WH) Pp)
  have hs := (EActY).comp_mem hself (CellWordCode.hmu (WH))
  have hc : (Chains.crossedMul (cellHostNativeTwist Y) (cellHostBlockSelfMul Y true)
      (cellHostBlockSelfMul Y false)).hom ∈ (EActY).actual := by
    exact (congrArg (fun f => f.hom ∈ (EActY).actual) (hostSelfMul₀_crossed Y)).mp hs
  have hp₁ := obimod_realNat Y N R' X E hK hO ((EActY).id_mem _) (hN1 true)
  have hp₂ := obimod_realNat Y N R' X E hK hO ((EActY).id_mem _) (hN1 false)
  have hs' := RecordDatum.obimod_ocast (cellWord_tensor Y N R' X E (Uf) (Ut)).symm
    (cellWord_tensor Y N R' X E (Ut) (Uf)).symm (obimod_realNat Y N R' X E hK hO (g := cellHostNativeTwist Y) hκ hNκ)
  have h₁' := RecordDatum.obimod_ocast (cellWord_tensor Y N R' X E (Ut) (Ut)).symm
    (rfl : cellWord Y N R' X E (Ut) = cellWord Y N R' X E (Ut))
    (obimod_realNat Y N R' X E hK hO (g := cellHostBlockSelfMul Y true) ht hNt)
  have h₂' := RecordDatum.obimod_ocast (cellWord_tensor Y N R' X E (Uf) (Uf)).symm
    (rfl : cellWord Y N R' X E (Uf) = cellWord Y N R' X E (Uf))
    (obimod_realNat Y N R' X E hK hO (g := cellHostBlockSelfMul Y false) hf hNf)
  have hm₁ := eq_of_heq ((heq_ocomp_realNat_idTensor Y N R' X E hK hO (cellHostBlockSelfMul Y true) ht).trans
    (RecordDatum.heq_ocast (cellWord_tensor Y N R' X E (Ut) (Ut)).symm
      (rfl : cellWord Y N R' X E (Ut) = cellWord Y N R' X E (Ut)) _).symm)
  have hm₂ := eq_of_heq ((heq_ocomp_realNat_idTensor Y N R' X E hK hO (cellHostBlockSelfMul Y false) hf).trans
    (RecordDatum.heq_ocast (cellWord_tensor Y N R' X E (Uf) (Uf)).symm
      (rfl : cellWord Y N R' X E (Uf) = cellWord Y N R' X E (Uf)) _).symm)
  have hsa := eq_of_heq ((heq_ocomp_idTensor_realNat Y N R' X E hK hO (cellHostNativeTwist Y) hκ
    (cellWord_tensor Y N R' X E (Uf) (Ut)).symm).trans (RecordDatum.heq_ocast
      (cellWord_tensor Y N R' X E (Uf) (Ut)).symm (cellWord_tensor Y N R' X E (Ut) (Uf)).symm _).symm)
  have hab := RecordDatum.ocrossedMul_of_absorb hp₁ hp₂ hs' h₁' h₂' hm₁ hm₂ hsa
  have hcr := heq_realNat_crossedMul Y N R' X E hK hO (cellHostNativeTwist Y) (cellHostBlockSelfMul Y true)
    (cellHostBlockSelfMul Y false) hκ ht hf hc
  refine RecordDatum.oCrossedHostLaw_smul (RLaws) hH hξ ?_
  refine (cellHostMul_comp_cross₀ Y N R' X E hK hO Pp hSself pass hpass hs).trans ?_
  refine congrArg (X.ι (WH).a_field.choose • ·) (eq_of_heq ?_)
  exact (RecordDatum.heq_ocast _ _ _).trans ((heq_of_eq (realNat_congr_hom Y N R' X E hK hO
    (hostSelfMul₀_crossed Y) hs hc)).trans (hcr.trans ((heq_of_eq hab).trans
      ((RecordDatum.heq_ocrossedMul_congr (RLaws) hHt hHf
        ((RecordDatum.heq_ocast _ _ _).trans (RecordDatum.heq_ocast _ _ _).symm)
        ((RecordDatum.heq_ocast _ _ _).trans (RecordDatum.heq_ocast _ _ _).symm)
        ((RecordDatum.heq_ocast _ _ _).trans (RecordDatum.heq_ocast _ _ _).symm)).trans
        (RecordDatum.heq_ocast _ _ _).symm))))

end RNatCell

end SymPlGH.Evaluation.Odd.Record
