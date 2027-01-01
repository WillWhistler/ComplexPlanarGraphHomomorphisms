module

public import SymPlGH.Core.CyclicCarrierHalfBraid
public import SymPlGH.Problem.CurrentFiveRailReturn
public import SymPlGH.Problem.Masked.MaskedClassCopyPlacement
public import SymPlGH.Problem.Masked.MaskedClassSelfCopy
public import SymPlGH.Problem.Native.NativeControlFieldExtension
public import SymPlGH.Problem.Native.NativeOriginalBankRoots
public import SymPlGH.Problem.Placed.PlacedChargedCarrierSupport

/-!
# The braid of the original masked class code

The five-rail return uses the paid class self-passage, the charged
rectangle, and the class COPY made from the two means. Its input
contour has the original charge on the middle carrier. The finite
ray bound survives the fixed extension supplying the normalizing root.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option Elab.async false

namespace SymPlGH.TwoSorted

open Matrix SymPlGH.CopyPartition SymPlGH.TwoSorted.MarkedRectangularOperator
open SymPlGH.TwoSorted.FieldReaderCycle (controlEmbedding controlEmbedding_complete)
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Classical Matrix Kronecker

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} {E : ExactFieldPresentation}
  (lift : P.field.K →+* E.K) (keep : ∀ z, E.complexEmbedding (lift z) = P.field.complexEmbedding z)

local notation "read" => P.field.complexEmbedding
local notation "readE" => E.complexEmbedding

include keep in
/-- Keep the same paid rectangular graph in an exact field extension. -/
theorem currentCodeMapBank_coefficientExtend_read {a b : ℕ} {X Y : Type} [Fintype X] [Fintype Y]
    {u : Fin a → Bool} {v : Fin b → Bool} {p : Fin a → R.PortCurrent} {q : Fin b → R.PortCurrent}
    {J : Matrix (Fin a → Fin l ⊕ Fin r) X ℂ} {K : Matrix (Fin b → Fin l ⊕ Fin r) Y ℂ}
    {T : Matrix Y X ℂ} (G : MarkedRectangularOperator R u v p q)
    (s : E.K) (live : s ≠ 0) (paid : G.table.map read = readE s • (K * T * Jᴴ)) :
    T ∈ (R.coefficientExtend lift).currentCodeMapBank u v p q J K := by
  refine ⟨G.coefficientExtend lift,s,live,?_⟩
  rw [table_coefficientExtend]
  have exactRead : (G.table.map lift).map readE = G.table.map read := by
    ext y x
    exact keep (G.table y x)
  exact exactRead.trans paid

include keep in
/-- The exact extension preserves the mirror reads on the original marks. -/
theorem MarkedMirrorPlacement.coefficientExtend_complexRead (M : MarkedMirrorPlacement R)
    (edge : ∀ a b, read (P.block a b ^ (M.period-1)) = star (read (P.block a b)))
    (left : ∀ m a, read (P.leftFields.get (M.leftLabel m) a) = star (read (P.leftFields.get m a)))
    (right : ∀ m b, read (P.rightFields.get (M.rightLabel m) b) = star (read (P.rightFields.get m b))) :
    let P₁ := P.coefficientExtend lift
    let M₁ := M.coefficientExtend lift
    (∀ a b, readE (P₁.block a b ^ (M₁.period-1)) = star (readE (P₁.block a b))) ∧
    (∀ m a, readE (P₁.leftFields.get (M₁.leftLabel m) a) = star (readE (P₁.leftFields.get m a))) ∧
    (∀ m b, readE (P₁.rightFields.get (M₁.rightLabel m) b) = star (readE (P₁.rightFields.get m b))) := by
  refine ⟨fun a b => ?_,fun m a => ?_,fun m b => ?_⟩
  · change readE (lift (P.block a b) ^ (M.period-1)) = star (readE (lift (P.block a b)))
    rw [← map_pow,keep,keep]
    exact edge a b
  · obtain ⟨m,rfl⟩ := (coefficientLeftLabel lift).surjective m
    change readE ((P.coefficientExtend lift).leftFields.get
      (coefficientLeftLabel lift (M.leftLabel ((coefficientLeftLabel lift).symm (coefficientLeftLabel lift m)))) a) = _
    rw [Equiv.symm_apply_apply,coefficientLeftLabel_get,coefficientLeftLabel_get,keep,keep]
    exact left m a
  · obtain ⟨m,rfl⟩ := (coefficientRightLabel lift).surjective m
    change readE ((P.coefficientExtend lift).rightFields.get
      (coefficientRightLabel lift (M.rightLabel ((coefficientRightLabel lift).symm (coefficientRightLabel lift m)))) b)
          = _
    rw [Equiv.symm_apply_apply,coefficientRightLabel_get,coefficientRightLabel_get,keep,keep]
    exact right m b

end SymPlGH.TwoSorted

namespace SymPlGH.TwoSorted.PlacedMaskedHadamardForm

open Matrix SymPlGH.CopyPartition SymPlGH.TwoSorted.MarkedRectangularOperator
open SymPlGH.TwoSorted.FieldReaderCycle (controlEmbedding controlEmbedding_complete)
open scoped Classical Matrix Kronecker

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P} {S : Finset (Fin q)}

local notation "read" => P.field.complexEmbedding
local notation "H" => (Matrix.of fun a b : Fin q => P.field.complexEmbedding (P.block a b))
local notation "site" => (fun _ : Fin 1 => true)
local notation "pins" => controlEmbedding q q
local notation "K" => physicalPinChart pins
local notation "Code" => Fin (Fintype.card (Fin q) / S.card)
local notation "neutral" => (0 : Fin 1 → R.PortCurrent)
local notation "charged" => (fun _ : Fin 1 => ((0,-1) : R.PortCurrent))
local notation "three" => fiveRailWord site site site

/-- The original numbered identity wire at right charge minus one. -/
theorem numbered_signed_wire (common : R.rightOrder = R.leftOrder)
    (periodic : ∀ a b, P.block a b ^ R.leftOrder = 1) (hadamard : Matrix.IsHadamard H)
    (positive : 0 < q) :
    (1 : Matrix (Fin q) (Fin q) ℂ) ∈ R.currentCodeMapBank site site charged charged K K := by
  let n := R.leftOrder - 1
  let G := classCarrierWire (R := R) common n (-1) (classCarrierWire_minusOneGrade common)
  let s := cyclicFineWireScale (P := P) R.leftOrder 1 n
  refine ⟨G,s,cyclicFineWireScale_ne_zero _ _ positive one_ne_zero n,?_⟩
  apply G.table_map_numberedSupport pins pins controlEmbedding_complete controlEmbedding_complete
  ext a b
  change read (G.table (pins a) (pins b)) = (read s • (1 : Matrix (Fin q) (Fin q) ℂ)) a b
  have h := classCarrierWire_table (R := R) common periodic hadamard n (-1)
    (classCarrierWire_minusOneGrade common) (.inr a) (.inr b)
  change G.table (pins a) (pins b) = if Sum.inr a = Sum.inr b ∧ shoreSide (.inr b : Fin q ⊕ Fin q) = true
    then s else 0 at h
  rw [h,Matrix.smul_apply,smul_eq_mul,Matrix.one_apply]
  by_cases same : a = b <;> simp [same,shoreSide]

/-- The same paid outer class self-passage satisfies the half-braid
through its original charge-one carrier. -/
theorem paidClass_chargedHalfBraid (A : PlacedMaskedHadamardForm R read S)
    (B : PlacedClassSelfPassage R A.numbering)
    (common : R.rightOrder = R.leftOrder) (periodic : ∀ a b, P.block a b ^ R.leftOrder = 1)
    (hadamard : Matrix.IsHadamard H) (M : MarkedMirrorPlacement R)
    (edge : ∀ a b, read (P.block a b ^ (M.period-1)) = star (read (P.block a b)))
    (left : ∀ m a, read (P.leftFields.get (M.leftLabel m) a) = star (read (P.leftFields.get m a)))
    (right : ∀ m b, read (P.rightFields.get (M.rightLabel m) b) = star (read (P.rightFields.get m b)))
    (finite : (ResidueBoundaryGadget.rays R (operatorContour three three)).Finite) :
    ProbeHalfBraid A.numbering.classSelfPassage A.numbering.chargedPassage A.numbering.chargedPassage := by
  let C := A.numbering
  let J := K * C.classInclusion
  let T := C.chargedPassage
  let V := C.classSelfPassage
  let s := A.classMean.scalar⁻¹
  let _ : Nonempty Code := ⟨C.referenceClass⟩
  have carrierIso := physicalPinChart_isometry pins
  have classIso : Jᴴ * J = 1 := by
    rw [show J = K*C.classInclusion from rfl,Matrix.conjTranspose_mul,
      Matrix.mul_assoc,← Matrix.mul_assoc Kᴴ,carrierIso,Matrix.one_mul,C.classInclusion_isometry]
  have bPositive : 0 < S.card := Finset.card_pos.mpr ⟨C.anchor.val,C.anchor.property⟩
  obtain ⟨E,ext,keepQbar,⟨conj,conjRead⟩,roots⟩ := P.field.exists_conjugateExtension_sqrtThrough q
  let lift := ext.toRingHom
  have keep (z : P.field.K) : E.complexEmbedding (lift z) = read z :=
    congrArg SymPlGH.Bridge.qbarComplexEmbedding (keepQbar z)
  let R₁ := R.coefficientExtend lift
  let M₁ := M.coefficientExtend lift
  obtain ⟨edge₁,left₁,right₁⟩ := MarkedMirrorPlacement.coefficientExtend_complexRead lift keep M edge left right
  obtain ⟨b,bRead⟩ := roots S.card (by simpa only [Fintype.card_fin] using S.card_le_univ)
  have bLive : b ≠ 0 := (map_ne_zero E.complexEmbedding).mp (bRead ▸ balancedCopyScale_ne_zero S.card bPositive)
  have invRead : E.complexEmbedding b⁻¹ = hadamardClassScale S := by
    rw [map_inv₀,bRead,hadamardClassScale,Fintype.card_coe,Complex.ofReal_inv]
  have liveS : s ≠ 0 := inv_ne_zero A.classMean.scalarLive
  let merge := A.classMean.rectangular.decoderProduct A.classMean.rectangular
  have mergeLive : lift s ^ 2 * b⁻¹ ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ ((map_ne_zero lift).mpr liveS)) (inv_ne_zero bLive)
  have mergePaid : (coordinateCopy (C := Code))ᴴ ∈ R₁.currentCodeMapBank (Fin.append site site) site
      (Fin.append neutral neutral) neutral (orderedProductChart J J) J := by
    apply currentCodeMapBank_coefficientExtend_read lift keep merge (lift s ^ 2 * b⁻¹) mergeLive
    rw [map_mul,map_pow,keep,invRead]
    exact A.classMean.table_map_classProduct C
  have copyPaid : coordinateCopy (C := Code) ∈ R₁.currentCodeMapBank site (Fin.append site site)
      neutral (Fin.append neutral neutral) J (orderedProductChart J J) := by
    simpa only [Matrix.conjTranspose_conjTranspose] using
      R₁.currentCodeMapBank_adjoint M₁ edge₁ left₁ right₁ conj conjRead mergePaid
  have classWire : (1 : Matrix Code Code ℂ) ∈ R₁.currentCodeMapBank site site neutral neutral J J := by
    apply currentCodeMapBank_coefficientExtend_read lift keep A.classMean.rectangular (lift s)
        ((map_ne_zero lift).mpr liveS)
    rw [keep,Matrix.mul_one,A.classMean.rectangular_table C,show J = K*C.classInclusion from rfl,
      Matrix.conjTranspose_mul]
    simp only [Matrix.mul_assoc]
    rfl
  have sameWord : (fun _ : Fin 2 => true) = Fin.append site site := by
    funext i
    fin_cases i <;> rfl
  have sameCurrent : (0 : Fin 2 → R.PortCurrent) = Fin.append neutral neutral := by
    funext i
    fin_cases i <;> rfl
  let exchange := (B.operator : MarkedRectangularOperator R (fun _ : Fin 2 => true)
    (fun _ : Fin 2 => true) 0 0).castWordsAndCurrents sameWord sameWord sameCurrent sameCurrent
  have selfPaid : V ∈ R₁.currentCodeMapBank (Fin.append site site) (Fin.append site site)
      (Fin.append neutral neutral) (Fin.append neutral neutral) (orderedProductChart J J)
          (orderedProductChart J J) := by
    apply currentCodeMapBank_coefficientExtend_read lift keep exchange (lift B.scalar)
        ((map_ne_zero lift).mpr B.scalarLive)
    rw [show exchange.table = B.operator.table from table_castWordsAndCurrents _ _ _ _ _,keep]
    exact B.readback
  let z := (A.charged.scalar * (S.card : P.field.K)⁻¹)⁻¹
  have sizeLive : (S.card : P.field.K) ≠ 0 := (map_ne_zero read).mp (by
    rw [map_natCast]
    exact Nat.cast_ne_zero.mpr bPositive.ne')
  have zLive := inv_ne_zero (mul_ne_zero A.charged.scalarLive (inv_ne_zero sizeLive))
  have carrierPaid : T ∈ R₁.currentCodeMapBank (Fin.append site site) (Fin.append site site)
      (Fin.append neutral charged) (Fin.append charged neutral) (orderedProductChart J K)
          (orderedProductChart K J) := by
    apply currentCodeMapBank_coefficientExtend_read lift keep A.charged.orderedPassage (lift z)
        ((map_ne_zero lift).mpr zLive)
    rw [keep]
    exact A.charged.orderedPassage_table C A.form hadamard
  have hostWire : (1 : Matrix (Fin q) (Fin q) ℂ) ∈ R₁.currentCodeMapBank site site charged charged K K := by
    obtain ⟨G,t,live,table⟩ := numbered_signed_wire common periodic hadamard (Fin.pos C.anchor.val)
    apply currentCodeMapBank_coefficientExtend_read lift keep G (lift t) ((map_ne_zero lift).mpr live)
    simpa only [keep] using table
  let ξ : Fin q → ℂ := Pi.single C.anchor.val 1
  have ξLive : ξ ≠ 0 := by
    intro dead
    have atPin := congrFun dead C.anchor.val
    simp [ξ] at atPin
  have point (i : Code) : passageBlock T i i *ᵥ ξ = ξ := by
    rw [show ξ = Pi.single C.anchor.val 1 from rfl,Matrix.mulVec_single_one]
    funext a
    change passageBlock T i i a C.anchor.val = ξ a
    rw [C.chargedPassage_at_mask A.form hadamard i i a C.anchor.val C.anchor.property,ite_eq_left rfl]
    simp [ξ,Matrix.one_apply,Pi.single_apply]
  have selfLaws := C.classSelfPassage_copyAndUnits A.form hadamard A.classSupport B.isometry B.coisometry
  have chargedLaws := C.chargedPassage_copyNatural A.form hadamard
  have chargedUnitary := C.chargedPassage_unitary A.form hadamard
  exact R₁.probeHalfBraid_of_currentHost classIso classIso carrierIso V T T B.isometry B.coisometry
    chargedUnitary.2 chargedUnitary.2 selfLaws.1 selfLaws.2.2.1 chargedLaws.1 chargedLaws.1 selfLaws.2.2.2.2
    ξ ξLive point point selfPaid carrierPaid carrierPaid copyPaid copyPaid classWire classWire hostWire
    M₁ edge₁ left₁ right₁ conj conjRead (ResidueBoundaryGadget.finite_rays_coefficientExtend lift finite)

end SymPlGH.TwoSorted.PlacedMaskedHadamardForm
