module

public import SymPlGH.Core.CyclicCarrierPowers
public import SymPlGH.Core.CarrierPassageChartLaws
public import SymPlGH.Core.CarrierPassageUnitChart
public import SymPlGH.Core.ChargedCarrierDiagonalSupport
public import SymPlGH.Core.DoubleHadamardChargedBlockLaws
public import SymPlGH.Core.DoubleHadamardNeutralPassage
public import SymPlGH.Core.HadamardClassIncidencePassage
public import SymPlGH.Problem.Masked.MaskedChargedPassageLaws

/-!
# The source transport in the original class charts

Transporting the charged passage across the original normalized
Hadamard source retains its explicit row gauge. On the neutral
carrier blocks the gauge cancels in the adjoint product.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.TwoSorted.MaskedDoubleHadamardForm

open Matrix SymPlGH.CopyPartition
open scoped Classical Matrix Kronecker

variable {I : Type} [Fintype I] [DecidableEq I]
  {H : Matrix I I ℂ} {S : Finset I} {C : MaskedHadamardClassNumbering H S}
  (F : MaskedDoubleHadamardForm C)

/-- The width of one column class. -/
abbrev Width := Fin (Fintype.card I / S.card)
local notation "Code" => Width (I := I) (S := S)
local notation "Rows" => Code × S

/-- The unitary interaction in the original numbering. -/
def normalizedSource (H : Matrix I I ℂ) : Matrix I I ℂ :=
  hadamardClassScale I • H

private def originalGauge (C : MaskedHadamardClassNumbering H S) : Rows → ℂ :=
  fun a => H (C.row.symm a) C.anchor.val

include F in
private theorem source_in_productChart :
    (normalizedSource H).submatrix C.row.symm C.column.symm =
      Matrix.diagonal (originalGauge C) * doubleHadamardSource F.rowFactor F.columnFactor := by
  have size : Fintype.card I = Fintype.card Rows := Fintype.card_congr C.row
  have scale : hadamardClassScale I = hadamardClassScale Rows := by
    simp only [hadamardClassScale,size]
  ext a b
  rw [Matrix.diagonal_mul]
  change hadamardClassScale I * H (C.row.symm a) (C.column.symm b) =
    H (C.row.symm a) C.anchor.val *
      (hadamardClassScale Rows * (F.rowFactor a.2 a.1 b.1 * F.columnFactor b.1 a.2 b.2))
  rw [F.exactValue (C.row.symm a) (C.column.symm b),C.row.apply_symm_apply,C.column.apply_symm_apply,scale]
  ring

include F in
private theorem chargedBlock_transport_read (hadamard : H.IsHadamard) (i j : Code) :
    (passageBlock (transportCodePassage (normalizedSource H) C.chargedPassage) j i).submatrix
        C.row.symm C.row.symm =
      Matrix.diagonal (originalGauge C) *
        passageBlock (hadamardClassCodePassage (fun l => (F.rowFactor l).map star)) j i *
          (Matrix.diagonal (originalGauge C))ᴴ := by
  let G := Matrix.diagonal (originalGauge C)
  let U := doubleHadamardSource F.rowFactor F.columnFactor
  let B := doubleHadamardChargedBlock F.rowFactor F.columnFactor i j
  have left :
      (passageBlock (transportCodePassage (normalizedSource H) C.chargedPassage) j i).submatrix
          C.row.symm C.row.symm = (G * U) * B * (G * U)ᴴ := by
    rw [transportCodePassage_block]
    calc
      _ = (normalizedSource H).submatrix C.row.symm C.column.symm *
          (passageBlock C.chargedPassage j i).submatrix C.column.symm C.column.symm *
            ((normalizedSource H).submatrix C.row.symm C.column.symm)ᴴ := by
        rw [Matrix.conjTranspose_submatrix,Matrix.submatrix_mul_equiv,Matrix.submatrix_mul_equiv]
      _ = _ := by
        rw [F.source_in_productChart,C.chargedPassage_block F hadamard]
        congr 2
        ext a b
        simp [B]
  let word : Matrix (Rows × Code) (Code × Rows) ℂ :=
    Matrix.of fun a b => doubleHadamardChargedBlock F.rowFactor F.columnFactor b.1 a.2 a.1 b.2
  have formula := transportCodePassage_doubleHadamard_read F.rowFactor F.columnFactor
    F.rowHadamard F.columnHadamard word (fun _ _ => rfl)
  have inChart : U * B * Uᴴ =
      passageBlock (hadamardClassCodePassage (fun l => (F.rowFactor l).map star)) j i := by
    rw [← formula,transportCodePassage_block]
    rfl
  rw [left,← inChart,Matrix.conjTranspose_mul]
  simp only [G,Matrix.mul_assoc]

include F in
private theorem chargedSourceTransport_slice (hadamard : H.IsHadamard) (a b : Rows) :
    carrierCodePassageBlock (transportCodePassage (normalizedSource H) C.chargedPassage)
        (C.row.symm a) (C.row.symm b) =
      (originalGauge C a * star (originalGauge C b)) •
        carrierCodePassageBlock (hadamardClassCodePassage (fun l => (F.rowFactor l).map star)) a b := by
  let L := transportCodePassage (normalizedSource H) C.chargedPassage
  let B := hadamardClassCodePassage (fun l => (F.rowFactor l).map star)
  ext i j
  have entry := congrFun (congrFun (F.chargedBlock_transport_read hadamard j i) a) b
  rw [Matrix.diagonal_conjTranspose,Matrix.mul_diagonal,Matrix.diagonal_mul] at entry
  change L (C.row.symm a,i) (j,C.row.symm b) = _
  change L (C.row.symm a,i) (j,C.row.symm b) =
    (originalGauge C a * B (a,i) (j,b)) * star (originalGauge C b) at entry
  rw [entry]
  change _ = (originalGauge C a * star (originalGauge C b)) * B (a,i) (j,b)
  ring

private theorem originalGauge_phase (hadamard : H.IsHadamard) (a b : Rows) :
    star (originalGauge C a * star (originalGauge C b)) *
      (originalGauge C a * star (originalGauge C b)) = 1 := by
  have unit (x : Rows) : star (originalGauge C x) * originalGauge C x = 1 :=
    Unitary.star_mul_self_of_mem (hadamard.apply_mem _ _)
  simp only [star_mul,star_star]
  calc
    _ = (star (originalGauge C a) * originalGauge C a) *
        (star (originalGauge C b) * originalGauge C b) := by ring
    _ = _ := by rw [unit,unit,mul_one]

/-- The neutral passage through the other shore, in fine-row and
class coordinates. The two oriented class axes retain their order. -/
theorem neutralSourceTransport_in_productChart (hadamard : H.IsHadamard) :
    (neutralCodePassage (transportCodePassage (normalizedSource H) C.chargedPassage)).submatrix
        (fun a : Rows × Code => (C.row.symm a.1,a.2))
        (fun b : Code × Rows => (b.1,C.row.symm b.2)) =
      hadamardClassCodePassage (fun l => (F.rowFactor l).map star) := by
  let L := transportCodePassage (normalizedSource H) C.chargedPassage
  let B := hadamardClassCodePassage (fun l => (F.rowFactor l).map star)
  have neutral : neutralCodePassage B = B :=
    neutralCodePassage_hadamardClassCodePassage _ (fun l => hadamard_conjEntries (F.rowHadamard l))
  change (neutralCodePassage L).submatrix _ _ = B
  rw [← neutral]
  ext ⟨a,i⟩ ⟨j,b⟩
  let t := originalGauge C a * star (originalGauge C b)
  let K := carrierCodePassageBlock B a b
  change ((carrierCodePassageBlock L (C.row.symm a) (C.row.symm b))ᴴ *
    carrierCodePassageBlock L (C.row.symm a) (C.row.symm b)) i j = (Kᴴ*K) i j
  rw [F.chargedSourceTransport_slice hadamard,Matrix.conjTranspose_smul,Matrix.mul_smul,Matrix.smul_mul,smul_smul]
  have atT : t * star t = 1 := (mul_comm t (star t)).trans (originalGauge_phase hadamard a b)
  change ((t * star t) • (Kᴴ*K)) i j = _
  rw [atT,one_smul]

include F in
/-- On the opposite shore each coefficient is a phase times the
projection in its explicit fine-class chart. The original charged
passage therefore has normal coefficients and magic supports. -/
theorem chargedSourceTransport_support (hadamard : H.IsHadamard) :
    let M := carrierCodePassageBlock (transportCodePassage (normalizedSource H) C.chargedPassage)
    (∀ a b, (M a b)ᴴ * M a b = M a b * (M a b)ᴴ) ∧
      CheckerboardBlockProjections (carrierSupportPassage M) := by
  let U := normalizedSource H
  let T := C.chargedPassage
  let L := transportCodePassage U T
  let K := hadamardClassCodePassage (fun l => (F.rowFactor l).map star)
  let _ : Nonempty I := ⟨C.anchor.val⟩
  have u := normalizedHadamard_unitary H hadamard
  have t := C.chargedPassage_unitary F hadamard
  have iso : Lᴴ * L = 1 := transportCodePassage_isometry U T u.1 u.2 t.1
  have coiso : L * Lᴴ = 1 := transportCodePassage_coisometry U T u.1 u.2 t.2
  apply carrierSupport_of_unchangedSquareGrams L iso coiso
  intro x y
  let a := C.row x
  let b := C.row y
  let B := carrierCodePassageBlock K a b
  let z := originalGauge C a * star (originalGauge C b)
  have source : carrierCodePassageBlock L x y = z • B := by
    have h := F.chargedSourceTransport_slice hadamard a b
    rwa [show C.row.symm a = x from C.row.symm_apply_apply x,
      show C.row.symm b = y from C.row.symm_apply_apply y] at h
  have neutral : neutralCodePassage K = K :=
    neutralCodePassage_hadamardClassCodePassage _ (fun l => hadamard_conjEntries (F.rowHadamard l))
  have bGram : Bᴴ * B = B := congrArg (fun Q => carrierCodePassageBlock Q a b) neutral
  have adj : Bᴴ = B := by
    rw [← bGram,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose]
  have idem : B*B = B := by simpa only [adj] using bGram
  have zUnit : star z * z = 1 := originalGauge_phase hadamard a b
  have twoUnit : star (z*z) * (z*z) = 1 := by
    rw [star_mul]
    calc
      _ = (star z * z) * (star z * z) := by ring
      _ = 1 := by rw [zUnit,mul_one]
  have gram (s : ℂ) (h : star s * s = 1) : (s • B)ᴴ * (s • B) = B := by
    rw [Matrix.conjTranspose_smul,Matrix.smul_mul,Matrix.mul_smul,smul_smul,h,one_smul,bGram]
  have square : (z • B) * (z • B) = (z*z) • B := by
    simp only [Matrix.smul_mul,Matrix.mul_smul,smul_smul,idem]
  dsimp only
  first | rw [source,square,gram _ twoUnit,gram _ zUnit] | (rw [source]; dsimp only; rw [square, gram _ twoUnit, gram _ zUnit])

include F in
/-- Across the fine carrier of the opposite shore, the normalized
neutral passage exchanges its two indices literally. -/
theorem fineCarrier_exchange (hadamard : H.IsHadamard) :
    let N := (neutralCodePassage (transportCodePassage (normalizedSource H) C.chargedPassage)).submatrix
      (fun a : Rows × Code => (C.row.symm a.1,a.2)) (fun b : Code × Rows => (b.1,C.row.symm b.2))
    let J : Matrix Rows S ℂ := hadamardClassIncidence
    let Id : Matrix Code Code ℂ := 1
    (Jᴴ ⊗ₖ Id) * N * (Id ⊗ₖ J) = coordinateCodeExchange := by
  let _ : Nonempty Code := ⟨C.referenceClass⟩
  dsimp only
  rw [F.neutralSourceTransport_in_productChart hadamard]
  exact hadamardClassCodePassage_compressClassIncidence _ (fun l => hadamard_conjEntries (F.rowHadamard l))

end SymPlGH.TwoSorted.MaskedDoubleHadamardForm
