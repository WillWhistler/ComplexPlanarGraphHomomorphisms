module

public import SymPlGH.Problem.NativePacket.NativePacketOwnerPayment
public import SymPlGH.Problem.Native.NativeLiteralFilledBend
public import SymPlGH.Problem.Native.NativeFilledCompletionRead

/-!
# Pay the selected inverse on the original packet cut

Turning the host recovers the marked reader without changing the
auxiliary current row. The original bank length contributes exactly
one fixed field unit to the payment.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.NativeBankShoreData

open SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted.MarkedOwnerCut SymPlGH.TwoSorted.MarkedRectangularOperator
open scoped Matrix Kronecker

variable {l r n : ℕ} {P : Presentation l r} {R : ResiduePalette P} {embed : P.field.K →+* ℂ}
  {I : Type} [Fintype I] [DecidableEq I] {side oppositeSide : Bool}
  {colour oppositeColour : I ↪ Fin l ⊕ Fin r}
  {C : NativeUniformCodeModel R side colour embed} (D : NativeBankShoreData C)

local notation "Colour" => Fin l ⊕ Fin r
local notation "Atom" => Fin C.split.blockCount
local notation "pins" => physicalChannelNumbering colour
local notation "α" => C.codeAtomLength D.root
local notation "Id" => (1 : Matrix I I ℂ)

set_option backward.isDefEq.respectTransparency.types false in
/-- The selected bank occupies its original ordered packet cut. -/
def labelPacketCut (x : D.Label) : NativePacketCut R embed (neutralChannelWord side) 0 Atom :=
  (D.labelChart x).2.packetCut (D.labelCut x) (D.literalLabelIdentity x)

set_option backward.isDefEq.respectTransparency.types false in
/-- Reading in physical order recovers exactly the original selected chart. -/
theorem labelPacketCut_chart (x : D.Label) : (D.labelPacketCut x).chart =
    C.physicalCarriedAtomChart x.selected.representative D.root := by
  let J := C.physicalCarriedAtomChart x.selected.representative D.root
  let num := (bankCut side).numbering Colour
  change (J.submatrix num id).submatrix num.symm id = J
  ext a i
  change J (num (num.symm a)) i = J a i
  rw [num.apply_symm_apply]

namespace FilledReaderCurrent

variable {u : Fin n → Bool} {p : Fin n → R.PortCurrent} {X : Type} [Fintype X] [DecidableEq X]
  {A : NativePacketCut R embed u p X} {pass : Matrix (X × I) (I × X) ℂ} {ψ : X → ℂ}
  {D} (F : D.FilledReaderCurrent pass ψ)

set_option backward.isDefEq.respectTransparency.types false in
/-- The literal recut and the original selected projector pay the
completion on any source-one target current row. -/
def packetCompletionOfResponse
    {probe : CheckerboardEncoderControl R oppositeSide oppositeColour embed}
    {source : PlacedCheckerboardSource R side oppositeSide colour oppositeColour embed}
    (T : D.InverseBankVacuum probe (ActualCurrentBank.label F.placed) source)
    (U : Matrix Atom Atom ℂ)
    (comparison : C.carriedAtomProbeChart T.inverse.selected.representative D.root * U = F.completionInverseChart)
    (G : MarkedRectangularOperator R (fun _ : Fin 1 => side) (Fin.snoc u side) 0 (Fin.snoc p 0))
    (s : P.field.Kˣ) (amplitude : ℂ)
    (read : (G.table.submatrix (fun (t,z) => Fin.snoc t (colour z)) (singleHostNumbering colour)).map embed =
      (embed (s : P.field.K) * (A.gauge : ℂ) * amplitude) •
        ((A.chart ⊗ₖ Id) * filledReaderResponse pass ψ)) :
    (D.labelPacketCut T.inverse).PaidMap A (amplitude • (F.completionTable * Uᴴ)) where
  placed := T.inverse.selected.projector.series (G.filledCompletionCutWithCurrents D.control.mirror)
  scale := s * T.inverse.selected.projectorScale * D.atomSizeUnit
  read := by
    let P₀ := T.inverse.selected.projector
    let w := T.inverse.selected.projectorScale
    let K := C.carriedAtomProbeChart T.inverse.selected.representative D.root
    let H := P₀.series (G.filledCompletionCutWithCurrents D.control.mirror)
    let M := amplitude • (F.completionTable * Uᴴ)
    let κ := (A.gauge : ℂ) * α
    let output : (Fin n → Colour) ↪ (Fin n → Colour) := Function.Embedding.refl _
    let gain := embed (s : P.field.K) * (A.gauge : ℂ) * amplitude
    have iso : Kᴴ * K = 1 := C.carriedAtomProbeChart_isometry _ T.inverse.selected.iso
      T.inverse.selected.coiso D.root
    have projected : (P₀.table.submatrix pins pins).map embed = embed (w : P.field.K) • (K * Kᴴ) :=
      T.inverse.selected.projectorRead_numbered
    have body : ((G.filledCompletionCutWithCurrents D.control.mirror).table.submatrix output pins).map embed =
        gain • (A.chart * (filledReaderFactor pass ψ)ᵀ) := by
      ext t ⟨x,z⟩
      change embed ((G.filledCompletionCutWithCurrents D.control.mirror).table t ![colour x,colour z]) =
        gain * (A.chart * (filledReaderFactor pass ψ)ᵀ) t (x,z)
      rw [G.table_filledCompletionCutWithCurrents _ embed D.control.edge D.control.left D.control.right]
      have values := congrArg (fun V : Matrix ((Fin n → Colour) × I) I ℂ => V (t,z) x) read
      refine values.trans (congrArg (gain * ·) ?_)
      simp only [Matrix.mul_apply,Fintype.sum_prod_type,Matrix.kronecker_apply,Matrix.one_apply,
        mul_ite,mul_one,mul_zero,ite_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,ite_true]
      rfl
    have numbered : (H.table.submatrix output pins).map embed =
        embed ((s * w : P.field.Kˣ) : P.field.K) • (κ • (A.chart * M * Kᴴ)) := by
      rw [show H = P₀.series (G.filledCompletionCutWithCurrents D.control.mirror) from rfl,
        table_series_submatrix _ _ _ _ _ (physicalChannelNumbering_complete colour D.control.complete),
        Matrix.map_mul,body,projected,Matrix.smul_mul,Matrix.mul_smul,smul_smul]
      have kept : (A.chart * (filledReaderFactor pass ψ)ᵀ) * (K * Kᴴ) =
          α • (A.chart * (F.completionTable * Uᴴ) * Kᴴ) := by
        rw [← Matrix.mul_assoc, Matrix.mul_assoc A.chart,
          F.completion_ambient_on_inverse K U comparison iso, Matrix.mul_smul, Matrix.smul_mul]
      rw [kept,smul_smul,show M = amplitude • (F.completionTable * Uᴴ) from rfl,
        Matrix.mul_smul,Matrix.smul_mul,smul_smul,smul_smul,Units.val_mul,map_mul]
      congr 1
      dsimp only [gain,κ]
      ring
    have outputId : physicalPinChart output = (1 : Matrix (Fin n → Colour) (Fin n → Colour) ℂ) := by
      ext t z
      change (if t = z then (1 : ℂ) else 0) = _
      rw [Matrix.one_apply]
    have full := H.table_map_numberedSupport pins output (physicalChannelNumbering_complete colour D.control.complete)
      (fun a _ => ⟨a,rfl⟩) embed _ _ numbered
    rw [outputId,Matrix.one_mul,Matrix.smul_mul,smul_smul] at full
    have payment : (D.labelPacketCut T.inverse).multiplier A (s*w*D.atomSizeUnit) =
        embed ((s*w : P.field.Kˣ) : P.field.K) * κ := by
      change embed ((s*w*D.atomSizeUnit : P.field.Kˣ) : P.field.K) *
        ((A.gauge / D.labelGauge : ℂˣ) : ℂ) = _
      rw [Units.val_div_eq_div_val]
      change embed ((s*w*D.atomSizeUnit : P.field.Kˣ) : P.field.K) * ((A.gauge : ℂ) / α) = _
      rw [Units.val_mul,map_mul,← D.labelGauge_sq]
      change _ * (α * α) * ((A.gauge : ℂ) / α) = _
      dsimp only [κ]
      field_simp [C.atomChartLength_live D.root]
    change H.table.map embed = (D.labelPacketCut T.inverse).multiplier A (s*w*D.atomSizeUnit) •
      (A.chart * M * (D.labelPacketCut T.inverse).chartᴴ)
    rw [payment,D.labelPacketCut_chart]
    simp only [NativeUniformCodeModel.physicalCarriedAtomChart, Matrix.conjTranspose_mul, Matrix.mul_assoc]
    simpa only [Matrix.mul_assoc] using full

end FilledReaderCurrent
end SymPlGH.TwoSorted.NativeBankShoreData
