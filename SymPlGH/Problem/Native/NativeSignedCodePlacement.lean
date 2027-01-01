module

public import SymPlGH.Problem.Native.NativeSignedCodeGenerators
public import SymPlGH.Problem.NativeCheckerboard.NativeCheckerboardMixedRestriction
public import SymPlGH.Problem.Numbered.NumberedCarrierPassage
public import SymPlGH.Problem.Marked.MarkedChartSewing

/-!
# Place the maximal code passage at the original signed cut

Only the original occupied projector and the same-shore cable are
used. The genuine inverse crosses the same code in the direction
used by the owner reference.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.NativeUniformCodeModel

open SymPlGH CopyPartition SymPlGH.TwoSorted.MarkedRectangularOperator Matrix
open scoped Matrix Kronecker

variable {l r b : ℕ} {P : Presentation l r} {R : ResiduePalette P} {emb : P.field.K →+* ℂ}
  {I X : Type} [Fintype I] [DecidableEq I] [Nonempty I] [Fintype X] [DecidableEq X] [Nonempty X]
  {side : Bool} {colour : I ↪ Fin l ⊕ Fin r} {word : Fin b → Bool} {p : Fin b → R.PortCurrent}
  (Q : NativeUniformCodeModel R side colour emb)
  {A : NativePacketCut R emb word p X} (W : NativePacketPassage A side colour)
  (control : CheckerboardEncoderControl R side colour emb)

local notation "Colour" => Fin l ⊕ Fin r
local notation "Atom" => Fin Q.split.blockCount
local notation "host" => neutralChannelWord side
local notation "site" => (fun _ : Fin 1 => side)
local notation "neutral" => (0 : Fin 1 → R.PortCurrent)
local notation "H" => (control.hostPacketCut.tensor control.hostPacketCut)

variable (root : Fin Q.split.blockCount)

local notation "J" => Q.codeAtomProbeChart root
local notation "L" => restrictProbePassage J W.sameShoreEnd

private theorem productChart_compose {a b : ℕ} {U V Y Z : Type} [Fintype U] [Fintype V]
    (P : Matrix (Fin a → Colour) U ℂ) (Q : Matrix (Fin b → Colour) V ℂ)
    (S : Matrix U Y ℂ) (T : Matrix V Z ℂ) :
    orderedProductChart P Q * (S ⊗ₖ T) = orderedProductChart (P * S) (Q * T) := by
  unfold orderedProductChart
  change (P ⊗ₖ Q).submatrix (Fin.appendEquiv a b).symm (Equiv.refl (U × V)) *
    (S ⊗ₖ T).submatrix (Equiv.refl (U × V)) id = _
  rw [Matrix.submatrix_mul_equiv,← Matrix.mul_kronecker_mul]

include W control in
/-- The native code is crossed on the original signed old
word. Its product, COPY and selected point use the very same
matrix and original physical charts. -/
theorem exists_paidSignedCodePassage
    (finite : (ResidueBoundaryGadget.rays R (operatorContour host host)).Finite)
    (line : ∀ a, Q.split.codeAtom a *ᵥ (1 : I → ℂ) = if a = root then 1 else 0) :
    ∃ (K : NativePacketCut R emb (Fin.append site site) (Fin.append neutral neutral) Atom),
      K.chart = Q.physicalCodeAtomProbeChart root ∧ K.gauge = 1 ∧
      Nonempty ((K.tensor A).PaidMap (A.tensor K) Lᴴ) ∧
      MatrixPassNatural (successiveCablePassage Lᴴ Lᴴ) Lᴴ (coordinateCopy (C := Atom))ᴴ ∧
      MatrixPassNatural Lᴴ (successiveCablePassage Lᴴ Lᴴ) (coordinateCopy (C := Atom)) ∧
      MatrixPassNatural unitCarrierPassage Lᴴ (Matrix.of fun (i : Atom) (_ : Unit) => if i = root then 1 else 0) ∧
      let u := Matrix.of (fun (_ : Atom) (_ : Unit) => (1 : ℂ))
      MatrixPassNatural unitCarrierPassage Lᴴ u ∧ MatrixPassNatural Lᴴ unitCarrierPassage uᴴ := by
  obtain ⟨G,s,sLive,readG⟩ := Q.exists_nativeCodeAtomProbeIdentity control.complete root
  have word : Fin.append site site = host := by funext i; fin_cases i <;> rfl
  have zero : Fin.append neutral neutral = (0 : Fin 2 → R.PortCurrent) := by funext i; fin_cases i <;> rfl
  let K : NativePacketCut R emb (Fin.append site site) (Fin.append neutral neutral) Atom :=
    ⟨Q.physicalCodeAtomProbeChart root,Q.physicalCodeAtomProbeChart_isometry root,1,
      G.castWordsAndCurrents word.symm word.symm zero.symm zero.symm,Units.mk0 s sLive,
      by rw [table_castWordsAndCurrents]; exact readG⟩
  have occ : K.chart = (H).chart * J := by
    change Q.physicalCodeAtomProbeChart root =
      orderedProductChart (physicalPinChart (singleHostNumbering colour))
        (physicalPinChart (singleHostNumbering colour)) * J
    rw [← physicalPinChart_returnAppendPins,← physicalChannelNumbering_append]
    rfl
  let old := W.sameShoreEndPaid control
  let S := (A.tensor H).chart
  let T := ((H).tensor A).chart
  let S' := (A.tensor K).chart
  let T' := (K.tensor A).chart
  let brackets := (A.tensor K).projector
  let raw := brackets.series old.placed
  let pay := old.scale * (A.tensor K).projectorScale
  have ratio : (A.tensor H).multiplier ((H).tensor A) old.scale = emb (old.scale : P.field.K) := by
    change emb (old.scale : P.field.K) * (↑((1*1*A.gauge) / (A.gauge*(1*1))) : ℂ) = _
    simp
  have exactRead : old.placed.table.map emb = emb (old.scale : P.field.K) • (T * W.sameShoreEnd * Sᴴ) :=
    old.read.trans (by rw [ratio])
  have before : S' = S * ((1 : Matrix X X ℂ) ⊗ₖ J) := by
    change orderedProductChart A.chart K.chart = orderedProductChart A.chart (H).chart * _
    rw [occ,productChart_compose,Matrix.mul_one]
  have after : T * (J ⊗ₖ (1 : Matrix X X ℂ)) = T' := by
    change orderedProductChart (H).chart A.chart * _ = orderedProductChart K.chart A.chart
    rw [occ,productChart_compose,Matrix.mul_one]
  have between : Sᴴ * S' = (1 : Matrix X X ℂ) ⊗ₖ J := by
    rw [before,← Matrix.mul_assoc,(A.tensor H).isometry,Matrix.one_mul]
  have slide := restrictProbePassage_slide J W.sameShoreEnd
    (restrictProbePassage_block_slide J (Q.codeAtomProbeChart_isometry root) W.sameShoreEnd
      (Q.signedMatrixEnd_keeps_code W control root finite))
  have table : raw.table.map emb = emb (pay : P.field.K) • (T' * L * S'ᴴ) := by
    change (brackets.series old.placed).table.map emb = _
    rw [table_map_series,exactRead,(A.tensor K).projectorRead,Matrix.smul_mul,Matrix.mul_smul,smul_smul,
      Units.val_mul,map_mul]
    apply congrArg ((emb (old.scale : P.field.K) * emb ((A.tensor K).projectorScale : P.field.K)) • ·)
    calc
      _ = T * (W.sameShoreEnd * (Sᴴ * S')) * S'ᴴ := by
        simp only [Matrix.mul_assoc]
        rfl
      _ = _ := by rw [between,slide,← Matrix.mul_assoc T,after]
  have unitRatio : (A.tensor K).multiplier (K.tensor A) pay = emb (pay : P.field.K) := by
    change emb (pay : P.field.K) * (↑((1*A.gauge) / (A.gauge*1)) : ℂ) = _
    simp
  let forward : (A.tensor K).PaidMap (K.tensor A) L := ⟨raw,pay,by rw [unitRatio]; exact table⟩
  have adjGauge : emb (1 : P.field.K) =
      star (((K.tensor A).gauge / (A.tensor K).gauge : ℂˣ) : ℂ) *
        (((K.tensor A).gauge / (A.tensor K).gauge : ℂˣ) : ℂ) := by
    change emb (1 : P.field.K) =
      star (↑((1*A.gauge) / (A.gauge*1)) : ℂ) * (↑((1*A.gauge) / (A.gauge*1)) : ℂ)
    simp
  let inverse := forward.adjointOfGauge control.mirror control.conjugate control.compatible
    control.edge control.left control.right 1 adjGauge
  have laws := Q.signedCodeEnd_copy W control root finite
  exact ⟨K,rfl,rfl,⟨inverse⟩,laws.1,laws.2,Q.signedCodeEnd_point W control root finite line,
    Q.signedCodeEnd_unit W control root finite⟩

end SymPlGH.TwoSorted.NativeUniformCodeModel
