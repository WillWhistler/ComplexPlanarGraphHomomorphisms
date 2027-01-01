module

public import SymPlGH.Problem.Native.NativeMarkedSourceOneWrap
public import SymPlGH.Problem.Native.NativeBankEntryPlacement
public import SymPlGH.Problem.NativePacket.NativePacketCompletionPay
public import SymPlGH.Problem.Native.NativeBankPathPacket

/-!
# A placed vacuum on a cut and the paid insertion of two vacua

Lemma 14.20 (`E_X(x) := ω ⊗ x ⊗ ω`) and Section 14 (the
identity currents and their vacua). A normalized vector of an occupied cut whose physical state is placed, with the
gauge of the cut times a field factor, is a placed vacuum of the cut. The insertion of two placed vacua at the two
ends of a cut is paid by the projector of the cut between the two placed states. The vacuum of the identity current
of `Bank_L` is placed on the identity cut of `Bank_L`: the pads of a carry crossed by the strand `A_R` are the identity
currents of the opposite shore L, whose vacuum that strand crosses transparently (Lemma 14.20, `t := L` at the
segments of Lemma 14.20 at a column vertex).

* `NativePacketCut.CutVacuum`: a placed normalized vector of a cut.
* `NativePacketCut.CutVacuum.encloseStatePay`: the paid insertion `x ↦ ω ⊗ x ⊗ ω'`.
* `NativeBankShoreData.identityCutVacuum`: the vacuum of the identity current of a bank on its cut.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted.MarkedRectangularOperator
open scoped Matrix Kronecker

variable {l r n m k : ℕ} {P : Presentation l r} {R : ResiduePalette P} {embed : P.field.K →+* ℂ}
  {X Y Z : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype Z] [DecidableEq Z]
  {u : Fin n → Bool} {v : Fin m → Bool} {w : Fin k → Bool}
  {p : Fin n → R.PortCurrent} {q : Fin m → R.PortCurrent} {t : Fin k → R.PortCurrent}

local notation "Colour" => Fin l ⊕ Fin r
local notation "J₀" => (emptyPacketChart : Matrix (Fin 0 → Colour) Unit ℂ)

namespace NativePacketCut

/-- **A placed vacuum of a cut** (Section 14): a normalized vector of the cut whose physical state is a
placed state, read with the gauge of the cut and a field factor. -/
structure CutVacuum (A : NativePacketCut R embed u p X) where
  vacuum : Matrix X Unit ℂ
  norm : vacuumᴴ * vacuum = 1
  state : MarkedRectangularOperator R Fin.elim0 u 0 p
  stateScale : P.field.Kˣ
  stateRead : state.table.map embed = (embed (stateScale : P.field.K) * (A.gauge : ℂ)) •
    (A.chart * vacuum * J₀ᴴ)

namespace CutVacuum

private theorem emptyChart_isometry' : J₀ᴴ * J₀ = (1 : Matrix Unit Unit ℂ) := by
  ext ⟨⟩ ⟨⟩
  simp [emptyPacketChart, Matrix.mul_apply]

omit [Fintype X] [DecidableEq X] [Fintype Y] [Fintype Z] [DecidableEq Z] in
theorem insert_scaled' (α β : ℂ) (a : Matrix X Unit ℂ) (b : Matrix Z Unit ℂ) :
    checkerboardPacketInsert (Y := Y) (α • a) (β • b) = (α * β) • checkerboardPacketInsert a b := by
  unfold checkerboardPacketInsert
  rw [Matrix.kronecker_smul, Matrix.smul_kronecker, Matrix.kronecker_smul, smul_smul]
  rfl

theorem state_action {A : NativePacketCut R embed u p X} (V : CutVacuum A) :
    V.state.table.map embed * J₀ = embed (V.stateScale : P.field.K) • (A.chart * ((A.gauge : ℂ) • V.vacuum)) := by
  rw [V.stateRead, Matrix.smul_mul, Matrix.mul_assoc, emptyChart_isometry', Matrix.mul_one,
    Matrix.mul_smul, smul_smul]

/-- **The paid insertion of two vacua** (Lemma 14.20): `x ↦ ω ⊗ x ⊗ ω'` from a cut to the cut between the two vacuum
cuts, paid by the projector of the cut between the two placed states. -/
def encloseStatePay {A : NativePacketCut R embed u p X} {B : NativePacketCut R embed w t Z}
    (first : CutVacuum A) (middle : NativePacketCut R embed v q Y) (last : CutVacuum B) :
    middle.PaidMap (A.tensor (middle.tensor B)) (checkerboardPacketInsert first.vacuum last.vacuum) := by
  let W := A.tensor (middle.tensor B)
  let T := checkerboardPacketState first.state middle.projector last.state
  let ls := first.stateScale
  let rs := last.stateScale
  let d := middle.projectorScale
  let α := (A.gauge : ℂ)
  let β := (B.gauge : ℂ)
  let s := d * (ls * (d * rs))
  have gain : middle.multiplier W s = embed (s : P.field.K) * (α * β) := by
    change embed (s : P.field.K) * (↑((A.gauge * (middle.gauge * B.gauge)) / middle.gauge) : ℂ) = _
    have order : A.gauge * (middle.gauge * B.gauge) = (A.gauge * B.gauge) * middle.gauge := by
      ac_rfl
    rw [order, mul_div_cancel_right]
    rfl
  have projAction : middle.projector.table.map embed * middle.chart = embed (d : P.field.K) •
      (middle.chart * (1 : Matrix Y Y ℂ)) :=
    table_map_onChart_of_supported _ embed _ _ _ _ middle.isometry (by simpa using middle.projectorRead)
  have action := table_map_checkerboardPacketState first.state middle.projector last.state
    A.chart middle.chart B.chart embed (α • first.vacuum) (β • last.vacuum) ls d rs
    (state_action first) projAction (state_action last)
  have read := table_map_inputProjection middle.projector T embed middle.chart W.chart _ d
    ((ls : P.field.K) * (d * (rs : P.field.K))) middle.projectorRead action
  refine ⟨middle.projector.series T, s, ?_⟩
  rw [gain]
  change (middle.projector.series T).table.map embed = _ •
    (W.chart * checkerboardPacketInsert first.vacuum last.vacuum * middle.chartᴴ)
  rw [read, insert_scaled', Matrix.mul_smul, Matrix.smul_mul, smul_smul]
  rfl

end CutVacuum

end NativePacketCut

namespace NativeBankShoreData

variable {I : Type} [Fintype I] [DecidableEq I] [Nonempty I] {side : Bool} {colour : I ↪ Fin l ⊕ Fin r}
  {C : NativeUniformCodeModel R side colour embed} (D : NativeBankShoreData C)

local notation "Atom" => Fin C.split.blockCount
local notation "E[" root "]" => (Matrix.of fun a (_ : Unit) => (Pi.single root 1 : Atom → ℂ) a)

omit [Nonempty I] in
theorem identity_vacuum_read (G : MarkedRectangularOperator R Fin.elim0 (neutralChannelWord side) 0 0)
    (s : P.field.Kˣ)
    (unnormalized : ∀ y x, embed (G.table y x) = embed (s : P.field.K) *
      C.unnormalizedPhysicalAtomChart D.identityBankLabel.selected.representative D.root y D.root) :
    G.table.map embed = (embed (s : P.field.K) * ((D.labelPacketCut D.identityBankLabel).gauge : ℂ)) •
      ((D.labelPacketCut D.identityBankLabel).chart * E[D.root] * J₀ᴴ) := by
  let J := C.physicalCarriedAtomChart D.identityBankLabel.selected.representative D.root
  let α := C.codeAtomLength D.root
  have scaled : C.unnormalizedPhysicalAtomChart D.identityBankLabel.selected.representative D.root = α • J :=
    Matrix.mul_smul _ _ _
  have gaugeRead : ((D.labelPacketCut D.identityBankLabel).gauge : ℂ) = α := rfl
  rw [D.labelPacketCut_chart, gaugeRead]
  ext y x
  have col : (J * E[D.root]) y () = J y D.root := by
    change (J *ᵥ (Pi.single D.root 1 : Atom → ℂ)) y = _
    rw [Matrix.mulVec_single_one]
    rfl
  rw [Matrix.map_apply, unnormalized, scaled, Matrix.smul_apply, Matrix.smul_apply, Matrix.mul_apply,
    Fintype.sum_unique, col]
  change embed (s : P.field.K) * (α * J y D.root) = (embed (s : P.field.K) * α) * (J y D.root * star 1)
  rw [star_one, mul_one, mul_assoc]

/-- **The vacuum of the identity current of a bank on its cut** (Section 14): the root atom of the identity current,
placed by the projection of the two isolated unit vertices. -/
def identityCutVacuum : NativePacketCut.CutVacuum (D.labelPacketCut D.identityBankLabel) :=
  let found := C.exists_markedBankVacuum D.control D.typed D.line D.identityBankLabel.selected
  { vacuum := E[D.root]
    norm := by
      ext ⟨⟩ ⟨⟩
      rw [Matrix.one_apply_eq, Matrix.mul_apply, Finset.sum_eq_single D.root]
      · simp
      · intro j _ off
        simp [Pi.single_eq_of_ne off]
      · simp
    state := Classical.choose found
    stateScale := Classical.choose (Classical.choose_spec found)
    stateRead := D.identity_vacuum_read _ _ (Classical.choose_spec (Classical.choose_spec found)) }

/-- The vacuum of the identity cut vacuum is the root vacuum. -/
theorem identityCutVacuum_vacuum :
    D.identityCutVacuum.vacuum = E[D.root] := rfl

end NativeBankShoreData

end SymPlGH.TwoSorted
