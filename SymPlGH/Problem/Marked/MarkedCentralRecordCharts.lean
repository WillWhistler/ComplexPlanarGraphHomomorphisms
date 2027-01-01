module

public import SymPlGH.Problem.Native.NativeCentralRecordFamily
public import SymPlGH.Problem.Marked.MarkedOperatorState
public import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Original marked charts for the central record family

Each typed input uses its ordered marked anchor word. A finite
subset of the output pairs specifies the ordered full frame
bundles. The fixed linear read of the output retains the entire
opened centre column.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open SymPlGH.Record SymPlGH.NativeOwner SymPlGH.TwoSorted.MarkedRectangularOperator
open scoped Classical BigOperators

variable {l r d : ℕ} {P : Presentation l r} {LabelSort Key : Type}
variable (R : ResiduePalette P) (dimension : Key → ℕ)

local notation "K" => P.field.K
local notation "Colour" => Fin l ⊕ Fin r
local notation "Profile[" n "]" => (Fin n → Option LabelSort)
local notation "Labels[" n "]" => (Fin n → Fin d)

/-- The marked charts of the central record. -/
structure MarkedCentralRecordCharts where
  inputWidth : (n : ℕ) → Profile[n] → ℕ
  inputWord : ∀ n (profile : Profile[n]), Fin (inputWidth n profile) → Bool
  inputCurrent : ∀ n (profile : Profile[n]), Fin (inputWidth n profile) → R.PortCurrent
  outputWidth : Finset Key → ℕ
  outputWord : ∀ outputs, Fin (outputWidth outputs) → Bool
  outputCurrent : ∀ outputs, Fin (outputWidth outputs) → R.PortCurrent
  write : ∀ n (profile : Profile[n]), Labels[n] → PortState P (inputWidth n profile)
  central : ∀ outputs, Submodule K (PortState P (outputWidth outputs))
  openCentre : ∀ outputs, PortState P (outputWidth outputs) →ₗ[K] (CentrePins dimension outputs → K)

namespace MarkedCentralRecordCharts

variable {R dimension} (C : MarkedCentralRecordCharts (d := d) (LabelSort := LabelSort) R dimension)
variable (sortOf : Fin d → LabelSort)

/-- Placed operators of a profile with given outputs. -/
abbrev Placed {n : ℕ} (profile : Profile[n]) (outputs : Finset Key) :=
  MarkedRectangularOperator R (C.inputWord n profile) (C.outputWord outputs)
    (C.inputCurrent n profile) (C.outputCurrent outputs)

/-- Use the original input state at its own sort and zero off
that typed profile. -/
def anchorState {n : ℕ} (profile : Profile[n]) (labels : Labels[n]) : PortState P (C.inputWidth n profile) :=
  if MatchesRecordSorts sortOf profile labels then C.write n profile labels else 0

/-- An admitted native operator carries the selected states into
the central part of its original output chart. -/
def CarriesCentre {n : ℕ} {profile : Profile[n]} {outputs : Finset Key} (G : C.Placed profile outputs) : Prop :=
  ∀ labels, G.act (C.anchorState sortOf profile labels) ∈ C.central outputs

/-- The opened operator of a placed one. -/
def opened {n : ℕ} {profile : Profile[n]} {outputs : Finset Key} (G : C.Placed profile outputs)
    (labels : Labels[n]) : CentrePins dimension outputs → K :=
  C.openCentre outputs (G.act (C.anchorState sortOf profile labels))

def applyInputLinear {a b : ℕ} (state : PortState P a) :
    PortState P (a+b) →ₗ[K] PortState P b where
  toFun T out := ∑ ins : Fin a → Colour, T (operatorContour ins out) * state ins
  map_add' T U := by
    funext out
    simp only [Pi.add_apply,add_mul,Finset.sum_add_distrib]
  map_smul' s T := by
    funext out
    simp only [Pi.smul_apply,smul_eq_mul,Finset.mul_sum,mul_assoc,RingHom.id_apply]

/-- The original label chart and common outer centre reading are
linear in the whole native boundary tensor. -/
def openedLinear (n : ℕ) (profile : Profile[n]) (outputs : Finset Key) :
    PortState P (C.inputWidth n profile + C.outputWidth outputs) →ₗ[K] (Labels[n] → CentrePins dimension outputs → K) :=
  LinearMap.pi fun labels => (C.openCentre outputs).comp
    (applyInputLinear (C.anchorState sortOf profile labels))

variable {period : ℕ} (leftDivides : R.leftOrder ∣ period) (rightDivides : R.rightOrder ∣ period)

/-- The cyclic test keeps the original plane graph and reads an
actual marked operator on the stated input and output contours. -/
def nativeFrame : NativeCentralRecordFrame (d := d) (LabelSort := LabelSort) R period dimension where
  width n profile outputs := C.inputWidth n profile + C.outputWidth outputs
  word n profile outputs := operatorContour (C.inputWord n profile) (C.outputWord outputs)
  read := C.openedLinear sortOf
  admitted _n profile outputs G := ∃ H : C.Placed profile outputs,
    G.graph = H.gadget.input.graph ∧ (G.toLocal leftDivides rightDivides).tensor = H.gadget.tensor ∧
      C.CarriesCentre sortOf H

/-- The original grade-zero unit marks used when recording a
placed graph in the full cyclic format. -/
structure UnitTags where
  positive : 0 < period
  left : Fin P.leftFields.length
  right : Fin P.rightFields.length
  left_grade : R.left_grade left = 0
  right_grade : R.right_grade right = 0
  leftValue : P.leftFields.get left = 1
  rightValue : P.rightFields.get right = 1

variable (units : UnitTags (R := R) (period := period))

end MarkedCentralRecordCharts
end SymPlGH.TwoSorted
