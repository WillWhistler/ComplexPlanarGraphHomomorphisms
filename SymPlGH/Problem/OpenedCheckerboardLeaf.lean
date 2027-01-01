module

public import SymPlGH.Problem.NativeCheckerboard.NativeCheckerboardLeaf
public import SymPlGH.Problem.ExactSeparatedDecoder
public import SymPlGH.Problem.Marked.MarkedRectangularAdjoint
public import SymPlGH.Problem.Marked.MarkedTypedCutRead
public import SymPlGH.Problem.Marked.MarkedOperatorAssociator

/-!
# The opened checkerboard leaf and the original coordinate COPY

Both coupons arise by joining the input of three fixed marked arms.
The first arm keeps the input colour. The host leaf reads the two
inclusion columns in order. Three neutral arms give the coordinate
COPY with its exact cube of the neutral-arm scale.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.TwoSorted.FieldReaderCycle SymPlGH.TwoSorted.MarkedRectangularOperator
open scoped Classical BigOperators Matrix

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P}

local notation "Colour" => Fin q ⊕ Fin q
local notation "one[" s "]" => (fun _ : Fin 1 => s)

/-- Every decoder output is on its side. -/
@[simp] theorem decoderOutput_shore (side : Bool) (i : Fin q) (j : Fin 1) :
    shoreSide (decoderOutput side i j) = side := by
  cases side <;> rfl

/-- The prescribed one-port numbering, with its injectivity retained. -/
def decoderOutputEmbedding (side : Bool) : Fin q ↪ (Fin 1 → Fin q ⊕ Fin q) where
  toFun := decoderOutput side
  inj' := by
    intro i j same
    have read := congrFun same (0 : Fin 1)
    cases side
    · exact Sum.inl.inj read
    · exact Sum.inr.inj read

/-- The decoder output embedding covers every colour on its side. -/
theorem decoderOutputEmbedding_complete (side : Bool) (pins : Fin 1 → Colour)
    (typed : ∀ i, shoreSide (pins i) = side) : pins ∈ Set.range (decoderOutputEmbedding side) := by
  have host := typed 0
  cases value : pins 0 with
  | inl i =>
    have same : side = false := host.symm.trans (congrArg shoreSide value)
    rw [same]
    exact ⟨i,funext fun j => by have : j = 0 := Subsingleton.elim _ _; subst j; exact value.symm⟩
  | inr i =>
    have same : side = true := host.symm.trans (congrArg shoreSide value)
    rw [same]
    exact ⟨i,funext fun j => by have : j = 0 := Subsingleton.elim _ _; subst j; exact value.symm⟩

namespace ExactSeparatedDecoder

variable {side target : Bool} {L : ExactFieldPresentation} (D : ExactSeparatedDecoder R side L)
variable (extend : P.field.K →ₐ[ℚ] L.K)

variable {p h : R.PortCurrent}
variable (unit : MarkedRectangularOperator R one[side] one[side] 0 0)
variable (primal : MarkedRectangularOperator R one[side] one[target] one[p] one[h])
variable (dual : MarkedRectangularOperator R one[side] one[target] one[-p] one[-h])

/-- The actual host leaf with its incoming opened decoder already sewn. -/
def openedHostLeaf : MarkedRectangularOperator R D.word (Fin.append one[target] one[target]) D.charge
    (Fin.append one[h] one[-h]) := D.placement.series (nativeCheckerboardLeaf unit primal dual)

end ExactSeparatedDecoder

namespace MarkedRectangularOperator

variable {side : Bool}
variable (unit : MarkedRectangularOperator R one[side] one[side] 0 0)

def replaceNeutralCurrent {p h : Fin 1 → R.PortCurrent} (hp : 0 = p) (hh : 0 = h) :
    MarkedRectangularOperator R one[side] one[side] p h := by
  subst p h
  exact unit

private theorem replaceNeutralCurrent_table {p h : Fin 1 → R.PortCurrent} (hp : 0 = p) (hh : 0 = h)
    (y x : Fin 1 → Colour) : (replaceNeutralCurrent unit hp hh).table y x = unit.table y x := by
  subst p h
  rfl

theorem reflected_neutral_current : (0 : Fin 1 → R.PortCurrent) = one[-(0 : R.PortCurrent)] :=
  funext fun _ => (neg_zero : -(0 : R.PortCurrent) = 0).symm

abbrev reflectedNeutralArm := replaceNeutralCurrent unit reflected_neutral_current reflected_neutral_current

/-- Use the same physical leaf with neutral arms in all positions. -/
def openedSourceCopy : MarkedRectangularOperator R one[side] (Fin.append one[side] one[side]) 0
    (Fin.append (0 : Fin 1 → R.PortCurrent) 0) :=
  (nativeCheckerboardLeaf unit unit (reflectedNeutralArm unit)).castOutputWord rfl
    (congrArg (Fin.append (0 : Fin 1 → R.PortCurrent)) (reflected_neutral_current (R := R)).symm)

/-- The two ordered output colours and the input have one common
colour. The scalar is the product of the three neutral arms. -/
theorem openedSourceCopy_read (scale : P.field.K)
    (unitRead : ∀ x z : Colour, unit.table one[x] one[z] =
      if z = x ∧ shoreSide x = side then scale else 0)
    (c a b : Fin q) :
    (unit.openedSourceCopy).table (Fin.append (decoderOutput side a) (decoderOutput side b)) (decoderOutput side c) =
      if a = c ∧ b = c then scale^3 else 0 := by
  have actual := table_nativeCheckerboardLeaf unit unit (reflectedNeutralArm unit) scale unitRead
    (decoderOutput side c 0) (decoderOutput side a 0) (decoderOutput side b 0) (decoderOutput_shore side c 0)
  have single (u : Fin 1 → Colour) : (fun _ : Fin 1 => u 0) = u :=
    funext (fun j => congrArg u (Subsingleton.elim 0 j))
  rw [single, single, single] at actual
  rw [openedSourceCopy, table_castOutputWord, actual, replaceNeutralCurrent_table]
  have same (i j : Fin q) : decoderOutput side i 0 = decoderOutput side j 0 ↔ i = j := by
    constructor
    · intro equal
      apply (decoderOutputEmbedding side).injective
      funext pos
      have : pos = 0 := Subsingleton.elim _ _
      subst pos
      exact equal
    · rintro rfl
      rfl
  have arm (i j : Fin q) : unit.table (decoderOutput side i) (decoderOutput side j) =
      if i = j then scale else 0 := by
    have value := unitRead (decoderOutput side i 0) (decoderOutput side j 0)
    rw [single, single, decoderOutput_shore] at value
    by_cases equal : i = j
    · subst j
      simpa using value
    · have different : decoderOutput side j 0 ≠ decoderOutput side i 0 :=
        fun raw => equal ((same j i).mp raw).symm
      simpa [equal,different] using value
  rw [arm, arm]
  by_cases first : a = c <;> by_cases last : b = c <;>
    simp [first,last,pow_succ,mul_assoc]

end MarkedRectangularOperator
end SymPlGH.TwoSorted
