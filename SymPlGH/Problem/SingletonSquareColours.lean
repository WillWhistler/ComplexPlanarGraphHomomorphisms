module

public import SymPlGH.Problem.ClassDecoderEnvelope
public import Mathlib.Data.Fintype.EquivFin
public import SymPlGH.Problem.Placed.PlacedFieldClassChart

/-!
# The physical colour chart at singleton reader classes

The full-square class chart enumerates the original colours once.
Its normalized phase is one at every colour, and its class decoder
and adjoint are permutation matrices for that enumeration.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Envelope.FieldReaderClassChart

open SymPlGH.Envelope
open scoped Classical BigOperators Matrix

variable {C I K : Type*} [Fintype C] [Fintype I] [Field K]
    {conj : K →+* K} {V : C → I → K} {mass : ℕ}
    (chart : FieldReaderClassChart conj V mass) (singleton : chart.width = 1)

include singleton in
/-- Every class has precisely its original colour as representative. -/
theorem singletonClass_injective : Function.Injective (fieldReaderClass V) := by
  intro x y same
  have size : (Finset.univ.filter fun z => fieldReaderClass V z = fieldReaderClass V y).card = 1 :=
    (chart.size y).trans singleton
  obtain ⟨a,only⟩ := Finset.card_eq_one.mp size
  have onlyX : x ∈ (Finset.univ.filter fun z => fieldReaderClass V z = fieldReaderClass V y) := by simp [same]
  have onlyY : y ∈ (Finset.univ.filter fun z => fieldReaderClass V z = fieldReaderClass V y) := by simp
  rw [only,Finset.mem_singleton] at onlyX onlyY
  exact onlyX.trans onlyY.symm

/-- Number the full class carrier by the original physical colours. -/
def singletonClassEquiv : C ≃ FieldReaderClass V :=
  Equiv.ofBijective (fieldReaderClass V) ⟨chart.singletonClass_injective singleton,fieldReaderClass_surjective V⟩

/-- The singleton class equivalence is the field reader class. -/
@[simp] theorem singletonClassEquiv_apply (c : C) : chart.singletonClassEquiv singleton c = fieldReaderClass V c := rfl

include singleton in
/-- The representative of a singleton class is its colour. -/
@[simp] theorem representative_singletonClass (c : C) :
    fieldReaderRepresentative V (fieldReaderClass V c) = c :=
  chart.singletonClass_injective singleton (fieldReaderClass_representative V (fieldReaderClass V c))

end SymPlGH.Envelope.FieldReaderClassChart
