module

public import SymPlGH.Even.Direct.Route.RouteDatumAt
public import SymPlGH.Even.Direct.KeyNameIdentified
public import SymPlGH.Even.Direct.Route.RouteRailGates

@[expose] public section

attribute [local simp] Function.swap

/-!
# The names of the route read the table

Section 13 and Theorem 14.1, with Lemma 14.24.

The carrier of an old name of the route is the carrier of its key moved to the letter coordinates (`letterChange`,
which is the key unitary of the table, `letterChange_eq_keyUnitary`), so it passes every local code by the blocks of
the table at the letter (`routeKeyName_block`). The dual orientation carries the plain mates; at a letter whose key is
not the carry of a tag the table's dual letter carries the plain mates as well, the letter permuting the copies by one
(`routeKeyName_block_dual`). Through the dimension casts of the names (`NameCarriers.castDim_block`) every name of the
route reads the table at its letter (`routeName_block_old`), and a rail reads the passage of the local codes through its
strand (`routeName_block_rail`).
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record
  SymPlGH.TwoSorted FieldReaderCycle
open scoped Matrix

section Cast

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ}

end Cast

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}

variable (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]

variable (R : RouteTyping)

/-- The blocks of a carrier on the strand moved by the physical identity of a letter of dimension `q`. -/
theorem conj_physicalChange_block {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} (P : F.Carrier (Fin q))
    {n : ℕ} (h : n = q) (c : σ) (j l : F.X c) (y f : Fin n) :
    passageBlock ((P.conj (physicalChange h) (physicalChange_iso h) (physicalChange_coiso h)).pass c) j l y f =
      passageBlock (P.pass c) j l (Fin.cast h y) (Fin.cast h f) := by
  subst h
  have h1 : physicalChange (rfl : n = n) = 1 := by
    ext a b
    rfl
  change passageBlock (transportCodePassage (physicalChange (rfl : n = n)) (P.pass c)) j l y f = _
  rw [h1, transportCodePassage_one]
  rfl

end SymPlGH.Record.Direct
