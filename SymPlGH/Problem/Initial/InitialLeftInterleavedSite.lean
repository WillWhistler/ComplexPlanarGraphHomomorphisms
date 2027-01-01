module

public import SymPlGH.Problem.Initial.InitialLeftMirrorBodyWord
public import SymPlGH.Problem.Initial.InitialLeftBasedRootValue

/-!
# The whole paid original left site

Attach every counted original signed arm and physical host rail
to the same paid old root. The restored contour retains the order
of the actual arms and both host coordinates at every corner.
-/

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

namespace SymPlGH.Record

open SymPlGH.TwoSorted FieldReaderCycle MarkedRectangularOperator RightCarryLabel SymPlGH.Envelope
open SymPlGH.TwoSorted.FramedProductData.RightEntranceCarriers SymPlGH.TwoSorted.NativePacketCut
open scoped Classical Matrix Kronecker BigOperators

variable {q period phasePeriod : ℕ} {P : Presentation q q} {R : ResiduePalette P}
  {D : FramedProductData P R} [Nonempty (Fin q)]
  {L : NativeUniformCodeModel (P := D.transpose.presentation) D.transpose.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q)
    D.presentation.field.complexEmbedding}
  {Q : NativeUniformCodeModel (P := D.transpose.presentation) D.transpose.residuePalette true
    (rightCarryColour q q) D.presentation.field.complexEmbedding}
  (ML : NativeBankShoreData L) (MR : NativeBankShoreData Q)
  (C : D.transpose.RightEntranceCarriers MR.control period phasePeriod)
  (divides : phasePeriod ∣ period) (twoPower : ∃ a : ℕ, phasePeriod = 2^a)
  (x : FieldedNonzeroConnectedInput D.residuePalette) (v : Fin x.val.val.val.val.graph.val.leftVertices)
  (F : OriginalLeftRootDecoder ML MR C divides twoPower x v)
  (hadamard : D.presentation.complexMatrix.IsHadamard)

local notation "graph" => x.val.val.val.val.graph
local notation "site" => (.inl v : PublicExteriorSite graph)
local notation "m" => (checkerboardArmWord (checkerboardPrintedSiteRow graph site)).length
local notation "base" => leftMirrorBase C.large divides
local notation "lead" => endsAt divides twoPower (base) m
local notation "K" => D.presentation.field.K
local notation "emb" => D.presentation.field.complexEmbedding
local notation "Colour" => Fin q ⊕ Fin q
local notation
    "body" => C.leftMirrorWholeBody ML MR (base) hadamard divides twoPower m (initialLeftSiteArmCount_pos D x v)
local notation "front" => originalLeftBasedRoot ML MR C divides twoPower x v F
local notation "β" => originalLeftSiteCoefficient MR C divides twoPower x v

def inlet := (front).placed.castWordsAndCurrents (Subsingleton.elim _ _ : _ = (Fin.elim0 : Fin 0 → Bool))
  rfl (Subsingleton.elim _ _ : _ = (0 : Fin 0 → D.residuePalette.PortCurrent)) rfl

variable (B : LeftMirrorBody ML MR C (leftMirrorBase C.large divides)
  (RightCarryLabel.endsAt divides twoPower (leftMirrorBase C.large divides)
    (checkerboardArmWord (checkerboardPrintedSiteRow x.val.val.val.val.graph (.inl v))).length))

def originalBody := (D.untransverseRectangle B.placed).swapShores

/-- Weld the original marked inlet to the given paid body at its
unchanged occupied old and host cut. -/
def originalLeftStateOfBody : MarkedRectangularOperator D.residuePalette Fin.elim0
    (Bool.not ∘ B.word) 0 (Prod.swap ∘ B.currents) :=
  (inlet ML MR C divides twoPower x v F).series (originalBody ML MR C divides twoPower x v B)

end SymPlGH.Record
