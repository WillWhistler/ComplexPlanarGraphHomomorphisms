module

public import SymPlGH.Paper.Section15CentreHostEmbedding
public import SymPlGH.Paper.Section15NumberingStages
public import SymPlGH.Paper.Section15CentreWire

/-!
# The summand columns pass the host (15.summandpass)

The summand column of a copy is the image of its wire column under `Ψ = 1 ⊗ φ`
(`CentreTowerData.HostEmbedding.summand_eq`). The wire column, the cup between the position of the copy and a free
leg, is passed unchanged by the host letter: the host passes the position as it passes the algebra, and passes the
cup along both legs because its passage through the algebra is natural for the coproduct and the unit of the algebra
(`CentreTowerData.wire_hostPass`). So if a passage `C` of the host through itself carries the passage of the host
through the algebra along `φ`, `C (φ ⊗ 1) = (1 ⊗ φ) t`, the summand column passes the host through the stage and
`C` unchanged (`CentreTowerData.HostEmbedding.summand_hostPass`); at the centre wire of a component, with `C` the
native host cable, this is the passage law 15.summandpass (`FineCut.hpass_native`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section15

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Structure
open scoped Kronecker

namespace CentreTowerData

variable {D : CentreTowerData}

/-- **The wire column of a copy is passed unchanged by every letter at the next stage.** -/
theorem wire_letterPass (n : ℕ) (i : Fin n) (a : D.L) :
    MatrixPassNatural unitCarrierPassage ((D.stage (n + 1)).c a) (D.wireCol n i) := by
  have h := PassedAlgebra.posWire_transparent_letter (E := (D.stage n).E) (D.newCopy.copyPos n i).γ
    (D.newCopy.copyPos_letter n i a) (D.pass a).natMul (D.pass a).natUnit
  rw [← D.newCopy.wire_eq n i] at h
  exact h

namespace HostEmbedding

variable (φ : D.HostEmbedding)
include φ

/-- **The summand column of a copy passes the host** through the stage and a passage `C` of the host through itself
that carries the passage of the host through the algebra along `φ`. -/
theorem summand_hostPass (C : Matrix (D.H × D.H) (D.H × D.H) ℂ)
    (hC : MatrixPassNatural (D.pass D.host).cN C D.emb) (n : ℕ) (i : Fin n) :
    MatrixPassNatural unitCarrierPassage (successiveCablePassage ((D.stage n).c D.host) C)
      ((D.stage n).summand i) := by
  rw [φ.summand_eq n i]
  exact ((MatrixPassNatural.one ((D.stage n).c D.host)).kronecker hC).mul (wire_letterPass n i D.host)

end HostEmbedding

end CentreTowerData

namespace FineCut

open SymPlGH SymPlGH.TwoSorted SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Fine SymPlGH.Decision.Spaces.Pair
  SymPlGH.Even.Record

variable {q : ℕ} {H : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)} {X : SupportFinePalette H S T}
  {CR : MaskedHadamardClassNumbering H S} {CL : MaskedHadamardClassNumbering Hᵀ T}
  {d : FineCodeData X CR CL} (c : SymPlGH.Evaluation.Odd.Fine.FineCut d)

/-- **15.summandpass at the centre wire of a component**: the summand column of every copy passes the host through
the centre-refined reference and the native host cable unchanged, given that the host cable carries the passage of
the host through the centre along the embedding of the centre. -/
theorem hpass_native (P : FineCentreWireRest c) (href : P.ref = zRef c)
    (hself : P.hostStrand * ((1 : Matrix (Fin (FineCut.zDim c)) (Fin (FineCut.zDim c)) ℂ) ⊗ₖ
        FineCut.centreHostEmb c) =
      (FineCut.centreHostEmb c ⊗ₖ (1 : Matrix (Fin (FineCut.zDim c)) (Fin (FineCut.zDim c)) ℂ)) * FineCut.zSelf c)
    (hC : MatrixPassNatural P.hostStrand (PassedCarrier.mat c.cHostCable) (FineCut.centreHostEmb c))
    (i : Fin (FineCut.centreWireOf c P).z) :
    MatrixPassNatural unitCarrierPassage
      (successiveCablePassage ((FineCut.centreWireOf c P).centreRef.c none) (PassedCarrier.mat c.cHostCable))
      ((FineCut.centreWireOf c P).summandCol i) :=
  (hostEmbedding c P href hself).summand_hostPass (PassedCarrier.mat c.cHostCable) hC _ i

/-- The passage of the host through the centre at the centre wire of a component, restricted to the centre, is the
self-passage of the centre. -/
abbrev CentreSelfLaw : Prop :=
  (FineCut.centreRest c (FineCut.centreLast c)).hostStrand *
      ((1 : Matrix (Fin (FineCut.zDim c)) (Fin (FineCut.zDim c)) ℂ) ⊗ₖ FineCut.centreHostEmb c) =
    (FineCut.centreHostEmb c ⊗ₖ (1 : Matrix (Fin (FineCut.zDim c)) (Fin (FineCut.zDim c)) ℂ)) * FineCut.zSelf c

/-- The host cable carries the passage of the host through the centre along the embedding of the centre. -/
abbrev CentreCableLaw : Prop :=
  MatrixPassNatural (FineCut.centreRest c (FineCut.centreLast c)).hostStrand (PassedCarrier.mat c.cHostCable)
    (FineCut.centreHostEmb c)

/-- **The embedding of the native centre into the host of the centre wire of a component.** -/
def centreHostEmbedding (hself : CentreSelfLaw c) : (FineCut.centreWire c).towerData.HostEmbedding :=
  hostEmbedding c (FineCut.centreRest c (FineCut.centreLast c)) rfl hself

/-- **The relations of the numbered centre at the centre wire of a component** (Lemma 13.19, Lemma 15.17(b)). -/
def centreWireRelationsOfSelf (hself : CentreSelfLaw c)
    (R₀ : CentreTowerData.StageRelations (FineCut.centreWire c).towerData (FineCut.centreWire c).centreRef)
    (R₁ : CentreTowerData.StageRelations (FineCut.centreWire c).towerData
      ((FineCut.centreWire c).towerData.stage ((FineCut.centreWire c).z + 1))) :
    CentreWireRelations (FineCut.centreWire c) :=
  wireRelations c (FineCut.centreRest c (FineCut.centreLast c)) rfl hself R₀ R₁

/-- **15.summandpass at the centre wire of a component.** -/
theorem centre_hpass (hself : CentreSelfLaw c) (hC : CentreCableLaw c) (i : Fin (FineCut.centreWire c).z) :
    MatrixPassNatural unitCarrierPassage
      (successiveCablePassage ((FineCut.centreWire c).centreRef.c none) (PassedCarrier.mat c.cHostCable))
      ((FineCut.centreWire c).summandCol i) :=
  hpass_native c (FineCut.centreRest c (FineCut.centreLast c)) rfl hself hC i

end FineCut

end SymPlGH.Paper.Section15
