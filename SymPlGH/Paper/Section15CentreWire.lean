module

public import SymPlGH.Paper.Section15CentreStrandExchange
public import SymPlGH.Paper.Section15CentreStandardForm

/-!
# The centre wire of a component of the fine opening, from the native centre

The native centre gives the passages of the centre through the fine reference (`zRef`) and through
the fine strands (`zStrand`) with their laws; the passage of the host through the centre carries the
coproduct of the host because the centre passes the exchange of the strands
(`FineCut.zStrand_host_natLetter`). The remaining data (`FineCentreWireLast`) are the standard form of the
centre, the braid relations of `zRef` with `zSelf` and with the strand passages, and the copy laws of
the strand passages (`FineCut.centreLast`); `FineCut.centreWire` is the centre wire.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section15

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Fine SymPlGH.Decision.Spaces.Pair
  SymPlGH.Even.Record
open scoped Kronecker

variable {q : ℕ} {H : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)} {X : SupportFinePalette H S T}
  {CR : MaskedHadamardClassNumbering H S} {CL : MaskedHadamardClassNumbering Hᵀ T}
  {d : FineCodeData X CR CL}

/-- **The laws of the native centre still to be supplied**: its standard form, the braid relations of
its passage through the fine reference with its self-passage and with the strand passages, and the copy
laws of its passages through the fine strands. -/
structure FineCentreWireLast (c : SymPlGH.Evaluation.Odd.Fine.FineCut d) where
  std : ∀ a, ((FineCut.zUnit c)ᴴ * a) () () = (frobeniusLeftAction (FineCut.zMul c) a).trace
  self_braid : MatrixPassNatural (successiveCablePassage (FineCut.zRef c) (FineCut.zSelf c))
    (successiveCablePassage (FineCut.zSelf c) (FineCut.zRef c)) (FineCut.zRef c)
  strand_braid : ∀ p, MatrixPassNatural (successiveCablePassage (d.strandPassages c.R p) (FineCut.zStrand c p))
    (successiveCablePassage (FineCut.zStrand c p) (d.strandPassages c.R p)) (FineCut.zRef c)
  strand_natLetter : ∀ p, MatrixPassNatural (FineCut.zStrand c p)ᴴ
    (successiveCablePassage (FineCut.zStrand c p)ᴴ (FineCut.zStrand c p)ᴴ) (coordinateCopy (C := FineProbeLabel S T p))
  strand_unitLetter : ∀ p, MatrixPassNatural unitCarrierPassage (FineCut.zStrand c p)ᴴ
    (onesCol (FineProbeLabel S T p))

/-- **The remaining data of the centre wire from the native centre.** -/
def FineCut.centreRest (c : SymPlGH.Evaluation.Odd.Fine.FineCut d) (P : FineCentreWireLast c) :
    FineCentreWireRest c where
  std := P.std
  ref := FineCut.zRef c
  ref_u := (FineCut.zRef_unitary c).1
  ref_u' := (FineCut.zRef_unitary c).2
  ref_passMul := FineCut.zRef_passMul c
  ref_natMul := FineCut.zRef_natMul c
  ref_natUnit := FineCut.zRef_natUnit c
  ref_refUnit := FineCut.zRef_refUnit c
  self_braid := P.self_braid
  strand := FineCut.zStrand c
  strand_u p := (FineCut.zStrand_unitary c p).1
  strand_u' p := (FineCut.zStrand_unitary c p).2
  strand_natMul := FineCut.zStrand_natMul c
  strand_natUnit := FineCut.zStrand_natUnit c
  strand_natLetter := P.strand_natLetter
  strand_unitLetter := P.strand_unitLetter
  strand_braid := P.strand_braid
  strand_YB := FineCut.zStrand_YB c
  host_natLetter := FineCut.zStrand_host_natLetter c P.strand_natLetter

/-- **The centre wire of a component from given last laws of the native centre.** -/
def FineCut.centreWireOfLast (c : SymPlGH.Evaluation.Odd.Fine.FineCut d) (P : FineCentreWireLast c) :
    FineCentreWire c :=
  FineCut.centreWireOf c (FineCut.centreRest c P)

/-- **The last laws of the native centre**: its standard form, the braid relations of its passage
through the fine reference, and the copy laws of its passages through the fine strands. -/
def FineCut.centreLast (c : SymPlGH.Evaluation.Odd.Fine.FineCut d) : FineCentreWireLast c where
  std := FineCut.z_std c
  self_braid := FineCut.zSelf_braid c
  strand_braid := FineCut.zStrand_braid c
  strand_natLetter := FineCut.zStrand_natLetter c
  strand_unitLetter := FineCut.zStrand_unitLetter c

/-- **The centre wire of a component of the fine opening**: the native centre read on `Fin (zDim c)`,
with its passages through the fine reference, through itself and through the fine strands, the host
letter with its passage, and the multiplicative embedding of the centre into the host. -/
def FineCut.centreWire (c : SymPlGH.Evaluation.Odd.Fine.FineCut d) : FineCentreWire c :=
  FineCut.centreWireOfLast c (FineCut.centreLast c)

theorem FineCut.centreWire_ref (c : SymPlGH.Evaluation.Odd.Fine.FineCut d) :
    (FineCut.centreWire c).ref = FineCut.zRef c := rfl

end SymPlGH.Paper.Section15
