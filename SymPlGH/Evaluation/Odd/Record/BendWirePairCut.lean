module

public import SymPlGH.Evaluation.Odd.Record.FrameCoupons
public import SymPlGH.Evaluation.Odd.Record.WordPermCut

/-!
# A central element passing the pair word of the left shore passes the wire pair of the bend datum (Lemma 15.17)

Lemmas 13.19 and 15.17.

At the bend datum with the wire of the left shore adjoined, the passage through the fused letter of the left shore is
read in `ℂ` as the passage of the frame through its pair word, and its coordinates are matched with those of the wire
word `[wireDual, wire]` carrying the passages (`ResolvedChargedData.fusedWire_passage`). So a central element whose
left multiplication, read in `ℂ`, is carried to itself by that passage has equal cuts on the identity of the wire pair
(`ResolvedChargedData.bendWire_cut_wirePair`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd SymPlGH.TwoSorted SymPlGH.CopyPartition
open SymPlGH.Evaluation.Odd.Structure (leftMulM)

namespace ResolvedChargedData

variable {qP : ℕ} {Pr : Presentation qP qP} {Rp : ResiduePalette Pr} {D : FramedProductData Pr Rp} {period : ℕ}
  [NeZero period] {σ : Type} [Fintype σ] [DecidableEq σ] {slots : σ → ℕ} {k : ℕ}
  {Fr : ResolvedFrame (SlotPerm slots) k} {Lt : ResolvedLetters Fr (2 * period) (fun _ => qP)}
  {letterSort : Fin (2 * period) → σ}
  {lrd : (a : Fin (2 * period)) → Fin (slots (letterSort a)) → Matrix (Fin k × Fin qP) (Fin k × Fin qP) ℂ}
  (X : ResolvedChargedData D period Fr Lt letterSort lrd) (E : X.ExtendedReaders)

/-- **A central element passing the pair word of the left shore in `ℂ` passes the wire pair of the bend datum**
(Lemma 15.17): its two cuts agree on the identity of `[wireDual, wire]`. -/
theorem bendWire_cut_wirePair {g : (X.bendWireDatum E false).Reg → X.L.K}
    (hg : (X.bendWireDatum E false).IsCentral g)
    (hpass : MatrixPassNatural (X.pairPass 0) (X.pairPass 0)
      (leftMulM Fr.mul (fun i => X.L.complexEmbedding (g i)))) :
    RecordDatum.ocut (X.bendWireDatum E false) g
        (RecordDatum.oid (X.bendWireDatum_laws E false) [RecordDatum.wireDual, RecordDatum.wire]) =
      RecordDatum.rcut (X.bendWireDatum_laws E false) g
        (RecordDatum.oid (X.bendWireDatum_laws E false) [RecordDatum.wireDual, RecordDatum.wire]) :=
  RecordDatum.cut_oid_of_permOMap (X.bendWireDatum_laws E false) (X.fusedWireEquiv E)
    (fun x r r' y => X.fusedWire_passage E x y r r') hg
    (RecordDatum.passes_of_complex (X.bendWireDatum_laws E false)
      (c := RecordDatum.wemb (R := X.fusedSys E.srt E.rs E.readerL) (0 : Fin 2)) (X.fusedCoord E 0) (X.pairPass 0)
          Fr.mul
      (fun y z r r' => X.fused_passage_embSys E.srt E.rs E.readerL 0 y r r' z) X.emb_mul_eq hpass)

end ResolvedChargedData

end SymPlGH.Evaluation.Odd.Record
