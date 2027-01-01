module

public import SymPlGH.Problem.Planar.PlanarHomReverseEdgeWriter
public import PlanarHom.LocalListRecode
public import PlanarHom.ListMapMachines
public import SymPlGH.Bridge.ChallengeListDeserializer.General

/-!
# Source endpoint lists in the public graph word

Each source edge pair is converted by the checked endpoint writer. The
physical list scanner then changes the source's length-prefixed binary
list into the bitized public bracketed edge list, including empty lists.
-/

@[expose] public section

namespace PlanarCounting.Statement

open PlanarHom.Complexity

private noncomputable abbrev publicEdgeBits :=
  SymPlGH.Bridge.bitizedEncoding
    (encodePair encodeNat encodeNat) edgeCode_injective

noncomputable abbrev PlanarHomReverseEdgeListWriter.publicEdgeListBits :=
  SymPlGH.Bridge.bitizedEncoding
    (encodeList (encodePair encodeNat encodeNat))
    edgeCodeList_injective
open PlanarHomReverseEdgeListWriter

/-- A source binary list of endpoint pairs is converted to the exact
bitized public edge-list word by a standard polynomial-time TM2. -/
theorem planarHomEdgeList_to_publicBitized_polytime :
    FP ((BitEncoding.nat.prod BitEncoding.nat).list)
      (BitEncoding.ofLocal publicEdgeListBits)
      (id : List (ℕ × ℕ) → List (ℕ × ℕ)) := by
  let old := BitEncoding.nat.prod BitEncoding.nat
  let e := BitEncoding.ofLocal publicEdgeBits
  have hentry : FP old e (id : (ℕ × ℕ) → (ℕ × ℕ)) :=
    planarHomEdge_to_publicBitized_polytime
  have hentries := PlanarHom.ListMapMachines.fp_map old e id hentry
  have hlocal := hentries.comp
    (PlanarHom.LocalListRecode.fp_recode e)
  have hscanner : FP (PlanarHom.LocalListRecode.localListEncoding e)
      (BitEncoding.ofLocal publicEdgeListBits)
      (id : List (ℕ × ℕ) → List (ℕ × ℕ)) := by
    change Nonempty (Turing.TM2ComputableInPolyTime
      (SymPlGH.listBitEncoding publicEdgeBits).encode
      (fun edges : List (ℕ × ℕ) =>
        SymPlGH.Bridge.encodeAlphabetWord
          (encodeList (encodePair encodeNat encodeNat) edges))
      id)
    exact ⟨SymPlGH.Bridge.ListDeserializer.framedToBitizedAnyWitness
      publicEdgeBits (encodePair encodeNat encodeNat) (fun _ => rfl)⟩
  have h := hlocal.comp hscanner
  simpa [old, Function.comp_def] using h

end PlanarCounting.Statement
