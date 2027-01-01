module

public import SymPlGH.Problem.TwoSorted.TwoSortedNumericWriter
public import SymPlGH.Problem.Planar.PlanarHomEdgeListWriter
public import PlanarHom.LocalListRecode
public import PlanarHom.LocalProductRecode
public import PlanarHom.ListMapMachines
public import PlanarHom.PairProjectionMachines

/-!
# Public two-shore edge list in numeric framed bits

The public two-sorted edge list uses the same bracketed endpoint pairs
as ordinary GH. The checked parser first writes source list
records. A costed list map removes their unused third field, and checked
product and list recoders write the numeric framed edge row.
-/

@[expose] public section

namespace SymPlGH.TwoSorted

open PlanarCounting.Statement
open PlanarHom.Complexity
open SymPlGH.Complexity.Structured

noncomputable section

private abbrev tripleBits :=
  BitEncoding.nat.prod (BitEncoding.nat.prod BitEncoding.nat)
private abbrev pairBits := BitEncoding.nat.prod BitEncoding.nat
abbrev localPairBits :=
  SymPlGH.prodBitEncoding
    SymPlGH.natBitEncoding SymPlGH.natBitEncoding

private theorem sourceTriple_to_pair :
    FP tripleBits pairBits
      (fun triple : ℕ × (ℕ × ℕ) => (triple.1, triple.2.1)) := by
  have hfirst : FP tripleBits BitEncoding.nat
      (fun triple : ℕ × (ℕ × ℕ) => triple.1) :=
    PairProjectionMachines.fp_fst BitEncoding.nat
      (BitEncoding.nat.prod BitEncoding.nat)
  have htail : FP tripleBits
      (BitEncoding.nat.prod BitEncoding.nat)
      (fun triple : ℕ × (ℕ × ℕ) => triple.2) :=
    PairProjectionMachines.fp_snd BitEncoding.nat
      (BitEncoding.nat.prod BitEncoding.nat)
  have hsecond : FP tripleBits BitEncoding.nat
      (fun triple : ℕ × (ℕ × ℕ) => triple.2.1) :=
    htail.comp (PairProjectionMachines.fp_fst BitEncoding.nat BitEncoding.nat)
  exact hfirst.pair hsecond

/-- The literal public edge-list word writes the local numeric framed
row in polynomial time, preserving every ordered edge occurrence. -/
theorem publicEdgeList_to_numericFramed_polytime :
    Nonempty (Turing.TM2ComputableInPolyTime
      (encodeList (encodePair encodeNat encodeNat))
      (SymPlGH.listBitEncoding localPairBits).encode
      (id : List (ℕ × ℕ) → List (ℕ × ℕ))) := by
  have hparse :=
    PlanarCounting.Statement.publicEdgeList_to_planarHomMixed_polytime
  let recodedPair := PlanarHom.LocalProductRecode.localProductEncoding
    BitEncoding.nat BitEncoding.nat
  have hdrop := PlanarHom.ListMapMachines.fp_map
    tripleBits pairBits
    (fun triple : ℕ × (ℕ × ℕ) => (triple.1, triple.2.1))
    sourceTriple_to_pair
  have hpair : FP pairBits recodedPair
      (id : (ℕ × ℕ) → (ℕ × ℕ)) :=
    PlanarHom.LocalProductRecode.fp_recode BitEncoding.nat BitEncoding.nat
  have hpairList := PlanarHom.ListMapMachines.fp_map
    pairBits recodedPair id hpair
  have hframe := PlanarHom.LocalListRecode.fp_recode recodedPair
  have hrest := (hdrop.comp hpairList).comp hframe
  have hrest' : FP tripleBits.list
      (BitEncoding.ofLocal (SymPlGH.listBitEncoding localPairBits))
      (fun entries : List (ℕ × (ℕ × ℕ)) =>
        entries.map fun triple => (triple.1, triple.2.1)) := by
    have hword : ∀ edges : List (ℕ × ℕ),
        (PlanarHom.LocalListRecode.localListEncoding recodedPair).encode edges =
        (SymPlGH.listBitEncoding localPairBits).encode edges := by
      intro edges
      rfl
    exact (hrest.congr (by intro entries; simp)).transportOutput
      (fun entries => hword (entries.map fun triple => (triple.1, triple.2.1)))
  have h := SymPlGH.Complexity.TM2OutputSize.comp_polytime_witnesses
    hparse hrest'
  change Nonempty (Turing.TM2ComputableInPolyTime
    (encodeList (encodePair encodeNat encodeNat))
    (SymPlGH.listBitEncoding localPairBits).encode
    (((fun entries : List (ℕ × (ℕ × ℕ)) =>
      entries.map fun triple => (triple.1, triple.2.1)) ∘
      (fun edges : List (ℕ × ℕ) =>
        edges.map fun edge => (edge.1, (edge.2, 0)))))) at h
  change Nonempty (Turing.TM2ComputableInPolyTime
    (encodeList (encodePair encodeNat encodeNat))
    (SymPlGH.listBitEncoding localPairBits).encode
    (fun edges : List (ℕ × ℕ) => edges))
  have hmap (edges : List (ℕ × ℕ)) :
      (edges.map fun edge => (edge.1, (edge.2, 0))).map
        (fun triple => (triple.1, triple.2.1)) = edges := by
    induction edges with
    | nil => rfl
    | cons edge edges ih => cases edge; simpa using ih
  simpa only [Function.comp_def, hmap] using h

end
end SymPlGH.TwoSorted
