module

public import SymPlGH.Problem.TwoPrimary.TwoPrimaryReversePackets
public import SymPlGH.Problem.TwoSorted.TwoSortedBalancedScalarProgram
public import SymPlGH.Problem.OneClassIsingGrid
public import SymPlGH.Complexity.Structured.FramedListZipDefault
public import SymPlGH.Complexity.Structured.UnaryMultiplication

/-!
# Paid odd packet writer for the original graph

Each edge client sees the original ordered endpoints. Each vertex
client sees its index, actual degree, and complete source mark word.
The common context supplies the unary-paid width and the left count.
-/

@[expose] public section

namespace SymPlGH.TwoSorted.TwoPrimaryMarkLift

open SymPlGH SymPlGH.Bridge SymPlGH.Complexity.Structured
open scoped Classical

noncomputable section

abbrev U_twoPrimaryOddPacketWriter := unaryNatBitEncoding
abbrev N_twoPrimaryOddPacketWriter := natBitEncoding
abbrev TwoPrimaryOddPacketWriter.ContextBits := prodBitEncoding U_twoPrimaryOddPacketWriter U_twoPrimaryOddPacketWriter
open TwoPrimaryOddPacketWriter
abbrev EndpointsBits := prodBitEncoding N_twoPrimaryOddPacketWriter N_twoPrimaryOddPacketWriter
abbrev WordBits_twoPrimaryOddPacketWriter (l : ℕ) := listBitEncoding (finBitEncoding l)
abbrev TwoPrimaryOddPacketWriter.SiteBits (l : ℕ) := prodBitEncoding N_twoPrimaryOddPacketWriter (prodBitEncoding U_twoPrimaryOddPacketWriter (WordBits_twoPrimaryOddPacketWriter l))

variable {q m n : ℕ} {P : Presentation q q} {R : ResiduePalette P}
  {D : TwoPrimaryMarkLift (m := m) (n := n) P R}
  {O : TwoPrimaryOriginalBlock D} {F : WholeWordOddFields O}
  {A : Type} [AddCommGroup A] (C : FixedAffineProductPresentation A)

abbrev TwoPrimaryOddPacketWriter.Codec := P.field.cyclicNetworkCodecPresentation m
abbrev TwoPrimaryOddPacketWriter.PacketBits := fixedProductLocalQuadraticPacketEncoding (Codec (P := P) (m := m))

/-- Costed clients on the original ordered edges and vertex records. -/
structure TwoSortedSiteClients {Packet : Type} (packetBits : BitEncoding Packet) where
  edge : Program ((ℕ × ℕ) × (ℕ × ℕ)) Packet
    (prodBitEncoding ContextBits EndpointsBits) packetBits
  left : Program ((ℕ × ℕ) × (ℕ × (ℕ × List (Fin P.leftFields.length))))
    Packet
    (prodBitEncoding ContextBits (SiteBits P.leftFields.length)) packetBits
  right : Program ((ℕ × ℕ) × (ℕ × (ℕ × List (Fin P.rightFields.length))))
    Packet
    (prodBitEncoding ContextBits (SiteBits P.rightFields.length)) packetBits

namespace TwoSortedSiteClients

variable {Packet : Type} {packetBits : BitEncoding Packet}
  (clients : TwoSortedSiteClients (P := P) packetBits)

/-- Common packet data for the original graph. -/
def context (g : GraphCode) : ℕ × ℕ :=
  ((g.leftVertices + g.rightVertices) * C.factorCount,g.leftVertices)

def TwoPrimaryOddPacketWriter.sitesProgram (labels : ℕ) :
    Program (List ℕ × List (List (Fin labels))) (List (ℕ × (ℕ × List (Fin labels))))
      (prodBitEncoding (listBitEncoding U_twoPrimaryOddPacketWriter) (listBitEncoding (WordBits_twoPrimaryOddPacketWriter labels)))
      (listBitEncoding (SiteBits labels)) :=
  (enumerateFramedList (prodBitEncoding U_twoPrimaryOddPacketWriter (WordBits_twoPrimaryOddPacketWriter labels))).comp
    (zipFramedListsWithDefault U_twoPrimaryOddPacketWriter (WordBits_twoPrimaryOddPacketWriter labels) [])

open TwoPrimaryOddPacketWriter

private theorem sitesProgram_run {l v : ℕ} (degree : Fin v → ℕ)
    (word : Fin v → List (Fin l)) :
    (sitesProgram l).run (List.ofFn degree,List.ofFn word) =
      List.ofFn (fun i : Fin v => (i.val,(degree i,word i))) := by
  have zip : (List.ofFn degree).zip (List.ofFn word) =
      List.ofFn (fun i => (degree i,word i)) := by
    apply List.ext_getElem
    · simp
    · intro i hi hj
      simp [List.getElem_zip]
  rw [sitesProgram,Program.comp_run,
    zipFramedListsWithDefault_eq_zip_of_length_eq _ _ _ _ _ (by simp),zip]
  simp only [enumerateFramedList_run,List.mapIdx_eq_ofFn,List.length_ofFn,List.get_ofFn]
  rfl

/-- Print one packet for every original edge and vertex, including
isolated vertices and repeated edge occurrences. -/
def networkProgram : Program (ResidueInput R) (ℕ × (ℕ × List Packet)) (residueInputBits R)
    (prodBitEncoding U_twoPrimaryOddPacketWriter (prodBitEncoding U_twoPrimaryOddPacketWriter (listBitEncoding packetBits))) := by
  let L := WordBits_twoPrimaryOddPacketWriter P.leftFields.length
  let T := WordBits_twoPrimaryOddPacketWriter P.rightFields.length
  let M := prodBitEncoding (listBitEncoding L) (listBitEncoding T)
  let V := listBitEncoding U_twoPrimaryOddPacketWriter
  let records := (typedWordRecordProgram P).restrictInput (predicate := R.Law)
  let graph := (projectFirst publicInputBits M).comp records
  let words := (projectSecond publicInputBits M).comp records
  let degrees := OneClassIsingGrid.unaryDegreeRowsProgram.comp graph
  let numeric := PlaneInput.publicToNumericProgram.comp graph
  let vertices := GraphCode.totalVertexCountProgram.comp numeric
  let factors := constant (residueInputBits R) U_twoPrimaryOddPacketWriter C.factorCount
  let width := mulUnary.comp (vertices.fanout factors)
  let context := width.fanout (GraphCode.leftCountProgram.comp numeric)
  let edgeSites := GraphCode.edgeRowsProgram.comp numeric
  let leftSites := (sitesProgram P.leftFields.length).comp
    (((projectFirst V V).comp degrees).fanout ((projectFirst (listBitEncoding L) (listBitEncoding T)).comp words))
  let rightSites := (sitesProgram P.rightFields.length).comp
    (((projectSecond V V).comp degrees).fanout ((projectSecond (listBitEncoding L) (listBitEncoding T)).comp words))
  let edgePackets := (retainedWordRow clients.edge).comp (context.fanout edgeSites)
  let leftPackets := (retainedWordRow clients.left).comp (context.fanout leftSites)
  let rightPackets := (retainedWordRow clients.right).comp (context.fanout rightSites)
  let append := appendFramedList packetBits
  let packets := append.comp ((append.comp (edgePackets.fanout leftPackets)).fanout rightPackets)
  exact vertices.fanout (width.fanout packets)

set_option backward.isDefEq.respectTransparency false in
/-- The output order is edges, then the left shore, then the right shore. -/
theorem networkProgram_run (input : ResidueInput R) :
    (clients.networkProgram C).run input =
      (input.val.graph.val.leftVertices + input.val.graph.val.rightVertices,
        ((context C input.val.graph.val).1,
          List.ofFn (fun e => clients.edge.run (context C input.val.graph.val,input.val.graph.val.edges.get e)) ++
          List.ofFn (fun v => clients.left.run (context C input.val.graph.val,
            (v.val,(input.val.graph.val.leftDegree v,input.val.leftMarks v)))) ++
          List.ofFn (fun v => clients.right.run (context C input.val.graph.val,
            (v.val,(input.val.graph.val.rightDegree v,input.val.rightMarks v)))))) := by
  simp only [networkProgram,Program.comp_run,Program.fanout_run,Program.restrictInput_run,
    typedWordRecordProgram_run,typedWordRecord,projectFirst_run,projectSecond_run,
    PlaneInput.publicToNumericProgram,Program.ofPolytime_run,GraphCode.totalVertexCountProgram_run,
    GraphCode.leftCountProgram_run,GraphCode.edgeRowsProgram_run,constant_run,mulUnary_run,
    OneClassIsingGrid.unaryDegreeRowsProgram_run,sitesProgram_run,retainedWordRow_run,
    appendFramedList_run,List.map_ofFn,Function.comp_def,context]
  have edges : (List.ofFn fun e => clients.edge.run (context C input.val.graph.val,
      input.val.graph.val.edges.get e)) = input.val.graph.val.edges.map
        (fun e => clients.edge.run (context C input.val.graph.val,e)) := by
    simpa only [List.get_eq_getElem] using
      List.ofFn_getElem_eq_map input.val.graph.val.edges
        (fun e => clients.edge.run (context C input.val.graph.val,e))
  simp only [context] at edges
  rw [edges]

end TwoSortedSiteClients

/-- Site clients producing the local quadratic packet format. -/
abbrev OddPacketClients {q m : ℕ} (P : Presentation q q) :=
  TwoSortedSiteClients (P := P) (PacketBits (P := P) (m := m))

namespace OddPacketClients

variable (clients : OddPacketClients (m := m) P)

/-- The common context of the odd packet clients: the unary-paid width and the left count. -/
abbrev context := TwoSortedSiteClients.context C

/-- The network program of the odd packet clients, producing the local quadratic packets of all
    sites. -/
abbrev networkProgram :=
  TwoSortedSiteClients.networkProgram C (R := R) clients

/-- The network program lists the vertex count, the context and the edge, left vertex and right
    vertex packets. -/
theorem networkProgram_run (input : ResidueInput R) :
    (clients.networkProgram C).run input =
      (input.val.graph.val.leftVertices + input.val.graph.val.rightVertices,
        ((context C input.val.graph.val).1,
          List.ofFn (fun e => clients.edge.run (context C input.val.graph.val,input.val.graph.val.edges.get e)) ++
          List.ofFn (fun v => clients.left.run (context C input.val.graph.val,
            (v.val,(input.val.graph.val.leftDegree v,input.val.leftMarks v)))) ++
          List.ofFn (fun v => clients.right.run (context C input.val.graph.val,
            (v.val,(input.val.graph.val.rightDegree v,input.val.rightMarks v)))))) :=
  TwoSortedSiteClients.networkProgram_run C clients input

end OddPacketClients
end
end SymPlGH.TwoSorted.TwoPrimaryMarkLift
