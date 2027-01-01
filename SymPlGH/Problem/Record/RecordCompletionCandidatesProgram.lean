module

public import SymPlGH.Problem.Record.RecordCompletionSpan
public import SymPlGH.Problem.Record.RecordMessageProgram
public import SymPlGH.Complexity.Structured.FramedListCartesian

/-!
# Costed binary completion candidates

Each row carries an original assignment witness alongside its exact message.
The framed Cartesian products copy one admitted local choice and one witness
from each child into the output, in the order used by the semantic merge.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Complexity.Structured
open PlanarCounting.Statement

variable (F : ExactFieldPresentation) {Local Left Right : Type} [Fintype Local]
variable (localBits : BitEncoding Local) (leftBits : BitEncoding Left) (rightBits : BitEncoding Right)
variable {l r h : ℕ}
variable (node : Local → (Fin l → F.K) →ₗ[F.K] (Fin r → F.K) →ₗ[F.K] (Fin h → F.K))

/-- The bit encoding of `W × (Fin width → F.K)`. -/
abbrev witnessedMessageBits (F : ExactFieldPresentation) {W : Type}
    (bits : BitEncoding W) (width : ℕ) : BitEncoding (W × (Fin width → F.K)) :=
  prodBitEncoding bits (messageBits F width)

def completionCandidateProgram :
    Program (Local × ((Left × (Fin l → F.K)) × (Right × (Fin r → F.K))))
      ((Local × Left × Right) × (Fin h → F.K))
      (prodBitEncoding localBits
        (prodBitEncoding (witnessedMessageBits F leftBits l) (witnessedMessageBits F rightBits r)))
      (witnessedMessageBits F (prodBitEncoding localBits (prodBitEncoding leftBits rightBits)) h) := by
  let L := witnessedMessageBits F leftBits l
  let R := witnessedMessageBits F rightBits r
  let children := projectSecond localBits (prodBitEncoding L R)
  let choice := projectFirst localBits (prodBitEncoding L R)
  let left := (projectFirst L R).comp children
  let right := (projectSecond L R).comp children
  let labels := choice.fanout (((projectFirst leftBits (messageBits F l)).comp left).fanout
    ((projectFirst rightBits (messageBits F r)).comp right))
  let vectors := ((projectSecond leftBits (messageBits F l)).comp left).fanout
    ((projectSecond rightBits (messageBits F r)).comp right)
  exact labels.fanout ((binaryMessageProgram F localBits node).comp (choice.fanout vectors))

private theorem completionCandidateProgram_run (u : Local)
    (left : Left × (Fin l → F.K)) (right : Right × (Fin r → F.K)) :
    (completionCandidateProgram F localBits leftBits rightBits node).run (u, left, right) =
      ((u, left.1, right.1), node u left.2 right.2) := by
  simp [completionCandidateProgram]

/-- Print every binary-node candidate together with its exact parent message. -/
def mergeCompletionCandidatesProgram :
    Program (List Local × (List (Left × (Fin l → F.K)) × List (Right × (Fin r → F.K))))
      (List ((Local × Left × Right) × (Fin h → F.K)))
      (prodBitEncoding (listBitEncoding localBits)
        (prodBitEncoding (listBitEncoding (witnessedMessageBits F leftBits l))
          (listBitEncoding (witnessedMessageBits F rightBits r))))
      (listBitEncoding
        (witnessedMessageBits F (prodBitEncoding localBits (prodBitEncoding leftBits rightBits)) h)) := by
  let L := witnessedMessageBits F leftBits l
  let R := witnessedMessageBits F rightBits r
  let childPairs := (cartesianFramedList L R).mapSecond (listBitEncoding localBits)
  let triples := (cartesianFramedList localBits (prodBitEncoding L R)).comp childPairs
  exact (mapFramedList (completionCandidateProgram F localBits leftBits rightBits node)).comp triples

/-- The merge program lists every merged choice with the node message computed from the left and
    right messages. -/
theorem mergeCompletionCandidatesProgram_run (choices : List Local)
    (left : List (Left × (Fin l → F.K))) (right : List (Right × (Fin r → F.K))) :
    (mergeCompletionCandidatesProgram F localBits leftBits rightBits node).run (choices, left, right) =
      (mergeCompletions choices left right).map (fun w =>
        ((w.1, w.2.1.1, w.2.2.1), node w.1 w.2.1.2 w.2.2.2)) := by
  simp only [mergeCompletionCandidatesProgram, Program.comp_run, Program.mapSecond_run,
    mapFramedList_run, cartesianFramedList_run, mergeCompletions, SProd.sprod, List.product]
  apply List.map_congr_left
  rintro ⟨u, a, b⟩ _
  exact completionCandidateProgram_run F localBits leftBits rightBits node u a b

end SymPlGH.Record
