module

public import SymPlGH.Problem.BlackFace.BlackFaceNativeSocketRosterRead
public import SymPlGH.Problem.BlackFace.BlackFaceNativeTemplateBands

/-!
# Serialize the actual signed-edge coupon from its public row

The native right-to-left operator is one fixed literal template.
Its two shared addresses come from the written signed-edge row.
Its private addresses are compact on each shore.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.TwoSorted SymPlGH.Complexity.Structured
open SymPlGH.TwoSorted.NativeRailPiece

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}
    {right_grade left_grade : R.PortCurrent}

local notation "one[" x "]" => (fun _ : Fin 1 => x)

variable (edge : MarkedRectangularOperator R one[true] one[false] one[right_grade] one[left_grade])

abbrev N_blackFaceSignedRailTemplate := natBitEncoding
abbrev Rows_blackFaceSignedRailTemplate := listBitEncoding N_blackFaceSignedRailTemplate
abbrev Socket_blackFaceSignedRailTemplate := templateSocketBits
abbrev Sockets_blackFaceSignedRailTemplate := listBitEncoding Socket_blackFaceSignedRailTemplate
abbrev BlackFaceSignedRailTemplate.SocketPair := prodBitEncoding Socket_blackFaceSignedRailTemplate Socket_blackFaceSignedRailTemplate
open BlackFaceSignedRailTemplate
abbrev BlackFaceSignedRailTemplate.Start := prodBitEncoding N_blackFaceSignedRailTemplate N_blackFaceSignedRailTemplate
abbrev BlackFaceSignedRailTemplate.Signed := checkerboardSocketPairBits

/-- The bit encoding of pairs of `Signed` and `Start`. -/
abbrev signedRailTemplateInputBits := prodBitEncoding Signed Start

def BlackFaceSignedRailTemplate.pairWord : Program CheckerboardSocketPair (List TemplateSocket) Signed Sockets_blackFaceSignedRailTemplate :=
  (listFixedPrograms SocketPair Socket_blackFaceSignedRailTemplate [projectFirst Socket_blackFaceSignedRailTemplate Socket_blackFaceSignedRailTemplate,projectSecond Socket_blackFaceSignedRailTemplate Socket_blackFaceSignedRailTemplate]).comp
    (projectSecond N_blackFaceSignedRailTemplate SocketPair)

def signedTemplateAddressesProgram :
    Program (CheckerboardSocketPair × (ℕ × ℕ)) TemplateAddresses signedRailTemplateInputBits templateAddressesBits :=
  let oldPorts := constant signedRailTemplateInputBits Sockets_blackFaceSignedRailTemplate (List.ofFn (localSocketNumber ∘ edge.gadget.ports))
  let order := constant signedRailTemplateInputBits Rows_blackFaceSignedRailTemplate [0,1]
  let shared := pairWord.comp (projectFirst Signed Start)
  (oldPorts.fanout (order.fanout shared)).fanout (projectSecond Signed Start)

private theorem signedTemplateAddressesProgram_run (row : CheckerboardSocketPair) (starts : ℕ × ℕ) :
    (signedTemplateAddressesProgram edge).run (row,starts) =
      TemplateAddresses.ofPorts edge.gadget.input edge.gadget.ports (Equiv.refl (Fin 2))
        ((fun b => if b then row.2.2 else row.2.1) ∘ finTwoEquiv) starts := by
  simp only [signedTemplateAddressesProgram,pairWord,TemplateAddresses.ofPorts,Program.comp_run,Program.fanout_run,
    projectFirst_run,projectSecond_run,constant_run,listFixedPrograms_run,List.map_cons,List.map_nil]
  rfl

variable (input : PlaneInput)
    (success : (numberedCheckerboardProgram.run (numericCheckerboardTables (publicBlockFaceMap input))).1 = true)
    (seed : PublicBlackDart input) (e : PublicNegativeEdge input success)
    (starts : ℕ × ℕ)

abbrev BlackFaceSignedRailTemplate.piece := checkerboardNativeSignedPiece input success seed e right_grade left_grade edge
abbrev BlackFaceSignedRailTemplate.shared (b : Bool) := checkerboardNativeSharedAddress input success
  (checkerboardNativeSocketWire input success seed (.inr (.inl e)) b)

private theorem signedTemplateInput_exact :
    (edge.gadget.input,(signedTemplateAddressesProgram edge).run
      (checkerboardNativeSignedSocketPair input success seed e,starts)) =
      (piece edge input success seed e).templateInput finTwoEquiv (shared input success seed e) starts := by
  rw [signedTemplateAddressesProgram_run]
  unfold piece checkerboardNativeSignedPiece
  rw [NativeOrderedRailPiece.nameSockets_templateInput,Equiv.self_trans_symm]
  have socketRead :
      (fun b => if b then (checkerboardNativeSignedSocketPair input success seed e).2.2
        else (checkerboardNativeSignedSocketPair input success seed e).2.1) = shared input success seed e := by
    funext b
    cases b <;> rfl
  rw [socketRead]

abbrev OccurrencePorts := prodBitEncoding Sockets_blackFaceSignedRailTemplate (prodBitEncoding Rows_blackFaceSignedRailTemplate Sockets_blackFaceSignedRailTemplate)
abbrev SignedRows := listBitEncoding Signed
abbrev BlackFaceSignedRailTemplate.Sites := prodBitEncoding (listBitEncoding checkerboardSiteSocketControlBits)
  (listBitEncoding checkerboardSiteSocketControlBits)
abbrev BlackFaceSignedRailTemplate.Faces := prodBitEncoding SignedRows (listBitEncoding SignedRows)

/-- Print the actual right-to-left signed coupon before private
addresses are assigned by the global roster. -/
def checkerboardSignedRailOccurrenceProgram :
    Program CheckerboardSocketPair (TemplateOccurrence P) Signed (templateOccurrenceBits P) :=
  let placed := (signedTemplateAddressesProgram edge).comp
    ((Program.identity Signed).fanout (constant Signed Start (0,0)))
  (constant Signed (fieldedInputBits P) edge.gadget.input).fanout
    ((projectFirst OccurrencePorts Start).comp placed)

/-- The signed rail occurrence program serializes the template occurrence of the signed edge piece. -/
theorem checkerboardSignedRailOccurrenceProgram_exact :
    (checkerboardSignedRailOccurrenceProgram edge).run (checkerboardNativeSignedSocketPair input success seed e) =
      (piece edge input success seed e).templateOccurrence finTwoEquiv (shared input success seed e) := by
  simp only [checkerboardSignedRailOccurrenceProgram,Program.comp_run,Program.fanout_run,
    constant_run,projectFirst_run,Program.identity_run]
  exact congrArg (fun x : FieldedInput P × TemplateAddresses => (x.1,x.2.1))
    (signedTemplateInput_exact edge input success seed e (0,0))

/-- Write one fixed original-palette coupon for each old negative
edge, keeping the compact edge rank and both actual addresses. -/
def seededCheckerboardNativeSignedBandProgram :
    Program (SeededCheckerboardInput P) (List (TemplateOccurrence P))
      (seededCheckerboardInputBits P) (listBitEncoding (templateOccurrenceBits P)) :=
  let signedRows := (projectFirst SignedRows Faces).comp
    ((projectSecond Sites (prodBitEncoding SignedRows Faces)).comp (seededCheckerboardSocketRosterProgram P))
  (mapFramedList (checkerboardSignedRailOccurrenceProgram edge)).comp signedRows

/-- The seeded signed band program lists, for each negative edge in rank order, the template
    occurrence of its signed edge piece. -/
theorem seededCheckerboardNativeSignedBandProgram_exact (source : SeededCheckerboardInput P) :
    let graph := source.source.graph
    let edgeAt := (publicNegativeEdgeRank graph source.success).symm
    (seededCheckerboardNativeSignedBandProgram edge).run source =
      List.ofFn fun i : Fin (publicNegativeRoster graph).length =>
        (piece edge graph source.success source.seed (edgeAt i)).templateOccurrence
          finTwoEquiv (shared graph source.success source.seed (edgeAt i)) := by
  intro graph edgeAt
  simp only [seededCheckerboardNativeSignedBandProgram,Program.comp_run,projectFirst_run,projectSecond_run,
    mapFramedList_run]
  rw [seededCheckerboardSocketRoster_signed P source,List.map_ofFn]
  exact congrArg List.ofFn (funext fun i =>
    checkerboardSignedRailOccurrenceProgram_exact edge graph source.success source.seed (edgeAt i))

end SymPlGH.Record
