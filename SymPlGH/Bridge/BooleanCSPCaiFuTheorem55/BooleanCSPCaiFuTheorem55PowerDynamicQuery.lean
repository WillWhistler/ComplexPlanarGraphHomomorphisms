module

public import SymPlGH.Bridge.BooleanCSPCaiFuTheorem55.BooleanCSPCaiFuTheorem55PairCircleFree
public import SymPlGH.Bridge.BooleanCSPCaiFuTheorem55.BooleanCSPCaiFuTheorem55MarkedFourSamples
public import SymPlGH.Bridge.SingleRightDynamicBoundaryQuery

/-!
# Original-palette dynamic four-port power queries

One unary marker pays for each physical transfer step. The completed
labelled chain is substituted at every occurrence of the temporary
right EQ₄ row by the official source printer. The resulting
query uses only original-palette vertex labels and preserves the
complete ordered planar source.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Complexity
open SymPlGH.Complexity.Structured

noncomputable section

variable (P : Presentation 2)
variable (caps : ActualEqualityCaps P.palette)
variable (source : PaletteFormalBoundary P.palette (fun _ : Fin 4 => false))

/-- A single standard TM2 prints the original-palette all-occurrence
query for a source-dependent physical four-port power. -/
def caiFuFourDynamicPowerQueryProgram :
    Program
      (PlaneInput (P.extend []
        [caiFuFourTableSignature caiFuRightEQFourTable]) × List Unit)
      (PlaneInput P)
      (prodBitEncoding
        (planeInputBitEncoding (P.extend []
          [caiFuFourTableSignature caiFuRightEQFourTable]))
        (listBitEncoding unitBitEncoding))
      (planeInputBitEncoding P) :=
  (singleRightDynamicBoundaryQueryProgram P
    (caiFuFourTableSignature caiFuRightEQFourTable) rfl).comp
    ((Program.identity
      (planeInputBitEncoding (P.extend []
        [caiFuFourTableSignature caiFuRightEQFourTable]))).parallel
      (caiFuFourPowerLabelProgram caps source))

/-- The printed one-query target equals the virtual source in which
every appended EQ₄ row has been reweighted to the exact physical
power table. The zero-circle hypotheses are explicit physical
resources; the label printer itself needs neither hypothesis. -/
theorem caiFuFourDynamicPowerQueryProgram_value
    (hsource : source.gadget.shape.circles = 0)
    (hcap : (caps.cap false).gadget.shape.circles = 0)
    (input : PlaneInput (P.extend []
      [caiFuFourTableSignature caiFuRightEQFourTable]))
    (markers : List Unit) :
    let actual := caiFuFourPowerBoundary caps source markers.length
    let target := caiFuFourTableSignature actual.sourceValue
    planarHolantTarget P
      ((caiFuFourDynamicPowerQueryProgram P caps source).run
        (input, markers)) =
      planarHolantTarget (P.extend [] [target])
        (caiFuFourMarkedReweight P caiFuRightEQFourTable
          actual.sourceValue input) := by
  dsimp only
  let actual := caiFuFourPowerBoundary caps source markers.length
  let target := caiFuFourTableSignature actual.sourceValue
  let reweighted := caiFuFourMarkedReweight P caiFuRightEQFourTable
    actual.sourceValue input
  have free : actual.gadget.shape.circles = 0 :=
    caiFuFourPowerBoundary_circles caps source hsource hcap markers.length
  have table (ports : Fin 4 → Fin 2) :
      actual.sourceValue ports =
        (1 : P.K) * closedPaletteSignature
          (P.palette.extend [] [target]) 4
          (true, P.palette.right.length) (ports ∘ Fin.revPerm) := by
    rw [one_mul]
    change target.table ports = _
    exact (caiFuRightSignature_closedDecoder P.palette target ports).symm
  have same := singleRightDynamicBoundaryQueryProgram_same_host P
    (caiFuFourTableSignature caiFuRightEQFourTable) target
    rfl rfl input reweighted rfl
    (PaletteLabelledOpenBoundary.ofBoundary actual)
  change planarHolantTarget P
    ((singleRightDynamicBoundaryQueryProgram P
      (caiFuFourTableSignature caiFuRightEQFourTable) rfl).run
      (input, (caiFuFourPowerLabelProgram caps source).run markers)) = _
  rw [caiFuFourPowerLabelProgram_run caps source markers]
  change planarHolantTarget P
    ((singleRightDynamicBoundaryQueryProgram P
      (caiFuFourTableSignature caiFuRightEQFourTable) rfl).run
      (input, PaletteLabelledOpenBoundary.ofBoundary actual)) = _
  rw [same]
  have value := singleRightDynamicBoundaryQueryProgram_value P
    target rfl reweighted actual free 1 one_ne_zero table
  rw [one_pow, one_mul] at value
  exact value

end

end SymPlGH.Bridge
