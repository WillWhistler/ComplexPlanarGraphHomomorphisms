module

public import SymPlGH.Problem.BlackFace.BlackFaceNativeWireTrace
public import SymPlGH.Problem.BlackFace.BlackFaceTraceRailTemplate
public import SymPlGH.Problem.BlackFace.BlackFaceNativeTemplateBands
public import SymPlGH.Complexity.Structured.FramedListSplitAt

/-!
# Print the actual checkerboard trace of every original face

The input's marked cap is fixed. Each printed visit pays for one
copy, and the address word moves the final port into the first
position of the contour. The marked template is in the literal
numbering used by the native roster writer.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Complexity.Structured SymPlGH.TwoSorted NativeRailPiece
open SymPlGH.Source.Permutation (finRotate_symm_val)

abbrev U_blackFaceNativeWireTemplate := unaryNatBitEncoding
abbrev N_blackFaceNativeWireTemplate := natBitEncoding
abbrev BlackFaceNativeWireTemplate.Socket := templateSocketBits
open BlackFaceNativeWireTemplate
abbrev BlackFaceNativeWireTemplate.Sockets := listBitEncoding Socket
abbrev BlackFaceNativeWireTemplate.Visit := checkerboardSocketPairBits
abbrev BlackFaceNativeWireTemplate.Visits := listBitEncoding Visit
private abbrev Physical := prodBitEncoding Sockets (prodBitEncoding (listBitEncoding N_blackFaceNativeWireTemplate) Sockets)

def moveLastFront : Program (List TemplateSocket) (List TemplateSocket) Sockets Sockets :=
  let count := subtractSucc.comp ((lengthFramedList Socket).fanout (constant Sockets N_blackFaceNativeWireTemplate 0))
  let halves := (splitAtFramedList Socket).comp (count.fanout (Program.identity Sockets))
  (appendFramedList Socket).comp ((swapProduct Sockets Sockets).comp halves)

private theorem moveLastFront_run (row : List TemplateSocket) :
    moveLastFront.run row = row.rotate (row.length-1) := by
  simp only [moveLastFront,Program.comp_run,Program.fanout_run,subtractSucc_run,lengthFramedList_run,
    constant_run,Program.identity_run,swapProduct_run,splitAtFramedList_run,appendFramedList_run,Nat.zero_add]
  exact (List.rotate_eq_drop_append_take (Nat.sub_le _ _)).symm

private theorem moveLastFront_ofFn {n : ℕ} (ports : Fin n → TemplateSocket) :
    moveLastFront.run (List.ofFn ports) = List.ofFn (ports ∘ (finRotate n).symm) := by
  rw [moveLastFront_run]
  apply List.ext_getElem (by simp only [List.length_rotate,List.length_ofFn])
  intro i left right
  have indexBound : i < n := by simpa only [List.length_ofFn] using right
  simp only [List.getElem_rotate,List.length_ofFn,List.getElem_ofFn,Function.comp_apply]
  apply congrArg ports
  apply Fin.ext
  change (i+(n-1)) % n = ((finRotate n).symm ⟨i,indexBound⟩).val
  rw [finRotate_symm_val]
  change (i+(n-1)) % n = if i = 0 then n-1 else i-1
  by_cases first : i = 0
  · rw [first,ite_eq_left rfl,Nat.zero_add,Nat.mod_eq_of_lt (by omega : n-1<n)]
  · rw [ite_eq_right first,show i+(n-1) = (i-1)+n by omega,Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega : i-1<n)]

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}
    (cap : ResidueBoundaryGadget R (fun _ : Fin 2 => false))

def copyPortProgram (j : Fin 2) : Program ℕ TemplateSocket N_blackFaceNativeWireTemplate Socket :=
  let old := localSocketNumber (cap.ports j)
  let size := if old.1 then cap.input.graph.val.rightVertices else cap.input.graph.val.leftVertices
  let offset := multiplication.comp ((Program.identity N_blackFaceNativeWireTemplate).fanout (constant N_blackFaceNativeWireTemplate N_blackFaceNativeWireTemplate size))
  (constant N_blackFaceNativeWireTemplate boolBitEncoding old.1).fanout (add.comp (offset.fanout (constant N_blackFaceNativeWireTemplate N_blackFaceNativeWireTemplate old.2)))

private theorem copyPortProgram_run (j : Fin 2) (i : ℕ) :
    (copyPortProgram cap j).run i =
      let old := localSocketNumber (cap.ports j)
      (old.1,i * (if old.1 then cap.input.graph.val.rightVertices else cap.input.graph.val.leftVertices) + old.2) := by
  simp only [copyPortProgram,Program.fanout_run,Program.comp_run,constant_run,add_run,
    multiplication_run,Program.identity_run]

def capPortPairProgram : Program ℕ (List TemplateSocket) N_blackFaceNativeWireTemplate Sockets :=
  listFixedPrograms N_blackFaceNativeWireTemplate Socket (List.ofFn (copyPortProgram cap))

private theorem capPortPairProgram_run (i : ℕ) :
    (capPortPairProgram cap).run i = List.ofFn (fun j : Fin 2 => (copyPortProgram cap j).run i) := by
  simp [capPortPairProgram]

def repeatedCapPortProgram : Program ℕ (List TemplateSocket) U_blackFaceNativeWireTemplate Sockets :=
  (flattenFramedList Socket).comp ((mapFramedList (capPortPairProgram cap)).comp unaryRange)

private theorem repeatedCapPortProgram_run (n : ℕ) :
    (repeatedCapPortProgram cap).run n = List.ofFn (localSocketNumber ∘ (cap.repeatedBoundary n).ports) := by
  simp only [repeatedCapPortProgram,Program.comp_run,flattenFramedList_run,mapFramedList_run,unaryRange_run,
    List.ofFn_mul,← List.map_coe_finRange_eq_range,← List.ofFn_eq_map]
  apply congrArg List.flatten
  rw [List.map_ofFn]
  apply congrArg List.ofFn
  funext i
  rw [Function.comp_apply,capPortPairProgram_run]
  apply congrArg List.ofFn
  funext j
  have index : (⟨i.val*2+j.val,by have hi := i.isLt; have hj := j.isLt; omega⟩ : Fin (n*2)) =
      finProdFinEquiv (i,j) := by
    apply Fin.ext
    simp only [finProdFinEquiv_apply_val]
    omega
  simp only [Function.comp_apply,index,ResidueBoundaryGadget.repeatedBoundary_port,copyPortProgram_run]

/-- The printed native trace ports follow the physical contour
in the same numbering as the repeated marked graph. -/
def nativeFaceWirePortProgram : Program ℕ (List TemplateSocket) U_blackFaceNativeWireTemplate Sockets :=
  moveLastFront.comp (repeatedCapPortProgram cap)

/-- The wire port program at `n` lists the local socket numbers of the ports of the native face
    wire boundary of size `n`. -/
@[simp] theorem nativeFaceWirePortProgram_run (n : ℕ) :
    (nativeFaceWirePortProgram cap).run n =
      List.ofFn (localSocketNumber ∘ (nativeFaceWireBoundary cap n).ports) := by
  rw [nativeFaceWirePortProgram,Program.comp_run,repeatedCapPortProgram_run,moveLastFront_ofFn]
  rfl

/-- A face row writes the entire actual trace occurrence with its
original local marked edges and every original shared socket. -/
def checkerboardNativeWireFaceTemplateProgram :
    Program (List CheckerboardSocketPair) (TemplateOccurrence P) Visits (templateOccurrenceBits P) :=
  let width := framedListLengthUnary Visit
  let source := cap.input.repeatDiagramProgram.comp width
  let ports := (nativeFaceWirePortProgram cap).comp width
  let request := checkerboardTraceSocketRequestProgram.comp (ports.fanout (Program.identity Visits))
  source.fanout request

abbrev E_blackFaceNativeWireTemplate := templateOccurrenceBits P
abbrev BlackFaceNativeWireTemplate.Templates := listBitEncoding (E_blackFaceNativeWireTemplate (P := P))
abbrev BlackFaceNativeWireTemplate.Faces := prodBitEncoding Visits (listBitEncoding Visits)
abbrev BlackFaceNativeWireTemplate.Sites := prodBitEncoding (listBitEncoding checkerboardSiteSocketControlBits)
    (listBitEncoding checkerboardSiteSocketControlBits)

/-- Write selected and unopened native trace templates directly
from the seeded public input. The output preserves repeated visits. -/
def checkerboardNativeWireFaceBandsProgram :
    Program (SeededCheckerboardInput P) (TemplateOccurrence P × List (TemplateOccurrence P))
      (seededCheckerboardInputBits P) (prodBitEncoding E_blackFaceNativeWireTemplate Templates) :=
  let one := checkerboardNativeWireFaceTemplateProgram cap
  let faceRows := (projectSecond Visits Faces).comp (projectSecond Sites (prodBitEncoding Visits Faces))
  (one.parallel (mapFramedList one)).comp (faceRows.comp (seededCheckerboardSocketRosterProgram P))

section Exact

variable (leaf : R.PortCurrent)
    (compensated : ∀ j : Fin 2, R.CurrentNeutral false
      (cap.portCurrent j + (if j = 0 then leaf else -leaf)))
    (input : SeededCheckerboardInput P)

abbrev BlackFaceNativeWireTemplate.host := input.source.graph
abbrev BlackFaceNativeWireTemplate.Face := CheckerboardNativeFace (host input) input.seed
abbrev BlackFaceNativeWireTemplate.width (f : Face input) := checkerboardNativeFaceWidth (host input) input.seed f
abbrev BlackFaceNativeWireTemplate.shared (f : Face input) (p : Fin (width input f) × Fin 2) :=
  checkerboardNativeSharedAddress (host input) input.success
    (checkerboardNativeSocketWire (host input) input.success input.seed (.inr (.inr f)) p)

abbrev BlackFaceNativeWireTemplate.trace (f : Face input) :=
  nativeFaceWireTrace cap leaf compensated (width input f)

abbrev tracePiece (f : Face input) :=
  checkerboardNativeFacePiece (host input) input.success input.seed f
    (nativeFaceWireCurrent leaf (width input f)) (trace cap leaf compensated input f)

/-- The template of the actual trace at one named original face. -/
def checkerboardNativeWireFaceOccurrence (f : Face input) : TemplateOccurrence P :=
  (tracePiece cap leaf compensated input f).templateOccurrence finProdFinEquiv.symm (shared input f)

/-- The literal occurrence computed from the face's visit word is
the occurrence of the actual native trace in its natural logical
ordering. -/
theorem checkerboardNativeWireFaceTemplateProgram_exact (f : Face input) :
    (checkerboardNativeWireFaceTemplateProgram cap).run
        (checkerboardNativeFaceSocketRow (host input) input.success input.seed f) =
      checkerboardNativeWireFaceOccurrence cap leaf compensated input f := by
  have length : (checkerboardNativeFaceSocketRow (host input) input.success input.seed f).length = width input f :=
    List.length_ofFn
  simp only [checkerboardNativeWireFaceTemplateProgram,checkerboardNativeWireFaceOccurrence,Program.comp_run,Program.fanout_run,
    framedListLengthUnary_run,length,FieldedInput.repeatDiagramProgram_run,
    nativeFaceWirePortProgram_run,Program.identity_run]
  apply Prod.ext
  · have read := nativeFaceWireTrace_input cap leaf compensated (width input f)
    exact read.symm.trans (NativeOrderedRailPiece.nameSockets_input _ _ _).symm
  · change checkerboardTraceSocketRequestProgram.run
      (List.ofFn (localSocketNumber ∘ (nativeFaceWireBoundary cap (width input f)).ports),
        checkerboardNativeFaceSocketRow (host input) input.success input.seed f) =
      ((tracePiece cap leaf compensated input f).templateInput finProdFinEquiv.symm (shared input f) (0,0)).2.1
    have ports :
        List.ofFn (localSocketNumber ∘ (nativeFaceWireBoundary cap (width input f)).ports) =
          List.ofFn (localSocketNumber ∘ (trace cap leaf compensated input f).gadget.ports) :=
      congrArg List.ofFn (funext fun j => (nativeFaceWireTrace_ports cap leaf compensated (width input f) j).symm)
    rw [ports]
    exact checkerboardTraceSocketRequestProgram_named (host input) input.success input.seed f
      (nativeFaceWireCurrent leaf (width input f)) (trace cap leaf compensated input f)

/-- Both printed face bands are the ordered literal occurrences
of the native cyclic trace family, computed from the seed. -/
theorem checkerboardNativeWireFaceBandsProgram_exact :
    (checkerboardNativeWireFaceBandsProgram cap).run input =
      (checkerboardNativeWireFaceOccurrence cap leaf compensated input none,
        List.ofFn fun f : PublicCheckerboardTrace (host input) input.seed =>
          checkerboardNativeWireFaceOccurrence cap leaf compensated input (some f)) := by
  simp only [checkerboardNativeWireFaceBandsProgram,Program.comp_run,projectSecond_run]
  rw [seededCheckerboardSocketRoster_faces P input,Program.parallel_run,mapFramedList_run,List.map_ofFn]
  apply Prod.ext
  · exact checkerboardNativeWireFaceTemplateProgram_exact cap leaf compensated input none
  · apply congrArg List.ofFn
    funext f
    exact checkerboardNativeWireFaceTemplateProgram_exact cap leaf compensated input (some f)

end Exact

end SymPlGH.Record
