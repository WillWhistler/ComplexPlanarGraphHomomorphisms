module

public import SymPlGH.Problem.BlackFace.BlackFaceNativeSocketRosterRead
public import SymPlGH.Problem.Native.NativeRailOrderedTemplate

/-!
# Serialize an actual face trace at its printed black visits

Each visit contributes its row and column socket in logical input
order. The trace is an input-only operator, so its physical port
order reverses that full word. The numeric serializer uses that
same reflected order and keeps the template's literal local rows.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Complexity.Structured SymPlGH.TwoSorted
open SymPlGH.TwoSorted.NativeRailPiece

abbrev N_blackFaceTraceRailTemplate := natBitEncoding
abbrev Rows_blackFaceTraceRailTemplate := listBitEncoding N_blackFaceTraceRailTemplate
abbrev Socket_blackFaceTraceRailTemplate := templateSocketBits
abbrev Sockets_blackFaceTraceRailTemplate := listBitEncoding Socket_blackFaceTraceRailTemplate
abbrev BlackFaceTraceRailTemplate.SocketPair := prodBitEncoding Socket_blackFaceTraceRailTemplate Socket_blackFaceTraceRailTemplate
open BlackFaceTraceRailTemplate
abbrev BlackFaceTraceRailTemplate.Visit := checkerboardSocketPairBits
abbrev BlackFaceTraceRailTemplate.Visits := listBitEncoding Visit
private abbrev Start := prodBitEncoding N_blackFaceTraceRailTemplate N_blackFaceTraceRailTemplate

/-- The template sockets of a row of socket pairs. -/
def checkerboardFaceLogicalSocketWord (row : List CheckerboardSocketPair) : List TemplateSocket :=
  row.flatMap (fun j => [j.2.1,j.2.2])

def faceLogicalSocketProgram : Program (List CheckerboardSocketPair) (List TemplateSocket) Visits Sockets_blackFaceTraceRailTemplate :=
  let visit := (listFixedPrograms SocketPair Socket_blackFaceTraceRailTemplate [projectFirst Socket_blackFaceTraceRailTemplate Socket_blackFaceTraceRailTemplate,projectSecond Socket_blackFaceTraceRailTemplate Socket_blackFaceTraceRailTemplate]).comp
    (projectSecond N_blackFaceTraceRailTemplate SocketPair)
  (flattenFramedList Socket_blackFaceTraceRailTemplate).comp (mapFramedList visit)

private theorem faceLogicalSocketProgram_run (row : List CheckerboardSocketPair) :
    faceLogicalSocketProgram.run row = checkerboardFaceLogicalSocketWord row := by
  simp only [faceLogicalSocketProgram,checkerboardFaceLogicalSocketWord,Program.comp_run,flattenFramedList_run,
    mapFramedList_run,List.flatMap_def]
  apply congrArg List.flatten
  apply List.map_congr_left
  intro j _
  rfl

def reverseSocketIndices : Program (List TemplateSocket) (List ℕ) Sockets_blackFaceTraceRailTemplate Rows_blackFaceTraceRailTemplate :=
  (reverseFramedList N_blackFaceTraceRailTemplate).comp ((mapFramedList (projectFirst N_blackFaceTraceRailTemplate Socket_blackFaceTraceRailTemplate)).comp (enumerateFramedList Socket_blackFaceTraceRailTemplate))

private theorem reverseSocketIndices_ofFn {n : ℕ} (word : Fin n → TemplateSocket) :
    reverseSocketIndices.run (List.ofFn word) = List.ofFn (Fin.val ∘ (Fin.revPerm : Equiv.Perm (Fin n))) := by
  simp only [reverseSocketIndices,Program.comp_run,reverseFramedList_run,mapFramedList_run,
    enumerateFramedList_run,List.mapIdx_eq_ofFn,List.map_ofFn,List.length_ofFn,Function.comp_def,projectFirst_run]
  apply List.ext_getElem (by simp only [List.length_reverse,List.length_ofFn])
  intro i before after
  simp only [List.getElem_reverse,List.length_ofFn,List.getElem_ofFn]
  change n - 1 - i = (Fin.rev (⟨i,by simpa only [List.length_ofFn] using after⟩ : Fin n)).val
  simp only [Fin.val_rev]
  omega

abbrev BlackFaceTraceRailTemplate.Physical := prodBitEncoding Sockets_blackFaceTraceRailTemplate (prodBitEncoding Rows_blackFaceTraceRailTemplate Sockets_blackFaceTraceRailTemplate)

/-- Build the local port, logical permutation, and shared-address
words used by the native trace serializer. -/
def checkerboardTraceSocketRequestProgram :
    Program (List TemplateSocket × List CheckerboardSocketPair)
      (List TemplateSocket × (List ℕ × List TemplateSocket))
      (prodBitEncoding Sockets_blackFaceTraceRailTemplate Visits) Physical :=
  let localPorts := projectFirst Sockets_blackFaceTraceRailTemplate Visits
  let logical := faceLogicalSocketProgram.comp (projectSecond Sockets_blackFaceTraceRailTemplate Visits)
  localPorts.fanout ((reverseSocketIndices.comp logical).fanout logical)

variable {l r : ℕ} (P : Presentation l r)

variable (input : PlaneInput)
    (success : (numberedCheckerboardProgram.run (numericCheckerboardTables (publicBlockFaceMap input))).1 = true)
    (seed : PublicBlackDart input) (f : CheckerboardNativeFace input seed)

abbrev BlackFaceTraceRailTemplate.width := checkerboardNativeFaceWidth input seed f
abbrev BlackFaceTraceRailTemplate.shared (j : Fin (width input seed f) × Fin 2) :=
  checkerboardNativeSharedAddress input success (checkerboardNativeSocketWire input success seed (.inr (.inr f)) j)

private theorem faceLogical_eq :
    checkerboardFaceLogicalSocketWord (checkerboardNativeFaceSocketRow input success seed f) =
      List.ofFn (shared input success seed f ∘ finProdFinEquiv.symm) := by
  unfold checkerboardFaceLogicalSocketWord checkerboardNativeFaceSocketRow
  simp only [List.flatMap_def,List.map_ofFn]
  change (List.ofFn (fun j : Fin (width input seed f) =>
    [shared input success seed f (j,0),shared input success seed f (j,1)])).flatten = _
  conv_rhs => rw [List.ofFn_mul]
  apply congrArg List.flatten
  apply congrArg List.ofFn
  funext j
  change List.ofFn (fun rail : Fin 2 => shared input success seed f (j,rail)) = List.ofFn _
  apply congrArg List.ofFn
  funext rail
  apply congrArg (shared input success seed f)
  apply finProdFinEquiv.injective
  rw [Equiv.apply_symm_apply]
  apply Fin.ext
  change rail.val + 2*j.val = j.val*2 + rail.val
  omega

variable {P} {R : ResiduePalette P}
    (current : Fin (width input seed f*2) → R.PortCurrent)
    (trace : MarkedRectangularOperator R (fun _ : Fin (width input seed f*2) => false)
      Fin.elim0 current Fin.elim0) (starts : ℕ × ℕ)

abbrev BlackFaceTraceRailTemplate.piece := checkerboardNativeFacePiece input success seed f current trace

/-- The input request is the literal physical trace's own named
socket word, before the private starts are assigned. -/
theorem checkerboardTraceSocketRequestProgram_named :
    checkerboardTraceSocketRequestProgram.run
      (List.ofFn (localSocketNumber ∘ trace.gadget.ports),checkerboardNativeFaceSocketRow input success seed f) =
      ((piece input success seed f current trace).templateInput finProdFinEquiv.symm
        (shared input success seed f) (0,0)).2.1 := by
  simp only [checkerboardTraceSocketRequestProgram,Program.comp_run,Program.fanout_run,
    projectFirst_run,projectSecond_run,faceLogicalSocketProgram_run,faceLogical_eq,reverseSocketIndices_ofFn]
  unfold piece checkerboardNativeFacePiece
  rw [NativeOrderedRailPiece.nameSockets_templateInput]
  have order : (Fin.revPerm.trans finProdFinEquiv.symm).trans
      (finProdFinEquiv : Fin (width input seed f) × Fin 2 ≃ Fin (width input seed f*2)) = Fin.revPerm := by
    apply Equiv.ext
    intro i
    exact finProdFinEquiv.apply_symm_apply i.rev
  rw [Equiv.symm_symm,order]
  rfl

end SymPlGH.Record
