module

public import SymPlGH.Problem.Native.NativePortMarkWordRead
public import SymPlGH.Problem.BlackFace.BlackFaceNativeIsolatedSite
public import SymPlGH.Problem.BlackFace.BlackFaceNativeTemplateBands

/-!
# Serialize the literal zero-degree checkerboard site

The original marked point stays on its own shore and has no
shared sockets. All mark occurrences remain at the single root.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open SymPlGH SymPlGH.Complexity.Structured SymPlGH.TwoSorted.NativeRailPiece

abbrev BlackFaceIsolatedSiteTemplate.W := listBitEncoding natBitEncoding
open BlackFaceIsolatedSiteTemplate
private abbrev Args := prodBitEncoding templateSocketBits W
abbrev SocketRows_blackFaceIsolatedSiteTemplate := prodBitEncoding (listBitEncoding templateSocketBits)
  (prodBitEncoding W (listBitEncoding templateSocketBits))

variable {l r : ℕ} {P : Presentation l r} (R : ResiduePalette P) (side : Bool)

abbrev BlackFaceIsolatedSiteTemplate.bare := (PlacedUnaryField.barePoint R side).gadget
abbrev BlackFaceIsolatedSiteTemplate.addr := (localSocketNumber ((bare R side).ports 0)).2

/-- The bit encoding of `NumberedShoreWord P side`. -/
abbrev numberedShoreWordBits : BitEncoding (NumberedShoreWord P side) :=
  BitEncoding.restrict W (fun word => ∀ i ∈ word, i < shoreMarkCount P side)

private def appendPointRequest (word : NumberedShoreWord P side) : MarkAppendRequest P :=
  ⟨((bare R side).input,((side,addr R side),word.val)),word.property⟩

def appendPointInputProgram :
    Program (NumberedShoreWord P side) (MarkAppendRequest P)
      (numberedShoreWordBits side) (markAppendRequestBits P) :=
  let B := numberedShoreWordBits (P := P) side
  let input := constant B (fieldedInputBits P) (bare R side).input
  let root := constant B templateSocketBits (side,addr R side)
  let labels := (Program.identity W).restrictInput
    (predicate := fun w => ∀ i ∈ w, i < shoreMarkCount P side)
  (input.fanout (root.fanout labels)).certifyOutput (fun word => word.property)

/-- Print the zero-degree original point as a closed native
template. Its private root carries exactly the original word. -/
def isolatedNativeSiteTemplateProgram :
    Program (NumberedShoreWord P side) (TemplateOccurrence P)
      (numberedShoreWordBits side) (templateOccurrenceBits P) :=
  let body := (fieldedAppendMarkWordProgram P).comp (appendPointInputProgram R side)
  body.fanout (constant (numberedShoreWordBits side) SocketRows_blackFaceIsolatedSiteTemplate ([],([],[])))

set_option backward.isDefEq.respectTransparency false in
private theorem appendPointInput_exact (word : NumberedShoreWord P side) :
    (appendPointRequest R side word).output =
      (PlacedUnaryField.ofWord R side (word.labels side)).gadget.input := by
  have unmarked := (PlacedUnaryField.barePoint R side).unmarked
  cases side
  · rcases root : (bare R false).ports 0 with v | v
    · have empty : (bare R false).input.leftMarks v = [] := unmarked.1 v ⟨0,root⟩
      change (bare R false).input.appendMarkWordAt false (addr R false) (word.labels false) =
        ((bare R false).replaceUnaryRootRows (word.labels false) []).input
      rw [show addr R false = v.val from congrArg (fun p => (localSocketNumber p).2) root]
      simp only [FieldedInput.appendMarkWordAt,ResidueBoundaryGadget.replaceUnaryRootRows]
      congr 1
      · funext j
        by_cases same : j = v
        · subst j
          simp [root,empty]
        · have apart : Sum.inl j ≠ (bare R false).ports 0 := by
            rw [root]
            exact fun eq => same (Sum.inl.inj eq)
          rw [ite_eq_right apart,ite_eq_right (fun eq => same (Fin.ext eq)),List.append_nil]
    · have typed := (bare R false).typed 0
      rw [root] at typed
      cases typed
  · rcases root : (bare R true).ports 0 with v | v
    · have typed := (bare R true).typed 0
      rw [root] at typed
      cases typed
    · have empty : (bare R true).input.rightMarks v = [] := unmarked.2 v ⟨0,root⟩
      change (bare R true).input.appendMarkWordAt true (addr R true) (word.labels true) =
        ((bare R true).replaceUnaryRootRows [] (word.labels true)).input
      rw [show addr R true = v.val from congrArg (fun p => (localSocketNumber p).2) root]
      simp only [FieldedInput.appendMarkWordAt,ResidueBoundaryGadget.replaceUnaryRootRows]
      congr 1
      · funext j
        by_cases same : j = v
        · subst j
          simp [root,empty]
        · have apart : Sum.inr j ≠ (bare R true).ports 0 := by
            rw [root]
            exact fun eq => same (Sum.inr.inj eq)
          rw [ite_eq_right apart,ite_eq_right (fun eq => same (Fin.ext eq)),List.append_nil]

/-- Running `isolatedNativeSiteTemplateProgram` on `word` returns `((PlacedUnaryField.ofWord R side
    (word.labels side)).gadget.input,([],([],[])))`. -/
theorem isolatedNativeSiteTemplateProgram_run (word : NumberedShoreWord P side) :
    (isolatedNativeSiteTemplateProgram R side).run word =
      ((PlacedUnaryField.ofWord R side (word.labels side)).gadget.input,([],([],[]))) := by
  change ((appendPointRequest R side word).output,([],([],[]))) = _
  exact congrArg (fun input => (input,([],([],[])))) (appendPointInput_exact R side word)

end SymPlGH.TwoSorted

namespace SymPlGH.Record

open SymPlGH.Source SymPlGH.TwoSorted NativeRailPiece

variable {l r : ℕ} {P : Presentation l r} (R : ResiduePalette P)
    (input : SeededCheckerboardInput P) (legal : R.Law input.source)
    (v : PublicExteriorSite input.source.graph)
    (isolated : v.elim input.source.graph.val.leftDegree input.source.graph.val.rightDegree = 0)

abbrev BlackFaceIsolatedSiteTemplate.piece := checkerboardNativeIsolatedSite R input legal v isolated
open BlackFaceIsolatedSiteTemplate

/-- On the shore word of an isolated site's marked word, the isolated native site template program
    returns the template occurrence of the site's piece. -/
theorem isolatedNativeSiteTemplateProgram_exact
    (logical : Fin (piece R input legal v isolated).width ≃ CheckerboardSiteRailSlot input.source.graph v)
    (shared : CheckerboardSiteRailSlot input.source.graph v → TemplateSocket) :
    (isolatedNativeSiteTemplateProgram R (shoreSide v)).run
        (NumberedShoreWord.ofMarks (shoreSide v) (checkerboardOriginalMarkedWord P input v)) =
      (piece R input legal v isolated).templateOccurrence logical shared := by
  rw [isolatedNativeSiteTemplateProgram_run,NumberedShoreWord.labels_ofMarks]
  apply Prod.ext
  · exact (checkerboardNativeIsolatedSite_input R input legal v isolated).symm
  · let G := piece R input legal v isolated
    have empty : IsEmpty (Fin G.width) :=
      logical.isEmpty_congr.mpr (checkerboardSiteRailSlot_isEmpty input v isolated)
    have nil {T : Type} (w : Fin G.width → T) : List.ofFn w = [] := by
      apply List.length_eq_zero_iff.mp
      rw [List.length_ofFn]
      simpa only [Fintype.card_fin] using
        (Fintype.card_eq_zero_iff.mpr empty : Fintype.card (Fin G.width) = 0)
    change ([],[],[]) = (TemplateAddresses.ofPorts G.gadget.input G.gadget.ports
      (G.order.trans logical.symm) (shared ∘ logical) (0,0)).1
    unfold TemplateAddresses.ofPorts
    rw [nil,nil,nil]

end SymPlGH.Record
