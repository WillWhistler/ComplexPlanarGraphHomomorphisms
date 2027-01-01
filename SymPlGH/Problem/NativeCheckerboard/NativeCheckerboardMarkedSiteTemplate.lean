module

public import SymPlGH.Problem.NativeCheckerboard.NativeCheckerboardNumberedSite
public import SymPlGH.Problem.NativeCheckerboard.NativeCheckerboardExteriorProgram
public import SymPlGH.Problem.Numbered.NumberedMarkedRootTemplate
public import SymPlGH.Problem.BlackFace.BlackFaceIsolatedSiteTemplate

/-!
# Print the marked native site at arbitrary degree

The degree selects the numbered layout. The original
mark list is appended at its fine-colour root. The computed
physical exterior is assigned the supplied shared socket word.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record.CheckerboardSiteCoupon

open SymPlGH SymPlGH.Source SymPlGH.Complexity.Structured
open SymPlGH.TwoSorted MarkedRectangularOperator NativeRailPiece NativeRailPlacement

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} {side : Bool}
    {grade leaf : R.PortCurrent} (D : CheckerboardSiteCouponMenu R side false grade leaf)

abbrev U_nativeCheckerboardMarkedSiteTemplate := unaryNatBitEncoding
abbrev N_nativeCheckerboardMarkedSiteTemplate := natBitEncoding
abbrev Sockets_nativeCheckerboardMarkedSiteTemplate := listBitEncoding templateSocketBits
abbrev Marks_nativeCheckerboardMarkedSiteTemplate := numberedShoreWordBits (P := P) side
abbrev Controls_nativeCheckerboardMarkedSiteTemplate := prodBitEncoding (Marks_nativeCheckerboardMarkedSiteTemplate (P := P) (side := side)) Sockets_nativeCheckerboardMarkedSiteTemplate

/-- The input of the marked site template. -/
abbrev SiteMarkedTemplateInput (P : Presentation l r) (side : Bool) :=
  ℕ × (NumberedShoreWord P side × List TemplateSocket)

/-- The bit encoding of `SiteMarkedTemplateInput P side`. -/
abbrev siteMarkedTemplateInputBits (P : Presentation l r) (side : Bool) :
    BitEncoding (SiteMarkedTemplateInput P side) :=
  prodBitEncoding U_nativeCheckerboardMarkedSiteTemplate (Controls_nativeCheckerboardMarkedSiteTemplate (P := P) (side := side))

/-- The polynomial-time program sending `n` to `numberedSiteLayout D n`. -/
def numberedSiteFieldedLayoutProgram :
    Program ℕ (FieldedLayout P) U_nativeCheckerboardMarkedSiteTemplate (fieldedLayoutBits P) :=
  (checkerboardLocalSiteLayoutProgram D).certifyOutput (predicate := FieldedGeometry P) (by
    intro n
    rw [← numberedSiteLayout_run D n]
    exact (numberedSiteLayout D n).property)

/-- Running `numberedSiteFieldedLayoutProgram` on `n` returns `numberedSiteLayout D n`. -/
theorem numberedSiteFieldedLayoutProgram_run (n : ℕ) :
    (numberedSiteFieldedLayoutProgram D).run n = numberedSiteLayout D n :=
  Subtype.ext (numberedSiteLayout_run D n).symm

/-- The polynomial-time program sending `n` to `(numberedSite D n).gadget.input`. -/
def numberedSiteFieldedProgram :
    Program ℕ (FieldedInput P) U_nativeCheckerboardMarkedSiteTemplate (fieldedInputBits P) :=
  (fieldedProgram P).comp (numberedSiteFieldedLayoutProgram D)

/-- Running `numberedSiteFieldedProgram` on `n` returns `(numberedSite D n).gadget.input`. -/
theorem numberedSiteFieldedProgram_run (n : ℕ) :
    (numberedSiteFieldedProgram D).run n = (numberedSite D n).gadget.input := by
  rw [numberedSiteFieldedProgram,Program.comp_run,numberedSiteFieldedLayoutProgram_run,numberedSite_input]

def requestProgram :
    Program (SiteMarkedTemplateInput P side) (NumberedMarkedRootTemplateInput P)
      (siteMarkedTemplateInputBits P side) (numberedMarkedRootTemplateInputBits P) :=
  let I := siteMarkedTemplateInputBits P side
  let A := Controls_nativeCheckerboardMarkedSiteTemplate (P := P) (side := side)
  let stage := projectFirst U_nativeCheckerboardMarkedSiteTemplate A
  let input := projectSecond U_nativeCheckerboardMarkedSiteTemplate A
  let mark := (projectFirst (Marks_nativeCheckerboardMarkedSiteTemplate (P := P) (side := side)) Sockets_nativeCheckerboardMarkedSiteTemplate).comp input
  let vals := (Program.identity (listBitEncoding N_nativeCheckerboardMarkedSiteTemplate)).restrictInput
    (predicate := fun labels => ∀ i ∈ labels, i < shoreMarkCount P side)
  let root := constant I templateSocketBits (side,0)
  let fielded := (numberedSiteFieldedProgram D).comp stage
  let append := (fielded.fanout (root.fanout (vals.comp mark))).certifyOutput
    (fun v => v.2.1.property)
  let localPorts := (siteExteriorProgram side).comp stage
  let shared := (projectSecond (Marks_nativeCheckerboardMarkedSiteTemplate (P := P) (side := side)) Sockets_nativeCheckerboardMarkedSiteTemplate).comp input
  append.fanout (localPorts.fanout shared)

/-- A single polynomial-time local serializer for every degree. -/
def siteMarkedTemplateProgram :
    Program (SiteMarkedTemplateInput P side) (TemplateOccurrence P)
      (siteMarkedTemplateInputBits P side) (templateOccurrenceBits P) :=
  (numberedMarkedRootTemplateProgram P).comp (requestProgram D)

private theorem rootAddress_number (n : ℕ) :
    localSocketNumber ((numberedSite D n).gadget.ports (Fin.castAdd (checkerboardSiteArity n) (0 : Fin 1).rev)) =
      (side,0) := by
  exact (congrArg localSocketNumber (numberedSite_port D n _)).trans
    (layoutExterior_root D n (0 : Fin 1).rev)

private theorem physical_word (n : ℕ) :
    (siteExteriorProgram side).run n =
      List.ofFn (fun i : Fin (0+checkerboardSiteArity n) =>
        localSocketNumber ((numberedSite D n).gadget.ports
          (Fin.natAdd 1 ((finCongr (Nat.zero_add (checkerboardSiteArity n))) i)))) := by
  rw [siteExteriorProgram_layout D n]
  let arity := checkerboardSiteArity n
  let read := fun i : Fin (0+arity) =>
    localSocketNumber ((numberedSite D n).gadget.ports (Fin.natAdd 1 (finCongr (Nat.zero_add arity) i)))
  change _ = List.ofFn read
  rw [List.ofFn_congr (Nat.zero_add arity)]
  apply congrArg List.ofFn
  funext i
  have cast : (finCongr (Nat.zero_add arity)) (Fin.cast (Nat.zero_add arity).symm i) = i :=
    (finCongr (Nat.zero_add arity)).apply_symm_apply i
  change localSocketNumber (layoutExterior D n (Fin.natAdd 1 i)) =
    localSocketNumber ((numberedSite D n).gadget.ports
      (Fin.natAdd 1 (finCongr (Nat.zero_add arity) (Fin.cast (Nat.zero_add arity).symm i))))
  rw [cast,numberedSite_port]
  rfl

private theorem requestProgram_exact (n : ℕ) (marks : NumberedShoreWord P side)
    {Socket : Type} (order : Fin (0+checkerboardSiteArity n) ≃ Socket)
    (shared : Socket → TemplateSocket) :
    (requestProgram D).run (n,(marks,List.ofFn (shared ∘ order))) =
      (numberedSite D n).markedRootTemplateInput marks order shared := by
  apply Prod.ext
  · apply Subtype.ext
    change ((numberedSiteFieldedProgram D).run n,((side,0),marks.val)) = _
    rw [numberedSiteFieldedProgram_run]
    exact congrArg (fun k : ℕ => ((numberedSite D n).gadget.input,((side,k),marks.val)))
      (congrArg Prod.snd (rootAddress_number D n)).symm
  · apply Prod.ext
    · exact physical_word D n
    · rfl

/-- The site marked template program returns the template occurrence of the closed numbered site
    with the given marks and named sockets. -/
theorem siteMarkedTemplateProgram_exact (n : ℕ) (marks : NumberedShoreWord P side)
    (balanced : shoreComponent R side (checkerboardWorkCurrent grade n) =
      -(EffectiveProduct.markGrade R side (marks.labels side) : ZMod (R.shoreOrder side)))
    {Socket : Type} (order : Fin (0+checkerboardSiteArity n) ≃ Socket)
    (shared : Socket → TemplateSocket)
    (typed : operatorContour (Fin.elim0 : Fin 0 → Bool) (checkerboardSiteShore side false n) =
      (Prod.fst ∘ shared) ∘ order) :
    (siteMarkedTemplateProgram D).run (n,(marks,List.ofFn (shared ∘ order))) =
      (NativeOrderedRailPiece.nameSockets
        (closeNumberedMarkedRoot (numberedSite D n) (marks.labels side) balanced).gadget
        order typed).templateOccurrence order shared := by
  rw [siteMarkedTemplateProgram,Program.comp_run,requestProgram_exact D]
  exact numberedMarkedRootTemplateProgram_exact (numberedSite D n) marks balanced order shared typed

/-- Closing the numbered site with a balanced mark word gives the same table as closing the actual
    rooted site at the marked point. -/
theorem numberedSiteClosed_table (n : ℕ) (marks : NumberedShoreWord P side)
    (balanced : shoreComponent R side (checkerboardWorkCurrent grade n) =
      -(EffectiveProduct.markGrade R side (marks.labels side) : ZMod (R.shoreOrder side)))
    (pins : Fin (checkerboardSiteArity n) → Fin l ⊕ Fin r) :
    (closeNumberedMarkedRoot (numberedSite D n) (marks.labels side) balanced).table pins Fin.elim0 =
      (closeMarkedPoint R side (marks.labels side) (checkerboardWorkCurrent grade n) balanced
        (actualRootedSite D n)).table pins Fin.elim0 := by
  rw [closeNumberedMarkedRoot_table,closeMarkedPoint_table,closeMarkedPoint_table,numberedSite_table]

end SymPlGH.Record.CheckerboardSiteCoupon
