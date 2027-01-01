module

public import SymPlGH.Problem.Native.NativeRailRosterExact
public import SymPlGH.Problem.Native.NativeRailOrderedTemplate

/-!
# Place the checkerboard native templates in public coupon order

Left sites precede right sites. The signed rows follow, then the
selected face and the other face rows in their original order.
A literal ordered template keeps its actual named socket map
through this enumeration.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.NativeOrderedRailPiece

open SymPlGH.TwoSorted.NativeRailPiece

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}
    {Socket : Type} {side : Socket → Bool}
    (G : NativeOrderedRailPiece R Socket side)
    (logical : Fin G.width ≃ Socket) (shared : Socket → TemplateSocket)

/-- The literal data before the roster supplies private starts. -/
def templateOccurrence : TemplateOccurrence P :=
  (G.gadget.input,(G.templateInput logical shared (0,0)).2.1)

/-- Placing a template occurrence at given starts gives the template input at those starts. -/
theorem templateOccurrence_place (starts : ℕ × ℕ) :
    ((G.templateOccurrence logical shared).1,(G.templateOccurrence logical shared).request starts) =
      G.templateInput logical shared starts := rfl

variable (initial : ℕ × ℕ) (entries : List (TemplateOccurrence P)) (i : Fin entries.length)

/-- At a named actual template, the batch writer emits the original
coupon with precisely its socket and compact private addresses. -/
theorem templateRosterProgram_namedPiece
    (sameTemplate : entries.get i = G.templateOccurrence logical shared) :
    let starts := rosterStarts P initial entries i.val
    let request := (G.templateInput logical shared starts).2
    ((templateRosterProgram P).run (initial,entries)).2[i.val]? =
      some (fromPortAddresses G.gadget.input G.ports (fun s => (shared s).2)
        (fun p => TemplateAddresses.privateAtLocal G.gadget.input request p.val)) := by
  intro starts request
  rw [templateRosterProgram_piece,sameTemplate,templateOccurrence_place]
  exact congrArg some (G.templateSerializer_named logical shared starts)

end SymPlGH.TwoSorted.NativeOrderedRailPiece

namespace SymPlGH.Record

open SymPlGH SymPlGH.Complexity.Structured SymPlGH.TwoSorted
open SymPlGH.TwoSorted.NativeRailPiece

variable {l r : ℕ} (P : Presentation l r)

/-- The checkerboard's left and right sites, signed occurrences,
selected trace, and unopened trace occurrences. -/
abbrev CheckerboardNativeTemplateBands :=
  (List (TemplateOccurrence P) × List (TemplateOccurrence P)) ×
    (List (TemplateOccurrence P) × (TemplateOccurrence P × List (TemplateOccurrence P)))

abbrev E_blackFaceNativeTemplateBands := templateOccurrenceBits P
abbrev Rows_blackFaceNativeTemplateBands := listBitEncoding (E_blackFaceNativeTemplateBands P)
abbrev BlackFaceNativeTemplateBands.Sites := prodBitEncoding (Rows_blackFaceNativeTemplateBands P) (Rows_blackFaceNativeTemplateBands P)
open BlackFaceNativeTemplateBands
abbrev BlackFaceNativeTemplateBands.Faces := prodBitEncoding (E_blackFaceNativeTemplateBands P) (Rows_blackFaceNativeTemplateBands P)
abbrev BlackFaceNativeTemplateBands.Suffix := prodBitEncoding (Rows_blackFaceNativeTemplateBands P) (Faces P)
abbrev Counts_blackFaceNativeTemplateBands := prodBitEncoding unaryNatBitEncoding unaryNatBitEncoding

/-- The bit encoding of `CheckerboardNativeTemplateBands P`. -/
abbrev checkerboardNativeTemplateBandsBits : BitEncoding (CheckerboardNativeTemplateBands P) :=
  prodBitEncoding (Sites P) (Suffix P)

/-- The template occurrences of the bands. -/
def checkerboardNativeTemplates (bands : CheckerboardNativeTemplateBands P) : List (TemplateOccurrence P) :=
  bands.1.1 ++ bands.1.2 ++ bands.2.1 ++ bands.2.2.1 :: bands.2.2.2

def enumerateBands :
    Program (CheckerboardNativeTemplateBands P) (List (TemplateOccurrence P))
      (checkerboardNativeTemplateBandsBits P) (Rows_blackFaceNativeTemplateBands P) :=
  let append := appendFramedList (E_blackFaceNativeTemplateBands P)
  let original := projectFirst (Sites P) (Suffix P)
  let sites := append.comp original
  let suffix := projectSecond (Sites P) (Suffix P)
  let signed := (projectFirst (Rows_blackFaceNativeTemplateBands P) (Faces P)).comp suffix
  let face := (projectSecond (Rows_blackFaceNativeTemplateBands P) (Faces P)).comp suffix
  let selected := (singletonFramedList (E_blackFaceNativeTemplateBands P)).comp ((projectFirst (E_blackFaceNativeTemplateBands P) (Rows_blackFaceNativeTemplateBands P)).comp face)
  let other := (projectSecond (E_blackFaceNativeTemplateBands P) (Rows_blackFaceNativeTemplateBands P)).comp face
  let before := append.comp (sites.fanout signed)
  append.comp (before.fanout (append.comp (selected.fanout other)))

private theorem enumerateBands_run (bands : CheckerboardNativeTemplateBands P) :
    (enumerateBands P).run bands = checkerboardNativeTemplates P bands := by
  rcases bands with ⟨⟨left,right⟩,signed,selected,unopened⟩
  simp only [enumerateBands,checkerboardNativeTemplates,Program.comp_run,Program.fanout_run,
    projectFirst_run,projectSecond_run,appendFramedList_run,singletonFramedList_run,List.singleton_append,List.append_assoc]

/-- Serialize the checkerboard roster in the same four-band order
as the source socket and contour writer. -/
def checkerboardNativeTemplateRosterProgram :
    Program ((ℕ × ℕ) × CheckerboardNativeTemplateBands P) NativeRailPlacement
      (prodBitEncoding Counts_blackFaceNativeTemplateBands (checkerboardNativeTemplateBandsBits P)) nativeRailPlacementBits :=
  (templateRosterProgram P).comp
    ((projectFirst Counts_blackFaceNativeTemplateBands (checkerboardNativeTemplateBandsBits P)).fanout
      ((enumerateBands P).comp (projectSecond Counts_blackFaceNativeTemplateBands (checkerboardNativeTemplateBandsBits P))))

/-- The template roster program lays out the native templates of the bands with the shared numbers. -/
theorem checkerboardNativeTemplateRosterProgram_run (shared : ℕ × ℕ) (bands : CheckerboardNativeTemplateBands P) :
    (checkerboardNativeTemplateRosterProgram P).run (shared,bands) =
      templateRosterLayout P shared (checkerboardNativeTemplates P bands) := by
  simp only [checkerboardNativeTemplateRosterProgram,Program.comp_run,Program.fanout_run,projectFirst_run,
    projectSecond_run,enumerateBands_run,templateRosterProgram_run]

end SymPlGH.Record
