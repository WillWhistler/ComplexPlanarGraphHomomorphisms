module

public import SymPlGH.Problem.Fielded.FieldedCheckerboardInitial
public import SymPlGH.Problem.BlackFace.BlackFaceNativeSocketRosterRead
public import SymPlGH.Problem.BlackFace.BlackFaceIsolatedMarks

/-!
# Read the initial roots, hosts and signed owners

Each root keeps its original contour sockets and the full word of
site marks. Its coefficient is the exact coordinatewise product
of those marks. The signed and host rows come from the same seed
and retain the original edge and black dart numbers.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Source SymPlGH.Bridge SymPlGH.Complexity.Structured
open SymPlGH.TwoSorted

variable {l r : ℕ} (P : Presentation l r)

/-- An initial root: a site control and its sockets. -/
abbrev CheckerboardInitialRoot := CheckerboardSiteSocketControl × List P.field.K

/-- The bit encoding of `CheckerboardInitialRoot P`. -/
abbrev checkerboardInitialRootBits : BitEncoding (CheckerboardInitialRoot P) :=
  prodBitEncoding checkerboardSiteSocketControlBits
    (listBitEncoding (valueBitEncoding P.field.toValueCodecPresentation))

abbrev FieldedCheckerboardInitialRoster.Roots := listBitEncoding (checkerboardInitialRootBits P)
open FieldedCheckerboardInitialRoster
abbrev Site_fieldedCheckerboardInitialRoster := checkerboardSiteSocketControlBits
abbrev FieldedCheckerboardInitialRoster.Sites := listBitEncoding Site_fieldedCheckerboardInitialRoster
abbrev Edges_fieldedCheckerboardInitialRoster := listBitEncoding checkerboardSocketPairBits
abbrev FieldedCheckerboardInitialRoster.Hosts := prodBitEncoding Edges_fieldedCheckerboardInitialRoster (listBitEncoding Edges_fieldedCheckerboardInitialRoster)
abbrev FieldedCheckerboardInitialRoster.Owners := prodBitEncoding Edges_fieldedCheckerboardInitialRoster Hosts

/-- The initial roster of roots and hosts. -/
abbrev CheckerboardInitialRoster :=
  (List (CheckerboardInitialRoot P) × List (CheckerboardInitialRoot P)) ×
    (List CheckerboardSocketPair × (List CheckerboardSocketPair × List (List CheckerboardSocketPair)))

/-- The bit encoding of `CheckerboardInitialRoster P`. -/
abbrev checkerboardInitialRosterBits : BitEncoding (CheckerboardInitialRoster P) :=
  prodBitEncoding (prodBitEncoding (Roots P) (Roots P)) Owners

def FieldedCheckerboardInitialRoster.rootMarks {q : ℕ} (fields : List (Fin q → P.field.K)) :
    Program (List CheckerboardSiteSocketControl) (List (CheckerboardInitialRoot P)) Sites (Roots P) := by
  let flags := listBitEncoding (prodBitEncoding exteriorSiteFlagBits
    (listBitEncoding checkerboardSocketAddressBits))
  let read := (checkerboardMarkVectorProgram P.field.toValueCodecPresentation fields).comp
    (projectSecond flags (listBitEncoding natBitEncoding))
  exact mapFramedList ((Program.identity Site_fieldedCheckerboardInitialRoster).fanout read)

private theorem rootMarks_exact {q n : ℕ} (fields : List (Fin q → P.field.K))
    (marks : Fin n → List (Fin fields.length)) (flags : Fin n → List (ExteriorSiteFlag × List CheckerboardSocketAddress)) :
    (rootMarks P fields).run (List.ofFn (fun v => (flags v,(marks v).map Fin.val))) =
      List.ofFn (fun v => ((flags v,(marks v).map Fin.val),
        List.ofFn (fun c : Fin q => ((marks v).map (fun tag => fields.get tag c)).prod))) := by
  simp only [rootMarks,mapFramedList_run,List.map_ofFn]
  apply congrArg List.ofFn
  funext v
  change ((flags v,(marks v).map Fin.val),
    (checkerboardMarkVectorProgram P.field.toValueCodecPresentation fields).run ((marks v).map Fin.val)) = _
  exact congrArg (fun values : List P.field.K => ((flags v,(marks v).map Fin.val),values))
    (checkerboardMarkVectorProgram_exact P.field.toValueCodecPresentation fields (marks v))

def attachMarks : Program CheckerboardNativeSocketRoster (CheckerboardInitialRoster P)
    checkerboardNativeSocketRosterBits (checkerboardInitialRosterBits P) :=
  ((rootMarks P P.leftFields).parallel (rootMarks P P.rightFields)).mapFirst Owners

variable {P} (R : ResiduePalette P)

abbrev Input_fieldedCheckerboardInitialRoster := FieldedNonzeroConnectedInput R
abbrev I_fieldedCheckerboardInitialRoster := fieldedNonzeroConnectedInputBits R
abbrev old_fieldedCheckerboardInitialRoster (x : Input_fieldedCheckerboardInitialRoster R) := x.val.val.val.val
private abbrev seeded (x : Input_fieldedCheckerboardInitialRoster R) := ((fieldedNonzeroConnectedSeedProgram R).run x).val

def socketProgram : Program (Input_fieldedCheckerboardInitialRoster R) CheckerboardNativeSocketRoster (I_fieldedCheckerboardInitialRoster R) checkerboardNativeSocketRosterBits :=
  ((seededCheckerboardSocketRosterProgram P).restrictInput (predicate := HasEvenCheckerboardLaw R)).comp
    (fieldedNonzeroConnectedSeedProgram R)

/-- Write the original clock-zero and signed diagram rows from the
nonzero connected input, including its computed marked coefficients. -/
def fieldedCheckerboardInitialRosterProgram :
    Program (Input_fieldedCheckerboardInitialRoster R) (FieldedCheckerboardInitialRows × CheckerboardInitialRoster P) (I_fieldedCheckerboardInitialRoster R)
      (prodBitEncoding fieldedCheckerboardInitialRowsBits (checkerboardInitialRosterBits P)) :=
  (fieldedCheckerboardInitialRowsProgram R).fanout ((attachMarks P).comp (socketProgram R))

/-- The state of the initial roster is the initial rows. -/
@[simp] theorem fieldedCheckerboardInitialRosterProgram_state (x : Input_fieldedCheckerboardInitialRoster R) :
    ((fieldedCheckerboardInitialRosterProgram R).run x).1 =
      (fieldedCheckerboardInitialRowsProgram R).run x := rfl

abbrev makeRoot (x : Input_fieldedCheckerboardInitialRoster R) (v : PublicExteriorSite (old_fieldedCheckerboardInitialRoster R x).graph) (marks : List ℕ) :=
  checkerboardSiteSocketControl (publicNegativeRoster (old_fieldedCheckerboardInitialRoster R x).graph)
    (checkerboardPrintedSiteRow (old_fieldedCheckerboardInitialRoster R x).graph v,marks)

private theorem roots (x : Input_fieldedCheckerboardInitialRoster R) :
    ((socketProgram R).run x).1 =
      (List.ofFn (fun v => makeRoot R x (.inl v) (((old_fieldedCheckerboardInitialRoster R x).leftMarks v).map Fin.val)),
        List.ofFn (fun v => makeRoot R x (.inr v) (((old_fieldedCheckerboardInitialRoster R x).rightMarks v).map Fin.val))) :=
  congrArg Prod.fst (seededCheckerboardSocketRosterProgram_exact P (seeded R x) x.val.property.1.1)

/-- The left root at each original site carries all its original
marks, their product on every colour, and both rails at each host leaf. -/
theorem fieldedCheckerboardInitialRosterProgram_left (x : Input_fieldedCheckerboardInitialRoster R) :
    ((fieldedCheckerboardInitialRosterProgram R).run x).2.1.1 =
      List.ofFn (fun v =>
        (makeRoot R x (.inl v) (((old_fieldedCheckerboardInitialRoster R x).leftMarks v).map Fin.val),
          List.ofFn (fun c : Fin l => (((old_fieldedCheckerboardInitialRoster R x).leftMarks v).map (fun tag => P.leftFields.get tag c)).prod))) := by
  change (rootMarks P P.leftFields).run (((socketProgram R).run x).1.1) = _
  rw [roots R x]
  exact rootMarks_exact P P.leftFields (old_fieldedCheckerboardInitialRoster R x).leftMarks _

/-- The corresponding original mark and contour read on the right shore. -/
theorem fieldedCheckerboardInitialRosterProgram_right (x : Input_fieldedCheckerboardInitialRoster R) :
    ((fieldedCheckerboardInitialRosterProgram R).run x).2.1.2 =
      List.ofFn (fun v =>
        (makeRoot R x (.inr v) (((old_fieldedCheckerboardInitialRoster R x).rightMarks v).map Fin.val),
          List.ofFn (fun c : Fin r => (((old_fieldedCheckerboardInitialRoster R x).rightMarks v).map (fun tag => P.rightFields.get tag c)).prod))) := by
  change (rootMarks P P.rightFields).run (((socketProgram R).run x).1.2) = _
  rw [roots R x]
  exact rootMarks_exact P P.rightFields (old_fieldedCheckerboardInitialRoster R x).rightMarks _

end SymPlGH.Record
