module

public import SymPlGH.Paper.Section14PlusDiscRotEntries
public import SymPlGH.Paper.Section14PlusDiscGeomSeamParts

/-!
# The letter entries of the node of the map of a rotated form (Section 14.10, Lemma 14.47)

At a node `.rotMap tR tL j k` whose expansion stands at the leaf `o` of `D⁺`, the letter entries of its disc are those
of its ports (`rotPortEntries`: the cups, the identities of the ports and of the dual ports, the caps and the last
identities), those of its sides and seams (given by `sidesE`), and the entries of the disc of the map of the form `j`,
moved to its place inside the inclusions, the wraps with the seams and the adjoints (as `rotMapE'`). Its body entries
are its disc entries in the first place of the construction (`Record.rotMapLetterEs`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Record

variable {P : PlusData} (Cat : PlusCatalogue P) (K : RecordKit) (r : Record)
  (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature) (cands : Bool → List Letter)

/-- The entries of the sides and the seams of the map of a rotated form, from its sides, its seams, the splits of the
items and the leaf of its expansion. -/
abbrev RotSidesEs (P : PlusData) : Type :=
  Option (RotSide P) → Option (RotSide P) → List (Option (RotSide P) × Option (RotSide P)) →
    (List Item × List Item) → (List Item × List Item) → (List Item × List Item) → (List Item × List Item) →
    (List Item × List Item) → ℕ → List LetterEntry

/-- **The path to the disc of the map of the form** inside the disc of the map of a rotated form with the seams. -/
def rotInnerPath {α β : Type} (oR : Option α) (oL : Option β) (ss : List (Option (RotSide P) × Option (RotSide P)))
    (n : ℕ) : List Step :=
  [Step.compL] ++ inclPre oR ++ inclPre oL ++ seamInnerSteps ss n ++ inclPre oL ++ inclPre oR

/-- **The letter entries of the node `i` of the map of a rotated form**, its expansion standing at the leaf `o` of `D⁺`:
the entries of its disc (its ports, its sides and seams, the disc of the map of the form at its place) and of its
construction (C1). -/
def Record.rotMapLetterEs (sidesE : RotSidesEs P) (i o : ℕ)
    (sub : ℕ → List Step → List LetterEntry × List LetterEntry × List LetterEntry) :
    List LetterEntry × List LetterEntry :=
  if hi : i < r.exprs.length then
    match r.exprs[i] with
    | .rotMap tR tL j k =>
        match r.exprLegs K tR, r.exprLegs K tL, r.exprLegs K j with
        | some lR, some lL, some lJ =>
            match splitItems r.program k lJ.2, splitItems r.program ((itemsWord r.program lR.1).length - k) lR.1,
                splitItems r.program ((itemsWord r.program lL.1).length - k) lL.1, splitItems r.program k lL.2,
                splitItems r.program k lR.2 with
            | some cJ, some cR, some cL, some cLt, some cRt =>
                match rotSidePieces Cat r.program leg K i 0 3
                    (WordNode.dualWord (Cat.pws r.program (Cat.ports r.program cJ.1)))
                    (itemsWord r.program cR.1) (itemsWord r.program cRt.2),
                  rotSidePieces Cat r.program leg K i 1 2
                    (WordNode.dualWord (Cat.pws r.program (Cat.ports r.program cJ.1)))
                    (itemsWord r.program cL.1) (itemsWord r.program cLt.2) with
                | some oR, some oL =>
                    match seamsOf Cat r.program leg cands i oR oL (rotPorts Cat r.program cJ.1) 1
                        ((rotPorts Cat r.program cJ.1).length - 1) with
                    | some ss =>
                        let Pp := Cat.ports r.program cJ.1
                        let off := fun p => Record.childOff Cat K r i p o
                        let E := rotPortEntries Cat r.program oR oL ss (dualPorts Pp) Pp (Cat.ports r.program cJ.2)
                            (off [Step.compL, Step.tens_r]) (off [Step.compR, Step.compL, Step.tens_r])
                            (off [Step.compR, Step.compR, Step.compL, Step.tens_l])
                            (off [Step.compR, Step.compR, Step.compL, Step.tens_r, Step.tens_r])
                            (off [Step.compR, Step.compR, Step.compR, Step.tens_l])
                            (off [Step.compR, Step.compR, Step.compR, Step.tens_r]) ++
                          sidesE oR oL ss cJ cR cL cLt cRt o ++
                          prefL (rotInnerPath oR oL ss (rotPorts Cat r.program cJ.1).length)
                            (sub j [Step.compR, Step.compR, Step.compL, Step.tens_r, Step.tens_l]).1
                        (E, prefL [Step.tens_l] E)
                    | none => ([], [])
                | _, _ => ([], [])
            | _, _, _, _, _ => ([], [])
        | _, _, _ => ([], [])
    | _ => ([], [])
  else ([], [])

/-- **The letter entries of the nodes read at their own** (`ExtLetterEs`): the maps of rotated forms by
`Record.rotMapLetterEs`, the rotations, the closings and the detached trees by the given `rotateE`, `closeE`, `detachedE`;
nothing at the other nodes. -/
def Record.rotExtLetterEs (sidesE : RotSidesEs P) (rotateE closeE detachedE : ExtLetterEs) : ExtLetterEs :=
  fun i o sub => match r.exprs[i]? with
    | some (.rotMap _ _ _ _) => Record.rotMapLetterEs Cat K r leg cands sidesE i o sub
    | some (.rotate _ _) => rotateE i o sub
    | some (.close _ _ _) => closeE i o sub
    | some (.detached _ _) => detachedE i o sub
    | _ => ([], [])

/-- The tag of the entries of the rotations. -/
def rotateTag : ℕ := 2

/-- The tag of the entries of the closings. -/
def closeTag : ℕ := 3

/-- The tag of the entries of the detached trees. -/
def detachedTag : ℕ := 4

/-- **The letters of the disc at the entries of the nodes read at their own**, by the tag of the entry: the entries of
one letter of the maps of rotated forms (`rotOneTag`, `extMapOne`), those of the rotations (`rotateTag`), the closings
(`closeTag`) and the detached trees (`detachedTag`) read by the given maps. -/
def extMapAll (rotateM closeM detachedM : ℕ → ℕ → ℕ → List ℕ → ℕ × ℕ → Option (ℕ × ℕ)) (base oT tag : ℕ)
    (args : List ℕ) (x : ℕ × ℕ) : Option (ℕ × ℕ) :=
  if tag = rotOneTag then extMapOne base oT tag args x
  else if tag = rotateTag then rotateM base oT tag args x
  else if tag = closeTag then closeM base oT tag args x
  else if tag = detachedTag then detachedM base oT tag args x
  else none

theorem extMapAll_one (rotateM closeM detachedM : ℕ → ℕ → ℕ → List ℕ → ℕ × ℕ → Option (ℕ × ℕ)) (base oT : ℕ)
    (args : List ℕ) (x : ℕ × ℕ) :
    extMapAll rotateM closeM detachedM base oT rotOneTag args x = extMapOne base oT rotOneTag args x := by
  simp [extMapAll]

end SymPlGH.Paper.Section14Composite
