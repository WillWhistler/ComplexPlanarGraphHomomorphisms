module

public import SymPlGH.Paper.Section14PlusDiscTextGeometryNodes
public import SymPlGH.Paper.Section14PlusDiscGeomSeamParts

/-!
# The occurrences of the strings of the wraps and bends of the discs with seams (Lemma 14.36)

The entries of the wraps and bends of the family of discs with the seams at the maps of rotated forms (`partsFrom'`):
the strings and the keys of their occurrences are those of `Record.wrapEs`; the positions are those of the family with
seams. A seam is two local tensors in their ports per side that is a map (`seamDisc`, the left side outermost), so it
moves the later wraps of the map of a rotated form two constructions (C1) in per such side (`seamPre`).

* `seamPre`, `seamWrapSteps`, `seamInnerSteps`: the steps past a seam, to the wrap number `t`, and to the disc inside
  all the wraps;
* `rotMapE'`: the wraps of the map of a rotated form with the seams;
* `Record.wrapEs'`: the entries of the node `i` in the family with seams.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Record SymPlGH.Paper.Decorations

variable {P : PlusData} (Cat : PlusCatalogue P)

/-! ## The wraps of the map of a rotated form with the seams -/

/-- The steps past a seam: into the adjoint and the inclusion at the left side, then into those at the right side,
where present (`seamDisc`). -/
def seamPre {γ : Type} (ps : Option γ × Option γ) : List Step :=
  inclPre ps.2 ++ inclPre ps.2 ++ inclPre ps.1 ++ inclPre ps.1

/-- **The steps to the wrap number `t`** of a chain of wraps with the seams `ss` between them (`rotWraps'`). -/
def seamWrapSteps : List (Option (RotSide P) × Option (RotSide P)) → ℕ → List Step
  | _, 0 => []
  | ss, t + 1 => [Step.compR, Step.compR, Step.tens_r, Step.tens_l] ++ seamPre (ss.headD (none, none)) ++
      seamWrapSteps ss.tail t

/-- **The steps to the disc inside** a chain of `n` wraps with the seams `ss` between them (`rotWraps'`). -/
def seamInnerSteps : List (Option (RotSide P) × Option (RotSide P)) → ℕ → List Step
  | _, 0 => []
  | _, 1 => [Step.compR, Step.compR, Step.tens_r, Step.tens_l]
  | ss, n + 2 => [Step.compR, Step.compR, Step.tens_r, Step.tens_l] ++ seamPre (ss.headD (none, none)) ++
      seamInnerSteps ss.tail (n + 1)

/-- **The wraps of the map of a rotated form with the seams** (`rotDisc'`): the wrap number `t` by the port `t` of
`rotPorts`, with the own occurrence of its cup at the leaf `base + 2 t`, at its place between the seams `ss`, and the
entries of the disc of the map of the form inside. -/
def rotMapE' (ws : WordProgram) {α β : Type} (oR : Option α) (oL : Option β)
    (ss : List (Option (RotSide P) × Option (RotSide P))) (c₁ : List Item) (base : ℕ) (inner : List GeomEntry) :
    List GeomEntry :=
  ((List.range (rotPorts Cat ws c₁).length).map fun t =>
    ([Step.compL] ++ inclPre oR ++ inclPre oL ++ seamWrapSteps ss t,
      Cat.pws ws [(rotPorts Cat ws c₁).getD t (0, false)],
      ownKey ((rotPorts Cat ws c₁).getD t (0, false)) (base + 2 * t))) ++
  prefE ([Step.compL] ++ inclPre oR ++ inclPre oL ++ seamInnerSteps ss (rotPorts Cat ws c₁).length ++ inclPre oL ++
    inclPre oR) inner

/-! ## The entries of the nodes -/

variable (K : RecordKit) (r : Record) (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature)
  (cands : Bool → List Letter)

open Classical in
/-- **The entries of the node `i` whose expansion stands at the leaf `o` of `D⁺`, in the family with seams**: those of
its disc and those of its construction (C1), as `Record.wrapEs`, the parts of the earlier nodes being those of the family
with seams and the wraps of the map of a rotated form at their places between the seams (`rotMapE'`). -/
def Record.wrapEs' (i o : ℕ) : List GeomEntry × List GeomEntry :=
  if hi : i < r.exprs.length then
    let sub : (a : ℕ) → List Step → List GeomEntry × List GeomEntry := fun a p =>
      if h : a < i then Record.wrapEs' a (Record.childOff Cat K r i p o) else ([], [])
    let disc : List GeomEntry → List GeomEntry × List GeomEntry := fun E => (E, prefE [Step.tens_l] E)
    match r.exprs[i] with
    | .cup p =>
        disc [([], Cat.flatW (r.program.word p), ownKey (Cat.flatAddr r.program p, false) o)]
    | .juxt a b =>
        ((prefE [Step.tens_l] (sub a [Step.tens_l]).1 ++ prefE [Step.tens_r, Step.tens_l] (sub b [Step.tens_r]).1),
          (sub a [Step.tens_l]).2 ++
            prefE (tensRs (((Record.envParts' Cat leg cands K r i a).body.map fun bd => bd.items.length).getD 0))
              (sub b [Step.tens_r]).2)
    | .mtensor a b =>
        ((prefE [Step.tens_l] (sub a [Step.tens_l]).1 ++ prefE [Step.tens_r, Step.tens_l] (sub b [Step.tens_r]).1),
          (sub a [Step.tens_l]).2 ++
            prefE (tensRs (((Record.envParts' Cat leg cands K r i a).body.map fun bd => bd.items.length).getD 0))
              (sub b [Step.tens_r]).2)
    | .placeCup p a n =>
        match (r.exprLegs K a).bind fun la => splitItems r.program n la.2, (Record.envParts' Cat leg cands K r i a).disc with
        | some c, some da =>
            disc (insCupsE (plusKinds Cat r.program) da (discLetters Cat r.program c.1).length
              (cupBlocks Cat r.program p (Record.gapPlan Cat K r))
              (wrapBlockKey Cat r (Record.childOff Cat K r i [Step.compR, Step.tens_r, Step.tens_l] o) p false
                (wrapCuts (Cat.flatW (r.program.word p)).length 0
                  (Record.gapPlan Cat K r ++ (Record.gapPlan Cat K r).map ((Cat.flatW (r.program.word p)).length + ·))))
              (sub a [Step.compL]).1)
        | _, _ => ([], [])
    | .rotate a k =>
        match (r.exprLegs K a).bind fun la => splitItems r.program k la.2 with
        | some c =>
            disc (prefE ([Step.compL] ++ p36WrapSteps c.1.length) (sub a [Step.compR, Step.compL, Step.tens_r, Step.tens_l]).1 ++
              rotateE Cat r.program c.1 o)
        | none => ([], [])
    | .close a _ _ => disc (prefE [Step.compL] (sub a [Step.compL]).1)
    | .apply m _ => disc (prefE [Step.compR] (sub m [Step.compR]).2)
    | .mcomp a b =>
        disc (match (Record.envParts' Cat leg cands K r i a).disc, (Record.envParts' Cat leg cands K r i b).port,
            (r.exprLegs K b).map Prod.snd with
          | some Δ, some t, some T =>
              if t.atoms = 0 ∧ GapsOK Cat r.program Δ T then (sub a [Step.compL]).1
              else prefE [Step.compR] (sub b [Step.compR]).2
          | _, _, _ => prefE [Step.compR] (sub b [Step.compR]).2)
    | .scalar _ a => sub a []
    | .detached t w =>
        match (K.detached t r.program w).src with
        | [m] => disc (prefE [Step.compR, Step.tens_l] (Record.detTreeE Cat K r i (Cat.side m) t 2
            (o + (Cat.wl m).length + 10) (Record.gapPlan Cat K r)))
        | _ => ([], [])
    | .bend a _ => disc (prefE [Step.compR, Step.tens_r, Step.tens_l] (sub a [Step.compR, Step.tens_r]).1)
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
                        disc (rotMapE' Cat r.program oR oL ss cJ.1 (o + max 1 (Cat.ports r.program (cR.1 ++ cL.1)).length)
                          (sub j [Step.compR, Step.compR, Step.compL, Step.tens_r, Step.tens_l]).1)
                    | none => ([], [])
                | _, _ => ([], [])
            | _, _, _, _, _ => ([], [])
        | _, _, _ => ([], [])
    | _ => ([], [])
  else ([], [])
termination_by i
decreasing_by assumption

end SymPlGH.Paper.Section14Composite
