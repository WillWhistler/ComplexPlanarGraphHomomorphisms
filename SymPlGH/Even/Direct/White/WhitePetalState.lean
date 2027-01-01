module

public import SymPlGH.Even.Direct.White.WhitePetalLoopFuse
public import SymPlGH.Even.Direct.GatherShape
public import SymPlGH.Even.Direct.Bigon.BigonEventsWF
public import SymPlGH.Even.Direct.BundleEvents

/-!
# The move of a white petal as a function of the state

Lemma 14.11. The move of a white
leaf petal whose hub has degree at least four, as a function of the state and its drawing data: the swept front when the
petal is bare (`Tag4Bare`); otherwise the bundled front with its interior gathered, the factor of the fused interior on
the bank of the shore of the hub (`tag4Factor`) deciding between the fold (a vacuum `ω`: the vacuum is unglued onto the
born wire `sweepName base 6 0` and its decoder grafted at the hub, `tag4WriteFold`) and the clear (no vacuum: the loop
leaves around the transparent interior, `tag4WriteClear`) (`tag4Write`). The events of the record are those of the pass
of `P_i` over `F` at the step `0` (its auxiliary wires at the step `1`), of the clearing of the stem of `P_j` at the
step `2` and of the bundle of the loop chain at the step `4` (`tag4Events`); a fold bears one wire reading the current
letter of `ω` (`tag4Born`). The state is the state after the drawing, the events and the born wire (`tag4State`); its
scalar is the scale of the fusion times `d_Q^(1/2)` of the vacuum decoder at a fold and `1` otherwise (`tag4Scale`).

* `Tag4Bare`, `ReplayTable.tag4Factor`, `ReplayTable.tag4Write`, `ReplayTable.tag4Passed`, `ReplayTable.tag4Events`,
  `ReplayTable.tag4Born`, `ReplayTable.tag4State`, `ReplayTable.tag4Scale`, with their values in the three cases.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Record.Direct.LiveMap

/-- **The bare petal** (Lemma 14.11, both stems bare): no fringe leaf at `P_i = pair d` and at the corner `rot d` of the
leaf, and the stems of `P_i` and `P_j = face (rot d)` bare. -/
abbrev Tag4Bare (M : LiveMap) (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf) (d : ℕ) : Prop :=
  fringe (M.pair d) = [] ∧ fringe (M.rot d) = [] ∧ stem (M.pair d) = [] ∧ stem (M.face (M.rot d)) = []

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- **The factor of the fused interior on the bank of the shore of the hub** (for Lemma 14.13): the vacuum of
the fused owner of the interior of the petal on that bank, if any. -/
def tag4Factor (X : T.FoldedExtraction) (M : LiveMap) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ) (root : ℕ → ℕ)
    (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf) (d base : ℕ) (m : Macro) : Option ℕ :=
  (X.fusedNode (T.tag4WriteLoop M hostIn legs root stem fringe d base m)
    (T.tag4Interior M hostIn legs root stem fringe d base m) (T.tag4IO M hostIn legs root stem fringe d base m)
    [(sweepName base 4 1,false)]).2.bankFactor (M.shore (M.pair d))

/-- **The drawing after the move of a white petal** (Lemma 14.11): the swept front when the petal is bare; else, on
the bundled front, the fold of the gathered interior (the fusion of the interior with its factor on the bank of the
shore unglued onto the born wire `sweepName base 6 0`, then `tag4WriteFold`) when that factor is a vacuum, and the loop
leaving around the transparent interior (`tag4WriteClear`) when there is none. -/
def tag4Write (X : T.FoldedExtraction) (M : LiveMap) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ) (root : ℕ → ℕ)
    (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf) (d base : ℕ) (m : Macro) : Macro :=
  if Tag4Bare M stem fringe d then T.tag4WriteSwept M hostIn legs root stem fringe d base m else
    match T.tag4Factor X M hostIn legs root stem fringe d base m with
    | some ω => T.tag4WriteFold M hostIn legs root stem fringe d base X ω (sweepName base 6 0) []
        [X.gatherOwner (T.tag4WriteLoop M hostIn legs root stem fringe d base m)
          (T.tag4Interior M hostIn legs root stem fringe d base m) (T.tag4IO M hostIn legs root stem fringe d base m)
          (sweepName base 4 1) (M.shore (M.pair d)) ω (sweepName base 6 0)]
        (X.gatherWrite (T.tag4WriteLoop M hostIn legs root stem fringe d base m)
          (T.tag4Interior M hostIn legs root stem fringe d base m) (T.tag4IO M hostIn legs root stem fringe d base m)
          (sweepName base 4 1) (M.shore (M.pair d)) ω (sweepName base 6 0))
    | none => T.tag4WriteClear M hostIn legs root stem fringe d base (T.tag4IO M hostIn legs root stem fringe d base m)
        (T.tag4Interior M hostIn legs root stem fringe d base m) m

/-- The drawing after the pass of `P_i` over `F` in the front of the move (Lemma 14.11). -/
def tag4Passed (M : LiveMap) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ) (root : ℕ → ℕ) (stem : ℕ → List StripLink)
    (fringe : ℕ → List FringeLeaf) (d base : ℕ) (m : Macro) : Macro :=
  T.passOpt (T.tag4Merged M hostIn legs root stem d m) (M.shore (M.pair d)) (tag4Rename M fringe d base)
    (tag4Leaves M hostIn stem fringe d) (linkEnd (root (M.pair d)) (stem (M.pair d))) (hostIn (M.pair d))
    (mergeRename (stemPairs (hostIn (M.rot d)) (hostName (M.name (M.rot d))) (stem (M.rot d)))
        (hostIn (M.face (M.rot d))))
    (hostName (M.name (M.pair d))) (sweepName base 0 0) (sweepName base 0 1) (sweepName base 0 2) m.1.length

/-- **The events of the move of a white petal** (for Lemma 14.13): none at a bare petal; else those
of the pass of `P_i` over
`F` at the step `0`, its auxiliary wires at the step `1`, if `F` has leaves; those of the clearing of the stem of `P_j`
through the other hub legs at the step `2`; and those of the bundle of the loop chain at the step `4`, its auxiliary
wires after its two bundles. -/
def tag4Events (M : LiveMap) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ) (root : ℕ → ℕ) (stem : ℕ → List StripLink)
    (fringe : ℕ → List FringeLeaf) (d base : ℕ) (m : Macro) : List WiringEvent :=
  if Tag4Bare M stem fringe d then [] else
    ((if tag4Leaves M hostIn stem fringe d = [] then [] else
      passEvents (fun e => (macroWord (T.tag4Merged M hostIn legs root stem d m) e).length)
        (fun j => sweepName base 1 (3 + j)) (tag4Rename M fringe d base) (tag4Leaves M hostIn stem fringe d)
        (sweepName base 0 1) (sweepName base 0 2)) ++
      clearStepEvents (T.tag4Passed M hostIn legs root stem fringe d base m) base 2
        ((rotateAt (root (M.face (M.rot d))) (legs (M.vertex (M.face (M.rot d))))).tail) (stem (M.face (M.rot d)))) ++
    clearEvents (fun e => (macroWord (T.tag4WriteSwept M hostIn legs root stem fringe d base m) e).length)
      (fun j => sweepName base 4 (2 + j)) (tag4LoopLinks M hostIn legs root stem fringe d base) []
      (sweepName base 4 0) (sweepName base 4 1)

/-- **The born wire of the move** (for Lemma 14.13): at a fold, the wire `sweepName base 6 0` reading the current
letter of the gathered vacuum. -/
def tag4Born (X : T.FoldedExtraction) (M : LiveMap) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ) (root : ℕ → ℕ)
    (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf) (d base : ℕ) (m : Macro) : List (ℕ × Word) :=
  if Tag4Bare M stem fringe d then [] else
    match T.tag4Factor X M hostIn legs root stem fringe d base m with
    | some ω => [(sweepName base 6 0,[(X.vacLetter ω,true)])]
    | none => []

/-- **The state after the move of a white petal** (hub of degree at least four; Lemma 14.11). -/
def tag4State (X : T.FoldedExtraction) (M : LiveMap) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ) (root : ℕ → ℕ)
    (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf) (d : ℕ) (s : MacroState) : MacroState :=
  s.afterBorn (T.tag4Write X M hostIn legs root stem fringe d s.freshBase s.1)
    (T.tag4Events M hostIn legs root stem fringe d s.freshBase s.1)
    (T.tag4Born X M hostIn legs root stem fringe d s.freshBase s.1)

/-- **The scalar of the move of a white petal** (for Lemma 14.13): the scale of the fusion of the interior
times `d_Q^(1/2)` of the vacuum decoder at a fold, `1` at a clear or a bare petal. -/
def tag4Scale (X : T.FoldedExtraction) (M : LiveMap) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ) (root : ℕ → ℕ)
    (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf) (d base : ℕ) (m : Macro) : K :=
  if Tag4Bare M stem fringe d then 1 else
    match T.tag4Factor X M hostIn legs root stem fringe d base m with
    | some ω => (X.fusedNode (T.tag4WriteLoop M hostIn legs root stem fringe d base m)
        (T.tag4Interior M hostIn legs root stem fringe d base m) (T.tag4IO M hostIn legs root stem fringe d base m)
        [(sweepName base 4 1,false)]).2.scale * (X.vacScale ω : K)
    | none => 1

section Cases

variable (X : T.FoldedExtraction) (M : LiveMap) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ) (root : ℕ → ℕ)
  (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf) (d base : ℕ) (m : Macro)

/-- On a bare petal the tag-4 writer is the swept writer. -/
theorem tag4Write_bare (h : Tag4Bare M stem fringe d) :
    T.tag4Write X M hostIn legs root stem fringe d base m = T.tag4WriteSwept M hostIn legs root stem fringe d base m
        := by
  rw [tag4Write,ite_eq_left h]

/-- With a vacuum factor the tag-4 writer is the folded writer. -/
theorem tag4Write_fold (h : ¬Tag4Bare M stem fringe d) {ω : ℕ}
    (hω : T.tag4Factor X M hostIn legs root stem fringe d base m = some ω) :
    T.tag4Write X M hostIn legs root stem fringe d base m =
      T.tag4WriteFold M hostIn legs root stem fringe d base X ω (sweepName base 6 0) []
        [X.gatherOwner (T.tag4WriteLoop M hostIn legs root stem fringe d base m)
          (T.tag4Interior M hostIn legs root stem fringe d base m) (T.tag4IO M hostIn legs root stem fringe d base m)
          (sweepName base 4 1) (M.shore (M.pair d)) ω (sweepName base 6 0)]
        (X.gatherWrite (T.tag4WriteLoop M hostIn legs root stem fringe d base m)
          (T.tag4Interior M hostIn legs root stem fringe d base m) (T.tag4IO M hostIn legs root stem fringe d base m)
          (sweepName base 4 1) (M.shore (M.pair d)) ω (sweepName base 6 0)) := by
  rw [tag4Write,ite_eq_right h,hω]

/-- Without a vacuum factor the tag-4 writer is the clearing writer. -/
theorem tag4Write_clear (h : ¬Tag4Bare M stem fringe d)
    (hω : T.tag4Factor X M hostIn legs root stem fringe d base m = none) :
    T.tag4Write X M hostIn legs root stem fringe d base m =
      T.tag4WriteClear M hostIn legs root stem fringe d base (T.tag4IO M hostIn legs root stem fringe d base m)
        (T.tag4Interior M hostIn legs root stem fringe d base m) m := by
  rw [tag4Write,ite_eq_right h,hω]

/-- On a bare petal the tag-4 move writes no born wires. -/
theorem tag4Born_bare (h : Tag4Bare M stem fringe d) : T.tag4Born X M hostIn legs root stem fringe d base m = [] := by
  rw [tag4Born,ite_eq_left h]

/-- With a vacuum factor the born wires of the tag-4 move, in closed form. -/
theorem tag4Born_fold (h : ¬Tag4Bare M stem fringe d) {ω : ℕ}
    (hω : T.tag4Factor X M hostIn legs root stem fringe d base m = some ω) :
    T.tag4Born X M hostIn legs root stem fringe d base m = [(sweepName base 6 0,[(X.vacLetter ω,true)])] := by
  rw [tag4Born,ite_eq_right h,hω]

/-- Without a vacuum factor, on a petal that is not bare, the tag-4 move writes no born wires. -/
theorem tag4Born_clear (h : ¬Tag4Bare M stem fringe d)
    (hω : T.tag4Factor X M hostIn legs root stem fringe d base m = none) :
    T.tag4Born X M hostIn legs root stem fringe d base m = [] := by
  rw [tag4Born,ite_eq_right h,hω]

/-- On a bare petal the tag-4 scale is one. -/
theorem tag4Scale_bare (h : Tag4Bare M stem fringe d) : T.tag4Scale X M hostIn legs root stem fringe d base m = 1 := by
  rw [tag4Scale,ite_eq_left h]

/-- With a vacuum factor the tag-4 scale, in closed form. -/
theorem tag4Scale_fold (h : ¬Tag4Bare M stem fringe d) {ω : ℕ}
    (hω : T.tag4Factor X M hostIn legs root stem fringe d base m = some ω) :
    T.tag4Scale X M hostIn legs root stem fringe d base m =
      (X.fusedNode (T.tag4WriteLoop M hostIn legs root stem fringe d base m)
        (T.tag4Interior M hostIn legs root stem fringe d base m) (T.tag4IO M hostIn legs root stem fringe d base m)
        [(sweepName base 4 1,false)]).2.scale * (X.vacScale ω : K) := by
  rw [tag4Scale,ite_eq_right h,hω]

/-- Without a vacuum factor, on a petal that is not bare, the tag-4 scale is one. -/
theorem tag4Scale_clear (h : ¬Tag4Bare M stem fringe d)
    (hω : T.tag4Factor X M hostIn legs root stem fringe d base m = none) :
    T.tag4Scale X M hostIn legs root stem fringe d base m = 1 := by
  rw [tag4Scale,ite_eq_right h,hω]

/-- On a bare petal the tag-4 move has no events. -/
theorem tag4Events_bare (h : Tag4Bare M stem fringe d) :
    T.tag4Events M hostIn legs root stem fringe d base m = [] := by
  rw [tag4Events,ite_eq_left h]

end Cases

end ReplayTable

end SymPlGH.Record.Direct
