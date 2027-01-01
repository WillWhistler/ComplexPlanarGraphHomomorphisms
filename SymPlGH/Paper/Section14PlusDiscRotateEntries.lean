module

public import SymPlGH.Paper.Section14PlusDiscRotExt
public import SymPlGH.Paper.Section14PlusWrapItem

/-!
# The letter entries of the rotations and the closings (Section 14.10, Lemma 14.47)

The disc of a rotation `.rotate a k` is the pairing of the wraps of the disc of `a` by the duals of the items `c₁` of
the first part of its front, from the innermost outwards (`wrapItems`), with the empty left part; its expansion in `D⁺`
is `cup_{Y^∨} ; (1_{Y^∨} ⊗ x_a ⊗ 1_Y) ; (cap_Y ⊗ 1_{c₂ Y})` for the ports `Y` of `c₁`. The letters of the expansion go
to the disc letter by letter (`LetterPart.ext rotOneTag`, read by `extMapOne`), through an index of their letters:

* the letter number `j` of the cups of the dual ports goes to the cup letter of its wrap: the wraps are one per item, the
  outermost one for the last item, so the letter counts of the items in the reverse order split `j`
  (`rotateCupKey`);
* the letters of the identities of the dual ports go to the left identities of the wraps, one window of the letters per
  wrap; the letters of the identities of the ports to the same cup letters in the reverse order;
* the letters of the caps of the ports go to the cap of the pairing, the letters of the identities of the rest to the
  target of the whole disc; the entries of the disc of `a` stand inside the wraps.

The disc of a closing `.close a n p` is the pairing of the disc of `a` at the string of the node `p`; its expansion is
`x_a ; (1_{c₁} ⊗ cap_p ⊗ 1_{d₂})`. The letters of the identities go to the target of the whole disc (the identities
beside the pairing are read through the target, since a cup placed later may cut them), the letters of the cap to the
cap of the pairing, the entries of the disc of `a` stand at the first arm.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Record

variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram)

/-! ## Rotations -/

/-- **The letter counts of the wraps of a rotation**, the outermost first: the letter counts of the items, in the
reverse order. -/
def rotateLens (c₁ : List Item) : List ℕ := (c₁.map fun it => (discLetters Cat ws [it]).length).reverse

/-- **The path to the wrap number `t`** (counted from the outside) of the disc of a rotation. -/
def rotatePath (t : ℕ) : List Step := [Step.compL] ++ p36WrapSteps t

/-- **The cup letter of the letter number `j` of the dual ports** of a rotation: the letter `u` of the cup of its wrap
`t`, the cup of the letters `u` standing at the leaf `2 u` of the nested cups. -/
def rotateCupKey (ls : List ℕ) (j : ℕ) : List Step × ℕ × ℕ :=
  (rotatePath (lensSplit ls j).1 ++ [Step.compL, Step.tens_r], 2 * (lensSplit ls j).2, 0)

/-- **The entries of the ports of a rotation**, its expansion having the cups of the dual ports at the leaf `oCq`, the
identities of the dual ports at `oQ`, the identities of the ports at `oP`, the caps at `oD` and the identities of the
rest and the ports at `oR'`. -/
def rotateEntries (c₁ c₂ : List Item) (oCq oQ oP oD oR' : ℕ) : List LetterEntry :=
  let W := Cat.plusProgram ws
  let Y := Cat.ports ws c₁
  let Qp := dualPorts Y
  let ls := rotateLens Cat ws c₁
  let n := ls.sum
  idxEntries oCq (leafCount (Cat.cupPorts ws Qp)) ((cupGroupLens W Qp).sum + 1)
      (fun x => (cupGroupIndex (cupGroupLens W Qp) oCq x).filter (· < n)) (rotateCupKey ls) ++
    (List.range c₁.length).map (fun t => partL (rotatePath t ++ [Step.compR, Step.compR, Step.tens_l]) oQ
      (.idents (portLens W Qp) (ls.take t).sum (some ((ls.take t).sum + ls.getD t 0)))) ++
    idxEntries oP (leafCount (Cat.idPorts ws Y)) ((portLens W Y).sum + 1)
      (fun x => (identsLetter (portLens W Y) (x.1 - oP) x.2).filter (· < n)) (fun i => rotateCupKey ls (n - 1 - i)) ++
    idxEntries oD (leafCount (Cat.capPorts ws Y)) ((portLens W Y).sum + 1) (capGroupIndex (portLens W Y) oD)
      (rotCapKey Cat ws (leafPorts Cat ws (Cat.pws ws Y))) ++
    [partL [] oR' (.front (portLens W (Cat.ports ws c₂ ++ Y)) 0 0 none)]

/-! ## Closings -/

/-- **The entries of the cap of a closing** at the node `p`, its expansion standing at the leaf `oC`: the letter `q` of
the cap goes to the letter `q` of the cap of the pairing. -/
def closeCapEntries (p oC : ℕ) : List LetterEntry :=
  idxEntries oC 1 (portWordAt (Cat.plusProgram ws) (Cat.flatAddr ws p, true)).length
    (fun x => if x.1 = oC then some x.2 else none) (fun q => ([Step.compR, Step.tens_r, Step.tens_l], 0, q))

/-- **The entries of the ports of a closing** `.close a n p` with the items `c₁` before the pairing and `d₂` after it,
its expansion having the identities of `c₁` at the leaf `oL`, the cap at `oC` and the identities of `d₂` at `oR'`. -/
def closePortEntries (c₁ d₂ : List Item) (p oL oC oR' : ℕ) : List LetterEntry :=
  let W := Cat.plusProgram ws
  partL [] oL (.front (portLens W (Cat.ports ws c₁)) 0 0 none) :: closeCapEntries Cat ws p oC ++
    [partL [] oR' (.front (portLens W (Cat.ports ws d₂)) (discLetters Cat ws c₁).length 0 none)]

/-! ## The nodes -/

variable (K : RecordKit) (r : Record)

/-- **The letter entries of a rotation** `.rotate a k` whose expansion stands at the leaf `o` of `D⁺`: those of its
ports and those of the disc of `a` inside the wraps; its body entries are its disc entries in the first place of the
construction (C1). -/
def Record.rotateLetterEs : ExtLetterEs := fun i o sub =>
  match r.exprs[i]? with
  | some (.rotate a k) =>
      match (r.exprLegs K a).bind fun la => splitItems r.program k la.2 with
      | some c =>
          let off := fun p => Record.childOff Cat K r i p o
          let E := rotateEntries Cat r.program c.1 c.2 (off [Step.compL])
              (off [Step.compR, Step.compL, Step.tens_l]) (off [Step.compR, Step.compL, Step.tens_r, Step.tens_r])
              (off [Step.compR, Step.compR, Step.tens_l]) (off [Step.compR, Step.compR, Step.tens_r]) ++
            prefL (rotatePath c.1.length) (sub a [Step.compR, Step.compL, Step.tens_r, Step.tens_l]).1
          (E, prefL [Step.tens_l] E)
      | none => ([], [])
  | _ => ([], [])

/-- **The letter entries of a closing** `.close a n p` whose expansion stands at the leaf `o` of `D⁺`: those of the
disc of `a` at the first arm of the pairing and those of its ports; its body entries are its disc entries in the first
place of the construction (C1). -/
def Record.closeLetterEs : ExtLetterEs := fun i o sub =>
  match r.exprs[i]? with
  | some (.close a n p) =>
      match (r.exprLegs K a).bind fun la => (splitItems r.program n la.2).bind fun c =>
          (splitItems r.program (2 * (r.program.word p).length) c.2).map fun d => (c, d) with
      | some cd =>
          let off := fun q => Record.childOff Cat K r i q o
          let E := prefL [Step.compL] (sub a [Step.compL]).1 ++
            closePortEntries Cat r.program cd.1.1 cd.2.2 p (off [Step.compR, Step.tens_l])
              (off [Step.compR, Step.tens_r, Step.tens_l]) (off [Step.compR, Step.tens_r, Step.tens_r])
          (E, prefL [Step.tens_l] E)
      | none => ([], [])
  | _ => ([], [])

end SymPlGH.Paper.Section14Composite
