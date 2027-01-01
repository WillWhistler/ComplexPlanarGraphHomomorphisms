module

public import SymPlGH.Paper.Section14PlusDiscRuleShapesC2Base
public import SymPlGH.Paper.Section14CompositeRotationDisc

/-!
# The expansion of the crossings of a wrap by one letter (Lemma 14.51, in the proof of Lemma 14.36)

A wrap (C2) of the family of discs of `D⁺` by a port `p` whose string is one letter `x` has a composite `χ` of crossings
of `x` with the colour wires of its port: for a string crossing the branch of a subtree (`chiTerm`) the loop, the
branch and the dual colour pass `x`; for the wraps of a rotation (`rotChi`) the colour wires of the two sides pass it
(`sideChi`). Each crossing of the colour `A` of a side with `p` from its left is written out as the crossing of the
dual string from the right bent along the cup and the cap of `p` (`crossPinv`): the read cup of `x`, the table entry
of the crossing of `A` with `x^∨` from the right, and the read cap of `x`. The dual colour passing `p` is the colour
passing it from the right (the table entry of the crossing of `A` with `x`) with its two colour legs bent along the
cup and the cap of the colour (`crossDualExpr`).

Over any expansion `Xe` of the letters, given the cups and caps of `x` and of the colour and the two table entries,
these composites expand to explicit expressions, with no variable:

* `crossPinvX`, `expandVars_crossPinv_port`: the bent crossing;
* `crossRightX`, `expandVars_crossRight_port`: the colour passing `p` from its left;
* `crossLeftX`, `expandVars_crossLeft_port`: the colour passing `p` from its right;
* `crossDualX`, `expandVars_crossDualExpr_port`: the dual colour passing `p` from its left;
* `chiX`, `expandVars_chiTerm_port`: **the crossings of a string crossing the branch**;
* `sideChiX`, `expandVars_sideChi_some_port`, `expandVars_sideChi_none_port`, `expandVars_rotChi_of`: **the crossings of
  the wraps of a rotation**.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Paper.Section14Composite

/-! ## The expressions -/

section Shapes

variable {n : ℕ} {S : CouponSignature n}

/-- **The bent crossing** `[c, a] → [a, c]`: the cup of `a a'` beside the identities of `c` and `a`, the crossing `E`
of `c` with `a'` from the right beside the identities of `a`, and the cap of `a' a` after the identities of `a` and
`c`. -/
def crossPinvX {a a' c c₁ : Fin n} (rc : OExpr S [] [a, a']) (E : OExpr S [a', c] [c₁, a']) (rk : OExpr S [a', a] []) :
    OExpr S ([] ++ ([c] ++ [a])) ([a] ++ ([c₁] ++ [])) :=
  Expr.comp (Expr.tensor rc (Expr.tensor (Expr.id [c]) (Expr.id [a])))
    (castSource (rfl : [a] ++ ([a', c] ++ [a]) = [a, a'] ++ ([c] ++ [a]))
      (Expr.comp (Expr.tensor (Expr.id [a]) (Expr.tensor E (Expr.id [a])))
        (castSource (rfl : [a] ++ ([c₁] ++ [a', a]) = [a] ++ ([c₁, a'] ++ [a]))
          (Expr.tensor (Expr.id [a]) (Expr.tensor (Expr.id [c₁]) rk)))))

/-- **The colour passing a one-letter port from its left** `[c, a] → [a, c]`: the bent crossing beside the empty
identity, then the identities of `a` and `c`. -/
def crossRightX {a c c₁ : Fin n} (pinv : OExpr S ([] ++ ([c] ++ [a])) ([a] ++ ([c₁] ++ []))) :
    OExpr S (([] ++ ([c] ++ [a])) ++ []) ([a] ++ [c₁]) :=
  Expr.comp (Expr.tensor pinv (Expr.id []))
    (castSource (rfl : [a] ++ [c₁] = ([a] ++ ([c₁] ++ [])) ++ []) (Expr.tensor (Expr.id [a]) (Expr.id [c₁])))

/-- **The colour passing a one-letter port from its right** `[a, c] → [c, a]`: the table entry beside the empty
identity, then the identities of `c` and `a`. -/
def crossLeftX {a c c₁ : Fin n} (E : OExpr S [a, c] [c₁, a]) : OExpr S ([] ++ [a, c]) ([c₁] ++ [a]) :=
  Expr.comp (Expr.tensor (Expr.id []) E)
    (castSource (rfl : [c₁] ++ [a] = [] ++ [c₁, a]) (Expr.tensor (Expr.id [c₁]) (Expr.id [a])))

/-- **The dual colour passing a one-letter port from its left** `[c', a] → [a, c']`: the cup of the colour beside the
identities of `c'` and `a`, the colour passing `a` from its right between the identities of `c'`, and the cap of the
colour before the identities of `a` and `c'`. -/
def crossDualX {a c c₁ c' : Fin n} (cA : OExpr S [] [c₁, c']) (L : OExpr S ([] ++ [a, c₁]) ([c] ++ [a]))
    (kA : OExpr S [c', c] []) : OExpr S ([c'] ++ ([a] ++ [])) ([] ++ ([a] ++ [c'])) :=
  Expr.comp (Expr.tensor (Expr.id [c']) (Expr.tensor (Expr.id [a]) cA))
    (castSource (rfl : [c'] ++ (([] ++ [a, c₁]) ++ [c']) = [c'] ++ ([a] ++ [c₁, c']))
      (Expr.comp (Expr.tensor (Expr.id [c']) (Expr.tensor L (Expr.id [c'])))
        (castSource (rfl : [c', c] ++ ([a] ++ [c']) = [c'] ++ (([c] ++ [a]) ++ [c']))
          (Expr.tensor kA (Expr.tensor (Expr.id [a]) (Expr.id [c']))))))

/-- **The crossings of a string of one letter crossing the branch** `[c', c, c, a] → [a, c', c, c]`: the loop passes the
letter, then the branch, then the dual colour. -/
def chiX {a c c' : Fin n} (XR : OExpr S (([] ++ ([c] ++ [a])) ++ []) ([a] ++ [c]))
    (XD : OExpr S ([c'] ++ ([a] ++ [])) ([] ++ ([a] ++ [c']))) :
    OExpr S (([c'] ++ [c]) ++ (([] ++ ([c] ++ [a])) ++ [])) (([] ++ ([a] ++ [c'])) ++ ([c] ++ [c])) :=
  Expr.comp (Expr.tensor (Expr.tensor (Expr.id [c']) (Expr.id [c])) XR)
    (castSource (rfl : [c'] ++ ((([] ++ ([c] ++ [a])) ++ []) ++ [c]) = ([c'] ++ [c]) ++ ([a] ++ [c]))
      (Expr.comp (Expr.tensor (Expr.id [c']) (Expr.tensor XR (Expr.id [c])))
        (castSource (rfl : ([c'] ++ ([a] ++ [])) ++ ([c] ++ [c]) = [c'] ++ (([a] ++ [c]) ++ [c]))
          (Expr.tensor XD (Expr.tensor (Expr.id [c]) (Expr.id [c]))))))

/-- **The crossings of the colour wires of one side with a one-letter port** `[c', c, a] → [a, c', c]`: the colour
passes the letter, then the dual colour. -/
def sideChiX {a c c' : Fin n} (XR : OExpr S (([] ++ ([c] ++ [a])) ++ []) ([a] ++ [c]))
    (XD : OExpr S ([c'] ++ ([a] ++ [])) ([] ++ ([a] ++ [c']))) :
    OExpr S ([c'] ++ (([] ++ ([c] ++ [a])) ++ [])) (([] ++ ([a] ++ [c'])) ++ [c]) :=
  Expr.comp (Expr.tensor (Expr.id [c']) XR)
    (castSource (rfl : ([c'] ++ ([a] ++ [])) ++ [c] = [c'] ++ ([a] ++ [c]))
      (Expr.tensor XD (Expr.id [c])))

/-- **The expansion of a wrap by one letter**: the identity `eP` of the port beside the read cup `rc` of the letter,
then the crossings `χ` beside the identity of the dual letter, then the identities of the two ends of the letter
around the wrapped disc. -/
def wrapXE {wP wP' up vd : List (Fin n)} {a a' : Fin n} (eP : OExpr S wP wP') (rc : OExpr S [] [a, a'])
    (chiE : OExpr S (wP' ++ [a]) ([a] ++ up)) (ed : OExpr S up vd) : OExpr S (wP ++ []) ([a] ++ (vd ++ [a'])) :=
  Expr.comp (Expr.tensor eP rc)
    (castSource (List.append_assoc wP' [a] [a'])
      (Expr.comp (Expr.tensor chiE (Expr.id [a']))
        (castSource (rfl : [a] ++ (up ++ [a']) = ([a] ++ up) ++ [a'])
          (Expr.tensor (Expr.id [a]) (Expr.tensor ed (Expr.id [a']))))))

end Shapes

/-! ## The expansions -/

section Expand

variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram) (Xe : CompressedExpansion P.R.signature)

/-- The colour letters are letters of the datum. -/
theorem colourLetter_mem_letters (s c : Bool) : Cat.colourLetter s c ∈ Cat.letters := by
  unfold PlusCatalogue.colourLetter
  cases c
  · exact (Cat.colour_mem s).1
  · exact (Cat.colour_mem s).2

/-- The dual of a port of one letter is a port of the dual letter. -/
theorem portWordAt_flip_one {p : ℕ × Bool} {x : Letter} (hpw : portWordAt (Cat.plusProgram ws) p = [x]) :
    portWordAt (Cat.plusProgram ws) (p.1, !p.2) = [dualLetter x] := by
  rw [portWordAt_flip, hpw]
  rfl

/-- The leaf port of a colour letter is a port of that letter. -/
theorem portWordAt_colourPort (s c : Bool) :
    portWordAt (Cat.plusProgram ws) (Cat.colourPort ws s c) = [Cat.colourLetter s c] := by
  simp [PlusCatalogue.colourPort, portWordAt, Cat.word_leafAddr ws _ (colourLetter_mem_letters Cat s c)]

/-- The empty port has the empty word. -/
theorem portWordAt_emptyAddr_plus : portWordAt (Cat.plusProgram ws) (Cat.emptyAddr ws, false) = [] := by
  simp [portWordAt, Cat.word_emptyAddr ws]

/-- The leaf port of a letter of the datum is a port of that letter. -/
theorem portWordAt_leafAddr (a : Letter) (ha : a ∈ Cat.letters) :
    portWordAt (Cat.plusProgram ws) (Cat.leafAddr ws a, false) = [a] := by
  simp [portWordAt, Cat.word_leafAddr ws a ha]

/-- The expansion of the identity of a port of one letter. -/
theorem expandVars_identity_one {p : ℕ × Bool} {x : Letter} (hpw : portWordAt (Cat.plusProgram ws) p = [x]) :
    CExpr.expandVars Xe (Cat.plusProgram ws) (.identity p) =
      some (⟨[Xe.letterOf x], [Xe.letterOf x], Expr.id [Xe.letterOf x]⟩, []) :=
  expandVars_identity_of p (by rw [hpw]; rfl)

/-- The expansion of the identity of the empty port. -/
theorem expandVars_identity_empty :
    CExpr.expandVars Xe (Cat.plusProgram ws) (.identity (Cat.emptyAddr ws, false)) =
      some (⟨[], [], Expr.id []⟩, []) :=
  expandVars_identity_of _ (by rw [portWordAt_emptyAddr_plus]; rfl)

/-- The expansion of the cup of a port of one letter. -/
theorem expandVars_cup_one {p : ℕ × Bool} {x : Letter} (hpw : portWordAt (Cat.plusProgram ws) p = [x])
    {rc : OExpr P.R.signature [] (([x] ++ WordNode.dualWord [x]).map Xe.letterOf)} (hcup : Xe.cup [x] = some rc) :
    CExpr.expandVars Xe (Cat.plusProgram ws) (.cup p) = some (⟨_, _, rc⟩, []) := by
  simp only [CExpr.expandVars]
  rw [hpw, hcup]
  rfl

/-- The expansion of the cap of a port of one letter. -/
theorem expandVars_cap_one {p : ℕ × Bool} {x : Letter} (hpw : portWordAt (Cat.plusProgram ws) p = [x])
    {rk : OExpr P.R.signature ((WordNode.dualWord [x] ++ [x]).map Xe.letterOf) []} (hcap : Xe.cap [x] = some rk) :
    CExpr.expandVars Xe (Cat.plusProgram ws) (.cap p) = some (⟨_, _, rk⟩, []) := by
  simp only [CExpr.expandVars]
  rw [hpw, hcap]
  rfl

/-- **The expansion of the crossing of a colour letter with a port of one letter from its right**: the table entry of
the crossings at the letter followed by the colour. -/
theorem expandVars_crossProgram_one (s c : Bool) {p : ℕ × Bool} (hp : p.1 < Cat.n1 ws) {z : Letter}
    (hpw : portWordAt (Cat.plusProgram ws) p = [z])
    {E : OExpr P.R.signature ([z, Cat.colourLetter s c].map Xe.letterOf) ([Cat.colourLetter s c, z].map Xe.letterOf)}
    (hE : Xe.table Cat.crossLabel [z, Cat.colourLetter s c] [Cat.colourLetter s c, z] = some E) :
    CExpr.expandVars Xe (Cat.plusProgram ws) (Cat.crossProgram ws s c p) = some (⟨_, _, E⟩, []) := by
  have hw : (Cat.plusProgram ws).word (Cat.portNode ws p.1 p.2) = [z] :=
    (word_portNode (Cat := Cat) (ws := ws) (q := p.1) (hq := hp) (b := p.2)).trans hpw
  have h1 : portWordAt (Cat.plusProgram ws) (Cat.catAddr ws p.1 p.2 s c true, false) = [z, Cat.colourLetter s c] := by
    simp only [portWordAt, Bool.false_eq_true, ↓reduceIte, Cat.word_catAddr ws _ hp, hw, List.cons_append, List.nil_append]
  have h2 : portWordAt (Cat.plusProgram ws) (Cat.catAddr ws p.1 p.2 s c false, false) = [Cat.colourLetter s c, z] := by
    simp only [portWordAt, Bool.false_eq_true, ↓reduceIte, Cat.word_catAddr ws _ hp, hw]
  show (Xe.table Cat.crossLabel (portWordAt (Cat.plusProgram ws) (Cat.catAddr ws p.1 p.2 s c true, false))
    (portWordAt (Cat.plusProgram ws) (Cat.catAddr ws p.1 p.2 s c false, false))).map
      (fun e => ((⟨_, _, e⟩ : Σ u v, OExpr P.R.signature u v), ([] : List ℕ))) = _
  rw [h1, h2, hE]
  rfl

/-- The expansion of the identity of the leaf port of a colour letter. -/
theorem expandVars_identity_colour (s c : Bool) :
    CExpr.expandVars Xe (Cat.plusProgram ws) (.identity (Cat.colourPort ws s c)) =
      some (⟨[Xe.letterOf (Cat.colourLetter s c)], [Xe.letterOf (Cat.colourLetter s c)],
        Expr.id [Xe.letterOf (Cat.colourLetter s c)]⟩, []) :=
  expandVars_identity_one Cat ws Xe (portWordAt_colourPort Cat ws s c)

/-- **The expansion of the bent crossing of a colour letter with a port of one letter** (`crossPinv`): the read cup of
the letter, the table entry of the crossing of the colour with the dual letter from the right, the read cap of the
letter. -/
theorem expandVars_crossPinv_port (s c : Bool) {p : ℕ × Bool} (hp : p.1 < Cat.n1 ws) {x : Letter}
    (hpw : portWordAt (Cat.plusProgram ws) p = [x])
    {rc : OExpr P.R.signature [] (([x] ++ WordNode.dualWord [x]).map Xe.letterOf)} (hcup : Xe.cup [x] = some rc)
    {E : OExpr P.R.signature ([dualLetter x, Cat.colourLetter s c].map Xe.letterOf)
      ([Cat.colourLetter s c, dualLetter x].map Xe.letterOf)}
    (hE : Xe.table Cat.crossLabel [dualLetter x, Cat.colourLetter s c] [Cat.colourLetter s c, dualLetter x] = some E)
    {rk : OExpr P.R.signature ((WordNode.dualWord [x] ++ [x]).map Xe.letterOf) []} (hcap : Xe.cap [x] = some rk) :
    CExpr.expandVars Xe (Cat.plusProgram ws) (Cat.crossPinv ws s c p) =
      some (⟨_, _, crossPinvX (a := Xe.letterOf x) (a' := Xe.letterOf (dualLetter x))
        (c := Xe.letterOf (Cat.colourLetter s c)) (c₁ := Xe.letterOf (Cat.colourLetter s c)) rc E rk⟩, []) := by
  have iP := expandVars_identity_one Cat ws Xe hpw
  have iA := expandVars_identity_colour Cat ws Xe s c
  exact expandVars_comp_of (expandVars_tensor_of (expandVars_cup_one Cat ws Xe hpw hcup)
      (expandVars_tensor_of iA iP))
    (expandVars_comp_of (expandVars_tensor_of iP (expandVars_tensor_of
        (expandVars_crossProgram_one Cat ws Xe s c (p := (p.1, !p.2)) hp (portWordAt_flip_one Cat ws hpw) hE) iP))
      (expandVars_tensor_of iP (expandVars_tensor_of iA (expandVars_cap_one Cat ws Xe hpw hcap))) rfl) rfl

/-- **The expansion of the colour passing a port of one letter from its left** (`crossRight` of one port): the bent
crossing beside the empty identity, then the identities of the letter and the colour. -/
theorem expandVars_crossRight_port (s c : Bool) {p : ℕ × Bool} {x : Letter}
    (hpw : portWordAt (Cat.plusProgram ws) p = [x])
    {pinv : OExpr P.R.signature ([] ++ ([Xe.letterOf (Cat.colourLetter s c)] ++ [Xe.letterOf x]))
      ([Xe.letterOf x] ++ ([Xe.letterOf (Cat.colourLetter s c)] ++ []))}
    (hpinv : CExpr.expandVars Xe (Cat.plusProgram ws) (Cat.crossPinv ws s c p) = some (⟨_, _, pinv⟩, [])) :
    CExpr.expandVars Xe (Cat.plusProgram ws) (Cat.crossRight ws s c [p]) =
      some (⟨_, _, crossRightX pinv⟩, []) :=
  expandVars_comp_of (expandVars_tensor_of hpinv (expandVars_identity_empty Cat ws Xe))
    (expandVars_tensor_of (expandVars_identity_one Cat ws Xe hpw) (expandVars_identity_colour Cat ws Xe s c)) rfl

/-- **The expansion of the colour passing a port of one letter from its right** (`crossLeft` of one port): the table
entry of the crossing beside the empty identity, then the identities of the colour and the letter. -/
theorem expandVars_crossLeft_port (s c : Bool) {p : ℕ × Bool} (hp : p.1 < Cat.n1 ws) {x : Letter}
    (hpw : portWordAt (Cat.plusProgram ws) p = [x])
    {E : OExpr P.R.signature ([x, Cat.colourLetter s c].map Xe.letterOf) ([Cat.colourLetter s c, x].map Xe.letterOf)}
    (hE : Xe.table Cat.crossLabel [x, Cat.colourLetter s c] [Cat.colourLetter s c, x] = some E) :
    CExpr.expandVars Xe (Cat.plusProgram ws) (Cat.crossLeft ws s c [p]) =
      some (⟨_, _, crossLeftX (a := Xe.letterOf x) (c := Xe.letterOf (Cat.colourLetter s c))
        (c₁ := Xe.letterOf (Cat.colourLetter s c)) E⟩, []) :=
  expandVars_comp_of (expandVars_tensor_of (expandVars_identity_empty Cat ws Xe)
      (expandVars_crossProgram_one Cat ws Xe s c hp hpw hE))
    (expandVars_tensor_of (expandVars_identity_colour Cat ws Xe s c) (expandVars_identity_one Cat ws Xe hpw)) rfl

/-- **The expansion of the dual colour passing a port of one letter from its left** (`crossDualExpr` of one port): the
read cup of the colour, the colour passing the letter from its right, the read cap of the colour. -/
theorem expandVars_crossDualExpr_port (s : Bool) {p : ℕ × Bool} {x : Letter}
    (hpw : portWordAt (Cat.plusProgram ws) p = [x])
    {cA : OExpr P.R.signature []
      (([Cat.colourLetter s false] ++ WordNode.dualWord [Cat.colourLetter s false]).map Xe.letterOf)}
    (hcA : Xe.cup [Cat.colourLetter s false] = some cA)
    {Lx : OExpr P.R.signature ([] ++ [Xe.letterOf x, Xe.letterOf (Cat.colourLetter s false)])
      ([Xe.letterOf (Cat.colourLetter s false)] ++ [Xe.letterOf x])}
    (hL : CExpr.expandVars Xe (Cat.plusProgram ws) (Cat.crossLeft ws s false [p]) = some (⟨_, _, Lx⟩, []))
    {kA : OExpr P.R.signature
      ((WordNode.dualWord [Cat.colourLetter s false] ++ [Cat.colourLetter s false]).map Xe.letterOf) []}
    (hkA : Xe.cap [Cat.colourLetter s false] = some kA) :
    CExpr.expandVars Xe (Cat.plusProgram ws) (crossDualExpr Cat ws s [p]) =
      some (⟨_, _, crossDualX (c' := Xe.letterOf (Cat.colourLetter s true)) cA Lx kA⟩, []) := by
  have iP := expandVars_identity_one Cat ws Xe hpw
  have iD := expandVars_identity_colour Cat ws Xe s true
  have hwA := portWordAt_colourPort Cat ws s false
  exact expandVars_comp_of (expandVars_tensor_of iD (expandVars_tensor_of iP
      (expandVars_cup_one Cat ws Xe hwA hcA)))
    (expandVars_comp_of (expandVars_tensor_of iD (expandVars_tensor_of hL iD))
      (expandVars_tensor_of (expandVars_cap_one Cat ws Xe hwA hkA) (expandVars_tensor_of iP iD)) rfl) rfl

/-- The expansion of the identities of the two colour wires of a side. -/
theorem expandVars_idPorts_colourPair (s : Bool) :
    CExpr.expandVars Xe (Cat.plusProgram ws) (Cat.idPorts ws (Section14Composite.leafPorts Cat ws (colourPair Cat s))) =
      some (⟨_, _, Expr.tensor (Expr.id [Xe.letterOf (Cat.colourLetter s true)])
        (Expr.id [Xe.letterOf (Cat.colourLetter s false)])⟩, []) :=
  expandVars_tensor_of (expandVars_identity_colour Cat ws Xe s true) (expandVars_identity_colour Cat ws Xe s false)

/-- **The expansion of the crossings of a string of one letter crossing the branch** (`chiTerm` of one port): the
loop passes the letter beside the dual colour and the branch, then the branch beside the dual colour and the loop,
then the dual colour beside the branch and the loop. -/
theorem expandVars_chiTerm_of (s : Bool) {p : ℕ × Bool} {x : Letter}
    {XR : OExpr P.R.signature (([] ++ ([Xe.letterOf (Cat.colourLetter s false)] ++ [Xe.letterOf x])) ++ [])
      ([Xe.letterOf x] ++ [Xe.letterOf (Cat.colourLetter s false)])}
    (hXR : CExpr.expandVars Xe (Cat.plusProgram ws) (Cat.crossRight ws s false [p]) = some (⟨_, _, XR⟩, []))
    {XD : OExpr P.R.signature ([Xe.letterOf (Cat.colourLetter s true)] ++ ([Xe.letterOf x] ++ []))
      ([] ++ ([Xe.letterOf x] ++ [Xe.letterOf (Cat.colourLetter s true)]))}
    (hXD : CExpr.expandVars Xe (Cat.plusProgram ws) (crossDualExpr Cat ws s [p]) = some (⟨_, _, XD⟩, [])) :
    CExpr.expandVars Xe (Cat.plusProgram ws) (flatten Cat ws (chiTerm Cat ws s [p])) =
      some (⟨_, _, chiX XR XD⟩, []) := by
  have iD := expandVars_identity_colour Cat ws Xe s true
  have iA := expandVars_identity_colour Cat ws Xe s false
  exact expandVars_comp_of (expandVars_tensor_of (expandVars_tensor_of iD iA) hXR)
    (expandVars_comp_of (expandVars_tensor_of iD (expandVars_tensor_of hXR iA))
      (expandVars_tensor_of hXD (expandVars_tensor_of iA iA)) rfl) rfl

/-- **The expansion of the crossings of a string of one letter crossing the branch, from the cups, caps and table
entries** (Lemma 14.51): with the read cups and caps of the letter and of the colour and the table entries of the
crossings of the colour with the dual letter and with the letter from the right, the crossings `χ` of a wrap by a port
`p` of one letter `x` expand to `chiX` of the colour passing `p` from its left (the bent crossing) and of the dual
colour passing it. -/
theorem expandVars_chiTerm_port (s : Bool) {p : ℕ × Bool} (hp : p.1 < Cat.n1 ws) {x : Letter}
    (hpw : portWordAt (Cat.plusProgram ws) p = [x])
    {rc : OExpr P.R.signature [] (([x] ++ WordNode.dualWord [x]).map Xe.letterOf)} (hcup : Xe.cup [x] = some rc)
    {rk : OExpr P.R.signature ((WordNode.dualWord [x] ++ [x]).map Xe.letterOf) []} (hcap : Xe.cap [x] = some rk)
    {E₁ : OExpr P.R.signature ([dualLetter x, Cat.colourLetter s false].map Xe.letterOf)
      ([Cat.colourLetter s false, dualLetter x].map Xe.letterOf)}
    (hE₁ : Xe.table Cat.crossLabel [dualLetter x, Cat.colourLetter s false] [Cat.colourLetter s false, dualLetter x] =
      some E₁)
    {E₂ : OExpr P.R.signature ([x, Cat.colourLetter s false].map Xe.letterOf)
      ([Cat.colourLetter s false, x].map Xe.letterOf)}
    (hE₂ : Xe.table Cat.crossLabel [x, Cat.colourLetter s false] [Cat.colourLetter s false, x] = some E₂)
    {cA : OExpr P.R.signature []
      (([Cat.colourLetter s false] ++ WordNode.dualWord [Cat.colourLetter s false]).map Xe.letterOf)}
    (hcA : Xe.cup [Cat.colourLetter s false] = some cA)
    {kA : OExpr P.R.signature
      ((WordNode.dualWord [Cat.colourLetter s false] ++ [Cat.colourLetter s false]).map Xe.letterOf) []}
    (hkA : Xe.cap [Cat.colourLetter s false] = some kA) :
    CExpr.expandVars Xe (Cat.plusProgram ws) (flatten Cat ws (chiTerm Cat ws s [p])) =
      some (⟨_, _, chiX (crossRightX (crossPinvX (a := Xe.letterOf x) (a' := Xe.letterOf (dualLetter x))
          (c := Xe.letterOf (Cat.colourLetter s false)) (c₁ := Xe.letterOf (Cat.colourLetter s false)) rc E₁ rk))
        (crossDualX (c' := Xe.letterOf (Cat.colourLetter s true)) cA
          (crossLeftX (a := Xe.letterOf x) (c := Xe.letterOf (Cat.colourLetter s false))
            (c₁ := Xe.letterOf (Cat.colourLetter s false)) E₂) kA)⟩, []) :=
  expandVars_chiTerm_of Cat ws Xe s
    (expandVars_crossRight_port Cat ws Xe s false hpw
      (expandVars_crossPinv_port Cat ws Xe s false hp hpw hcup hE₁ hcap))
    (expandVars_crossDualExpr_port Cat ws Xe s hpw hcA (expandVars_crossLeft_port Cat ws Xe s false hp hpw hE₂) hkA)

/-- **The expansion of the crossings of the colour wires of a side with a port of one letter** (`sideChi` of a side
that is a map `β`): the colour passes the letter beside the dual colour, then the dual colour beside the colour. -/
theorem expandVars_sideChi_some_of (q : ℕ × Bool) (sp : RotSide P) {x : Letter}
    {XR : OExpr P.R.signature (([] ++ ([Xe.letterOf (Cat.colourLetter sp.side false)] ++ [Xe.letterOf x])) ++ [])
      ([Xe.letterOf x] ++ [Xe.letterOf (Cat.colourLetter sp.side false)])}
    (hXR : CExpr.expandVars Xe (Cat.plusProgram ws) (Cat.crossRight ws sp.side false [q]) = some (⟨_, _, XR⟩, []))
    {XD : OExpr P.R.signature ([Xe.letterOf (Cat.colourLetter sp.side true)] ++ ([Xe.letterOf x] ++ []))
      ([] ++ ([Xe.letterOf x] ++ [Xe.letterOf (Cat.colourLetter sp.side true)]))}
    (hXD : CExpr.expandVars Xe (Cat.plusProgram ws) (crossDualExpr Cat ws sp.side [q]) = some (⟨_, _, XD⟩, [])) :
    CExpr.expandVars Xe (Cat.plusProgram ws) (flatten Cat ws (sideChi Cat ws q (some sp))) =
      some (⟨_, _, sideChiX XR XD⟩, []) :=
  expandVars_comp_of (expandVars_tensor_of (expandVars_identity_colour Cat ws Xe sp.side true) hXR)
    (expandVars_tensor_of hXD (expandVars_identity_colour Cat ws Xe sp.side false)) rfl

/-- **The expansion of the crossings of an identity side with a port of one letter** (`sideChi` of an identity side):
the identity of the letter. -/
theorem expandVars_sideChi_none_port {q : ℕ × Bool} {x : Letter} (hx : x ∈ Cat.letters)
    (hpw : portWordAt (Cat.plusProgram ws) q = [x]) :
    CExpr.expandVars Xe (Cat.plusProgram ws) (flatten Cat ws (sideChi Cat ws q none)) =
      some (⟨[Xe.letterOf x], [Xe.letterOf x], Expr.id [Xe.letterOf x]⟩, []) := by
  have hw : Cat.pws ws [q] = [x] := by simp [PlusCatalogue.pws, hpw]
  rw [show flatten Cat ws (sideChi Cat ws q none) = Cat.idPorts ws (Section14Composite.leafPorts Cat ws (Cat.pws ws [q])) from rfl, hw]
  exact expandVars_identity_one Cat ws Xe (portWordAt_leafAddr Cat ws x hx)

/-- **The expansion of the crossings of a wrap of a rotation** (`rotChi`): the crossings of the left side beside the
identities of the colour wires of the right side, then those of the right side beside the identities of the colour
wires of the left side. -/
theorem expandVars_rotChi_of (oR oL : Option (RotSide P)) (q : ℕ × Bool)
    {wR wL uL vL uR vR : List (Fin P.R.letters)} {eIR : OExpr P.R.signature wR wR} {eIL : OExpr P.R.signature wL wL}
    {eL : OExpr P.R.signature uL vL} {eR : OExpr P.R.signature uR vR}
    (hIR : CExpr.expandVars Xe (Cat.plusProgram ws) (Cat.idPorts ws (Section14Composite.leafPorts Cat ws (rotSideColours Cat oR))) =
      some (⟨_, _, eIR⟩, []))
    (hL : CExpr.expandVars Xe (Cat.plusProgram ws) (flatten Cat ws (sideChi Cat ws q oL)) = some (⟨_, _, eL⟩, []))
    (hR : CExpr.expandVars Xe (Cat.plusProgram ws) (flatten Cat ws (sideChi Cat ws q oR)) = some (⟨_, _, eR⟩, []))
    (hIL : CExpr.expandVars Xe (Cat.plusProgram ws) (Cat.idPorts ws (Section14Composite.leafPorts Cat ws (rotSideColours Cat oL))) =
      some (⟨_, _, eIL⟩, []))
    (h : uR ++ wL = wR ++ vL) :
    CExpr.expandVars Xe (Cat.plusProgram ws) (flatten Cat ws (rotChi Cat ws oR oL q)) =
      some (⟨_, _, Expr.comp (Expr.tensor eIR eL) (castSource h (Expr.tensor eR eIL))⟩, []) :=
  expandVars_comp_of (expandVars_tensor_of hIR hL) (expandVars_tensor_of hR hIL) h

/-- The expansion of the identities of the colour wires of an identity side: the empty identity. -/
theorem expandVars_idPorts_rotSideColours_none :
    CExpr.expandVars Xe (Cat.plusProgram ws) (Cat.idPorts ws (Section14Composite.leafPorts Cat ws (rotSideColours Cat (P := P) none))) =
      some (⟨[], [], Expr.id []⟩, []) :=
  expandVars_identity_empty Cat ws Xe

/-- The expansion of the identities of the colour wires of a side that is a map `β`. -/
theorem expandVars_idPorts_rotSideColours_some (sp : RotSide P) :
    CExpr.expandVars Xe (Cat.plusProgram ws) (Cat.idPorts ws (Section14Composite.leafPorts Cat ws (rotSideColours Cat (some sp)))) =
      some (⟨_, _, Expr.tensor (Expr.id [Xe.letterOf (Cat.colourLetter sp.side true)])
        (Expr.id [Xe.letterOf (Cat.colourLetter sp.side false)])⟩, []) :=
  expandVars_idPorts_colourPair Cat ws Xe sp.side

set_option maxHeartbeats 1000000 in
/-- **The expansion of a wrap (C2) by a string of one letter** (Lemma 14.51): when the wrap expands, the port
expanding to `eP`, the crossings `χ` to `chiE` and the cup of the letter `x` to `rc`, the wrapped disc expands to an
expression `ed` from the string `up` after the letter at the target of `χ`, and the wrap expands to
`wrapXE eP rc chiE ed`. -/
theorem expandVars_wrap_one (port X : Word) (chi : Term Letter (Section14Composite.Piece P))
    (d : Disc Letter (Section14Composite.Piece P)) {x : Letter} (hX : X = [x]) (hx : x ∈ Cat.letters)
    (hx' : dualLetter x ∈ Cat.letters) {wP wP' up : List (Fin P.R.letters)} {eP : OExpr P.R.signature wP wP'}
    (hP : CExpr.expandVars Xe (Cat.plusProgram ws) (Cat.idPorts ws (Section14Composite.leafPorts Cat ws port)) =
      some (⟨_, _, eP⟩, []))
    {chiE : OExpr P.R.signature (wP' ++ [Xe.letterOf x]) ([Xe.letterOf x] ++ up)}
    (hchi : CExpr.expandVars Xe (Cat.plusProgram ws) (flatten Cat ws chi) = some (⟨_, _, chiE⟩, []))
    {rc : OExpr P.R.signature [] (([x] ++ WordNode.dualWord [x]).map Xe.letterOf)} (hcup : Xe.cup [x] = some rc)
    {u v : List (Fin P.R.letters)} {e' : OExpr P.R.signature u v} {ps' : List ℕ}
    (he : CExpr.expandVars Xe (Cat.plusProgram ws)
      (flatten Cat ws ((Disc.wrap port X chi d).term (plusKinds Cat ws))) = some (⟨u, v, e'⟩, ps')) :
    ∃ (vd : List (Fin P.R.letters)) (ed : OExpr P.R.signature up vd) (pd : List ℕ),
      CExpr.expandVars Xe (Cat.plusProgram ws) (flatten Cat ws (d.term (plusKinds Cat ws))) =
        some (⟨up, vd, ed⟩, pd) ∧
      (⟨u, v, e'⟩ : Σ u v, OExpr P.R.signature u v) =
        ⟨_, _, wrapXE (a := Xe.letterOf x) (a' := Xe.letterOf (dualLetter x)) eP rc chiE ed⟩ := by
  subst hX
  have hT : flatten Cat ws ((Disc.wrap port [x] chi d).term (plusKinds Cat ws)) =
      .comp (.tensor (Cat.idPorts ws (Section14Composite.leafPorts Cat ws port)) (.cup (Cat.leafAddr ws x, false)))
        (.comp (.tensor (flatten Cat ws chi) (.identity (Cat.leafAddr ws (dualLetter x), false)))
          (.tensor (.identity (Cat.leafAddr ws x, false))
            (.tensor (flatten Cat ws (d.term (plusKinds Cat ws)))
              (.identity (Cat.leafAddr ws (dualLetter x), false))))) := rfl
  rw [hT] at he
  have iX := expandVars_identity_one Cat ws Xe (portWordAt_leafAddr Cat ws x hx)
  have iD := expandVars_identity_one Cat ws Xe (portWordAt_leafAddr Cat ws (dualLetter x) hx')
  have hc := expandVars_cup_one Cat ws Xe (portWordAt_leafAddr Cat ws x hx) hcup
  obtain ⟨u₁, m₁, w₁, eA, eR, pA, pR, hA, hR, hE1, -⟩ := expandVars_comp_inv he
  obtain ⟨m₁', m₂, w₂, eB, eW, pB, pW, hB, hW, hE2, -⟩ := expandVars_comp_inv hR
  obtain ⟨a₁, b₁, a₂, b₂, eI, eT, pI, pT, hI, hTt, hEW, -⟩ := expandVars_tensor_inv hW
  obtain ⟨ud, vd, uy, vy, ed, eY, pd, pY, hd, hY, hET, -⟩ := expandVars_tensor_inv hTt
  have hBf := expandVars_tensor_of hchi iD
  rw [hBf] at hB
  rw [iX] at hI
  rw [iD] at hY
  have hm₂ : m₂ = ([Xe.letterOf x] ++ up) ++ [Xe.letterOf (dualLetter x)] := by
    have h := congrArg (Option.map (fun E : (Σ u v, OExpr P.R.signature u v) × List ℕ => E.1.2.1)) hB
    simpa using h.symm
  subst hm₂
  simp only [Option.some.injEq, Prod.mk.injEq, Sigma.mk.injEq] at hI hY
  obtain ⟨⟨rfl, rfl, -⟩, -⟩ := hI
  obtain ⟨⟨rfl, rfl, -⟩, -⟩ := hY
  have hW' := congrArg (fun E : Σ u v, OExpr P.R.signature u v => E.1) hEW
  have hT' := congrArg (fun E : Σ u v, OExpr P.R.signature u v => E.1) hET
  simp only at hW' hT'
  subst hT'
  have hud : ud = up := by
    have h := hW'
    simp only [List.cons_append, List.nil_append, List.cons.injEq, true_and] at h
    exact (List.append_cancel_right h).symm
  subst hud
  refine ⟨vd, ed, pd, hd, ?_⟩
  have hfwd := expandVars_comp_of (expandVars_tensor_of hP hc)
    (expandVars_comp_of hBf (expandVars_tensor_of iX (expandVars_tensor_of hd iD)) rfl)
    (List.append_assoc wP' [Xe.letterOf x] [Xe.letterOf (dualLetter x)])
  have he' := he.symm.trans hfwd
  simp only [Option.some.injEq, Prod.mk.injEq] at he'
  rw [he'.1]
  rfl

/-- The expansion of the identities of the port `A^∨ A A` of the disc of a subtree. -/
theorem expandVars_idPorts_detPort (s : Bool) :
    CExpr.expandVars Xe (Cat.plusProgram ws) (Cat.idPorts ws (Section14Composite.leafPorts Cat ws (detPort Cat s))) =
      some (⟨_, _, Expr.tensor (Expr.id [Xe.letterOf (Cat.colourLetter s true)])
        (Expr.tensor (Expr.id [Xe.letterOf (Cat.colourLetter s false)])
          (Expr.id [Xe.letterOf (Cat.colourLetter s false)]))⟩, []) :=
  expandVars_tensor_of (expandVars_identity_colour Cat ws Xe s true)
    (expandVars_tensor_of (expandVars_identity_colour Cat ws Xe s false) (expandVars_identity_colour Cat ws Xe s false))

/-- **The expansion of a string of one letter crossing the branch** (`crossWrap` by one port `p` of one letter `x`,
Lemma 14.51): when it expands, the disc of the subtree expands to an expression `ed`, and the wrap expands to
`wrapXE` of the identities of `A^∨ A A`, the read cup of `x`, the crossings `chiX` and `ed`. -/
theorem expandVars_crossWrap_port (s : Bool) {p : ℕ × Bool} (hp : p.1 < Cat.n1 ws) {x : Letter}
    (hpw : portWordAt (Cat.plusProgram ws) p = [x]) (hx : x ∈ Cat.letters) (hx' : dualLetter x ∈ Cat.letters)
    {rc : OExpr P.R.signature [] (([x] ++ WordNode.dualWord [x]).map Xe.letterOf)} (hcup : Xe.cup [x] = some rc)
    {rk : OExpr P.R.signature ((WordNode.dualWord [x] ++ [x]).map Xe.letterOf) []} (hcap : Xe.cap [x] = some rk)
    {E₁ : OExpr P.R.signature ([dualLetter x, Cat.colourLetter s false].map Xe.letterOf)
      ([Cat.colourLetter s false, dualLetter x].map Xe.letterOf)}
    (hE₁ : Xe.table Cat.crossLabel [dualLetter x, Cat.colourLetter s false] [Cat.colourLetter s false, dualLetter x] =
      some E₁)
    {E₂ : OExpr P.R.signature ([x, Cat.colourLetter s false].map Xe.letterOf)
      ([Cat.colourLetter s false, x].map Xe.letterOf)}
    (hE₂ : Xe.table Cat.crossLabel [x, Cat.colourLetter s false] [Cat.colourLetter s false, x] = some E₂)
    {cA : OExpr P.R.signature []
      (([Cat.colourLetter s false] ++ WordNode.dualWord [Cat.colourLetter s false]).map Xe.letterOf)}
    (hcA : Xe.cup [Cat.colourLetter s false] = some cA)
    {kA : OExpr P.R.signature
      ((WordNode.dualWord [Cat.colourLetter s false] ++ [Cat.colourLetter s false]).map Xe.letterOf) []}
    (hkA : Xe.cap [Cat.colourLetter s false] = some kA) (D : Disc Letter (Section14Composite.Piece P))
    {u v : List (Fin P.R.letters)} {e' : OExpr P.R.signature u v} {ps' : List ℕ}
    (he : CExpr.expandVars Xe (Cat.plusProgram ws)
      (flatten Cat ws ((crossWrap Cat ws s [p] D).term (plusKinds Cat ws))) = some (⟨u, v, e'⟩, ps')) :
    ∃ (vd : List (Fin P.R.letters))
      (ed : OExpr P.R.signature ([Xe.letterOf (Cat.colourLetter s true)] ++
        ([Xe.letterOf (Cat.colourLetter s false)] ++ [Xe.letterOf (Cat.colourLetter s false)])) vd) (pd : List ℕ),
      CExpr.expandVars Xe (Cat.plusProgram ws) (flatten Cat ws (D.term (plusKinds Cat ws))) =
        some (⟨_, vd, ed⟩, pd) ∧
      (⟨u, v, e'⟩ : Σ u v, OExpr P.R.signature u v) =
        ⟨_, _, wrapXE (a := Xe.letterOf x) (a' := Xe.letterOf (dualLetter x))
          (Expr.tensor (Expr.id [Xe.letterOf (Cat.colourLetter s true)])
            (Expr.tensor (Expr.id [Xe.letterOf (Cat.colourLetter s false)])
              (Expr.id [Xe.letterOf (Cat.colourLetter s false)]))) rc
          (chiX (crossRightX (crossPinvX (a := Xe.letterOf x) (a' := Xe.letterOf (dualLetter x))
              (c := Xe.letterOf (Cat.colourLetter s false)) (c₁ := Xe.letterOf (Cat.colourLetter s false)) rc E₁ rk))
            (crossDualX (c' := Xe.letterOf (Cat.colourLetter s true)) cA
              (crossLeftX (a := Xe.letterOf x) (c := Xe.letterOf (Cat.colourLetter s false))
                (c₁ := Xe.letterOf (Cat.colourLetter s false)) E₂) kA)) ed⟩ :=
  expandVars_wrap_one Cat ws Xe (detPort Cat s) (Cat.pws ws [p]) (chiTerm Cat ws s [p]) D
    (by simp [PlusCatalogue.pws, hpw]) hx hx' (expandVars_idPorts_detPort Cat ws Xe s)
    (expandVars_chiTerm_port Cat ws Xe s hp hpw hcup hcap hE₁ hE₂ hcA hkA) hcup he

end Expand

end SymPlGH.Paper.Section14Record
