module

public import SymPlGH.Paper.Section14WrapCrossChiWord
public import SymPlGH.Paper.Section14WrapCrossDualWordDef

/-!
# The expansion of the crossings of a wrap by a string (Lemma 14.51, in the proof of Lemma 14.36)

A wrap (C2) of the family of discs of `D⁺` by a port `p` whose string `Z` has several letters has a composite `χ` of
crossings of `Z` with the colour wires of its port. Each crossing of the colour `A` of a side with `p` from its left is
the crossing of the dual string from the right bent along the read cup and the read cap of `Z` (`crossPinv`); the dual
colour passing `p` is the colour passing it from the right with its two colour legs bent along the cup and the cap of the
colour (`crossDualExpr`). Over any expansion `Xe` of the letters, given the cup and the cap of `Z` and of the colour and
the two table entries of the crossings of the colour with `Z^∨` and with `Z`, these composites expand to the crossings
of the colour wires with a whole string:

* `sigma_crossPinvXW_of`, `sigma_crossDualXW_of`: the expanded composites are the bent crossings of a whole string;
* `expandVars_crossPinv_word`, `expandVars_crossRight_word`, `expandVars_crossLeft_word`,
  `expandVars_crossDualExpr_word`: the crossings of a colour with a port of several letters;
* `expandVars_chiTerm_word`: **the crossings of a string crossing the branch** (`chiGXW`);
* `expandVars_sideChi_some_word`, `expandVars_rotChi_word`: **the crossings of the wraps of a rotation**.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Paper.Section14Composite

section Shapes

variable {n : ℕ} {S : CouponSignature n}

/-- **The expanded bent crossing is the bent crossing of a whole string**: the read cup `rc` of a word equal to
`Y ++ Yd` beside the identities of the colour and of `Y`, the crossing `E` between words equal to `Yd ++ [c]` and
`[c₁] ++ Yd` beside the identities of `Y`, and the read cap `rk` of a word equal to `Yd ++ Y`, with their words. -/
theorem sigma_crossPinvXW_of {Y Yd V W₁ W₂ W₃ : List (Fin n)} {c c₁ : Fin n} (rc : OExpr S [] V)
    (E : OExpr S W₁ W₂) (rk : OExpr S W₃ []) (hV : V = Y ++ Yd) (h₁ : W₁ = Yd ++ [c]) (h₂ : W₂ = [c₁] ++ Yd)
    (h₃ : W₃ = Yd ++ Y) (hA : Y ++ (W₁ ++ Y) = V ++ ([c] ++ Y)) (hB : Y ++ ([c₁] ++ W₃) = Y ++ (W₂ ++ Y)) :
    (⟨_, _, Expr.comp (Expr.tensor rc (Expr.tensor (Expr.id [c]) (Expr.id Y)))
      (castSource hA (Expr.comp (Expr.tensor (Expr.id Y) (Expr.tensor E (Expr.id Y)))
        (castSource hB (Expr.tensor (Expr.id Y) (Expr.tensor (Expr.id [c₁]) rk)))))⟩ : Σ u v, OExpr S u v) =
      ⟨_, _, crossPinvXW (castTarget hV rc) (castTarget h₂ (castSource h₁ E)) (castSource h₃ rk)⟩ := by
  subst hV h₁ h₂ h₃
  rfl

/-- **The colour passing a whole string from its right** `Y ++ [c] → [c₁] ++ Y`: the crossing `E` beside the empty
identity, then the identities of the colour and of `Y`. -/
def crossLeftXW {Y : List (Fin n)} {c c₁ : Fin n} (E : OExpr S (Y ++ [c]) ([c₁] ++ Y)) :
    OExpr S ([] ++ (Y ++ [c])) ([c₁] ++ Y) :=
  Expr.comp (Expr.tensor (Expr.id []) E)
    (castSource (by simp : [c₁] ++ Y = [] ++ ([c₁] ++ Y)) (Expr.tensor (Expr.id [c₁]) (Expr.id Y)))

/-- **The expanded colour passing a string from its right is that of a whole string**: the crossing `E` between words
equal to `Y ++ [c]` and `[c₁] ++ Y` beside the empty identity, then the identities of the colour and of `Y`. -/
theorem sigma_crossLeftXW_of {Y W₁ W₂ : List (Fin n)} {c c₁ : Fin n} (E : OExpr S W₁ W₂) (h₁ : W₁ = Y ++ [c])
    (h₂ : W₂ = [c₁] ++ Y) (hA : [c₁] ++ Y = [] ++ W₂) :
    (⟨_, _, Expr.comp (Expr.tensor (Expr.id []) E) (castSource hA (Expr.tensor (Expr.id [c₁]) (Expr.id Y)))⟩ :
      Σ u v, OExpr S u v) = ⟨_, _, crossLeftXW (castTarget h₂ (castSource h₁ E))⟩ := by
  subst h₁ h₂
  rfl

/-- **The expanded dual colour passing a string from its left is that of a whole string**: the cup of the colour
beside the identities of the dual colour and of `Y`, the colour passing `Y` from its right (`L`, between words equal
to `[] ++ (Y ++ [c₁])` and `[c] ++ Y`) between the identities of the dual colour, and the cap of the colour before the
identities of `Y` and of the dual colour. -/
theorem sigma_crossDualXW_of {Y WL WR : List (Fin n)} {c c₁ c'₀ c'₁ : Fin n} (cA : OExpr S [] [c₁, c'₁])
    (L : OExpr S WL WR) (kA : OExpr S [c'₀, c] []) (hL : WL = [] ++ (Y ++ [c₁])) (hR : WR = [c] ++ Y)
    (hA : [c'₀] ++ (WL ++ [c'₁]) = [c'₀] ++ (Y ++ [c₁, c'₁]))
    (hB : [c'₀, c] ++ (Y ++ [c'₁]) = [c'₀] ++ (WR ++ [c'₁])) :
    (⟨_, _, Expr.comp (Expr.tensor (Expr.id [c'₀]) (Expr.tensor (Expr.id Y) cA))
      (castSource hA (Expr.comp (Expr.tensor (Expr.id [c'₀]) (Expr.tensor L (Expr.id [c'₁])))
        (castSource hB (Expr.tensor kA (Expr.tensor (Expr.id Y) (Expr.id [c'₁]))))))⟩ : Σ u v, OExpr S u v) =
      ⟨_, _, crossDualXW cA (castTarget hR (castSource hL L)) kA⟩ := by
  subst hL hR
  rfl

end Shapes

/-! ## The expansions -/

section Expand

variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram) (Xe : CompressedExpansion P.R.signature)

/-- The expansion of the identity of a port of a string. -/
theorem expandVars_idPort_word {p : ℕ × Bool} {Z : Word} (hpw : portWordAt (Cat.plusProgram ws) p = Z) :
    CExpr.expandVars Xe (Cat.plusProgram ws) (.identity p) =
      some (⟨Z.map Xe.letterOf, Z.map Xe.letterOf, Expr.id (Z.map Xe.letterOf)⟩, []) :=
  expandVars_identity_of p (by rw [hpw])

/-- The expansion of the cup of a port of a string. -/
theorem expandVars_cup_word {p : ℕ × Bool} {Z : Word} (hpw : portWordAt (Cat.plusProgram ws) p = Z)
    {rc : OExpr P.R.signature [] ((Z ++ WordNode.dualWord Z).map Xe.letterOf)} (hcup : Xe.cup Z = some rc) :
    CExpr.expandVars Xe (Cat.plusProgram ws) (.cup p) = some (⟨_, _, rc⟩, []) := by
  subst hpw
  simp only [CExpr.expandVars]
  rw [hcup]
  rfl

/-- The expansion of the cap of a port of a string. -/
theorem expandVars_cap_word {p : ℕ × Bool} {Z : Word} (hpw : portWordAt (Cat.plusProgram ws) p = Z)
    {rk : OExpr P.R.signature ((WordNode.dualWord Z ++ Z).map Xe.letterOf) []} (hcap : Xe.cap Z = some rk) :
    CExpr.expandVars Xe (Cat.plusProgram ws) (.cap p) = some (⟨_, _, rk⟩, []) := by
  subst hpw
  simp only [CExpr.expandVars]
  rw [hcap]
  rfl

/-- **The expansion of the crossing of a colour letter with a port of a string from its right**: the table entry of the
crossings at the string followed by the colour. -/
theorem expandVars_crossProgram_word (s c : Bool) {p : ℕ × Bool} (hp : p.1 < Cat.n1 ws) {Z : Word}
    (hpw : portWordAt (Cat.plusProgram ws) p = Z)
    {E : OExpr P.R.signature ((Z ++ [Cat.colourLetter s c]).map Xe.letterOf)
      ((Cat.colourLetter s c :: Z).map Xe.letterOf)}
    (hE : Xe.table Cat.crossLabel (Z ++ [Cat.colourLetter s c]) (Cat.colourLetter s c :: Z) = some E) :
    CExpr.expandVars Xe (Cat.plusProgram ws) (Cat.crossProgram ws s c p) = some (⟨_, _, E⟩, []) := by
  have hw : (Cat.plusProgram ws).word (Cat.portNode ws p.1 p.2) = Z :=
    (word_portNode (Cat := Cat) (ws := ws) (q := p.1) (hq := hp) (b := p.2)).trans hpw
  have h1 : portWordAt (Cat.plusProgram ws) (Cat.catAddr ws p.1 p.2 s c true, false) = Z ++ [Cat.colourLetter s c] := by
    simp only [portWordAt, Bool.false_eq_true, ↓reduceIte, Cat.word_catAddr ws _ hp, hw]
  have h2 : portWordAt (Cat.plusProgram ws) (Cat.catAddr ws p.1 p.2 s c false, false) = Cat.colourLetter s c :: Z := by
    simp only [portWordAt, Bool.false_eq_true, ↓reduceIte, Cat.word_catAddr ws _ hp, hw]
  show (Xe.table Cat.crossLabel (portWordAt (Cat.plusProgram ws) (Cat.catAddr ws p.1 p.2 s c true, false))
    (portWordAt (Cat.plusProgram ws) (Cat.catAddr ws p.1 p.2 s c false, false))).map
      (fun e => ((⟨_, _, e⟩ : Σ u v, OExpr P.R.signature u v), ([] : List ℕ))) = _
  rw [h1, h2, hE]
  rfl

/-- **The expansion of the bent crossing of a colour letter with a port of a string** (`crossPinv`): the read cup of
the string, the table entry of the crossing of the colour with the dual string from the right, the read cap of the
string, as the bent crossing of a whole string. -/
theorem expandVars_crossPinv_word (s c : Bool) {p : ℕ × Bool} (hp : p.1 < Cat.n1 ws) {Z : Word}
    (hpw : portWordAt (Cat.plusProgram ws) p = Z)
    {rc : OExpr P.R.signature [] ((Z ++ WordNode.dualWord Z).map Xe.letterOf)} (hcup : Xe.cup Z = some rc)
    {E : OExpr P.R.signature ((WordNode.dualWord Z ++ [Cat.colourLetter s c]).map Xe.letterOf)
      ((Cat.colourLetter s c :: WordNode.dualWord Z).map Xe.letterOf)}
    (hE : Xe.table Cat.crossLabel (WordNode.dualWord Z ++ [Cat.colourLetter s c])
      (Cat.colourLetter s c :: WordNode.dualWord Z) = some E)
    {rk : OExpr P.R.signature ((WordNode.dualWord Z ++ Z).map Xe.letterOf) []} (hcap : Xe.cap Z = some rk) :
    CExpr.expandVars Xe (Cat.plusProgram ws) (Cat.crossPinv ws s c p) =
      some (⟨_, _, crossPinvXW (Y := Z.map Xe.letterOf) (Yd := (WordNode.dualWord Z).map Xe.letterOf)
        (c := Xe.letterOf (Cat.colourLetter s c)) (c₁ := Xe.letterOf (Cat.colourLetter s c))
        (castTarget (List.map_append ..) rc) (castTarget (by simp) (castSource (List.map_append ..) E))
        (castSource (List.map_append ..) rk)⟩, []) := by
  have iP := expandVars_idPort_word Cat ws Xe hpw
  have iA := expandVars_identity_colour Cat ws Xe s c
  have hpd : portWordAt (Cat.plusProgram ws) (p.1, !p.2) = WordNode.dualWord Z := by rw [portWordAt_flip, hpw]
  refine (expandVars_comp_of (expandVars_tensor_of (expandVars_cup_word Cat ws Xe hpw hcup)
      (expandVars_tensor_of iA iP))
    (expandVars_comp_of (expandVars_tensor_of iP (expandVars_tensor_of
        (expandVars_crossProgram_word Cat ws Xe s c (p := (p.1, !p.2)) hp hpd hE) iP))
      (expandVars_tensor_of iP (expandVars_tensor_of iA (expandVars_cap_word Cat ws Xe hpw hcap)))
      (by simp)) (by simp)).trans ?_
  exact congrArg (fun x => some (x, ([] : List ℕ))) (sigma_crossPinvXW_of _ _ _ _ _ _ _ _ _)

/-- **The expansion of the colour passing a port of a string from its left** (`crossRight` of one port): the bent
crossing beside the empty identity, then the identities of the string and the colour. -/
theorem expandVars_crossRight_word (s c : Bool) {p : ℕ × Bool} {Z : Word}
    (hpw : portWordAt (Cat.plusProgram ws) p = Z)
    {pinv : OExpr P.R.signature ([] ++ ([Xe.letterOf (Cat.colourLetter s c)] ++ Z.map Xe.letterOf))
      (Z.map Xe.letterOf ++ ([Xe.letterOf (Cat.colourLetter s c)] ++ []))}
    (hpinv : CExpr.expandVars Xe (Cat.plusProgram ws) (Cat.crossPinv ws s c p) = some (⟨_, _, pinv⟩, [])) :
    CExpr.expandVars Xe (Cat.plusProgram ws) (Cat.crossRight ws s c [p]) =
      some (⟨_, _, crossRightXW pinv⟩, []) :=
  expandVars_comp_of (expandVars_tensor_of hpinv (expandVars_identity_empty Cat ws Xe))
    (expandVars_tensor_of (expandVars_idPort_word Cat ws Xe hpw) (expandVars_identity_colour Cat ws Xe s c))
    (by simp)

/-- **The expansion of the colour passing a port of a string from its right** (`crossLeft` of one port): the table
entry of the crossing beside the empty identity, then the identities of the colour and the string. -/
theorem expandVars_crossLeft_word (s c : Bool) {p : ℕ × Bool} (hp : p.1 < Cat.n1 ws) {Z : Word}
    (hpw : portWordAt (Cat.plusProgram ws) p = Z)
    {E : OExpr P.R.signature ((Z ++ [Cat.colourLetter s c]).map Xe.letterOf)
      ((Cat.colourLetter s c :: Z).map Xe.letterOf)}
    (hE : Xe.table Cat.crossLabel (Z ++ [Cat.colourLetter s c]) (Cat.colourLetter s c :: Z) = some E) :
    CExpr.expandVars Xe (Cat.plusProgram ws) (Cat.crossLeft ws s c [p]) =
      some (⟨_, _, crossLeftXW (Y := Z.map Xe.letterOf) (c := Xe.letterOf (Cat.colourLetter s c))
        (c₁ := Xe.letterOf (Cat.colourLetter s c)) (castTarget (by simp) (castSource (List.map_append ..) E))⟩, []) :=
  (expandVars_comp_of (expandVars_tensor_of (expandVars_identity_empty Cat ws Xe)
      (expandVars_crossProgram_word Cat ws Xe s c hp hpw hE))
    (expandVars_tensor_of (expandVars_identity_colour Cat ws Xe s c) (expandVars_idPort_word Cat ws Xe hpw))
    (by simp)).trans (congrArg (fun x => some (x, ([] : List ℕ))) (sigma_crossLeftXW_of _ _ _ _))

/-- **The expansion of the dual colour passing a port of a string from its left** (`crossDualExpr` of one port): the
read cup of the colour, the colour passing the string from its right, the read cap of the colour. -/
theorem expandVars_crossDualExpr_word (s : Bool) {p : ℕ × Bool} {Z : Word}
    (hpw : portWordAt (Cat.plusProgram ws) p = Z)
    {cA : OExpr P.R.signature []
      (([Cat.colourLetter s false] ++ WordNode.dualWord [Cat.colourLetter s false]).map Xe.letterOf)}
    (hcA : Xe.cup [Cat.colourLetter s false] = some cA)
    {Lx : OExpr P.R.signature ([] ++ (Z.map Xe.letterOf ++ [Xe.letterOf (Cat.colourLetter s false)]))
      ([Xe.letterOf (Cat.colourLetter s false)] ++ Z.map Xe.letterOf)}
    (hL : CExpr.expandVars Xe (Cat.plusProgram ws) (Cat.crossLeft ws s false [p]) = some (⟨_, _, Lx⟩, []))
    {kA : OExpr P.R.signature
      ((WordNode.dualWord [Cat.colourLetter s false] ++ [Cat.colourLetter s false]).map Xe.letterOf) []}
    (hkA : Xe.cap [Cat.colourLetter s false] = some kA) :
    CExpr.expandVars Xe (Cat.plusProgram ws) (crossDualExpr Cat ws s [p]) =
      some (⟨_, _, crossDualXW (c'₀ := Xe.letterOf (Cat.colourLetter s true))
        (c'₁ := Xe.letterOf (Cat.colourLetter s true)) cA Lx kA⟩, []) := by
  have iP := expandVars_idPort_word Cat ws Xe hpw
  have iD := expandVars_identity_colour Cat ws Xe s true
  have hwA := portWordAt_colourPort Cat ws s false
  exact expandVars_comp_of (expandVars_tensor_of iD (expandVars_tensor_of iP
      (expandVars_cup_one Cat ws Xe hwA hcA)))
    (expandVars_comp_of (expandVars_tensor_of iD (expandVars_tensor_of hL iD))
      (expandVars_tensor_of (expandVars_cap_one Cat ws Xe hwA hkA) (expandVars_tensor_of iP iD)) (by simp))
    (by simp)

/-- **The expansion of the crossings of a string crossing the branch** (`chiTerm` of one port): the loop passes the
string beside the dual colour and the branch, then the branch beside the dual colour and the loop, then the dual
colour beside the branch and the loop. -/
theorem expandVars_chiTerm_word (s : Bool) {p : ℕ × Bool} {Z : Word}
    {XR : OExpr P.R.signature (([] ++ ([Xe.letterOf (Cat.colourLetter s false)] ++ Z.map Xe.letterOf)) ++ [])
      (Z.map Xe.letterOf ++ [Xe.letterOf (Cat.colourLetter s false)])}
    (hXR : CExpr.expandVars Xe (Cat.plusProgram ws) (Cat.crossRight ws s false [p]) = some (⟨_, _, XR⟩, []))
    {XD : OExpr P.R.signature ([Xe.letterOf (Cat.colourLetter s true)] ++ (Z.map Xe.letterOf ++ []))
      ([] ++ (Z.map Xe.letterOf ++ [Xe.letterOf (Cat.colourLetter s true)]))}
    (hXD : CExpr.expandVars Xe (Cat.plusProgram ws) (crossDualExpr Cat ws s [p]) = some (⟨_, _, XD⟩, [])) :
    CExpr.expandVars Xe (Cat.plusProgram ws) (flatten Cat ws (chiTerm Cat ws s [p])) =
      some (⟨_, _, chiGXW XR XD (by simp) (by simp)⟩, []) := by
  have iD := expandVars_identity_colour Cat ws Xe s true
  have iA := expandVars_identity_colour Cat ws Xe s false
  exact expandVars_comp_of (expandVars_tensor_of (expandVars_tensor_of iD iA) hXR)
    (expandVars_comp_of (expandVars_tensor_of iD (expandVars_tensor_of hXR iA))
      (expandVars_tensor_of hXD (expandVars_tensor_of iA iA)) (by simp)) (by simp)

/-- **The expansion of the crossings of the colour wires of a side with a port of a string** (`sideChi` of a side
that is a map `β`): the colour passes the string beside the dual colour, then the dual colour beside the colour. -/
theorem expandVars_sideChi_some_word (q : ℕ × Bool) (sp : RotSide P) {Z : Word}
    {XR : OExpr P.R.signature (([] ++ ([Xe.letterOf (Cat.colourLetter sp.side false)] ++ Z.map Xe.letterOf)) ++ [])
      (Z.map Xe.letterOf ++ [Xe.letterOf (Cat.colourLetter sp.side false)])}
    (hXR : CExpr.expandVars Xe (Cat.plusProgram ws) (Cat.crossRight ws sp.side false [q]) = some (⟨_, _, XR⟩, []))
    {XD : OExpr P.R.signature ([Xe.letterOf (Cat.colourLetter sp.side true)] ++ (Z.map Xe.letterOf ++ []))
      ([] ++ (Z.map Xe.letterOf ++ [Xe.letterOf (Cat.colourLetter sp.side true)]))}
    (hXD : CExpr.expandVars Xe (Cat.plusProgram ws) (crossDualExpr Cat ws sp.side [q]) = some (⟨_, _, XD⟩, [])) :
    CExpr.expandVars Xe (Cat.plusProgram ws) (flatten Cat ws (sideChi Cat ws q (some sp))) =
      some (⟨_, _, sideChiGXW XR XD (by simp)⟩, []) :=
  expandVars_comp_of (expandVars_tensor_of (expandVars_identity_colour Cat ws Xe sp.side true) hXR)
    (expandVars_tensor_of hXD (expandVars_identity_colour Cat ws Xe sp.side false)) (by simp)

end Expand

end SymPlGH.Paper.Section14Record
