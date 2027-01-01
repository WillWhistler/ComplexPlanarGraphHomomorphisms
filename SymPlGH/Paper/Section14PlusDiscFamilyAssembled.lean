module

public import SymPlGH.Paper.Section14PlusDiscFamilyPlace
public import SymPlGH.Paper.Section14PlusDiscFamilyRotMap

/-!
# The symbolic parts of every node (Lemma 14.36)

The symbolic step (`sNodeParts`) gives the symbolic parts of every kind of node, and it spells the parts of the nodes
at every node (`sNodeParts_spells`); so the symbolic disc of every node of the expressions of a record spells its
disc (`sDiscAt_nodeParts_rel`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section14Record

open SymPlGH SymPlGH.Complexity SymPlGH.Paper.Section14Composite SymPlGH.Record.Direct SymPlGH.NativeOwner

variable {P : PlusData} (Cat : PlusCatalogue P) (K : RecordKit)

/-- **The symbolic parts of one node**, given the symbolic parts of the earlier nodes. -/
def sNodeParts (ws : WordProgram) (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature)
    (legs : ℕ → Option (List Item × List Item)) (G : List ℕ) (senv : ℕ → SNodeParts P) (i : ℕ) :
    ENode → SNodeParts P
  | .fixed t s g => sFixedParts Cat ws leg i t s g
  | .fixedMap t s g => sFixedParts Cat ws leg i t s g
  | .cup p => sCupParts Cat ws p
  | .ident p => sIdentParts Cat ws p
  | .juxt a b => sJuxtParts senv a b
  | .mtensor a b => sTensorParts senv a b
  | .placeCup p a n => sPlaceCupParts Cat ws legs G senv p a n
  | .rotate a k => sRotateParts Cat ws legs senv a k
  | .close a n p => sCloseParts Cat ws legs senv a n p
  | .apply m a => sCompParts (senv a) (senv m)
  | .mcomp a b => sRegroupParts Cat ws (senv a) (senv b) ((legs b).map Prod.snd)
  | .scalar _ a => senv a
  | .bend a n => sBendParts Cat ws legs senv a n
  | .detached t w => sDetachedParts Cat K ws leg legs G senv i t w
  | .rotMap tR tL j k => sRotMapParts Cat K ws leg legs G senv i tR tL j k
  | .transport _ _ _ => sNone

variable {Cat K}

/-- **The symbolic step spells the parts of every node.** -/
theorem sNodeParts_spells (ws : WordProgram) (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature)
    (legs : ℕ → Option (List Item × List Item)) (G : List ℕ) :
    StepSpells Cat ws leg K legs G (fun _ => True) (sNodeParts Cat K ws leg legs G) := by
  intro senv env i e _ henv
  cases e with
  | fixed t s g => exact sFixedParts_rel i t s g
  | fixedMap t s g => exact sFixedMapParts_rel i t s g
  | cup p => exact sCupParts_rel i p
  | ident p => exact sIdentParts_rel i p
  | juxt a b => exact sJuxtParts_rel henv i a b
  | mtensor a b => exact sTensorParts_rel henv i a b
  | placeCup p a n => exact sPlaceCupParts_rel henv i p a n
  | rotate a k => exact sRotateParts_rel henv i a k
  | close a n p => exact sCloseParts_rel henv i a n p
  | apply m a => exact sApplyParts_rel henv i m a
  | mcomp a b => exact sMcompParts_rel henv i a b
  | scalar c a => exact sScalarParts_rel henv i c a
  | bend a n => exact sBendParts_rel henv i a n
  | detached t w => exact sDetachedParts_rel leg K legs G senv env i t w
  | rotMap tR tL j k => exact sRotMapParts_rel leg K legs G senv env henv i tR tL j k
  | transport _ _ _ => exact ⟨trivial, trivial, trivial⟩

/-- **The symbolic disc of every node of a record spells its disc.** -/
theorem sDiscAt_nodeParts_rel (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature) (r : Record) (i : ℕ) :
    SOptRel (DRel Cat r.program)
      (sDiscAt (sNodeParts Cat K r.program leg (r.exprLegs K) (Record.gapPlan Cat K r)) r i)
      (Record.discAt Cat leg K r i) :=
  sDiscAt_rel r (sNodeParts_spells r.program leg (r.exprLegs K) (Record.gapPlan Cat K r)) (fun _ _ => trivial) i

end SymPlGH.Paper.Section14Record
