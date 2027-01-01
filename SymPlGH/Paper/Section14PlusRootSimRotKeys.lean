module

public import SymPlGH.Paper.Section14PlusRotTextLeaves
public import SymPlGH.Paper.Section14PlusTextDiscKeysCount

/-!
# The keys of the maps of rotated forms in the expansion count their variables (proof of Lemma 14.36)

At a map of a rotated form the expansion (`PlusCatalogue.nodePlus`) has as many variables as the keys `rotTextKeys`
whenever the earlier nodes have as many variables as their keys (`rotTextKeys_count`): each side is the given
expression, the readers of a transport keyed by `transFKeys`, or has no variables (`side_leaves_cases`), and the cups,
caps and identities around them have none.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Composite SymPlGH.Evaluation.Odd.Record

attribute [local instance] Classical.propDecidable

variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram) (K : RecordKit)
  (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature) (legs : ℕ → Option (List Item × List Item))

theorem length_leaves_sideE (i : ℕ) (s : Bool) (D : List (ℕ × Bool)) (ok : Bool) (wires tgtWires : List Item)
    (x : CExpr P.R.signature) (xk : List PlusVarKey) (hx : (plusVarLeaves x).length = xk.length) :
    (plusVarLeaves (Cat.sideE ws D ok wires tgtWires x)).length = (sideKeys Cat ws i s D ok wires tgtWires xk).length := by
  rcases side_leaves_cases Cat ws i s D ok wires tgtWires x xk with ⟨h1, h2⟩ | ⟨D', M, -, h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1, h2]; exact hx
  · rw [h1, h2, length_transReads, length_transFKeys]
  · rw [h1, h2]; rfl

set_option maxHeartbeats 1000000 in
/-- **The maps of rotated forms in the expansion have as many variables as `rotTextKeys`.** -/
theorem rotTextKeys_count : RotTextKeysOK Cat ws leg K (rotTextKeys Cat ws legs) legs := by
  intro env envK henv i tR tL j k x hx
  simp only [PlusCatalogue.nodePlus, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hx
  obtain ⟨xR, hxR, xL, hxL, xJ, hxJ, lR, hlR, lL, hlL, lJ, hlJ, cJ, hcJ, cR, hcR, cL, hcL, cLt, hcLt, cRt, hcRt,
    rfl⟩ := hx
  unfold rotTextKeys
  rw [hlR, hlL, hlJ]
  simp only [hcJ, hcR, hcL, hcLt, hcRt]
  have kR := length_leaves_sideE Cat ws i true (dualPorts (Cat.ports ws cJ.1)) (cJ.1.all (itemIsNode ws)) cR.1 cRt.2
    xR (envK tR) (by rw [length_plusVarLeaves]; exact henv tR xR hxR)
  have kL := length_leaves_sideE Cat ws i false (dualPorts (Cat.ports ws cJ.1)) (cJ.1.all (itemIsNode ws)) cL.1 cLt.2
    xL (envK tL) (by rw [length_plusVarLeaves]; exact henv tL xL hxL)
  have kJ := henv j xJ hxJ
  rw [← length_plusVarLeaves]
  simp only [plusVarLeaves, leaves_idPorts, leaves_cupPorts, leaves_capPorts, List.nil_append, List.append_nil,
    List.length_append] at kR kL ⊢
  rw [← length_plusVarLeaves] at kJ
  omega

end SymPlGH.Paper.Section14Record
