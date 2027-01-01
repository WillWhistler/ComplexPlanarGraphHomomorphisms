module

public import SymPlGH.Even.Direct.MapAddrFlow

/-!
# Ports moved to a second word program keep the strands and the anchoring

See Section 14 (every strand has a start).

An expression whose ports are moved to ports of a second word program carrying the same words
(`CExpr.PortsMoved`) reads the same words at its word nodes, so it carries the same positions (`flowC_mapAddr`), its
labels read every strand at its carried position exactly when those of the expression do
(`strandCompatibleC_mapAddr`), it has the same internal turn slots (`internalIdx_mapAddr`), and its turn slots are
anchored exactly when those of the expression are (`anchoredC_mapAddr`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

section Moved

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {d : ℕ} (code : R.Perms ↪ Fin d)
  (X : CompressedExpansion R.signature)
  (letterCup : ∀ a : Letter, OExpr R.signature [] [X.letterOf a, X.letterOf (dualLetter a)])
  (couponOut : Fin R.signature.coupons → R.Perms → SelWord R → SelWord R)
  (carries : Fin R.signature.coupons → Bool) (isStrip : ℕ → Bool)
  {ws ws' : WordProgram} (f : ℕ × Bool → ℕ × Bool)

/-- Reading a leg commutes with moving both expressions by the same address map. -/
theorem occReadLeg_mapAddr (g h : CExpr R.signature) :
    occReadLeg carries (g.mapAddr f) (h.mapAddr f) = occReadLeg carries g h := by
  cases g <;> cases h <;> try rfl
  all_goals (rename_i g1 g2; cases g1 <;> cases g2 <;> rfl)

/-- **Moving the ports to ports carrying the same words keeps the internal turn slots.** -/
theorem internalIdx_mapAddr (intl : ℕ → Word → Word → List ℕ) : ∀ c : CExpr R.signature, c.PortsMoved ws ws' f →
    internalIdx X ws' letterCup intl (c.mapAddr f) = internalIdx X ws letterCup intl c
  | .occ _, _ => rfl
  | .read _, _ => rfl
  | .table _ _ _, hc => by simp only [CExpr.mapAddr, internalIdx, hc.1, hc.2]
  | .identity _, _ => rfl
  | .cup _, _ => rfl
  | .cap _, _ => rfl
  | .select _, _ => rfl
  | .comp g h, hc => by
      simp only [CExpr.mapAddr, internalIdx, internalIdx_mapAddr intl g hc.1, internalIdx_mapAddr intl h hc.2,
        nTurns_mapAddr X letterCup g hc.1]
  | .tensor g h, hc => by
      simp only [CExpr.mapAddr, internalIdx, internalIdx_mapAddr intl g hc.1, internalIdx_mapAddr intl h hc.2,
        nTurns_mapAddr X letterCup g hc.1]

/-- An expression with moved addresses reads the same range as the original. -/
theorem readsRange_mapAddr (c : CExpr R.signature) (y : List (Fin d)) :
    ReadsRange (c.mapAddr f) y ↔ ReadsRange c y := by
  simp only [ReadsRange, nVars, varKinds_mapAddr]

end Moved

end SymPlGH.Record.Direct
