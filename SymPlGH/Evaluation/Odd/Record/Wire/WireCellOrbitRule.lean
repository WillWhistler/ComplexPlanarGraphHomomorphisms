module

public import SymPlGH.Evaluation.Odd.Record.Wire.WireCellRule
public import SymPlGH.Evaluation.Odd.Record.Wire.WireCellOrbit
public import SymPlGH.Evaluation.Odd.Record.Whole.WholeLiftVacuaSlots
public import SymPlGH.Evaluation.Odd.Record.Slot.SlotOrbitSum
public import SymPlGH.Evaluation.Odd.Record.Slot.SlotReadings
public import SymPlGH.Evaluation.Odd.Record.Slot.SlotTwistCorners

/-!
# The projection rule at the positions of a slot orbit from the rule at the base (Section 15)

Lemma 13.27 (the slot permutations act on the positions of the cell), Lemma 15.16 (the projection
rule for the passages of the vacua).

When the projection and the passages of the vacua of a cell are the slot twists of a projection and passages at the
base, and the class of maps is closed under the slot twists, the projection rule at every position follows from the
rule for the cable at the base (`WireCell.projRuleOn_of_twists`): the cable at a position is the twist of the cable at
the base (`otwist_letterCable`), and a map at a position is the twist of its twist back to the base. At the host of
the cell at the positions of a slot orbit (`WireCell.ofOrbit`) the twists are those carrying the base to the
positions (`WireCell.ofOrbit_projRuleOn`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix
open PlanarCounting.Statement (ExactFieldPresentation)

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

/-- **The rule for the cable at the base, carried to a twist**: when the cable of a projection and passages is
natural for the idempotent multiples of the maps of a class closed under a slot twist, the cable of the twisted
projection and passages is natural for them as well. -/
theorem letterCable_natural_otwist {h : List (Fin R.letters)} {e₀ : R.OMap h h}
    (he₀ : R.LeftLinear e₀) (pass₀ : ∀ c : Fin R.letters, R.OMap (h ++ [c]) ([c] ++ h)) (g : R.Perms)
    {u : List (Fin R.letters)} (J : R.OMap u u) (hb : R.OBimod laws J) (c : L.K) (hc : c ≠ 0)
    (idem : ocomp laws (c⁻¹ • J) (c⁻¹ • J) = c⁻¹ • J)
    (hbase : ∀ J' : R.OMap u u, R.OBimod laws J' → ocomp laws (c⁻¹ • J') (c⁻¹ • J') = c⁻¹ • J' →
      J = otwist laws g J' →
      ocomp laws (letterCable laws e₀ pass₀ u) (otensor laws (oid laws h) J') =
        ocomp laws (otensor laws J' (oid laws h)) (letterCable laws e₀ pass₀ u)) :
    ocomp laws (letterCable laws (otwist laws g e₀) (fun d => otwist laws g (pass₀ d)) u)
        (otensor laws (oid laws h) J) =
      ocomp laws (otensor laws J (oid laws h))
        (letterCable laws (otwist laws g e₀) (fun d => otwist laws g (pass₀ d)) u) := by
  have _ := hc
  have hb' : R.OBimod laws (otwist laws g⁻¹ J) := obimod_otwist laws g⁻¹ hb
  have hJ : otwist laws g (otwist laws g⁻¹ J) = J := otwist_otwist_inv laws g hb.1
  have hcJ := obimod_smul c⁻¹ hb
  have idem' : ocomp laws (c⁻¹ • otwist laws g⁻¹ J) (c⁻¹ • otwist laws g⁻¹ J) = c⁻¹ • otwist laws g⁻¹ J := by
    rw [← otwist_smul, ← otwist_ocomp laws g⁻¹ hcJ.1, idem]
  have key := congrArg (otwist laws g) (hbase _ hb' idem' hJ.symm)
  rw [otwist_ocomp laws g (leftLinear_letterCable laws he₀ pass₀ u), otwist_otensor, otwist_oid, hJ,
    otwist_ocomp laws g (leftLinear_otensor laws _ _), otwist_otensor, otwist_oid, hJ,
    otwist_letterCable] at key
  exact key

/-- **The projection rule at every position from the rule at the base** (Section 15): when the projection
and the passages of the vacua of a cell are the slot twists of a projection and passages at the base and the class of
maps is closed under the slot twists, the projection rule on the words of a class of letters follows from the
naturality of the cable at the base for the idempotent multiples of the maps of the class. -/
theorem WireCell.projRuleOn_of_twists (C : WireCell laws) {A : Fin R.letters → Prop}
    {Act : ∀ {u : List (Fin R.letters)}, R.OMap u u → Prop} {e₀ : R.OMap C.host C.host} (he₀ : R.LeftLinear e₀)
    (pass₀ : ∀ c : Fin R.letters, R.OMap (C.host ++ [c]) ([c] ++ C.host)) (k : C.V → R.Perms)
    (he : ∀ v, C.e v = otwist laws (k v) e₀) (hp : ∀ v c, C.pass v c = otwist laws (k v) (pass₀ c))
    (hAct : ∀ (g : R.Perms) {u : List (Fin R.letters)} (J : R.OMap u u), Act J → Act (otwist laws g J))
    (hbase : ∀ u : List (Fin R.letters), (∀ c ∈ u, A c) → ∀ J : R.OMap u u, Act J → R.OBimod laws J →
      ∀ c : L.K, c ≠ 0 → ocomp laws (c⁻¹ • J) (c⁻¹ • J) = c⁻¹ • J →
        ocomp laws (letterCable laws e₀ pass₀ u) (otensor laws (oid laws C.host) J) =
          ocomp laws (otensor laws J (oid laws C.host)) (letterCable laws e₀ pass₀ u)) :
    C.vacua.ProjRuleOn A Act := by
  intro v u hu J hJ hb c hc idem
  have hcable : C.vacua.vcable v u =
      letterCable laws (otwist laws (k v) e₀) (fun d => otwist laws (k v) (pass₀ d)) u := by
    change letterCable laws (C.e v) (C.pass v) u = _
    rw [he v]
    exact congrArg (fun p => letterCable laws (otwist laws (k v) e₀) p u) (funext fun d => hp v d)
  change ocomp laws (C.vacua.vcable v u) (otensor laws (oid laws C.host) J) =
    ocomp laws (otensor laws J (oid laws C.host)) (C.vacua.vcable v u)
  rw [hcable]
  refine letterCable_natural_otwist he₀ pass₀ (k v) J hb c hc idem fun J' hb' idem' hJ' => ?_
  have hAct' : Act J' := by
    have h1 := hAct (k v)⁻¹ J hJ
    rwa [hJ', otwist_inv_otwist laws (k v) hb'.1] at h1
  exact hbase u hu J' hAct' hb' c hc idem'

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
