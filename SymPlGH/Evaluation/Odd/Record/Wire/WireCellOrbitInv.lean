module

public import SymPlGH.Evaluation.Odd.Record.Wire.WireCellOrbit
public import SymPlGH.Evaluation.Odd.Record.Whole.WholeLiftVacuaSlots
public import SymPlGH.Evaluation.Odd.Record.Slot.SlotReadings
public import SymPlGH.Evaluation.Odd.Record.Wire.Notation

/-!
# The involutivity of the crossings of the host of the cell at the positions of a slot orbit (Lemma 15.16)

Lemmas 13.27, 15.16 and 15.17.

At the positions of a slot orbit the maps of the host are the slot twists of those at the base, so the crossing of
the vacua at two positions is the twist by the first of the crossing at the base with the twist of the base by the
quotient of the two shifts (`ofOrbit_vcross`). The involutivity of the crossings at all pairs of positions is the
involutivity at the base for every slot twist of the second factor (`ofOrbit_hinv_of_base`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix
open PlanarCounting.Statement (ExactFieldPresentation)

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L}

variable (laws : R.Laws) (O : SlotOrbit R) {ι : Type} (A : LabelAction R ι) {h : List (Fin R.letters)}
  {e₀ : R.OMap h h} {mul₀ : R.OMap (h ++ h) h} {unit₀ : R.OMap [] h}
  {pass₀ : ∀ c : Fin R.letters, R.OMap (h ++ [c]) ([c] ++ h)} {X₀ : R.OMap (h ++ h) (h ++ h)}
  {c₀ : ι → R.OMap [] h} {s₀ : ι → R.Reg → L.K} {Inc : Type} {z : Inc → R.Reg → L.K} {dB : ℕ} {root : L.K}
  {slotInc : R.Perms → Inc → Inc} {slotGroup : Subgroup R.Perms}
  (he : R.OBimod laws e₀) (hm : R.OBimod laws mul₀) (hu : R.OBimod laws unit₀)
  (hp : ∀ c, R.OBimod laws (pass₀ c)) (hX : R.OBimod laws X₀)
  (hcd : ∀ i, CopyCutData laws e₀ mul₀ unit₀ X₀ dB (c₀ i) (s₀ i))
  (hQs : ∀ i, ocut R (s₀ i) (copyCutO laws mul₀ (c₀ i)) = copyCutO laws mul₀ (c₀ i))
  (z_central : ∀ d, R.IsCentral (z d)) (z_star : ∀ d, R.star (z d) = z d)
  (z_idem : ∀ d, R.prod (z d) (z d) = z d)
  (z_letter : ∀ d c, ocut R (z d) (oid laws [c]) = rcut laws (z d) (oid laws [c]))
  (root_spec : L.complexEmbedding root = ((Real.sqrt (dB : ℝ) : ℝ) : ℂ))
  (hstabm : ∀ k, O.act k O.base = O.base → otwist laws k mul₀ = mul₀)
  (hstabc : ∀ k, O.act k O.base = O.base → ∀ j, otwist laws k (c₀ j) = c₀ (A.act k j))
  (hstabs : ∀ k, O.act k O.base = O.base → ∀ j, R.slotAction k *ᵥ s₀ j = s₀ (A.act k j))
  (slot_z : ∀ g ∈ slotGroup, ∀ d, R.slotAction g *ᵥ z d = z (slotInc g d))
  (inc_surj : ∀ g ∈ slotGroup, ∀ d' : Inc, ∃ d, slotInc g d = d')

open scoped Notation.Cw

/-- **The crossing of the vacua at two positions** is the slot twist by the shift of the first of the crossing at the
base with the base projection twisted by the quotient of the shifts. -/
theorem ofOrbit_vcross (v w : O.V) :
    (Cw).vacua.vcross v w = otwist laws (O.shift v)
      (vcrossOf laws e₀ (otwist laws ((O.shift v)⁻¹ * O.shift w) e₀) pass₀) := by
  rw [otwist_vcrossOf laws (O.shift v) _ pass₀ he.1, ← otwist_mul, mul_inv_cancel_left]
  rfl

/-- **The involutivity of the crossings at all pairs of positions from the base** (Lemma 15.16): the crossing at the
base with every slot twist of the base projection, followed by the twist of the reverse crossing, is the projection
beside the twisted projection. -/
theorem ofOrbit_hinv_of_base
    (hbase : ∀ k, ocomp laws (otwist laws k (vcrossOf laws e₀ (otwist laws k⁻¹ e₀) pass₀))
      (vcrossOf laws e₀ (otwist laws k e₀) pass₀) = otensor laws e₀ (otwist laws k e₀)) (v w : O.V) :
    (Cw).vacua.rX v w ≫ (Cw).vacua.rX w v = (Cw).vacua.rE v ⊗ₘ (Cw).vacua.rE w := by
  have hk : (O.shift w)⁻¹ * O.shift v = ((O.shift v)⁻¹ * O.shift w)⁻¹ := by group
  have hZ : ∀ k, R.OBimod laws (vcrossOf laws e₀ (otwist laws k e₀) pass₀) := fun k =>
    obimod_ocomp (obimod_otensor (obimod_otwist laws k he) he)
      (obimod_ocomp (obimod_letterCable laws he hp _) (obimod_otensor he (obimod_otwist laws k he)))
  have e2 : (Cw).vacua.vcross w v = otwist laws (O.shift v) (otwist laws ((O.shift v)⁻¹ * O.shift w)
      (vcrossOf laws e₀ (otwist laws ((O.shift v)⁻¹ * O.shift w)⁻¹ e₀) pass₀)) := by
    rw [ofOrbit_vcross, hk, ← otwist_mul, mul_inv_cancel_left]
  show RecordDatum.wordRd laws ((Cw).vacua.vcross v w) ≫ RecordDatum.wordRd laws ((Cw).vacua.vcross w v) =
    RecordDatum.wordRd laws ((Cw).vacua.e v) ⊗ₘ RecordDatum.wordRd laws ((Cw).vacua.e w)
  rw [← wordRd_ocomp laws ((Cw).vacua.obimod_vcross v w) ((Cw).vacua.obimod_vcross w v), e2, ofOrbit_vcross]
  refine (congrArg (wordRd laws) (otwist_ocomp laws (O.shift v) (obimod_otwist laws _ (hZ _)).1 _).symm).trans ?_
  refine (congrArg (fun f => wordRd laws (otwist laws (O.shift v) f)) (hbase _)).trans ?_
  refine (congrArg (wordRd laws) (otwist_otensor laws _ _ _)).trans ?_
  refine (congrArg (fun f => wordRd laws (otensor laws (otwist laws (O.shift v) e₀) f))
    ((otwist_mul laws _ _ _).symm.trans (congrArg (fun g => otwist laws g e₀) (mul_inv_cancel_left _ _)))).trans ?_
  exact wordRd_otensor laws ((Cw).vacua.obimod_e v) ((Cw).vacua.obimod_e w)

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
