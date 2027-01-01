module

public import SymPlGH.Evaluation.Odd.Record.Wire.WireCellOrbitLaws
public import SymPlGH.Evaluation.Odd.Record.VacuaCrossOfLetters
public import SymPlGH.Evaluation.Odd.Record.Wire.Notation

/-!
# The range laws of the host of the cell at the positions of an orbit of slot pairs

Lemmas 13.27, 15.16 and 15.17.

At every position of a slot orbit the projection of the host of the cell is a self-adjoint idempotent below which lie
its product, its unit and its block cuts, the block cuts self-adjoint (`ofOrbit_rangeSupp`): the laws of a host of
opened maps at the base are carried by the slot twists, and the block cuts are the copy cuts at the position. No law
of the crossings is used.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix
open PlanarCounting.Statement (ExactFieldPresentation)

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} {h : List (Fin R.letters)}

variable (laws : R.Laws) (O : SlotOrbit R) {ι : Type} (A : LabelAction R ι)
  {e₀ : R.OMap h h} {mul₀ : R.OMap (h ++ h) h} {unit₀ : R.OMap [] h}
  {pass₀ : ∀ c : Fin R.letters, R.OMap (h ++ [c]) ([c] ++ h)}
  {c₀ : ι → R.OMap [] h} {s₀ : ι → R.Reg → L.K} {Inc : Type} {z : Inc → R.Reg → L.K} {dB : ℕ} {root : L.K}
  {slotInc : R.Perms → Inc → Inc} {slotGroup : Subgroup R.Perms}
  (he : R.OBimod laws e₀) (hm : R.OBimod laws mul₀) (hu : R.OBimod laws unit₀)
  (hp : ∀ c, R.OBimod laws (pass₀ c)) (hX : R.OBimod laws (vcrossOf laws e₀ e₀ pass₀))
  (hcd : ∀ i, CopyCutData laws e₀ mul₀ unit₀ (vcrossOf laws e₀ e₀ pass₀) dB (c₀ i) (s₀ i))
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

open scoped Notation.Cw_X₀

/-- **The range laws of the host of the cell at every position** (Lemmas 13.27, 15.16 and 15.17). -/
theorem ofOrbit_rangeSupp (hH : OpenedHostLaws laws e₀ mul₀ unit₀) (v : O.V) : (Cw).vacua.RangeSupp v := by
  have HL := ofOrbit_hostLaws laws O A he hm hu hp hX hcd hQs z_central z_star z_idem z_letter root_spec hstabm
    hstabc hstabs slot_z inc_surj hH v
  have hd := O.copyCutData_at A hcd he hm hu hX v
  have hmv := HL.obimod_mul
  have hee := wordRd_idem_of_omap laws HL.obimod_e HL.e_idem
  have hea := wordRd_adj_of_omap laws HL.obimod_e HL.e_adj
  have hms := wordRd_mul_supp_of_omap laws HL.obimod_e hmv HL.e_mul HL.mul_ee
  have hum := wordRd_unit_mul_of_omap laws HL.obimod_e hmv HL.obimod_unit HL.e_idem HL.mul_ee HL.unit_mul
  have hfrob := wordRd_frobenius_of_omap laws HL.obimod_e hmv HL.e_idem HL.e_adj HL.mul_ee HL.frobenius
  exact ⟨hee, hea, hms, wordRd_unit_supp_of_omap laws HL.obimod_e HL.obimod_unit HL.e_unit,
    fun i => (hd i).Q_supp hmv hee hms, fun i => (hd i).Q_adj hmv HL.obimod_unit hee hea hms hum hfrob⟩

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
