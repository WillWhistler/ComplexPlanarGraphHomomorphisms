module

public import SymPlGH.Evaluation.Odd.Record.Wire.WireVacua
public import SymPlGH.Evaluation.Odd.Record.Copy.CopyCutPositions

/-!
# The host of the cell at the positions of an orbit of slot pairs

Lemmas 13.27, 15.16 and 15.17.

A host at the base pair of a slot orbit, with its passages through the letters, the copies of its centre labelled by an
action of the slot permutations, their supports and incidences, gives the host of the cell at every position
(`WireCell.ofOrbit`): at a position the maps are the slot twists of those at the base by the permutation carrying the
base to the position, the block cuts are the copy cuts (`SlotOrbit.cutAt`) and the supports are moved by the slot
action (`SlotOrbit.suppAt`). The covariance of the block cuts and the supports needs only that the stabiliser of the
base fixes the product and moves the copies and their supports with their labels; the bimodule laws and the laws of the
supports are carried by the twists.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix
open PlanarCounting.Statement (ExactFieldPresentation)

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} (laws : R.Laws)

/-- **The host of the cell at the positions of a slot orbit** (Lemmas 13.27, 15.16 and 15.17): at a
position, the twists of the projection, product, unit and passages at the base, the copy cuts of the labelled copies
of the centre and their supports moved by the slot action, with the incidences of the base. -/
def WireCell.ofOrbit (O : SlotOrbit R) {ι : Type} (A : LabelAction R ι) {h : List (Fin R.letters)}
    (e₀ : R.OMap h h) (mul₀ : R.OMap (h ++ h) h) (unit₀ : R.OMap [] h)
    (pass₀ : ∀ c : Fin R.letters, R.OMap (h ++ [c]) ([c] ++ h)) (X₀ : R.OMap (h ++ h) (h ++ h))
    (c₀ : ι → R.OMap [] h) (s₀ : ι → R.Reg → L.K) (Inc : Type) (z : Inc → R.Reg → L.K) (dB : ℕ) (root : L.K)
    (slotInc : R.Perms → Inc → Inc) (slotGroup : Subgroup R.Perms)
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
    (inc_surj : ∀ g ∈ slotGroup, ∀ d' : Inc, ∃ d, slotInc g d = d') : WireCell laws where
  V := O.V
  host := h
  e := O.mapAt laws e₀
  mul := O.mapAt laws mul₀
  unit := O.mapAt laws unit₀
  pass v c := O.mapAt laws (pass₀ c) v
  ι := ι
  Q := O.cutAt laws A mul₀ c₀
  s := O.suppAt A s₀
  Inc := Inc
  z := z
  dB := dB
  root := root
  slotV := O.act
  slotι := A.act
  slotInc := slotInc
  slotGroup := slotGroup
  obimod_e v := obimod_otwist laws _ he
  obimod_mul v := obimod_otwist laws _ hm
  obimod_unit v := obimod_otwist laws _ hu
  obimod_pass v c := obimod_otwist laws _ (hp c)
  obimod_Q v i := obimod_copyCutO (obimod_otwist laws _ hm) (obimod_otwist laws _ (hcd _).obimod_c)
  z_central := z_central
  z_star := z_star
  z_idem := z_idem
  z_letter := z_letter
  s_central v i := (O.copyCutData_at A hcd he hm hu hX v i).s_central
  s_star v i := (O.copyCutData_at A hcd he hm hu hX v i).s_star
  s_idem v i := (O.copyCutData_at A hcd he hm hu hX v i).s_idem
  s_letter v i := (O.copyCutData_at A hcd he hm hu hX v i).s_letter
  Q_s v i := by
    show ocut R (O.suppAt A s₀ v i) (copyCutO laws (O.mapAt laws mul₀ v) (O.copyAt laws A c₀ v i)) =
      copyCutO laws (O.mapAt laws mul₀ v) (O.copyAt laws A c₀ v i)
    unfold SlotOrbit.suppAt SlotOrbit.mapAt SlotOrbit.copyAt
    rw [← otwist_copyCutO _ hm.1, ← otwist_ocut laws _ (hcd _).s_central, hQs]
  root_spec := root_spec
  slot_Q g _ v i := O.otwist_cutAt A hm hstabm hstabc g v i
  slot_s g _ v i := O.slotAction_suppAt A laws hstabs g v i
  slot_z := slot_z
  slot_surj g hg v' i' j' d' := by
    obtain ⟨v, i, j, hv, hi, hj⟩ := O.act_surj A g v' i' j'
    obtain ⟨d, hd⟩ := inc_surj g hg d'
    exact ⟨v, i, j, d, hv, hi, hj, hd⟩

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
