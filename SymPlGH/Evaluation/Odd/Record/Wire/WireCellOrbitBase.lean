module

public import SymPlGH.Evaluation.Odd.Record.Wire.WireCellOrbitInv
public import SymPlGH.Evaluation.Odd.Record.Wire.WireCellOrbitCross
public import SymPlGH.Evaluation.Odd.Record.VacuaCableFused
public import SymPlGH.Evaluation.Odd.Record.Wire.Notation

/-!
# The crossing laws of the host of the cell from the base, with the letters read on the wire (Lemma 15.16)

Lemmas 13.27, 15.16 and 15.17.

The crossing and letter laws at the positions of a slot orbit follow from the base (`ofOrbit_crossLaws_of_base`); the
naturality of the base cable for the twisted passages is needed only at the letters of the wire, every other letter
being read on two of them by an isometry fixed by the slot twists (`baseNat_otwist_fusedPassO`), and the involutivity
of the crossings at all pairs of positions is the involutivity at the base for every slot twist of the second factor
(`ofOrbit_hinv_of_base`).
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

/-- **The crossing laws and the letter laws of the host of the cell at the positions of a slot orbit from the base,
with the letters read on the wire** (Lemmas 13.27 and 15.16): the hypotheses of `ofOrbit_crossLaws_of_base`,
the naturality of the base cable for the twisted passages only at the letters `Wl` of the wire, every other letter
read on two letters of the wire by an isometry fixed by the slot twists, and the involutivity at the base for every
slot twist of the second factor. -/
theorem ofOrbit_crossLaws_of_wireBase (Wl : Fin R.letters → Prop) (he_idem : ocomp laws e₀ e₀ = e₀)
    (hps₀ : ∀ c, (wordRd laws e₀ ▷ (⟨[c]⟩ : WordCat laws)) ≫ wordRd laws (pass₀ c) = wordRd laws (pass₀ c))
    (hrange : ∀ v, (Cw).vacua.RangeSupp v)
    (pass_supp : ∀ c v, ((Cw).vacua.rE v ▷ (⟨[c]⟩ : WordCat laws)) ≫ (Cw).vacua.rP v c ≫
      ((⟨[c]⟩ : WordCat laws) ◁ (Cw).vacua.rE v) = (Cw).vacua.rP v c)
    (pass_unitary : ∀ c v, (Cw).vacua.rP v c ≫ (wordDagger laws).adjoint ((Cw).vacua.rP v c) =
      (Cw).vacua.rE v ▷ (⟨[c]⟩ : WordCat laws))
    (pass_unitary' : ∀ c v, (wordDagger laws).adjoint ((Cw).vacua.rP v c) ≫ (Cw).vacua.rP v c =
      (⟨[c]⟩ : WordCat laws) ◁ (Cw).vacua.rE v)
    (pass_mul : ∀ c v, ((Cw).vacua.rM v ▷ (⟨[c]⟩ : WordCat laws)) ≫ (Cw).vacua.rP v c =
      (α_ ((Cw).vacua.rH v) ((Cw).vacua.rH v) (⟨[c]⟩ : WordCat laws)).hom ≫ ((Cw).vacua.rH v ◁ (Cw).vacua.rP v c) ≫
        (α_ ((Cw).vacua.rH v) (⟨[c]⟩ : WordCat laws) ((Cw).vacua.rH v)).inv ≫ ((Cw).vacua.rP v c ▷ (Cw).vacua.rH v) ≫
          (α_ (⟨[c]⟩ : WordCat laws) ((Cw).vacua.rH v) ((Cw).vacua.rH v)).hom ≫
            ((⟨[c]⟩ : WordCat laws) ◁ (Cw).vacua.rM v))
    (pass_unit : ∀ c v, ((Cw).vacua.rU v ▷ (⟨[c]⟩ : WordCat laws)) ≫ (Cw).vacua.rP v c =
      (λ_ (⟨[c]⟩ : WordCat laws)).hom ≫ (ρ_ (⟨[c]⟩ : WordCat laws)).inv ≫ ((⟨[c]⟩ : WordCat laws) ◁ (Cw).vacua.rU v))
    (pass_cut : ∀ c v i, ((Cw).vacua.rQ v i ▷ (⟨[c]⟩ : WordCat laws)) ≫ (Cw).vacua.rP v c =
      (Cw).vacua.rP v c ≫ ((⟨[c]⟩ : WordCat laws) ◁ (Cw).vacua.rQ v i))
    (hbE : ∀ k, WireCell.BaseNat (C := Cw) e₀ pass₀ (otwist laws k e₀))
    (hbM : ∀ k, WireCell.BaseNat (C := Cw) e₀ pass₀ (otwist laws k mul₀))
    (hbC : ∀ k i, WireCell.BaseNat (C := Cw) e₀ pass₀ (otwist laws k (c₀ i)))
    (hpr : ∀ c, wordRd laws (pass₀ c) ≫ ((⟨[c]⟩ : WordCat laws) ◁ wordRd laws e₀) = wordRd laws (pass₀ c))
    (hbW : ∀ k c, Wl c → WireCell.BaseNat (C := Cw) e₀ pass₀ (otwist laws k (pass₀ c)))
    (hfused : ∀ c, ¬ Wl c → ∃ (x y : Fin R.letters) (φ : R.OMap [c] [x, y]), Wl x ∧ Wl y ∧ R.OBimod laws φ ∧
      ocomp laws (oadj laws φ) φ = oid laws [c] ∧ ocomp laws φ (oadj laws φ) = oid laws [x, y] ∧
      (∀ g, otwist laws g φ = φ) ∧ pass₀ c = fusedPassO laws (pass₀ x) (pass₀ y) φ)
    (hbase : ∀ k, ocomp laws (otwist laws k (vcrossOf laws e₀ (otwist laws k⁻¹ e₀) pass₀))
      (vcrossOf laws e₀ (otwist laws k e₀) pass₀) = otensor laws e₀ (otwist laws k e₀)) :
    (Cw).vacua.CrossLaws ∧ (Cw).vacua.LetterLaws := by
  have hE : wordRd laws e₀ ≫ wordRd laws e₀ = wordRd laws e₀ := by
    rw [← wordRd_ocomp laws he he, he_idem]
  refine ofOrbit_crossLaws_of_base laws O A he hm hu hp hX hcd hQs z_central z_star z_idem z_letter root_spec hstabm
    hstabc hstabs slot_z inc_surj he_idem hps₀ hrange pass_supp pass_unitary pass_unitary' pass_mul pass_unit pass_cut
    hbE hbM hbC (fun k c => ?_) (ofOrbit_hinv_of_base laws O A he hm hu hp hX hcd hQs z_central z_star z_idem
      z_letter root_spec hstabm hstabc hstabs slot_z inc_surj hbase)
  by_cases hc : Wl c
  · exact hbW k c hc
  · obtain ⟨x, y, φ, hx, hy, hφ, -, hφφ, hφt, hpc⟩ := hfused c hc
    exact baseNat_otwist_fusedPassO laws hE hp hps₀ hpr hφ hφφ hφt hpc k (hbW k x hx) (hbW k y hy)

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
