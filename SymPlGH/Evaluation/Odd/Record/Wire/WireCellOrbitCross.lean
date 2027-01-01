module

public import SymPlGH.Evaluation.Odd.Record.Wire.WireCellOrbit
public import SymPlGH.Evaluation.Odd.Record.VacuaCrossOfTwists
public import SymPlGH.Evaluation.Odd.Record.Wire.Notation

/-!
# The crossing laws of the host of the cell at the positions of a slot orbit (Lemmas 13.27 and 15.16)

Lemmas 13.27, 15.16 and 15.17.

At the positions of a slot orbit the maps of the host are the slot twists of those at the base and the block cuts are
the copy cuts of the twisted product by the twisted copies (`WireCell.ofOrbit`). So the naturality of the cable at a
position for the maps at another is the naturality of the base cable for the slot twists of the base maps: the twists
of the projection, of the passages and, through the copy cut, of the product and of the copies of the centre
(`ofOrbit_crossLaws_of_base`).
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

/-- **The crossing laws and the letter laws of the host of the cell at the positions of a slot orbit from the
naturality of the base cable** (Lemmas 13.27 and 15.16): from the range laws of the vacua and the laws of
the passages through the letters other than the braid relation, the naturality of the base cable for every slot
twist of the projection, the product, the copies of the centre and the passages at the base, and the involutivity of
the crossings at all pairs of positions. -/
theorem ofOrbit_crossLaws_of_base (he_idem : ocomp laws e₀ e₀ = e₀)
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
    (hbP : ∀ k c, WireCell.BaseNat (C := Cw) e₀ pass₀ (otwist laws k (pass₀ c)))
    (hinv : ∀ v w, (Cw).vacua.rX v w ≫ (Cw).vacua.rX w v = (Cw).vacua.rE v ⊗ₘ (Cw).vacua.rE w) :
    (Cw).vacua.CrossLaws ∧ (Cw).vacua.LetterLaws := by
  have hE : wordRd laws e₀ ≫ wordRd laws e₀ = wordRd laws e₀ := by
    rw [← wordRd_ocomp laws he he, he_idem]
  refine WireCell.crossLaws_of_base (C := Cw) (sh := O.shift) he hp (fun _ => rfl) (fun _ _ => rfl) hrange
    pass_supp pass_unitary pass_unitary' pass_mul pass_unit pass_cut (fun v w => ?_) (fun v w j => ?_)
    (fun v w c => ?_) hinv
  · show WireCell.BaseNat (C := Cw) e₀ pass₀ (otwist laws (O.shift v)⁻¹ (otwist laws (O.shift w) e₀))
    rw [← otwist_mul]
    exact hbE _
  · show WireCell.BaseNat (C := Cw) e₀ pass₀ (otwist laws (O.shift v)⁻¹ (copyCutO laws
      (otwist laws (O.shift w) mul₀) (otwist laws (O.shift w) (c₀ (A.act (O.shift w)⁻¹ j)))))
    rw [otwist_copyCutO _ (obimod_otwist laws _ hm).1, ← otwist_mul, ← otwist_mul]
    exact CabNatO.copyCut hE hps₀ (obimod_otwist laws _ hm) (obimod_otwist laws _ (hcd _).obimod_c) (hbM _)
      (hbC _ _)
  · show WireCell.BaseNat (C := Cw) e₀ pass₀ (otwist laws (O.shift v)⁻¹ (otwist laws (O.shift w) (pass₀ c)))
    rw [← otwist_mul]
    exact hbP _ _

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
