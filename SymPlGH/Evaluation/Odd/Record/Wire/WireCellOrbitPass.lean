module

public import SymPlGH.Evaluation.Odd.Record.Wire.WireCellOrbitBase
public import SymPlGH.Evaluation.Odd.Record.Wire.WireCellOrbitLaws
public import SymPlGH.Evaluation.Odd.Record.Wire.Notation

/-!
# The passages of the host of the cell through the letters at every position (Lemmas 15.16 and 15.17)

Lemmas 13.27, 15.16 and 15.17.

The laws of a passage of a host of opened maps through a letter read, for a family of hosts, as the laws of the
passages of vacua other than the braid relation (`vacPassLaws_zero_of_opened`, stated with the zero crossings, for
which the braid relation holds trivially); they are kept by the transport of the cable of two passages along a
unitary (`vacPassLaws_zero_fusedPassO`). At the positions of a slot orbit the passages through the wire letters are
the twists of those at the base, and every other letter is read on two wire letters by a slot fixed unitary, so the
passages satisfy these laws at every letter and position (`ofOrbit_vacPassLaws_zero`); at the base they are supported
on the projection on both sides (`ofOrbit_pass_supp_base`). Hence the crossing and letter laws of the host of the
cell follow from the laws of the passages through the wire letters at the base, the passage of the copies of the
centre, the naturality of the base cable and the involutivity at the base (`ofOrbit_crossLaws_of_wireOpened`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Detectors (passCableMap)

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} (laws : R.Laws)

section Family

variable {V : Type} {hv : V → List (Fin R.letters)} {E : ∀ v, R.OMap (hv v) (hv v)}
  {M : ∀ v, R.OMap (hv v ++ hv v) (hv v)} {U : ∀ v, R.OMap [] (hv v)} {ι : V → Type}
  {st : ∀ v, ι v → R.OMap [] (hv v)}

/-- **The laws of the passages of a family of hosts of opened maps through a letter, without the braid relation**
(Lemma 15.16): read with the zero crossings, from the laws of the passages as opened maps and the passages of the
states of the block cuts. -/
theorem vacPassLaws_zero_of_opened {c : Fin R.letters} {p : ∀ v, R.OMap (hv v ++ [c]) ([c] ++ hv v)}
    (hp : ∀ v, OpenedPassLaws laws (E v) (M v) (U v) (p v)) (hE : ∀ v, R.OBimod laws (E v))
    (hM : ∀ v, R.OBimod laws (M v)) (hU : ∀ v, R.OBimod laws (U v)) (hEE : ∀ v, ocomp laws (E v) (E v) = E v)
    (hME : ∀ v, ocomp laws (M v) (otensor laws (E v) (E v)) = M v) (hst : ∀ v i, R.OBimod laws (st v i))
    (hstp : ∀ v i, ocomp laws (p v) (otensor laws (st v i) (oid laws [c])) = otensor laws (oid laws [c]) (st v i)) :
    VacPassLaws (wordDagger laws) (fun v => (⟨hv v⟩ : WordCat laws)) (fun v => wordRd laws (E v))
      (fun v => wordRd laws (M v)) (fun v => wordRd laws (U v)) (fun _ _ => 0)
      (fun v i => wordRd laws (copyCutO laws (M v) (st v i))) ⟨[c]⟩ (fun v => wordRd laws (p v)) where
  supp v := (hp v).rd_supp (hE v)
  unitary v := (hp v).rd_unitary (hE v)
  unitary' v := (hp v).rd_unitary' (hE v)
  mul v := (hp v).rd_mul (hE v) (hM v) (hEE v) (hME v)
  unit v := (hp v).rd_unit (hE v) (hU v)
  braid v w := by
    show ((0 : _ ⟶ _) ▷ _) ≫ _ = _ ≫ (_ ◁ (0 : _ ⟶ _))
    rw [MonoidalPreadditive.zero_whiskerRight, Limits.zero_comp, MonoidalPreadditive.whiskerLeft_zero,
      Limits.comp_zero]
  cut v i := by
    have hs : OpenedPassLaws laws (E v) (M v) (st v i) (p v) := { hp v with unit := hstp v i }
    show (wordRd laws (copyCutO laws (M v) (st v i)) ▷ _) ≫ _ = _ ≫ (_ ◁ wordRd laws (copyCutO laws (M v) (st v i)))
    rw [wordRd_copyCutO (hM v) (hst v i)]
    exact pass_mulByState ((hp v).rd_mul (hE v) (hM v) (hEE v) (hME v)) (hs.rd_unit (hE v) (hst v i))

/-- **The laws of the passages without the braid relation are kept by the transport of the cable of two passages
along a unitary** (Lemma 15.17). -/
theorem vacPassLaws_zero_fusedPassO (hEi : ∀ v, wordRd laws (E v) ≫ wordRd laws (E v) = wordRd laws (E v))
    {x y c : Fin R.letters} (px : ∀ v, R.OMap (hv v ++ [x]) ([x] ++ hv v))
    (py : ∀ v, R.OMap (hv v ++ [y]) ([y] ++ hv v)) (hpx : ∀ v, R.OBimod laws (px v))
    (hpy : ∀ v, R.OBimod laws (py v))
    (hx : VacPassLaws (wordDagger laws) (fun v => (⟨hv v⟩ : WordCat laws)) (fun v => wordRd laws (E v))
      (fun v => wordRd laws (M v)) (fun v => wordRd laws (U v)) (fun _ _ => 0)
      (fun v i => wordRd laws (copyCutO laws (M v) (st v i))) ⟨[x]⟩ (fun v => wordRd laws (px v)))
    (hy : VacPassLaws (wordDagger laws) (fun v => (⟨hv v⟩ : WordCat laws)) (fun v => wordRd laws (E v))
      (fun v => wordRd laws (M v)) (fun v => wordRd laws (U v)) (fun _ _ => 0)
      (fun v i => wordRd laws (copyCutO laws (M v) (st v i))) ⟨[y]⟩ (fun v => wordRd laws (py v)))
    (φ : R.OMap [c] [x, y]) (hφ : R.OBimod laws φ) (hφu : ocomp laws (oadj laws φ) φ = oid laws [c])
    (hφu' : ocomp laws φ (oadj laws φ) = oid laws [x, y]) :
    VacPassLaws (wordDagger laws) (fun v => (⟨hv v⟩ : WordCat laws)) (fun v => wordRd laws (E v))
      (fun v => wordRd laws (M v)) (fun v => wordRd laws (U v)) (fun _ _ => 0)
      (fun v i => wordRd laws (copyCutO laws (M v) (st v i))) ⟨[c]⟩
      (fun v => wordRd laws (fusedPassO laws (px v) (py v) φ)) := by
  have hφ1 : wordRd laws φ ≫ (wordDagger laws).adjoint (wordRd laws φ) = 𝟙 _ := by
    rw [← wordRd_oadj laws hφ, ← wordRd_ocomp laws hφ (obimod_oadj laws hφ), hφu, wordRd_oid]
  have hφ2 : (wordDagger laws).adjoint (wordRd laws φ) ≫ wordRd laws φ = 𝟙 _ := by
    rw [← wordRd_oadj laws hφ, ← wordRd_ocomp laws (obimod_oadj laws hφ) hφ, hφu', wordRd_oid]
  have hfun : (fun v => wordRd laws (fusedPassO laws (px v) (py v) φ)) = fun v =>
      passAlong (wordDagger laws) (A := (⟨hv v⟩ : WordCat laws)) (K := (⟨[x]⟩ : WordCat laws) ⊗ ⟨[y]⟩)
        (K' := ⟨[c]⟩) (passCableMap (B := (⟨hv v⟩ : WordCat laws)) (Z₁ := ⟨[x]⟩) (Z₂ := ⟨[y]⟩)
          (wordRd laws (px v)) (wordRd laws (py v))) (wordRd laws φ) :=
    funext fun v => wordRd_fusedPassO laws (hpx v) (hpy v) hφ
  rw [hfun]
  exact (hx.cable hEi hy).along hEi (wordRd laws φ) hφ1 hφ2

end Family

variable (O : SlotOrbit R) {ι : Type} (A : LabelAction R ι) {h : List (Fin R.letters)}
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

/-- **The passages of the host of the cell through every letter at every position satisfy the laws of passages of
vacua other than the braid relation** (Lemmas 15.16 and 15.17): from the laws at the base of the
passages through a class `W` of wire letters, the passage of the copies of the centre through them as the unit, and
the reading of every other letter on two wire letters by a slot fixed unitary bimodule map. -/
theorem ofOrbit_vacPassLaws_zero (hH : OpenedHostLaws laws e₀ mul₀ unit₀) (W : Fin R.letters → Prop)
    (hpl : ∀ c, W c → OpenedPassLaws laws e₀ mul₀ unit₀ (pass₀ c))
    (hcpass : ∀ c, W c → ∀ i, ocomp laws (pass₀ c) (otensor laws (c₀ i) (oid laws [c])) =
      otensor laws (oid laws [c]) (c₀ i))
    (hfused : ∀ c, ¬ W c → ∃ (x y : Fin R.letters) (φ : R.OMap [c] [x, y]), W x ∧ W y ∧ R.OBimod laws φ ∧
      ocomp laws (oadj laws φ) φ = oid laws [c] ∧ ocomp laws φ (oadj laws φ) = oid laws [x, y] ∧
      (∀ g, otwist laws g φ = φ) ∧ pass₀ c = fusedPassO laws (pass₀ x) (pass₀ y) φ) (c : Fin R.letters) :
    VacPassLaws (wordDagger laws) (Cw).vacua.rH (Cw).vacua.rE (Cw).vacua.rM (Cw).vacua.rU (fun _ _ => 0)
      (Cw).vacua.rQ ⟨[c]⟩ (fun v => (Cw).vacua.rP v c) := by
  have hHv := fun v => hH.twist (O.shift v)
  have hwire : ∀ c, W c → VacPassLaws (wordDagger laws) (Cw).vacua.rH (Cw).vacua.rE (Cw).vacua.rM (Cw).vacua.rU
      (fun _ _ => 0) (Cw).vacua.rQ ⟨[c]⟩ (fun v => (Cw).vacua.rP v c) := fun c hc =>
    vacPassLaws_zero_of_opened laws (st := fun v i => O.copyAt laws A c₀ v i)
      (fun v => (hpl c hc).twist (O.shift v)) (fun v => (hHv v).obimod_e) (fun v => (hHv v).obimod_mul)
      (fun v => (hHv v).obimod_unit) (fun v => (hHv v).e_idem) (fun v => (hHv v).mul_ee)
      (fun v i => obimod_otwist laws _ (hcd _).obimod_c)
      (fun v i => by
        show ocomp laws (otwist laws (O.shift v) (pass₀ c))
            (otensor laws (otwist laws (O.shift v) (c₀ _)) (oid laws [c])) =
          otensor laws (oid laws [c]) (otwist laws (O.shift v) (c₀ _))
        rw [← otwist_oid laws (O.shift v) [c], ← otwist_otensor, ← otwist_ocomp laws _ (hp c).1, hcpass c hc,
          otwist_otensor])
  by_cases hc : W c
  · exact hwire c hc
  · obtain ⟨x, y, φ, hx, hy, hφ, hφu, hφu', hφg, hpc⟩ := hfused c hc
    have hpv : (fun v => (Cw).vacua.rP v c) =
        fun v => wordRd laws (fusedPassO laws ((Cw).vacua.pass v x) ((Cw).vacua.pass v y) φ) :=
      funext fun v => congrArg (wordRd laws) (by
        show otwist laws (O.shift v) (pass₀ c) =
          fusedPassO laws (otwist laws (O.shift v) (pass₀ x)) (otwist laws (O.shift v) (pass₀ y)) φ
        rw [hpc, otwist_fusedPassO laws _ (hφg _)])
    rw [hpv]
    exact vacPassLaws_zero_fusedPassO laws (fun v => wordRd_idem_of_omap laws (hHv v).obimod_e (hHv v).e_idem)
      (fun v => (Cw).vacua.pass v x) (fun v => (Cw).vacua.pass v y) (fun v => (Cw).vacua.obimod_pass v x)
      (fun v => (Cw).vacua.obimod_pass v y) (hwire x hx) (hwire y hy) φ hφ hφu hφu'

include hp in
/-- **The passages of the base through every letter are supported on the projection on both sides**, from the laws
at the base of the passages through the wire letters and the reading of every other letter on two of them. -/
theorem ofOrbit_pass_supp_base (hH : OpenedHostLaws laws e₀ mul₀ unit₀) (W : Fin R.letters → Prop)
    (hpl : ∀ c, W c → OpenedPassLaws laws e₀ mul₀ unit₀ (pass₀ c))
    (hfused : ∀ c, ¬ W c → ∃ (x y : Fin R.letters) (φ : R.OMap [c] [x, y]), W x ∧ W y ∧ R.OBimod laws φ ∧
      ocomp laws (oadj laws φ) φ = oid laws [c] ∧ ocomp laws φ (oadj laws φ) = oid laws [x, y] ∧
      (∀ g, otwist laws g φ = φ) ∧ pass₀ c = fusedPassO laws (pass₀ x) (pass₀ y) φ) (c : Fin R.letters) :
    (wordRd laws e₀ ▷ (⟨[c]⟩ : WordCat laws)) ≫ wordRd laws (pass₀ c) = wordRd laws (pass₀ c) ∧
      wordRd laws (pass₀ c) ≫ ((⟨[c]⟩ : WordCat laws) ◁ wordRd laws e₀) = wordRd laws (pass₀ c) := by
  have hEi : ∀ _ : Unit, wordRd laws e₀ ≫ wordRd laws e₀ = wordRd laws e₀ := fun _ =>
    wordRd_idem_of_omap laws hH.obimod_e hH.e_idem
  have hwire : ∀ c, W c → VacPassLaws (wordDagger laws) (fun _ : Unit => (⟨h⟩ : WordCat laws))
      (fun _ => wordRd laws e₀) (fun _ => wordRd laws mul₀) (fun _ => wordRd laws unit₀) (fun _ _ => 0)
      (fun _ (i : PEmpty) => wordRd laws (copyCutO laws mul₀ i.elim)) ⟨[c]⟩ (fun _ => wordRd laws (pass₀ c)) :=
    fun c hc => vacPassLaws_zero_of_opened laws (fun _ => hpl c hc) (fun _ => hH.obimod_e) (fun _ => hH.obimod_mul)
      (fun _ => hH.obimod_unit) (fun _ => hH.e_idem) (fun _ => hH.mul_ee) (fun _ i => i.elim) (fun _ i => i.elim)
  have hall : VacPassLaws (wordDagger laws) (fun _ : Unit => (⟨h⟩ : WordCat laws))
      (fun _ => wordRd laws e₀) (fun _ => wordRd laws mul₀) (fun _ => wordRd laws unit₀) (fun _ _ => 0)
      (fun _ (i : PEmpty) => wordRd laws (copyCutO laws mul₀ i.elim)) ⟨[c]⟩ (fun _ => wordRd laws (pass₀ c)) := by
    by_cases hc : W c
    · exact hwire c hc
    · obtain ⟨x, y, φ, hx, hy, hφ, hφu, hφu', -, hpc⟩ := hfused c hc
      rw [hpc]
      exact vacPassLaws_zero_fusedPassO laws hEi (fun _ => pass₀ x) (fun _ => pass₀ y) (fun _ => hp x)
        (fun _ => hp y) (hwire x hx) (hwire y hy) φ hφ hφu hφu'
  exact ⟨hall.supp_left hEi (), hall.supp_right hEi ()⟩

/-- **The crossing laws and the letter laws of the host of the cell from the laws of its passages through the wire
letters at the base** (Lemmas 13.27 and 15.16): the laws of a host of opened maps at the base, the laws at the
base of the passages through the wire letters `Wl` and the passage of the copies of the centre through them, the
reading of every other letter on two wire letters, the range supports, the naturality of the base cable for the slot
twists of the projection, the product, the copies and the passages through the wire letters, and the involutivity at
the base. -/
theorem ofOrbit_crossLaws_of_wireOpened (hH : OpenedHostLaws laws e₀ mul₀ unit₀) (Wl : Fin R.letters → Prop)
    (hpl : ∀ c, Wl c → OpenedPassLaws laws e₀ mul₀ unit₀ (pass₀ c))
    (hcpass : ∀ c, Wl c → ∀ i, ocomp laws (pass₀ c) (otensor laws (c₀ i) (oid laws [c])) =
      otensor laws (oid laws [c]) (c₀ i))
    (hfused : ∀ c, ¬ Wl c → ∃ (x y : Fin R.letters) (φ : R.OMap [c] [x, y]), Wl x ∧ Wl y ∧ R.OBimod laws φ ∧
      ocomp laws (oadj laws φ) φ = oid laws [c] ∧ ocomp laws φ (oadj laws φ) = oid laws [x, y] ∧
      (∀ g, otwist laws g φ = φ) ∧ pass₀ c = fusedPassO laws (pass₀ x) (pass₀ y) φ)
    (hrange : ∀ v, (Cw).vacua.RangeSupp v)
    (hbE : ∀ k, WireCell.BaseNat (C := Cw) e₀ pass₀ (otwist laws k e₀))
    (hbM : ∀ k, WireCell.BaseNat (C := Cw) e₀ pass₀ (otwist laws k mul₀))
    (hbC : ∀ k i, WireCell.BaseNat (C := Cw) e₀ pass₀ (otwist laws k (c₀ i)))
    (hbW : ∀ k c, Wl c → WireCell.BaseNat (C := Cw) e₀ pass₀ (otwist laws k (pass₀ c)))
    (hbase : ∀ k, ocomp laws (otwist laws k (vcrossOf laws e₀ (otwist laws k⁻¹ e₀) pass₀))
      (vcrossOf laws e₀ (otwist laws k e₀) pass₀) = otensor laws e₀ (otwist laws k e₀)) :
    (Cw).vacua.CrossLaws ∧ (Cw).vacua.LetterLaws := by
  have hv := ofOrbit_vacPassLaws_zero laws O A he hm hu hp hX hcd hQs z_central z_star z_idem z_letter root_spec
    hstabm hstabc hstabs slot_z inc_surj hH Wl hpl hcpass hfused
  have hb := ofOrbit_pass_supp_base laws hp hH Wl hpl hfused
  exact ofOrbit_crossLaws_of_wireBase laws O A he hm hu hp hX hcd hQs z_central z_star z_idem z_letter root_spec
    hstabm hstabc hstabs slot_z inc_surj Wl hH.e_idem (fun c => (hb c).1) hrange (fun c => (hv c).supp)
    (fun c => (hv c).unitary) (fun c => (hv c).unitary') (fun c => (hv c).mul) (fun c => (hv c).unit)
    (fun c => (hv c).cut) hbE hbM hbC (fun c => (hb c).2) hbW hfused hbase

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
