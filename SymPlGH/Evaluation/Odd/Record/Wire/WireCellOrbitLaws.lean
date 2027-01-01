module

public import SymPlGH.Evaluation.Odd.Record.Wire.WireCellOrbit
public import SymPlGH.Evaluation.Odd.Record.Opened.OpenedPassLaws
public import SymPlGH.Evaluation.Odd.Record.Whole.WholeLiftVacuaSlots
public import SymPlGH.Evaluation.Odd.Record.Wire.Notation

@[expose] public section

attribute [local simp] Function.swap

/-!
# The laws of the host of the cell at the positions of an orbit of slot pairs

Lemmas 13.27, 15.16 and 15.17.

Let the host of the cell at the positions of a slot orbit (`WireCell.ofOrbit`) have, at the base, the crossing of the
base with itself (`vcrossOf`). Then at every position the self-crossing of the vacuum is the twist of the base
crossing (`ofOrbit_vcross_self`), the block cuts satisfy their laws by those of the copies of the centre at the
position, so each vacuum is a vacuum at the whole reference with the supports of its blocks once the host maps
satisfy the laws of a host of opened maps and the crossings theirs (`ofOrbit_vac`). The passages through the wire
letters satisfy their laws at every position when they do at the base and the copies of the centre pass them; the
passage through a letter read on two wire letters by a slot fixed unitary is the transported cable of the two
(`ofOrbit_letterLaws`). The passages through the cups and caps are trivial at every position when they are at the
base (`ofOrbit_cupCap`), and the bend trace of each block cut is the block dimension times its support
(`ofOrbit_trD`). Together these are the laws of the host of the cell (`ofOrbit_laws`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Symmetric (sepMorW)

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L}

/-- **A self-crossing unitary and involutive on the range of a projection is self-adjoint.** -/
theorem adjoint_eq_of_unitary_inv {C : Type*} [Category C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
    (d : MonoidalDagger C) {H : C} {E : H ⟶ H} {X : H ⊗ H ⟶ H ⊗ H} (hE : E ≫ E = E) (hEa : d.adjoint E = E)
    (hs : (E ⊗ₘ E) ≫ X ≫ (E ⊗ₘ E) = X) (hu : X ≫ d.adjoint X = E ⊗ₘ E) (hi : X ≫ X = E ⊗ₘ E) :
    d.adjoint X = X := by
  have hEE : (E ⊗ₘ E) ≫ (E ⊗ₘ E) = E ⊗ₘ E := by rw [MonoidalCategory.tensorHom_comp_tensorHom, hE]
  have hr : X ≫ (E ⊗ₘ E) = X := by rw [← hs, Category.assoc, Category.assoc, hEE]
  have hEEa : d.adjoint (E ⊗ₘ E) = E ⊗ₘ E := by
    rw [MonoidalCategory.tensorHom_def, d.adjoint_comp, d.adjoint_whiskerLeft, d.adjoint_whiskerRight, hEa]
    exact whisker_exchange E E
  have hl : (E ⊗ₘ E) ≫ d.adjoint X = d.adjoint X := by
    have e := congrArg d.adjoint hr
    rwa [d.adjoint_comp, hEEa] at e
  rw [← hl, ← hi, Category.assoc, hu, hr]

/-- **The slot twist of the transported cable of two passages** along a slot fixed map is the transported cable of
the twists. -/
theorem otwist_fusedPassO (laws : R.Laws) (g : R.Perms) {h : List (Fin R.letters)} {x y c : Fin R.letters}
    {px : R.OMap (h ++ [x]) ([x] ++ h)} {py : R.OMap (h ++ [y]) ([y] ++ h)} {φ : R.OMap [c] [x, y]}
    (hφg : otwist laws g φ = φ) :
    otwist laws g (fusedPassO laws px py φ) = fusedPassO laws (otwist laws g px) (otwist laws g py) φ := by
  unfold fusedPassO passCableO
  rw [otwist_ocomp laws g (leftLinear_otensor laws _ _), otwist_ocomp laws g (leftLinear_ocast _ _
      (leftLinear_ocomp_of_left laws (leftLinear_otensor laws _ _) _)), otwist_ocast,
    otwist_ocomp laws g (leftLinear_otensor laws _ _), otwist_ocast]
  simp only [otwist_otensor, otwist_oid, otwist_oadj, hφg]

variable (laws : R.Laws) (O : SlotOrbit R) {ι : Type} (A : LabelAction R ι) {h : List (Fin R.letters)}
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

/-- **The self-crossing at a position is the twist of the crossing of the base with itself.** -/
theorem ofOrbit_vcross_self (v : O.V) : (Cw).vacua.vcross v v = O.mapAt laws (X₀) v :=
  (otwist_vcrossOf laws (O.shift v) e₀ pass₀ he.1).symm

/-- **At every position the host maps of the host of the cell satisfy the laws of a host of opened maps.** -/
theorem ofOrbit_hostLaws (hH : OpenedHostLaws laws e₀ mul₀ unit₀) (v : O.V) :
    OpenedHostLaws laws ((Cw).e v) ((Cw).mul v) ((Cw).unit v) :=
  hH.twist (O.shift v)

/-- **The bend trace of every block cut is the block dimension times its support** (Section 15). -/
theorem ofOrbit_trD (v : O.V) (i : ι) :
    bendTrace laws (Cw).host ((Cw).Q v i) = ((Cw).dB : L.K) • ocut R ((Cw).s v i) (oid laws []) :=
  (O.copyCutData_at A hcd he hm hu hX v i).trD

/-- **Each vacuum of the host of the cell is a vacuum at the whole reference with the supports of its blocks**
(Lemmas 15.16 and 15.17), the self-crossing being the twist of the base crossing. -/
theorem ofOrbit_vac (hH : OpenedHostLaws laws e₀ mul₀ unit₀) (hb : 0 < dB) (hcross : (Cw).vacua.CrossLaws)
    (hca : ∀ v, (wordDagger laws).adjoint (sepMorW (wordDagger laws) ((Cw).vacua.rM v) ((Cw).vacua.rU v)
      ((Cw).vacua.rX v v)) = sepMorW (wordDagger laws) ((Cw).vacua.rM v) ((Cw).vacua.rU v) ((Cw).vacua.rX v v))
    (hcc : ∀ v, (wordDagger laws).adjoint ((Cw).vacua.rM v) ≫ ((Cw).vacua.rH v ◁ sepMorW (wordDagger laws)
      ((Cw).vacua.rM v) ((Cw).vacua.rU v) ((Cw).vacua.rX v v)) ≫ (Cw).vacua.rM v =
        (((dB : ℝ) : ℂ))⁻¹ • (Cw).vacua.rE v) (v : O.V) :
    SuppVacLaws (wordDagger laws) ((Cw).vacua.rH v) (Cw).vacua.oW ((Cw).vacua.rE v) ((Cw).vacua.rM v)
      ((Cw).vacua.rU v) ((Cw).vacua.rX v v) ((Cw).vacua.rQ v) (Cw).dB ((Cw).vacua.sW v) := by
  have HL := ofOrbit_hostLaws laws O A he hm hu hp hX hcd hQs z_central z_star z_idem z_letter root_spec hstabm
    hstabc hstabs slot_z inc_surj hH v
  have hd := O.copyCutData_at A hcd he hm hu hX v
  have hmv := HL.obimod_mul
  have hXv : R.OBimod laws (O.mapAt laws (X₀) v) := obimod_otwist laws _ hX
  have hee := wordRd_idem_of_omap laws HL.obimod_e HL.e_idem
  have hea := wordRd_adj_of_omap laws HL.obimod_e HL.e_adj
  have hms := wordRd_mul_supp_of_omap laws HL.obimod_e hmv HL.e_mul HL.mul_ee
  have hassoc := wordRd_mul_assoc_of_omap laws HL.obimod_e hmv HL.e_idem HL.mul_ee HL.mul_assoc
  have hum := wordRd_unit_mul_of_omap laws HL.obimod_e hmv HL.obimod_unit HL.e_idem HL.mul_ee HL.unit_mul
  have hmu := wordRd_mul_unit_of_omap laws HL.obimod_e hmv HL.obimod_unit HL.e_idem HL.mul_ee HL.mul_unit
  have hfrob := wordRd_frobenius_of_omap laws HL.obimod_e hmv HL.e_idem HL.e_adj HL.mul_ee HL.frobenius
  have hrX : (Cw).vacua.rX v v = wordRd laws (O.mapAt laws (X₀) v) :=
    congrArg (wordRd laws) (ofOrbit_vcross_self laws O A he hm hu hp hX hcd hQs z_central z_star z_idem z_letter
      root_spec hstabm hstabc hstabs slot_z inc_surj v)
  have hss := hcross.cross_supp v v
  have hsm := hcross.cross_mul v v
  have hsu := hcross.cross_unitary v v
  have hsi := hcross.cross_inv v v
  have hsn := hcross.cross_unit v v
  have hsb := hcross.cross_braid v v v
  have hca' := hca v
  have hcc' := hcc v
  rw [hrX] at hss hsm hsu hsi hsn hsb hca' hcc' ⊢
  have hXa := adjoint_eq_of_unitary_inv (wordDagger laws) hee hea hss hsu hsi
  exact
    { e_cut := lact_unitComponent _
      Q_cut := fun i => (hd i).Q_cut hmv
      b_pos := hb
      e_idem := hee
      e_adj := hea
      mul_supp := hms
      unit_supp := wordRd_unit_supp_of_omap laws HL.obimod_e HL.obimod_unit HL.e_unit
      self_supp := hss
      mul_assoc := hassoc
      unit_mul := hum
      mul_unit := hmu
      special := wordRd_special_of_omap laws hmv HL.special
      frobenius := hfrob
      self_unitary := hsu
      self_adjoint := hXa
      self_mul := hsm
      self_unit := by rw [hsn, Iso.inv_hom_id_assoc]
      self_braid := by simpa only [Category.assoc] using hsb
      centre_adjoint := hca'
      centre_column := hcc'
      Q_idem := fun i => (hd i).Q_idem hmv hassoc
      Q_adj := fun i => (hd i).Q_adj hmv HL.obimod_unit hee hea hms hum hfrob
      Q_supp := fun i => (hd i).Q_supp hmv hee hms
      Q_mul_left := fun i => (hd i).Q_mul_left hmv hassoc
      Q_mul_right := fun i => (hd i).Q_mul_right hmv hassoc
      Q_self_left := fun i => (hd i).Q_self_left HL.obimod_e hmv hXv hee hss hsm
      Q_self_right := fun i => (hd i).Q_self_right HL.obimod_e hmv HL.obimod_unit hXv hee hea hms hum hfrob hss hsm
        hXa
      Q_centre := fun i => (hd i).Q_centre HL.obimod_e hmv HL.obimod_unit hXv hmu
      Q_norm := fun i => (hd i).Q_norm HL.obimod_e hmv HL.obimod_unit hmu }

/-- **The passage through a letter read on two letters by a slot fixed map is at every position the transported
cable of the passages through the two letters.** -/
theorem ofOrbit_pass_fused {c x y : Fin R.letters} {φ : R.OMap [c] [x, y]} (hφg : ∀ g, otwist laws g φ = φ)
    (hpc : pass₀ c = fusedPassO laws (pass₀ x) (pass₀ y) φ) (v : O.V) :
    (Cw).vacua.pass v c = fusedPassO laws ((Cw).vacua.pass v x) ((Cw).vacua.pass v y) φ := by
  show otwist laws (O.shift v) (pass₀ c) =
    fusedPassO laws (otwist laws (O.shift v) (pass₀ x)) (otwist laws (O.shift v) (pass₀ y)) φ
  rw [hpc, otwist_fusedPassO laws _ (hφg _)]

/-- **The passages through the letters at every position** (Lemmas 15.16 and 15.17): on a class
`W` of wire letters, the passages at the base satisfy the laws of passages, pass the copies of the centre as the unit
and the crossings at every pair of positions pass them; every other letter is read on two wire letters by a slot fixed
unitary bimodule map, its passage at the base being the transported cable of the two. Then the passages of the host
of the cell satisfy the letter laws. -/
theorem ofOrbit_letterLaws (hH : OpenedHostLaws laws e₀ mul₀ unit₀) (W : Fin R.letters → Prop)
    (hpl : ∀ c, W c → OpenedPassLaws laws e₀ mul₀ unit₀ (pass₀ c))
    (hcpass : ∀ c, W c → ∀ i, ocomp laws (pass₀ c) (otensor laws (c₀ i) (oid laws [c])) =
      otensor laws (oid laws [c]) (c₀ i))
    (hbraid : ∀ c, W c → ∀ v w, ((Cw).vacua.rX v w ▷ (⟨[c]⟩ : WordCat laws)) ≫
      ((α_ ((Cw).vacua.rH w) ((Cw).vacua.rH v) (⟨[c]⟩ : WordCat laws)).hom ≫ ((Cw).vacua.rH w ◁ (Cw).vacua.rP v c) ≫
        (α_ ((Cw).vacua.rH w) (⟨[c]⟩ : WordCat laws) ((Cw).vacua.rH v)).inv ≫ ((Cw).vacua.rP w c ▷ (Cw).vacua.rH v) ≫
          (α_ (⟨[c]⟩ : WordCat laws) ((Cw).vacua.rH w) ((Cw).vacua.rH v)).hom) =
      ((α_ ((Cw).vacua.rH v) ((Cw).vacua.rH w) (⟨[c]⟩ : WordCat laws)).hom ≫ ((Cw).vacua.rH v ◁ (Cw).vacua.rP w c) ≫
        (α_ ((Cw).vacua.rH v) (⟨[c]⟩ : WordCat laws) ((Cw).vacua.rH w)).inv ≫ ((Cw).vacua.rP v c ▷ (Cw).vacua.rH w) ≫
          (α_ (⟨[c]⟩ : WordCat laws) ((Cw).vacua.rH v) ((Cw).vacua.rH w)).hom) ≫
        ((⟨[c]⟩ : WordCat laws) ◁ (Cw).vacua.rX v w))
    (hfused : ∀ c, ¬ W c → ∃ (x y : Fin R.letters) (φ : R.OMap [c] [x, y]), W x ∧ W y ∧ R.OBimod laws φ ∧
      ocomp laws (oadj laws φ) φ = oid laws [c] ∧ ocomp laws φ (oadj laws φ) = oid laws [x, y] ∧
      (∀ g, otwist laws g φ = φ) ∧ pass₀ c = fusedPassO laws (pass₀ x) (pass₀ y) φ) :
    (Cw).vacua.LetterLaws := by
  have hEE : ∀ v, ocomp laws ((Cw).vacua.e v) ((Cw).vacua.e v) = (Cw).vacua.e v := fun v =>
    (ofOrbit_hostLaws laws O A he hm hu hp hX hcd hQs z_central z_star z_idem z_letter root_spec hstabm hstabc
      hstabs slot_z inc_surj hH v).e_idem
  have hME : ∀ v, ocomp laws ((Cw).vacua.mul v) (otensor laws ((Cw).vacua.e v) ((Cw).vacua.e v)) =
      (Cw).vacua.mul v := fun v =>
    (ofOrbit_hostLaws laws O A he hm hu hp hX hcd hQs z_central z_star z_idem z_letter root_spec hstabm hstabc
      hstabs slot_z inc_surj hH v).mul_ee
  have hwire : ∀ c, W c → VacPassLaws (wordDagger laws) (Cw).vacua.rH (Cw).vacua.rE (Cw).vacua.rM (Cw).vacua.rU
      (Cw).vacua.rX (Cw).vacua.rQ ⟨[c]⟩ fun v => (Cw).vacua.rP v c := fun c hc =>
    (Cw).vacua.vacPassLaws_of_opened (fun v => (hpl c hc).twist (O.shift v)) hEE hME (hbraid c hc)
      (fun v i => O.copyAt laws A c₀ v i) (fun v i => obimod_otwist laws _ (hcd _).obimod_c) (fun _ _ => rfl)
      (fun v i => by
        show ocomp laws (otwist laws (O.shift v) (pass₀ c))
            (otensor laws (otwist laws (O.shift v) (c₀ _)) (oid laws [c])) =
          otensor laws (oid laws [c]) (otwist laws (O.shift v) (c₀ _))
        rw [← otwist_oid laws (O.shift v) [c], ← otwist_otensor, ← otwist_ocomp laws _ (hp c).1, hcpass c hc,
          otwist_otensor])
  refine (Cw).vacua.letterLaws_of_vacPass fun c => ?_
  by_cases hc : W c
  · exact hwire c hc
  · obtain ⟨x, y, φ, hx, hy, hφ, hφu, hφu', hφg, hpc⟩ := hfused c hc
    have hpv : (fun v => (Cw).vacua.rP v c) =
        fun v => wordRd laws (fusedPassO laws ((Cw).vacua.pass v x) ((Cw).vacua.pass v y) φ) :=
      funext fun v => congrArg (wordRd laws) (ofOrbit_pass_fused laws O A he hm hu hp hX hcd hQs z_central z_star
        z_idem z_letter root_spec hstabm hstabc hstabs slot_z inc_surj hφg hpc v)
    rw [hpv]
    exact (Cw).vacua.vacPassLaws_fusedPassO (fun v => wordRd_idem_of_omap laws ((Cw).vacua.obimod_e v) (hEE v))
      (fun v => (Cw).vacua.pass v x) (fun v => (Cw).vacua.pass v y) (fun v => (Cw).vacua.obimod_pass v x)
      (fun v => (Cw).vacua.obimod_pass v y) (hwire x hx) (hwire y hy) φ hφ hφu hφu'

/-- **The passages through the cups and the caps are trivial at every position** when they are at the base: the slot
twists fix the cups and the caps. -/
theorem ofOrbit_cupCap
    (hcup : ∀ c, ocomp laws (letterCable laws e₀ pass₀ [c, R.dual c]) (otensor laws (oid laws h) (ocup laws c)) =
      ocast R (by simp) rfl (otensor laws (ocup laws c) e₀))
    (hcap : ∀ c, ocomp laws (otensor laws (ocap laws c) (oid laws h)) (letterCable laws e₀ pass₀ [R.dual c, c]) =
      ocast R rfl (by simp) (otensor laws e₀ (ocap laws c))) :
    (Cw).vacua.CupCap where
  cup v c := by
    have e := congrArg (otwist laws (O.shift v)) (hcup c)
    rw [otwist_ocomp laws _ (leftLinear_letterCable laws he.1 pass₀ _), otwist_letterCable, otwist_otensor,
      otwist_oid, otwist_ocup, otwist_ocast, otwist_otensor, otwist_ocup] at e
    exact e
  cap v c := by
    have e := congrArg (otwist laws (O.shift v)) (hcap c)
    rw [otwist_ocomp laws _ (leftLinear_otensor laws _ _), otwist_letterCable, otwist_otensor, otwist_oid,
      otwist_ocast, otwist_otensor] at e
    unfold ocap at e ⊢
    rw [otwist_ocomplete] at e
    exact e

/-- **The laws of the host of the cell at the positions of a slot orbit** (Lemmas 15.16 and 15.17). -/
theorem ofOrbit_laws (hne : h ≠ []) (hH : OpenedHostLaws laws e₀ mul₀ unit₀) (hb : 0 < dB)
    (hcross : (Cw).vacua.CrossLaws)
    (hca : ∀ v, (wordDagger laws).adjoint (sepMorW (wordDagger laws) ((Cw).vacua.rM v) ((Cw).vacua.rU v)
      ((Cw).vacua.rX v v)) = sepMorW (wordDagger laws) ((Cw).vacua.rM v) ((Cw).vacua.rU v) ((Cw).vacua.rX v v))
    (hcc : ∀ v, (wordDagger laws).adjoint ((Cw).vacua.rM v) ≫ ((Cw).vacua.rH v ◁ sepMorW (wordDagger laws)
      ((Cw).vacua.rM v) ((Cw).vacua.rU v) ((Cw).vacua.rX v v)) ≫ (Cw).vacua.rM v =
        (((dB : ℝ) : ℂ))⁻¹ • (Cw).vacua.rE v)
    (hletter : (Cw).vacua.LetterLaws) (hcupCap : (Cw).vacua.CupCap) : (Cw).Laws where
  host_ne := hne
  vac := ofOrbit_vac laws O A he hm hu hp hX hcd hQs z_central z_star z_idem z_letter root_spec hstabm hstabc hstabs
    slot_z inc_surj hH hb hcross hca hcc
  cross := hcross
  letter := hletter
  cupCap := hcupCap
  trD := ofOrbit_trD laws O A he hm hu hp hX hcd hQs z_central z_star z_idem z_letter root_spec hstabm hstabc hstabs
    slot_z inc_surj

/-- **The vacua of a host of the cell with its laws, in the corner** (Lemma 15.16). -/
abbrev WireCell.vacuaOf {C : WireCell laws} (hC : C.Laws) : C.vacua.Vacua :=
  RecordVacua.vacuaOfLaws (WireCell.record_laws hC)

/-- **The laws of the crossings and of the passages of the vacua of a host of the cell, in the corner.** -/
theorem WireCell.vacuaOf_laws {C : WireCell laws} (hC : C.Laws) : (WireCell.vacuaOf laws hC).Laws :=
  RecordVacua.vacuaOfLaws_laws _

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
