module

public import SymPlGH.Evaluation.Odd.Record.Whole.WholeExteriorFusedReadings
public import SymPlGH.Evaluation.Odd.Record.Whole.Notation

@[expose] public section

attribute [local simp] Function.swap

/-!
# The laws of the pair actions from carriers at positions summing to a central idempotent

Lemmas 15.16 and 15.17.

When the positions sum to a central idempotent `w` passing every letter (the incidence of a type, not the unit), the
carriers at the positions give the laws of the pair actions cut by `w`: an equation whose two sides absorb the cut by
`w` holds as soon as it holds after the cut of every position (`RecordDatum.eq_of_unitLeft_cuts_absorb`). The pair
actions cut by `w`, on a reader below `w`, satisfy the laws of the pair actions from carriers of the uncut actions at
the positions (`RecordDatum.RecordVacua.ExteriorActions.PairLaws.of_carriers_at`); so the cut exterior actions of the
fused pieces at a corner below `w` are lawful (`RecordDatum.RecordVacua.ExteriorActions.fused_cut_laws_at`).
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory
open PlanarCounting.Statement (ExactFieldPresentation)

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

/-- **A cut below another absorbs it**: the action of `w` after that of `z` is that of `w` when `w z = w`. -/
theorem unitLeft_wordCentral_comp_of_le {z w : R.Reg → L.K} (hz : R.IsCentral z) (hw : R.IsCentral w)
    (hzw : R.prod w z = w) (Y : WordCat laws) :
    Chains.unitLeft (wordCentral laws hz) Y ≫ Chains.unitLeft (wordCentral laws hw) Y =
      Chains.unitLeft (wordCentral laws hw) Y := by
  have h := RecordVacua.wordCentral_comp (laws := laws) hz hw hzw
  unfold Chains.unitLeft
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  rw [← MonoidalCategory.comp_whiskerRight_assoc, h]

/-- **The actions of central units summing to `w` sum to the action of `w`** on every opened word. -/
theorem sum_unitLeft_wordCentral_at {ι : Type} [Fintype ι] {z : ι → R.Reg → L.K} (hz : ∀ c, R.IsCentral (z c))
    {w : R.Reg → L.K} (hw : R.IsCentral w) (hsum : ∑ c, z c = w) (Y : WordCat laws) :
    ∑ c, Chains.unitLeft (wordCentral laws (hz c)) Y = Chains.unitLeft (wordCentral laws hw) Y := by
  have h1 : ∀ c, Chains.unitLeft (wordCentral laws (hz c)) Y = wordRd laws (ocut R (z c) (oid laws Y.word)) := by
    intro c
    rw [wordRd_ocut laws (hz c) (obimod_oid laws Y.word), wordRd_oid]
    exact (Category.comp_id _).symm
  have hb : ∀ c, R.OBimod laws (ocut R (z c) (oid laws Y.word)) := fun c => obimod_ocut (hz c) (obimod_oid laws _)
  have hs := obimod_finset_sum Finset.univ _ hb
  have key : wordRd laws (∑ c, ocut R (z c) (oid laws Y.word)) =
      ∑ c, wordRd laws (ocut R (z c) (oid laws Y.word)) := by
    rw [wordRd_eq laws hs, Finset.sum_congr rfl (fun c _ => wordRd_eq laws (hb c))]
    exact openedHom_finset_sum Finset.univ _ hb hs
  rw [Finset.sum_congr rfl (fun c _ => h1 c), ← key, ← ocut_sum_left z (oid laws Y.word) Finset.univ, hsum,
    wordRd_ocut laws hw (obimod_oid laws _), wordRd_oid, Category.comp_id]

/-- **Two maps absorbing the cut by `w` agree when they agree after the cut of every position**, the positions
summing to `w`. -/
theorem eq_of_unitLeft_cuts_absorb {ι : Type} [Fintype ι] {z : ι → R.Reg → L.K} (hz : ∀ c, R.IsCentral (z c))
    {w : R.Reg → L.K} (hw : R.IsCentral w) (hsum : ∑ c, z c = w) {Y Z : WordCat laws} {f g : Y ⟶ Z}
    (hf : Chains.unitLeft (wordCentral laws hw) Y ≫ f = f) (hg : Chains.unitLeft (wordCentral laws hw) Y ≫ g = g)
    (h : ∀ c, Chains.unitLeft (wordCentral laws (hz c)) Y ≫ f = Chains.unitLeft (wordCentral laws (hz c)) Y ≫ g) :
    f = g := by
  rw [← hf, ← hg, ← sum_unitLeft_wordCentral_at hz hw hsum Y, Preadditive.sum_comp, Preadditive.sum_comp]
  exact Finset.sum_congr rfl fun c _ => h c

namespace RecordVacua

variable {X : RecordVacua laws}

/-- **A vacuum passing a map passes it after a cut passing every letter.** -/
theorem vpasses_unitLeft {w : R.Reg → L.K} (hw : R.LetterCentral laws w) (hww : R.prod w w = w) (v : X.V)
    {u u' : List (Fin R.letters)} {g : (⟨u⟩ : WordCat laws) ⟶ ⟨u'⟩} (hg : X.VPasses v g) :
    X.VPasses v (Chains.unitLeft (wordCentral laws hw.1) _ ≫ g) := by
  have hκ := centralCutFamily_wordCentral hw hww
  unfold VPasses at hg ⊢
  rw [MonoidalCategory.whiskerLeft_comp, ← hκ.tensor_right, Category.assoc, hg, ← Category.assoc,
    hκ.natural, Category.assoc, MonoidalCategory.comp_whiskerRight, ← hκ.tensor_left]

namespace ExteriorActions

variable {p : ℕ} {base : Fin p → Fin R.letters} {rd : R.PieceReaders base}
  {ty : Fin p → X.WT} {x y : Fin p → Fin R.letters} {φ : ∀ a, R.OMap [base a] [x a, y a]}
  {μL : ∀ a, R.OMap (X.host (ty a).1 ++ [x a, y a]) [x a, y a]}
  {μR : ∀ a, R.OMap ([x a, y a] ++ X.host (ty a).1) [x a, y a]}
  {ι : Type} [Fintype ι] {z : ι → R.Reg → L.K}

open scoped Notation.Ho Notation.Po Notation.bo_Φ_etc Notation.Θ_ML_etc

set_option hygiene false in
local notation "ML'" a:max => (wordRd laws (ocut R w (μL a)) : Ho a ⊗ Po a ⟶ Po a)

set_option hygiene false in
local notation "MR'" a:max => (wordRd laws (ocut R w (μR a)) : Po a ⊗ Ho a ⟶ Po a)

open scoped Notation.Pc Notation.κf_whole

set_option hygiene false in
local notation "κw" => Chains.unitLeft (wordCentral laws hw.1)

/-- **The laws of the pair actions cut by `w` from carriers at positions summing to `w`** (Lemmas 15.16 and 15.17): at
central idempotents `z_c` below `w` passing every letter and summing to `w`, `w` itself passing
every letter, with an idempotent reader below `w`, carriers of the uncut actions at the positions read by them, the
carried reader a carrier map, and every vacuum passing the reading and the actions, the actions cut by `w` satisfy the
laws of the pair actions. -/
theorem PairLaws.of_carriers_at (hX : X.RecordLaws) (hzl : ∀ c, R.LetterCentral laws (z c))
    (hzz : ∀ c, R.prod (z c) (z c) = z c) {w : R.Reg → L.K} (hw : R.LetterCentral laws w) (hww : R.prod w w = w)
    (hsum : ∑ c, z c = w) (hzw : ∀ c, R.prod (z c) w = z c)
    (h_obimod_rd : ∀ a, R.OBimod laws (rd a)) (h_rdw : ∀ a, ocut R w (rd a) = rd a)
    (h_obimod_φ : ∀ a, R.OBimod laws (φ a))
    (h_obimod_μL : ∀ a, R.OBimod laws (μL a))
    (h_obimod_μR : ∀ a, R.OBimod laws (μR a))
    (h_rd_idem : ∀ a, ocomp laws (rd a) (rd a) = rd a)
    (h_readers : X.Readers rd)
    (h_inc : ∀ a, ocut R (X.z (ty a).1 (ty a).2.2.2) (rd a) = rd a)
    (h_iso : ∀ a, ocomp laws (oadj laws (φ a)) (φ a) = oid laws [base a])
    (p_φ : ∀ a v, X.VPasses v (Φ a))
    (p_μL : ∀ a v, X.VPasses v (u := X.host (ty a).1 ++ [x a, y a]) (u' := [x a, y a]) (ML a))
    (p_μR : ∀ a v, X.VPasses v (u := [x a, y a] ++ X.host (ty a).1) (u' := [x a, y a]) (MR a))
    (K : ι → ∀ a, PairCarrier (Po a)) (ρL : ∀ c a, (Ho a) ⟶ (K c a).BL) (ρR : ∀ c a, (Ho a) ⟶ (K c a).BR)
    (hK : ∀ c a, (K c a).LawsAt (κf c))
    (hread : ∀ c a, (K c a).Reads (κf c) (ML a) (MR a) (ExteriorActions.rMop X (ty a).1 (ty a).2.1)
      (ExteriorActions.rMop X (ty a).1 (ty a).2.2.1) (X.rU (ty a).1 ≫ X.rQ (ty a).1 (ty a).2.1)
      (X.rU (ty a).1 ≫ X.rQ (ty a).1 (ty a).2.2.1) (X.rQ (ty a).1 (ty a).2.1) (X.rQ (ty a).1 (ty a).2.2.1)
      (ρL c a) (ρR c a))
    (hpc : ∀ c a, (K c a).ReaderMap (κf c) (Pc a)) :
    PairLaws rd ty φ (fun a => ocut R w (μL a)) (fun a => ocut R w (μR a)) := by
  have hY := vacuaOfLaws_laws hX
  have hκ : ∀ c, CentralCutFamily (κf c) := fun c => centralCutFamily_wordCentral (hzl c) (hzz c)
  have hκw := centralCutFamily_wordCentral hw hww
  have hz : ∀ c, R.IsCentral (z c) := fun c => (hzl c).1
  have eL : ∀ a, (ML' a) = κw (Ho a ⊗ Po a) ≫ ML a := fun a => wordRd_ocut laws hw.1 (h_obimod_μL a)
  have eR : ∀ a, (MR' a) = κw (Po a ⊗ Ho a) ≫ MR a := fun a => wordRd_ocut laws hw.1 (h_obimod_μR a)
  have kcw : ∀ c (Y : WordCat laws), Chains.unitLeft (wordCentral laws (hzl c).1) Y ≫ κw Y =
      Chains.unitLeft (wordCentral laws (hzl c).1) Y := fun c Y => by
    rw [Chains.unitLeft_natural]
    exact unitLeft_wordCentral_comp_of_le hw.1 (hz c) (hzw c) Y
  have aL : ∀ a, κw (Ho a ⊗ Po a) ≫ (ML' a) = ML' a := fun a => by rw [eL, ← Category.assoc, hκw.idem]
  have aR : ∀ a, κw (Po a ⊗ Ho a) ≫ (MR' a) = MR' a := fun a => by rw [eR, ← Category.assoc, hκw.idem]
  have aΘ : ∀ a, κw (bo a) ≫ Θ a = Θ a := fun a => by
    have h := wordRd_ocut laws hw.1 (h_obimod_rd a)
    rw [h_rdw a] at h
    exact h.symm
  have absL : ∀ {Y Z W : WordCat laws} (G : Y ⟶ Z) (M : Z ⟶ W), κw Z ≫ M = M → κw Y ≫ G ≫ M = G ≫ M :=
    fun G M h => by rw [← Category.assoc, hκw.natural G, Category.assoc, h]
  have hread' : ∀ c a, (K c a).Reads (κf c) (ML' a) (MR' a) (ExteriorActions.rMop X (ty a).1 (ty a).2.1)
      (ExteriorActions.rMop X (ty a).1 (ty a).2.2.1) (X.rU (ty a).1 ≫ X.rQ (ty a).1 (ty a).2.1)
      (X.rU (ty a).1 ≫ X.rQ (ty a).1 (ty a).2.2.1) (X.rQ (ty a).1 (ty a).2.1) (X.rQ (ty a).1 (ty a).2.2.1)
      (ρL c a) (ρR c a) := fun c a =>
    { hread c a with
      fac_left := by rw [eL, ← Category.assoc, kcw]; exact (hread c a).fac_left
      fac_right := by rw [eR, ← Category.assoc, kcw]; exact (hread c a).fac_right }
  have hphi : ∀ a, Φ a ≫ Φd a = 𝟙 (bo a) := fun a => by
    have h := congrArg (wordRd laws) (h_iso a)
    rwa [wordRd_ocomp laws (h_obimod_φ a) (obimod_oadj laws (h_obimod_φ a)), wordRd_oid] at h
  have E := fun {Y Z : WordCat laws} {f g : Y ⟶ Z} => eq_of_unitLeft_cuts_absorb (laws := laws) hz hw.1 hsum
    (f := f) (g := g)
  have hc_l : ∀ a, (X.rQ (ty a).1 (ty a).2.1 ▷ Po a) ≫ ML' a = ML' a := fun a =>
    E (absL _ (ML' a) (aL a)) (aL a) fun c => (hread' c a).cut_left' (hκ c)
  have hcR : ∀ a, (Po a ◁ X.rQ (ty a).1 (ty a).2.2.1) ≫ MR' a = MR' a := fun a =>
    E (absL _ (MR' a) (aR a)) (aR a) fun c => (hread' c a).cut_right' (hκ c)
  have heL : ∀ a, (X.rE (ty a).1 ▷ Po a) ≫ ML' a = ML' a := fun a => by
    rw [← hc_l a, ← Category.assoc, ← MonoidalCategory.comp_whiskerRight, e_wQ hY]
  have heR : ∀ a, (Po a ◁ X.rE (ty a).1) ≫ MR' a = MR' a := fun a => by
    rw [← hcR a, ← Category.assoc, ← MonoidalCategory.whiskerLeft_comp, e_wQ hY]
  have h1 : ∀ v c, wcable laws (X.rE v) (fun c => X.rP v c) [c] = X.rP v c := fun v c =>
    ExteriorActions.wcable_one_letter hX v c
  have pL : ∀ a v, X.VPasses v (u := X.host (ty a).1 ++ [x a, y a]) (u' := [x a, y a]) (ML' a) := fun a v => by
    rw [eL]; exact vpasses_unitLeft hw hww v (p_μL a v)
  have pR : ∀ a v, X.VPasses v (u := [x a, y a] ++ X.host (ty a).1) (u' := [x a, y a]) (MR' a) := fun a v => by
    rw [eR]; exact vpasses_unitLeft hw hww v (p_μR a v)
  have gL : ∀ a, κw _ ≫ (α_ (Ho a) (Ho a) (Po a)).hom ≫ (Ho a ◁ ML' a) ≫ ML' a =
      (α_ (Ho a) (Ho a) (Po a)).hom ≫ (Ho a ◁ ML' a) ≫ ML' a := fun a => by
    have h := absL ((α_ (Ho a) (Ho a) (Po a)).hom ≫ (Ho a ◁ ML' a)) (ML' a) (aL a)
    simpa only [Category.assoc] using h
  have gR : ∀ a, κw _ ≫ (α_ (Po a) (Ho a) (Ho a)).inv ≫ (MR' a ▷ Ho a) ≫ MR' a =
      (α_ (Po a) (Ho a) (Ho a)).inv ≫ (MR' a ▷ Ho a) ≫ MR' a := fun a => by
    have h := absL ((α_ (Po a) (Ho a) (Ho a)).inv ≫ (MR' a ▷ Ho a)) (MR' a) (aR a)
    simpa only [Category.assoc] using h
  have gC : ∀ a, κw _ ≫ (α_ (Ho a) (Po a) (Ho a)).hom ≫ (Ho a ◁ MR' a) ≫ ML' a =
      (α_ (Ho a) (Po a) (Ho a)).hom ≫ (Ho a ◁ MR' a) ≫ ML' a := fun a => by
    have h := absL ((α_ (Ho a) (Po a) (Ho a)).hom ≫ (Ho a ◁ MR' a)) (ML' a) (aL a)
    simpa only [Category.assoc] using h
  refine
    { obimod_rd := h_obimod_rd
      obimod_φ := h_obimod_φ
      obimod_μL := fun a => obimod_ocut hw.1 (h_obimod_μL a)
      obimod_μR := fun a => obimod_ocut hw.1 (h_obimod_μR a)
      rd_idem := h_rd_idem
      readers := h_readers
      inc := h_inc
      iso := h_iso
      pass_φ := fun a v => ?_
      pass_φd := fun a v => ?_
      comm_μL := fun a => E (absL _ (ML' a) (aL a)) (by rw [← Category.assoc, aL]) fun c =>
        (hread' c a).reader_left (hκ c) (hpc c a)
      comm_μR := fun a => E (absL _ (MR' a) (aR a)) (by rw [← Category.assoc, aR]) fun c =>
        (hread' c a).reader_right (hκ c) (hpc c a)
      mul_μL := fun a => E (absL _ (ML' a) (aL a)) (gL a) fun c => (hread' c a).mul_left' (hκ c) (hK c a)
      mul_μR := fun a => E (absL _ (MR' a) (aR a)) (gR a) fun c => (hread' c a).mul_right' (hκ c) (hK c a)
      cut_μL := hc_l
      cut_μR := hcR
      unit_μL := fun a => E ?_ (aΘ a) fun c => ?_
      unit_μR := fun a => E ?_ (aΘ a) fun c => ?_
      comm := fun a => E (absL _ (MR' a) (aR a)) (gC a) fun c => (hread' c a).comm' (hκ c) (hK c a)
      pass_μL := fun a v => pass_left_of_vpasses hX v (ty a).1 (pL a v) (heL a)
      pass_μR := fun a v => pass_right_of_vpasses hX v (ty a).1 (pR a v) (heR a) }
  · have h := p_φ a v
    unfold VPasses at h
    rw [h1] at h
    exact h
  · have h := vpasses_oadj hX (h_obimod_φ a) (p_φ a v)
    unfold VPasses at h
    rw [h1] at h
    exact h
  · simpa only [Category.assoc] using absL (Φ a ≫ ((λ_ (Po a)).inv ≫
      ((X.rU (ty a).1 ≫ X.rQ (ty a).1 (ty a).2.1) ▷ Po a) ≫ ML' a) ≫ Φd a) _ (aΘ a)
  · have hu := (hread' c a).unit_left' (hκ c) (hpc c a)
    have hrl := (hκ c).pre' ((hread' c a).reader_left (hκ c) (hpc c a)).symm
      ((λ_ (Po a)).inv ≫ ((X.rU (ty a).1 ≫ X.rQ (ty a).1 (ty a).2.1) ▷ Po a))
    refine (hκ c).read_of_piece (Φ a) (Φd a) (Θ a) _ (hphi a) ?_ ?_
    · simp only [Category.assoc] at hrl ⊢
      rw [hrl, ← MonoidalCategory.whisker_exchange_assoc, ← leftUnitor_inv_naturality_assoc]
      simp only [Category.assoc]
    · simpa only [Category.assoc] using hu
  · simpa only [Category.assoc] using absL (Φ a ≫ ((ρ_ (Po a)).inv ≫
      (Po a ◁ (X.rU (ty a).1 ≫ X.rQ (ty a).1 (ty a).2.2.1)) ≫ MR' a) ≫ Φd a) _ (aΘ a)
  · have hu := (hread' c a).unit_right' (hκ c) (hpc c a)
    have hrr := (hκ c).pre' ((hread' c a).reader_right (hκ c) (hpc c a)).symm
      ((ρ_ (Po a)).inv ≫ (Po a ◁ (X.rU (ty a).1 ≫ X.rQ (ty a).1 (ty a).2.2.1)))
    refine (hκ c).read_of_piece (Φ a) (Φd a) (Θ a) _ (hphi a) ?_ ?_
    · simp only [Category.assoc] at hrr ⊢
      rw [hrr, MonoidalCategory.whisker_exchange_assoc, ← rightUnitor_inv_naturality_assoc]
      simp only [Category.assoc]
    · simpa only [Category.assoc] using hu

end ExteriorActions

end RecordVacua

namespace RecordVacua

namespace ExteriorActions

variable {X : RecordVacua laws} {p : ℕ} {base : Fin p → Fin R.letters} {d : Fin R.letters}
  {hdd : R.dual (R.dual d) = d} {ξ : L.K} {hH : ∀ v, X.host v = [d, R.dual d, d, R.dual d, d, R.dual d, d, R.dual d]}
  {ty : Fin p → X.WT} {s : Fin p → Bool} {φf : ∀ a, R.OMap [base a] [fusedX R d (s a), fusedY R d (s a)]}

open scoped Notation.Pf_Φf Notation.Ho Notation.MLf_MRf Notation.κf_whole

/-- A reader below `w` absorbs the cut by `w` of a map before the reading. -/
theorem ocomp_reader_cut {rd : R.PieceReaders base} {x y : Fin p → Fin R.letters}
    {φ : ∀ a, R.OMap [base a] [x a, y a]} {w : R.Reg → L.K} (hw : R.IsCentral w)
    (hrdb : ∀ a, R.OBimod laws (rd a)) (hrdw : ∀ a, ocut R w (rd a) = rd a) (hφ : ∀ a, R.OBimod laws (φ a))
    {u : List (Fin R.letters)} (a : Fin p) (g : R.OMap u [x a, y a]) :
    ocomp laws (rd a) (ocomp laws (oadj laws (φ a)) (ocut R w g)) =
      ocomp laws (rd a) (ocomp laws (oadj laws (φ a)) g) := by
  have hφd := obimod_oadj laws (hφ a)
  rw [ocomp_ocut_right laws hw _ _ hφd.1 hφd.2.1, ocomp_ocut_right laws hw _ _ (hrdb a).1 (hrdb a).2.1,
    ocut_ocomp, hrdw a]

/-- **The pair actions on a reader below `w` agree with the pair actions cut by `w`.** -/
theorem ofPairs_cut_reader_eq {rd : R.PieceReaders base} {x y : Fin p → Fin R.letters}
    {φ : ∀ a, R.OMap [base a] [x a, y a]} {μL : ∀ a, R.OMap (X.host (ty a).1 ++ [x a, y a]) [x a, y a]}
    {μR : ∀ a, R.OMap ([x a, y a] ++ X.host (ty a).1) [x a, y a]} {w : R.Reg → L.K} (hw : R.IsCentral w)
    (hrdb : ∀ a, R.OBimod laws (rd a)) (hrdw : ∀ a, ocut R w (rd a) = rd a) (hφ : ∀ a, R.OBimod laws (φ a)) :
    ofPairs X rd ty φ μL μR = ofPairs X rd ty φ (fun a => ocut R w (μL a)) (fun a => ocut R w (μR a)) := by
  have hl : ∀ a, ocomp laws (rd a) (ocomp laws (oadj laws (φ a))
      (ocomp laws (ocut R w (μL a)) (otensor laws (oid laws (X.host (ty a).1)) (φ a)))) =
      ocomp laws (rd a) (ocomp laws (oadj laws (φ a))
      (ocomp laws (μL a) (otensor laws (oid laws (X.host (ty a).1)) (φ a)))) := fun a => by
    rw [← ocut_ocomp, ocomp_reader_cut hw hrdb hrdw hφ]
  have hr : ∀ a, ocomp laws (rd a) (ocomp laws (oadj laws (φ a))
      (ocomp laws (ocut R w (μR a)) (otensor laws (φ a) (oid laws (X.host (ty a).1))))) =
      ocomp laws (rd a) (ocomp laws (oadj laws (φ a))
      (ocomp laws (μR a) (otensor laws (φ a) (oid laws (X.host (ty a).1))))) := fun a => by
    rw [← ocut_ocomp, ocomp_reader_cut hw hrdb hrdw hφ]
  unfold ofPairs
  simp only [hl, hr]

end ExteriorActions

end RecordVacua

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
