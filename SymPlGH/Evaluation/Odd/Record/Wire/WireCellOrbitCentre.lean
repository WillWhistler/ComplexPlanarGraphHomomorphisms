module

public import SymPlGH.Evaluation.Odd.Record.Wire.WireCellOrbitLaws
public import SymPlGH.Evaluation.Odd.Record.Wire.Notation

@[expose] public section

attribute [local simp] Function.swap

/-!
# The centre of the host of the cell at the positions of an orbit of slot pairs

Lemmas 13.27, 15.16 and 15.17.

The separability map `m (1 ⊗ s m) (η m^† ⊗ 1)` of a product, a unit and a self-crossing of opened maps is an opened
map (`sepMorO`), read on the opened words as the separability morphism of the readings (`wordRd_sepMorO`), and carried
by the slot twists (`otwist_sepMorO`). So at every position of a slot orbit the projection onto the centre of the host
of the cell is self-adjoint and its column `m^† (1 ⊗ Z) m` is `d_B⁻¹ e` when they are at the base
(`ofOrbit_centre_adjoint`, `ofOrbit_centre_column`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Symmetric (sepMorW)

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} (laws : R.Laws) {h : List (Fin R.letters)}

/-- **The separability map of opened maps**: for a product `M`, a unit `U` and a self-crossing `X` of a host word,
`M (1 ⊗ M X) (M^† U ⊗ 1)`, along the reassociation of the juxtaposed words. -/
def sepMorO (M : R.OMap (h ++ h) h) (U : R.OMap [] h) (X : R.OMap (h ++ h) (h ++ h)) : R.OMap h h :=
  ocomp laws M (ocomp laws (otensor laws (oid laws h) (ocomp laws M X))
    (ocast R (List.nil_append h) (List.append_assoc h h h) (otensor laws (ocomp laws (oadj laws M) U) (oid laws h))))

/-- **The column of the separability map**: `M (1 ⊗ S) M^†`. -/
def sepColO (M : R.OMap (h ++ h) h) (S : R.OMap h h) : R.OMap h h :=
  ocomp laws M (ocomp laws (otensor laws (oid laws h) S) (oadj laws M))

variable {laws} {M : R.OMap (h ++ h) h} {U : R.OMap [] h} {X : R.OMap (h ++ h) (h ++ h)}

/-- The separability map of bimodule maps is a bimodule map. -/
theorem obimod_sepMorO (hM : R.OBimod laws M) (hU : R.OBimod laws U) (hX : R.OBimod laws X) :
    R.OBimod laws (sepMorO laws M U X) :=
  obimod_ocomp hM (obimod_ocomp (obimod_otensor (obimod_oid laws h) (obimod_ocomp hM hX))
    (obimod_ocast _ _ (obimod_otensor (obimod_ocomp (obimod_oadj laws hM) hU) (obimod_oid laws h))))

/-- The separability column map of bimodule maps is a bimodule map. -/
theorem obimod_sepColO {S : R.OMap h h} (hM : R.OBimod laws M) (hS : R.OBimod laws S) :
    R.OBimod laws (sepColO laws M S) :=
  obimod_ocomp hM (obimod_ocomp (obimod_otensor (obimod_oid laws h) hS) (obimod_oadj laws hM))

/-- **The reading of the separability map of opened maps is the separability morphism of the readings.** -/
theorem wordRd_sepMorO (hM : R.OBimod laws M) (hU : R.OBimod laws U) (hX : R.OBimod laws X) :
    wordRd laws (sepMorO laws M U X) = sepMorW (wordDagger laws) (wordRd laws M) (wordRd laws U) (wordRd laws X) := by
  have hA := obimod_ocomp (obimod_oadj laws hM) hU
  unfold sepMorO
  rw [wordRd_ocomp laws (obimod_ocomp (obimod_otensor (obimod_oid laws h) (obimod_ocomp hM hX))
      (obimod_ocast _ _ (obimod_otensor hA (obimod_oid laws h)))) hM,
    wordRd_ocomp laws (obimod_ocast _ _ (obimod_otensor hA (obimod_oid laws h)))
      (obimod_otensor (obimod_oid laws h) (obimod_ocomp hM hX)),
    wordRd_ocast, wordRd_otensor laws hA (obimod_oid laws h), wordRd_otensor laws (obimod_oid laws h)
      (obimod_ocomp hM hX), wordRd_ocomp laws hU (obimod_oadj laws hM), wordRd_oadj laws hM, wordRd_oid,
    wordRd_ocomp laws hX hM, MonoidalCategory.tensorHom_id, MonoidalCategory.id_tensorHom]
  unfold sepMorW
  simp only [Category.assoc]
  rfl

/-- **The reading of the column of an opened map.** -/
theorem wordRd_sepColO {S : R.OMap h h} (hM : R.OBimod laws M) (hS : R.OBimod laws S) :
    wordRd laws (sepColO laws M S) =
      (wordDagger laws).adjoint (wordRd laws M) ≫ ((⟨h⟩ : WordCat laws) ◁ wordRd laws S) ≫ wordRd laws M := by
  unfold sepColO
  rw [wordRd_ocomp laws (obimod_ocomp (obimod_otensor (obimod_oid laws h) hS) (obimod_oadj laws hM)) hM,
    wordRd_ocomp laws (obimod_oadj laws hM) (obimod_otensor (obimod_oid laws h) hS), wordRd_oadj laws hM,
    wordRd_otensor laws (obimod_oid laws h) hS, wordRd_oid, MonoidalCategory.id_tensorHom, Category.assoc]

variable (laws) in
/-- **The slot twist of the separability map** is the separability map of the twists. -/
theorem otwist_sepMorO (g : R.Perms) (hM : R.LeftLinear M) :
    otwist laws g (sepMorO laws M U X) = sepMorO laws (otwist laws g M) (otwist laws g U) (otwist laws g X) := by
  unfold sepMorO
  rw [otwist_ocomp laws g hM, otwist_ocomp laws g (leftLinear_otensor laws _ _), otwist_otensor, otwist_oid,
    otwist_ocomp laws g hM, otwist_ocast, otwist_otensor, otwist_oid, otwist_ocomp laws g (leftLinear_oadj laws _),
    otwist_oadj]

variable (laws) in
/-- **The slot twist of the column.** -/
theorem otwist_sepColO (g : R.Perms) {S : R.OMap h h} (hM : R.LeftLinear M) :
    otwist laws g (sepColO laws M S) = sepColO laws (otwist laws g M) (otwist laws g S) := by
  unfold sepColO
  rw [otwist_ocomp laws g hM, otwist_ocomp laws g (leftLinear_otensor laws _ _), otwist_otensor, otwist_oid,
    otwist_oadj]

/-! ### The centre at the positions of a slot orbit -/

variable (laws) (O : SlotOrbit R) {ι : Type} (A : LabelAction R ι)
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

/-- **The separability morphism at a position is the reading of the twist of the separability map at the base.** -/
theorem ofOrbit_sepMorW (v : O.V) :
    sepMorW (wordDagger laws) ((Cw).vacua.rM v) ((Cw).vacua.rU v) ((Cw).vacua.rX v v) =
      wordRd laws (otwist laws (O.shift v) (sepMorO laws mul₀ unit₀ (X₀))) := by
  have hrX : (Cw).vacua.rX v v = wordRd laws (O.mapAt laws (X₀) v) :=
    congrArg (wordRd laws) (ofOrbit_vcross_self laws O A he hm hu hp hX hcd hQs z_central z_star z_idem z_letter
      root_spec hstabm hstabc hstabs slot_z inc_surj v)
  rw [hrX, otwist_sepMorO laws _ hm.1, wordRd_sepMorO (obimod_otwist laws _ hm) (obimod_otwist laws _ hu)
    (obimod_otwist laws _ hX)]
  rfl

/-- **The projection onto the centre is self-adjoint at every position when it is at the base** (Lemma 15.17). -/
theorem ofOrbit_centre_adjoint
    (hca₀ : (wordDagger laws).adjoint (sepMorW (wordDagger laws) (wordRd laws mul₀) (wordRd laws unit₀)
      (wordRd laws (X₀))) = sepMorW (wordDagger laws) (wordRd laws mul₀) (wordRd laws unit₀) (wordRd laws (X₀)))
    (v : O.V) :
    (wordDagger laws).adjoint (sepMorW (wordDagger laws) ((Cw).vacua.rM v) ((Cw).vacua.rU v) ((Cw).vacua.rX v v)) =
      sepMorW (wordDagger laws) ((Cw).vacua.rM v) ((Cw).vacua.rU v) ((Cw).vacua.rX v v) := by
  have hS := obimod_sepMorO hm hu hX
  have h₀ : oadj laws (sepMorO laws mul₀ unit₀ (X₀)) = sepMorO laws mul₀ unit₀ (X₀) := by
    refine wordRd_injective laws (obimod_oadj laws hS) hS ?_
    rw [wordRd_oadj laws hS, wordRd_sepMorO hm hu hX]
    exact hca₀
  have e1 := congrArg (wordRd laws) (show oadj laws (otwist laws (O.shift v) (sepMorO laws mul₀ unit₀ (X₀))) =
      otwist laws (O.shift v) (sepMorO laws mul₀ unit₀ (X₀)) by rw [← otwist_oadj, h₀])
  rw [wordRd_oadj laws (obimod_otwist laws _ hS)] at e1
  rw [ofOrbit_sepMorW laws O A he hm hu hp hX hcd hQs z_central z_star z_idem z_letter root_spec hstabm hstabc
    hstabs slot_z inc_surj v]
  exact e1

/-- **The column of the centre is `d_B⁻¹ e` at every position when it is at the base** (Lemma 15.17). -/
theorem ofOrbit_centre_column
    (hcc₀ : (wordDagger laws).adjoint (wordRd laws mul₀) ≫ ((⟨h⟩ : WordCat laws) ◁ sepMorW (wordDagger laws)
      (wordRd laws mul₀) (wordRd laws unit₀) (wordRd laws (X₀))) ≫ wordRd laws mul₀ =
        (((dB : ℝ) : ℂ))⁻¹ • wordRd laws e₀)
    (v : O.V) :
    (wordDagger laws).adjoint ((Cw).vacua.rM v) ≫ ((Cw).vacua.rH v ◁ sepMorW (wordDagger laws)
      ((Cw).vacua.rM v) ((Cw).vacua.rU v) ((Cw).vacua.rX v v)) ≫ (Cw).vacua.rM v =
        (((dB : ℝ) : ℂ))⁻¹ • (Cw).vacua.rE v := by
  have hS := obimod_sepMorO hm hu hX
  have hC := obimod_sepColO hm hS
  have hemb : L.complexEmbedding ((dB : L.K)⁻¹) = (((dB : ℝ) : ℂ))⁻¹ := by
    rw [map_inv₀, map_natCast, Complex.ofReal_natCast]
  have h₀ : sepColO laws mul₀ (sepMorO laws mul₀ unit₀ (X₀)) = (dB : L.K)⁻¹ • e₀ := by
    refine wordRd_injective laws hC (obimod_smul _ he) ?_
    rw [wordRd_sepColO hm hS, wordRd_sepMorO hm hu hX, wordRd_smul laws _ he (obimod_smul _ he), hemb]
    exact hcc₀
  rw [ofOrbit_sepMorW laws O A he hm hu hp hX hcd hQs z_central z_star z_idem z_letter root_spec hstabm hstabc
    hstabs slot_z inc_surj v]
  have hmv : R.OBimod laws (otwist laws (O.shift v) mul₀) := obimod_otwist laws _ hm
  have hSv : R.OBimod laws (otwist laws (O.shift v) (sepMorO laws mul₀ unit₀ (X₀))) := obimod_otwist laws _ hS
  have e1 := wordRd_sepColO hmv hSv
  rw [← otwist_sepColO laws _ hm.1, h₀, otwist_smul, wordRd_smul laws _ (obimod_otwist laws _ he)
    (obimod_smul _ (obimod_otwist laws _ he)), hemb] at e1
  exact e1.symm

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
