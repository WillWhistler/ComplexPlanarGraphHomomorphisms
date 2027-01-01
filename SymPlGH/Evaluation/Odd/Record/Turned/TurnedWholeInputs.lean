module

public import SymPlGH.Evaluation.Odd.Record.Turned.TurnedLetterLaws
public import SymPlGH.Evaluation.Odd.Chains.WireLetterTurnedRight
public import SymPlGH.Evaluation.Odd.Record.Whole.WholeLiftVacuaSlots

@[expose] public section

attribute [local simp] Function.swap

/-!
# The inputs of the whole turned laws at a vacuum from laws of opened maps (Lemma 15.17)

Lemmas 15.16 and 15.17 (the crossed product; one module law of the whole host serves every block), Lemma 13.27
(the maps at a position are the slot twists of the maps at the base).

For a vacuum whose host word is four pairs `[d, dᵛ]`, read as two blocks `[d, dᵛ, d, dᵛ]`:

* `RecordVacua.selfMul_rE`, `RecordVacua.rE_selfMul`: the braided-opposite product `rX ≫ rM` of a vacuum absorbs its
  projection on the right and on both sides on the left;
* `RecordDatum.ocrossedMul`, `RecordDatum.otensorAct`, `RecordDatum.otensorActR`: the crossed product of two
  products and the actions of two blocks by two actions, as opened maps; on the opened words they are
  `Chains.crossedMul`, `Chains.tensorAct` and `Chains.tensorActR` (`wordRd_ocrossedMul`, `wordRd_otensorAct`,
  `wordRd_otensorActR`);
* `RecordDatum.OCrossedHostLaw`, `RecordDatum.OLeftModLaw`, `RecordDatum.ORightModLaw`: **the braided-opposite product
  of the host is a scaled crossed product of the blocks**, and the left and right module laws, as equations of opened
  maps; they are equivalent to the equations on the opened words and carried by every slot twist;
* `RecordVacua.wholeTurnedInputs_of_laws`: **at a vacuum, these laws give the five inputs of the whole turned laws**:
  the crossed product through the identification of the host with the two blocks, the two absorptions of the
  projection, and the module laws of the turned actions of the two blocks on `d` and on `dᵛ`;
  `RecordVacua.wholeTurnedInputs_of_twist`: the same at a vacuum whose data are the slot twists of data satisfying
  the laws, the block data through `BlockLetterActs.turnD_eq_otwist` and `BlockLetterActs.turnDv_eq_otwist`.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Chains
open PlanarCounting.Statement (ExactFieldPresentation)

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} (laws : R.Laws)

/-! ### Crossed products and actions of two blocks as opened maps -/

section Opened

variable {a b p : List (Fin R.letters)}

/-- **The crossed product of two products of opened maps through a passage** `κ` of the second word past the first:
the second letter group of the first factor passes the first of the second, then the products act. -/
def ocrossedMul (κ : R.OMap (b ++ a) (a ++ b)) (m₁ : R.OMap (a ++ a) a) (m₂ : R.OMap (b ++ b) b) :
    R.OMap ((a ++ b) ++ (a ++ b)) (a ++ b) :=
  ocomp laws (otensor laws m₁ m₂)
    (ocast R (by simp only [List.append_assoc]) (by simp only [List.append_assoc])
      (otensor laws (oid laws a) (otensor laws κ (oid laws b))))

/-- **The left action of two words by two left actions**, the second word first. -/
def otensorAct (t₁ : R.OMap (a ++ p) p) (t₂ : R.OMap (b ++ p) p) : R.OMap ((a ++ b) ++ p) p :=
  ocomp laws t₁ (ocast R (List.append_assoc a b p).symm rfl (otensor laws (oid laws a) t₂))

/-- **The right action of two words by two right actions**, the first word first. -/
def otensorActR (t₁ : R.OMap (p ++ a) p) (t₂ : R.OMap (p ++ b) p) : R.OMap (p ++ (a ++ b)) p :=
  ocomp laws t₂ (ocast R (List.append_assoc p a b) rfl (otensor laws t₁ (oid laws b)))

/-- **The left module law of opened maps**: `T` is a left action of the product `M`. -/
def OLeftModLaw (M : R.OMap (a ++ a) a) (T : R.OMap (a ++ p) p) : Prop :=
  ocomp laws T (otensor laws M (oid laws p)) =
    ocomp laws T (ocast R (List.append_assoc a a p).symm rfl (otensor laws (oid laws a) T))

/-- **The right module law of opened maps**: `T` is a right action of the product `M`. -/
def ORightModLaw (M : R.OMap (a ++ a) a) (T : R.OMap (p ++ a) p) : Prop :=
  ocomp laws T (otensor laws (oid laws p) M) =
    ocomp laws T (ocast R (List.append_assoc p a a) rfl (otensor laws T (oid laws a)))

/-- **The braided-opposite product of a host is a scaled crossed product of two words**: on a host word `h = a ++ b`
with projection `e`, product `mul` and passages `pass`, the product after the self-crossing is `ξ` times the crossed
product of `m₁` and `m₂` through `κ`. -/
def OCrossedHostLaw {h : List (Fin R.letters)} (hH : h = a ++ b) (ξ : L.K) (e : R.OMap h h)
    (mul : R.OMap (h ++ h) h) (pass : ∀ c, R.OMap (h ++ [c]) ([c] ++ h)) (κ : R.OMap (b ++ a) (a ++ b))
    (m₁ : R.OMap (a ++ a) a) (m₂ : R.OMap (b ++ b) b) : Prop :=
  ocomp laws mul (vcrossOf laws e e pass) =
    ξ • ocast R (show (a ++ b) ++ (a ++ b) = h ++ h by rw [hH]) hH.symm (ocrossedMul laws κ m₁ m₂)

variable {laws}

/-- The crossed product of bimodule maps is a bimodule map. -/
theorem obimod_ocrossedMul {κ : R.OMap (b ++ a) (a ++ b)} {m₁ : R.OMap (a ++ a) a} {m₂ : R.OMap (b ++ b) b}
    (hκ : R.OBimod laws κ) (h₁ : R.OBimod laws m₁) (h₂ : R.OBimod laws m₂) :
    R.OBimod laws (ocrossedMul laws κ m₁ m₂) :=
  obimod_ocomp (obimod_otensor h₁ h₂)
    (obimod_ocast _ _ (obimod_otensor (obimod_oid laws _) (obimod_otensor hκ (obimod_oid laws _))))

/-- The tensor action of bimodule maps is a bimodule map. -/
theorem obimod_otensorAct {t₁ : R.OMap (a ++ p) p} {t₂ : R.OMap (b ++ p) p} (h₁ : R.OBimod laws t₁)
    (h₂ : R.OBimod laws t₂) : R.OBimod laws (otensorAct laws t₁ t₂) :=
  obimod_ocomp h₁ (obimod_ocast _ _ (obimod_otensor (obimod_oid laws _) h₂))

/-- The right tensor action of bimodule maps is a bimodule map. -/
theorem obimod_otensorActR {t₁ : R.OMap (p ++ a) p} {t₂ : R.OMap (p ++ b) p} (h₁ : R.OBimod laws t₁)
    (h₂ : R.OBimod laws t₂) : R.OBimod laws (otensorActR laws t₁ t₂) :=
  obimod_ocomp h₂ (obimod_ocast _ _ (obimod_otensor h₁ (obimod_oid laws _)))

/-! ### On the opened words -/

/-- **The crossed product of opened maps reads as the crossed product of the readings.** -/
theorem wordRd_ocrossedMul {κ : R.OMap (b ++ a) (a ++ b)} {m₁ : R.OMap (a ++ a) a} {m₂ : R.OMap (b ++ b) b}
    (hκ : R.OBimod laws κ) (h₁ : R.OBimod laws m₁) (h₂ : R.OBimod laws m₂) :
    wordRd laws (ocrossedMul laws κ m₁ m₂) =
      crossedMul (X₁ := (⟨a⟩ : WordCat laws)) (X₂ := ⟨b⟩) (wordRd laws κ) (wordRd laws m₁) (wordRd laws m₂) := by
  unfold ocrossedMul crossedMul
  rw [wordRd_ocomp laws (obimod_ocast _ _ (obimod_otensor (obimod_oid laws _) (obimod_otensor hκ
      (obimod_oid laws _)))) (obimod_otensor h₁ h₂), wordRd_otensor laws h₁ h₂, wordRd_ocast,
    wordRd_otensor laws (obimod_oid laws _) (obimod_otensor hκ (obimod_oid laws _)),
    wordRd_otensor laws hκ (obimod_oid laws _), wordRd_oid, wordRd_oid, MonoidalCategory.tensorHom_id,
    MonoidalCategory.id_tensorHom]
  have a1 : (α_ (⟨a⟩ : WordCat laws) ⟨b⟩ (⟨a⟩ ⊗ ⟨b⟩)).hom =
      eqToHom (WordCat.ext (List.append_assoc a b (a ++ b))) := rfl
  have a2 : (α_ (⟨b⟩ : WordCat laws) ⟨a⟩ ⟨b⟩).inv = eqToHom (WordCat.ext (List.append_assoc b a b).symm) := rfl
  have a3 : (α_ (⟨a⟩ : WordCat laws) ⟨b⟩ ⟨b⟩).hom = eqToHom (WordCat.ext (List.append_assoc a b b)) := rfl
  have a4 : (α_ (⟨a⟩ : WordCat laws) ⟨a⟩ (⟨b⟩ ⊗ ⟨b⟩)).inv =
      eqToHom (WordCat.ext (List.append_assoc a a (b ++ b)).symm) := rfl
  rw [a1, a2, a3, a4, MonoidalCategory.whiskerLeft_eqToHom, MonoidalCategory.whiskerLeft_eqToHom]
  simp only [Category.assoc, eqToHom_trans_assoc]

/-- **The action of two words by two left actions reads as `tensorAct` of the readings.** -/
theorem wordRd_otensorAct {t₁ : R.OMap (a ++ p) p} {t₂ : R.OMap (b ++ p) p} (h₁ : R.OBimod laws t₁)
    (h₂ : R.OBimod laws t₂) :
    wordRd laws (otensorAct laws t₁ t₂) =
      tensorAct (X₁ := (⟨a⟩ : WordCat laws)) (X₂ := ⟨b⟩) (P := ⟨p⟩) (wordRd laws t₁) (wordRd laws t₂) := by
  unfold otensorAct tensorAct
  rw [wordRd_ocomp laws (obimod_ocast _ _ (obimod_otensor (obimod_oid laws _) h₂)) h₁, wordRd_ocast,
    wordRd_otensor laws (obimod_oid laws _) h₂, wordRd_oid, MonoidalCategory.id_tensorHom]
  simp only [eqToHom_refl, Category.comp_id, Category.assoc]
  rfl

/-- **The action of two words by two right actions reads as `tensorActR` of the readings.** -/
theorem wordRd_otensorActR {t₁ : R.OMap (p ++ a) p} {t₂ : R.OMap (p ++ b) p} (h₁ : R.OBimod laws t₁)
    (h₂ : R.OBimod laws t₂) :
    wordRd laws (otensorActR laws t₁ t₂) =
      tensorActR (X₁ := (⟨a⟩ : WordCat laws)) (X₂ := ⟨b⟩) (P := ⟨p⟩) (wordRd laws t₁) (wordRd laws t₂) := by
  unfold otensorActR tensorActR
  rw [wordRd_ocomp laws (obimod_ocast _ _ (obimod_otensor h₁ (obimod_oid laws _))) h₂, wordRd_ocast,
    wordRd_otensor laws h₁ (obimod_oid laws _), wordRd_oid, MonoidalCategory.tensorHom_id]
  simp only [eqToHom_refl, Category.comp_id, Category.assoc]
  rfl

/-- **The left module law of opened maps is the module law of the readings.** -/
theorem oLeftModLaw_iff {M : R.OMap (a ++ a) a} {T : R.OMap (a ++ p) p} (hM : R.OBimod laws M)
    (hT : R.OBimod laws T) :
    OLeftModLaw laws M T ↔ (wordRd laws M ▷ (⟨p⟩ : WordCat laws)) ≫ wordRd laws T =
      (α_ (⟨a⟩ : WordCat laws) ⟨a⟩ ⟨p⟩).hom ≫ ((⟨a⟩ : WordCat laws) ◁ wordRd laws T) ≫ wordRd laws T := by
  have hL : wordRd laws (ocomp laws T (otensor laws M (oid laws p))) =
      (wordRd laws M ▷ (⟨p⟩ : WordCat laws)) ≫ wordRd laws T := by
    rw [wordRd_ocomp laws (obimod_otensor hM (obimod_oid laws _)) hT, wordRd_otensor laws hM (obimod_oid laws _),
      wordRd_oid, MonoidalCategory.tensorHom_id]
  have hR : wordRd laws (ocomp laws T (ocast R (List.append_assoc a a p).symm rfl
      (otensor laws (oid laws a) T))) =
      (α_ (⟨a⟩ : WordCat laws) ⟨a⟩ ⟨p⟩).hom ≫ ((⟨a⟩ : WordCat laws) ◁ wordRd laws T) ≫ wordRd laws T := by
    rw [wordRd_ocomp laws (obimod_ocast _ _ (obimod_otensor (obimod_oid laws _) hT)) hT, wordRd_ocast,
      wordRd_otensor laws (obimod_oid laws _) hT, wordRd_oid, MonoidalCategory.id_tensorHom]
    simp only [eqToHom_refl, Category.comp_id, Category.assoc]
    rfl
  constructor
  · intro h
    rw [← hL, ← hR]
    exact congrArg (wordRd laws) h
  · intro h
    refine wordRd_injective laws (obimod_ocomp hT (obimod_otensor hM (obimod_oid laws _)))
      (obimod_ocomp hT (obimod_ocast _ _ (obimod_otensor (obimod_oid laws _) hT))) ?_
    rw [hL, hR]
    exact h

/-- **The right module law of opened maps is the module law of the readings.** -/
theorem oRightModLaw_iff {M : R.OMap (a ++ a) a} {T : R.OMap (p ++ a) p} (hM : R.OBimod laws M)
    (hT : R.OBimod laws T) :
    ORightModLaw laws M T ↔ ((⟨p⟩ : WordCat laws) ◁ wordRd laws M) ≫ wordRd laws T =
      (α_ (⟨p⟩ : WordCat laws) ⟨a⟩ ⟨a⟩).inv ≫ (wordRd laws T ▷ (⟨a⟩ : WordCat laws)) ≫ wordRd laws T := by
  have hL : wordRd laws (ocomp laws T (otensor laws (oid laws p) M)) =
      ((⟨p⟩ : WordCat laws) ◁ wordRd laws M) ≫ wordRd laws T := by
    rw [wordRd_ocomp laws (obimod_otensor (obimod_oid laws _) hM) hT, wordRd_otensor laws (obimod_oid laws _) hM,
      wordRd_oid, MonoidalCategory.id_tensorHom]
  have hR : wordRd laws (ocomp laws T (ocast R (List.append_assoc p a a) rfl (otensor laws T (oid laws a)))) =
      (α_ (⟨p⟩ : WordCat laws) ⟨a⟩ ⟨a⟩).inv ≫ (wordRd laws T ▷ (⟨a⟩ : WordCat laws)) ≫ wordRd laws T := by
    rw [wordRd_ocomp laws (obimod_ocast _ _ (obimod_otensor hT (obimod_oid laws _))) hT, wordRd_ocast,
      wordRd_otensor laws hT (obimod_oid laws _), wordRd_oid, MonoidalCategory.tensorHom_id]
    simp only [eqToHom_refl, Category.comp_id, Category.assoc]
    rfl
  constructor
  · intro h
    rw [← hL, ← hR]
    exact congrArg (wordRd laws) h
  · intro h
    refine wordRd_injective laws (obimod_ocomp hT (obimod_otensor (obimod_oid laws _) hM))
      (obimod_ocomp hT (obimod_ocast _ _ (obimod_otensor hT (obimod_oid laws _)))) ?_
    rw [hL, hR]
    exact h

/-! ### Carried by the slot twists -/

/-- The twist commutes with the crossed product. -/
theorem otwist_ocrossedMul (g : R.Perms) (κ : R.OMap (b ++ a) (a ++ b)) (m₁ : R.OMap (a ++ a) a)
    (m₂ : R.OMap (b ++ b) b) :
    otwist laws g (ocrossedMul laws κ m₁ m₂) =
      ocrossedMul laws (otwist laws g κ) (otwist laws g m₁) (otwist laws g m₂) := by
  unfold ocrossedMul
  rw [otwist_ocomp laws g (leftLinear_otensor laws _ _)]
  simp only [otwist_otensor, otwist_ocast, otwist_oid]

/-- The twist commutes with the tensor action. -/
theorem otwist_otensorAct (g : R.Perms) {t₁ : R.OMap (a ++ p) p} (h₁ : R.LeftLinear t₁) (t₂ : R.OMap (b ++ p) p) :
    otwist laws g (otensorAct laws t₁ t₂) = otensorAct laws (otwist laws g t₁) (otwist laws g t₂) := by
  unfold otensorAct
  rw [otwist_ocomp laws g h₁]
  simp only [otwist_otensor, otwist_ocast, otwist_oid]

/-- The twist commutes with the right tensor action. -/
theorem otwist_otensorActR (g : R.Perms) (t₁ : R.OMap (p ++ a) p) {t₂ : R.OMap (p ++ b) p} (h₂ : R.LeftLinear t₂) :
    otwist laws g (otensorActR laws t₁ t₂) = otensorActR laws (otwist laws g t₁) (otwist laws g t₂) := by
  unfold otensorActR
  rw [otwist_ocomp laws g h₂]
  simp only [otwist_otensor, otwist_ocast, otwist_oid]

/-- **The left module law is carried by the slot twists.** -/
theorem oLeftModLaw_otwist (g : R.Perms) {M : R.OMap (a ++ a) a} {T : R.OMap (a ++ p) p} (hT : R.LeftLinear T)
    (h : OLeftModLaw laws M T) : OLeftModLaw laws (otwist laws g M) (otwist laws g T) := by
  unfold OLeftModLaw at h
  have t := congrArg (otwist laws g) h
  unfold OLeftModLaw
  rw [otwist_ocomp laws g hT, otwist_ocomp laws g hT] at t
  simpa only [otwist_otensor, otwist_ocast, otwist_oid] using t

/-- **The right module law is carried by the slot twists.** -/
theorem oRightModLaw_otwist (g : R.Perms) {M : R.OMap (a ++ a) a} {T : R.OMap (p ++ a) p} (hT : R.LeftLinear T)
    (h : ORightModLaw laws M T) : ORightModLaw laws (otwist laws g M) (otwist laws g T) := by
  unfold ORightModLaw at h
  have t := congrArg (otwist laws g) h
  unfold ORightModLaw
  rw [otwist_ocomp laws g hT, otwist_ocomp laws g hT] at t
  simpa only [otwist_otensor, otwist_ocast, otwist_oid] using t

/-- **The crossed-product law of a host is carried by the slot twists.** -/
theorem oCrossedHostLaw_otwist (g : R.Perms) {h : List (Fin R.letters)} (hH : h = a ++ b) {ξ : L.K}
    {e : R.OMap h h} {mul : R.OMap (h ++ h) h} {pass : ∀ c, R.OMap (h ++ [c]) ([c] ++ h)}
    {κ : R.OMap (b ++ a) (a ++ b)} {m₁ : R.OMap (a ++ a) a} {m₂ : R.OMap (b ++ b) b} (he : R.LeftLinear e)
    (hm : R.LeftLinear mul) (hl : OCrossedHostLaw laws hH ξ e mul pass κ m₁ m₂) :
    OCrossedHostLaw laws hH ξ (otwist laws g e) (otwist laws g mul) (fun c => otwist laws g (pass c))
      (otwist laws g κ) (otwist laws g m₁) (otwist laws g m₂) := by
  unfold OCrossedHostLaw at hl
  have t := congrArg (otwist laws g) hl
  unfold OCrossedHostLaw
  rw [otwist_ocomp laws g hm, otwist_vcrossOf laws g e pass he, otwist_smul, otwist_ocast,
    otwist_ocrossedMul] at t
  exact t

end Opened

/-! ### The block data at a position -/

private theorem otwist_rightActD_fix (g : R.Perms) (d : Fin R.letters) (hdd : R.dual (R.dual d) = d) :
    otwist laws g (rightActD laws d hdd) = rightActD laws d hdd := by
  unfold rightActD capDual
  rw [otwist_otensor, otwist_oid, otwist_ocast]
  simp only [ocap, otwist_ocomplete]

private theorem otwist_leftActDv_fix (g : R.Perms) (d : Fin R.letters) (hdd : R.dual (R.dual d) = d) :
    otwist laws g (leftActDv laws d hdd) = leftActDv laws d hdd := by
  unfold leftActDv capDual
  rw [otwist_otensor, otwist_oid, otwist_ocast]
  simp only [ocap, otwist_ocomplete]

namespace RecordVacua

variable {laws} {X : RecordVacua laws} {d : Fin R.letters}

/-- **The turned left action at a vacuum whose block data are slot twists** is the slot twist of the turned action
of the base data. -/
theorem BlockLetterActs.turnD_eq_otwist (B : X.BlockLetterActs d) (v : X.V) (b : Bool) (g : R.Perms)
    (p₀ : R.OMap ([d, R.dual d, d, R.dual d] ++ [d]) ([d] ++ [d, R.dual d, d, R.dual d]))
    (c₀ : R.OMap [d, R.dual d, d, R.dual d] [R.dual d, d]) (hp : B.passD v b = otwist laws g p₀)
    (hc : B.chart v b = otwist laws g c₀) :
    B.turnD v b = otwist laws g (ocomp laws (ocomp laws (rightActD laws d B.hdd)
      (otensor laws (oid laws [d]) c₀)) p₀) := by
  have hl : R.LeftLinear (rightActD laws d B.hdd) := (obimod_rightActD (laws := laws) d B.hdd).1
  unfold BlockLetterActs.turnD BlockLetterActs.actD
  rw [otwist_ocomp laws g (leftLinear_ocomp_of_left laws hl _), otwist_ocomp laws g hl, otwist_rightActD_fix,
    otwist_otensor, otwist_oid, hp, hc]

/-- **The turned right action at a vacuum whose block data are slot twists** is the slot twist of the turned right
action of the base data. -/
theorem BlockLetterActs.turnDv_eq_otwist (B : X.BlockLetterActs d) (v : X.V) (b : Bool) (g : R.Perms)
    (p₀ : R.OMap ([d, R.dual d, d, R.dual d] ++ [R.dual d]) ([R.dual d] ++ [d, R.dual d, d, R.dual d]))
    (c₀ : R.OMap [d, R.dual d, d, R.dual d] [R.dual d, d]) (hp : B.passDv v b = otwist laws g p₀)
    (hc : B.chart v b = otwist laws g c₀) :
    B.turnDv v b = otwist laws g (ocomp laws (ocomp laws (leftActDv laws d B.hdd)
      (otensor laws c₀ (oid laws [R.dual d]))) (oadj laws p₀)) := by
  have hl : R.LeftLinear (leftActDv laws d B.hdd) := (obimod_leftActDv (laws := laws) d B.hdd).1
  unfold BlockLetterActs.turnDv BlockLetterActs.actDv
  rw [otwist_ocomp laws g (leftLinear_ocomp_of_left laws hl _), otwist_ocomp laws g hl, otwist_leftActDv_fix,
    otwist_otensor, otwist_oid, otwist_oadj, hp, hc]

/-! ### The absorptions of the projection -/

variable (X)

/-- **The braided-opposite product of a vacuum absorbs its projection on the right.** -/
theorem selfMul_rE (hX : X.RecordLaws) (v : X.V) :
    (X.rX v v ≫ X.rM v) ≫ X.rE v = X.rX v v ≫ X.rM v := by
  have hEE : (X.rE v ⊗ₘ X.rE v) ≫ (X.rE v ⊗ₘ X.rE v) = X.rE v ⊗ₘ X.rE v := by
    rw [MonoidalCategory.tensorHom_comp_tensorHom, hX.e_idem]
  have hXE : X.rX v v ≫ (X.rE v ⊗ₘ X.rE v) = X.rX v v := by
    conv_lhs => rw [← hX.self_supp v]
    rw [Category.assoc, Category.assoc, hEE, hX.self_supp v]
  calc (X.rX v v ≫ X.rM v) ≫ X.rE v = X.rX v v ≫ (X.rE v ⊗ₘ X.rE v) ≫ X.rM v ≫ X.rE v := by
        rw [← Category.assoc (X.rX v v), hXE, Category.assoc]
    _ = X.rX v v ≫ X.rM v := by rw [hX.mul_supp v]

/-- **The braided-opposite product of a vacuum absorbs its projection on both sides on the left.** -/
theorem rE_selfMul (hX : X.RecordLaws) (v : X.V) :
    (X.rE v ⊗ₘ X.rE v) ≫ X.rX v v ≫ X.rM v = X.rX v v ≫ X.rM v := by
  have hEE : (X.rE v ⊗ₘ X.rE v) ≫ (X.rE v ⊗ₘ X.rE v) = X.rE v ⊗ₘ X.rE v := by
    rw [MonoidalCategory.tensorHom_comp_tensorHom, hX.e_idem]
  have hEX : (X.rE v ⊗ₘ X.rE v) ≫ X.rX v v = X.rX v v := by
    conv_lhs => rw [← hX.self_supp v]
    rw [← Category.assoc, hEE, hX.self_supp v]
  rw [← Category.assoc, hEX]

/-! ### The inputs at a vacuum -/

variable {X}

/-- **The five inputs of the whole turned laws at a vacuum** (Lemma 15.17): when the
braided-opposite product of the host of `v` is `ξ` times the crossed product of `m₁` and `m₂` through `κ`, as opened
maps on the two blocks, and the turned actions of the two blocks on `d` and on `dᵛ` are modules for that crossed
product, then through the identification of the host with the two blocks the product is the scaled crossed product
of the readings, it absorbs the projection, and the turned actions are modules for the crossed product of the
readings. -/
theorem wholeTurnedInputs_of_laws (hX : X.RecordLaws) {B : X.BlockLetterActs d} (hB : B.Obimod) (ξ : L.K) (v : X.V)
    (hH : X.host v = [d, R.dual d, d, R.dual d, d, R.dual d, d, R.dual d])
    {κ : R.OMap ([d, R.dual d, d, R.dual d] ++ [d, R.dual d, d, R.dual d])
      ([d, R.dual d, d, R.dual d] ++ [d, R.dual d, d, R.dual d])}
    {m₁ m₂ : R.OMap ([d, R.dual d, d, R.dual d] ++ [d, R.dual d, d, R.dual d]) [d, R.dual d, d, R.dual d]}
    (hκ : R.OBimod laws κ) (h₁ : R.OBimod laws m₁) (h₂ : R.OBimod laws m₂)
    (hN : OCrossedHostLaw laws (a := [d, R.dual d, d, R.dual d]) (b := [d, R.dual d, d, R.dual d]) hH ξ (X.e v)
      (X.mul v) (X.pass v) κ m₁ m₂)
    (hT : OLeftModLaw laws (ocrossedMul laws κ m₁ m₂) (otensorAct laws (B.turnD v true) (B.turnD v false)))
    (hT' : ORightModLaw laws (ocrossedMul laws κ m₁ m₂)
      (otensorActR laws (B.turnDv v true) (B.turnDv v false))) :
    X.rX v v ≫ X.rM v =
        ((hostBlocksIso (X := X) v hH).hom ⊗ₘ (hostBlocksIso (X := X) v hH).hom) ≫
        (L.complexEmbedding ξ • crossedMul (wordRd laws κ) (wordRd laws m₁) (wordRd laws m₂)) ≫
        (hostBlocksIso (X := X) v hH).inv ∧
      (X.rX v v ≫ X.rM v) ≫ X.rE v = X.rX v v ≫ X.rM v ∧
      (X.rE v ⊗ₘ X.rE v) ≫ X.rX v v ≫ X.rM v = X.rX v v ≫ X.rM v ∧
      (crossedMul (wordRd laws κ) (wordRd laws m₁) (wordRd laws m₂) ▷ (⟨[d]⟩ : WordCat laws)) ≫
          tensorAct (turnLeftAct (wordRd laws (B.passD v true)) (wordRd laws (B.actD v true)))
            (turnLeftAct (wordRd laws (B.passD v false)) (wordRd laws (B.actD v false))) =
        (α_ _ _ _).hom ≫ (_ ◁ tensorAct (turnLeftAct (wordRd laws (B.passD v true)) (wordRd laws (B.actD v true)))
            (turnLeftAct (wordRd laws (B.passD v false)) (wordRd laws (B.actD v false)))) ≫
          tensorAct (turnLeftAct (wordRd laws (B.passD v true)) (wordRd laws (B.actD v true)))
            (turnLeftAct (wordRd laws (B.passD v false)) (wordRd laws (B.actD v false))) ∧
      ((⟨[R.dual d]⟩ : WordCat laws) ◁ crossedMul (wordRd laws κ) (wordRd laws m₁) (wordRd laws m₂)) ≫
          tensorActR (turnRightAct (wordRd laws (oadj laws (B.passDv v true))) (wordRd laws (B.actDv v true)))
            (turnRightAct (wordRd laws (oadj laws (B.passDv v false))) (wordRd laws (B.actDv v false))) =
        (α_ _ _ _).inv ≫
          (tensorActR (turnRightAct (wordRd laws (oadj laws (B.passDv v true))) (wordRd laws (B.actDv v true)))
            (turnRightAct (wordRd laws (oadj laws (B.passDv v false))) (wordRd laws (B.actDv v false))) ▷ _) ≫
          tensorActR (turnRightAct (wordRd laws (oadj laws (B.passDv v true))) (wordRd laws (B.actDv v true)))
            (turnRightAct (wordRd laws (oadj laws (B.passDv v false))) (wordRd laws (B.actDv v false))) := by
  have hM := obimod_ocrossedMul hκ h₁ h₂
  have hTD : ∀ b, wordRd laws (B.turnD v b) =
      turnLeftAct (wordRd laws (B.passD v b)) (wordRd laws (B.actD v b)) := fun b => by
    unfold BlockLetterActs.turnD turnLeftAct
    rw [wordRd_ocomp laws (hB.passD v b) (obimod_actD hB v b)]
  have hTDv : ∀ b, wordRd laws (B.turnDv v b) =
      turnRightAct (wordRd laws (oadj laws (B.passDv v b))) (wordRd laws (B.actDv v b)) := fun b => by
    unfold BlockLetterActs.turnDv turnRightAct
    rw [wordRd_ocomp laws (obimod_oadj laws (hB.passDv v b)) (obimod_actDv hB v b)]
  refine ⟨?_, selfMul_rE X hX v, rE_selfMul X hX v, ?_, ?_⟩
  · have hN' : ocomp laws (X.mul v) (X.vcross v v) = _ := hN
    have t := congrArg (wordRd laws) hN'
    have hc := obimod_ocast (show ([d, R.dual d, d, R.dual d] ++ [d, R.dual d, d, R.dual d]) ++
      ([d, R.dual d, d, R.dual d] ++ [d, R.dual d, d, R.dual d]) = X.host v ++ X.host v by rw [hH]; rfl)
      hH.symm hM
    rw [wordRd_ocomp laws (X.obimod_vcross v v) (X.obimod_mul v), wordRd_smul laws ξ hc (obimod_smul ξ hc),
      wordRd_ocast, wordRd_ocrossedMul hκ h₁ h₂] at t
    refine t.trans ?_
    simp only [hostBlocksIso, eqToIso.hom, eqToIso.inv, Linear.comp_smul, Linear.smul_comp]
    congr 1
    rw [MonoidalCategory.tensorHom_def, MonoidalCategory.eqToHom_whiskerRight,
      MonoidalCategory.whiskerLeft_eqToHom, eqToHom_trans]
  · have t := (oLeftModLaw_iff hM (obimod_otensorAct (obimod_turnD hB v true) (obimod_turnD hB v false))).1 hT
    rw [wordRd_otensorAct (obimod_turnD hB v true) (obimod_turnD hB v false), wordRd_ocrossedMul hκ h₁ h₂,
      hTD, hTD] at t
    exact t
  · have t := (oRightModLaw_iff hM (obimod_otensorActR (obimod_turnDv hB v true)
      (obimod_turnDv hB v false))).1 hT'
    rw [wordRd_otensorActR (obimod_turnDv hB v true) (obimod_turnDv hB v false), wordRd_ocrossedMul hκ h₁ h₂,
      hTDv, hTDv] at t
    exact t


/-- **The laws of opened maps at a vacuum whose data are slot twists of data satisfying them** (Lemma 13.27): when
the projection, the product, the passages and the turned actions of the blocks at `v` are the twists by `g` of base
data whose braided-opposite product is a scaled crossed product for which the base turned actions are modules, the
same holds at `v` for the twisted passage and products. -/
theorem crossedLaws_of_twist {B : X.BlockLetterActs d} (ξ : L.K) (v : X.V)
    (hH : X.host v = [d, R.dual d, d, R.dual d, d, R.dual d, d, R.dual d]) (g : R.Perms)
    {e₀ : R.OMap (X.host v) (X.host v)} {mul₀ : R.OMap (X.host v ++ X.host v) (X.host v)}
    {pass₀ : ∀ c, R.OMap (X.host v ++ [c]) ([c] ++ X.host v)}
    {t₀ : Bool → R.OMap ([d, R.dual d, d, R.dual d] ++ [d]) [d]}
    {tv₀ : Bool → R.OMap ([R.dual d] ++ [d, R.dual d, d, R.dual d]) [R.dual d]}
    {κ₀ : R.OMap ([d, R.dual d, d, R.dual d] ++ [d, R.dual d, d, R.dual d])
      ([d, R.dual d, d, R.dual d] ++ [d, R.dual d, d, R.dual d])}
    {m₁₀ m₂₀ : R.OMap ([d, R.dual d, d, R.dual d] ++ [d, R.dual d, d, R.dual d]) [d, R.dual d, d, R.dual d]}
    (he : X.e v = otwist laws g e₀) (hm : X.mul v = otwist laws g mul₀)
    (hp : ∀ c, X.pass v c = otwist laws g (pass₀ c)) (ht : ∀ b, B.turnD v b = otwist laws g (t₀ b))
    (htv : ∀ b, B.turnDv v b = otwist laws g (tv₀ b)) (he₀ : R.LeftLinear e₀) (hm₀ : R.LeftLinear mul₀)
    (ht₀ : R.LeftLinear (t₀ true)) (htv₀ : R.LeftLinear (tv₀ false))
    (hN₀ : OCrossedHostLaw laws (a := [d, R.dual d, d, R.dual d]) (b := [d, R.dual d, d, R.dual d]) hH ξ e₀ mul₀
      pass₀ κ₀ m₁₀ m₂₀)
    (hT₀ : OLeftModLaw laws (ocrossedMul laws κ₀ m₁₀ m₂₀) (otensorAct laws (t₀ true) (t₀ false)))
    (hT₀' : ORightModLaw laws (ocrossedMul laws κ₀ m₁₀ m₂₀) (otensorActR laws (tv₀ true) (tv₀ false))) :
    OCrossedHostLaw laws (a := [d, R.dual d, d, R.dual d]) (b := [d, R.dual d, d, R.dual d]) hH ξ (X.e v)
        (X.mul v) (X.pass v) (otwist laws g κ₀) (otwist laws g m₁₀) (otwist laws g m₂₀) ∧
      OLeftModLaw laws (ocrossedMul laws (otwist laws g κ₀) (otwist laws g m₁₀) (otwist laws g m₂₀))
        (otensorAct laws (B.turnD v true) (B.turnD v false)) ∧
      ORightModLaw laws (ocrossedMul laws (otwist laws g κ₀) (otwist laws g m₁₀) (otwist laws g m₂₀))
        (otensorActR laws (B.turnDv v true) (B.turnDv v false)) := by
  have hp' : X.pass v = fun c => otwist laws g (pass₀ c) := funext hp
  refine ⟨?_, ?_, ?_⟩
  · rw [he, hm, hp']
    exact oCrossedHostLaw_otwist g hH he₀ hm₀ hN₀
  · rw [ht true, ht false, ← otwist_otensorAct g ht₀, ← otwist_ocrossedMul]
    exact oLeftModLaw_otwist g (leftLinear_ocomp_of_left laws ht₀ _) hT₀
  · rw [htv true, htv false, ← otwist_otensorActR g _ htv₀, ← otwist_ocrossedMul]
    exact oRightModLaw_otwist g (leftLinear_ocomp_of_left laws htv₀ _) hT₀'

end RecordVacua

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
