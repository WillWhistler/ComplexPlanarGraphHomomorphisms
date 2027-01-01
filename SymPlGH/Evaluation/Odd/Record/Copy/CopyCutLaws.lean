module

public import SymPlGH.Evaluation.Odd.Record.Copy.CopyCutOpened
public import SymPlGH.Evaluation.Odd.Record.Slot.SlotOrbitSum
public import SymPlGH.Evaluation.Odd.Record.Lift.LiftSlotCovariance
public import SymPlGH.Evaluation.Odd.Record.BendTrace

@[expose] public section

attribute [local simp] Function.swap

/-!
# The block cuts of a vacuum at its centre copies from the laws of the copies (Section 15)

Lemma 15.17 (the lifted vacuum cut by multiplication with its own lifted
block unit; the two block facts `Q Z Q = d_B⁻¹ (ηQ)^*(ηQ)` and `η Q η^* = d_B s_i`), Lemma 13.27
(the slot arrows move the copies), Lemma 15.17 (the trace of a block cut).

For opened maps of a vacuum on a word `w` (projection `e`, product `mul`, unit `unit`, self-crossing `X`), the laws of a
centre copy `c` with its support `s` (`CopyCutData`) are equations of opened maps: `c` lies on `e`, is idempotent,
central, fixed by the involution of the Frobenius algebra, passed by the self-crossing as the unit is, cut by `s`, with
`c unit^* = b s`, the separability projection reading the cut as `b⁻¹ c c^*`, and the bend trace of the cut `b s`.

* `CopyCutData.twist`: the laws are carried by the slot twists, the support moving by the slot action;
* `CopyCutData.Q_idem` … `CopyCutData.Q_centre`, `CopyCutData.Q_cut`, `CopyCutData.Q_norm`: the reading of the copy cut
  `copyCutO mul c` on the opened words satisfies the block-cut laws of `SuppVacLaws` at the support `wordCentral s`,
  given the vacuum laws of the reading of `(e, mul, unit, X)`;
* `osepW`: the separability projection as an opened map, read as `sepMorW` (`wordRd_osepW`) and carried by the slot
  twists (`otwist_osepW`); `otwist_cupWord`, `otwist_bendTrace`: the bend trace is carried by the slot twists.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Structure
open SymPlGH.Evaluation.Symmetric (sepMorW)
open SymPlGH.Decision.Spaces.Pair (lact lact_natural lact_unit)
open scoped Matrix

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} (laws : R.Laws)

/-! ### Coherence isomorphisms of opened words -/

/-- The inverse left unitor of a word is the identity. -/
theorem leftUnitor_inv_word (w : List (Fin R.letters)) : (λ_ (⟨w⟩ : WordCat laws)).inv = 𝟙 _ := by
  exact (Category.comp_id _).symm.trans (leftUnitor_inv_comp_word laws w (𝟙 _))

/-- The left unitor of a word is the identity. -/
theorem leftUnitor_hom_word (w : List (Fin R.letters)) : (λ_ (⟨w⟩ : WordCat laws)).hom = 𝟙 _ := by
  have h := (λ_ (⟨w⟩ : WordCat laws)).hom_inv_id
  rw [leftUnitor_inv_word, Category.comp_id] at h
  exact h

/-- Reading a map cast along `w ++ [] = w` is the inverse right unitor followed by the reading of
    the map. -/
theorem wordRd_ocast_append_nil {w v : List (Fin R.letters)} (f : R.OMap (w ++ []) v) :
    wordRd laws (ocast R (List.append_nil w) rfl f) = (ρ_ (⟨w⟩ : WordCat laws)).inv ≫ wordRd laws f := by
  rw [wordRd_ocast, eqToHom_refl, Category.comp_id]
  rfl

/-! ### The separability projection and the bend trace as opened maps -/

/-- **The separability projection as an opened map**: `λ⁻¹ ((η m^*) ⊗ 1) α (1 ⊗ (X m)) m`. -/
def osepW {w : List (Fin R.letters)} (mul : R.OMap (w ++ w) w) (unit : R.OMap [] w)
    (X : R.OMap (w ++ w) (w ++ w)) : R.OMap w w :=
  ocomp laws mul (ocomp laws (otensor laws (oid laws w) (ocomp laws mul X))
    (ocast R rfl (List.append_assoc w w w) (otensor laws (ocomp laws (oadj laws mul) unit) (oid laws w))))

variable {laws}

/-- The separability map of a word is a bimodule map. -/
theorem obimod_osepW {w : List (Fin R.letters)} {mul : R.OMap (w ++ w) w} {unit : R.OMap [] w}
    {X : R.OMap (w ++ w) (w ++ w)} (hm : R.OBimod laws mul) (hu : R.OBimod laws unit) (hX : R.OBimod laws X) :
    R.OBimod laws (osepW laws mul unit X) :=
  obimod_ocomp hm (obimod_ocomp (obimod_otensor (obimod_oid laws w) (obimod_ocomp hm hX))
    (obimod_ocast rfl (List.append_assoc w w w)
      (obimod_otensor (obimod_ocomp (obimod_oadj laws hm) hu) (obimod_oid laws w))))

/-- **The reading of the opened separability projection is the separability projection of the readings.** -/
theorem wordRd_osepW {w : List (Fin R.letters)} {mul : R.OMap (w ++ w) w} {unit : R.OMap [] w}
    {X : R.OMap (w ++ w) (w ++ w)} (hm : R.OBimod laws mul) (hu : R.OBimod laws unit) (hX : R.OBimod laws X) :
    wordRd laws (osepW laws mul unit X) =
      sepMorW (wordDagger laws) (wordRd laws mul) (wordRd laws unit) (wordRd laws X) := by
  have h1 := obimod_otensor (obimod_ocomp (obimod_oadj laws hm) hu) (obimod_oid laws w)
  unfold osepW sepMorW
  rw [wordRd_ocomp laws (obimod_ocomp (obimod_otensor (obimod_oid laws w) (obimod_ocomp hm hX))
      (obimod_ocast rfl (List.append_assoc w w w) h1)) hm,
    wordRd_ocomp laws (obimod_ocast rfl (List.append_assoc w w w) h1)
      (obimod_otensor (obimod_oid laws w) (obimod_ocomp hm hX)),
    wordRd_ocast, wordRd_otensor laws (obimod_ocomp (obimod_oadj laws hm) hu) (obimod_oid laws w),
    wordRd_otensor laws (obimod_oid laws w) (obimod_ocomp hm hX), wordRd_ocomp laws hu (obimod_oadj laws hm),
    wordRd_oadj laws hm, wordRd_ocomp laws hX hm, wordRd_oid, MonoidalCategory.tensorHom_id,
    MonoidalCategory.id_tensorHom, eqToHom_refl, leftUnitor_inv_word, eqToHom_word_assoc]
  simp only [Category.id_comp, Category.assoc]

/-- Twisting the separability map of a word. -/
theorem otwist_osepW (g : R.Perms) {w : List (Fin R.letters)} {mul : R.OMap (w ++ w) w} {unit : R.OMap [] w}
    {X : R.OMap (w ++ w) (w ++ w)} (hm : R.LeftLinear mul) :
    otwist laws g (osepW laws mul unit X) =
      osepW laws (otwist laws g mul) (otwist laws g unit) (otwist laws g X) := by
  unfold osepW
  rw [otwist_ocomp laws g hm, otwist_ocomp laws g (leftLinear_otensor laws _ _), otwist_otensor, otwist_oid,
    otwist_ocomp laws g hm, otwist_ocast, otwist_otensor, otwist_oid, otwist_ocomp laws g (leftLinear_oadj laws mul),
    otwist_oadj]

/-- Twisting the cup of a word keeps it. -/
theorem otwist_cupWord (g : R.Perms) : ∀ w : List (Fin R.letters), otwist laws g (cupWord laws w) = cupWord laws w
  | [] => otwist_oid laws g []
  | a :: w => by
    rw [cupWord, otwist_ocast, otwist_ocomp laws g (leftLinear_otensor laws _ _), otwist_otensor, otwist_oid,
      otwist_otensor, otwist_oid, otwist_cupWord g w, otwist_ocup]

/-- **The slot twist of a bend trace** is the bend trace of the twisted map. -/
theorem otwist_bendTrace (g : R.Perms) (w : List (Fin R.letters)) (A : R.OMap w w) :
    otwist laws g (bendTrace laws w A) = bendTrace laws w (otwist laws g A) := by
  unfold bendTrace
  rw [otwist_ocomp laws g (leftLinear_oadj laws _), otwist_oadj, otwist_cupWord,
    otwist_ocomp laws g (leftLinear_otensor laws _ _), otwist_otensor, otwist_oid, otwist_cupWord]

/-! ### The laws of a centre copy -/

variable (laws) in
/-- **The laws of a centre copy of a vacuum** (for Lemma 15.17): for the projection `e`, product `mul`, unit `unit`
and self-crossing `X` of a vacuum on `w`, a bimodule state `c` on `e`, idempotent, central, fixed by the involution of
the Frobenius algebra and passed by the self-crossing as the unit is; a central self-adjoint idempotent `s` passing
every letter and cutting `c`, with `c unit^* = b s`; the separability projection reads the copy cut as
`b⁻¹ c c^*`, and the bend trace of the copy cut is `b s`. -/
structure CopyCutData {w : List (Fin R.letters)} (e : R.OMap w w) (mul : R.OMap (w ++ w) w) (unit : R.OMap [] w)
    (X : R.OMap (w ++ w) (w ++ w)) (b : ℕ) (c : R.OMap [] w) (s : R.Reg → L.K) : Prop where
  obimod_c : R.OBimod laws c
  c_e : ocomp laws e c = c
  c_idem : ocomp laws mul (otensor laws c c) = c
  c_central : ocomp laws mul (ocast R (List.append_nil w) rfl (otensor laws (oid laws w) c)) = copyCutO laws mul c
  c_star : ocomp laws (otensor laws (oadj laws c) (oid laws w)) (ocomp laws (oadj laws mul) unit) = c
  c_cross : ocomp laws X (otensor laws c (oid laws w)) =
    ocomp laws (ocast R (List.append_nil w) rfl (otensor laws (oid laws w) c)) e
  s_central : R.IsCentral s
  s_star : R.star s = s
  s_idem : R.prod s s = s
  s_letter : ∀ a, ocut R s (oid laws [a]) = rcut laws s (oid laws [a])
  c_cut : ocut R s c = c
  c_norm : ocomp laws (oadj laws unit) c = (b : L.K) • ocut R s (oid laws [])
  c_centre : ocomp laws (copyCutO laws mul c) (ocomp laws (osepW laws mul unit X) (copyCutO laws mul c)) =
    ((b : L.K))⁻¹ • ocomp laws c (oadj laws c)
  trD : bendTrace laws w (copyCutO laws mul c) = (b : L.K) • ocut R s (oid laws [])

namespace CopyCutData

variable {w : List (Fin R.letters)} {e : R.OMap w w} {mul : R.OMap (w ++ w) w} {unit : R.OMap [] w}
  {X : R.OMap (w ++ w) (w ++ w)} {b : ℕ} {c : R.OMap [] w} {s : R.Reg → L.K}

/-- **The slot twists carry the laws of a centre copy** (Lemma 13.27): the twisted copy of the twisted vacuum, with the
support moved by the slot action. -/
theorem twist (hd : CopyCutData laws e mul unit X b c s) (g : R.Perms) (he : R.OBimod laws e)
    (hm : R.OBimod laws mul) (hu : R.OBimod laws unit) (hX : R.OBimod laws X) :
    CopyCutData laws (otwist laws g e) (otwist laws g mul) (otwist laws g unit) (otwist laws g X) b
      (otwist laws g c) (R.slotAction g *ᵥ s) where
  obimod_c := obimod_otwist laws g hd.obimod_c
  c_e := by rw [← otwist_ocomp laws g he.1, hd.c_e]
  c_idem := by rw [← otwist_otensor, ← otwist_ocomp laws g hm.1, hd.c_idem]
  c_central := by
    have h := congrArg (otwist laws g) hd.c_central
    rw [otwist_ocomp laws g hm.1, otwist_ocast, otwist_otensor, otwist_oid, otwist_copyCutO g hm.1] at h
    exact h
  c_star := by
    have h := congrArg (otwist laws g) hd.c_star
    rw [otwist_ocomp laws g (leftLinear_otensor laws _ _), otwist_otensor, otwist_oadj, otwist_oid,
      otwist_ocomp laws g (leftLinear_oadj laws _), otwist_oadj] at h
    exact h
  c_cross := by
    have h := congrArg (otwist laws g) hd.c_cross
    rw [otwist_ocomp laws g hX.1, otwist_otensor, otwist_oid,
      otwist_ocomp laws g (obimod_ocast (List.append_nil w) rfl
        (obimod_otensor (obimod_oid laws w) hd.obimod_c)).1, otwist_ocast, otwist_otensor, otwist_oid] at h
    exact h
  s_central := PhaseMember.isCentral_slotAction laws g hd.s_central
  s_star := by rw [← R.slotAction_star laws, hd.s_star]
  s_idem := by rw [← R.slotAction_prod laws, hd.s_idem]
  s_letter a := by
    have h := congrArg (otwist laws g) (hd.s_letter a)
    rw [otwist_ocut laws g hd.s_central, otwist_rcut laws g hd.s_central, otwist_oid] at h
    exact h
  c_cut := by rw [← otwist_ocut laws g hd.s_central, hd.c_cut]
  c_norm := by
    have h := congrArg (otwist laws g) hd.c_norm
    rw [otwist_ocomp laws g (leftLinear_oadj laws _), otwist_oadj, otwist_smul, otwist_ocut laws g hd.s_central,
      otwist_oid] at h
    exact h
  c_centre := by
    have hQ := obimod_copyCutO hm hd.obimod_c
    have h := congrArg (otwist laws g) hd.c_centre
    rw [otwist_ocomp laws g hQ.1, otwist_ocomp laws g (obimod_osepW hm hu hX).1, otwist_copyCutO g hm.1,
      otwist_osepW g hm.1, otwist_smul, otwist_ocomp laws g hd.obimod_c.1, otwist_oadj] at h
    exact h
  trD := by
    have h := congrArg (otwist laws g) hd.trD
    rw [otwist_bendTrace, otwist_copyCutO g hm.1, otwist_smul, otwist_ocut laws g hd.s_central,
      otwist_oid] at h
    exact h

/-! ### The block-cut laws of the reading of the copy cut -/

section Readings

variable (hd : CopyCutData laws e mul unit X b c s) (he : R.OBimod laws e) (hm : R.OBimod laws mul)
  (hu : R.OBimod laws unit) (hX : R.OBimod laws X)

include hd he in
/-- The copy absorbs the projection. -/
theorem rd_c_e : wordRd laws c ≫ wordRd laws e = wordRd laws c := by
  rw [← wordRd_ocomp laws hd.obimod_c he, hd.c_e]

include hd hm in
/-- The copy is idempotent. -/
theorem rd_c_idem : (λ_ (𝟙_ (WordCat laws))).inv ≫ (wordRd laws c ⊗ₘ wordRd laws c) ≫ wordRd laws mul =
    wordRd laws c := by
  rw [← wordRd_otensor laws hd.obimod_c hd.obimod_c,
    ← wordRd_ocomp laws (obimod_otensor hd.obimod_c hd.obimod_c) hm, hd.c_idem]
  exact leftUnitor_inv_comp_word laws [] _

include hd hm in
/-- The copy is central. -/
theorem rd_c_central : (ρ_ (⟨w⟩ : WordCat laws)).inv ≫ ((⟨w⟩ : WordCat laws) ◁ wordRd laws c) ≫ wordRd laws mul =
    (λ_ (⟨w⟩ : WordCat laws)).inv ≫ (wordRd laws c ▷ (⟨w⟩ : WordCat laws)) ≫ wordRd laws mul := by
  have h1 := obimod_otensor (obimod_oid laws w) hd.obimod_c
  have h := congrArg (wordRd laws) hd.c_central
  rw [wordRd_ocomp laws (obimod_ocast (List.append_nil w) rfl h1) hm, wordRd_ocast_append_nil,
    wordRd_otensor laws (obimod_oid laws w) hd.obimod_c, wordRd_oid, MonoidalCategory.id_tensorHom,
    wordRd_copyCutO hm hd.obimod_c] at h
  simpa only [Category.assoc, mulByState] using h

include hd hm hu in
/-- The star law of the copy. -/
theorem rd_c_star : wordRd laws unit ≫ (wordDagger laws).adjoint (wordRd laws mul) ≫
    ((wordDagger laws).adjoint (wordRd laws c) ▷ (⟨w⟩ : WordCat laws)) ≫ (λ_ (⟨w⟩ : WordCat laws)).hom =
      wordRd laws c := by
  have h := congrArg (wordRd laws) hd.c_star
  rw [wordRd_ocomp laws (obimod_ocomp (obimod_oadj laws hm) hu)
      (obimod_otensor (obimod_oadj laws hd.obimod_c) (obimod_oid laws w)),
    wordRd_ocomp laws hu (obimod_oadj laws hm), wordRd_oadj laws hm,
    wordRd_otensor laws (obimod_oadj laws hd.obimod_c) (obimod_oid laws w), wordRd_oadj laws hd.obimod_c,
    wordRd_oid, MonoidalCategory.tensorHom_id] at h
  rw [leftUnitor_hom_word]
  erw [Category.comp_id]
  simpa only [Category.assoc] using h

include hd he hX in
/-- The crossing law of the copy. -/
theorem rd_c_cross : (λ_ (⟨w⟩ : WordCat laws)).inv ≫ (wordRd laws c ▷ (⟨w⟩ : WordCat laws)) ≫ wordRd laws X =
    wordRd laws e ≫ (ρ_ (⟨w⟩ : WordCat laws)).inv ≫ ((⟨w⟩ : WordCat laws) ◁ wordRd laws c) := by
  have h1 := obimod_otensor (obimod_oid laws w) hd.obimod_c
  have h := congrArg (wordRd laws) hd.c_cross
  rw [wordRd_ocomp laws (obimod_otensor hd.obimod_c (obimod_oid laws w)) hX,
    wordRd_otensor laws hd.obimod_c (obimod_oid laws w), wordRd_oid, MonoidalCategory.tensorHom_id,
    wordRd_ocomp laws he (obimod_ocast (List.append_nil w) rfl h1), wordRd_ocast_append_nil,
    wordRd_otensor laws (obimod_oid laws w) hd.obimod_c, wordRd_oid, MonoidalCategory.id_tensorHom] at h
  rw [leftUnitor_inv_word, Category.id_comp]
  simpa only [Category.assoc] using h

include hd in
/-- The copy is fixed by the cut. -/
theorem rd_c_cut : wordRd laws c ≫ lact (wordCentral laws hd.s_central) (⟨w⟩ : WordCat laws) = wordRd laws c := by
  have h := congrArg (wordRd laws) hd.c_cut
  rw [wordRd_ocut laws hd.s_central hd.obimod_c] at h
  rw [← lact_natural]
  change Chains.unitLeft (wordCentral laws hd.s_central) (𝟙_ (WordCat laws)) ≫ wordRd laws c = _
  exact h

include hd hu in
/-- The reading of the copy followed by the adjoint unit is `b` times the central element. -/
theorem rd_c_norm : wordRd laws c ≫ (wordDagger laws).adjoint (wordRd laws unit) =
    (((b : ℝ) : ℂ)) • wordCentral laws hd.s_central := by
  have h := congrArg (wordRd laws) hd.c_norm
  rw [wordRd_ocomp laws hd.obimod_c (obimod_oadj laws hu), wordRd_oadj laws hu,
    wordRd_smul laws _ (obimod_ocut hd.s_central (obimod_oid laws [])) (obimod_smul _ (obimod_ocut hd.s_central
      (obimod_oid laws []))), wordRd_ocut laws hd.s_central (obimod_oid laws []), wordRd_oid, Category.comp_id,
    map_natCast] at h
  rw [h, Complex.ofReal_natCast]
  change _ • Chains.unitLeft _ (𝟙_ (WordCat laws)) = _
  rw [cutL_unit]

end Readings

/-! ### The block-cut laws of `SuppVacLaws` -/

section Fields

variable (hd : CopyCutData laws e mul unit X b c s) (he : R.OBimod laws e) (hm : R.OBimod laws mul)
  (hu : R.OBimod laws unit) (hX : R.OBimod laws X)

set_option hygiene false in
local notation "rQ" => wordRd laws (copyCutO laws mul c)

set_option hygiene false in
local notation "HW" => (⟨w⟩ : WordCat laws)

include hd hm in
/-- **The copy cut is idempotent** (`SuppVacLaws.Q_idem`). -/
theorem Q_idem (hassoc : (wordRd laws mul ▷ HW) ≫ wordRd laws mul =
      (α_ HW HW HW).hom ≫ (HW ◁ wordRd laws mul) ≫ wordRd laws mul) : rQ ≫ rQ = rQ := by
  rw [wordRd_copyCutO hm hd.obimod_c]
  exact mulByState_idem hassoc (hd.rd_c_idem hm)

include hd hm hu in
/-- **The copy cut is self-adjoint** (`SuppVacLaws.Q_adj`). -/
theorem Q_adj (hee : wordRd laws e ≫ wordRd laws e = wordRd laws e)
    (hea : (wordDagger laws).adjoint (wordRd laws e) = wordRd laws e)
    (hms : (wordRd laws e ⊗ₘ wordRd laws e) ≫ wordRd laws mul ≫ wordRd laws e = wordRd laws mul)
    (hum : (λ_ HW).inv ≫ (wordRd laws unit ▷ HW) ≫ wordRd laws mul = wordRd laws e)
    (hfrob : (HW ◁ (wordDagger laws).adjoint (wordRd laws mul)) ≫ (α_ HW HW HW).inv ≫ (wordRd laws mul ▷ HW) =
      wordRd laws mul ≫ (wordDagger laws).adjoint (wordRd laws mul)) :
    (wordDagger laws).adjoint rQ = rQ := by
  rw [wordRd_copyCutO hm hd.obimod_c]
  exact mulByState_adj hee hea hms hum hfrob (hd.rd_c_star hm hu)

include hd hm in
/-- **The copy cut lies on the projection** (`SuppVacLaws.Q_supp`). -/
theorem Q_supp (hee : wordRd laws e ≫ wordRd laws e = wordRd laws e)
    (hms : (wordRd laws e ⊗ₘ wordRd laws e) ≫ wordRd laws mul ≫ wordRd laws e = wordRd laws mul) :
    rQ ≫ wordRd laws e = rQ := by
  rw [wordRd_copyCutO hm hd.obimod_c]
  exact mulByState_supp hee hms

include hd hm in
/-- **The copy cut is central for the product on the left** (`SuppVacLaws.Q_mul_left`). -/
theorem Q_mul_left (hassoc : (wordRd laws mul ▷ HW) ≫ wordRd laws mul =
      (α_ HW HW HW).hom ≫ (HW ◁ wordRd laws mul) ≫ wordRd laws mul) :
    (rQ ▷ HW) ≫ wordRd laws mul = wordRd laws mul ≫ rQ := by
  rw [wordRd_copyCutO hm hd.obimod_c]
  exact mulByState_mul_left hassoc

include hd hm in
/-- **The copy cut is central for the product on the right** (`SuppVacLaws.Q_mul_right`). -/
theorem Q_mul_right (hassoc : (wordRd laws mul ▷ HW) ≫ wordRd laws mul =
      (α_ HW HW HW).hom ≫ (HW ◁ wordRd laws mul) ≫ wordRd laws mul) :
    (HW ◁ rQ) ≫ wordRd laws mul = wordRd laws mul ≫ rQ := by
  rw [wordRd_copyCutO hm hd.obimod_c]
  exact mulByState_mul_right hassoc (hd.rd_c_central hm)

include hd he hm hX in
/-- **The self-crossing passes the copy cut on its left** (`SuppVacLaws.Q_self_left`). -/
theorem Q_self_left (hee : wordRd laws e ≫ wordRd laws e = wordRd laws e)
    (hss : (wordRd laws e ⊗ₘ wordRd laws e) ≫ wordRd laws X ≫ (wordRd laws e ⊗ₘ wordRd laws e) = wordRd laws X)
    (hsm : (wordRd laws mul ▷ HW) ≫ wordRd laws X = (α_ HW HW HW).hom ≫ (HW ◁ wordRd laws X) ≫
      (α_ HW HW HW).inv ≫ (wordRd laws X ▷ HW) ≫ (α_ HW HW HW).hom ≫ (HW ◁ wordRd laws mul)) :
    (rQ ▷ HW) ≫ wordRd laws X = wordRd laws X ≫ (HW ◁ rQ) := by
  rw [wordRd_copyCutO hm hd.obimod_c]
  exact mulByState_self_left hee hss hsm (hd.rd_c_cross he hX)

include hd he hm hu hX in
/-- **The self-crossing passes the copy cut on its right** (`SuppVacLaws.Q_self_right`). -/
theorem Q_self_right (hee : wordRd laws e ≫ wordRd laws e = wordRd laws e)
    (hea : (wordDagger laws).adjoint (wordRd laws e) = wordRd laws e)
    (hms : (wordRd laws e ⊗ₘ wordRd laws e) ≫ wordRd laws mul ≫ wordRd laws e = wordRd laws mul)
    (hum : (λ_ HW).inv ≫ (wordRd laws unit ▷ HW) ≫ wordRd laws mul = wordRd laws e)
    (hfrob : (HW ◁ (wordDagger laws).adjoint (wordRd laws mul)) ≫ (α_ HW HW HW).inv ≫ (wordRd laws mul ▷ HW) =
      wordRd laws mul ≫ (wordDagger laws).adjoint (wordRd laws mul))
    (hss : (wordRd laws e ⊗ₘ wordRd laws e) ≫ wordRd laws X ≫ (wordRd laws e ⊗ₘ wordRd laws e) = wordRd laws X)
    (hsm : (wordRd laws mul ▷ HW) ≫ wordRd laws X = (α_ HW HW HW).hom ≫ (HW ◁ wordRd laws X) ≫
      (α_ HW HW HW).inv ≫ (wordRd laws X ▷ HW) ≫ (α_ HW HW HW).hom ≫ (HW ◁ wordRd laws mul))
    (hXa : (wordDagger laws).adjoint (wordRd laws X) = wordRd laws X) :
    (HW ◁ rQ) ≫ wordRd laws X = wordRd laws X ≫ (rQ ▷ HW) := by
  have ha := hd.Q_adj hm hu hee hea hms hum hfrob
  have hl := hd.Q_self_left he hm hX hee hss hsm
  rw [wordRd_copyCutO hm hd.obimod_c] at ha hl ⊢
  exact mulByState_self_right hXa ha hl

include hd hm in
/-- **The copy cut lies on its support** (`SuppVacLaws.Q_cut`). -/
theorem Q_cut : lact (wordCentral laws hd.s_central) HW ≫ rQ = rQ := by
  rw [wordRd_copyCutO hm hd.obimod_c]
  exact lact_mulByState _ hd.rd_c_cut

include hd he hm hu in
/-- **The squared norm of the unit cut by the copy is the block dimension times the support**
(`SuppVacLaws.Q_norm`). -/
theorem Q_norm (hmu : (ρ_ HW).inv ≫ (HW ◁ wordRd laws unit) ≫ wordRd laws mul = wordRd laws e) :
    wordRd laws unit ≫ rQ ≫ (wordDagger laws).adjoint (wordRd laws unit) =
      (((b : ℝ) : ℂ)) • wordCentral laws hd.s_central := by
  rw [wordRd_copyCutO hm hd.obimod_c, unit_mulByState_adjoint hmu (hd.rd_c_e he)]
  exact hd.rd_c_norm hu

include hd he hm hu hX in
/-- **The separability projection reads the copy cut as the rank-one projection of its unit**
(`SuppVacLaws.Q_centre`). -/
theorem Q_centre (hmu : (ρ_ HW).inv ≫ (HW ◁ wordRd laws unit) ≫ wordRd laws mul = wordRd laws e) :
    rQ ≫ sepMorW (wordDagger laws) (wordRd laws mul) (wordRd laws unit) (wordRd laws X) ≫ rQ =
      (((b : ℝ) : ℂ))⁻¹ • ((wordDagger laws).adjoint (wordRd laws unit ≫ rQ) ≫ wordRd laws unit ≫ rQ) := by
  have hQ := obimod_copyCutO hm hd.obimod_c
  have hS := obimod_osepW hm hu hX
  have h := congrArg (wordRd laws) hd.c_centre
  rw [wordRd_ocomp laws (obimod_ocomp hS hQ) hQ, wordRd_ocomp laws hQ hS, wordRd_osepW hm hu hX,
    wordRd_smul laws _ (obimod_ocomp hd.obimod_c (obimod_oadj laws hd.obimod_c))
      (obimod_smul _ (obimod_ocomp hd.obimod_c (obimod_oadj laws hd.obimod_c))),
    wordRd_ocomp laws (obimod_oadj laws hd.obimod_c) hd.obimod_c, wordRd_oadj laws hd.obimod_c, map_inv₀,
    map_natCast] at h
  have hc : wordRd laws unit ≫ rQ = wordRd laws c := by
    rw [wordRd_copyCutO hm hd.obimod_c]
    exact unit_mulByState hmu (hd.rd_c_e he)
  rw [hc, Complex.ofReal_natCast, ← h, Category.assoc]

end Fields

end CopyCutData

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
