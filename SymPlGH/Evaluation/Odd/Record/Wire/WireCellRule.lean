module

public import SymPlGH.Evaluation.Odd.Record.Wire.WireCellDensity

@[expose] public section

attribute [local simp] Function.swap

/-!
# The projection rule of realized vacua at every word, from the words of wire letters (Lemmas 15.16 and 15.17)

Lemma 15.16 (for every lift X and every actual R-bimodule projection J on F_R(T),
T a physical word or a realised neutral object, the passage of X satisfies r_T(1_X (x) J) = (J (x) 1_X) r_T; in the
proof an A-bimodule projection on F_A(T) is a K'-bimodule projection of this realisation, extended by zero on its
ambient word through the isometric inclusion, the projection rule applies there, and transporting back through the
two free presentations gives the identity over A); Lemma 15.17 (the coordinates of a fused letter and of its wire
word are one type, and its passage is that of the wire word letter by letter).

For realized vacua whose letters are read on words of wire letters (`RecordVacua.FusedLetters`), the reading `Φ_u` of
a word `u` on its word of wire letters being an isometry:

* `FusedLetters.flatConj`: **a map `A` of a word carried to its word of wire letters**, `Φ_u A Φ_u^*`; a bimodule map
  with `A`, linear and multiplicative (`flatConj_ocomp`), so it carries idempotent multiples to idempotent multiples
  (`flatConj_idem`).
* `RecordVacua.natural_of_flat`: **a bimodule map of a word is natural for the cable of a vacuum when the carried map
  is natural for the cable through the word of wire letters**: the cable through a word is the transport of the
  cable through its word of wire letters (`vcable_flat`), and `Φ_u^* Φ_u = 1`.
* `RecordVacua.ProjRuleOn`: **the projection rule on the words of a class of letters for a class of maps**: the cable
  of every vacuum through every such word is natural for every bimodule map of the class with an idempotent nonzero
  multiple.
* `RecordVacua.projRule_of_fused`: **the projection rule at every word** (Section 15) for every bimodule map whose
  carried map is of the class, from the projection rule on the words of wire letters; `projRule_of_fused_sq`, the same
  for a map `A` with `A A = μ A`, `μ ≠ 0` (the powers rule, Lemma 15.17).
* `RecordVacua.densities_of_projRule`: **the vacua pass the resolved densities** (Lemma 15.16) of the states whose
  carried densities are of the class.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory
open PlanarCounting.Statement (ExactFieldPresentation)

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

namespace RecordVacua

variable {X : RecordVacua laws} (F : X.FusedLetters)

/-! ### Maps carried to the words of wire letters -/

/-- **A map of a word carried to its word of wire letters** (Lemma 15.17): `Φ_u A Φ_u^*`, `Φ_u` the reading of the word
on its word of wire letters. -/
def FusedLetters.flatConj {u : List (Fin R.letters)} (A : R.OMap u u) : R.OMap (F.flat u) (F.flat u) :=
  ocomp laws (F.flatMap u) (ocomp laws A (oadj laws (F.flatMap u)))

/-- The flat conjugation of a map is its composite with the flat map and its adjoint. -/
theorem FusedLetters.flatConj_def {u : List (Fin R.letters)} (A : R.OMap u u) :
    F.flatConj A = ocomp laws (F.flatMap u) (ocomp laws A (oadj laws (F.flatMap u))) := rfl

/-- The carried map of a bimodule map is a bimodule map. -/
theorem FusedLetters.obimod_flatConj {u : List (Fin R.letters)} {A : R.OMap u u} (hA : R.OBimod laws A) :
    R.OBimod laws (F.flatConj A) :=
  obimod_ocomp (F.obimod_flatMap u) (obimod_ocomp hA (obimod_oadj laws (F.obimod_flatMap u)))

/-- Carrying a map to the word of wire letters commutes with scalar multiples. -/
theorem FusedLetters.flatConj_smul {u : List (Fin R.letters)} (c : L.K) (A : R.OMap u u) :
    F.flatConj (c • A) = c • F.flatConj A := by
  rw [flatConj_def, flatConj_def, ocomp_smul_left, ocomp_smul_right]

/-- **Carrying maps to the word of wire letters is multiplicative**, the reading of the word being an isometry. -/
theorem FusedLetters.flatConj_ocomp {u : List (Fin R.letters)} {A B : R.OMap u u} (hA : R.OBimod laws A)
    (hB : R.OBimod laws B) : ocomp laws (F.flatConj A) (F.flatConj B) = F.flatConj (ocomp laws A B) := by
  have hAB := obimod_ocomp hA hB
  refine wordRd_injective laws (obimod_ocomp (F.obimod_flatConj hA) (F.obimod_flatConj hB))
    (F.obimod_flatConj hAB) ?_
  rw [wordRd_ocomp laws (F.obimod_flatConj hB) (F.obimod_flatConj hA), flatConj_def, flatConj_def, flatConj_def,
    F.wordRd_conj hA, F.wordRd_conj hB, F.wordRd_conj hAB, wordRd_ocomp laws hB hA]
  simp only [Category.assoc]
  rw [← Category.assoc (wordRd laws (F.flatMap u)), F.wordRd_flatMap_iso u, Category.id_comp]

/-- **An idempotent multiple is carried to an idempotent multiple.** -/
theorem FusedLetters.flatConj_idem {u : List (Fin R.letters)} {A : R.OMap u u} (hA : R.OBimod laws A) {c : L.K}
    (idem : ocomp laws (c⁻¹ • A) (c⁻¹ • A) = c⁻¹ • A) :
    ocomp laws (c⁻¹ • F.flatConj A) (c⁻¹ • F.flatConj A) = c⁻¹ • F.flatConj A := by
  have hcA := obimod_smul c⁻¹ hA
  rw [← F.flatConj_smul, F.flatConj_ocomp hcA hcA, idem]

/-! ### The transport of naturality from the words of wire letters -/

/-- **A bimodule map of a word is natural for the cable of a vacuum when its carried map is natural for the cable
through the word of wire letters** (Lemma 15.16, the transport back through the presentations; Lemma 15.17): the cable
through `u` is the transport of the cable through its word of wire letters along `Φ_u`, and `Φ_u^* Φ_u = 1`. -/
theorem natural_of_flat {u : List (Fin R.letters)} {J : R.OMap u u} (hb : R.OBimod laws J) (v : X.V)
    (h : ocomp laws (X.vcable v (F.flat u)) (otensor laws (oid laws (X.host v)) (F.flatConj J)) =
      ocomp laws (otensor laws (F.flatConj J) (oid laws (X.host v))) (X.vcable v (F.flat u))) :
    ocomp laws (X.vcable v u) (otensor laws (oid laws (X.host v)) J) =
      ocomp laws (otensor laws J (oid laws (X.host v))) (X.vcable v u) := by
  have hΦ := F.obimod_flatMap u
  have hb' := F.obimod_flatConj hb
  have hnW := congrArg (wordRd laws) h
  rw [wordRd_ocomp laws (obimod_otensor (obimod_oid laws _) hb') (X.obimod_vcable v _),
    wordRd_ocomp laws (X.obimod_vcable v _) (obimod_otensor hb' (obimod_oid laws _)),
    wordRd_otensor laws (obimod_oid laws _) hb', wordRd_otensor laws hb' (obimod_oid laws _), wordRd_oid,
    MonoidalCategory.id_tensorHom, MonoidalCategory.tensorHom_id, FusedLetters.flatConj_def, F.wordRd_conj hb] at hnW
  have hiso := F.wordRd_flatMap_iso u
  refine wordRd_injective laws (obimod_ocomp (X.obimod_vcable v u) (obimod_otensor (obimod_oid laws _) hb))
    (obimod_ocomp (obimod_otensor hb (obimod_oid laws _)) (X.obimod_vcable v u)) ?_
  rw [wordRd_ocomp laws (obimod_otensor (obimod_oid laws _) hb) (X.obimod_vcable v u),
    wordRd_ocomp laws (X.obimod_vcable v u) (obimod_otensor hb (obimod_oid laws _)),
    wordRd_otensor laws (obimod_oid laws _) hb, wordRd_otensor laws hb (obimod_oid laws _), wordRd_oid,
    MonoidalCategory.id_tensorHom, MonoidalCategory.tensorHom_id, vcable_flat F v u]
  rw [wordRd_ocomp laws (obimod_ocomp (X.obimod_vcable v _) (obimod_otensor (obimod_oid laws _) hΦ))
      (obimod_otensor (obimod_oadj laws hΦ) (obimod_oid laws _)),
    wordRd_ocomp laws (obimod_otensor (obimod_oid laws _) hΦ) (X.obimod_vcable v _),
    wordRd_otensor laws (obimod_oid laws _) hΦ, wordRd_otensor laws (obimod_oadj laws hΦ) (obimod_oid laws _),
    wordRd_oid, wordRd_oadj laws hΦ, MonoidalCategory.id_tensorHom, MonoidalCategory.tensorHom_id]
  simp only [Category.assoc]
  set Φ := wordRd laws (F.flatMap u)
  set Jw := wordRd laws J
  set V := wordRd laws (X.vcable v (F.flat u))
  set J' := (wordDagger laws).adjoint Φ ≫ Jw ≫ Φ with hJ'e
  have e1 : (X.rH v ◁ Jw) ≫ (X.rH v ◁ Φ) = (X.rH v ◁ Φ) ≫ (X.rH v ◁ J') := by
    rw [hJ'e, ← MonoidalCategory.whiskerLeft_comp, ← MonoidalCategory.whiskerLeft_comp, ← Category.assoc Φ,
      hiso, Category.id_comp]
  have e2 : J' ≫ (wordDagger laws).adjoint Φ = (wordDagger laws).adjoint Φ ≫ Jw := by
    rw [hJ'e, Category.assoc, Category.assoc, hiso, Category.comp_id]
  calc (X.rH v ◁ Jw) ≫ (X.rH v ◁ Φ) ≫ V ≫ ((wordDagger laws).adjoint Φ ▷ X.rH v)
      = (X.rH v ◁ Φ) ≫ (X.rH v ◁ J') ≫ V ≫ ((wordDagger laws).adjoint Φ ▷ X.rH v) := by
        rw [← Category.assoc (X.rH v ◁ Jw), e1, Category.assoc]
    _ = (X.rH v ◁ Φ) ≫ V ≫ (J' ▷ X.rH v) ≫ ((wordDagger laws).adjoint Φ ▷ X.rH v) := by
        rw [← Category.assoc (X.rH v ◁ J') V, hnW, Category.assoc]
    _ = (X.rH v ◁ Φ) ≫ V ≫ ((wordDagger laws).adjoint Φ ▷ X.rH v) ≫ (Jw ▷ X.rH v) := by
        rw [← MonoidalCategory.comp_whiskerRight J', e2, MonoidalCategory.comp_whiskerRight]

/-! ### The projection rule on the words of wire letters and at every word -/

variable (X) in
/-- **The projection rule on the words of a class of letters for a class of maps** (Section 15): the cable of every
vacuum through every word of letters of the class is natural for every bimodule map of the class with an idempotent
nonzero multiple. -/
def ProjRuleOn (A : Fin R.letters → Prop) (Act : ∀ {u : List (Fin R.letters)}, R.OMap u u → Prop) : Prop :=
  ∀ (v : X.V) (u : List (Fin R.letters)), (∀ c ∈ u, A c) → ∀ J : R.OMap u u, Act J → R.OBimod laws J →
    ∀ c : L.K, c ≠ 0 → ocomp laws (c⁻¹ • J) (c⁻¹ • J) = c⁻¹ • J →
      ocomp laws (X.vcable v u) (otensor laws (oid laws (X.host v)) J) =
        ocomp laws (otensor laws J (oid laws (X.host v))) (X.vcable v u)

/-- **The projection rule at every word** (Lemmas 15.16 and 15.17): when the cables of the vacua through the words of
wire letters are natural for the idempotent multiples of the maps of a class, the cable of every vacuum through every
word is natural for every bimodule map with an idempotent nonzero multiple whose carried map is of the class. -/
theorem projRule_of_fused {Act : ∀ {u : List (Fin R.letters)}, R.OMap u u → Prop} (hw : X.ProjRuleOn F.wire Act)
    (v : X.V) {T : List (Fin R.letters)} (A : R.OMap T T) (hA : Act (F.flatConj A)) (hb : R.OBimod laws A)
    (c : L.K) (hc : c ≠ 0) (idem : ocomp laws (c⁻¹ • A) (c⁻¹ • A) = c⁻¹ • A) :
    ocomp laws (X.vcable v T) (otensor laws (oid laws (X.host v)) A) =
      ocomp laws (otensor laws A (oid laws (X.host v))) (X.vcable v T) :=
  natural_of_flat F hb v (hw v (F.flat T) (F.flat_wire T) (F.flatConj A) hA (F.obimod_flatConj hb) c hc
    (F.flatConj_idem hb idem))

/-- **The projection rule at every word in the form of the powers rule** (Section 15): a bimodule map `A` with
`A A = μ A` for a nonzero `μ`, whose carried map is of the class, is natural for the cable of every vacuum; `μ⁻¹ A` is
idempotent. -/
theorem projRule_of_fused_sq {Act : ∀ {u : List (Fin R.letters)}, R.OMap u u → Prop} (hw : X.ProjRuleOn F.wire Act)
    (v : X.V) {T : List (Fin R.letters)} (A : R.OMap T T) (hA : Act (F.flatConj A)) (hb : R.OBimod laws A)
    (μ : L.K) (hμ : μ ≠ 0) (hsq : ocomp laws A A = μ • A) :
    ocomp laws (X.vcable v T) (otensor laws (oid laws (X.host v)) A) =
      ocomp laws (otensor laws A (oid laws (X.host v))) (X.vcable v T) :=
  projRule_of_fused F hw v A hA hb μ hμ (by
    rw [ocomp_smul_left, ocomp_smul_right, hsq, smul_smul, smul_smul, mul_assoc, inv_mul_cancel₀ hμ, mul_one])

end RecordVacua

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
