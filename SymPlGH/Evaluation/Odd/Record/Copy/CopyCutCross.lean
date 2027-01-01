module

public import SymPlGH.Evaluation.Odd.Record.Copy.CopyCutLaws
public import SymPlGH.Evaluation.Odd.Record.VacuaCrossOfLetters
public import SymPlGH.Evaluation.Odd.Record.Whole.WholeLiftVacuaSlots
public import SymPlGH.Evaluation.Odd.Record.VacuumCutForms

@[expose] public section

attribute [local simp] Function.swap

/-!
# The self-crossing of a host passes a copy passing its letters (Lemmas 15.16 and 15.17, `CopyCutData.c_cross`)

Lemma 15.16 (the crossing of a vacuum with itself is the cable of its passages through its own
word cut by the projection), Lemma 15.17 (the passages are natural for the states of the vacuum), Lemma 15.17.

* `RecordDatum.wcable_state`: a state on the projection passed by the passages through the letters of a word, as the
  unit is, is passed by their cable: `(C ⊗ 1) cable = 1 ⊗ C`;
* `RecordDatum.cross_of_pass`: for the crossing `vcrossOf e e pass` of a host with itself, a state on `e` passed by
  the passages through the letters of the host word satisfies `X (c ⊗ 1) = (1 ⊗ c) e` (`CopyCutData.c_cross`);
* `RecordDatum.sletter_of_pass`: if a unitary passage through a letter passes the unit and the copy, the support
  `s` with `U^* c = b s` acts equally on both sides of the letter (`CopyCutData.s_letter`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Structure (cab)

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

/-- The cable of the trivial passages of the empty word is the identification of the two sides. -/
theorem cab_unitors {A B : WordCat laws} :
    cab ((λ_ A).hom ≫ (ρ_ A).inv) ((λ_ B).hom ≫ (ρ_ B).inv) = (λ_ (A ⊗ B)).hom ≫ (ρ_ (A ⊗ B)).inv := by
  unfold cab
  monoidal

/-- **A state passed by the passages through the letters of a word is passed by their cable.** -/
theorem wcable_state {h : WordCat laws} {E : h ⟶ h} {p : ∀ c, h ⊗ (⟨[c]⟩ : WordCat laws) ⟶ ⟨[c]⟩ ⊗ h}
    {C : 𝟙_ (WordCat laws) ⟶ h} (hCE : C ≫ E = C) :
    ∀ x : List (Fin R.letters), (∀ a ∈ x, (C ▷ (⟨[a]⟩ : WordCat laws)) ≫ p a =
      ((λ_ (⟨[a]⟩ : WordCat laws)).hom ≫ (ρ_ (⟨[a]⟩ : WordCat laws)).inv) ≫ ((⟨[a]⟩ : WordCat laws) ◁ C)) →
      (C ▷ (⟨x⟩ : WordCat laws)) ≫ wcable laws E p x =
        ((λ_ (⟨x⟩ : WordCat laws)).hom ≫ (ρ_ (⟨x⟩ : WordCat laws)).inv) ≫ ((⟨x⟩ : WordCat laws) ◁ C)
  | [], _ => by
    change (C ▷ 𝟙_ (WordCat laws)) ≫ (ρ_ h).hom ≫ E ≫ (λ_ h).inv =
      ((λ_ (𝟙_ (WordCat laws))).hom ≫ (ρ_ (𝟙_ (WordCat laws))).inv) ≫ (𝟙_ (WordCat laws) ◁ C)
    rw [MonoidalCategory.rightUnitor_naturality_assoc, reassoc_of% hCE,
      MonoidalCategory.leftUnitor_inv_naturality, unitors_equal, unitors_inv_equal]
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
  | a :: x, hx => by
    change (C ▷ ((⟨[a]⟩ : WordCat laws) ⊗ ⟨x⟩)) ≫ cab (p a) (wcable laws E p x) =
      ((λ_ ((⟨[a]⟩ : WordCat laws) ⊗ ⟨x⟩)).hom ≫ (ρ_ ((⟨[a]⟩ : WordCat laws) ⊗ ⟨x⟩)).inv) ≫
        (((⟨[a]⟩ : WordCat laws) ⊗ ⟨x⟩) ◁ C)
    rw [cab_natural_passing C (hx a List.mem_cons_self)
      (wcable_state hCE x fun b hb => hx b (List.mem_cons_of_mem a hb)), cab_unitors]

variable {w : List (Fin R.letters)} {e : R.OMap w w} {c : R.OMap [] w}
  {pass : ∀ a, R.OMap (w ++ [a]) ([a] ++ w)}

/-- **The self-crossing of a host passes a state passed by the passages through the letters of the host word**
(`CopyCutData.c_cross`): `X (c ⊗ 1) = (1 ⊗ c) e` for `X = (e ⊗ e) cable (e ⊗ e)`. -/
theorem cross_of_pass (he : R.OBimod laws e) (hee : ocomp laws e e = e) (hp : ∀ a, R.OBimod laws (pass a))
    (hc : R.OBimod laws c) (hce : ocomp laws e c = c)
    (hpass : ∀ a ∈ w, ocomp laws (pass a) (otensor laws c (oid laws [a])) = otensor laws (oid laws [a]) c) :
    ocomp laws (vcrossOf laws e e pass) (otensor laws c (oid laws w)) =
      ocomp laws (ocast R (List.append_nil w) rfl (otensor laws (oid laws w) c)) e := by
  have hX : R.OBimod laws (vcrossOf laws e e pass) :=
    obimod_ocomp (obimod_otensor he he) (obimod_ocomp (obimod_letterCable laws he hp _) (obimod_otensor he he))
  have h1 := obimod_otensor (obimod_oid laws w) hc
  have hE := wordRd_idem_of_omap laws he hee
  have hCE : wordRd laws c ≫ wordRd laws e = wordRd laws c := by
    rw [← wordRd_ocomp laws hc he, hce]
  have hpr : ∀ a ∈ w, (wordRd laws c ▷ (⟨[a]⟩ : WordCat laws)) ≫ wordRd laws (pass a) =
      ((λ_ (⟨[a]⟩ : WordCat laws)).hom ≫ (ρ_ (⟨[a]⟩ : WordCat laws)).inv) ≫
        ((⟨[a]⟩ : WordCat laws) ◁ wordRd laws c) := by
    intro a ha
    have k := congrArg (wordRd laws) (hpass a ha)
    rw [wordRd_ocomp laws (obimod_otensor hc (obimod_oid laws [a])) (hp a),
      wordRd_otensor laws hc (obimod_oid laws [a]), wordRd_otensor laws (obimod_oid laws [a]) hc, wordRd_oid,
      MonoidalCategory.tensorHom_id, MonoidalCategory.id_tensorHom] at k
    rw [k, leftUnitor_hom_word, Category.id_comp]
    exact (Category.id_comp _).symm
  have hcab := wcable_state hCE w hpr
  have hXr : wordRd laws (vcrossOf laws e e pass) =
      (wordRd laws e ⊗ₘ wordRd laws e) ≫ wcable laws (wordRd laws e) (fun a => wordRd laws (pass a)) w ≫
        (wordRd laws e ⊗ₘ wordRd laws e) := by
    unfold vcrossOf
    rw [wordRd_ocomp laws (obimod_ocomp (obimod_letterCable laws he hp _) (obimod_otensor he he))
        (obimod_otensor he he), wordRd_ocomp laws (obimod_otensor he he) (obimod_letterCable laws he hp _),
      wordRd_otensor laws he he, wordRd_letterCable laws he hp]
    simp only [Category.assoc]
  have key : (λ_ (⟨w⟩ : WordCat laws)).inv ≫ (wordRd laws c ▷ (⟨w⟩ : WordCat laws)) ≫
      wordRd laws (vcrossOf laws e e pass) =
        wordRd laws e ≫ (ρ_ (⟨w⟩ : WordCat laws)).inv ≫ ((⟨w⟩ : WordCat laws) ◁ wordRd laws c) := by
    have k1 : (wordRd laws c ▷ (⟨w⟩ : WordCat laws)) ≫ (wordRd laws e ⊗ₘ wordRd laws e) =
        (𝟙_ (WordCat laws) ◁ wordRd laws e) ≫ (wordRd laws c ▷ (⟨w⟩ : WordCat laws)) := by
      rw [MonoidalCategory.tensorHom_def', ← whisker_exchange_assoc, ← MonoidalCategory.comp_whiskerRight, hCE]
      rfl
    have k2 : ((⟨w⟩ : WordCat laws) ◁ wordRd laws c) ≫ (wordRd laws e ⊗ₘ wordRd laws e) =
        (wordRd laws e ▷ 𝟙_ (WordCat laws)) ≫ ((⟨w⟩ : WordCat laws) ◁ wordRd laws c) := by
      rw [MonoidalCategory.tensorHom_def, whisker_exchange_assoc, ← MonoidalCategory.whiskerLeft_comp, hCE]
      rfl
    rw [hXr, reassoc_of% k1, reassoc_of% hcab, k2, ← MonoidalCategory.leftUnitor_inv_naturality_assoc,
      ← MonoidalCategory.rightUnitor_inv_naturality_assoc]
    simp only [Iso.inv_hom_id_assoc]
    rw [reassoc_of% hE]
  refine wordRd_injective laws (obimod_ocomp hX (obimod_otensor hc (obimod_oid laws w)))
    (obimod_ocomp (obimod_ocast (List.append_nil w) rfl h1) he) ?_
  rw [wordRd_ocomp laws (obimod_otensor hc (obimod_oid laws w)) hX, wordRd_otensor laws hc (obimod_oid laws w),
    wordRd_oid, MonoidalCategory.tensorHom_id, wordRd_ocomp laws he (obimod_ocast (List.append_nil w) rfl h1),
    wordRd_ocast_append_nil, wordRd_otensor laws (obimod_oid laws w) hc, wordRd_oid, MonoidalCategory.id_tensorHom]
  rw [leftUnitor_inv_word, Category.id_comp] at key
  simpa only [Category.assoc] using key

/-- **The support of a copy passed by a passage as the unit is passes the letter** (`CopyCutData.s_letter`): with
`U^* c = b s`, the passage `p` unitary on the host carries `(U^* c) ⊗ 1` to `1 ⊗ (U^* c)`. -/
theorem sletter_of_pass {a : Fin R.letters} {unit : R.OMap [] w} {p : R.OMap (w ++ [a]) ([a] ++ w)}
    (he : R.OBimod laws e) (hu : R.OBimod laws unit) (hp : R.OBimod laws p) (hc : R.OBimod laws c)
    (hce : ocomp laws e c = c) (hunitary : ocomp laws (oadj laws p) p = otensor laws e (oid laws [a]))
    (hup : ocomp laws p (otensor laws unit (oid laws [a])) = otensor laws (oid laws [a]) unit)
    (hcp : ocomp laws p (otensor laws c (oid laws [a])) = otensor laws (oid laws [a]) c)
    {s : R.Reg → L.K} (hs : R.IsCentral s) {b : ℕ} (hb : (b : L.K) ≠ 0)
    (hnorm : ocomp laws (oadj laws unit) c = (b : L.K) • ocut R s (oid laws [])) :
    ocut R s (oid laws [a]) = rcut laws s (oid laws [a]) := by
  have hτ := obimod_ocomp (obimod_oadj laws hu) hc
  have hr : (wordRd laws c ≫ (wordDagger laws).adjoint (wordRd laws unit)) ▷ (⟨[a]⟩ : WordCat laws) =
      (⟨[a]⟩ : WordCat laws) ◁ (wordRd laws c ≫ (wordDagger laws).adjoint (wordRd laws unit)) := by
    have k1 := congrArg (wordRd laws) hunitary
    rw [wordRd_ocomp laws hp (obimod_oadj laws hp), wordRd_oadj laws hp,
      wordRd_otensor laws he (obimod_oid laws [a]), wordRd_oid, MonoidalCategory.tensorHom_id] at k1
    have k2 := congrArg (wordRd laws) hup
    rw [wordRd_ocomp laws (obimod_otensor hu (obimod_oid laws [a])) hp, wordRd_otensor laws hu (obimod_oid laws [a]),
      wordRd_otensor laws (obimod_oid laws [a]) hu, wordRd_oid, MonoidalCategory.tensorHom_id,
      MonoidalCategory.id_tensorHom] at k2
    have k3 := congrArg (wordRd laws) hcp
    rw [wordRd_ocomp laws (obimod_otensor hc (obimod_oid laws [a])) hp, wordRd_otensor laws hc (obimod_oid laws [a]),
      wordRd_otensor laws (obimod_oid laws [a]) hc, wordRd_oid, MonoidalCategory.tensorHom_id,
      MonoidalCategory.id_tensorHom] at k3
    have hCE : wordRd laws c ≫ wordRd laws e = wordRd laws c := by
      rw [← wordRd_ocomp laws hc he, hce]
    have k4 : (wordDagger laws).adjoint (wordRd laws p) ≫
        ((wordDagger laws).adjoint (wordRd laws unit) ▷ (⟨[a]⟩ : WordCat laws)) =
          (⟨[a]⟩ : WordCat laws) ◁ (wordDagger laws).adjoint (wordRd laws unit) := by
      have k := congrArg (wordDagger laws).adjoint k2
      rw [(wordDagger laws).adjoint_comp, (wordDagger laws).adjoint_whiskerRight] at k
      exact k.trans ((wordDagger laws).adjoint_whiskerLeft _ _)
    conv_lhs => rw [← hCE]
    rw [MonoidalCategory.comp_whiskerRight, MonoidalCategory.comp_whiskerRight, MonoidalCategory.whiskerLeft_comp,
      ← k1, Category.assoc, Category.assoc, k4, ← Category.assoc, k3]
  have hrec : otensor laws (ocomp laws (oadj laws unit) c) (oid laws [a]) =
      otensor laws (oid laws [a]) (ocomp laws (oadj laws unit) c) := by
    refine wordRd_injective laws (obimod_otensor hτ (obimod_oid laws [a])) (obimod_otensor (obimod_oid laws [a]) hτ) ?_
    rw [wordRd_otensor laws hτ (obimod_oid laws [a]), wordRd_otensor laws (obimod_oid laws [a]) hτ, wordRd_oid,
      MonoidalCategory.tensorHom_id, MonoidalCategory.id_tensorHom, wordRd_ocomp laws hc (obimod_oadj laws hu),
      wordRd_oadj laws hu]
    exact hr
  rw [hnorm, otensor_smul_left, otensor_smul_right, otensor_ocut_left laws hs, otensor_oid_oid] at hrec
  exact smul_right_injective _ hb hrec

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
