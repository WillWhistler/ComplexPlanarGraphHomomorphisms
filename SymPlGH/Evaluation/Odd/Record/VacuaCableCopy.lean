module

public import SymPlGH.Evaluation.Odd.Record.VacuaCrossOfTwists
public import SymPlGH.Evaluation.Odd.Record.Whole.WholeLiftWords

/-!
# The base cable is natural for the slot twists of a state passing the letters of the host word

Lemmas 15.16 and 15.17 (the copies of the centre pass the letters),
Lemma 13.27.

Let `E₀` be the projection of the host at the base, `p c` its passages through the letters, `C₀` its cable through its
own word and `x` a state of the host word passing every letter of that word: `p c (x ⊗ 1_c) = 1_c ⊗ x`. For a slot
twist `k`, write `E_k`, `p_k`, `C_k`, `x_k` for the twisted data. Then:

* the twisted state passes the twisted cable letter by letter: `C_k (x_k ⊗ 1) = 1 ⊗ x_k`
  (`state_pass_cab`, `RecordDatum.wcable_state_pass`);
* the crossing of the base with the twisted host and its reverse compose to the identity of the ranges
  (`RecordDatum.vcrossOf_twist_inv`, from the involutivity at the base for the inverse twist);
* hence the base cable is natural for the twisted state, `C₀ (1 ⊗ x_k) = (x_k ⊗ 1) E₀`
  (`state_cross_of_inv`, `RecordDatum.baseNat_otwist_of_passState`): apply the crossing of the base with the twisted
  host after its reverse to `x_k ⊗ 1`, using the naturality of the base cable for the twisted projection and the cuts
  of the cable by `E₀`.

This is the naturality of the base cable for the twisted copies of the centre, from the passages of the copies through
the wire letters.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory
open PlanarCounting.Statement (ExactFieldPresentation)

section Generic

variable {𝒞 : Type*} [Category 𝒞] [MonoidalCategory 𝒞]

/-- **A state passing two passages passes their cable.** -/
theorem state_pass_cab {W A B : 𝒞} (c : 𝟙_ 𝒞 ⟶ W) {P : W ⊗ A ⟶ A ⊗ W} {Q : W ⊗ B ⟶ B ⊗ W}
    (hP : (c ▷ A) ≫ P = (λ_ A).hom ≫ (ρ_ A).inv ≫ (A ◁ c))
    (hQ : (c ▷ B) ≫ Q = (λ_ B).hom ≫ (ρ_ B).inv ≫ (B ◁ c)) :
    (c ▷ (A ⊗ B)) ≫ Structure.cab P Q = (λ_ (A ⊗ B)).hom ≫ (ρ_ (A ⊗ B)).inv ≫ ((A ⊗ B) ◁ c) := by
  unfold Structure.cab
  calc (c ▷ (A ⊗ B)) ≫ (α_ W A B).inv ≫ (P ▷ B) ≫ (α_ A W B).hom ≫ (A ◁ Q) ≫ (α_ A B W).inv
      = (α_ (𝟙_ 𝒞) A B).inv ≫ (((c ▷ A) ≫ P) ▷ B) ≫ (α_ A W B).hom ≫ (A ◁ Q) ≫ (α_ A B W).inv := by
        monoidal
    _ = (α_ (𝟙_ 𝒞) A B).inv ≫ (((λ_ A).hom ≫ (ρ_ A).inv ≫ (A ◁ c)) ▷ B) ≫ (α_ A W B).hom ≫ (A ◁ Q) ≫
          (α_ A B W).inv := by rw [hP]
    _ = (λ_ (A ⊗ B)).hom ≫ (A ◁ (λ_ B).inv) ≫ (A ◁ ((c ▷ B) ≫ Q)) ≫ (α_ A B W).inv := by monoidal
    _ = _ := by rw [hQ]; monoidal

/-- **A crossing natural for a state, from the reverse crossing passing it** (Lemma 15.16): if the cable `C₀` of a
host cut by `E₀` is natural for the projection `E_k`, the twisted cable `C_k` passes the state `c` of the range of
`E_k`, and the cut crossing `(E_k ⊗ E₀) C_k (E₀ ⊗ E_k)` followed by `(E₀ ⊗ E_k) C₀ (E_k ⊗ E₀)` is `E_k ⊗ E₀`, then
`C₀ (1 ⊗ c) = (c ⊗ 1) E₀`. -/
theorem state_cross_of_inv {W : 𝒞} (E₀ Ek : W ⟶ W) (C0 Ck : W ⊗ W ⟶ W ⊗ W) (c : 𝟙_ 𝒞 ⟶ W)
    (hE₀ : E₀ ≫ E₀ = E₀) (hc : c ≫ Ek = c) (hin : (E₀ ▷ W) ≫ C0 = C0) (hout : C0 ≫ (W ◁ E₀) = C0)
    (hnat : (W ◁ Ek) ≫ C0 = C0 ≫ (Ek ▷ W))
    (hpass : (c ▷ W) ≫ Ck = (λ_ W).hom ≫ (ρ_ W).inv ≫ (W ◁ c))
    (hinv : ((Ek ⊗ₘ E₀) ≫ Ck ≫ (E₀ ⊗ₘ Ek)) ≫ ((E₀ ⊗ₘ Ek) ≫ C0 ≫ (Ek ⊗ₘ E₀)) = Ek ⊗ₘ E₀) :
    (W ◁ c) ≫ C0 = ((ρ_ W).hom ≫ E₀ ≫ (λ_ W).inv) ≫ (c ▷ W) := by
  have e1 : (c ▷ W) ≫ (Ek ⊗ₘ E₀) = (𝟙_ 𝒞 ◁ E₀) ≫ (c ▷ W) := by
    rw [MonoidalCategory.tensorHom_def, ← MonoidalCategory.comp_whiskerRight_assoc, hc, whisker_exchange]
  have e2 : (W ◁ c) ≫ (E₀ ⊗ₘ Ek) = (E₀ ▷ 𝟙_ 𝒞) ≫ (W ◁ c) := by
    rw [MonoidalCategory.tensorHom_def', ← MonoidalCategory.whiskerLeft_comp_assoc, hc, whisker_exchange]
  have hA : (c ▷ W) ≫ ((Ek ⊗ₘ E₀) ≫ Ck ≫ (E₀ ⊗ₘ Ek)) = (λ_ W).hom ≫ E₀ ≫ (ρ_ W).inv ≫ (W ◁ c) := by
    rw [reassoc_of% e1, reassoc_of% hpass, e2, MonoidalCategory.leftUnitor_naturality_assoc,
      ← MonoidalCategory.rightUnitor_inv_naturality_assoc, reassoc_of% hE₀]
  have hT : (W ◁ c) ≫ C0 ≫ (Ek ⊗ₘ E₀) = (W ◁ c) ≫ C0 := by
    rw [MonoidalCategory.tensorHom_def, ← reassoc_of% hnat, ← MonoidalCategory.whiskerLeft_comp_assoc, hc, hout]
  have hT2 : (E₀ ▷ 𝟙_ 𝒞) ≫ (W ◁ c) ≫ C0 = (W ◁ c) ≫ C0 := by
    rw [← reassoc_of% (whisker_exchange E₀ c), hin]
  have key : (λ_ W).hom ≫ E₀ ≫ (ρ_ W).inv ≫ (W ◁ c) ≫ C0 = (λ_ W).hom ≫ E₀ ≫ (λ_ W).inv ≫ (c ▷ W) :=
    calc (λ_ W).hom ≫ E₀ ≫ (ρ_ W).inv ≫ (W ◁ c) ≫ C0
        = (λ_ W).hom ≫ E₀ ≫ (ρ_ W).inv ≫ (W ◁ c) ≫ (E₀ ⊗ₘ Ek) ≫ C0 ≫ (Ek ⊗ₘ E₀) := by
          rw [reassoc_of% e2, hT, hT2]
      _ = ((c ▷ W) ≫ ((Ek ⊗ₘ E₀) ≫ Ck ≫ (E₀ ⊗ₘ Ek))) ≫ ((E₀ ⊗ₘ Ek) ≫ C0 ≫ (Ek ⊗ₘ E₀)) := by
          rw [hA]; simp only [Category.assoc]
      _ = (c ▷ W) ≫ (Ek ⊗ₘ E₀) := by rw [Category.assoc, hinv]
      _ = (𝟙_ 𝒞 ◁ E₀) ≫ (c ▷ W) := e1
      _ = (λ_ W).hom ≫ E₀ ≫ (λ_ W).inv ≫ (c ▷ W) := by
          rw [reassoc_of% (MonoidalCategory.leftUnitor_inv_naturality E₀), Iso.hom_inv_id_assoc]
  have k2 : E₀ ≫ (ρ_ W).inv ≫ (W ◁ c) ≫ C0 = E₀ ≫ (λ_ W).inv ≫ (c ▷ W) := (cancel_epi _).1 key
  have k3 : E₀ ≫ (ρ_ W).inv ≫ (W ◁ c) ≫ C0 = (ρ_ W).inv ≫ (W ◁ c) ≫ C0 := by
    rw [reassoc_of% (MonoidalCategory.rightUnitor_inv_naturality E₀), hT2]
  calc (W ◁ c) ≫ C0 = (ρ_ W).hom ≫ (ρ_ W).inv ≫ (W ◁ c) ≫ C0 := by rw [Iso.hom_inv_id_assoc]
    _ = (ρ_ W).hom ≫ E₀ ≫ (λ_ W).inv ≫ (c ▷ W) := by rw [← k3, k2]
    _ = _ := by simp only [Category.assoc]

end Generic

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} (laws : R.Laws)

section Cable

variable {laws} {h : WordCat laws} {E : h ⟶ h} {p : ∀ c, h ⊗ (⟨[c]⟩ : WordCat laws) ⟶ ⟨[c]⟩ ⊗ h}

/-- **A state of the passing word on the range of its projection, passing the letters of a word, passes the cable
through the word.** -/
theorem wcable_state_pass (x₀ : 𝟙_ (WordCat laws) ⟶ h) (hx : x₀ ≫ E = x₀) (S : Fin R.letters → Prop)
    (hp : ∀ c, S c → (x₀ ▷ (⟨[c]⟩ : WordCat laws)) ≫ p c =
      (λ_ (⟨[c]⟩ : WordCat laws)).hom ≫ (ρ_ (⟨[c]⟩ : WordCat laws)).inv ≫ ((⟨[c]⟩ : WordCat laws) ◁ x₀)) :
    ∀ x : List (Fin R.letters), (∀ c ∈ x, S c) → (x₀ ▷ (⟨x⟩ : WordCat laws)) ≫ wcable laws E p x =
      (λ_ (⟨x⟩ : WordCat laws)).hom ≫ (ρ_ (⟨x⟩ : WordCat laws)).inv ≫ ((⟨x⟩ : WordCat laws) ◁ x₀)
  | [], _ => by
    change (x₀ ▷ 𝟙_ (WordCat laws)) ≫ (ρ_ h).hom ≫ E ≫ (λ_ h).inv =
      (λ_ (𝟙_ (WordCat laws))).hom ≫ (ρ_ (𝟙_ (WordCat laws))).inv ≫ (𝟙_ (WordCat laws) ◁ x₀)
    rw [MonoidalCategory.rightUnitor_naturality_assoc, reassoc_of% hx]
    monoidal
  | c :: x, hS => by
    have hc := hp c (hS c List.mem_cons_self)
    have hx' := wcable_state_pass x₀ hx S hp x (fun d hd => hS d (List.mem_cons_of_mem c hd))
    change (x₀ ▷ ((⟨[c]⟩ : WordCat laws) ⊗ ⟨x⟩)) ≫ Structure.cab (p c) (wcable laws E p x) =
      (λ_ ((⟨[c]⟩ : WordCat laws) ⊗ ⟨x⟩)).hom ≫ (ρ_ ((⟨[c]⟩ : WordCat laws) ⊗ ⟨x⟩)).inv ≫
        (((⟨[c]⟩ : WordCat laws) ⊗ ⟨x⟩) ◁ x₀)
    exact state_pass_cab (A := (⟨[c]⟩ : WordCat laws)) (B := (⟨x⟩ : WordCat laws)) x₀ hc hx'

end Cable

section Base

variable {h : List (Fin R.letters)}

/-- **The reading of the crossing of two hosts** is the cable of the first through the word of the second, cut by the
projections. -/
theorem wordRd_vcrossOf {ev ew : R.OMap h h} {pv : ∀ c, R.OMap (h ++ [c]) ([c] ++ h)} (hev : R.OBimod laws ev)
    (hew : R.OBimod laws ew) (hpv : ∀ c, R.OBimod laws (pv c)) :
    wordRd laws (vcrossOf laws ev ew pv) = (wordRd laws ev ⊗ₘ wordRd laws ew) ≫
      wcable laws (wordRd laws ev) (fun c => wordRd laws (pv c)) h ≫ (wordRd laws ew ⊗ₘ wordRd laws ev) := by
  unfold vcrossOf
  rw [wordRd_ocomp laws (obimod_ocomp (obimod_letterCable laws hev hpv _) (obimod_otensor hev hew))
      (obimod_otensor hew hev),
    wordRd_ocomp laws (obimod_otensor hev hew) (obimod_letterCable laws hev hpv _),
    wordRd_otensor laws hev hew, wordRd_otensor laws hew hev, wordRd_letterCable laws hev hpv, Category.assoc]

/-- The vacuum crossing built from bimodule maps is a bimodule map. -/
theorem obimod_vcrossOf {ev ew : R.OMap h h} {pv : ∀ c, R.OMap (h ++ [c]) ([c] ++ h)} (hev : R.OBimod laws ev)
    (hew : R.OBimod laws ew) (hpv : ∀ c, R.OBimod laws (pv c)) : R.OBimod laws (vcrossOf laws ev ew pv) :=
  obimod_ocomp (obimod_otensor hew hev) (obimod_ocomp (obimod_letterCable laws hev hpv _) (obimod_otensor hev hew))

variable {e₀ : R.OMap h h} {pass₀ : ∀ c, R.OMap (h ++ [c]) ([c] ++ h)}

/-- **The crossing of the base with a twisted host after the reverse crossing** is the projection of the twisted host
beside that of the base, from the involutivity at the base for the inverse twist. -/
theorem vcrossOf_twist_inv (he : R.OBimod laws e₀) (hp : ∀ c, R.OBimod laws (pass₀ c)) (k : R.Perms)
    (hb : ocomp laws (otwist laws k⁻¹ (vcrossOf laws e₀ (otwist laws k⁻¹⁻¹ e₀) pass₀))
      (vcrossOf laws e₀ (otwist laws k⁻¹ e₀) pass₀) = otensor laws e₀ (otwist laws k⁻¹ e₀)) :
    ocomp laws (vcrossOf laws e₀ (otwist laws k e₀) pass₀)
        (vcrossOf laws (otwist laws k e₀) e₀ (fun c => otwist laws k (pass₀ c))) =
      otensor laws (otwist laws k e₀) e₀ := by
  rw [inv_inv] at hb
  have hX := obimod_vcrossOf laws he (obimod_otwist laws k he) hp
  have hY := obimod_vcrossOf laws he (obimod_otwist laws k⁻¹ he) hp
  have h1 := congrArg (otwist laws k) hb
  rw [otwist_ocomp laws k (obimod_otwist laws k⁻¹ hX).1, ← otwist_mul, mul_inv_cancel, otwist_one laws hX.1,
    otwist_vcrossOf laws k _ pass₀ he.1, ← otwist_mul, mul_inv_cancel, otwist_one laws he.1, otwist_otensor,
    ← otwist_mul, mul_inv_cancel, otwist_one laws he.1] at h1
  exact h1

/-- **The base cable is natural for the slot twist of a state passing the letters of the host word**
(Lemmas 13.27, 15.16 and 15.17): for a state `x` on the range of the projection, passing the base passages
through the letters of the host word, the base cable through the host word is natural for its twist by `k`, given the
naturality of the base cable for the twisted projection and the involutivity at the base for `k⁻¹`. -/
theorem baseNat_otwist_of_passState {x : R.OMap [] h} (he : R.OBimod laws e₀) (hp : ∀ c, R.OBimod laws (pass₀ c))
    (hx : R.OBimod laws x) (he_idem : ocomp laws e₀ e₀ = e₀) (hxe : ocomp laws e₀ x = x)
    (hsupp : ∀ c, ocomp laws (otensor laws (oid laws [c]) e₀) (ocomp laws (pass₀ c) (otensor laws e₀ (oid laws [c]))) =
      pass₀ c)
    (S : Fin R.letters → Prop) (hS : ∀ c ∈ h, S c)
    (hxp : ∀ c, S c → ocomp laws (pass₀ c) (otensor laws x (oid laws [c])) = otensor laws (oid laws [c]) x)
    (k : R.Perms)
    (hbE : CabNat (h := (⟨h⟩ : WordCat laws)) (wordRd laws e₀) (fun c => wordRd laws (pass₀ c))
      (wordRd laws (otwist laws k e₀)))
    (hb : ocomp laws (otwist laws k⁻¹ (vcrossOf laws e₀ (otwist laws k⁻¹⁻¹ e₀) pass₀))
      (vcrossOf laws e₀ (otwist laws k⁻¹ e₀) pass₀) = otensor laws e₀ (otwist laws k⁻¹ e₀)) :
    CabNat (h := (⟨h⟩ : WordCat laws)) (wordRd laws e₀) (fun c => wordRd laws (pass₀ c))
      (wordRd laws (otwist laws k x)) := by
  have hek := obimod_otwist laws k he
  have hxk := obimod_otwist laws k hx
  have hpk := fun c => obimod_otwist laws k (hp c)
  have hE : wordRd laws e₀ ≫ wordRd laws e₀ = wordRd laws e₀ := by rw [← wordRd_ocomp laws he he, he_idem]
  have hc : wordRd laws (otwist laws k x) ≫ wordRd laws (otwist laws k e₀) = wordRd laws (otwist laws k x) := by
    rw [← wordRd_ocomp laws hxk hek, ← otwist_ocomp laws k he.1, hxe]
  have hs : ∀ c, (wordRd laws e₀ ▷ (⟨[c]⟩ : WordCat laws)) ≫ wordRd laws (pass₀ c) ≫
      ((⟨[c]⟩ : WordCat laws) ◁ wordRd laws e₀) = wordRd laws (pass₀ c) := fun c => by
    have h1 := congrArg (wordRd laws) (hsupp c)
    rw [wordRd_ocomp laws (obimod_ocomp (hp c) (obimod_otensor he (obimod_oid laws [c])))
        (obimod_otensor (obimod_oid laws [c]) he), wordRd_ocomp laws (obimod_otensor he (obimod_oid laws [c])) (hp c),
      wordRd_otensor laws he (obimod_oid laws [c]), wordRd_otensor laws (obimod_oid laws [c]) he, wordRd_oid,
      MonoidalCategory.tensorHom_id, MonoidalCategory.id_tensorHom, Category.assoc] at h1
    exact h1
  have hps : ∀ c, (wordRd laws e₀ ▷ (⟨[c]⟩ : WordCat laws)) ≫ wordRd laws (pass₀ c) = wordRd laws (pass₀ c) :=
    fun c => by
      conv_lhs => rw [← hs c]
      rw [← MonoidalCategory.comp_whiskerRight_assoc, hE]
      exact hs c
  have hpr : ∀ c, wordRd laws (pass₀ c) ≫ ((⟨[c]⟩ : WordCat laws) ◁ wordRd laws e₀) = wordRd laws (pass₀ c) :=
    fun c => by
      conv_lhs => rw [← hs c]
      rw [Category.assoc, Category.assoc, ← MonoidalCategory.whiskerLeft_comp, hE]
      exact hs c
  have hl : ∀ c, S c → (wordRd laws (otwist laws k x) ▷ (⟨[c]⟩ : WordCat laws)) ≫
      wordRd laws (otwist laws k (pass₀ c)) = (λ_ (⟨[c]⟩ : WordCat laws)).hom ≫ (ρ_ (⟨[c]⟩ : WordCat laws)).inv ≫
        ((⟨[c]⟩ : WordCat laws) ◁ wordRd laws (otwist laws k x)) := fun c hcS => by
    have h1 := congrArg (fun f => wordRd laws (otwist laws k f)) (hxp c hcS)
    rw [otwist_ocomp laws k (hp c).1, otwist_otensor, otwist_otensor, otwist_oid,
      wordRd_ocomp laws (obimod_otensor hxk (obimod_oid laws [c])) (hpk c),
      wordRd_otensor laws hxk (obimod_oid laws [c]), wordRd_otensor laws (obimod_oid laws [c]) hxk, wordRd_oid,
      MonoidalCategory.tensorHom_id, MonoidalCategory.id_tensorHom] at h1
    have hlu : (λ_ (⟨[c]⟩ : WordCat laws)).hom = 𝟙 _ := rfl
    have hru : (ρ_ (⟨[c]⟩ : WordCat laws)).inv = 𝟙 _ := rfl
    rw [hlu, hru, Category.id_comp, Category.id_comp]
    exact h1
  have hpass := wcable_state_pass (wordRd laws (otwist laws k x)) hc S hl h hS
  have hinv : ((wordRd laws (otwist laws k e₀) ⊗ₘ wordRd laws e₀) ≫
      wcable laws (wordRd laws (otwist laws k e₀)) (fun c => wordRd laws (otwist laws k (pass₀ c))) h ≫
        (wordRd laws e₀ ⊗ₘ wordRd laws (otwist laws k e₀))) ≫
      ((wordRd laws e₀ ⊗ₘ wordRd laws (otwist laws k e₀)) ≫
        wcable laws (wordRd laws e₀) (fun c => wordRd laws (pass₀ c)) h ≫
          (wordRd laws (otwist laws k e₀) ⊗ₘ wordRd laws e₀)) =
      wordRd laws (otwist laws k e₀) ⊗ₘ wordRd laws e₀ := by
    have h1 := congrArg (wordRd laws) (vcrossOf_twist_inv laws he hp k hb)
    rw [wordRd_ocomp laws (obimod_vcrossOf laws hek he hpk) (obimod_vcrossOf laws he hek hp),
      wordRd_vcrossOf laws hek he hpk, wordRd_vcrossOf laws he hek hp, wordRd_otensor laws hek he] at h1
    exact h1
  exact state_cross_of_inv (wordRd laws e₀) (wordRd laws (otwist laws k e₀))
    (wcable laws (wordRd laws e₀) (fun c => wordRd laws (pass₀ c)) h)
    (wcable laws (wordRd laws (otwist laws k e₀)) (fun c => wordRd laws (otwist laws k (pass₀ c))) h)
    (wordRd laws (otwist laws k x)) hE hc (wcable_supp hE hps h) (cabNat_wcable_right hE hpr h) hbE hpass hinv

end Base

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
