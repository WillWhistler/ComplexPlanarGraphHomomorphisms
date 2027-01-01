module

public import SymPlGH.Evaluation.Odd.Record.Whole.WholeVacua
public import SymPlGH.Evaluation.Odd.Structure.CableBraid

@[expose] public section

attribute [local simp] Function.swap

/-!
# Passages through a cup and through its snake partner cap

Lemma 15.17 (the passage through `Vᵛ` the genuine mate of the passage through `V` across the
cup of the wire), Lemma 15.17 (the passages of a host through the cups and caps of the letters), Lemma 13.25
(the snake identities).

An object `H` with a projection `E` passes two objects `A`, `B` by `p`, `q`; the cable of the two passages, `E` at
the end, is `cab p (q ≫ B ◁ E)`. In any monoidal category:

* if the cable passes a cup `η : 𝟙 → A B`, the passages absorb `E` on the right and `q` has a left inverse up to
  `E`, then the cable through `B A` passes the cap `κ : B A → 𝟙` paired with `η` by the snake identities
  (`cab_cap_of_cup`);
* in a monoidal dagger category, if the cable passes a cap `κ`, `E` is self-adjoint and both passages are
  coisometries up to `E` absorbing it, then the cable passes the cup `κ†` (`cab_cup_of_cap`).

At a record datum the record cable of a host through a two-letter word is the cable of the two passages
(`RecordDatum.wcable_pair`); the cup and cap laws of the passages of a host thus pass from a cup to its snake partner
cap (`RecordDatum.letterCable_cap_of_cup`) and from a cap to its adjoint cup (`RecordDatum.letterCable_cup_of_cap`).
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Structure (cab cab_unit_right cab_unitary' whiskerRight_cab)

section TwoCable

variable {C : Type*} [Category C] [MonoidalCategory C]

variable {H A B : C} {E : H ⟶ H}

/-- A passage cut by an idempotent on both sides absorbs it on the right. -/
theorem pass_absorb_right {p : H ⊗ A ⟶ A ⊗ H} (hEE : E ≫ E = E) (hs : E ▷ A ≫ p ≫ A ◁ E = p) :
    p ≫ A ◁ E = p := by
  rw [← hs, Category.assoc, Category.assoc, ← MonoidalCategory.whiskerLeft_comp, hEE]

/-- A passage cut by an idempotent on both sides absorbs it on the left. -/
theorem pass_absorb_left {p : H ⊗ A ⟶ A ⊗ H} (hEE : E ≫ E = E) (hs : E ▷ A ≫ p ≫ A ◁ E = p) :
    E ▷ A ≫ p = p := by
  rw [← hs, ← Category.assoc, ← comp_whiskerRight, hEE]

/-- **The cable through the snake partner cap** (Lemma 13.25): if the cable of `p` and `q` passes the cup
`η`, the passages absorb `E` on the right and `q` has a left inverse `r` up to `E`, the cable of `q` and `p` passes
the cap `κ` paired with `η` by the two snake identities. -/
theorem cab_cap_of_cup {p : H ⊗ A ⟶ A ⊗ H} {q : H ⊗ B ⟶ B ⊗ H} {η : 𝟙_ C ⟶ A ⊗ B} {κ : B ⊗ A ⟶ 𝟙_ C}
    {r : B ⊗ H ⟶ H ⊗ B} (hp : p ≫ A ◁ E = p) (hq : q ≫ B ◁ E = q) (hqr : q ≫ r = E ▷ B)
    (s1 : (λ_ A).inv ≫ η ▷ A ≫ (α_ A B A).hom ≫ A ◁ κ ≫ (ρ_ A).hom = 𝟙 A)
    (s2 : (ρ_ B).inv ≫ B ◁ η ≫ (α_ B A B).inv ≫ κ ▷ B ≫ (λ_ B).hom = 𝟙 B)
    (hcup : H ◁ η ≫ cab p (q ≫ B ◁ E) = (ρ_ H).hom ≫ (λ_ H).inv ≫ (η ⊗ₘ E)) :
    cab q (p ≫ A ◁ E) ≫ κ ▷ H ≫ (λ_ H).hom = (E ⊗ₘ κ) ≫ (ρ_ H).hom := by
  set M : (B ⊗ H) ⊗ A ⟶ H := (α_ B H A).hom ≫ B ◁ p ≫ (α_ B A H).inv ≫ κ ▷ H ≫ (λ_ H).hom with hMdef
  set T : B ⊗ H ⟶ H ⊗ B := (ρ_ (B ⊗ H)).inv ≫ (B ⊗ H) ◁ η ≫ (α_ (B ⊗ H) A B).inv ≫ M ▷ B with hTdef
  clear_value T M
  have hX : cab q (p ≫ A ◁ E) ≫ κ ▷ H ≫ (λ_ H).hom = (α_ H B A).inv ≫ q ▷ A ≫ M := by
    rw [hMdef]
    unfold cab
    rw [hp]
    monoidal
  have hME : M ≫ E = M := by
    calc M ≫ E = (α_ B H A).hom ≫ B ◁ p ≫ (α_ B A H).inv ≫ (κ ▷ H ≫ 𝟙_ C ◁ E) ≫ (λ_ H).hom := by
          rw [hMdef]
          monoidal
      _ = (α_ B H A).hom ≫ B ◁ p ≫ (α_ B A H).inv ≫ ((B ⊗ A) ◁ E ≫ κ ▷ H) ≫ (λ_ H).hom := by
          rw [whisker_exchange]
      _ = (α_ B H A).hom ≫ B ◁ (p ≫ A ◁ E) ≫ (α_ B A H).inv ≫ κ ▷ H ≫ (λ_ H).hom := by monoidal
      _ = M := by rw [hp, hMdef]
  have hTq : T ≫ q = B ◁ E := by
    calc T ≫ q = (ρ_ (B ⊗ H)).inv ≫ (B ⊗ H) ◁ η ≫ (α_ (B ⊗ H) A B).inv ≫
          ((α_ B H A).hom ≫ B ◁ p ≫ (α_ B A H).inv) ▷ B ≫ (α_ (B ⊗ A) H B).hom ≫
          (κ ▷ (H ⊗ B) ≫ 𝟙_ C ◁ q) ≫ (λ_ (B ⊗ H)).hom := by
          rw [hTdef, hMdef]
          monoidal
      _ = (ρ_ (B ⊗ H)).inv ≫ (B ⊗ H) ◁ η ≫ (α_ (B ⊗ H) A B).inv ≫
          ((α_ B H A).hom ≫ B ◁ p ≫ (α_ B A H).inv) ▷ B ≫ (α_ (B ⊗ A) H B).hom ≫
          ((B ⊗ A) ◁ q ≫ κ ▷ (B ⊗ H)) ≫ (λ_ (B ⊗ H)).hom := by
          rw [whisker_exchange]
      _ = B ◁ ((ρ_ H).inv ≫ H ◁ η ≫ cab p (q ≫ B ◁ E)) ≫ (α_ B (A ⊗ B) H).inv ≫ (α_ B A B).inv ▷ H ≫
          (κ ▷ B) ▷ H ≫ (λ_ B).hom ▷ H := by
          unfold cab
          rw [hq]
          monoidal
      _ = B ◁ ((ρ_ H).inv ≫ (ρ_ H).hom ≫ (λ_ H).inv ≫ (𝟙_ C ◁ E ≫ η ▷ H)) ≫ (α_ B (A ⊗ B) H).inv ≫
          (α_ B A B).inv ▷ H ≫ (κ ▷ B) ▷ H ≫ (λ_ B).hom ▷ H := by
          rw [hcup, MonoidalCategory.tensorHom_def']
      _ = B ◁ E ≫ ((ρ_ B).inv ≫ B ◁ η ≫ (α_ B A B).inv ≫ κ ▷ B ≫ (λ_ B).hom) ▷ H := by monoidal
      _ = B ◁ E := by rw [s2, MonoidalCategory.id_whiskerRight, Category.comp_id]
  have hqT : q ≫ T = E ▷ B := by
    have h1 : T ≫ E ▷ B = T := by
      rw [hTdef]
      simp only [Category.assoc, ← comp_whiskerRight, hME]
    have h2 : T ≫ E ▷ B = B ◁ E ≫ r := by
      rw [← hqr, ← Category.assoc, hTq]
    calc q ≫ T = q ≫ B ◁ E ≫ r := by rw [← h2, h1]
      _ = E ▷ B := by rw [← Category.assoc, hq, hqr]
  have hMT : M = T ▷ A ≫ (α_ H B A).hom ≫ H ◁ κ ≫ (ρ_ H).hom := by
    symm
    calc T ▷ A ≫ (α_ H B A).hom ≫ H ◁ κ ≫ (ρ_ H).hom
        = ((ρ_ (B ⊗ H)).inv ≫ (B ⊗ H) ◁ η ≫ (α_ (B ⊗ H) A B).inv) ▷ A ≫ (α_ ((B ⊗ H) ⊗ A) B A).hom ≫
          (M ▷ (B ⊗ A) ≫ H ◁ κ) ≫ (ρ_ H).hom := by
          rw [hTdef]
          monoidal
      _ = ((ρ_ (B ⊗ H)).inv ≫ (B ⊗ H) ◁ η ≫ (α_ (B ⊗ H) A B).inv) ▷ A ≫ (α_ ((B ⊗ H) ⊗ A) B A).hom ≫
          (((B ⊗ H) ⊗ A) ◁ κ ≫ M ▷ 𝟙_ C) ≫ (ρ_ H).hom := by
          rw [whisker_exchange]
      _ = (B ⊗ H) ◁ ((λ_ A).inv ≫ η ▷ A ≫ (α_ A B A).hom ≫ A ◁ κ ≫ (ρ_ A).hom) ≫ M := by monoidal
      _ = M := by rw [s1, MonoidalCategory.whiskerLeft_id, Category.id_comp]
  rw [hX, hMT]
  calc (α_ H B A).inv ≫ q ▷ A ≫ T ▷ A ≫ (α_ H B A).hom ≫ H ◁ κ ≫ (ρ_ H).hom
      = (α_ H B A).inv ≫ (q ≫ T) ▷ A ≫ (α_ H B A).hom ≫ H ◁ κ ≫ (ρ_ H).hom := by
        rw [comp_whiskerRight, Category.assoc]
    _ = (E ⊗ₘ κ) ≫ (ρ_ H).hom := by
        rw [hqT, MonoidalCategory.tensorHom_def]
        monoidal

variable [Preadditive C] [Linear ℂ C] [MonoidalPreadditive C] [MonoidalLinear ℂ C] (d : SymPlGH.MonoidalDagger C)

/-- **The cable through the adjoint cup of a cap**: if the cable of `q` and `p` passes the cap `κ`, `E` is
self-adjoint, both passages absorb `E` on the left, `p` absorbs it on the right and both are coisometries up to `E`,
the cable passes the cup `κ†`. -/
theorem cab_cup_of_cap {p : H ⊗ A ⟶ A ⊗ H} {q : H ⊗ B ⟶ B ⊗ H} {κ : B ⊗ A ⟶ 𝟙_ C}
    (hE : d.adjoint E = E) (hpl : E ▷ A ≫ p = p) (hpr : p ≫ A ◁ E = p) (hpu : d.adjoint p ≫ p = A ◁ E)
    (hql : E ▷ B ≫ q = q) (hqu : d.adjoint q ≫ q = B ◁ E)
    (hcap : cab q (p ≫ A ◁ E) ≫ κ ▷ H ≫ (λ_ H).hom = (E ⊗ₘ κ) ≫ (ρ_ H).hom) :
    H ◁ d.adjoint κ ≫ cab q (p ≫ A ◁ E) = (ρ_ H).hom ≫ (λ_ H).inv ≫ (d.adjoint κ ⊗ₘ E) := by
  rw [hpr] at hcap ⊢
  have hKK : d.adjoint (cab q p) ≫ cab q p = (B ⊗ A) ◁ E := cab_unitary' hqu hpu hpl
  have hEK : E ▷ (B ⊗ A) ≫ cab q p = cab q p := by rw [whiskerRight_cab, hql]
  have hadj := congrArg d.adjoint hcap
  simp only [d.adjoint_comp, d.adjoint_whiskerRight, d.adjoint_leftUnitor, d.adjoint_rightUnitor,
    Fine.adjoint_tensorHom' (D := d), hE, Category.assoc] at hadj
  calc H ◁ d.adjoint κ ≫ cab q p
      = (ρ_ H).hom ≫ ((ρ_ H).inv ≫ (E ⊗ₘ d.adjoint κ)) ≫ cab q p := by
        rw [MonoidalCategory.tensorHom_def']
        simp only [Category.assoc, hEK, Iso.hom_inv_id_assoc]
    _ = (ρ_ H).hom ≫ ((λ_ H).inv ≫ d.adjoint κ ▷ H ≫ d.adjoint (cab q p)) ≫ cab q p := by
        rw [hadj]
    _ = (ρ_ H).hom ≫ (λ_ H).inv ≫ (d.adjoint κ ⊗ₘ E) := by
        rw [Category.assoc, Category.assoc, hKK, MonoidalCategory.tensorHom_def]

end TwoCable

/-! ### The cable of a host through a two-letter word of a record -/

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} (laws : R.Laws)

/-- The word reading of the identity on `u` tensored with a bimodule map `g` is the left whiskering of the reading of
`g`. -/
theorem wordRd_otensor_oid_left (u : List (Fin R.letters)) {v v' : List (Fin R.letters)} {g : R.OMap v v'}
    (hg : R.OBimod laws g) :
    wordRd laws (otensor laws (oid laws u) g) = (⟨u⟩ : WordCat laws) ◁ wordRd laws g := by
  rw [wordRd_otensor laws (obimod_oid laws u) hg, wordRd_oid, MonoidalCategory.id_tensorHom]

/-- The word reading of a bimodule map `f` tensored with the identity on `v` is the right whiskering of the reading of
`f`. -/
theorem wordRd_otensor_oid_right {u u' : List (Fin R.letters)} {f : R.OMap u u'} (hf : R.OBimod laws f)
    (v : List (Fin R.letters)) :
    wordRd laws (otensor laws f (oid laws v)) = wordRd laws f ▷ (⟨v⟩ : WordCat laws) := by
  rw [wordRd_otensor laws hf (obimod_oid laws v), wordRd_oid, MonoidalCategory.tensorHom_id]

/-- **The cable of an opened word through a two-letter word is the cable of its two passages.** -/
theorem wcable_pair {h : WordCat laws} (E : h ⟶ h) (P : ∀ c, h ⊗ (⟨[c]⟩ : WordCat laws) ⟶ ⟨[c]⟩ ⊗ h)
    (x y : Fin R.letters) :
    wcable laws E P [x, y] =
      cab (A := (⟨[x]⟩ : WordCat laws)) (B := ⟨[y]⟩) (P x) (P y ≫ (⟨[y]⟩ : WordCat laws) ◁ E) := by
  have hy : wcable laws E P [y] = P y ≫ (⟨[y]⟩ : WordCat laws) ◁ E := by
    change cab (P y) ((ρ_ h).hom ≫ E ≫ (λ_ h).inv) = _
    rw [cab_unit_right, show (ρ_ (⟨[y]⟩ : WordCat laws)).hom = 𝟙 _ from rfl,
      show (ρ_ (⟨[y]⟩ : WordCat laws)).inv = 𝟙 _ from rfl, MonoidalCategory.whiskerLeft_id,
      MonoidalCategory.id_whiskerRight, Category.id_comp, Category.comp_id]
  change cab (P x) (wcable laws E P [y]) = _
  rw [hy]

variable {h : List (Fin R.letters)} {e : R.OMap h h} {pass : ∀ c, R.OMap (h ++ [c]) ([c] ++ h)}
  (he : R.OBimod laws e) (hp : ∀ c, R.OBimod laws (pass c))

include he hp in
/-- The record cup law of a host through a two-letter word, read on the opened words. -/
theorem cab_cup_of_letterCable {x y : Fin R.letters} {η : R.OMap [] [x, y]} (hη : R.OBimod laws η)
    (hcup : ocomp laws (letterCable laws e pass [x, y]) (otensor laws (oid laws h) η) =
      ocast R (List.append_nil _).symm rfl (otensor laws η e)) :
    (⟨h⟩ : WordCat laws) ◁ wordRd laws η ≫ cab (A := (⟨[x]⟩ : WordCat laws)) (B := ⟨[y]⟩) (wordRd laws (pass x))
      (wordRd laws (pass y) ≫ (⟨[y]⟩ : WordCat laws) ◁ wordRd laws e) =
        (ρ_ (⟨h⟩ : WordCat laws)).hom ≫ (λ_ (⟨h⟩ : WordCat laws)).inv ≫ (wordRd laws η ⊗ₘ wordRd laws e) := by
  have H := congrArg (wordRd laws) hcup
  rw [wordRd_ocomp laws (obimod_otensor (obimod_oid laws h) hη) (obimod_letterCable laws he hp _),
    wordRd_otensor_oid_left laws h hη, wordRd_letterCable laws he hp, wcable_pair, wordRd_ocast,
    wordRd_otensor laws hη he] at H
  rw [H, eqToHom_refl, Category.comp_id, show (λ_ (⟨h⟩ : WordCat laws)).inv = 𝟙 _ from rfl, Category.id_comp]
  rfl

include he hp in
/-- The record cup law of a host through a two-letter word, from its reading on the opened words. -/
theorem letterCable_cup_of_cab {x y : Fin R.letters} {η : R.OMap [] [x, y]} (hη : R.OBimod laws η)
    (hcup : (⟨h⟩ : WordCat laws) ◁ wordRd laws η ≫ cab (A := (⟨[x]⟩ : WordCat laws)) (B := ⟨[y]⟩)
      (wordRd laws (pass x)) (wordRd laws (pass y) ≫ (⟨[y]⟩ : WordCat laws) ◁ wordRd laws e) =
        (ρ_ (⟨h⟩ : WordCat laws)).hom ≫ (λ_ (⟨h⟩ : WordCat laws)).inv ≫ (wordRd laws η ⊗ₘ wordRd laws e)) :
    ocomp laws (letterCable laws e pass [x, y]) (otensor laws (oid laws h) η) =
      ocast R (List.append_nil _).symm rfl (otensor laws η e) := by
  refine wordRd_injective laws (obimod_ocomp (obimod_letterCable laws he hp _)
    (obimod_otensor (obimod_oid laws h) hη)) (obimod_ocast _ _ (obimod_otensor hη he)) ?_
  rw [wordRd_ocomp laws (obimod_otensor (obimod_oid laws h) hη) (obimod_letterCable laws he hp _),
    wordRd_otensor_oid_left laws h hη, wordRd_letterCable laws he hp, wcable_pair, wordRd_ocast,
    wordRd_otensor laws hη he, hcup, eqToHom_refl, Category.comp_id,
    show (λ_ (⟨h⟩ : WordCat laws)).inv = 𝟙 _ from rfl, Category.id_comp]
  rfl

include he hp in
/-- The record cap law of a host through a two-letter word, read on the opened words. -/
theorem cab_cap_of_letterCable {x y : Fin R.letters} {κ : R.OMap [x, y] []} (hκ : R.OBimod laws κ)
    (hcap : ocomp laws (otensor laws κ (oid laws h)) (letterCable laws e pass [x, y]) =
      ocast R rfl (List.append_nil _) (otensor laws e κ)) :
    cab (A := (⟨[x]⟩ : WordCat laws)) (B := ⟨[y]⟩) (wordRd laws (pass x))
      (wordRd laws (pass y) ≫ (⟨[y]⟩ : WordCat laws) ◁ wordRd laws e) ≫ wordRd laws κ ▷ (⟨h⟩ : WordCat laws) ≫
        (λ_ (⟨h⟩ : WordCat laws)).hom =
        (wordRd laws e ⊗ₘ wordRd laws κ) ≫ (ρ_ (⟨h⟩ : WordCat laws)).hom := by
  have H := congrArg (wordRd laws) hcap
  rw [wordRd_ocomp laws (obimod_letterCable laws he hp _) (obimod_otensor hκ (obimod_oid laws h)),
    wordRd_otensor_oid_right laws hκ h, wordRd_letterCable laws he hp, wcable_pair, wordRd_ocast,
    wordRd_otensor laws he hκ, eqToHom_refl, Category.id_comp] at H
  rw [show (λ_ (⟨h⟩ : WordCat laws)).hom = 𝟙 _ from rfl]
  erw [Category.comp_id, H]
  rfl

include he hp in
/-- The record cap law of a host through a two-letter word, from its reading on the opened words. -/
theorem letterCable_cap_of_cab {x y : Fin R.letters} {κ : R.OMap [x, y] []} (hκ : R.OBimod laws κ)
    (hcap : cab (A := (⟨[x]⟩ : WordCat laws)) (B := ⟨[y]⟩) (wordRd laws (pass x))
        (wordRd laws (pass y) ≫ (⟨[y]⟩ : WordCat laws) ◁ wordRd laws e) ≫ wordRd laws κ ▷ (⟨h⟩ : WordCat laws) ≫
          (λ_ (⟨h⟩ : WordCat laws)).hom =
        (wordRd laws e ⊗ₘ wordRd laws κ) ≫ (ρ_ (⟨h⟩ : WordCat laws)).hom) :
    ocomp laws (otensor laws κ (oid laws h)) (letterCable laws e pass [x, y]) =
      ocast R rfl (List.append_nil _) (otensor laws e κ) := by
  refine wordRd_injective laws (obimod_ocomp (obimod_otensor hκ (obimod_oid laws h))
    (obimod_letterCable laws he hp _)) (obimod_ocast _ _ (obimod_otensor he hκ)) ?_
  rw [wordRd_ocomp laws (obimod_letterCable laws he hp _) (obimod_otensor hκ (obimod_oid laws h)),
    wordRd_otensor_oid_right laws hκ h, wordRd_letterCable laws he hp, wcable_pair, wordRd_ocast,
    wordRd_otensor laws he hκ, eqToHom_refl, Category.id_comp]
  rw [show (λ_ (⟨h⟩ : WordCat laws)).hom = 𝟙 _ from rfl] at hcap
  erw [Category.comp_id] at hcap
  rw [hcap]
  rfl

include he in
/-- The word reading of an idempotent map is idempotent. -/
theorem wordRd_idem (hEE : ocomp laws e e = e) : wordRd laws e ≫ wordRd laws e = wordRd laws e := by
  rw [← wordRd_ocomp laws he he, hEE]

include he hp in
/-- If the passage at `c` is supported by the idempotent `e` on both sides, its word reading is the reading sandwiched
by the whiskered readings of `e`. -/
theorem wordRd_pass_supp {c : Fin R.letters}
    (hs : ocomp laws (otensor laws (oid laws [c]) e) (ocomp laws (pass c) (otensor laws e (oid laws [c]))) = pass c) :
    wordRd laws e ▷ (⟨[c]⟩ : WordCat laws) ≫ wordRd laws (pass c) ≫ (⟨[c]⟩ : WordCat laws) ◁ wordRd laws e =
      wordRd laws (pass c) := by
  have H := congrArg (wordRd laws) hs
  rw [wordRd_ocomp laws (obimod_ocomp (hp c) (obimod_otensor he (obimod_oid laws [c])))
      (obimod_otensor (obimod_oid laws [c]) he), wordRd_ocomp laws (obimod_otensor he (obimod_oid laws [c])) (hp c),
    wordRd_otensor_oid_right laws he, wordRd_otensor_oid_left laws [c] he, Category.assoc] at H
  exact H

include he hp in
/-- **A host passing a cup passes its snake partner cap** (Lemma 13.25): when the record cable of the host
through `[x, y]` passes the cup `η`, the passages are cut by the idempotent projection and the passage through `y`
is an isometry up to it, the cable through `[y, x]` passes the cap `κ` paired with `η` by the snake identities. -/
theorem letterCable_cap_of_cup {x y : Fin R.letters} {η : R.OMap [] [x, y]} {κ : R.OMap [y, x] []}
    (hη : R.OBimod laws η) (hκ : R.OBimod laws κ) (hEE : ocomp laws e e = e)
    (hsx : ocomp laws (otensor laws (oid laws [x]) e) (ocomp laws (pass x) (otensor laws e (oid laws [x]))) = pass x)
    (hsy : ocomp laws (otensor laws (oid laws [y]) e) (ocomp laws (pass y) (otensor laws e (oid laws [y]))) = pass y)
    (hry : ocomp laws (oadj laws (pass y)) (pass y) = otensor laws e (oid laws [y]))
    (s1 : ocomp laws (v := [x, y, x])
        (otensor laws (u := [x]) (v := [x]) (u' := [y, x]) (v' := []) (oid laws [x]) κ)
        (otensor laws (u := []) (v := [x, y]) (u' := [x]) (v' := [x]) η (oid laws [x])) = oid laws [x])
    (s2 : ocomp laws (v := [y, x, y])
        (otensor laws (u := [y, x]) (v := []) (u' := [y]) (v' := [y]) κ (oid laws [y]))
        (otensor laws (u := [y]) (v := [y]) (u' := []) (v' := [x, y]) (oid laws [y]) η) = oid laws [y])
    (hcup : ocomp laws (letterCable laws e pass [x, y]) (otensor laws (oid laws h) η) =
      ocast R (List.append_nil _).symm rfl (otensor laws η e)) :
    ocomp laws (otensor laws κ (oid laws h)) (letterCable laws e pass [y, x]) =
      ocast R rfl (List.append_nil _) (otensor laws e κ) := by
  have cE := wordRd_idem laws he hEE
  have cx := wordRd_pass_supp laws he hp hsx
  have cy := wordRd_pass_supp laws he hp hsy
  have cry : wordRd laws (pass y) ≫ wordRd laws (oadj laws (pass y)) = wordRd laws e ▷ (⟨[y]⟩ : WordCat laws) := by
    have H := congrArg (wordRd laws) hry
    rwa [wordRd_ocomp laws (hp y) (obimod_oadj laws (hp y)), wordRd_otensor_oid_right laws he] at H
  have c1 : (λ_ (⟨[x]⟩ : WordCat laws)).inv ≫ wordRd laws η ▷ (⟨[x]⟩ : WordCat laws) ≫
      (α_ (⟨[x]⟩ : WordCat laws) ⟨[y]⟩ ⟨[x]⟩).hom ≫ (⟨[x]⟩ : WordCat laws) ◁ wordRd laws κ ≫
        (ρ_ (⟨[x]⟩ : WordCat laws)).hom = 𝟙 _ := by
    have H : wordRd laws η ▷ (⟨[x]⟩ : WordCat laws) ≫ (⟨[x]⟩ : WordCat laws) ◁ wordRd laws κ = 𝟙 _ := by
      have e1 := wordRd_ocomp laws (u := [x]) (v := [x, y, x]) (w := [x]) (f := otensor laws η (oid laws [x]))
        (g := otensor laws (oid laws [x]) κ) (obimod_otensor hη (obimod_oid laws [x]))
        (obimod_otensor (obimod_oid laws [x]) hκ)
      rw [wordRd_otensor_oid_right laws hη, wordRd_otensor_oid_left laws [x] hκ] at e1
      exact e1.symm.trans ((congrArg (wordRd laws) s1).trans (wordRd_oid laws [x]))
    rw [show (λ_ (⟨[x]⟩ : WordCat laws)).inv = 𝟙 _ from rfl,
      show (α_ (⟨[x]⟩ : WordCat laws) ⟨[y]⟩ ⟨[x]⟩).hom = 𝟙 _ from rfl,
      show (ρ_ (⟨[x]⟩ : WordCat laws)).hom = 𝟙 _ from rfl]
    erw [Category.id_comp, Category.id_comp, Category.comp_id]
    exact H
  have c2 : (ρ_ (⟨[y]⟩ : WordCat laws)).inv ≫ (⟨[y]⟩ : WordCat laws) ◁ wordRd laws η ≫
      (α_ (⟨[y]⟩ : WordCat laws) ⟨[x]⟩ ⟨[y]⟩).inv ≫ wordRd laws κ ▷ (⟨[y]⟩ : WordCat laws) ≫
        (λ_ (⟨[y]⟩ : WordCat laws)).hom = 𝟙 _ := by
    have H : (⟨[y]⟩ : WordCat laws) ◁ wordRd laws η ≫ wordRd laws κ ▷ (⟨[y]⟩ : WordCat laws) = 𝟙 _ := by
      have e1 := wordRd_ocomp laws (u := [y]) (v := [y, x, y]) (w := [y]) (f := otensor laws (oid laws [y]) η)
        (g := otensor laws κ (oid laws [y])) (obimod_otensor (obimod_oid laws [y]) hη)
        (obimod_otensor hκ (obimod_oid laws [y]))
      rw [wordRd_otensor_oid_right laws hκ, wordRd_otensor_oid_left laws [y] hη] at e1
      exact e1.symm.trans ((congrArg (wordRd laws) s2).trans (wordRd_oid laws [y]))
    rw [show (ρ_ (⟨[y]⟩ : WordCat laws)).inv = 𝟙 _ from rfl,
      show (α_ (⟨[y]⟩ : WordCat laws) ⟨[x]⟩ ⟨[y]⟩).inv = 𝟙 _ from rfl,
      show (λ_ (⟨[y]⟩ : WordCat laws)).hom = 𝟙 _ from rfl]
    erw [Category.id_comp, Category.id_comp, Category.comp_id]
    exact H
  exact letterCable_cap_of_cab laws he hp hκ (cab_cap_of_cup (pass_absorb_right cE cx)
    (pass_absorb_right cE cy) cry c1 c2 (cab_cup_of_letterCable laws he hp hη hcup))

include he hp in
/-- **A host passing a cap passes its adjoint cup**: when the record cable of the host through `[x, y]` passes the
cap `κ`, the projection is a self-adjoint idempotent cutting the passages, and both passages are coisometries up to
it, the cable passes the cup `κ†`. -/
theorem letterCable_cup_of_cap {x y : Fin R.letters} {κ : R.OMap [x, y] []} (hκ : R.OBimod laws κ)
    (hE : oadj laws e = e) (hEE : ocomp laws e e = e)
    (hsx : ocomp laws (otensor laws (oid laws [x]) e) (ocomp laws (pass x) (otensor laws e (oid laws [x]))) = pass x)
    (hsy : ocomp laws (otensor laws (oid laws [y]) e) (ocomp laws (pass y) (otensor laws e (oid laws [y]))) = pass y)
    (hux : ocomp laws (pass x) (oadj laws (pass x)) = otensor laws (oid laws [x]) e)
    (huy : ocomp laws (pass y) (oadj laws (pass y)) = otensor laws (oid laws [y]) e)
    (hcap : ocomp laws (otensor laws κ (oid laws h)) (letterCable laws e pass [x, y]) =
      ocast R rfl (List.append_nil _) (otensor laws e κ)) :
    ocomp laws (letterCable laws e pass [x, y]) (otensor laws (oid laws h) (oadj laws κ)) =
      ocast R (List.append_nil _).symm rfl (otensor laws (oadj laws κ) e) := by
  have cE := wordRd_idem laws he hEE
  have cx := wordRd_pass_supp laws he hp hsx
  have cy := wordRd_pass_supp laws he hp hsy
  have cE' : (wordDagger laws).adjoint (wordRd laws e) = wordRd laws e := by rw [← wordRd_oadj laws he, hE]
  have cux : (wordDagger laws).adjoint (wordRd laws (pass x)) ≫ wordRd laws (pass x) =
      (⟨[x]⟩ : WordCat laws) ◁ wordRd laws e := by
    have H := congrArg (wordRd laws) hux
    rwa [wordRd_ocomp laws (obimod_oadj laws (hp x)) (hp x), wordRd_oadj laws (hp x),
      wordRd_otensor_oid_left laws [x] he] at H
  have cuy : (wordDagger laws).adjoint (wordRd laws (pass y)) ≫ wordRd laws (pass y) =
      (⟨[y]⟩ : WordCat laws) ◁ wordRd laws e := by
    have H := congrArg (wordRd laws) huy
    rwa [wordRd_ocomp laws (obimod_oadj laws (hp y)) (hp y), wordRd_oadj laws (hp y),
      wordRd_otensor_oid_left laws [y] he] at H
  refine letterCable_cup_of_cab laws he hp (obimod_oadj laws hκ) ?_
  rw [wordRd_oadj laws hκ]
  exact cab_cup_of_cap (wordDagger laws) cE' (pass_absorb_left cE cy) (pass_absorb_right cE cy) cuy
    (pass_absorb_left cE cx) cux
    (cab_cap_of_letterCable laws he hp hκ hcap)

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
