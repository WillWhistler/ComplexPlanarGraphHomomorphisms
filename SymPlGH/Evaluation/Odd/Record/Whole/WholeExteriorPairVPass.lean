module

public import SymPlGH.Evaluation.Odd.Record.Whole.WholeExteriorPairRight
public import SymPlGH.Evaluation.Odd.Record.Whole.WholeExteriorCut

@[expose] public section

attribute [local simp] Function.swap

/-!
# The vacua pass the actions on the pair words

Lemma 15.17 (the passage of a word through a word is the cable of the passages through its
letters), Lemma 15.17 (the C-actions are natural for the code passages: the cable of the fine passages), Lemma 15.16
(the passages of the vacua through the letters, their crossings, the braid relation), Lemma 15.17 (the two exterior
actions are natural for the passages, being built from actions, crossings and caps).

A vacuum `w` passes a map `g` of opened words (`RecordVacua.VPasses`) when its cables through the source and the target
intertwine `g`: `(1 ⊗ g) c_{w,u'} = c_{w,u} (g ⊗ 1)`. This is kept by composition, whiskering, tensor products, casts
and adjoints, and holds for the identities, the caps of the letters (the cap squares), the projections and the
passages of the vacua through the letters (the braid relation) and their cables. So every vacuum passes the actions
of a vacuum on a pair word through its half-passage, or the cable, and a contraction by caps
(`RecordVacua.vpasses_passLeft`, `vpasses_passRight`, `vpasses_cableLeft`), in particular the contractions of the
fused pairs (`vpasses_pairContract`, `vpasses_pairContractRight`). An action passed by `w` and absorbing the projection
of its vacuum satisfies the square of the pair laws, the crossing of `w` with the host replacing its cable through the
host (`RecordVacua.pass_left_of_vpasses`, `pass_right_of_vpasses`).
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Structure (cab whiskerLeft_tensorHom_cab)

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

namespace RecordVacua

variable (X : RecordVacua laws)

set_option hygiene false in
local notation "Wc" w:max u:max => wcable laws (X.rE w) (fun c => X.rP w c) u

/-- **A vacuum passes a map of opened words**: its cables through the source and the target intertwine the map. -/
def VPasses (w : X.V) {u u' : List (Fin R.letters)} (g : (⟨u⟩ : WordCat laws) ⟶ ⟨u'⟩) : Prop :=
  (X.rH w ◁ g) ≫ Wc w u' = Wc w u ≫ (g ▷ X.rH w)

variable {X}

/-- Passing the vacuum is preserved by composition. -/
theorem vpasses_comp {w : X.V} {u v u' : List (Fin R.letters)} {f : (⟨u⟩ : WordCat laws) ⟶ ⟨v⟩}
    {g : (⟨v⟩ : WordCat laws) ⟶ ⟨u'⟩} (pf : X.VPasses w f) (pg : X.VPasses w g) : X.VPasses w (f ≫ g) := by
  unfold VPasses at *
  rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, pg, ← Category.assoc, pf, Category.assoc,
    ← MonoidalCategory.comp_whiskerRight]

/-- The identity passes the vacuum. -/
theorem vpasses_id (w : X.V) (u : List (Fin R.letters)) : X.VPasses w (𝟙 (⟨u⟩ : WordCat laws)) := by
  unfold VPasses
  rw [MonoidalCategory.whiskerLeft_id, MonoidalCategory.id_whiskerRight, Category.id_comp, Category.comp_id]

variable (hX : X.RecordLaws)
include hX

/-- The cable of a vacuum through a juxtaposed word is the juxtaposition of its cables. -/
theorem wcable_append_vac (w : X.V) (u v : List (Fin R.letters)) : Wc w (u ++ v) = cab (Wc w u) (Wc w v) :=
  wcable_append (we_idem (vacuaOfLaws_laws hX) w) (fun c => rE_rP hX w c) u v

/-- Passing the vacuum is preserved by right whiskering. -/
theorem vpasses_whiskerRight {w : X.V} {u u' : List (Fin R.letters)} {f : (⟨u⟩ : WordCat laws) ⟶ ⟨u'⟩}
    (pf : X.VPasses w f) (v : List (Fin R.letters)) :
    X.VPasses w (u := u ++ v) (u' := u' ++ v) (f ▷ (⟨v⟩ : WordCat laws)) := by
  unfold VPasses at *
  rw [wcable_append_vac hX w u' v, wcable_append_vac hX w u v]
  unfold cab
  calc (X.rH w ◁ (f ▷ (⟨v⟩ : WordCat laws))) ≫ (α_ _ _ _).inv ≫ ((Wc w u') ▷ (⟨v⟩ : WordCat laws)) ≫
        (α_ _ _ _).hom ≫ ((⟨u'⟩ : WordCat laws) ◁ Wc w v) ≫ (α_ _ _ _).inv
      = (α_ _ _ _).inv ≫ (((X.rH w ◁ f) ≫ Wc w u') ▷ (⟨v⟩ : WordCat laws)) ≫ (α_ _ _ _).hom ≫
        ((⟨u'⟩ : WordCat laws) ◁ Wc w v) ≫ (α_ _ _ _).inv := by
        simp only [MonoidalCategory.comp_whiskerRight]
        monoidal
    _ = (α_ _ _ _).inv ≫ ((Wc w u ≫ (f ▷ X.rH w)) ▷ (⟨v⟩ : WordCat laws)) ≫ (α_ _ _ _).hom ≫
        ((⟨u'⟩ : WordCat laws) ◁ Wc w v) ≫ (α_ _ _ _).inv := by rw [pf]
    _ = (α_ _ _ _).inv ≫ ((Wc w u) ▷ (⟨v⟩ : WordCat laws)) ≫ (α_ _ _ _).hom ≫
        ((f ▷ (X.rH w ⊗ (⟨v⟩ : WordCat laws))) ≫ ((⟨u'⟩ : WordCat laws) ◁ Wc w v)) ≫ (α_ _ _ _).inv := by
        simp only [MonoidalCategory.comp_whiskerRight]
        monoidal
    _ = (α_ _ _ _).inv ≫ ((Wc w u) ▷ (⟨v⟩ : WordCat laws)) ≫ (α_ _ _ _).hom ≫
        (((⟨u⟩ : WordCat laws) ◁ Wc w v) ≫ (f ▷ ((⟨v⟩ : WordCat laws) ⊗ X.rH w))) ≫ (α_ _ _ _).inv := by
        rw [← MonoidalCategory.whisker_exchange]
    _ = _ := by monoidal

/-- Passing the vacuum is preserved by left whiskering. -/
theorem vpasses_whiskerLeft {w : X.V} {v v' : List (Fin R.letters)} {g : (⟨v⟩ : WordCat laws) ⟶ ⟨v'⟩}
    (pg : X.VPasses w g) (u : List (Fin R.letters)) :
    X.VPasses w (u := u ++ v) (u' := u ++ v') ((⟨u⟩ : WordCat laws) ◁ g) := by
  unfold VPasses at *
  rw [wcable_append_vac hX w u v', wcable_append_vac hX w u v]
  unfold cab
  calc (X.rH w ◁ ((⟨u⟩ : WordCat laws) ◁ g)) ≫ (α_ _ _ _).inv ≫ ((Wc w u) ▷ (⟨v'⟩ : WordCat laws)) ≫
        (α_ _ _ _).hom ≫ ((⟨u⟩ : WordCat laws) ◁ Wc w v') ≫ (α_ _ _ _).inv
      = (α_ _ _ _).inv ≫ (((X.rH w ⊗ (⟨u⟩ : WordCat laws)) ◁ g) ≫ ((Wc w u) ▷ (⟨v'⟩ : WordCat laws))) ≫
        (α_ _ _ _).hom ≫ ((⟨u⟩ : WordCat laws) ◁ Wc w v') ≫ (α_ _ _ _).inv := by monoidal
    _ = (α_ _ _ _).inv ≫ (((Wc w u) ▷ (⟨v⟩ : WordCat laws)) ≫ (((⟨u⟩ : WordCat laws) ⊗ X.rH w) ◁ g)) ≫
        (α_ _ _ _).hom ≫ ((⟨u⟩ : WordCat laws) ◁ Wc w v') ≫ (α_ _ _ _).inv := by
        rw [MonoidalCategory.whisker_exchange]
    _ = (α_ _ _ _).inv ≫ ((Wc w u) ▷ (⟨v⟩ : WordCat laws)) ≫ (α_ _ _ _).hom ≫
        ((⟨u⟩ : WordCat laws) ◁ ((X.rH w ◁ g) ≫ Wc w v')) ≫ (α_ _ _ _).inv := by
        simp only [MonoidalCategory.whiskerLeft_comp]
        monoidal
    _ = (α_ _ _ _).inv ≫ ((Wc w u) ▷ (⟨v⟩ : WordCat laws)) ≫ (α_ _ _ _).hom ≫
        ((⟨u⟩ : WordCat laws) ◁ (Wc w v ≫ (g ▷ X.rH w))) ≫ (α_ _ _ _).inv := by rw [pg]
    _ = _ := by
        simp only [MonoidalCategory.whiskerLeft_comp]
        monoidal

/-- Passing the vacuum is preserved by tensor products. -/
theorem vpasses_tensorHom {w : X.V} {u u' v v' : List (Fin R.letters)} {f : (⟨u⟩ : WordCat laws) ⟶ ⟨u'⟩}
    {g : (⟨v⟩ : WordCat laws) ⟶ ⟨v'⟩} (pf : X.VPasses w f) (pg : X.VPasses w g) :
    X.VPasses w (u := u ++ v) (u' := u' ++ v') (f ⊗ₘ g) := by
  rw [MonoidalCategory.tensorHom_def]
  exact vpasses_comp (vpasses_whiskerRight hX pf v) (vpasses_whiskerLeft hX pg u')

/-- **A vacuum passes the adjoint of a map it passes**, its cables being unitary on their ranges. -/
theorem vpasses_adjoint {w : X.V} {u u' : List (Fin R.letters)} {f : (⟨u⟩ : WordCat laws) ⟶ ⟨u'⟩}
    (pf : X.VPasses w f) : X.VPasses w ((wordDagger laws).adjoint f) := by
  have hY := vacuaOfLaws_laws hX
  unfold VPasses at *
  have ha := congrArg (wordDagger laws).adjoint pf
  simp only [(wordDagger laws).adjoint_comp, (wordDagger laws).adjoint_whiskerLeft,
    (wordDagger laws).adjoint_whiskerRight] at ha
  set fa := (wordDagger laws).adjoint f
  calc (X.rH w ◁ fa) ≫ Wc w u = (X.rE w ▷ (⟨u'⟩ : WordCat laws)) ≫ (X.rH w ◁ fa) ≫ Wc w u := by
        rw [← MonoidalCategory.whisker_exchange_assoc, vcab_supp_left hY]
    _ = (Wc w u' ≫ (wordDagger laws).adjoint (Wc w u')) ≫ (X.rH w ◁ fa) ≫ Wc w u := by
        rw [vcab_unitary hY]
    _ = Wc w u' ≫ (fa ▷ X.rH w) ≫ ((wordDagger laws).adjoint (Wc w u) ≫ Wc w u) := by
        rw [Category.assoc, ← Category.assoc ((wordDagger laws).adjoint (Wc w u')), ha]
        simp only [Category.assoc]
    _ = Wc w u' ≫ (fa ▷ X.rH w) := by
        rw [vcab_unitary' hY, ← MonoidalCategory.whisker_exchange, ← Category.assoc, vcab_supp_right hY]

/-! ### The maps of record words passed by the vacua -/

omit hX in
/-- A vacuum passes the cast of a record map it passes. -/
theorem vpasses_ocast {w : X.V} {u v u' v' : List (Fin R.letters)} (hu : u = u') (hv : v = v') {g : R.OMap u v}
    (pg : X.VPasses w (wordRd laws g)) : X.VPasses w (wordRd laws (ocast R hu hv g)) := by
  subst hu hv
  exact pg

omit hX in
/-- The word reading of a composite of maps passing the vacuum passes it. -/
theorem vpasses_ocomp {w : X.V} {u v u' : List (Fin R.letters)} {f : R.OMap u v} {g : R.OMap v u'}
    (hf : R.OBimod laws f) (hg : R.OBimod laws g) (pf : X.VPasses w (wordRd laws f))
    (pg : X.VPasses w (wordRd laws g)) : X.VPasses w (wordRd laws (ocomp laws g f)) := by
  rw [wordRd_ocomp laws hf hg]
  exact vpasses_comp pf pg

/-- The word reading of a tensor product of maps passing the vacuum passes it. -/
theorem vpasses_otensor {w : X.V} {u u' v v' : List (Fin R.letters)} {f : R.OMap u u'} {g : R.OMap v v'}
    (hf : R.OBimod laws f) (hg : R.OBimod laws g) (pf : X.VPasses w (wordRd laws f))
    (pg : X.VPasses w (wordRd laws g)) : X.VPasses w (wordRd laws (otensor laws f g)) := by
  rw [wordRd_otensor laws hf hg]
  exact vpasses_tensorHom hX pf pg

omit hX in
/-- The word reading of the identity passes the vacuum. -/
theorem vpasses_oid (w : X.V) (u : List (Fin R.letters)) : X.VPasses w (wordRd laws (oid laws u)) := by
  rw [wordRd_oid]
  exact vpasses_id w u

/-- The word reading of the adjoint of a map passing the vacuum passes it. -/
theorem vpasses_oadj {w : X.V} {u u' : List (Fin R.letters)} {f : R.OMap u u'} (hf : R.OBimod laws f)
    (pf : X.VPasses w (wordRd laws f)) : X.VPasses w (wordRd laws (oadj laws f)) := by
  rw [wordRd_oadj laws hf]
  exact vpasses_adjoint hX pf

/-- **A vacuum passes the passage of every vacuum through a letter** (the braid relation). -/
theorem vpasses_rP (w v : X.V) (c : Fin R.letters) : X.VPasses w (u := X.host v ++ [c]) (u' := [c] ++ X.host v)
    (X.rP v c) := by
  have hY := vacuaOfLaws_laws hX
  have h := ExteriorActions.vpasses_pass hX w v c
  unfold VPasses
  calc (X.rH w ◁ X.rP v c) ≫ Wc w ([c] ++ X.host v)
      = (X.rE w ⊗ₘ X.rP v c) ≫ Wc w ([c] ++ X.host v) := by
        rw [MonoidalCategory.tensorHom_def, Category.assoc, ← MonoidalCategory.whisker_exchange_assoc]
        erw [vcab_supp_left hY]
    _ = Wc w (X.host v ++ [c]) ≫ (X.rP v c ⊗ₘ X.rE w) := h
    _ = Wc w (X.host v ++ [c]) ≫ (X.rP v c ▷ X.rH w) := by
        rw [MonoidalCategory.tensorHom_def', ← Category.assoc]
        erw [vcab_supp_right hY]

omit hX in
/-- **A vacuum passes the caps of the letters** (the cap squares). -/
theorem vpasses_ocap (hcc : X.CupCap) (w : X.V) (c : Fin R.letters) : X.VPasses w (wordRd laws (ocap laws c)) := by
  have h := congrArg (wordRd laws) (hcc.cap w c)
  rw [wordRd_ocomp laws (X.obimod_vcable w _) (obimod_otensor (obimod_ocap laws c) (obimod_oid laws _)),
    wordRd_otensor laws (obimod_ocap laws c) (obimod_oid laws _), wordRd_oid, wordRd_ocast,
    wordRd_otensor laws (X.obimod_e w) (obimod_ocap laws c), wordRd_vcable] at h
  unfold VPasses
  rw [MonoidalCategory.tensorHom_id] at h
  change _ = wcable laws (wordRd laws (X.e w)) (fun c => wordRd laws (X.pass w c)) [R.dual c, c] ≫ _
  rw [h]
  simp only [eqToHom_refl, Category.id_comp]
  rw [MonoidalCategory.tensorHom_def', wcable_nil]
  simp only [Category.assoc]
  congr 1
  rw [← Category.assoc, ← MonoidalCategory.rightUnitor_naturality, Category.assoc]
  congr 1
  exact Category.comp_id _

/-! ### The actions on the pair words -/

/-- **A vacuum passes the left action of a vacuum through its half-passage and a contraction it passes.** -/
theorem vpasses_passLeft (w v : X.V) (x y : Fin R.letters) {K : R.OMap ([x] ++ X.host v ++ [y]) [x, y]}
    (hK : R.OBimod laws K) (pK : X.VPasses w (wordRd laws K)) : X.VPasses w (wordRd laws (X.passLeft v x y K)) :=
  vpasses_ocomp (obimod_ocast _ _ (obimod_otensor (X.obimod_pass v x) (obimod_oid laws _))) hK
    (vpasses_ocast _ _ (vpasses_otensor hX (X.obimod_pass v x) (obimod_oid laws _) (vpasses_rP hX w v x)
      (vpasses_oid w _))) pK

/-- **A vacuum passes the right action of a vacuum through its adjoint half-passage and a contraction it
passes.** -/
theorem vpasses_passRight (w v : X.V) (x y : Fin R.letters) {K : R.OMap ([x] ++ X.host v ++ [y]) [x, y]}
    (hK : R.OBimod laws K) (pK : X.VPasses w (wordRd laws K)) :
    X.VPasses w (wordRd laws (X.passRight v x y K)) :=
  vpasses_ocomp (obimod_ocast _ _ (obimod_otensor (obimod_oid laws _) (obimod_oadj laws (X.obimod_pass v y)))) hK
    (vpasses_ocast _ _ (vpasses_otensor hX (obimod_oid laws _) (obimod_oadj laws (X.obimod_pass v y))
      (vpasses_oid w _) (vpasses_oadj hX (X.obimod_pass v y) (vpasses_rP hX w v y)))) pK

/-! ### The squares of the pair laws -/

/-- **The square of a left action on a pair word passed by a vacuum** (Lemma 15.16): when `w` passes the action and
the action absorbs the projection of its vacuum, the cable of `w` through the pair after the action is the crossing of
`w` with the host and its cable through the pair, followed by the action. -/
theorem pass_left_of_vpasses (w v : X.V) {x y : Fin R.letters}
    {ML : X.rH v ⊗ (⟨[x, y]⟩ : WordCat laws) ⟶ ⟨[x, y]⟩}
    (pML : X.VPasses w (u := X.host v ++ [x, y]) (u' := [x, y]) ML)
    (he : (X.rE v ▷ (⟨[x, y]⟩ : WordCat laws)) ≫ ML = ML) :
    (X.rH w ◁ ML) ≫ Wc w [x, y] =
      (α_ _ _ _).inv ≫ (X.rX w v ▷ (⟨[x, y]⟩ : WordCat laws)) ≫ (α_ _ _ _).hom ≫ (X.rH v ◁ Wc w [x, y]) ≫
        (α_ _ _ _).inv ≫ (ML ▷ X.rH w) := by
  have hY := vacuaOfLaws_laws hX
  have hc : cab (X.rX w v) (Wc w [x, y]) =
      (X.rH w ◁ (X.rE v ▷ (⟨[x, y]⟩ : WordCat laws))) ≫ Wc w (X.host v ++ [x, y]) := by
    have e := whiskerLeft_tensorHom_cab (X.rE v) (𝟙 (⟨[x, y]⟩ : WordCat laws)) (Wc w (X.host v)) (Wc w [x, y])
    rw [MonoidalCategory.whiskerLeft_id, Category.id_comp, MonoidalCategory.tensorHom_id] at e
    rw [show X.rX w v = _ from wordRd_vcross' hY w v, ← e, wcable_append_vac hX w]
  calc (X.rH w ◁ ML) ≫ Wc w [x, y]
      = (X.rH w ◁ (X.rE v ▷ (⟨[x, y]⟩ : WordCat laws))) ≫ (X.rH w ◁ ML) ≫ Wc w [x, y] := by
        rw [← MonoidalCategory.whiskerLeft_comp_assoc, he]
    _ = cab (X.rX w v) (Wc w [x, y]) ≫ (ML ▷ X.rH w) := by
        unfold VPasses at pML
        rw [pML, hc, Category.assoc]
    _ = _ := by unfold cab; simp only [Category.assoc]

/-- **The square of a right action on a pair word passed by a vacuum** (Lemma 15.16). -/
theorem pass_right_of_vpasses (w v : X.V) {x y : Fin R.letters}
    {MR : (⟨[x, y]⟩ : WordCat laws) ⊗ X.rH v ⟶ ⟨[x, y]⟩}
    (pMR : X.VPasses w (u := [x, y] ++ X.host v) (u' := [x, y]) MR)
    (he : ((⟨[x, y]⟩ : WordCat laws) ◁ X.rE v) ≫ MR = MR) :
    (X.rH w ◁ MR) ≫ Wc w [x, y] =
      (α_ _ _ _).inv ≫ (Wc w [x, y] ▷ X.rH v) ≫ (α_ _ _ _).hom ≫ ((⟨[x, y]⟩ : WordCat laws) ◁ X.rX w v) ≫
        (α_ _ _ _).inv ≫ (MR ▷ X.rH w) := by
  have hY := vacuaOfLaws_laws hX
  have hc : cab (Wc w [x, y]) (X.rX w v) =
      (X.rH w ◁ ((⟨[x, y]⟩ : WordCat laws) ◁ X.rE v)) ≫ Wc w ([x, y] ++ X.host v) := by
    have e := whiskerLeft_tensorHom_cab (𝟙 (⟨[x, y]⟩ : WordCat laws)) (X.rE v) (Wc w [x, y]) (Wc w (X.host v))
    rw [MonoidalCategory.whiskerLeft_id, Category.id_comp, MonoidalCategory.id_tensorHom] at e
    rw [show X.rX w v = _ from wordRd_vcross' hY w v, ← e, wcable_append_vac hX w]
  calc (X.rH w ◁ MR) ≫ Wc w [x, y]
      = (X.rH w ◁ ((⟨[x, y]⟩ : WordCat laws) ◁ X.rE v)) ≫ (X.rH w ◁ MR) ≫ Wc w [x, y] := by
        rw [← MonoidalCategory.whiskerLeft_comp_assoc, he]
    _ = cab (Wc w [x, y]) (X.rX w v) ≫ (MR ▷ X.rH w) := by
        unfold VPasses at pMR
        rw [pMR, hc, Category.assoc]
    _ = _ := by unfold cab; simp only [Category.assoc]

end RecordVacua

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
