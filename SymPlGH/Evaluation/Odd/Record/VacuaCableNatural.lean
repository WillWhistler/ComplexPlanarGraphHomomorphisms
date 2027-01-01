module

public import SymPlGH.Evaluation.Odd.Record.Whole.WholeLiftWords
public import SymPlGH.Evaluation.Odd.Record.Whole.WholeLiftBraid
public import SymPlGH.Evaluation.Odd.Record.Whole.WholeLiftCross
public import SymPlGH.Evaluation.Odd.Record.Whole.WholeVacuaRecord

@[expose] public section

attribute [local simp] Function.swap

/-!
# Maps of words natural for the cable of a vacuum (Lemmas 15.16 and 15.17)

Lemma 15.17 (the crossings are natural for the structural arrows on a common slot, for their
flattened products, units and adjoints), Lemma 15.16 (the crossings pass the block cuts and the
passages through the letters), Lemma 13.19.

For passages `p c` of an opened word `h` through the letters, with the projection `E`, a map `φ` of words is natural
for the cable when `(h ◁ φ) ≫ wcable y = wcable x ≫ (φ ▷ h)` (`CabNat`). Natural maps are closed under composition,
tensor products (the cable through a joined word is the cable of the cables, `cab_natural_passed`), scalars and, for
passages unitary on the range of `E`, adjoints; on opened maps, under the opened composition, tensor product, identity,
adjoint and scalars (`CabNatO`), so the copy cut of a natural product by a natural state is natural
(`CabNatO.copyCut`).

For realized vacua, naturality of the cable of a vacuum `v` for the maps of a vacuum `w`:

* for the projection of `w` is the positivity of the cable (`cabNat_rE_iff`);
* for a block cut of `w` below its projection gives the passage of the cut through the crossing
  (`cross_cut_right_of_cabNat`);
* for the passages of `w` through a letter gives the passage of the crossing through the two passages
  (`pass_braid_of_cabNat`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Structure (cab cab_whiskerLeft)

section Generic

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- **Maps of the passed objects natural for two passages are natural for their cable.** -/
theorem cab_natural_passed {H A A' B B' : C} {φ : A ⟶ A'} {φ' : B ⟶ B'} {f : H ⊗ A ⟶ A ⊗ H}
    {f' : H ⊗ A' ⟶ A' ⊗ H} {F : H ⊗ B ⟶ B ⊗ H} {F' : H ⊗ B' ⟶ B' ⊗ H}
    (hf : (H ◁ φ) ≫ f' = f ≫ (φ ▷ H)) (hF : (H ◁ φ') ≫ F' = F ≫ (φ' ▷ H)) :
    (H ◁ (φ ⊗ₘ φ')) ≫ cab f' F' = cab f F ≫ ((φ ⊗ₘ φ') ▷ H) := by
  unfold cab
  rw [MonoidalCategory.tensorHom_def]
  calc _ = 𝟙 _ ⊗≫ ((H ◁ φ) ▷ B) ⊗≫ (((H ⊗ A') ◁ φ') ≫ (f' ▷ B')) ⊗≫ (A' ◁ F') ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ ((H ◁ φ) ▷ B) ⊗≫ ((f' ▷ B) ≫ ((A' ⊗ H) ◁ φ')) ⊗≫ (A' ◁ F') ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]
    _ = 𝟙 _ ⊗≫ (((H ◁ φ) ≫ f') ▷ B) ⊗≫ (A' ◁ ((H ◁ φ') ≫ F')) ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ ((f ≫ (φ ▷ H)) ▷ B) ⊗≫ (A' ◁ (F ≫ (φ' ▷ H))) ⊗≫ 𝟙 _ := by rw [hf, hF]
    _ = 𝟙 _ ⊗≫ (f ▷ B) ⊗≫ ((φ ▷ (H ⊗ B)) ≫ (A' ◁ F)) ⊗≫ (A' ◁ (φ' ▷ H)) ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ (f ▷ B) ⊗≫ ((A ◁ F) ≫ (φ ▷ (B ⊗ H))) ⊗≫ (A' ◁ (φ' ▷ H)) ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]
    _ = _ := by monoidal

/-- **A cut of the passed object below its projection passes the cut crossing** when it passes the cable. -/
theorem cutCross_cut_right {Hv Hw : C} {Ev : Hv ⟶ Hv} {Ew Q : Hw ⟶ Hw} {Cc : Hv ⊗ Hw ⟶ Hw ⊗ Hv}
    (hQE : Q ≫ Ew = Q) (hEQ : Ew ≫ Q = Q) (hn : (Hv ◁ Q) ≫ Cc = Cc ≫ (Q ▷ Hv)) :
    (Hv ◁ Q) ≫ (Ev ⊗ₘ Ew) ≫ Cc ≫ (Ew ⊗ₘ Ev) = ((Ev ⊗ₘ Ew) ≫ Cc ≫ (Ew ⊗ₘ Ev)) ≫ (Q ▷ Hv) := by
  have a : (Hv ◁ Q) ≫ (Ev ⊗ₘ Ew) = (Ev ⊗ₘ Ew) ≫ (Hv ◁ Q) := by
    rw [← MonoidalCategory.id_tensorHom, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, Category.id_comp,
      Category.comp_id, hQE, hEQ]
  have b : (Q ▷ Hv) ≫ (Ew ⊗ₘ Ev) = (Ew ⊗ₘ Ev) ≫ (Q ▷ Hv) := by
    rw [← MonoidalCategory.tensorHom_id, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, Category.id_comp,
      Category.comp_id, hQE, hEQ]
  simp only [Category.assoc]
  rw [reassoc_of% a, reassoc_of% hn, b]

/-- **The cut crossing passes two passages** when the cable of the first passing object is natural for the passage
of the second and the passages and the cable absorb the projections. -/
theorem cutCross_pass_braid {Hv Hw A : C} {Ev : Hv ⟶ Hv} {Ew : Hw ⟶ Hw} {Pv : Hv ⊗ A ⟶ A ⊗ Hv}
    {Pw : Hw ⊗ A ⟶ A ⊗ Hw} {Cc : Hv ⊗ Hw ⟶ Hw ⊗ Hv}
    (hCl : (Ev ▷ Hw) ≫ Cc = Cc) (hCr : Cc ≫ (Hw ◁ Ev) = Cc) (hPwl : (Ew ▷ A) ≫ Pw = Pw)
    (hPwr : Pw ≫ (A ◁ Ew) = Pw)
    (hn : (Hv ◁ Pw) ≫ cab Pv Cc = cab Cc Pv ≫ (Pw ▷ Hv)) :
    (((Ev ⊗ₘ Ew) ≫ Cc ≫ (Ew ⊗ₘ Ev)) ▷ A) ≫ ((α_ Hw Hv A).hom ≫ (Hw ◁ Pv) ≫ (α_ Hw A Hv).inv ≫
        (Pw ▷ Hv) ≫ (α_ A Hw Hv).hom) =
      ((α_ Hv Hw A).hom ≫ (Hv ◁ Pw) ≫ (α_ Hv A Hw).inv ≫ (Pv ▷ Hw) ≫ (α_ A Hv Hw).hom) ≫
        (A ◁ ((Ev ⊗ₘ Ew) ≫ Cc ≫ (Ew ⊗ₘ Ev))) := by
  have hX : (Ev ⊗ₘ Ew) ≫ Cc ≫ (Ew ⊗ₘ Ev) = (Hv ◁ Ew) ≫ Cc ≫ (Ew ▷ Hv) := by
    rw [MonoidalCategory.tensorHom_def', MonoidalCategory.tensorHom_def']
    simp only [Category.assoc]
    rw [reassoc_of% hCl, ← Category.assoc Cc, hCr]
  have core : (Cc ▷ A) ≫ (α_ Hw Hv A).hom ≫ (Hw ◁ Pv) ≫ (α_ Hw A Hv).inv ≫ (Pw ▷ Hv) ≫ (α_ A Hw Hv).hom =
      (α_ Hv Hw A).hom ≫ (Hv ◁ Pw) ≫ (α_ Hv A Hw).inv ≫ (Pv ▷ Hw) ≫ (α_ A Hv Hw).hom ≫ (A ◁ Cc) := by
    have e := congrArg (fun t => (α_ Hv Hw A).hom ≫ t ≫ (α_ A Hw Hv).hom) hn
    simp only [cab, Category.assoc, Iso.hom_inv_id_assoc, Iso.inv_hom_id, Category.comp_id] at e
    exact e.symm
  have tail : ((α_ Hv Hw A).hom ≫ (Hv ◁ Pw) ≫ (α_ Hv A Hw).inv ≫ (Pv ▷ Hw) ≫ (α_ A Hv Hw).hom ≫ (A ◁ Cc)) ≫
      (A ◁ (Ew ▷ Hv)) =
      (α_ Hv Hw A).hom ≫ (Hv ◁ Pw) ≫ (α_ Hv A Hw).inv ≫ (Pv ▷ Hw) ≫ (α_ A Hv Hw).hom ≫ (A ◁ Cc) := by
    rw [← core]
    calc _ = 𝟙 _ ⊗≫ (Cc ▷ A) ⊗≫ (Hw ◁ Pv) ⊗≫ ((Pw ≫ (A ◁ Ew)) ▷ Hv) ⊗≫ 𝟙 _ := by monoidal
      _ = _ := by rw [hPwr]; monoidal
  rw [hX]
  calc _ = 𝟙 _ ⊗≫ ((Hv ◁ Ew) ▷ A) ⊗≫ (Cc ▷ A) ⊗≫ ((Ew ▷ (Hv ⊗ A)) ≫ (Hw ◁ Pv)) ⊗≫ (Pw ▷ Hv) ⊗≫ 𝟙 _ := by
        monoidal
    _ = 𝟙 _ ⊗≫ ((Hv ◁ Ew) ▷ A) ⊗≫ (Cc ▷ A) ⊗≫ ((Hw ◁ Pv) ≫ (Ew ▷ (A ⊗ Hv))) ⊗≫ (Pw ▷ Hv) ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]
    _ = 𝟙 _ ⊗≫ ((Hv ◁ Ew) ▷ A) ⊗≫ (Cc ▷ A) ⊗≫ (Hw ◁ Pv) ⊗≫ (((Ew ▷ A) ≫ Pw) ▷ Hv) ⊗≫ 𝟙 _ := by monoidal
    _ = ((Hv ◁ Ew) ▷ A) ≫ ((Cc ▷ A) ≫ (α_ Hw Hv A).hom ≫ (Hw ◁ Pv) ≫ (α_ Hw A Hv).inv ≫ (Pw ▷ Hv) ≫
          (α_ A Hw Hv).hom) := by rw [hPwl]; monoidal
    _ = ((Hv ◁ Ew) ▷ A) ≫ ((α_ Hv Hw A).hom ≫ (Hv ◁ Pw) ≫ (α_ Hv A Hw).inv ≫ (Pv ▷ Hw) ≫
          (α_ A Hv Hw).hom ≫ (A ◁ Cc)) := by rw [core]
    _ = 𝟙 _ ⊗≫ (Hv ◁ ((Ew ▷ A) ≫ Pw)) ⊗≫ (Pv ▷ Hw) ⊗≫ (A ◁ Cc) ⊗≫ 𝟙 _ := by monoidal
    _ = (α_ Hv Hw A).hom ≫ (Hv ◁ Pw) ≫ (α_ Hv A Hw).inv ≫ (Pv ▷ Hw) ≫ (α_ A Hv Hw).hom ≫ (A ◁ Cc) := by
        rw [hPwl]; monoidal
    _ = ((α_ Hv Hw A).hom ≫ (Hv ◁ Pw) ≫ (α_ Hv A Hw).inv ≫ (Pv ▷ Hw) ≫ (α_ A Hv Hw).hom ≫ (A ◁ Cc)) ≫
          (A ◁ (Ew ▷ Hv)) := tail.symm
    _ = 𝟙 _ ⊗≫ (Hv ◁ (Pw ≫ (A ◁ Ew))) ⊗≫ (Pv ▷ Hw) ⊗≫ (A ◁ Cc) ⊗≫ (A ◁ (Ew ▷ Hv)) ⊗≫ 𝟙 _ := by
        rw [hPwr]; monoidal
    _ = 𝟙 _ ⊗≫ (Hv ◁ Pw) ⊗≫ (((Hv ⊗ A) ◁ Ew) ≫ (Pv ▷ Hw)) ⊗≫ (A ◁ Cc) ⊗≫ (A ◁ (Ew ▷ Hv)) ⊗≫ 𝟙 _ := by
        monoidal
    _ = 𝟙 _ ⊗≫ (Hv ◁ Pw) ⊗≫ ((Pv ▷ Hw) ≫ ((A ⊗ Hv) ◁ Ew)) ⊗≫ (A ◁ Cc) ⊗≫ (A ◁ (Ew ▷ Hv)) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]
    _ = _ := by monoidal

end Generic

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

section CabNat

variable {h : WordCat laws} (E : h ⟶ h) (p : ∀ c, h ⊗ (⟨[c]⟩ : WordCat laws) ⟶ ⟨[c]⟩ ⊗ h)

/-- **A map of words natural for the cable of passages** of an opened word through the letters: the cable through the
target after the map beside the passing word is the cable through the source before the map. -/
def CabNat {x y : List (Fin R.letters)} (φ : (⟨x⟩ : WordCat laws) ⟶ ⟨y⟩) : Prop :=
  (h ◁ φ) ≫ wcable laws E p y = wcable laws E p x ≫ (φ ▷ h)

variable {E p}

/-- The identity is natural for the cable. -/
theorem cabNat_id (x : List (Fin R.letters)) : CabNat E p (𝟙 (⟨x⟩ : WordCat laws)) := by
  unfold CabNat
  simp only [MonoidalCategory.whiskerLeft_id, MonoidalCategory.id_whiskerRight, Category.id_comp, Category.comp_id]

/-- Cable naturality is preserved by composition. -/
theorem CabNat.comp {x y z : List (Fin R.letters)} {φ : (⟨x⟩ : WordCat laws) ⟶ ⟨y⟩}
    {ψ : (⟨y⟩ : WordCat laws) ⟶ ⟨z⟩} (hφ : CabNat E p φ) (hψ : CabNat E p ψ) : CabNat E p (φ ≫ ψ) := by
  unfold CabNat at *
  rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, hψ, reassoc_of% hφ, MonoidalCategory.comp_whiskerRight]

/-- Cable naturality is preserved by scalar multiplication. -/
theorem CabNat.smul {x y : List (Fin R.letters)} {φ : (⟨x⟩ : WordCat laws) ⟶ ⟨y⟩} (hφ : CabNat E p φ) (a : ℂ) :
    CabNat E p (a • φ) := by
  unfold CabNat at *
  rw [MonoidalLinear.whiskerLeft_smul, MonoidalLinear.smul_whiskerRight, Linear.smul_comp, Linear.comp_smul, hφ]

/-- Cable naturality is preserved by tensor products. -/
theorem CabNat.tensor (hE : E ≫ E = E) (hp : ∀ c, (E ▷ (⟨[c]⟩ : WordCat laws)) ≫ p c = p c)
    {x y x' y' : List (Fin R.letters)} {φ : (⟨x⟩ : WordCat laws) ⟶ ⟨y⟩} {φ' : (⟨x'⟩ : WordCat laws) ⟶ ⟨y'⟩}
    (hφ : CabNat E p φ) (hφ' : CabNat E p φ') :
    CabNat E p (show (⟨x ++ x'⟩ : WordCat laws) ⟶ ⟨y ++ y'⟩ from φ ⊗ₘ φ') := by
  unfold CabNat at *
  rw [wcable_append hE hp, wcable_append hE hp]
  exact cab_natural_passed hφ hφ'

/-- The cable absorbs the vacuum projection on the right. -/
theorem cabNat_wcable_right (hE : E ≫ E = E) (hpr : ∀ c, p c ≫ ((⟨[c]⟩ : WordCat laws) ◁ E) = p c) :
    ∀ x : List (Fin R.letters), wcable laws E p x ≫ ((⟨x⟩ : WordCat laws) ◁ E) = wcable laws E p x
  | [] => by
    change ((ρ_ h).hom ≫ E ≫ (λ_ h).inv) ≫ (𝟙_ (WordCat laws) ◁ E) = (ρ_ h).hom ≫ E ≫ (λ_ h).inv
    rw [Category.assoc, Category.assoc, ← MonoidalCategory.leftUnitor_inv_naturality, reassoc_of% hE]
  | c :: x => by
    change cab (p c) (wcable laws E p x) ≫ (((⟨[c]⟩ : WordCat laws) ⊗ ⟨x⟩) ◁ E) = cab (p c) (wcable laws E p x)
    rw [cab_whiskerLeft, cabNat_wcable_right hE hpr x]

/-- Cable naturality is preserved by the adjoint. -/
theorem CabNat.adjoint (hE : E ≫ E = E) (hEs : (wordDagger laws).adjoint E = E)
    (hpu : ∀ c, p c ≫ (wordDagger laws).adjoint (p c) = E ▷ (⟨[c]⟩ : WordCat laws))
    (hpu' : ∀ c, (wordDagger laws).adjoint (p c) ≫ p c = (⟨[c]⟩ : WordCat laws) ◁ E)
    (hps : ∀ c, (E ▷ (⟨[c]⟩ : WordCat laws)) ≫ p c = p c)
    {x y : List (Fin R.letters)} {φ : (⟨x⟩ : WordCat laws) ⟶ ⟨y⟩} (hφ : CabNat E p φ) :
    CabNat E p ((wordDagger laws).adjoint φ) := by
  unfold CabNat at *
  have ha := congrArg (wordDagger laws).adjoint hφ
  rw [(wordDagger laws).adjoint_comp, (wordDagger laws).adjoint_comp, (wordDagger laws).adjoint_whiskerLeft,
    (wordDagger laws).adjoint_whiskerRight] at ha
  have hr : wcable laws E p y ≫ ((⟨y⟩ : WordCat laws) ◁ E) = wcable laws E p y := by
    rw [← wcable_unitary' hE hEs hpu' hps y, ← Category.assoc, wcable_unitary hE hEs hpu hpu' hps y,
      wcable_supp hE hps y]
  calc (h ◁ (wordDagger laws).adjoint φ) ≫ wcable laws E p x =
        (h ◁ (wordDagger laws).adjoint φ) ≫ (E ▷ (⟨x⟩ : WordCat laws)) ≫ wcable laws E p x := by
        rw [wcable_supp hE hps x]
    _ = (E ▷ (⟨y⟩ : WordCat laws)) ≫ (h ◁ (wordDagger laws).adjoint φ) ≫ wcable laws E p x := by
        rw [← Category.assoc, whisker_exchange, Category.assoc]
    _ = wcable laws E p y ≫ ((wordDagger laws).adjoint (wcable laws E p y) ≫
          (h ◁ (wordDagger laws).adjoint φ)) ≫ wcable laws E p x := by
        rw [← wcable_unitary hE hEs hpu hpu' hps y]
        simp only [Category.assoc]
    _ = wcable laws E p y ≫ ((wordDagger laws).adjoint φ ▷ h) ≫
          ((wordDagger laws).adjoint (wcable laws E p x) ≫ wcable laws E p x) := by
        rw [ha]
        simp only [Category.assoc]
    _ = wcable laws E p y ≫ ((⟨y⟩ : WordCat laws) ◁ E) ≫ ((wordDagger laws).adjoint φ ▷ h) := by
        rw [wcable_unitary' hE hEs hpu' hps x, whisker_exchange]
    _ = wcable laws E p y ≫ ((wordDagger laws).adjoint φ ▷ h) := by rw [reassoc_of% hr]

/-! ### Opened maps natural for the cable -/

/-- **An opened map natural for the cable**: its reading is natural for the cable. -/
def CabNatO {x y : List (Fin R.letters)} (f : R.OMap x y) : Prop := CabNat E p (wordRd laws f)

/-- The opened identity is natural for the cable. -/
theorem cabNatO_oid (x : List (Fin R.letters)) : CabNatO (E := E) (p := p) (oid laws x) := by
  unfold CabNatO
  rw [wordRd_oid]
  exact cabNat_id x

/-- Opened cable naturality is preserved by composition. -/
theorem CabNatO.ocomp {x y z : List (Fin R.letters)} {f : R.OMap x y} {g : R.OMap y z} (hf : R.OBimod laws f)
    (hg : R.OBimod laws g) (nf : CabNatO (E := E) (p := p) f) (ng : CabNatO (E := E) (p := p) g) :
    CabNatO (E := E) (p := p) (RecordDatum.ocomp laws g f) := by
  unfold CabNatO at *
  rw [wordRd_ocomp laws hf hg]
  exact nf.comp ng

/-- Opened cable naturality is preserved by tensor products. -/
theorem CabNatO.otensor (hE : E ≫ E = E) (hp : ∀ c, (E ▷ (⟨[c]⟩ : WordCat laws)) ≫ p c = p c)
    {x y x' y' : List (Fin R.letters)} {f : R.OMap x y} {g : R.OMap x' y'} (hf : R.OBimod laws f)
    (hg : R.OBimod laws g) (nf : CabNatO (E := E) (p := p) f) (ng : CabNatO (E := E) (p := p) g) :
    CabNatO (E := E) (p := p) (RecordDatum.otensor laws f g) := by
  unfold CabNatO at *
  rw [wordRd_otensor laws hf hg]
  exact CabNat.tensor hE hp nf ng

/-- Opened cable naturality is preserved by scalar multiplication. -/
theorem CabNatO.smul {x y : List (Fin R.letters)} {f : R.OMap x y} (hf : R.OBimod laws f) (a : L.K)
    (ha : R.OBimod laws (a • f)) (nf : CabNatO (E := E) (p := p) f) : CabNatO (E := E) (p := p) (a • f) := by
  unfold CabNatO at *
  rw [wordRd_smul laws a hf ha]
  exact nf.smul _

/-- Opened cable naturality is preserved by the adjoint. -/
theorem CabNatO.oadj (hE : E ≫ E = E) (hEs : (wordDagger laws).adjoint E = E)
    (hpu : ∀ c, p c ≫ (wordDagger laws).adjoint (p c) = E ▷ (⟨[c]⟩ : WordCat laws))
    (hpu' : ∀ c, (wordDagger laws).adjoint (p c) ≫ p c = (⟨[c]⟩ : WordCat laws) ◁ E)
    (hps : ∀ c, (E ▷ (⟨[c]⟩ : WordCat laws)) ≫ p c = p c)
    {x y : List (Fin R.letters)} {f : R.OMap x y} (hf : R.OBimod laws f) (nf : CabNatO (E := E) (p := p) f) :
    CabNatO (E := E) (p := p) (RecordDatum.oadj laws f) := by
  unfold CabNatO at *
  rw [wordRd_oadj laws hf]
  exact CabNat.adjoint hE hEs hpu hpu' hps nf

/-- **The copy cut of a natural product by a natural state is natural**: the product after the state beside the word. -/
theorem CabNatO.copyCut (hE : E ≫ E = E) (hp : ∀ c, (E ▷ (⟨[c]⟩ : WordCat laws)) ≫ p c = p c)
    {w : List (Fin R.letters)} {mul : R.OMap (w ++ w) w} {c : R.OMap [] w} (hm : R.OBimod laws mul)
    (hc : R.OBimod laws c) (nm : CabNatO (E := E) (p := p) mul) (nc : CabNatO (E := E) (p := p) c) :
    CabNatO (E := E) (p := p) (RecordDatum.ocomp laws mul (RecordDatum.otensor laws c (oid laws w))) :=
  CabNatO.ocomp (obimod_otensor hc (obimod_oid laws w)) hm
    (CabNatO.otensor hE hp hc (obimod_oid laws w) nc (cabNatO_oid w)) nm

end CabNat

/-! ### Realized vacua -/

namespace RecordVacua

variable {X : RecordVacua laws}

/-- **A block cut of a vacuum below its projection passes the crossing of another vacuum** when it passes the cable
of the other. -/
theorem cross_cut_right_of_cabNat {v w : X.V} {j : X.ι w} (hQE : X.rQ w j ≫ X.rE w = X.rQ w j)
    (hEQ : X.rE w ≫ X.rQ w j = X.rQ w j)
    (hn : CabNat (x := X.host w) (y := X.host w) (X.rE v) (fun c => X.rP v c) (X.rQ w j)) :
    (X.rH v ◁ X.rQ w j) ≫ X.rX v w = X.rX v w ≫ (X.rQ w j ▷ X.rH v) := by
  rw [show X.rX v w = _ from wordRd_vcross v w]
  exact cutCross_cut_right hQE hEQ hn

/-- **The crossing of two vacua passes their passages through a letter** when the cable of the first is natural for
the passage of the second and the passages absorb the projections. -/
theorem pass_braid_of_cabNat {v w : X.V} {c : Fin R.letters} (hEv : X.rE v ≫ X.rE v = X.rE v)
    (hPv : ∀ c, (X.rE v ▷ (⟨[c]⟩ : WordCat laws)) ≫ X.rP v c ≫ ((⟨[c]⟩ : WordCat laws) ◁ X.rE v) = X.rP v c)
    (hEw : X.rE w ≫ X.rE w = X.rE w)
    (hPw : (X.rE w ▷ (⟨[c]⟩ : WordCat laws)) ≫ X.rP w c ≫ ((⟨[c]⟩ : WordCat laws) ◁ X.rE w) = X.rP w c)
    (hn : CabNat (x := X.host w ++ [c]) (y := [c] ++ X.host w) (X.rE v) (fun c => X.rP v c) (X.rP w c)) :
    (X.rX v w ▷ (⟨[c]⟩ : WordCat laws)) ≫
        ((α_ (X.rH w) (X.rH v) (⟨[c]⟩ : WordCat laws)).hom ≫ (X.rH w ◁ X.rP v c) ≫
          (α_ (X.rH w) (⟨[c]⟩ : WordCat laws) (X.rH v)).inv ≫ (X.rP w c ▷ X.rH v) ≫
            (α_ (⟨[c]⟩ : WordCat laws) (X.rH w) (X.rH v)).hom) =
      ((α_ (X.rH v) (X.rH w) (⟨[c]⟩ : WordCat laws)).hom ≫ (X.rH v ◁ X.rP w c) ≫
        (α_ (X.rH v) (⟨[c]⟩ : WordCat laws) (X.rH w)).inv ≫ (X.rP v c ▷ X.rH w) ≫
          (α_ (⟨[c]⟩ : WordCat laws) (X.rH v) (X.rH w)).hom) ≫ ((⟨[c]⟩ : WordCat laws) ◁ X.rX v w) := by
  have hwl : (X.rE w ▷ (⟨[c]⟩ : WordCat laws)) ≫ X.rP w c = X.rP w c := by
    rw [← hPw, ← Category.assoc, ← MonoidalCategory.comp_whiskerRight, hEw]
  have hwr : X.rP w c ≫ ((⟨[c]⟩ : WordCat laws) ◁ X.rE w) = X.rP w c := by
    rw [← hPw, Category.assoc, Category.assoc, ← MonoidalCategory.whiskerLeft_comp, hEw]
  have hpl : ∀ c, (X.rE v ▷ (⟨[c]⟩ : WordCat laws)) ≫ X.rP v c = X.rP v c := by
    intro c
    rw [← hPv c, ← Category.assoc, ← MonoidalCategory.comp_whiskerRight, hEv]
  have hpr : ∀ c, X.rP v c ≫ ((⟨[c]⟩ : WordCat laws) ◁ X.rE v) = X.rP v c := by
    intro c
    rw [← hPv c, Category.assoc, Category.assoc, ← MonoidalCategory.whiskerLeft_comp, hEv]
  have hn' : (X.rH v ◁ X.rP w c) ≫ cab (X.rP v c) (wcable laws (X.rE v) (fun c => X.rP v c) (X.host w)) =
      cab (wcable laws (X.rE v) (fun c => X.rP v c) (X.host w)) (X.rP v c) ≫ (X.rP w c ▷ X.rH v) := by
    have e := hn
    unfold CabNat at e
    rw [wcable_append hEv hpl (X.host w) [c], wcable_single c (hpr c)] at e
    exact e
  rw [show X.rX v w = _ from wordRd_vcross v w]
  exact cutCross_pass_braid (wcable_supp hEv hpl _) (cabNat_wcable_right hEv hpr _)
    hwl hwr hn'

end RecordVacua

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
