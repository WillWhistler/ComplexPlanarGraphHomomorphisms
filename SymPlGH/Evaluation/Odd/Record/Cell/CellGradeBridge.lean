module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellSortRealized
public import SymPlGH.Evaluation.Odd.Record.Cell.CellGradeSortCode
public import SymPlGH.Evaluation.Odd.Record.Cell.CellCodeFamily
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The passages of the grade code through the letters as passages of its anchored range (Lemma 15.17)

Lemma 15.17 (the codes of the cell are the anchored ranges on the total-zero lifts, and their
passages through the letters are those of the lifts), Lemma 15.16 (the passages of a lift through the
letters are the restrictions of the passages of the power of the probe).

At the cell of a support pair, for the word of the total-zero lifts `P_DD` of the two probes over the alphabet of the
lifts (`cellCodeAlphabet`) with its inclusion `j` into the squares of the probes (`gradeLiftIncl`):

* `gradeLift_objNatural`: **the passage of the lift word through a letter is intertwined with the passage of the
  squares of the two probes by `j`**;
* `gradeLiftProj`, `gradeLiftProj_natural`: the grade projection carried to the lift word, `e_w = j e jᴴ`, an actual
  projection natural for the passages of the lift word; `gradeRange`: its range `R_w` with the isometry `k : R_w → w`;
* `gradeAnchor`, `gradeAnchor_proj`, `proj_gradeAnchor`, `gradeAnchor_iso`: the anchored range in the word of the
  realization list, `ι'' = k j ι`, in the range of the projection `Π` of the code;
* `sortPass_proj_bridge`, `sortProj_proj_bridge`: **the passage of the grade code through a letter, cut by its
  projection on both sides, is the passage of the anchored range through the letter, `(k ▷ W) P (W ◁ kᴴ)`, carried
  along `ι''`**, and the projection of the code is `ι''ᴴ ι''`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Detectors.Alpha

section Generic

variable {𝒞 : Type*} [Category 𝒞] [MonoidalCategory 𝒞] [Preadditive 𝒞] [Linear ℂ 𝒞] [MonoidalPreadditive 𝒞]
  [MonoidalLinear ℂ 𝒞] {dg : MonoidalDagger 𝒞}

/-- The compression of a passage to the source of an isometry related to it is the related passage. -/
theorem restrictCarrier_map_of_relates {X A B : 𝒞} (p : Passage dg X A) (q : Passage dg X B) (u : A ⟶ B)
    (iso : u ≫ dg.adjoint u = 𝟙 A)
    (rule : (X ◁ (dg.adjoint u ≫ u)) ≫ q.map = q.map ≫ ((dg.adjoint u ≫ u) ▷ X)) (h : p.Relates q u) :
    (q.restrictCarrier u iso rule).map = p.map := by
  change (X ◁ u) ≫ q.map ≫ (dg.adjoint u ▷ X) = p.map
  rw [← Category.assoc, h, Category.assoc, ← MonoidalCategory.comp_whiskerRight, iso,
    MonoidalCategory.id_whiskerRight, Category.comp_id]

variable (dg) in
/-- The adjoint of a tensor product of maps. -/
theorem bridge_adjoint_tensorHom {X Y X' Y' : 𝒞} (f : X ⟶ Y) (g : X' ⟶ Y') :
    dg.adjoint (f ⊗ₘ g) = dg.adjoint f ⊗ₘ dg.adjoint g := by
  rw [MonoidalCategory.tensorHom_def, LiftDagger.adjoint_comp', LiftDagger.adjoint_whiskerRight',
    LiftDagger.adjoint_whiskerLeft', MonoidalCategory.tensorHom_def']

section Cut

variable {U A R W L : 𝒞} (i : U ⟶ W) (hi : i ≫ dg.adjoint i = 𝟙 U) (E : U ⟶ U) (hE : E ≫ E = E) (j : A ⟶ U)
  (h1 : E ≫ dg.adjoint j ≫ j = E) (h2 : dg.adjoint j ≫ j ≫ E = E) (k : R ⟶ A)
  (hk : dg.adjoint k ≫ k = j ≫ E ≫ dg.adjoint j) (π : U ⊗ L ⟶ L ⊗ U) (p : A ⊗ L ⟶ L ⊗ A)
  (hn : (j ▷ L) ≫ π = p ≫ (L ◁ j))

include hi in
/-- The cut of a passage carried along an isometry `ι` by the projection `ιᴴ E ι`. -/
theorem cut_carried :
    ((dg.adjoint i ≫ E ≫ i) ▷ L) ≫ ((dg.adjoint i ▷ L) ≫ π ≫ (L ◁ i)) ≫ (L ◁ (dg.adjoint i ≫ E ≫ i)) =
      ((dg.adjoint i ≫ E) ▷ L) ≫ π ≫ (L ◁ (E ≫ i)) := by
  have hL : ∀ {V : 𝒞} (f : U ⟶ V), i ≫ dg.adjoint i ≫ f = f := fun f => by
    rw [← Category.assoc, hi, Category.id_comp]
  calc _ = (((dg.adjoint i ≫ E ≫ i) ≫ dg.adjoint i) ▷ L) ≫ π ≫ (L ◁ (i ≫ dg.adjoint i ≫ E ≫ i)) := by
        simp only [MonoidalCategory.comp_whiskerRight, MonoidalCategory.whiskerLeft_comp, Category.assoc]
    _ = _ := by simp only [Category.assoc, hi, Category.comp_id, hL]

include hi hE h1 h2 hk hn in
/-- **The cut algebra of the bridge** (Lemma 15.17): the passage `p` of `A` intertwined with `π` by an isometry `j` with
`E jᴴ j = E = jᴴ j E`, compressed to the range of `j E jᴴ` by `k`, carried along `k j ι` and cut on both sides by the
projection `ιᴴ E ι`, is the cut of the passage `π` carried along `ι`. -/
theorem cut_range_carried :
    ((dg.adjoint i ≫ E ≫ i) ▷ L) ≫ (dg.adjoint (k ≫ j ≫ i) ▷ L) ≫ ((k ▷ L) ≫ p ≫ (L ◁ dg.adjoint k)) ≫
        (L ◁ (k ≫ j ≫ i)) ≫ (L ◁ (dg.adjoint i ≫ E ≫ i)) =
      ((dg.adjoint i ≫ E) ▷ L) ≫ π ≫ (L ◁ (E ≫ i)) := by
  have hL : ∀ {V : 𝒞} (f : U ⟶ V), i ≫ dg.adjoint i ≫ f = f := fun f => by
    rw [← Category.assoc, hi, Category.id_comp]
  have e1 : (dg.adjoint i ≫ E ≫ i) ≫ (dg.adjoint i ≫ dg.adjoint j ≫ dg.adjoint k) ≫ k =
      dg.adjoint i ≫ E ≫ dg.adjoint j := by
    simp only [Category.assoc, hL, hk, reassoc_of% h2, reassoc_of% hE]
  have e2 : dg.adjoint k ≫ (k ≫ j ≫ i) ≫ (dg.adjoint i ≫ E ≫ i) = j ≫ E ≫ i := by
    simp only [Category.assoc, hL, reassoc_of% hk, reassoc_of% h2, reassoc_of% hE]
  calc _ = (((dg.adjoint i ≫ E ≫ i) ≫ (dg.adjoint i ≫ dg.adjoint j ≫ dg.adjoint k) ≫ k) ▷ L) ≫ p ≫
          (L ◁ (dg.adjoint k ≫ (k ≫ j ≫ i) ≫ (dg.adjoint i ≫ E ≫ i))) := by
        simp only [LiftDagger.adjoint_comp', MonoidalCategory.comp_whiskerRight, MonoidalCategory.whiskerLeft_comp,
          Category.assoc]
    _ = ((dg.adjoint i ≫ E ≫ dg.adjoint j) ▷ L) ≫ (p ≫ (L ◁ j)) ≫ (L ◁ (E ≫ i)) := by
        rw [e1, e2]
        simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
    _ = ((dg.adjoint i ≫ E ≫ dg.adjoint j ≫ j) ▷ L) ≫ π ≫ (L ◁ (E ≫ i)) := by
        rw [← hn]
        simp only [MonoidalCategory.comp_whiskerRight, Category.assoc]
    _ = _ := by rw [h1]

include hi in
/-- **The anchored range is an isometry**: `ι'' ι''ᴴ = 1`. -/
theorem anchor_iso (hj : j ≫ dg.adjoint j = 𝟙 A) (hki : k ≫ dg.adjoint k = 𝟙 R) :
    (k ≫ j ≫ i) ≫ dg.adjoint (k ≫ j ≫ i) = 𝟙 R := by
  have hL : ∀ {V : 𝒞} (f : U ⟶ V), i ≫ dg.adjoint i ≫ f = f := fun f => by
    rw [← Category.assoc, hi, Category.id_comp]
  simp only [LiftDagger.adjoint_comp', Category.assoc, hL, reassoc_of% hj, hki]

include h1 h2 hk in
/-- **The range projection of the anchored range is the projection**: `ι''ᴴ ι'' = ιᴴ E ι`. -/
theorem anchor_range : dg.adjoint (k ≫ j ≫ i) ≫ (k ≫ j ≫ i) = dg.adjoint i ≫ E ≫ i := by
  simp only [LiftDagger.adjoint_comp', Category.assoc, reassoc_of% hk, reassoc_of% h2, reassoc_of% h1]

variable (Pi : W ⟶ W) (hPi : Pi = dg.adjoint i ≫ E ≫ i)

include hi hPi in
/-- `cut_carried` for a projection and a passage given by their defining equations. -/
theorem cut_carried' (X : W ⊗ L ⟶ L ⊗ W) (hX : X = (dg.adjoint i ▷ L) ≫ π ≫ (L ◁ i)) :
    (Pi ▷ L) ≫ X ≫ (L ◁ Pi) = ((dg.adjoint i ≫ E) ▷ L) ≫ π ≫ (L ◁ (E ≫ i)) := by
  subst hPi hX
  exact cut_carried i hi E π

include hi hE h1 h2 hk hn hPi in
/-- **The bridge for a projection and a passage given by their defining equations.** -/
theorem cut_range_bridge (X : W ⊗ L ⟶ L ⊗ W) (hX : X = (dg.adjoint i ▷ L) ≫ π ≫ (L ◁ i)) :
    (Pi ▷ L) ≫ X ≫ (L ◁ Pi) =
      (Pi ▷ L) ≫ (dg.adjoint (k ≫ j ≫ i) ▷ L) ≫ ((k ▷ L) ≫ p ≫ (L ◁ dg.adjoint k)) ≫ (L ◁ (k ≫ j ≫ i)) ≫
        (L ◁ Pi) := by
  rw [cut_carried' i hi E π Pi hPi X hX]
  subst hPi
  exact (cut_range_carried i hi E hE j h1 h2 k hk π p hn).symm

include h1 h2 hk hPi in
/-- The range of the anchored inclusion is the projection. -/
theorem anchor_range' : dg.adjoint (k ≫ j ≫ i) ≫ (k ≫ j ≫ i) = Pi := by
  subst hPi
  exact anchor_range i E j h1 h2 k hk

end Cut

/-- The passage of the source of an isometry into the square of a probe, compressed from the passage of the
square, is intertwined with the passage of the square by the isometry. -/
theorem lift_objNatural {P R Z : 𝒞} (lp : Passage dg P Z) (u : R ⟶ P ⊗ (P ⊗ 𝟙_ 𝒞))
    (iso : u ≫ dg.adjoint u = 𝟙 R)
    (comm : ((dg.adjoint u ≫ u) ▷ Z) ≫ (lp.tensorLeft (lp.tensorLeft (Passage.ofUnit Z))).map =
      (lp.tensorLeft (lp.tensorLeft (Passage.ofUnit Z))).map ≫ (Z ◁ (dg.adjoint u ≫ u)))
    (r : Passage dg R Z) (hr : r.map = ((lp.tensorLeft (lp.tensorLeft (Passage.ofUnit Z))).restrict u iso comm).map) :
    ObjNatural r (lp.tensorLeft lp) (u ≫ (P ◁ (ρ_ P).hom)) := by
  have h₁ := ObjNatural.adjoint (ObjNatural.compress _ u iso comm)
  rw [LiftDagger.adjoint_adjoint'] at h₁
  exact ObjNatural.congr hr.symm rfl (h₁.comp (ObjNatural.whiskerLeft lp (ObjNatural.rightUnitor lp)))

section Unitor

variable {X Z Rr : 𝒞} (u : Rr ⟶ X ⊗ (Z ⊗ 𝟙_ 𝒞))

/-- An isometry followed by the right unitor of the second factor is an isometry. -/
theorem unitorIncl_iso (hu : u ≫ dg.adjoint u = 𝟙 Rr) :
    (u ≫ (X ◁ (ρ_ Z).hom)) ≫ dg.adjoint (u ≫ (X ◁ (ρ_ Z).hom)) = 𝟙 Rr := by
  simp only [LiftDagger.adjoint_comp', LiftDagger.adjoint_whiskerLeft', LiftDagger.adjoint_rightUnitor_hom,
    Category.assoc, MonoidalCategory.whiskerLeft_hom_inv_assoc, hu]

variable (F G : X ⊗ (Z ⊗ 𝟙_ 𝒞) ⟶ X ⊗ (Z ⊗ 𝟙_ 𝒞))

/-- The conjugated bridge lies under the range of `u`. -/
theorem bridgeConj_under (h : F ≫ dg.adjoint u ≫ u = F) :
    ((X ◁ (ρ_ Z).inv) ≫ F ≫ (X ◁ (ρ_ Z).hom)) ≫ dg.adjoint (u ≫ (X ◁ (ρ_ Z).hom)) ≫ (u ≫ (X ◁ (ρ_ Z).hom)) =
      (X ◁ (ρ_ Z).inv) ≫ F ≫ (X ◁ (ρ_ Z).hom) := by
  simp only [LiftDagger.adjoint_comp', LiftDagger.adjoint_whiskerLeft', LiftDagger.adjoint_rightUnitor_hom,
    Category.assoc, MonoidalCategory.whiskerLeft_hom_inv_assoc, reassoc_of% h]

/-- The range of the conjugated bridge absorbs it. -/
theorem bridgeConj_pdd (h : dg.adjoint u ≫ u ≫ F = F) :
    dg.adjoint (u ≫ (X ◁ (ρ_ Z).hom)) ≫ (u ≫ (X ◁ (ρ_ Z).hom)) ≫ ((X ◁ (ρ_ Z).inv) ≫ F ≫ (X ◁ (ρ_ Z).hom)) =
      (X ◁ (ρ_ Z).inv) ≫ F ≫ (X ◁ (ρ_ Z).hom) := by
  simp only [LiftDagger.adjoint_comp', LiftDagger.adjoint_whiskerLeft', LiftDagger.adjoint_rightUnitor_hom,
    Category.assoc, MonoidalCategory.whiskerLeft_hom_inv_assoc, reassoc_of% h]

/-- The conjugated bridge of an idempotent is idempotent. -/
theorem bridgeConj_idem (h : F ≫ F = F) :
    ((X ◁ (ρ_ Z).inv) ≫ F ≫ (X ◁ (ρ_ Z).hom)) ≫ ((X ◁ (ρ_ Z).inv) ≫ F ≫ (X ◁ (ρ_ Z).hom)) =
      (X ◁ (ρ_ Z).inv) ≫ F ≫ (X ◁ (ρ_ Z).hom) := by
  simp only [Category.assoc, MonoidalCategory.whiskerLeft_hom_inv_assoc, reassoc_of% h]

/-- The conjugated bridge of a self-adjoint map is self-adjoint. -/
theorem bridgeConj_adjoint (h : dg.adjoint F = F) :
    dg.adjoint ((X ◁ (ρ_ Z).inv) ≫ F ≫ (X ◁ (ρ_ Z).hom)) = (X ◁ (ρ_ Z).inv) ≫ F ≫ (X ◁ (ρ_ Z).hom) := by
  simp only [LiftDagger.adjoint_comp', LiftDagger.adjoint_whiskerLeft', LiftDagger.adjoint_rightUnitor_hom,
    LiftDagger.adjoint_rightUnitor_inv, h, Category.assoc]

end Unitor

section Tensor

variable {X Y X' Y' : 𝒞} (f : X ⟶ Y) (g : X' ⟶ Y')

/-- The tensor product of isometries is an isometry. -/
theorem tensorBr_iso (hf : f ≫ dg.adjoint f = 𝟙 X) (hg : g ≫ dg.adjoint g = 𝟙 X') :
    (f ⊗ₘ g) ≫ dg.adjoint (f ⊗ₘ g) = 𝟙 (X ⊗ X') := by
  rw [bridge_adjoint_tensorHom dg, MonoidalCategory.tensorHom_comp_tensorHom, hf, hg, MonoidalCategory.id_tensorHom_id]

variable (E₁ : Y ⟶ Y) (E₂ : Y' ⟶ Y')

/-- Tensor products of maps under ranges lie under the tensor range. -/
theorem tensorBr_under (h₁ : E₁ ≫ dg.adjoint f ≫ f = E₁) (h₂ : E₂ ≫ dg.adjoint g ≫ g = E₂) :
    (E₁ ⊗ₘ E₂) ≫ dg.adjoint (f ⊗ₘ g) ≫ (f ⊗ₘ g) = E₁ ⊗ₘ E₂ := by
  rw [bridge_adjoint_tensorHom dg, MonoidalCategory.tensorHom_comp_tensorHom, MonoidalCategory.tensorHom_comp_tensorHom,
    h₁, h₂]

/-- The tensor range absorbs tensor products of absorbed maps. -/
theorem tensorBr_pdd (h₁ : dg.adjoint f ≫ f ≫ E₁ = E₁) (h₂ : dg.adjoint g ≫ g ≫ E₂ = E₂) :
    dg.adjoint (f ⊗ₘ g) ≫ (f ⊗ₘ g) ≫ (E₁ ⊗ₘ E₂) = E₁ ⊗ₘ E₂ := by
  rw [bridge_adjoint_tensorHom dg, MonoidalCategory.tensorHom_comp_tensorHom, MonoidalCategory.tensorHom_comp_tensorHom,
    h₁, h₂]

/-- The tensor product of idempotents is idempotent. -/
theorem tensorBr_idem (h₁ : E₁ ≫ E₁ = E₁) (h₂ : E₂ ≫ E₂ = E₂) : (E₁ ⊗ₘ E₂) ≫ (E₁ ⊗ₘ E₂) = E₁ ⊗ₘ E₂ := by
  rw [MonoidalCategory.tensorHom_comp_tensorHom, h₁, h₂]

/-- The tensor product of self-adjoint maps is self-adjoint. -/
theorem tensorBr_adjoint (h₁ : dg.adjoint E₁ = E₁) (h₂ : dg.adjoint E₂ = E₂) :
    dg.adjoint (E₁ ⊗ₘ E₂) = E₁ ⊗ₘ E₂ := by
  rw [bridge_adjoint_tensorHom dg, h₁, h₂]

end Tensor

section Compress

variable {A U : 𝒞} (j : A ⟶ U) (E : U ⟶ U)

/-- The compression of an idempotent absorbed by the range is idempotent. -/
theorem compressProj_idem (hE : E ≫ E = E) (h2 : dg.adjoint j ≫ j ≫ E = E) :
    (j ≫ E ≫ dg.adjoint j) ≫ (j ≫ E ≫ dg.adjoint j) = j ≫ E ≫ dg.adjoint j := by
  simp only [Category.assoc, reassoc_of% h2, reassoc_of% hE]

/-- The compression of a self-adjoint map is self-adjoint. -/
theorem compressProj_adjoint (hEa : dg.adjoint E = E) :
    dg.adjoint (j ≫ E ≫ dg.adjoint j) = j ≫ E ≫ dg.adjoint j := by
  simp only [LiftDagger.adjoint_comp', LiftDagger.adjoint_adjoint', hEa, Category.assoc]

end Compress

/-- An isometry followed by an `eqToHom` is an isometry. -/
theorem iso_eqToHom {X Y Y' : 𝒞} (r : X ⟶ Y) (h : Y = Y') (hr : r ≫ dg.adjoint r = 𝟙 X) :
    (r ≫ eqToHom h) ≫ dg.adjoint (r ≫ eqToHom h) = 𝟙 X := by
  subst h
  simp only [eqToHom_refl, Category.comp_id]
  exact hr

end Generic

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.ExtCY_2 Notation.EDagY Notation.EActY Notation.AlphY Notation.RngY Notation.GP_2 Notation.GEY_2
  Notation.CEY_2 Notation.LP Notation.UReal

/-! ### The realizations of the probes and of the total-zero lifts -/

/-! ### The passages of the lift word through the letters -/

/-- The passages of each lift through a letter `W`, `Wᵛ` in the detector family are its letter passages. -/
theorem codeLetters_inl_map (x : Bool ⊕ Bool) (b : Bool) :
    (((Y.cellCodeFamily).letters x) (.inl b)).map = ((Y.codeLifts x).letterPassage b).map :=
  restrictCarrier_map_of_relates _ _ _ ((Y.cellCodeAlphabet).ι_iso (.inl b)) ((Y.cellCodeFamily).rule x (.inl b))
    (relates_unit_right _)

/-- **The inclusion of the total-zero lift of a probe into the square of the probe.** -/
def codeLiftIncl (k : Bool) :
    (Y.codeLifts (.inr k)).range ⟶ ((ExtCY).side k).probe.obj ⊗ ((ExtCY).side k).probe.obj :=
  (Y.codeLifts (.inr k)).incl ≫ (((ExtCY).side k).probe.obj ◁ (ρ_ ((ExtCY).side k).probe.obj).hom)

/-- **The passage of the total-zero lift of a probe through a letter is intertwined with the passage of the square of
the probe** by its inclusion. -/
theorem codeLift_objNatural (k b : Bool) :
    ObjNatural (((Y.cellCodeFamily).letters (.inr k)) (.inl b)) ((LP k b).tensorLeft (LP k b))
      (Y.codeLiftIncl k) :=
  lift_objNatural (LP k b) (Y.codeLifts (.inr k)).incl (Y.codeLifts (.inr k)).incl_iso
    ((Y.codeLifts (.inr k)).passes b) _ (Y.codeLetters_inl_map (.inr k) b)

/-- **The passage of the word of the total-zero lifts of the two probes through a letter.** -/
abbrev gradeLiftPass (b : Bool) :=
  (((Y.cellCodeFamily).letters (.inr true)) (.inl b)).tensorLeft (((Y.cellCodeFamily).letters (.inr false)) (.inl b))

/-- **The inclusion of the word of the total-zero lifts of the two probes into the squares of the probes.** -/
def gradeLiftIncl : (Y.codeLifts (.inr true)).range ⊗ (Y.codeLifts (.inr false)).range ⟶
    (((ExtCY).side true).probe.obj ⊗ ((ExtCY).side true).probe.obj) ⊗
      (((ExtCY).side false).probe.obj ⊗ ((ExtCY).side false).probe.obj) :=
  Y.codeLiftIncl true ⊗ₘ Y.codeLiftIncl false

/-- **The passage of the lift word through a letter is intertwined with the passage of the squares of the two probes**
by its inclusion. -/
theorem gradeLift_objNatural (b : Bool) : ObjNatural (Y.gradeLiftPass b) ((GP) b) Y.gradeLiftIncl :=
  ObjNatural.tensor (Y.codeLift_objNatural true b) (Y.codeLift_objNatural false b)

/-! ### The grade projection carried to the lift word -/

/-- The inclusion of the total-zero lift of a probe is an isometry. -/
theorem codeLiftIncl_iso (k : Bool) : Y.codeLiftIncl k ≫ (EDagY).adjoint (Y.codeLiftIncl k) = 𝟙 _ :=
  unitorIncl_iso _ (Y.codeLifts (.inr k)).incl_iso

/-- The inclusion of the code lift is actual. -/
theorem codeLiftIncl_actual (k : Bool) : Y.codeLiftIncl k ∈ (EActY).actual :=
  (EActY).comp_mem (Y.codeLifts (.inr k)).incl_actual ((EActY).whiskerLeft_mem _ ((EActY).rightUnitor_mem _))

/-- The code projection of each probe lies under its total-zero pair, on the square of the probe. -/
theorem codeE_pdd (k : Bool) : (GEY) k ≫ (EDagY).adjoint (Y.codeLiftIncl k) ≫ Y.codeLiftIncl k = (GEY) k := by
  have hle : (CEY) k ≫ (EDagY).adjoint (Y.codeLifts (.inr k)).incl ≫ (Y.codeLifts (.inr k)).incl = (CEY) k :=
    (cellCodeProj_le Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
      (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
      (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
      (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
      Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw k).1
  exact bridgeConj_under _ _ hle

/-- The total-zero pair of each probe fixes its code projection, on the square of the probe. -/
theorem pdd_codeE (k : Bool) : (EDagY).adjoint (Y.codeLiftIncl k) ≫ Y.codeLiftIncl k ≫ (GEY) k = (GEY) k := by
  have hle : (EDagY).adjoint (Y.codeLifts (.inr k)).incl ≫ (Y.codeLifts (.inr k)).incl ≫ (CEY) k = (CEY) k :=
    (cellCodeProj_le Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
      (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
      (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
      (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
      Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw k).2
    |> (Category.assoc _ _ _).symm.trans
  exact bridgeConj_pdd _ _ hle

/-- The code projection of each probe on its square is idempotent. -/
theorem codeE_idem (k : Bool) : (GEY) k ≫ (GEY) k = (GEY) k := by
  have h := cellCodeProj_idem Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
    (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
    (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
    (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
    Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw k
  exact bridgeConj_idem _ h

/-- The code projection of each probe on its square is self-adjoint. -/
theorem codeE_adjoint (k : Bool) : (EDagY).adjoint ((GEY) k) = (GEY) k := by
  have h := cellCodeProj_adjoint Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
    (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
    (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
    (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
    Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw k
  exact bridgeConj_adjoint _ h

/-- The inclusion of the lift word is an isometry. -/
theorem gradeLiftIncl_iso : Y.gradeLiftIncl ≫ (EDagY).adjoint Y.gradeLiftIncl = 𝟙 _ :=
  tensorBr_iso _ _ (Y.codeLiftIncl_iso true) (Y.codeLiftIncl_iso false)

/-- The inclusion of the grade lift is actual. -/
theorem gradeLiftIncl_actual : Y.gradeLiftIncl ∈ (EActY).actual :=
  Alpha.actual_tensorHom (EActY) (Y.codeLiftIncl_actual true) (Y.codeLiftIncl_actual false)

/-- **The grade projection on the squares of the two probes.** -/
abbrev gradeE := (GEY) true ⊗ₘ (GEY) false

/-- **The grade projection lies under the total-zero pairs.** -/
theorem gradeE_pdd : Y.gradeE ≫ (EDagY).adjoint Y.gradeLiftIncl ≫ Y.gradeLiftIncl = Y.gradeE :=
  tensorBr_under _ _ _ _ (Y.codeE_pdd true) (Y.codeE_pdd false)

/-- **The total-zero pairs fix the grade projection.** -/
theorem pdd_gradeE : (EDagY).adjoint Y.gradeLiftIncl ≫ Y.gradeLiftIncl ≫ Y.gradeE = Y.gradeE :=
  tensorBr_pdd _ _ _ _ (Y.pdd_codeE true) (Y.pdd_codeE false)

/-- The grade projection is idempotent. -/
theorem gradeE_idem : Y.gradeE ≫ Y.gradeE = Y.gradeE :=
  tensorBr_idem _ _ (Y.codeE_idem true) (Y.codeE_idem false)

/-- The grade projection is self-adjoint. -/
theorem gradeE_adjoint : (EDagY).adjoint Y.gradeE = Y.gradeE :=
  tensorBr_adjoint _ _ (Y.codeE_adjoint true) (Y.codeE_adjoint false)

/-- The grade projection is actual. -/
theorem gradeE_actual : Y.gradeE ∈ (EActY).actual :=
  Alpha.actual_tensorHom (EActY)
    (cellGradeE_actual Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
      (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
      (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
      (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
      Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw true)
    (cellGradeE_actual Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
      (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
      (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
      (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
      Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw false)

/-- **The grade projection carried to the lift word**, `e_w = j e jᴴ`. -/
def gradeLiftProj : (Y.codeLifts (.inr true)).range ⊗ (Y.codeLifts (.inr false)).range ⟶
    (Y.codeLifts (.inr true)).range ⊗ (Y.codeLifts (.inr false)).range :=
  Y.gradeLiftIncl ≫ Y.gradeE ≫ (EDagY).adjoint Y.gradeLiftIncl

/-- The projection of the grade lift is actual. -/
theorem gradeLiftProj_actual : Y.gradeLiftProj ∈ (EActY).actual :=
  (EActY).comp_mem Y.gradeLiftIncl_actual ((EActY).comp_mem Y.gradeE_actual
    ((EActY).adjoint_mem Y.gradeLiftIncl_actual))

/-- The projection of the grade lift is idempotent. -/
theorem gradeLiftProj_idem : Y.gradeLiftProj ≫ Y.gradeLiftProj = Y.gradeLiftProj :=
  compressProj_idem _ _ Y.gradeE_idem Y.pdd_gradeE

/-- The projection of the grade lift is self-adjoint. -/
theorem gradeLiftProj_adjoint : (EDagY).adjoint Y.gradeLiftProj = Y.gradeLiftProj :=
  compressProj_adjoint _ _ Y.gradeE_adjoint

/-- **The grade projection carried to the lift word is natural for the passages of the lift word.** -/
theorem gradeLiftProj_natural (b : Bool) : ObjNatural (Y.gradeLiftPass b) (Y.gradeLiftPass b) Y.gradeLiftProj :=
  (Y.gradeLift_objNatural b).comp ((cellGradeHost_eNatural Y.M Y.xfer Y.O (corner_one Y.O.res)
    (one_mem_refAlg' Y.O.res) (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR)
    (cpass_whole Y.O.res Y.M.L1) (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL)
    (cpass_whole Y.O.res Y.M.R1) (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj
    Y.keep Y.roots Y.d Y.lastSlotL Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw Y.gradeVe_corner
    Y.gradeVe_mem Y.gradeVe_pos b).comp (Y.gradeLift_objNatural b).adjoint)

/-- **The anchored range of the grade code on the lift word**: the range `R_w` of `e_w`, with its isometry `k`. -/
abbrev gradeRange :=
  ReadWords.extSplit (fun a => ((RngY) a).iso) (fun a => ((RngY) a).proj) Y.gradeLiftProj Y.gradeLiftProj_actual
    Y.gradeLiftProj_idem Y.gradeLiftProj_adjoint

/-! ### The cut of the passages of a code on the word of its realization list -/

/-- The realization of the word of a code in the word of its realization list is an isometry. -/
theorem sortIota_iso (c : Y.CellSortCode) : (Y.sortIota c).hom ≫ (EDagY).adjoint (Y.sortIota c).hom = 𝟙 _ :=
  iso_eqToHom _ (Y.sortWire_aread c) ((AlphY).rincl_iso c.U)

/-- The projection of a code on the word of its realization list, `ιᴴ e ι`. -/
theorem sortProj_hom_hom (c : Y.CellSortCode) :
    (Y.sortProj c).hom.hom = (EDagY).adjoint (Y.sortIota c).hom ≫ c.e.hom ≫ (Y.sortIota c).hom :=
  rfl

/-- The passage of a code through a letter on the word of its realization list, `(ιᴴ ▷ W) π (W ◁ ι)`. -/
theorem sortPass_hom_hom (c : Y.CellSortCode) (b : Bool) :
    (Y.sortPass c b).hom.hom = ((EDagY).adjoint (Y.sortIota c).hom ▷ (ExtCY).letter b) ≫ (c.Pw.pass b).map ≫
      ((ExtCY).letter b ◁ (Y.sortIota c).hom) :=
  rfl

/-- **The bridge for a code** (Lemma 15.17): for an isometry `j` into the word of the code with `e jᴴ j = e = jᴴ j e`,
intertwining a passage `p` with the passage of the code, and the range `k` of `j e jᴴ`, the passage of the code
through a letter cut by its projection `Π` is the compressed passage `(k ▷ W) p (W ◁ kᴴ)` carried along `k j ι`, cut by
`Π`. -/
theorem sortPass_range_bridge (c : Y.CellSortCode) (b : Bool)
    {A R : type_of% (Detectors.Alpha.aread (AlphY).obj c.U)} (j : A ⟶ Detectors.Alpha.aread (AlphY).obj c.U)
    (h1 : c.e.hom ≫ (EDagY).adjoint j ≫ j = c.e.hom) (h2 : (EDagY).adjoint j ≫ j ≫ c.e.hom = c.e.hom) (k : R ⟶ A)
    (hk : (EDagY).adjoint k ≫ k = j ≫ c.e.hom ≫ (EDagY).adjoint j) (p : Passage (EDagY) A ((ExtCY).letter b))
    (hn : ObjNatural p (c.Pw.pass b) j) :
    ((Y.sortProj c).hom.hom ▷ (ExtCY).letter b) ≫ (Y.sortPass c b).hom.hom ≫
        ((ExtCY).letter b ◁ (Y.sortProj c).hom.hom) =
      ((Y.sortProj c).hom.hom ▷ (ExtCY).letter b) ≫
        ((EDagY).adjoint (k ≫ j ≫ (Y.sortIota c).hom) ▷ (ExtCY).letter b) ≫
        ((k ▷ (ExtCY).letter b) ≫ p.map ≫ ((ExtCY).letter b ◁ (EDagY).adjoint k)) ≫
        ((ExtCY).letter b ◁ (k ≫ j ≫ (Y.sortIota c).hom)) ≫ ((ExtCY).letter b ◁ (Y.sortProj c).hom.hom) := by
  have hE : c.e.hom ≫ c.e.hom = c.e.hom := congrArg InducedCategory.Hom.hom c.K.e_idem
  exact cut_range_bridge _ (Y.sortIota_iso c) _ hE _ h1 h2 _ hk _ _ hn _ (Y.sortProj_hom_hom c) _
    (Y.sortPass_hom_hom c b)

/-! ### The anchored range of the grade code -/

variable (Hd : CellLetterData Y Y.gradeWordCode Y.gradeLetterPasses)

/-- **The inclusion of the lift word into the word of the grade code.** -/
def gradeLiftInclW : (Y.codeLifts (.inr true)).range ⊗ (Y.codeLifts (.inr false)).range ⟶
    Detectors.Alpha.aread (AlphY).obj (Y.gradeSortCode Hd).U :=
  Y.gradeLiftIncl

/-- **The anchored range of the grade code in the word of its realization list**: `ι'' = k j ι`. -/
abbrev gradeAnchor := Y.gradeRange.incl ≫ Y.gradeLiftInclW Hd ≫ (Y.sortIota (Y.gradeSortCode Hd)).hom

/-- The grade projection absorbs the range of the grade inclusion. -/
theorem gradeW_pdd :
    (Y.gradeSortCode Hd).e.hom ≫ (EDagY).adjoint (Y.gradeLiftInclW Hd) ≫ Y.gradeLiftInclW Hd =
      (Y.gradeSortCode Hd).e.hom :=
  Y.gradeE_pdd

/-- The range of the grade inclusion absorbs the grade projection. -/
theorem pdd_gradeW :
    (EDagY).adjoint (Y.gradeLiftInclW Hd) ≫ Y.gradeLiftInclW Hd ≫ (Y.gradeSortCode Hd).e.hom =
      (Y.gradeSortCode Hd).e.hom :=
  Y.pdd_gradeE

/-- The range projection of the grade range inclusion is the grade lift inclusion conjugating the
    idempotent of the grade sort code. -/
theorem gradeRange_proj :
    (EDagY).adjoint Y.gradeRange.incl ≫ Y.gradeRange.incl =
      Y.gradeLiftInclW Hd ≫ (Y.gradeSortCode Hd).e.hom ≫ (EDagY).adjoint (Y.gradeLiftInclW Hd) :=
  Y.gradeRange.incl_proj

/-- **The anchored range is an isometry**: `ι'' r'' = 1`. -/
theorem gradeAnchor_iso : Y.gradeAnchor Hd ≫ (EDagY).adjoint (Y.gradeAnchor Hd) = 𝟙 _ :=
  anchor_iso _ (Y.sortIota_iso _) _ _ Y.gradeLiftIncl_iso Y.gradeRange.incl_iso

/-- **The projection of the code is the range projection of the anchored range**: `Π = r'' ι''`. -/
theorem gradeAnchor_range :
    (EDagY).adjoint (Y.gradeAnchor Hd) ≫ Y.gradeAnchor Hd = (Y.sortProj (Y.gradeSortCode Hd)).hom.hom :=
  anchor_range' _ _ _ (Y.gradeW_pdd Hd) (Y.pdd_gradeW Hd) _ (Y.gradeRange_proj Hd) _ (Y.sortProj_hom_hom _)

/-! ### The bridge -/

/-- **The passage of the grade code through a letter, cut by its projection on both sides, is the passage of its
anchored range through the letter carried along `ι''`** (Lemma 15.17): with `P''_b = (k ▷ W_b) P (W_b ◁ kᴴ)` for the
passage `P` of the lift word through `W_b`,
`(Π ▷ W_b) X.pass (W_b ◁ Π) = (Π ▷ W_b) (r'' ▷ W_b) P''_b (W_b ◁ ι'') (W_b ◁ Π)`. -/
theorem sortPass_proj_bridge (b : Bool) :
    ((Y.sortProj (Y.gradeSortCode Hd)).hom.hom ▷ (ExtCY).letter b) ≫
        (Y.sortPass (Y.gradeSortCode Hd) b).hom.hom ≫
        ((ExtCY).letter b ◁ (Y.sortProj (Y.gradeSortCode Hd)).hom.hom) =
      ((Y.sortProj (Y.gradeSortCode Hd)).hom.hom ▷ (ExtCY).letter b) ≫
        ((EDagY).adjoint (Y.gradeAnchor Hd) ▷ (ExtCY).letter b) ≫
        ((Y.gradeRange.incl ▷ (ExtCY).letter b) ≫ (Y.gradeLiftPass b).map ≫
          ((ExtCY).letter b ◁ (EDagY).adjoint Y.gradeRange.incl)) ≫
        ((ExtCY).letter b ◁ Y.gradeAnchor Hd) ≫
        ((ExtCY).letter b ◁ (Y.sortProj (Y.gradeSortCode Hd)).hom.hom) :=
  Y.sortPass_range_bridge (Y.gradeSortCode Hd) b (Y.gradeLiftInclW Hd) (Y.gradeW_pdd Hd) (Y.pdd_gradeW Hd)
    Y.gradeRange.incl (Y.gradeRange_proj Hd) (Y.gradeLiftPass b) (Y.gradeLift_objNatural b)

end RNatCell

end SymPlGH.Evaluation.Odd.Record
