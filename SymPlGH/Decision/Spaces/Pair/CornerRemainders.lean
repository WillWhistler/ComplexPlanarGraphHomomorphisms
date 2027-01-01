module

public import SymPlGH.Decision.Spaces.Pair.CornerCriterion
public import SymPlGH.Decision.Spaces.Pair.FrobeniusDual

/-!
# The remainders of a corner, restricted as wholes

Theorem 44.4, the alphabet: the pairs and reorderings of Section 44 and Lemma 43.6 are used before taking
the corner; the two symmetric letters and each whole remainder are restricted to `o` at both ends, and zero
remainders are discarded. For a pair comparison first include `(oR_io)(oR_jo)` in `oR_iR_jo` and
then apply the comparison. Since
symmetric letters commute with `o` by naturality, the target is precisely a sum of restricted normal words (Section 44
and Lemma 43.6). No
chain is commuted with `o`.

* **Compression** (`cmpMap_isometry`, `cmpTensorIncl`): the compression of an isometry is an isometry, and the
  inclusion `(oXo)(oYo) → o(XY)o` through the middle unit is an isometry (`cmpTensorIncl_isometry`), unitary when the
  first factor commutes with `o` (`cmpTensorIncl_unitary`, from `cproj_tensor_of_central_left`).
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Spaces.Pair

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.CompactOpening SymPlGH.ComplexDagger SymPlGH.Decision.Spaces.Sharp
open SymPlGH.Decision.Spaces.Words SymPlGH.Decision.Spaces.Fibres
open SymPlGH.IdempotentCompletion SymPlGH.Tensor.Symmetry

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]
variable {d : MonoidalDagger C} {o : 𝟙_ C ⟶ 𝟙_ C} [ho : Fact (UnitProj d o)]

attribute [local instance] karoubiLinear
attribute [local instance] IdempotentCompletion.monoidal
attribute [local instance] CompactOpening.karoubi_monoidal_preadditive
attribute [local instance] CompactOpening.karoubi_monoidal_linear
attribute [local instance] Corner.monoidal

/-! ### Compression of maps and products -/

/-- **The compression of an isometry is an isometry.** -/
theorem cmpMap_isometry {X Y : TargetRanges d} {w : X ⟶ Y}
    (hw : IsIsometry (DaggerKaroubi.monoidalDagger d) w) :
    IsIsometry (Corner.dagger (d := d) (o := o)) (cmpMap o w) := by
  apply ObjectProperty.hom_ext
  change (cmpι o X ≫ w ≫ (DaggerKaroubi.monoidalDagger d).adjoint (cmpι o Y)) ≫
    (DaggerKaroubi.monoidalDagger d).adjoint (cmpι o X ≫ w ≫ (DaggerKaroubi.monoidalDagger d).adjoint (cmpι o Y)) =
      𝟙 (cmpRange o X)
  simp only [(DaggerKaroubi.monoidalDagger d).adjoint_comp, (DaggerKaroubi.monoidalDagger d).adjoint_adjoint,
    Category.assoc]
  rw [← Category.assoc ((DaggerKaroubi.monoidalDagger d).adjoint (cmpι o Y)), cmpι_proj, ← Category.assoc w,
    ← cproj_natural, Category.assoc, reassoc_of% hw, ← Category.assoc, cmpι_cproj, cmpι_iso]

/-- The compression projection of a product whose first factor commutes with `o`. -/
theorem cproj_tensor_of_central_left {X : TargetRanges d} (Y : TargetRanges d)
    (hX : lact (unitK d o) X = ract (unitK d o) X) :
    cproj o (X ⊗ Y) = cproj o X ⊗ₘ cproj o Y := by
  rw [cproj_eq_lact hX, cproj, cproj, lact_tensor, ract_tensor, MonoidalCategory.tensorHom_def, whiskerLeft_comp,
    whiskerLeft_lact, ← hX, ← Category.assoc, ← comp_whiskerRight, lact_idem]

variable (o) in
/-- **The inclusion `(oXo)(oYo) → o(XY)o`** through the middle unit (Theorem 44.4: `(oR_io)(oR_jo)` is first included in
`oR_iR_jo`). -/
def cmpTensorIncl (X Y : TargetRanges d) : cmp o X ⊗ cmp o Y ⟶ cmp o (X ⊗ Y) :=
  ObjectProperty.homMk ((cmpι o X ⊗ₘ cmpι o Y) ≫ (DaggerKaroubi.monoidalDagger d).adjoint (cmpι o (X ⊗ Y)))

/-- The corner projection of `X ⊗ Y` fixes the tensor of the corner inclusions. -/
theorem cmpι_tensor_cproj_both (X Y : TargetRanges d) :
    (cmpι o X ⊗ₘ cmpι o Y) ≫ cproj o (X ⊗ Y) = cmpι o X ⊗ₘ cmpι o Y := by
  rw [cproj, lact_tensor, ract_tensor, ← Category.assoc, ← tensorHom_id, tensorHom_comp_tensorHom,
    ← id_tensorHom, tensorHom_comp_tensorHom, Category.comp_id, Category.comp_id, cmpι_lact, cmpι_ract]

/-- **The inclusion through the middle unit is an isometry.** -/
theorem cmpTensorIncl_isometry (X Y : TargetRanges d) :
    IsIsometry (Corner.dagger (d := d) (o := o)) (cmpTensorIncl o X Y) := by
  apply ObjectProperty.hom_ext
  change ((cmpι o X ⊗ₘ cmpι o Y) ≫ (DaggerKaroubi.monoidalDagger d).adjoint (cmpι o (X ⊗ Y))) ≫
    (DaggerKaroubi.monoidalDagger d).adjoint ((cmpι o X ⊗ₘ cmpι o Y) ≫
      (DaggerKaroubi.monoidalDagger d).adjoint (cmpι o (X ⊗ Y))) = 𝟙 (cmpRange o X ⊗ cmpRange o Y)
  simp only [(DaggerKaroubi.monoidalDagger d).adjoint_comp, (DaggerKaroubi.monoidalDagger d).adjoint_adjoint,
    Category.assoc]
  rw [← Category.assoc ((DaggerKaroubi.monoidalDagger d).adjoint (cmpι o (X ⊗ Y))), cmpι_proj, ← Category.assoc,
    cmpι_tensor_cproj_both, DaggerKaroubi.adjoint_tensor, tensorHom_comp_tensorHom, cmpι_iso, cmpι_iso,
    id_tensorHom_id]

/-- **The inclusion through the middle unit is unitary when the first factor commutes with `o`**: then the middle
unit passes it. -/
theorem cmpTensorIncl_unitary {X : TargetRanges d} (Y : TargetRanges d)
    (hX : lact (unitK d o) X = ract (unitK d o) X) :
    IsUnitary (Corner.dagger (d := d) (o := o)) (cmpTensorIncl o X Y) := by
  refine ⟨cmpTensorIncl_isometry X Y, ObjectProperty.hom_ext _ ?_⟩
  change (DaggerKaroubi.monoidalDagger d).adjoint ((cmpι o X ⊗ₘ cmpι o Y) ≫
      (DaggerKaroubi.monoidalDagger d).adjoint (cmpι o (X ⊗ Y))) ≫
    ((cmpι o X ⊗ₘ cmpι o Y) ≫ (DaggerKaroubi.monoidalDagger d).adjoint (cmpι o (X ⊗ Y))) =
      𝟙 (cmpRange o (X ⊗ Y))
  simp only [(DaggerKaroubi.monoidalDagger d).adjoint_comp, (DaggerKaroubi.monoidalDagger d).adjoint_adjoint,
    Category.assoc]
  rw [← Category.assoc ((DaggerKaroubi.monoidalDagger d).adjoint (cmpι o X ⊗ₘ cmpι o Y)),
    DaggerKaroubi.adjoint_tensor, tensorHom_comp_tensorHom, cmpι_proj, cmpι_proj,
    ← cproj_tensor_of_central_left Y hX, ← Category.assoc, cmpι_cproj, cmpι_iso]

/-- The adjoint of a unitary is unitary. -/
theorem isUnitary_adjoint' {K : Type*} [Category K] [MonoidalCategory K] [Preadditive K] [Linear ℂ K]
    {e : MonoidalDagger K} {X Y : K} {f : X ⟶ Y} (hf : IsUnitary e f) : IsUnitary e (e.adjoint f) :=
  ⟨by rw [e.adjoint_adjoint]; exact hf.2, by rw [e.adjoint_adjoint]; exact hf.1⟩

/-! ### Words of letters passing `o` -/

/-- Ranges on which the unit projection acts the same from both sides are closed under tensor
    products. -/
theorem lact_eq_ract_tensor' {X Y : TargetRanges d} (hX : lact (unitK d o) X = ract (unitK d o) X)
    (hY : lact (unitK d o) Y = ract (unitK d o) Y) : lact (unitK d o) (X ⊗ Y) = ract (unitK d o) (X ⊗ Y) := by
  rw [lact_tensor, ract_tensor, hX, ← whiskerLeft_lact, hY]

/-- **A word of letters passing `o` passes `o`.** -/
theorem lact_eq_ract_listObj {Ltr : Type} (F : Ltr → TargetRanges d)
    (hF : ∀ g, lact (unitK d o) (F g) = ract (unitK d o) (F g)) :
    ∀ zs : List Ltr, lact (unitK d o) (listObj F zs) = ract (unitK d o) (listObj F zs)
  | [] => by rw [listObj, lact_unit, ract_unit]
  | g :: zs => lact_eq_ract_tensor' (hF g) (lact_eq_ract_listObj F hF zs)

variable (o) in
/-- The compression of the unit onto the unit of the corner. -/
def cmpUnitMap : cmp o (𝟙_ (TargetRanges d)) ⟶ 𝟙_ (Corner d o) :=
  ObjectProperty.homMk (cmpι o (𝟙_ (TargetRanges d)) ≫ (DaggerKaroubi.monoidalDagger d).adjoint (unitι o))

/-- The compressed unit map is unitary. -/
theorem cmpUnitMap_unitary : IsUnitary (Corner.dagger (d := d) (o := o)) (cmpUnitMap (d := d) o) := by
  refine ⟨ObjectProperty.hom_ext _ ?_, ObjectProperty.hom_ext _ ?_⟩
  · change (cmpι o (𝟙_ (TargetRanges d)) ≫ (DaggerKaroubi.monoidalDagger d).adjoint (unitι o)) ≫
      (DaggerKaroubi.monoidalDagger d).adjoint (cmpι o (𝟙_ (TargetRanges d)) ≫
        (DaggerKaroubi.monoidalDagger d).adjoint (unitι o)) = 𝟙 (cmpRange o (𝟙_ (TargetRanges d)))
    simp only [(DaggerKaroubi.monoidalDagger d).adjoint_comp, (DaggerKaroubi.monoidalDagger d).adjoint_adjoint,
      Category.assoc]
    rw [← Category.assoc ((DaggerKaroubi.monoidalDagger d).adjoint (unitι o)), unitι_proj, ← cproj_unit,
      ← Category.assoc, cmpι_cproj, cmpι_iso]
  · change (DaggerKaroubi.monoidalDagger d).adjoint (cmpι o (𝟙_ (TargetRanges d)) ≫
        (DaggerKaroubi.monoidalDagger d).adjoint (unitι o)) ≫
      (cmpι o (𝟙_ (TargetRanges d)) ≫ (DaggerKaroubi.monoidalDagger d).adjoint (unitι o)) =
        𝟙 (unitObj ho.out)
    simp only [(DaggerKaroubi.monoidalDagger d).adjoint_comp, (DaggerKaroubi.monoidalDagger d).adjoint_adjoint,
      Category.assoc]
    rw [← Category.assoc ((DaggerKaroubi.monoidalDagger d).adjoint (cmpι o (𝟙_ (TargetRanges d)))), cmpι_proj,
      cproj_unit, ← Category.assoc, unitι_unitK, unitι_iso]
    rfl

variable (o) in
/-- **The compression of a word onto the word of the compressed letters**, through the middle units. -/
def cmpWordMap {Ltr : Type} (F : Ltr → TargetRanges d) :
    ∀ zs : List Ltr, cmp o (listObj F zs) ⟶ listObj (fun g => cmp o (F g)) zs
  | [] => cmpUnitMap o
  | g :: zs => (Corner.dagger (d := d) (o := o)).adjoint (cmpTensorIncl o (F g) (listObj F zs)) ≫
      cmp o (F g) ◁ cmpWordMap F zs

/-- **The compression of a word of letters passing `o` is the word of the compressed letters.** -/
theorem cmpWordMap_unitary {Ltr : Type} (F : Ltr → TargetRanges d)
    (hF : ∀ g, lact (unitK d o) (F g) = ract (unitK d o) (F g)) :
    ∀ zs : List Ltr, IsUnitary (Corner.dagger (d := d) (o := o)) (cmpWordMap o F zs)
  | [] => cmpUnitMap_unitary
  | g :: zs => LetterPassages.isUnitary_comp (isUnitary_adjoint' (cmpTensorIncl_unitary _ (hF g)))
      (LetterPassages.isUnitary_whiskerLeft _ (cmpWordMap_unitary F hF zs))

/-- The range of the identity of a word of the corner as the word of the ranges of its letters. -/
def inclListMap {Ltr : Type} (F : Ltr → Corner d o) :
    ∀ zs : List Ltr, incl (Corner.dagger (d := d) (o := o)) (listObj F zs) ⟶
      listObj (fun g => incl (Corner.dagger (d := d) (o := o)) (F g)) zs
  | [] => fullMap rfl incl_unit_p (𝟙 _)
  | g :: zs => fullMap rfl (incl_tensor_p _ _) (𝟙 _) ≫
      incl (Corner.dagger (d := d) (o := o)) (F g) ◁ inclListMap F zs

/-- The inclusion map of a list of corner letters is unitary. -/
theorem inclListMap_unitary {Ltr : Type} (F : Ltr → Corner d o) :
    ∀ zs : List Ltr, IsUnitary (DaggerKaroubi.monoidalDagger (Corner.dagger (d := d) (o := o))) (inclListMap F zs)
  | [] => fullMap_unitary _ _ ⟨(Category.id_comp _).trans ((Corner.dagger (d := d) (o := o)).adjoint_id _),
      (Category.comp_id _).trans ((Corner.dagger (d := d) (o := o)).adjoint_id _)⟩
  | _ :: zs => LetterPassages.isUnitary_comp (fullMap_unitary _ _
      ⟨(Category.id_comp _).trans ((Corner.dagger (d := d) (o := o)).adjoint_id _),
        (Category.comp_id _).trans ((Corner.dagger (d := d) (o := o)).adjoint_id _)⟩)
      (LetterPassages.isUnitary_whiskerLeft _ (inclListMap_unitary F zs))

/-! ### The restricted remainders -/

namespace PairSetup

variable {Λ : Type} {Zl : Λ → TargetRanges d}
  (U : PairSetup (Corner.dagger (d := d) (o := o)) (fun l => cmp o (Zl l)))
  {Γ : Type} [Fintype Γ] [LinearOrder Γ] (lt : Γ → Λ) (sums : HasOrthSums (Corner.dagger (d := d) (o := o)))
  (Pc : Γ → TargetRanges d)

variable (o) in
/-- **The restricted chain word** of a list of letters: the whole word restricted to `o` at both ends, as a range
of the corner. -/
abbrev cword (w : List Γ) : TargetRanges (Corner.dagger (d := d) (o := o)) :=
  incl (Corner.dagger (d := d) (o := o)) (cmp o (listObj Pc w))

/-- **The restricted remainders** `R_{S,ε} = L^ε ⊗ o P_S o`, the letters of `S` in increasing order and the chain word
restricted to `o` as a whole (Theorem 44.4). -/
def remObjO (x : Finset Γ × Bool) : TargetRanges (Corner.dagger (d := d) (o := o)) :=
  U.Lpow lt sums x.2 ⊗ cword o Pc (x.1.sort (· ≤ ·))

/-- **The merge of two restricted chain words**: the inclusion `(oP_S o)(oP_{S'} o) → o P_S P_{S'} o` through the
middle unit, then the compressed reassociation. -/
theorem exists_mergeO (S S' : List Γ) :
    ∃ f : cword o Pc S ⊗ cword o Pc S' ⟶ cword o Pc (S ++ S'),
      IsIsometry (DaggerKaroubi.monoidalDagger (Corner.dagger (d := d) (o := o))) f := by
  obtain ⟨j, hj⟩ := exists_joinZ (Zc := Pc) (d := DaggerKaroubi.monoidalDagger d) S S' (𝟙_ _)
  have hjT : IsIsometry (DaggerKaroubi.monoidalDagger d) (listObj Pc S ◁ (ρ_ _).inv ≫ j ≫ (ρ_ _).hom) :=
    IsIsometry.comp (IsIsometry.whiskerLeft _ (IsIsometry.of_unitary (LetterPassages.isUnitary_rightUnitor_inv _)))
      (IsIsometry.comp hj (IsIsometry.of_unitary (LetterPassages.isUnitary_rightUnitor_hom _)))
  exact ⟨fullMap (incl_tensor_p _ _) rfl
      (cmpTensorIncl o _ _ ≫ cmpMap o (listObj Pc S ◁ (ρ_ _).inv ≫ j ≫ (ρ_ _).hom)),
    fullMap_isometry _ _ (IsIsometry.comp (cmpTensorIncl_isometry _ _) (cmpMap_isometry hjT))⟩

/-- **The `L`'s of a product of two restricted remainders move in front** of its chain words, which merge. -/
theorem exists_frontO (i : Option (Finset Γ × Bool)) (l : Finset Γ × Bool) :
    ∃ f : rem (U.remObjO lt sums Pc) i ⊗ U.remObjO lt sums Pc l ⟶
      U.Lpow lt sums (remWord i).1 ⊗ (U.Lpow lt sums l.2 ⊗ cword o Pc ((remWord i).2 ++ l.1.sort (· ≤ ·))),
      IsIsometry (DaggerKaroubi.monoidalDagger (Corner.dagger (d := d) (o := o))) f := by
  rcases i with _ | ⟨S, a⟩
  · exact ⟨𝟙 _, (Category.id_comp _).trans
      ((DaggerKaroubi.monoidalDagger (Corner.dagger (d := d) (o := o))).adjoint_id _)⟩
  · obtain ⟨j, hj⟩ := exists_mergeO (o := o) Pc (S.sort (· ≤ ·)) (l.1.sort (· ≤ ·))
    refine ⟨(α_ _ _ _).hom ≫ U.Lpow lt sums a ◁ ((α_ _ _ _).inv ≫
      (DaggerKaroubi.monoidalDagger (Corner.dagger (d := d) (o := o))).adjoint ((U.Lhb lt sums l.2).hb _) ▷ _ ≫
        (α_ _ _ _).hom ≫ U.Lpow lt sums l.2 ◁ j), ?_⟩
    exact IsIsometry.comp (IsIsometry.of_unitary (LetterPassages.isUnitary_assoc_hom _ _ _))
      (IsIsometry.whiskerLeft _ (IsIsometry.comp
        (IsIsometry.of_unitary (LetterPassages.isUnitary_assoc_inv _ _ _))
        (IsIsometry.comp (IsIsometry.whiskerRight (isIsometry_adjoint_hb _ _) _)
          (IsIsometry.comp (IsIsometry.of_unitary (LetterPassages.isUnitary_assoc_hom _ _ _))
            (IsIsometry.whiskerLeft _ hj)))))

/-- **The reduction of a restricted chain word** (Theorem 44.4): the reduction of the uncut
chain word by the pair data of `T_c`, compressed to `o`; the central word passes `o`, so its compression is the
word of the compressed central letters. -/
theorem exists_reductionO (hZ : ∀ l, lact (unitK d o) (Zl l) = ract (unitK d o) (Zl l))
    (hPD : PairData (DaggerKaroubi.monoidalDagger d) Pc (fun p => Zl (lt p))) (w : List Γ) :
    ∃ (zs T : List Γ) (f : cword o Pc w ⟶ listObj (U.zObj lt) zs ⊗ cword o Pc T),
      IsIsometry (DaggerKaroubi.monoidalDagger (Corner.dagger (d := d) (o := o))) f ∧ T.Pairwise (· < ·) ∧
        zs.length ≤ w.length := by
  obtain ⟨zs, T, f, hf, hT, hzs⟩ := exists_reductionL hPD w
  have hg : IsIsometry (Corner.dagger (d := d) (o := o))
      (cmpMap o f ≫ (Corner.dagger (d := d) (o := o)).adjoint (cmpTensorIncl o _ _) ≫
        cmpWordMap o (fun p => Zl (lt p)) zs ▷ cmp o (listObj Pc T)) :=
    IsIsometry.comp (cmpMap_isometry hf) (IsIsometry.comp
      (IsIsometry.of_unitary (isUnitary_adjoint' (cmpTensorIncl_unitary _
        (lact_eq_ract_listObj (fun p => Zl (lt p)) (fun p => hZ (lt p)) zs))))
      (IsIsometry.whiskerRight (IsIsometry.of_unitary
        (cmpWordMap_unitary (fun p => Zl (lt p)) (fun p => hZ (lt p)) zs)) _))
  refine ⟨zs, T, fullMap rfl rfl (cmpMap o f ≫ (Corner.dagger (d := d) (o := o)).adjoint (cmpTensorIncl o _ _) ≫
      cmpWordMap o (fun p => Zl (lt p)) zs ▷ cmp o (listObj Pc T)) ≫ fullMap rfl (incl_tensor_p _ _) (𝟙 _) ≫
        inclListMap (fun p => cmp o (Zl (lt p))) zs ▷ cword o Pc T, ?_, hT, hzs⟩
  exact IsIsometry.comp (fullMap_isometry _ _ hg) (IsIsometry.comp (IsIsometry.of_unitary (fullMap_unitary _ _
    ⟨(Category.id_comp _).trans ((Corner.dagger (d := d) (o := o)).adjoint_id _),
      (Category.comp_id _).trans ((Corner.dagger (d := d) (o := o)).adjoint_id _)⟩))
    (IsIsometry.whiskerRight (IsIsometry.of_unitary (inclListMap_unitary _ zs)) _))

local notation "dKo" => DaggerKaroubi.monoidalDagger (Corner.dagger (d := d) (o := o))

/-- **The decomposition of a product of two restricted remainders** into restricted remainders followed by words
in `D`, as an isometric column (Theorem 44.4: `(oR_io)(oR_jo)` is first included in `oR_iR_jo`, and then the
comparison is applied). -/
theorem exists_blockColumnLO (hZ : ∀ l, lact (unitK d o) (Zl l) = ract (unitK d o) (Zl l))
    (hPD : PairData (DaggerKaroubi.monoidalDagger d) Pc (fun p => Zl (lt p)))
    (i : Option (Finset Γ × Bool)) (l : Finset Γ × Bool) :
    ∃ c : List (Σ q : Option (Finset Γ × Bool) × Word Bool,
      rem (U.remObjO lt sums Pc) i ⊗ U.remObjO lt sums Pc l ⟶
        rem (U.remObjO lt sums Pc) q.1 ⊗ real (U.letter lt sums) q.2),
      IsoColumn dKo c ∧
        (∀ x ∈ c, Fibres.wlen x.1.2 ≤ ((remWord i).2 ++ l.1.sort (· ≤ ·)).length + 2) ∧
        c.length ≤ blockBound (Fintype.card Γ) := by
  obtain ⟨f1, hf1⟩ := U.exists_frontO lt sums Pc i l
  obtain ⟨zs, T, f2, hf2, hT, hzs⟩ := U.exists_reductionO lt Pc hZ hPD ((remWord i).2 ++ l.1.sort (· ≤ ·))
  have hsort : T = T.toFinset.sort (· ≤ ·) :=
    ((List.toFinset_sort (· ≤ ·) (hT.imp ne_of_lt)).2 (hT.imp le_of_lt)).symm
  let A := U.Lpow lt sums (remWord i).1
  let B := U.Lpow lt sums l.2
  let PT := cword o Pc T
  let Dl := U.letter lt sums
  let g0 : rem (U.remObjO lt sums Pc) i ⊗ U.remObjO lt sums Pc l ⟶
      A ⊗ (B ⊗ (listObj (U.zObj lt) zs ⊗ PT)) := f1 ≫ A ◁ B ◁ f2
  let c1 := tensorColumn (T := fun _ : Unit => A) [⟨(), 𝟙 A⟩]
    (tensorColumn (T := fun _ : Unit => B) [⟨(), 𝟙 B⟩]
      (tensorColumn (U.centralColumn lt sums zs) (T' := fun _ : Unit => PT) [⟨(), 𝟙 PT⟩]))
  let c2 : ∀ t : Unit × (Unit × ((Word Bool × Bool) × Unit)),
      List (Σ t' : Unit × ((Word Bool × Bool) × Unit),
        A ⊗ (B ⊗ ((real Dl t.2.2.1.1 ⊗ U.Lpow lt sums t.2.2.1.2) ⊗ PT)) ⟶
          A ⊗ ((real Dl t'.2.1.1 ⊗ U.Lpow lt sums t'.2.1.2) ⊗ PT)) := fun t =>
    bindColumn (T := fun _ : Unit => A ⊗ ((B ⊗ (real Dl t.2.2.1.1 ⊗ U.Lpow lt sums t.2.2.1.2)) ⊗ PT))
      [⟨(), A ◁ (α_ _ _ _).inv⟩] fun _ =>
        tensorColumn (T := fun _ : Unit => A) [⟨(), 𝟙 A⟩]
          (tensorColumn (U.lColumn lt sums l.2 t.2.2.1) (T' := fun _ : Unit => PT) [⟨(), 𝟙 PT⟩])
  let c3 : ∀ t : Unit × ((Word Bool × Bool) × Unit),
      List (Σ t' : (Word Bool × Bool) × Unit,
        A ⊗ ((real Dl t.2.1.1 ⊗ U.Lpow lt sums t.2.1.2) ⊗ PT) ⟶
          (real Dl t'.1.1 ⊗ U.Lpow lt sums t'.1.2) ⊗ PT) := fun t =>
    bindColumn (T := fun _ : Unit => (A ⊗ (real Dl t.2.1.1 ⊗ U.Lpow lt sums t.2.1.2)) ⊗ PT)
      [⟨(), (α_ _ _ _).inv⟩] fun _ =>
        tensorColumn (U.lColumn lt sums (remWord i).1 t.2.1) (T' := fun _ : Unit => PT) [⟨(), 𝟙 PT⟩]
  let c4 : ∀ t : (Word Bool × Bool) × Unit,
      List (Σ q : Option (Finset Γ × Bool) × Word Bool,
        (real Dl t.1.1 ⊗ U.Lpow lt sums t.1.2) ⊗ PT ⟶
          rem (U.remObjO lt sums Pc) q.1 ⊗ real Dl q.2) := fun t =>
    [⟨(some (T.toFinset, t.1.2), t.1.1), (α_ _ _ _).hom ≫
      (U.pairLetters lt sums).crossing t.1.1 _ ≫
        (U.Lpow lt sums t.1.2 ◁ eqToHom (congrArg (cword o Pc) hsort)) ▷ _⟩]
  refine ⟨bindColumn (bindColumn (bindColumn
    (bindColumn (T := fun _ : Unit => A ⊗ (B ⊗ (listObj (U.zObj lt) zs ⊗ PT)))
      [⟨(), g0⟩] fun _ => c1) c2) c3) c4, ?_, ?_, ?_⟩
  rotate_left
  · intro x hx
    obtain ⟨y3, hy3, z4, hz4, hx4⟩ := fst_mem_bindColumn hx
    simp only [c4, List.mem_singleton] at hz4
    obtain ⟨y2, hy2, z3, hz3, hy3e⟩ := fst_mem_bindColumn hy3
    simp only [c3] at hz3
    obtain ⟨_, _, w3, hw3, hz3e⟩ := fst_mem_bindColumn hz3
    obtain ⟨u3, hu3, _, _, hw3e⟩ := fst_mem_tensorColumn hw3
    obtain ⟨y1, hy1, z2, hz2, hy2e⟩ := fst_mem_bindColumn hy2
    simp only [c2] at hz2
    obtain ⟨_, _, w2, hw2, hz2e⟩ := fst_mem_bindColumn hz2
    obtain ⟨_, _, v2, hv2, hw2e⟩ := fst_mem_tensorColumn hw2
    obtain ⟨u2, hu2, _, _, hv2e⟩ := fst_mem_tensorColumn hv2
    obtain ⟨y0, _, z1, hz1, hy1e⟩ := fst_mem_bindColumn hy1
    simp only [c1] at hz1
    obtain ⟨_, _, a1, ha1, hz1e⟩ := fst_mem_tensorColumn hz1
    obtain ⟨_, _, b1, hb1, ha1e⟩ := fst_mem_tensorColumn ha1
    obtain ⟨t1, ht1, _, _, hb1e⟩ := fst_mem_tensorColumn hb1
    have l1 := U.wlen_centralColumn lt sums zs t1 ht1
    have l2 := U.wlen_lColumn lt sums l.2 _ u2 hu2
    have l3 := U.wlen_lColumn lt sums (remWord i).1 _ u3 hu3
    have e1 : Fibres.wlen y1.1.2.2.1.1 = Fibres.wlen t1.1.1 := by
      rw [hy1e, hz1e, ha1e, hb1e]
    have e2 : Fibres.wlen y2.1.2.1.1 = Fibres.wlen u2.1.1 := by
      rw [hy2e, hz2e, hw2e, hv2e]
    have e3 : Fibres.wlen y3.1.1.1 = Fibres.wlen u3.1.1 := by
      rw [hy3e, hz3e, hw3e]
    have e4 : Fibres.wlen x.1.2 = Fibres.wlen y3.1.1.1 := by
      rw [hx4, hz4]
    omega
  · have hzs' : zs.length ≤ 2 * Fintype.card Γ := by
      have h1 := length_remWord_le i
      have h2 : (l.1.sort (· ≤ ·)).length ≤ Fintype.card Γ := by
        rw [Finset.length_sort]; exact Finset.card_le_univ _
      simp only [List.length_append] at hzs; omega
    have hp : (2 * (Fintype.card Γ + 1)) ^ zs.length ≤ (2 * (Fintype.card Γ + 1)) ^ (2 * Fintype.card Γ) :=
      Nat.pow_le_pow_right (by omega) hzs'
    have hc := (U.length_centralColumn_le lt sums zs).trans hp
    refine (length_bindColumn_le _ _ (B := 1) fun _ => by simp [c4]).trans ?_
    refine (Nat.mul_le_mul_right _ (length_bindColumn_le _ _ (B := (Fintype.card Γ + 1) ^ 2)
      fun t => ?_)).trans ?_
    · simp only [c3]
      refine (length_bindColumn_le _ _ (B := (Fintype.card Γ + 1) ^ 2) fun _ => ?_).trans (by simp)
      simp only [length_tensorColumn, List.length_singleton, mul_one]
      exact U.length_lColumn_le lt sums _ _
    refine (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (length_bindColumn_le _ _
      (B := (Fintype.card Γ + 1) ^ 2) fun t => ?_))).trans ?_
    · simp only [c2]
      refine (length_bindColumn_le _ _ (B := (Fintype.card Γ + 1) ^ 2) fun _ => ?_).trans (by simp)
      simp only [length_tensorColumn, List.length_singleton, one_mul, mul_one]
      exact U.length_lColumn_le lt sums _ _
    refine (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (length_bindColumn_le _ _
      (B := (2 * (Fintype.card Γ + 1)) ^ (2 * Fintype.card Γ)) fun _ => ?_)))).trans ?_
    · simp only [c1, length_tensorColumn, List.length_singleton, one_mul, mul_one]
      exact hc
    simp only [List.length_singleton, one_mul, mul_one]
    exact le_of_eq (by unfold blockBound; ring)
  refine IsoColumn.bind (d := dKo) (IsoColumn.bind (d := dKo) (IsoColumn.bind (d := dKo)
    (IsoColumn.bind (d := dKo) (IsoColumn.single (d := dKo) _ _ ?_) fun _ => ?_) fun t => ?_)
      fun t => ?_) fun t => ?_
  · exact IsIsometry.comp hf1 (IsIsometry.whiskerLeft _ (IsIsometry.whiskerLeft _ hf2))
  · exact IsoColumn.tensor (d := dKo) (isoColumn_id _) (IsoColumn.tensor (d := dKo) (isoColumn_id _)
      (IsoColumn.tensor (d := dKo) (U.isoColumn_centralColumn lt sums zs) (isoColumn_id _)))
  · dsimp only [c2]
    refine IsoColumn.bind (d := dKo) (IsoColumn.single (d := dKo) () _ ?_) fun _ => ?_
    · exact IsIsometry.whiskerLeft _ (IsIsometry.of_unitary (LetterPassages.isUnitary_assoc_inv _ _ _))
    exact IsoColumn.tensor (d := dKo) (isoColumn_id _)
      (IsoColumn.tensor (d := dKo) (U.isoColumn_lColumn lt sums _ _) (isoColumn_id _))
  · dsimp only [c3]
    refine IsoColumn.bind (d := dKo) (IsoColumn.single (d := dKo) () _ ?_) fun _ => ?_
    · exact IsIsometry.of_unitary (LetterPassages.isUnitary_assoc_inv _ _ _)
    exact IsoColumn.tensor (d := dKo) (U.isoColumn_lColumn lt sums _ _) (isoColumn_id _)
  · exact IsoColumn.single (d := dKo) _ _
      (IsIsometry.comp (IsIsometry.of_unitary (LetterPassages.isUnitary_assoc_hom _ _ _))
        (IsIsometry.comp (crossing_comp_adjoint (U.pairLetters lt sums) _ _)
          (IsIsometry.whiskerRight (IsIsometry.whiskerLeft _ (isIsometry_eqToHom _)) _)))

/-- **The isometric decompositions of the restricted remainders** `oR_i o oR_l o → ⊕ oR_k o B` (Theorem 44.4), with
words of length at most `2|Γ| + 2` and at most `blockBound |Γ|` blocks. -/
theorem exists_decompositionsLO (hZ : ∀ l, lact (unitK d o) (Zl l) = ract (unitK d o) (Zl l))
    (hPD : PairData (DaggerKaroubi.monoidalDagger d) Pc (fun p => Zl (lt p))) :
    ∃ E : Decompositions (Finset Γ × Bool) Bool (U.remObjO lt sums Pc) (U.letter lt sums),
      E.Isometric dKo ∧
        (∀ i l, ∀ x ∈ E.blocks i l, Fibres.wlen x.2.1 ≤ 2 * Fintype.card Γ + 2) ∧
        ∀ i l, (E.blocks i l).length ≤ blockBound (Fintype.card Γ) := by
  choose c hc hl hn using U.exists_blockColumnLO lt sums Pc hZ hPD
  refine ⟨⟨fun i l => (c i l).map fun x => ⟨x.1.1, x.1.2, x.2⟩⟩, fun i l => ?_, fun i l x hx => ?_,
    fun i l => (List.length_map _).trans_le (hn i l)⟩
  · unfold IsIsometryList
    rw [List.map_map]
    exact hc i l
  · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
    have h := hl i l y hy
    show Fibres.wlen y.1.2 ≤ _
    have h1 := length_remWord_le i
    have h2 : (l.1.sort (· ≤ ·)).length ≤ Fintype.card Γ := by
      rw [Finset.length_sort]; exact Finset.card_le_univ _
    simp only [List.length_append] at h
    omega

/-- **The restricted decomposition of a central word followed by an increasing chain word** (Section 44: the pair
comparisons are applied to the uncut chain words, then restricted at the two outside ends): the compression of
`Z_{zs} P_S` with `S` increasing is an isometric column of restricted normal words `oR_{S,ε}o B`, the words `B` of
at most `|zs|` letters. -/
theorem exists_normalColumnO (hZ : ∀ l, lact (unitK d o) (Zl l) = ract (unitK d o) (Zl l))
    (zs S : List Γ) (hS : S.Pairwise (· < ·)) :
    ∃ c : List (Σ q : (Finset Γ × Bool) × Word Bool,
        incl (Corner.dagger (d := d) (o := o)) (cmp o (listObj (fun p => Zl (lt p)) zs ⊗ listObj Pc S)) ⟶
          U.remObjO lt sums Pc q.1 ⊗ real (U.letter lt sums) q.2),
      IsoColumn dKo c ∧ (∀ x ∈ c, Fibres.wlen x.1.2 ≤ zs.length) ∧ ∀ x ∈ c, x.1.1.1 = S.toFinset := by
  have hsort : S = S.toFinset.sort (· ≤ ·) :=
    ((List.toFinset_sort (· ≤ ·) (hS.imp ne_of_lt)).2 (hS.imp le_of_lt)).symm
  have hc : lact (unitK d o) (listObj (fun p => Zl (lt p)) zs) = ract (unitK d o) (listObj (fun p => Zl (lt p)) zs) :=
    lact_eq_ract_listObj (fun p => Zl (lt p)) (fun p => hZ (lt p)) zs
  let g0 : incl (Corner.dagger (d := d) (o := o)) (cmp o (listObj (fun p => Zl (lt p)) zs ⊗ listObj Pc S)) ⟶
      listObj (U.zObj lt) zs ⊗ cword o Pc S :=
    fullMap rfl rfl ((Corner.dagger (d := d) (o := o)).adjoint
      (cmpTensorIncl o (listObj (fun p => Zl (lt p)) zs) (listObj Pc S)) ≫
        cmpWordMap o (fun p => Zl (lt p)) zs ▷ cmp o (listObj Pc S)) ≫ fullMap rfl (incl_tensor_p _ _) (𝟙 _) ≫
      inclListMap (fun p => cmp o (Zl (lt p))) zs ▷ cword o Pc S
  have hg0 : IsIsometry dKo g0 :=
    IsIsometry.comp (fullMap_isometry _ _ (IsIsometry.comp
      (IsIsometry.of_unitary (isUnitary_adjoint' (cmpTensorIncl_unitary (o := o) (listObj Pc S) hc)))
      (IsIsometry.whiskerRight (IsIsometry.of_unitary
        (cmpWordMap_unitary (fun p => Zl (lt p)) (fun p => hZ (lt p)) zs)) _)))
      (IsIsometry.comp (IsIsometry.of_unitary (fullMap_unitary _ _
        ⟨(Category.id_comp _).trans ((Corner.dagger (d := d) (o := o)).adjoint_id _),
          (Category.comp_id _).trans ((Corner.dagger (d := d) (o := o)).adjoint_id _)⟩))
        (IsIsometry.whiskerRight (IsIsometry.of_unitary (inclListMap_unitary _ zs)) _))
  refine ⟨bindColumn (T := fun _ : Unit => listObj (U.zObj lt) zs ⊗ cword o Pc S) [⟨(), g0⟩] fun _ =>
      bindColumn (tensorColumn (U.centralColumn lt sums zs) (T' := fun _ : Unit => cword o Pc S) [⟨(), 𝟙 _⟩])
        fun t => [⟨((S.toFinset, t.1.2), t.1.1), (α_ _ _ _).hom ≫ (U.pairLetters lt sums).crossing t.1.1 _ ≫
          (U.Lpow lt sums t.1.2 ◁ eqToHom (congrArg (cword o Pc) hsort)) ▷ _⟩], ?_, ?_, ?_⟩
  · refine IsoColumn.bind (d := dKo) (IsoColumn.single (d := dKo) _ _ ?_) fun _ => ?_
    · exact hg0
    refine IsoColumn.bind (d := dKo) (IsoColumn.tensor (d := dKo) (U.isoColumn_centralColumn lt sums zs)
      (isoColumn_id _)) fun t => ?_
    exact IsoColumn.single (d := dKo) _ _
      (IsIsometry.comp (IsIsometry.of_unitary (LetterPassages.isUnitary_assoc_hom _ _ _))
        (IsIsometry.comp (crossing_comp_adjoint (U.pairLetters lt sums) _ _)
          (IsIsometry.whiskerRight (IsIsometry.whiskerLeft _ (isIsometry_eqToHom _)) _)))
  · intro x hx
    obtain ⟨_, _, z, hz, hxz⟩ := fst_mem_bindColumn hx
    obtain ⟨y, hy, w, hw, hzw⟩ := fst_mem_bindColumn hz
    simp only [List.mem_singleton] at hw
    obtain ⟨t1, ht1, _, _, hy1⟩ := fst_mem_tensorColumn hy
    have l1 := U.wlen_centralColumn lt sums zs t1 ht1
    rw [hxz, hzw, hw]
    show Fibres.wlen y.1.1.1 ≤ zs.length
    rw [hy1]
    exact l1
  · intro x hx
    obtain ⟨_, _, z, hz, hxz⟩ := fst_mem_bindColumn hx
    obtain ⟨y, -, w, hw, hzw⟩ := fst_mem_bindColumn hz
    simp only [List.mem_singleton] at hw
    rw [hxz, hzw, hw]

/-! ### Duals of the restricted remainders -/

variable (selfDual : ∀ p, ExactPairing (Pc p) (Pc p))

/-- The conjugate pairs of the uncut chain words, from the self-dualities of the chains. -/
def listPairT : ∀ w : List Γ, ConjugatePair (DaggerKaroubi.monoidalDagger d) (listObj Pc w)
  | [] => ConjugatePair.ofExactPairing (X := 𝟙_ _) (𝟙_ _)
  | p :: w =>
    letI := selfDual p
    (ConjugatePair.ofExactPairing (X := Pc p) (Pc p)).tensorPair (listPairT w)

/-- **The dual of an uncut chain word includes isometrically in the reversed word.** -/
theorem exists_listPairT_dual : ∀ w : List Γ,
    ∃ f : (listPairT Pc selfDual w).dual ⟶ listObj Pc w.reverse, IsIsometry (DaggerKaroubi.monoidalDagger d) f
  | [] => ⟨𝟙 _, (Category.id_comp _).trans ((DaggerKaroubi.monoidalDagger d).adjoint_id _)⟩
  | p :: w => by
    obtain ⟨f, hf⟩ := exists_listPairT_dual w
    obtain ⟨j, hj⟩ := exists_joinZ (Zc := Pc) (d := DaggerKaroubi.monoidalDagger d) w.reverse [p] (𝟙_ _)
    refine ⟨f ▷ Pc p ≫ listObj Pc w.reverse ◁ ((ρ_ (Pc p)).inv ≫ (ρ_ (Pc p ⊗ 𝟙_ _)).inv) ≫ j ≫ (ρ_ _).hom ≫
      eqToHom (congrArg (listObj Pc) (List.reverse_cons (a := p) (as := w)).symm), ?_⟩
    exact IsIsometry.comp (IsIsometry.whiskerRight hf _) (IsIsometry.comp (IsIsometry.whiskerLeft _
      (IsIsometry.comp (IsIsometry.of_unitary (LetterPassages.isUnitary_rightUnitor_inv _))
        (IsIsometry.of_unitary (LetterPassages.isUnitary_rightUnitor_inv _))))
      (IsIsometry.comp hj (IsIsometry.comp (IsIsometry.of_unitary (LetterPassages.isUnitary_rightUnitor_hom _))
        (isIsometry_eqToHom _))))

variable (o) in
/-- The conjugate pairs of the restricted chain words: the compressed conjugate pairs of the uncut words. -/
def cwordPair (w : List Γ) : ConjugatePair dKo (cword o Pc w) :=
  inclPair (cmpPair o (listPairT Pc selfDual w))

/-- **The conjugate pairs of the restricted remainders.** -/
def remPairO : ∀ i : Option (Finset Γ × Bool), ConjugatePair dKo (rem (U.remObjO lt sums Pc) i)
  | none => PairSetup.unitPair (d := Corner.dagger (d := d) (o := o))
  | some x => (U.Lpair lt sums x.2).tensorPair (cwordPair o Pc selfDual (x.1.sort (· ≤ ·)))

/-- The duals of the restricted remainders. -/
def dualRemO (i : Option (Finset Γ × Bool)) : TargetRanges (Corner.dagger (d := d) (o := o)) :=
  (U.remPairO lt sums Pc selfDual i).dual

/-- **The exact pairings of the restricted remainders with their duals.** -/
@[instance_reducible]
def pairRemO (i : Option (Finset Γ × Bool)) :
    ExactPairing (U.dualRemO lt sums Pc selfDual i) (rem (U.remObjO lt sums Pc) i) :=
  (U.remPairO lt sums Pc selfDual i).dualPair.exactPairing

end PairSetup

end SymPlGH.Decision.Spaces.Pair
