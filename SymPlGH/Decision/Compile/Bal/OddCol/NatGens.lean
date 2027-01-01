module

public import SymPlGH.Decision.Compile.Bal.OddCol.NatNames

@[expose] public section

attribute [local simp] Function.swap

/-!
# The carried generators of the natural category are the listed generators of the shape

See Section 44. The word functor of the named objects (`gΨ`: the widening,
then the realized ranges of the natural category read on codes) carries every moved map of the shape to the map of
the shape in the balanced data with outer letters (`gΨ_moved`), once the realized ranges carry every moved and widened
map of the shape to it; so the carried generators are the listed generators of the shape
(`mapGens_gΨ_listed`).

* `tm_compF`, `tm_wfPrecomp`, `tm_widenWF`, `WordFunctor.map_congr_word`: maps between named objects carried along a
  composite of word functors, along a word functor read on relabelled names and along the widening, and maps of a word
  functor at equal words.
-/

noncomputable section

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Compile.Bal.OddCol

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.CompactOpening SymPlGH.ComplexDagger
open SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Pair SymPlGH.Decision.Spaces.Words
open SymPlGH.Decision.Spaces.Graded SymPlGH.Decision.Loops.Cut SymPlGH.Decision.Compile.Bal.Graded
open SymPlGH.Evaluation.Odd.Chains SymPlGH.Evaluation.Odd.Chains.BimCat

attribute [local instance] karoubiLinear
attribute [local instance] IdempotentCompletion.monoidal
attribute [local instance] CompactOpening.karoubi_monoidal_preadditive
attribute [local instance] CompactOpening.karoubi_monoidal_linear

universe u v u' v' u₂ v₂

/-! ### Carried maps along composites and relabellings -/

section Carry

variable {K₀ : Type u} [Category.{v} K₀] [MonoidalCategory K₀] [Preadditive K₀] [Linear ℂ K₀]
  [MonoidalPreadditive K₀] [MonoidalLinear ℂ K₀] {d₀ : MonoidalDagger K₀}
  {K₁ : Type u'} [Category.{v'} K₁] [MonoidalCategory K₁] [Preadditive K₁] [Linear ℂ K₁]
  [MonoidalPreadditive K₁] [MonoidalLinear ℂ K₁] {d₁ : MonoidalDagger K₁}
  {K₂ : Type u₂} [Category.{v₂} K₂] [MonoidalCategory K₂] [Preadditive K₂] [Linear ℂ K₂]
  [MonoidalPreadditive K₂] [MonoidalLinear ℂ K₂] {d₂ : MonoidalDagger K₂}

/-- **A map carried along a composite of word functors** is carried along the first, then along the second. -/
theorem tm_compF {Nm : Type} {V₀ : Nm → K₀} {V₁ : Nm → K₁} {W₂ : Nm → K₂} (Ψ₁ : WordFunctor d₀ d₁ V₀ V₁)
    (Ψ₂ : WordFunctor d₁ d₂ V₁ W₂) {X Y : K₀} {X' Y' : K₂} (a : NPair V₀ W₂ X X') (b : NPair V₀ W₂ Y Y')
    (f : X ⟶ Y) :
    tm (Ψ₁.comp Ψ₂) a b f = tm Ψ₂ ⟨a.w, rfl, a.h'⟩ ⟨b.w, rfl, b.h'⟩ (tm Ψ₁ ⟨a.w, a.h, rfl⟩ ⟨b.w, b.h, rfl⟩ f) := by
  simp only [tm, WordFunctor.comp_map, eqToHom_refl, Category.id_comp, Category.comp_id]

/-- **A map carried along a word functor read on relabelled names** is carried along the word functor at the
relabelled names. -/
theorem tm_wfPrecomp {L L' : Type} {V : L → K₁} {V' : L' → K₁} {W' : L' → K₂} {σ : L → L'}
    (Φ : WordFunctor d₁ d₂ V' W') (hV : ∀ l, V' (σ l) = V l) {X Y : K₁} {X' Y' : K₂}
    (a : NPair V (fun l => W' (σ l)) X X') (b : NPair V (fun l => W' (σ l)) Y Y') (f : X ⟶ Y) :
    tm (wfPrecomp Φ hV) a b f = tm Φ ⟨wmap σ a.w, a.h.trans (real_wmap_of hV a.w).symm,
      a.h'.trans (real_comp_wmap a.w)⟩ ⟨wmap σ b.w, b.h.trans (real_wmap_of hV b.w).symm,
      b.h'.trans (real_comp_wmap b.w)⟩ f := by
  simp only [tm, wfPrecomp_map, wfPmap, Category.assoc, eqToHom_trans, eqToHom_trans_assoc]

/-- **The maps of a word functor at equal words.** -/
theorem WordFunctor.map_congr_word {L : Type} {V : L → K₁} {W : L → K₂} (Φ : WordFunctor d₁ d₂ V W)
    {X₁ X₂ Y₁ Y₂ : Word L} (hX : X₁ = X₂) (hY : Y₁ = Y₂) (m : real V X₁ ⟶ real V Y₁) :
    Φ.map m = eqToHom (congrArg (real W) hX) ≫ Φ.map (eqToHom (congrArg (real V) hX).symm ≫ m ≫
      eqToHom (congrArg (real V) hY)) ≫ eqToHom (congrArg (real W) hY).symm := by
  subst hX hY
  simp

end Carry

/-! ### Carried maps along the widening -/

section Widen

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}
  {e : 𝟙_ C ⟶ 𝟙_ C} [Fact (UnitProj d e)]

/-- Widening a transport along an equality gives the transport of the widened ranges. -/
theorem widenMap_eqToHom {Y Y' : TargetRanges (symDagger d e)} (h : Y = Y') :
    widenMap (eqToHom h) = eqToHom (congrArg widen h) := by
  subst h
  rfl

/-- **A map carried along the widening is the widened map** between the identified objects. -/
theorem tm_widenWF {L : Type} (V : L → TargetRanges (symDagger d e)) {X Y : TargetRanges (symDagger d e)}
    {X' Y' : TargetRanges (symDagger d (𝟙 (𝟙_ C)))} (a : NPair V (fun l => widen (V l)) X X')
    (b : NPair V (fun l => widen (V l)) Y Y') (f : X ⟶ Y) :
    tm (widenWF V) a b f = eqToHom (a.h'.trans ((real_widen V a.w).trans (congrArg widen a.h.symm))) ≫
      widenMap f ≫ eqToHom (b.h'.trans ((real_widen V b.w).trans (congrArg widen b.h.symm))).symm := by
  show eqToHom a.h' ≫ widenW V (eqToHom a.h.symm ≫ f ≫ eqToHom b.h) ≫ eqToHom b.h'.symm = _
  simp only [widenW, widenMap_comp, widenMap_eqToHom, Category.assoc, eqToHom_trans, eqToHom_trans_assoc]

end Widen

/-! ### Maps of the alphabet carried along the widening and a word functor on codes -/

section WidenCodes

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}
  {e : 𝟙_ C ⟶ 𝟙_ C} [Fact (UnitProj d e)]
  {K₂ : Type u₂} [Category.{v₂} K₂] [MonoidalCategory K₂] [Preadditive K₂] [Linear ℂ K₂]
  [MonoidalPreadditive K₂] [MonoidalLinear ℂ K₂] {d₂ : MonoidalDagger K₂}

/-- Mapping a word twice is mapping it by the composite. -/
theorem wmap_wmap {L L' L'' : Type} (f : L' → L'') (g : L → L') : ∀ X : Word L,
    wmap f (wmap g X) = wmap (fun x => f (g x)) X
  | .empty => rfl
  | .letter _ => rfl
  | .tensor X Y => by
    show Word.tensor _ _ = Word.tensor _ _
    rw [wmap_wmap f g X, wmap_wmap f g Y]

/-- **A map of the alphabet carried along the widening and a word functor read on codes** is the map of the word
functor at the codes of the letters, of the widened map, between the identified objects. -/
theorem mapA_widen_precomp {Nm : Type} (gV : Nm → TargetRanges (symDagger d e))
    {Λ : ℕ → TargetRanges (symDagger d (𝟙 (𝟙_ C)))} {W' : ℕ → K₂}
    (Φ : WordFunctor (DaggerKaroubi.monoidalDagger (symDagger d (𝟙 (𝟙_ C)))) d₂ Λ W') (code : Nm → ℕ)
    (hV₂ : ∀ l, Λ (code l) = widen (gV l)) {κ Λa : Type} {R : κ → TargetRanges (symDagger d e)}
    {D : Λa → TargetRanges (symDagger d e)} {R' : κ → K₂} {D' : Λa → K₂} (ix : Λa ⊕ κ → Nm)
    (hV : ∀ x, gV (ix x) = gl R D x) (hW : ∀ x, W' (code (ix x)) = gl R' D' x) (σ : Λa ⊕ κ → ℕ)
    (hσ : ∀ x, code (ix x) = σ x) {X Y : Word (Λa ⊕ κ)} {A B : TargetRanges (symDagger d e)}
    (r : real (gl R D) X = A) (r' : B = real (gl R D) Y) (m : A ⟶ B)
    (P₁ : real (gl R' D') X = real W' (wmap σ X)) (P₂ : real Λ (wmap σ X) = widen A)
    (P₃ : widen B = real Λ (wmap σ Y)) (P₄ : real W' (wmap σ Y) = real (gl R' D') Y) :
    mapA ((widenWF gV).comp (wfPrecomp Φ hV₂)) ix hV hW (eqToHom r ≫ m ≫ eqToHom r') =
      eqToHom P₁ ≫ Φ.map (eqToHom P₂ ≫ widenMap m ≫ eqToHom P₃) ≫ eqToHom P₄ := by
  have hw : ∀ Z : Word (Λa ⊕ κ), wmap code (wmap ix Z) = wmap σ Z := fun Z => by
    rw [wmap_wmap]
    exact congrArg (fun s => wmap s Z) (funext hσ)
  rw [← tm_word, tm_compF, tm_wfPrecomp, tm_widenWF]
  unfold tm
  rw [WordFunctor.map_congr_word Φ (hw X) (hw Y)]
  simp only [widenMap_comp, widenMap_eqToHom, Category.assoc, eqToHom_trans, eqToHom_trans_assoc]

/-- Nested conjugations by transports combine into one conjugation. -/
theorem eqToHom_conj_conj {X₁ X₂ X₃ Y₁ Y₂ Y₃ : K₂} (a : X₁ = X₂) (b : X₂ = X₃) (c : Y₃ = Y₂) (d' : Y₂ = Y₁)
    (m : X₃ ⟶ Y₃) : eqToHom a ≫ (eqToHom b ≫ m ≫ eqToHom c) ≫ eqToHom d' = eqToHom (a.trans b) ≫ m ≫
      eqToHom (c.trans d') := by
  simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc]

end WidenCodes

/-! ### The moved maps of the shape -/

section Moved

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}
  {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K}
  (Od : OddDetectorData d) (G₀ : BimFunctor d F)
  (e : 𝟙_ (NaturalComponent Od.Xs Od.gens) ⟶ 𝟙_ (NaturalComponent Od.Xs Od.gens))
  [Fact (UnitProj (tcDagger Od.Xs Od.gens) e)]
  {κ : Type} [Fintype κ] (R : κ → TargetRanges (symDagger (tcDagger Od.Xs Od.gens) e))
  (D : Bool → TargetRanges (symDagger (tcDagger Od.Xs Od.gens) e))
  (z : TargetRanges (symDagger (tcDagger Od.Xs Od.gens) e))
  (Gs : List (Σ X Y : Word (Bool ⊕ κ), real (gl R D) X ⟶ real (gl R D) Y))
  (gc : GradedChecks (d := DaggerKaroubi.monoidalDagger (symDagger (naturalDagger Od.Xs) e.hom))
    (symMoveGens e R D (listedGens Gs)))
  (inp : GradedInputs (symMoveGens e R D (listedGens Gs)) gc) [Fintype inp.ι]
  (Wc : Bool → natRanges Od) (Oc : Bool → BimCat F) (Ob' : List (natRanges Od))
  (cv : ∀ b, (natReal Od G₀).obj (Wc b) ≅ Oc b) (hcv : ∀ b, adj (cv b).hom = (cv b).inv)

/-- The relabelled names of a word of the shape are its codes. -/
theorem wmap_gcode_inl (X : Word (Bool ⊕ κ)) :
    wmap (gcode Od G₀ e R D z Gs gc inp) (wmap Sum.inl X) = wmap (lcode (bimE (tcSymReal Od G₀ e) R D z)) X := by
  induction X with
  | empty => rfl
  | letter x => rfl
  | tensor X Y hX hY =>
    show Word.tensor _ _ = Word.tensor _ _
    rw [hX, hY]

/-- **The word functor of the named objects carries the moved maps of the shape to the maps of the shape** in the
balanced data with outer letters, when the realized ranges carry every moved and widened map of the shape to it. -/
theorem gΨ_moved
    (hN : ∀ {X Y : Word (Bool ⊕ κ)} (g : real (gl R D) X ⟶ real (gl R D) Y)
      (p : real (natLetter Od G₀ e R D z Wc (gOb Od e R D Gs gc inp Ob'))
        (wmap (lcode (bimE (tcSymReal Od G₀ e) R D z)) X) = widen (symMove e (real (gl R D) X)))
      (q : real (natLetter Od G₀ e R D z Wc (gOb Od e R D Gs gc inp Ob'))
        (wmap (lcode (bimE (tcSymReal Od G₀ e) R D z)) Y) = widen (symMove e (real (gl R D) Y)))
      (h₁ : real (cLet id (gEA Od G₀ e R D z Gs gc inp Oc Ob')) (wmap (lcode (bimE (tcSymReal Od G₀ e) R D z)) X) =
        real (balW (gEA Od G₀ e R D z Gs gc inp Oc Ob') (bimE (tcSymReal Od G₀ e) R D z)) X)
      (h₂ : real (balW (gEA Od G₀ e R D z Gs gc inp Oc Ob') (bimE (tcSymReal Od G₀ e) R D z)) Y =
        real (cLet id (gEA Od G₀ e R D z Gs gc inp Oc Ob')) (wmap (lcode (bimE (tcSymReal Od G₀ e) R D z)) Y)),
      (natExtΦ Od G₀ e R D z Wc Oc (gOb Od e R D Gs gc inp Ob') cv hcv).map
          (X := wmap (lcode (bimE (tcSymReal Od G₀ e) R D z)) X)
          (Y := wmap (lcode (bimE (tcSymReal Od G₀ e) R D z)) Y)
          (eqToHom p ≫ widenMap (symMoveMap e g) ≫ eqToHom q.symm) =
        eqToHom h₁ ≫ (extΦ (tcSymReal Od G₀ e) R D z (natOuter Od G₀ Oc (gOb Od e R D Gs gc inp Ob'))).map g ≫
          eqToHom h₂)
    {X Y : Word (Bool ⊕ κ)} (g : real (gl R D) X ⟶ real (gl R D) Y) :
    mapA (gΨ Od G₀ e R D z Gs gc inp Wc Oc Ob' cv hcv) .inl (gV_inl Od e R D Gs gc inp)
        (gW_inl Od G₀ e R D z Gs gc inp Oc Ob')
        (eqToHom (real_symMove e R D X) ≫ symMoveMap e g ≫ eqToHom (real_symMove e R D Y).symm) =
      extCast (tcSymReal Od G₀ e) R D z (natOuter Od G₀ Oc (gOb Od e R D Gs gc inp Ob'))
        ((extΦ (tcSymReal Od G₀ e) R D z (natOuter Od G₀ Oc (gOb Od e R D Gs gc inp Ob'))).map g) := by
  have hp : real (natLetter Od G₀ e R D z Wc (gOb Od e R D Gs gc inp Ob'))
      (wmap (lcode (bimE (tcSymReal Od G₀ e) R D z)) X) = widen (symMove e (real (gl R D) X)) := by
    rw [← wmap_gcode_inl Od G₀ e R D z Gs gc inp X, real_wmap_of (natLetter_gcode Od G₀ e R D z Gs gc inp Wc Ob'),
      real_widen, real_wmap_of (gV_inl Od e R D Gs gc inp), real_symMove]
  have hq : real (natLetter Od G₀ e R D z Wc (gOb Od e R D Gs gc inp Ob'))
      (wmap (lcode (bimE (tcSymReal Od G₀ e) R D z)) Y) = widen (symMove e (real (gl R D) Y)) := by
    rw [← wmap_gcode_inl Od G₀ e R D z Gs gc inp Y, real_wmap_of (natLetter_gcode Od G₀ e R D z Gs gc inp Wc Ob'),
      real_widen, real_wmap_of (gV_inl Od e R D Gs gc inp), real_symMove]
  have h₁ := (real_comp_wmap (W' := cLet id (gEA Od G₀ e R D z Gs gc inp Oc Ob'))
    (σ := lcode (bimE (tcSymReal Od G₀ e) R D z)) X).symm
  have h₂ := real_comp_wmap (W' := cLet id (gEA Od G₀ e R D z Gs gc inp Oc Ob'))
    (σ := lcode (bimE (tcSymReal Od G₀ e) R D z)) Y
  refine (mapA_widen_precomp (gV Od e R D Gs gc inp)
    (natExtΦ Od G₀ e R D z Wc Oc (gOb Od e R D Gs gc inp Ob') cv hcv) (gcode Od G₀ e R D z Gs gc inp)
    (natLetter_gcode Od G₀ e R D z Gs gc inp Wc Ob') .inl (gV_inl Od e R D Gs gc inp)
    (gW_inl Od G₀ e R D z Gs gc inp Oc Ob') (lcode (bimE (tcSymReal Od G₀ e) R D z)) (fun _ => rfl)
    (real_symMove e R D X) (real_symMove e R D Y).symm (symMoveMap e g) ((real_extGl _ R D z _ X).trans h₁.symm)
    hp hq.symm (h₂.symm.trans (real_extGl _ R D z _ Y).symm)).trans ?_
  exact (congrArg (fun m => eqToHom _ ≫ m ≫ eqToHom _) (hN g hp hq h₁ h₂)).trans (eqToHom_conj_conj _ _ _ _ _)

/-- **The carried generators are the listed generators of the shape** carried into the balanced data, when the
realized ranges carry every moved and widened map of the shape to it. -/
theorem mapGens_gΨ_listed
    (hN : ∀ {X Y : Word (Bool ⊕ κ)} (g : real (gl R D) X ⟶ real (gl R D) Y)
      (p : real (natLetter Od G₀ e R D z Wc (gOb Od e R D Gs gc inp Ob'))
        (wmap (lcode (bimE (tcSymReal Od G₀ e) R D z)) X) = widen (symMove e (real (gl R D) X)))
      (q : real (natLetter Od G₀ e R D z Wc (gOb Od e R D Gs gc inp Ob'))
        (wmap (lcode (bimE (tcSymReal Od G₀ e) R D z)) Y) = widen (symMove e (real (gl R D) Y)))
      (h₁ : real (cLet id (gEA Od G₀ e R D z Gs gc inp Oc Ob')) (wmap (lcode (bimE (tcSymReal Od G₀ e) R D z)) X) =
        real (balW (gEA Od G₀ e R D z Gs gc inp Oc Ob') (bimE (tcSymReal Od G₀ e) R D z)) X)
      (h₂ : real (balW (gEA Od G₀ e R D z Gs gc inp Oc Ob') (bimE (tcSymReal Od G₀ e) R D z)) Y =
        real (cLet id (gEA Od G₀ e R D z Gs gc inp Oc Ob')) (wmap (lcode (bimE (tcSymReal Od G₀ e) R D z)) Y)),
      (natExtΦ Od G₀ e R D z Wc Oc (gOb Od e R D Gs gc inp Ob') cv hcv).map
          (X := wmap (lcode (bimE (tcSymReal Od G₀ e) R D z)) X)
          (Y := wmap (lcode (bimE (tcSymReal Od G₀ e) R D z)) Y)
          (eqToHom p ≫ widenMap (symMoveMap e g) ≫ eqToHom q.symm) =
        eqToHom h₁ ≫ (extΦ (tcSymReal Od G₀ e) R D z (natOuter Od G₀ Oc (gOb Od e R D Gs gc inp Ob'))).map g ≫
          eqToHom h₂) :
    mapGens (gΨ Od G₀ e R D z Gs gc inp Wc Oc Ob' cv hcv) .inl (gV_inl Od e R D Gs gc inp)
        (gW_inl Od G₀ e R D z Gs gc inp Oc Ob') (symMoveGens e R D (listedGens Gs)) =
      listedGens (extGens (tcSymReal Od G₀ e) R D z (natOuter Od G₀ Oc (gOb Od e R D Gs gc inp Ob')) Gs) :=
  mapGens_symMove_listed Od G₀ e R D z Gs gc inp Wc Oc Ob' cv hcv
    fun g => gΨ_moved Od G₀ e R D z Gs gc inp Wc Oc Ob' cv hcv hN g

end Moved

end SymPlGH.Decision.Compile.Bal.OddCol
