module

public import SymPlGH.Decision.Compile.Bal.Univ.SrcSym
public import SymPlGH.Decision.Compile.Bal.Univ.SymComplete
public import SymPlGH.Decision.Compile.Bal.BalShapeData
public import SymPlGH.Decision.Bounded.SkelBound

@[expose] public section

attribute [local simp] Function.swap

/-!
# Sharp data read in the balanced word category pass the checks of the symmetry

Lemmas 43.1 and 43.6, completeness direction. In the balanced word
category of sharp data (`balM`), the value of a diagram expression is the image along the reading
`balΨ` of its value in the source category with central letters (`tv_balM`): the listed symmetric
generators are the images of the sharp symmetric generators and the swaps the images of the
half-braidings. With the conjugate cups listed first and exchanged by the half-braiding, both sides of
every identity of the symmetry have the same value in the source (`srcEq_symPairs`), hence in the
model, and the shape of the data passes the checks of the symmetry (`balShape_symChecks`).
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Compile.Bal

open CategoryTheory MonoidalCategory SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Words
open SymPlGH.Decision.Spaces.Sharp SymPlGH.Decision.Spaces.Pair SymPlGH.Decision.Run
open SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Compile Univ

universe u v

/-- Reading the numbering of a list at `i` gives entry `i` with number `n + i`. -/
theorem getElem?_numFrom {α : Type} : ∀ (n : ℕ) (l : List α) (i : ℕ),
    (numFrom n l)[i]? = l[i]?.map fun a => (a, n + i)
  | _, [], _ => rfl
  | n, a :: l, 0 => by simp [numFrom]
  | n, a :: l, i + 1 => by
    rw [numFrom, List.getElem?_cons_succ, getElem?_numFrom (n + 1) l i, List.getElem?_cons_succ]
    congr 1
    funext x
    rw [Nat.add_assoc, Nat.add_comm 1 i]

/-- Numbering keeps the length of a list. -/
alias length_numFrom := SymPlGH.Decision.Bounded.numFrom_length

/-- The source word of the letter numbers of a word in `Bool`. -/
theorem wSrc_toNat : ∀ X : Word Bool, wSrc (wmap Bool.toNat X) = X
  | .empty => rfl
  | .letter b => by cases b <;> rfl
  | .tensor X Y => by
    show Word.tensor (wSrc (wmap Bool.toNat X)) (wSrc (wmap Bool.toNat Y)) = _
    rw [wSrc_toNat X, wSrc_toNat Y]

section Relabel

universe u' v'

variable {K₁ : Type u} [Category.{v} K₁] [MonoidalCategory K₁] [Preadditive K₁] [Linear ℂ K₁]
  [MonoidalPreadditive K₁] [MonoidalLinear ℂ K₁]
variable {K₂ : Type u'} [Category.{v'} K₂] [MonoidalCategory K₂] [Preadditive K₂] [Linear ℂ K₂]
  [MonoidalPreadditive K₂] [MonoidalLinear ℂ K₂]
variable {d₁ : SymPlGH.MonoidalDagger K₁} {d₂ : SymPlGH.MonoidalDagger K₂}
variable {κ₁ κ₂ Λ₂ : Type} {eΛ : Bool ≃ Λ₂} {eκ : κ₁ ≃ κ₂}
variable {R₁ : κ₁ → K₁} {D₁ : Bool → K₁} {R₂ : κ₂ → K₂} {D₂ : Λ₂ → K₂}
variable (Φ₁ : RelabelFunctor d₁ d₂ (gl R₁ D₁) (gl R₂ D₂) (Sum.map eΛ eκ))

/-- The image of an inverse is the inverse of the image. -/
theorem symR_inv {X Y : Word Bool} {f : real D₁ X ⟶ real D₁ Y} {g : real D₁ Y ⟶ real D₁ X}
    (h : g ≫ f = 𝟙 _) {g' : real D₂ (wmap eΛ Y) ⟶ real D₂ (wmap eΛ X)}
    (h' : Φ₁.symR (U := X) (V := Y) rfl rfl f ≫ g' = 𝟙 _) :
    Φ₁.symR (U := Y) (V := X) rfl rfl g = g' := by
  calc Φ₁.symR (U := Y) (V := X) rfl rfl g
      = Φ₁.symR (U := Y) (V := X) rfl rfl g ≫ (Φ₁.symR (U := X) (V := Y) rfl rfl f ≫ g') := by
        rw [h', Category.comp_id]
    _ = Φ₁.symR (U := Y) (V := Y) rfl rfl (g ≫ f) ≫ g' := by
        rw [RelabelFunctor.symR_comp, Category.assoc]
    _ = g' := by rw [h, RelabelFunctor.symR_id, Category.id_comp]

end Relabel

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]
variable {κ : Type} {R : κ → C} {D : Bool → C} {d : MonoidalDagger C}

variable (dims : List ℕ) (e : κ ≃ Fin (dims.length - 2))
  {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K} (A₀ : ℕ → BimCat F)
  (hcard : ∀ g, Fintype.card (A₀ g).bim.ι = dims.getD g 0)
  (Φ : WordFunctor d (BalObj.monoidalDagger A₀) (gl R D) (balW A₀ e))
  (Z : CentralLetters D d) (bs : RemainderMaps κ Bool R D) (hbs : ∀ i j, Finite (bs.idx i j))
  (E : Decompositions κ Bool R D) (sg : List (Σ U V : Word Bool, real D U ⟶ real D V))
  (consts G : List (Σ X Y : Word (Bool ⊕ κ), real (gl R D) X ⟶ real (gl R D) Y))
  (lit : ℕ → Option (List (List NumC))) (extra : List (List MTok × List MTok))

local notation "SK" => balSkel dims e A₀ hcard Φ Z bs hbs E sg consts G lit extra
local notation "BD" => balData A₀ dims hcard
local notation "M" => balM dims e A₀ hcard Φ Z bs hbs E sg consts G lit extra
local notation "Ψ" => balΨ dims e A₀ Φ

/-! ### The symmetric generators of the shape -/

/-- The symmetric slot `k` of the skeleton holds the encoded words and slot of generator `k`. -/
theorem sy_getElem? {k : ℕ} (hk : k < sg.length) :
    (SK).sy[k]? = some (encW (wmap Bool.toNat sg[k].1), encW (wmap Bool.toNat sg[k].2.1),
      slotOf dims hcard ((Ψ).symR (U := sg[k].1) (V := sg[k].2.1) rfl rfl sg[k].2.2)) := by
  simp only [balSkel, List.getElem?_map, List.getElem?_eq_getElem hk, Option.map_some]

/-- There is one symmetric slot per symmetric generator. -/
theorem sy_length : (SK).sy.length = sg.length := by
  simp only [balSkel, List.length_map]

/-- The skeleton shape has one symmetric generator per listed generator. -/
theorem symGens_length : (SK).shape.symGens.length = sg.length := by
  rw [← sy_length dims e A₀ hcard Φ Z bs hbs E sg consts G lit extra]
  simp only [Skel.shape, Shape.symGens, List.length_map, length_numFrom]

/-- The symmetric generators of the skeleton shape are the listed ones and the four swaps. -/
theorem allSym_length : (SK).shape.allSym.length = sg.length + 4 := by
  rw [Shape.allSym, List.length_append, symGens_length]
  rfl

/-- The first symmetric generators of the skeleton shape are the listed generators. -/
theorem allSym_getD_sy {k : ℕ} (hk : k < sg.length) :
    (SK).shape.allSym.getD k ([], [], 0) = (encW (wmap Bool.toNat sg[k].1),
      encW (wmap Bool.toNat sg[k].2.1), (SK).o₅ + k) := by
  have hk' : k < (SK).shape.symGens.length := by rw [symGens_length]; exact hk
  rw [Shape.allSym, List.getD_append _ _ _ _ hk', List.getD_eq_getElem?_getD]
  have h : (SK).shape.symGens[k]? = ((SK).sy[k]?).map fun g => (g.1, g.2.1, (SK).o₅ + k) := by
    simp only [Skel.shape, Shape.symGens, List.getElem?_map, getElem?_numFrom, Option.map_map]
    rfl
  rw [h, sy_getElem? dims e A₀ hcard Φ Z bs hbs E sg consts G lit extra hk]
  rfl

/-- The last four symmetric generators of the skeleton shape are the swaps. -/
theorem allSym_getD_swap (a b : Bool) :
    (SK).shape.allSym.getD (sg.length + 2 * a.toNat + b.toNat) ([], [], 0) =
      (encW (.tensor (.letter a.toNat) (.letter b.toNat)), encW (.tensor (.letter b.toNat) (.letter a.toNat)),
        (SK).shape.swapIdx a.toNat b.toNat) := by
  have h : sg.length + 2 * a.toNat + b.toNat = (SK).shape.symGens.length + (2 * a.toNat + b.toNat) := by
    rw [symGens_length]; omega
  rw [Shape.allSym, h, List.getD_append_right _ _ _ _ (by omega), Nat.add_sub_cancel_left]
  cases a <;> cases b <;> rfl

/-! ### Values in the model -/

/-- The symmetric word of a word in letter numbers. -/
theorem wS_balShape : ∀ W : Word ℕ, (SK).shape.wS W = wmap boolFin (wSrc W)
  | .empty => rfl
  | .letter c => by
    rcases c with _ | _ | c
    · rfl
    · rfl
    · show ((SK).shape.decS (c + 2)).elim .empty .letter = Word.empty
      rw [Shape.decS, dite_of_not (show ¬ (c + 2 < (SK).shape.nsym) by show ¬ (c + 2 < 2); omega)]
      rfl
  | .tensor V W => by
    show Word.tensor ((SK).shape.wS V) ((SK).shape.wS W) = _
    rw [wS_balShape V, wS_balShape W]
    rfl

/-- The image of a source value in the model. -/
def srcImg (r : Σ U V : Word Bool, real D U ⟶ real D V) :
    Σ U V : Word (SK).shape.Sym, real (M).D U ⟶ real (M).D V :=
  ⟨wmap boolFin r.1, wmap boolFin r.2.1, (Ψ).symR (U := r.1) (V := r.2.1) rfl rfl r.2.2⟩

/-- Two maps with equal words and equal readings are equal as signed maps. -/
theorem sig_of_read {X₁ Y₁ X₂ Y₂ : Word (SK).shape.Sym} (φ : real (M).D X₁ ⟶ real (M).D Y₁)
    (ψ : real (M).D X₂ ⟶ real (M).D Y₂) (hX : X₁ = X₂) (hY : Y₁ = Y₂) (h : (M).r.read φ = (M).r.read ψ) :
    (⟨X₁, Y₁, φ⟩ : Σ U V : Word (SK).shape.Sym, real (M).D U ⟶ real (M).D V) = ⟨X₂, Y₂, ψ⟩ := by
  subst hX hY
  rw [(M).r.read_injective h]

/-- The reading of the base map of a generator is its stored matrix. -/
theorem read_base_gen {k : ℕ} (hk : k < (SK).shape.allSym.length) :
    (M).r.read ((M).base ((SK).shape.gen k)) = (SK).shape.mat (SK).mats ((SK).shape.gen k).2.2 :=
  (M).read_ofR ((bal_slots dims e A₀ hcard Φ Z bs hbs E sg consts G lit extra).symGen _
    (Shape.gen_mem _ hk)).2.2

/-- The value of a listed generator term is the source image of that generator. -/
theorem tv_gen_sy {k : ℕ} (hk : k < sg.length) :
    (M).tv (.gen k) = some (srcImg dims e A₀ hcard Φ Z bs hbs E sg consts G lit extra sg[k]) := by
  have hk' : k < (SK).shape.allSym.length := by
    rw [allSym_length dims e A₀ hcard Φ Z bs hbs E sg consts G lit extra]; omega
  have hg := allSym_getD_sy dims e A₀ hcard Φ Z bs hbs E sg consts G lit extra hk
  rw [Model.tv, ite_of hk']
  congr 1
  apply sig_of_read
  · rw [Shape.gen, hg, canonS_toNat]; rfl
  · rw [Shape.gen, hg, canonS_toNat]; rfl
  · rw [read_base_gen dims e A₀ hcard Φ Z bs hbs E sg consts G lit extra hk', Shape.gen, hg]
    exact mat_of_slot dims e A₀ hcard Φ Z bs hbs E sg consts G lit extra _
      (Skel.slots_sy (sy_getElem? dims e A₀ hcard Φ Z bs hbs E sg consts G lit extra hk))

/-- The value of a swap generator term is the source image of the swap. -/
theorem tv_gen_swap (a b : Bool) :
    (M).tv (.gen (sg.length + 2 * a.toNat + b.toNat)) = some (srcImg dims e A₀ hcard Φ Z bs hbs E sg consts G lit
      extra ⟨.tensor (.letter a) (.letter b), .tensor (.letter b) (.letter a), Z.hb a (D b)⟩) := by
  have hk' : sg.length + 2 * a.toNat + b.toNat < (SK).shape.allSym.length := by
    rw [allSym_length dims e A₀ hcard Φ Z bs hbs E sg consts G lit extra]
    have := Bool.toNat_lt a; have := Bool.toNat_lt b; omega
  have hg := allSym_getD_swap dims e A₀ hcard Φ Z bs hbs E sg consts G lit extra a b
  rw [Model.tv, ite_of hk']
  congr 1
  apply sig_of_read
  · rw [Shape.gen, hg]
    exact canonS_toNat dims e A₀ hcard Φ Z bs hbs E sg consts G lit extra (.tensor (.letter a) (.letter b))
  · rw [Shape.gen, hg]
    exact canonS_toNat dims e A₀ hcard Φ Z bs hbs E sg consts G lit extra (.tensor (.letter b) (.letter a))
  · rw [read_base_gen dims e A₀ hcard Φ Z bs hbs E sg consts G lit extra hk', Shape.gen, hg]
    refine (mat_of_slot dims e A₀ hcard Φ Z bs hbs E sg consts G lit extra _
      (slot_swap dims e A₀ hcard Φ Z bs hbs E sg consts G lit extra (boolFin a) (boolFin b))).trans ?_
    have h1 := LetterPassages.swap_mapR (Ψ) (centralPassages R Z) a b
    have h2 : (Ψ).symR (U := .tensor (.letter a) (.letter b)) (V := .tensor (.letter b) (.letter a)) rfl rfl
        (Z.hb a (D b)) = (Ψ).map (X := .tensor (.letter (.inl a)) (.letter (.inl b)))
          (Y := .tensor (.letter (.inl b)) (.letter (.inl a))) (Z.hb a (D b)) := (Ψ).on_rfl _
    exact congrArg (BD).flatCat.read (h1.trans h2.symm)

/-- **The values in the model are the images of the source values.** -/
theorem tv_balM : ∀ u : UTm,
    (M).tv u = (valC D d Z sg u).map (srcImg dims e A₀ hcard Φ Z bs hbs E sg consts G lit extra)
  | .id W => by
    have hw : (SK).shape.wS = fun W => wmap boolFin (wSrc W) :=
      funext (wS_balShape dims e A₀ hcard Φ Z bs hbs E sg consts G lit extra)
    rw [Model.tv, valC, Option.map_some, hw]
    simp only [srcImg]
    rw [RelabelFunctor.symR_id]
    rfl
  | .comp f g => by
    have ihf := tv_balM f
    have ihg := tv_balM g
    rw [Model.tv, valC, ihf, ihg]
    cases valC D d Z sg f with
    | none => rfl
    | some r =>
      obtain ⟨U, V, φ⟩ := r
      cases valC D d Z sg g with
      | none => rfl
      | some r' =>
        obtain ⟨V', W, ψ⟩ := r'
        dsimp only [Option.map_some, srcImg]
        split_ifs with h1 h2 h2
        · subst h2
          simp only [eqToHom_refl, Category.id_comp, Option.map_some, srcImg, RelabelFunctor.symR_comp]
          erw [Category.id_comp]
          rfl
        · exact absurd (wmap_injective boolFin.injective h1) h2
        · exact absurd (congrArg (wmap boolFin) h2) h1
        · rfl
  | .tensor f g => by
    have ihf := tv_balM f
    have ihg := tv_balM g
    rw [Model.tv, valC, ihf, ihg]
    cases valC D d Z sg f with
    | none => rfl
    | some r =>
      obtain ⟨U, V, φ⟩ := r
      cases valC D d Z sg g with
      | none => rfl
      | some r' =>
        obtain ⟨U', V', ψ⟩ := r'
        dsimp only [Option.map_some, srcImg]
        rw [RelabelFunctor.symR_tensor]
        rfl
  | .adj f => by
    have ihf := tv_balM f
    rw [Model.tv, valC, ihf]
    cases valC D d Z sg f with
    | none => rfl
    | some r =>
      obtain ⟨U, V, φ⟩ := r
      dsimp only [Option.map_some, srcImg]
      rw [RelabelFunctor.symR_adjoint]
      rfl
  | .assoc U V W => by
    have hw : (SK).shape.wS = fun W => wmap boolFin (wSrc W) :=
      funext (wS_balShape dims e A₀ hcard Φ Z bs hbs E sg consts G lit extra)
    rw [Model.tv, valC, Option.map_some, hw]
    simp only [srcImg]
    rw [RelabelFunctor.symR_assoc]
    rfl
  | .assocI U V W => by
    have hw : (SK).shape.wS = fun W => wmap boolFin (wSrc W) :=
      funext (wS_balShape dims e A₀ hcard Φ Z bs hbs E sg consts G lit extra)
    rw [Model.tv, valC, Option.map_some, hw]
    simp only [srcImg]
    rw [symR_inv (Ψ) (Iso.inv_hom_id _) (by rw [RelabelFunctor.symR_assoc]; exact Iso.hom_inv_id _)]
    rfl
  | .lu U => by
    have hw : (SK).shape.wS = fun W => wmap boolFin (wSrc W) :=
      funext (wS_balShape dims e A₀ hcard Φ Z bs hbs E sg consts G lit extra)
    rw [Model.tv, valC, Option.map_some, hw]
    simp only [srcImg]
    rw [RelabelFunctor.symR_leftUnitor]
    rfl
  | .luI U => by
    have hw : (SK).shape.wS = fun W => wmap boolFin (wSrc W) :=
      funext (wS_balShape dims e A₀ hcard Φ Z bs hbs E sg consts G lit extra)
    rw [Model.tv, valC, Option.map_some, hw]
    simp only [srcImg]
    rw [symR_inv (Ψ) (Iso.inv_hom_id _) (by rw [RelabelFunctor.symR_leftUnitor]; exact Iso.hom_inv_id _)]
    rfl
  | .ru U => by
    have hw : (SK).shape.wS = fun W => wmap boolFin (wSrc W) :=
      funext (wS_balShape dims e A₀ hcard Φ Z bs hbs E sg consts G lit extra)
    rw [Model.tv, valC, Option.map_some, hw]
    simp only [srcImg]
    rw [RelabelFunctor.symR_rightUnitor]
    rfl
  | .ruI U => by
    have hw : (SK).shape.wS = fun W => wmap boolFin (wSrc W) :=
      funext (wS_balShape dims e A₀ hcard Φ Z bs hbs E sg consts G lit extra)
    rw [Model.tv, valC, Option.map_some, hw]
    simp only [srcImg]
    rw [symR_inv (Ψ) (Iso.inv_hom_id _) (by rw [RelabelFunctor.symR_rightUnitor]; exact Iso.hom_inv_id _)]
    rfl
  | .gen k => by
    by_cases hk : k < sg.length
    · rw [tv_gen_sy dims e A₀ hcard Φ Z bs hbs E sg consts G lit extra hk, valC, genC, dite_of hk,
        Option.map_some]
    · by_cases hk2 : k < sg.length + 4
      · have key : ∀ a b : Bool, (M).tv (.gen (sg.length + 2 * a.toNat + b.toNat)) =
            (valC D d Z sg (.gen (sg.length + 2 * a.toNat + b.toNat))).map
              (srcImg dims e A₀ hcard Φ Z bs hbs E sg consts G lit extra) := fun a b => by
          rw [tv_gen_swap dims e A₀ hcard Φ Z bs hbs E sg consts G lit extra, valC_swap, Option.map_some]
        obtain ⟨j, rfl⟩ : ∃ j, k = sg.length + j := ⟨k - sg.length, by omega⟩
        have hj : j < 4 := by omega
        interval_cases j
        · exact key false false
        · exact key false true
        · exact key true false
        · exact key true true
      · rw [Model.tv, ite_of_not (by rw [allSym_length dims e A₀ hcard Φ Z bs hbs E sg consts G lit extra]; omega),
          valC, genC, dite_of_not hk, ite_of_not hk2]
        rfl

/-! ### The checks of the symmetry -/

/-- The source value of every symmetric generator of the shape is a map between its source words. -/
theorem valC_allSym {k : ℕ} (hk : k < (SK).shape.allSym.length) :
    ∃ φ, valC D d Z sg (.gen k) = some ⟨wSrc (decW ((SK).shape.allSym.getD k ([], [], 0)).1),
      wSrc (decW ((SK).shape.allSym.getD k ([], [], 0)).2.1), φ⟩ := by
  rw [allSym_length dims e A₀ hcard Φ Z bs hbs E sg consts G lit extra] at hk
  by_cases hk1 : k < sg.length
  · rw [allSym_getD_sy dims e A₀ hcard Φ Z bs hbs E sg consts G lit extra hk1, decW_encW, decW_encW,
      wSrc_toNat, wSrc_toNat]
    exact ⟨sg[k].2.2, by rw [valC, genC, dite_of hk1]⟩
  · have key : ∀ a b : Bool, ∃ φ, valC D d Z sg (.gen (sg.length + 2 * a.toNat + b.toNat)) =
        some ⟨wSrc (decW ((SK).shape.allSym.getD (sg.length + 2 * a.toNat + b.toNat) ([], [], 0)).1),
          wSrc (decW ((SK).shape.allSym.getD (sg.length + 2 * a.toNat + b.toNat) ([], [], 0)).2.1), φ⟩ := by
      intro a b
      rw [allSym_getD_swap dims e A₀ hcard Φ Z bs hbs E sg consts G lit extra, decW_encW, decW_encW]
      cases a <;> cases b <;> exact ⟨_, valC_swap _ _⟩
    obtain ⟨j, rfl⟩ : ∃ j, k = sg.length + j := ⟨k - sg.length, by omega⟩
    have hj : j < 4 := by omega
    interval_cases j
    · exact key false false
    · exact key false true
    · exact key true false
    · exact key true true

variable {r : 𝟙_ C ⟶ D false ⊗ D true} {s' : 𝟙_ C ⟶ D true ⊗ D false}

/-- **Sharp data with conjugate cups listed first pass the checks of the symmetry**
(Lemmas 43.1 and 43.6): when the first
two sharp symmetric generators are conjugate cups
`r : 1 → D̄ D`, `s' : 1 → D D̄` exchanged by the half-braiding and the letters `D̄`, `D` have the same
size, the shape of the data, with any query list, is a symmetric shape and its flat matrices pass the
checks of the symmetry. -/
theorem balShape_symChecks (hr : sg[0]? = some ⟨.empty, .tensor (.letter false) (.letter true), r⟩)
    (hs : sg[1]? = some ⟨.empty, .tensor (.letter true) (.letter false), s'⟩)
    (hc : Fibres.ConjugateCups (T := C) d D r s') (hx : s' ≫ Z.hb true (D false) = r)
    (hdim : dims.getD 0 0 = dims.getD 1 0) (qs : List (List ℕ × List ℕ × List (List ℕ))) :
    ((SK).shape.withQueries qs).SymShapeOK ∧ ((SK).shape.withQueries qs).SymChecks (SK).mats := by
  obtain ⟨h0, e0⟩ := List.getElem?_eq_some_iff.1 hr
  obtain ⟨h1, e1⟩ := List.getElem?_eq_some_iff.1 hs
  have hok : ((SK).shape.withQueries qs).SymShapeOK := by
    refine ⟨rfl, ?_, hdim, ?_, ?_⟩
    · show 2 ≤ (SK).shape.symGens.length
      rw [symGens_length]; omega
    · show wB (decW ((SK).shape.allSym.getD 0 ([], [], 0)).1) = _ ∧
        wB (decW ((SK).shape.allSym.getD 0 ([], [], 0)).2.1) = _
      rw [allSym_getD_sy dims e A₀ hcard Φ Z bs hbs E sg consts G lit extra h0, e0, decW_encW, decW_encW]
      exact ⟨rfl, rfl⟩
    · show wB (decW ((SK).shape.allSym.getD 1 ([], [], 0)).1) = _ ∧
        wB (decW ((SK).shape.allSym.getD 1 ([], [], 0)).2.1) = _
      rw [allSym_getD_sy dims e A₀ hcard Φ Z bs hbs E sg consts G lit extra h1, e1, decW_encW, decW_encW]
      exact ⟨rfl, rfl⟩
  refine ⟨hok, Shape.symChecks_of_model ((M).withQ qs)
    ((bal_slots dims e A₀ hcard Φ Z bs hbs E sg consts G lit extra).withQ qs) hok fun q hq => ?_⟩
  have hq' : q ∈ symPairsOf sg.length (SK).shape.allSym := by
    rw [← symGens_length dims e A₀ hcard Φ Z bs hbs E sg consts G lit extra]
    exact hq
  obtain ⟨⟨U, V, φ⟩, hq1, hq2⟩ := srcEq_symPairs hr hs hc hx (SK).shape.allSym
    (fun k hk => valC_allSym dims e A₀ hcard Φ Z bs hbs E sg consts G lit extra hk) q hq'
  have htv : ∀ t : List ℕ, (decT t).bind ((M).withQ qs).tv = ((decT t).bind (valC D d Z sg)).map
      (srcImg dims e A₀ hcard Φ Z bs hbs E sg consts G lit extra) := by
    intro t
    rcases decT t with _ | u
    · rfl
    · rw [Option.bind_some, Option.bind_some, Model.tv_withQ, tv_balM]
  refine ⟨wmap boolFin U, wmap boolFin V, (Ψ).symR (U := U) (V := V) rfl rfl φ, ?_, ?_⟩
  · rw [htv, hq1]; rfl
  · rw [htv, hq2]; rfl

end SymPlGH.Decision.Compile.Bal
