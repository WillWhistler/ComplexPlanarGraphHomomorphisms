module

public import SymPlGH.Decision.Compile.Bal.OddCol.FlatCup
public import SymPlGH.Decision.Spaces.Pair.BimFunctorComp

/-!
# The join of two flat columns

Section 43 (`a ⋆ b` is the image under the balanced tensorator, and maps on `L_g, L_h` are joined by
their balanced tensor product), the join row of the column form (`joinLhsC`). The flat column of the join of two
vectors of realized carrier words, carried into the realized concatenated word by the tensorator and the comparison of
the words, is the value of the join row of the column form at the flat columns of the vectors (`flat_join`): their
balanced product, through the left unitor when the first word is empty and the right unitor when the second is.

The identifications `tau` of the carrier words are compatible with the comparisons of the words: on two nonempty
words the product of the identifications followed by the re-bracketing `chi` of the balanced word category is the
realized comparison followed by the identification of the concatenated word (`coh_cons`), and the re-bracketing is
read as the projection of the letter list (`read_chi`).
-/

@[expose] public section

noncomputable section

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Compile.Bal.OddCol

open CategoryTheory MonoidalCategory Matrix
open SymPlGH.Decision.Compile SymPlGH.Decision.Compile.Bal SymPlGH.Decision.Diagram SymPlGH.Decision.Spaces
open SymPlGH.Decision.Spaces.Pair SymPlGH.Evaluation.Odd.Chains SymPlGH.Evaluation.Odd.Chains.BimCat
open SymPlGH.Evaluation.Odd.Structure SymPlGH.Decision.Compile.Bal.OddPal

universe u v

/-! ### The comparison with the empty word on the right -/

section Words

variable {Cw : Type u} [Category.{v} Cw] [MonoidalCategory Cw] [Preadditive Cw] [Linear ℂ Cw]
  [MonoidalPreadditive Cw] [MonoidalLinear ℂ Cw] {dw : MonoidalDagger Cw} {act : ActualClass dw}
  (D : ChainData dw act)

/-- **The comparison of a word with the empty word on its right is the right unitor.** -/
theorem appendInv_nil : ∀ T : List Bool,
    D.appendInv T [] ≫ eqToHom (congrArg D.wordObj (List.append_nil T)) = (ρ_ (D.wordObj T)).hom
  | [] => by
    show (λ_ (𝟙_ Cw)).hom ≫ eqToHom (rfl : 𝟙_ Cw = 𝟙_ Cw) = (ρ_ (𝟙_ Cw)).hom
    rw [eqToHom_refl, Category.comp_id, unitors_equal]
  | b :: T => by
    have e : eqToHom (congrArg D.wordObj (List.append_nil (b :: T))) =
        D.letter b ◁ eqToHom (congrArg D.wordObj (List.append_nil T)) :=
      (MonoidalCategory.whiskerLeft_eqToHom (D.letter b) (congrArg D.wordObj (List.append_nil T))).symm
    rw [e]
    show ((α_ (D.letter b) (D.wordObj T) (D.wordObj [])).hom ≫ (D.letter b ◁ D.appendInv T [])) ≫
      (D.letter b ◁ eqToHom (congrArg D.wordObj (List.append_nil T))) = (ρ_ (D.letter b ⊗ D.wordObj T)).hom
    rw [Category.assoc, ← MonoidalCategory.whiskerLeft_comp, appendInv_nil T]
    exact (MonoidalCategory.rightUnitor_tensor_hom _ _).symm

end Words

section Real

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}
  {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K}

/-- The bimodule functor sends an identification between equal objects to the identification
    between their images. -/
theorem bimMap_eqToHom (G : BimFunctor d F) {X Y : C} (h : X = Y) :
    G.map (eqToHom h) = eqToHom (congrArg G.obj h) := by
  subst h
  rw [eqToHom_refl, G.map_id, eqToHom_refl]

end Real

/-! ### Re-bracketing in the balanced word category -/

section Chi

variable {Db : BalData} {Cw : Type u} [Category.{v} Cw] [MonoidalCategory Cw] [Preadditive Cw] [Linear ℂ Cw]
  [MonoidalPreadditive Cw] [MonoidalLinear ℂ Cw] {dw : MonoidalDagger Cw} {act : ActualClass dw}
  {D : ChainData dw act} {Gw : BimFunctor dw Db.F} (L : CarrierLetters Db D Gw)

/-- Whiskering on the left a map read as a flat projection gives a map read as the flat projection
    of the joined letter list. -/
theorem read_whiskerLeft_fP {X Y Z : BalObj Db.A} (g : Y ⟶ Z) (hYZ : Db.flatCat.ol Y = Db.flatCat.ol Z)
    (hg : Db.flatCat.read g = Db.flatCat.fP (Db.flatCat.ol Y)) :
    Db.flatCat.read (X ◁ g) = Db.flatCat.fP (Db.flatCat.ol X ++ Db.flatCat.ol Z) := by
  rw [Db.flatCat.read_whiskerLeft, hg, ← hYZ, ← Db.flatCat.read_id X, ← Db.flatCat.read_id Y,
    ← Db.flatCat.read_tensor, id_tensorHom_id, Db.flatCat.read_id]
  rfl

/-- If two composable maps between objects with the same letter list both read as the balancing
    projection, so does their composite. -/
theorem read_comp_fP {X Y Z : BalObj Db.A} (f : X ⟶ Y) (g : Y ⟶ Z) (hXY : Db.flatCat.ol X = Db.flatCat.ol Y)
    (hYZ : Db.flatCat.ol Y = Db.flatCat.ol Z) (hf : Db.flatCat.read f = Db.flatCat.fP (Db.flatCat.ol X))
    (hg : Db.flatCat.read g = Db.flatCat.fP (Db.flatCat.ol Y)) :
    Db.flatCat.read (f ≫ g) = Db.flatCat.fP (Db.flatCat.ol X) := by
  rw [Db.flatCat.read_comp, hf, hg, ← hYZ, ← hXY, ← Db.flatCat.read_id X, ← Db.flatCat.read_comp, Category.comp_id]

namespace CarrierLetters

/-- **The flat column is invariant under identifications of carrier words.** -/
theorem flat_eqToHom {T₁ T₂ : List Bool} (h : T₁ = T₂) (w : (Gw.obj (D.wordObj T₁)).bim.ι → ℂ) :
    L.flat T₂ (mat (eqToHom (congrArg (fun T => Gw.obj (D.wordObj T)) h)) *ᵥ w) = L.flat T₁ w := by
  subst h
  rw [eqToHom_refl, mat_id, Matrix.one_mulVec]

/-- **The re-bracketing of two nonempty carrier words** in the balanced word category: from the product of the
right-nested words to the right-nested word of the concatenation. -/
def chi : ∀ (b : Bool) (T : List Bool) (b' : Bool) (T' : List Bool),
    (L.bw (b :: T) ⊗ L.bw (b' :: T')) ≅ L.bw (b :: (T ++ b' :: T'))
  | _, [], _, _ => Iso.refl _
  | b, b₁ :: T, b', T' => α_ (⟨.letter (L.gC b)⟩ : BalObj Db.A) (L.bw (b₁ :: T)) (L.bw (b' :: T')) ≪≫
      whiskerLeftIso (⟨.letter (L.gC b)⟩ : BalObj Db.A) (chi b₁ T b' T')

/-- The re-bracketing as a map of bimodules. -/
def chiH (b : Bool) (T : List Bool) (b' : Bool) (T' : List Bool) :
    (L.bw (b :: T)).bo ⊗ (L.bw (b' :: T')).bo ⟶ (L.bw (b :: (T ++ b' :: T'))).bo :=
  BalObj.hom (L.chi b T b' T').hom

/-- The code list of a concatenation of Boolean words is the concatenation of the code lists. -/
theorem codes_append (T T' : List Bool) : L.codes (T ++ T') = L.codes T ++ L.codes T' := List.map_append

/-- The code list of a nonempty Boolean word is nonempty. -/
theorem codes_cons_ne (b : Bool) (T : List Bool) : L.codes (b :: T) ≠ [] := by simp [codes]

/-- The letter list of the balanced word of a nonempty sign list is its code list. -/
theorem ol_bw_cons (b : Bool) (T : List Bool) : Db.flatCat.ol (L.bw (b :: T)) = L.codes (b :: T) := by
  rw [L.ol_bw, olc, ite_eq_right (L.codes_cons_ne b T)]

/-- **The re-bracketing is read as the projection of the letter list.** -/
theorem read_chi : ∀ (b : Bool) (T : List Bool) (b' : Bool) (T' : List Bool),
    Db.flatCat.read (L.chi b T b' T').hom = Db.flatCat.fP (L.codes (b :: T) ++ L.codes (b' :: T'))
  | b, [], b', T' => by
    show Db.flatCat.read (𝟙 _) = _
    rw [Db.flatCat.read_id, Db.flatCat.ol_tensor, L.ol_bw_cons, L.ol_bw_cons]
  | b, b₁ :: T, b', T' => by
    show Db.flatCat.read ((α_ (⟨.letter (L.gC b)⟩ : BalObj Db.A) (L.bw (b₁ :: T)) (L.bw (b' :: T'))).hom ≫
      ((⟨.letter (L.gC b)⟩ : BalObj Db.A) ◁ (L.chi b₁ T b' T').hom)) = _
    have hYZ : Db.flatCat.ol (L.bw (b₁ :: T) ⊗ L.bw (b' :: T')) = Db.flatCat.ol (L.bw (b₁ :: (T ++ b' :: T'))) := by
      rw [Db.flatCat.ol_tensor, L.ol_bw_cons, L.ol_bw_cons, L.ol_bw_cons]
      exact (L.codes_append (b₁ :: T) (b' :: T')).symm
    have hg : Db.flatCat.read (L.chi b₁ T b' T').hom =
        Db.flatCat.fP (Db.flatCat.ol (L.bw (b₁ :: T) ⊗ L.bw (b' :: T'))) := by
      rw [read_chi b₁ T b' T', Db.flatCat.ol_tensor, L.ol_bw_cons, L.ol_bw_cons]
    have hw := read_whiskerLeft_fP (X := ⟨.letter (L.gC b)⟩) _ hYZ hg
    rw [← hYZ, ← Db.flatCat.ol_tensor] at hw
    have ha := Db.flatCat.read_assoc (⟨.letter (L.gC b)⟩ : BalObj Db.A) (L.bw (b₁ :: T)) (L.bw (b' :: T'))
    rw [← Db.flatCat.ol_tensor, ← Db.flatCat.ol_tensor] at ha
    have hXY : Db.flatCat.ol (((⟨.letter (L.gC b)⟩ : BalObj Db.A) ⊗ L.bw (b₁ :: T)) ⊗ L.bw (b' :: T')) =
        Db.flatCat.ol ((⟨.letter (L.gC b)⟩ : BalObj Db.A) ⊗ (L.bw (b₁ :: T) ⊗ L.bw (b' :: T'))) := by
      simp only [Db.flatCat.ol_tensor, List.append_assoc]
    have hYZ' : Db.flatCat.ol ((⟨.letter (L.gC b)⟩ : BalObj Db.A) ⊗ (L.bw (b₁ :: T) ⊗ L.bw (b' :: T'))) =
        Db.flatCat.ol ((⟨.letter (L.gC b)⟩ : BalObj Db.A) ⊗ L.bw (b₁ :: (T ++ b' :: T'))) := by
      rw [Db.flatCat.ol_tensor _ (L.bw (b₁ :: T) ⊗ L.bw (b' :: T')),
        Db.flatCat.ol_tensor _ (L.bw (b₁ :: (T ++ b' :: T'))), hYZ]
    rw [read_comp_fP _ _ hXY hYZ' (ha.trans (congrArg Db.flatCat.fP hXY.symm)) hw]
    simp only [Db.flatCat.ol_tensor, L.ol_bw_cons]
    rfl

/-! ### Coherence of the identifications with the comparisons of the words -/

/-- The left unitor of a carrier word. -/
def lamH (T' : List Bool) : (L.bw []).bo ⊗ (L.bw T').bo ⟶ (L.bw T').bo := (λ_ (L.bw T').bo).hom

/-- The right unitor of a carrier word. -/
def rhoH (T : List Bool) : (L.bw T).bo ⊗ (L.bw []).bo ⟶ (L.bw T).bo := (ρ_ (L.bw T).bo).hom

/-- With the empty word on the left. -/
theorem coh_nil (T' : List Bool) :
    (Gw.μ (D.wordObj []) (D.wordObj T')).hom ≫ Gw.map (D.appendIso [] T').inv ≫ (L.tau ([] ++ T')).hom =
      ((L.tau []).hom ⊗ₘ (L.tau T').hom) ≫ L.lamH T' := by
  show (Gw.μ (𝟙_ Cw) (D.wordObj T')).hom ≫ Gw.map (λ_ (D.wordObj T')).hom ≫ (L.tau T').hom =
    (Gw.ε.inv ⊗ₘ (L.tau T').hom) ≫ (λ_ (L.bw T').bo).hom
  rw [Gw.map_leftUnitor]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  rw [← MonoidalCategory.leftUnitor_naturality, ← Category.assoc, ← MonoidalCategory.tensorHom_def]

/-- With the empty word on the right. -/
theorem coh_nilR (T : List Bool) :
    (Gw.μ (D.wordObj T) (D.wordObj [])).hom ≫ Gw.map (ρ_ (D.wordObj T)).hom ≫ (L.tau T).hom =
      ((L.tau T).hom ⊗ₘ (L.tau []).hom) ≫ L.rhoH T := by
  show (Gw.μ (D.wordObj T) (𝟙_ Cw)).hom ≫ Gw.map (ρ_ (D.wordObj T)).hom ≫ (L.tau T).hom =
    ((L.tau T).hom ⊗ₘ Gw.ε.inv) ≫ (ρ_ (L.bw T).bo).hom
  rw [Gw.map_rightUnitor]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  rw [← MonoidalCategory.rightUnitor_naturality, ← Category.assoc, ← MonoidalCategory.tensorHom_def']

/-- **The identifications of nonempty words are compatible with the comparisons of the words**, up to the
re-bracketing of the balanced word category. -/
theorem coh_cons : ∀ (b : Bool) (T : List Bool) (b' : Bool) (T' : List Bool),
    ((L.tau (b :: T)).hom ⊗ₘ (L.tau (b' :: T')).hom) ≫ L.chiH b T b' T' =
      (Gw.μ (D.wordObj (b :: T)) (D.wordObj (b' :: T'))).hom ≫ Gw.map (D.appendIso (b :: T) (b' :: T')).inv ≫
        (L.tau (b :: (T ++ b' :: T'))).hom
  | b, [], b', T' => by
    show (((Gw.μ (D.letter b) (𝟙_ Cw)).inv ≫ ((L.ι b).inv ⊗ₘ Gw.ε.inv) ≫ (ρ_ (Db.A (L.gC b))).hom) ⊗ₘ
        (L.tau (b' :: T')).hom) ≫ 𝟙 _ =
      (Gw.μ (D.letter b ⊗ 𝟙_ Cw) (D.wordObj (b' :: T'))).hom ≫
        Gw.map ((α_ (D.letter b) (𝟙_ Cw) (D.wordObj (b' :: T'))).hom ≫
          (D.letter b ◁ (λ_ (D.wordObj (b' :: T'))).hom)) ≫
        (Gw.μ (D.letter b) (D.wordObj (b' :: T'))).inv ≫ ((L.ι b).inv ⊗ₘ (L.tau (b' :: T')).hom)
    rw [Category.comp_id, Gw.map_comp, Gw.map_associator, Gw.map_whiskerLeft', Gw.map_leftUnitor]
    simp only [Category.assoc, Iso.hom_inv_id_assoc, MonoidalCategory.whiskerLeft_comp,
      MonoidalCategory.whiskerLeft_hom_inv_assoc]
    rw [MonoidalCategory.tensorHom_def' (L.ι b).inv Gw.ε.inv]
    simp only [MonoidalCategory.tensorHom_def]
    monoidal
  | b, b₁ :: T, b', T' => by
    have ih := coh_cons b₁ T b' T'
    show ((Gw.μ (D.letter b) (D.wordObj (b₁ :: T))).inv ≫ ((L.ι b).inv ⊗ₘ (L.tau (b₁ :: T)).hom) ⊗ₘ
        (L.tau (b' :: T')).hom) ≫ ((α_ (Db.A (L.gC b)) (L.bw (b₁ :: T)).bo (L.bw (b' :: T')).bo).hom ≫
          (Db.A (L.gC b) ◁ L.chiH b₁ T b' T')) =
      (Gw.μ (D.letter b ⊗ D.wordObj (b₁ :: T)) (D.wordObj (b' :: T'))).hom ≫
        Gw.map ((α_ (D.letter b) (D.wordObj (b₁ :: T)) (D.wordObj (b' :: T'))).hom ≫
          (D.letter b ◁ D.appendInv (b₁ :: T) (b' :: T'))) ≫
        (Gw.μ (D.letter b) (D.wordObj ((b₁ :: T) ++ b' :: T'))).inv ≫
          ((L.ι b).inv ⊗ₘ (L.tau ((b₁ :: T) ++ b' :: T')).hom)
    rw [Gw.map_comp, Gw.map_associator, Gw.map_whiskerLeft']
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
    have key : (Gw.obj (D.letter b) ◁ (Gw.μ (D.wordObj (b₁ :: T)) (D.wordObj (b' :: T'))).hom) ≫
        (Gw.obj (D.letter b) ◁ Gw.map (D.appendInv (b₁ :: T) (b' :: T'))) ≫
          ((L.ι b).inv ⊗ₘ (L.tau ((b₁ :: T) ++ b' :: T')).hom) =
        (L.ι b).inv ⊗ₘ ((Gw.μ (D.wordObj (b₁ :: T)) (D.wordObj (b' :: T'))).hom ≫
          Gw.map (D.appendInv (b₁ :: T) (b' :: T')) ≫ (L.tau ((b₁ :: T) ++ b' :: T')).hom) := by
      rw [← MonoidalCategory.whiskerLeft_comp_assoc, ← MonoidalCategory.id_tensorHom,
        MonoidalCategory.tensorHom_comp_tensorHom, Category.id_comp, Category.assoc]
    rw [key]
    have ih' : (Gw.μ (D.wordObj (b₁ :: T)) (D.wordObj (b' :: T'))).hom ≫ Gw.map (D.appendInv (b₁ :: T) (b' :: T')) ≫
        (L.tau ((b₁ :: T) ++ b' :: T')).hom =
        ((L.tau (b₁ :: T)).hom ⊗ₘ (L.tau (b' :: T')).hom) ≫ L.chiH b₁ T b' T' := ih.symm
    rw [ih']
    simp only [MonoidalCategory.tensorHom_def]
    monoidal

/-! ### The join row -/

/-- **The flat column of the join of two vectors is the value of the join row** at their flat columns (Section 43, the
join row `joinLhsC`): the balanced product, through the left unitor when the first word is empty and the right
unitor when the second is. -/
theorem flat_join (T T' : List Bool) (v : (Gw.obj (D.wordObj T)).bim.ι → ℂ) (w : (Gw.obj (D.wordObj T')).bim.ι → ℂ) :
    L.flat (T ++ T') (mat (Gw.map (D.appendIso T T').inv) *ᵥ
      (mat (Gw.μ (D.wordObj T) (D.wordObj T')).hom *ᵥ balancedVec v w)) =
      joinL Db.flatCat (L.codes T, L.flat T v) (L.codes T', L.flat T' w) := by
  cases T with
  | nil =>
    have hj : joinL Db.flatCat (L.codes [], L.flat [] v) (L.codes T', L.flat T' w) =
        fmul (szL Db.flatCat.dim (olc (L.codes T'))) (szL Db.flatCat.dim (Db.flatCat.u :: olc (L.codes T'))) 1
          (luL Db.flatCat (olc (L.codes T')))
          (starOn Db.flatCat [Db.flatCat.u] (olc (L.codes T')) 1 1 (L.flat [] v) (L.flat T' w)) :=
      ite_eq_left rfl
    rw [hj]
    have hm : mat ((Gw.μ (D.wordObj []) (D.wordObj T')).hom ≫ Gw.map (D.appendIso [] T').inv ≫
        (L.tau ([] ++ T')).hom) *ᵥ balancedVec v w =
        mat (((L.tau []).hom ⊗ₘ (L.tau T').hom) ≫ L.lamH T') *ᵥ balancedVec v w := by rw [L.coh_nil T']
    rw [mat_comp_mulVec, mat_comp_mulVec, mat_comp_mulVec, mat_tensorHom_balancedVec] at hm
    have h1 := read_flatX Db (λ_ (L.bw T')).hom
      (balancedVec (mat (L.tau []).hom *ᵥ v) (mat (L.tau T').hom *ᵥ w))
    rw [flatX_balanced, tensorEnc_eq_starOn, read_leftUnitor_eq] at h1
    simp only [FlatCat.osz, Db.flatCat.ol_tensor, Db.flatCat.ol_unit, L.ol_bw, List.singleton_append] at h1
    refine (congrArg (flatX Db (L.bw T')) hm).trans ?_
    exact h1.symm
  | cons b T₁ =>
    cases T' with
    | nil =>
      have hj : joinL Db.flatCat (L.codes (b :: T₁), L.flat (b :: T₁) v) (L.codes [], L.flat [] w) =
          fmul (szL Db.flatCat.dim (L.codes (b :: T₁))) (szL Db.flatCat.dim (L.codes (b :: T₁) ++ [Db.flatCat.u])) 1
            (ruL Db.flatCat (L.codes (b :: T₁)))
            (starOn Db.flatCat (L.codes (b :: T₁)) [Db.flatCat.u] 1 1 (L.flat (b :: T₁) v) (L.flat [] w)) := by
        unfold joinL
        rw [ite_eq_right (L.codes_cons_ne b T₁)]
        exact ite_eq_left rfl
      rw [hj, ← L.flat_eqToHom (List.append_nil (b :: T₁))]
      have hmap : Gw.map ((D.appendIso (b :: T₁) []).inv ≫ eqToHom (congrArg D.wordObj (List.append_nil (b :: T₁)))) =
          Gw.map (ρ_ (D.wordObj (b :: T₁))).hom := congrArg (fun f => Gw.map f) (appendInv_nil D (b :: T₁))
      rw [Gw.map_comp, bimMap_eqToHom] at hmap
      have he : mat (eqToHom (congrArg (fun T => Gw.obj (D.wordObj T)) (List.append_nil (b :: T₁)))) *ᵥ
          (mat (Gw.map (D.appendIso (b :: T₁) []).inv) *ᵥ
            (mat (Gw.μ (D.wordObj (b :: T₁)) (D.wordObj [])).hom *ᵥ balancedVec v w)) =
          mat (Gw.map (ρ_ (D.wordObj (b :: T₁))).hom) *ᵥ
            (mat (Gw.μ (D.wordObj (b :: T₁)) (D.wordObj [])).hom *ᵥ balancedVec v w) := by
        rw [Matrix.mulVec_mulVec, ← mat_comp, hmap]
        rfl
      rw [he]
      have hm : mat ((Gw.μ (D.wordObj (b :: T₁)) (D.wordObj [])).hom ≫ Gw.map (ρ_ (D.wordObj (b :: T₁))).hom ≫
          (L.tau (b :: T₁)).hom) *ᵥ balancedVec v w =
          mat (((L.tau (b :: T₁)).hom ⊗ₘ (L.tau []).hom) ≫ L.rhoH (b :: T₁)) *ᵥ balancedVec v w := by
        rw [L.coh_nilR (b :: T₁)]
      rw [mat_comp_mulVec, mat_comp_mulVec, mat_comp_mulVec, mat_tensorHom_balancedVec] at hm
      have h1 := read_flatX Db (ρ_ (L.bw (b :: T₁))).hom
        (balancedVec (mat (L.tau (b :: T₁)).hom *ᵥ v) (mat (L.tau []).hom *ᵥ w))
      rw [flatX_balanced, tensorEnc_eq_starOn, read_rightUnitor_eq] at h1
      simp only [FlatCat.osz, Db.flatCat.ol_tensor, Db.flatCat.ol_unit, L.ol_bw_cons] at h1
      refine (congrArg (flatX Db (L.bw (b :: T₁))) hm).trans ?_
      exact h1.symm
    | cons b' T₂ =>
      have hj : joinL Db.flatCat (L.codes (b :: T₁), L.flat (b :: T₁) v) (L.codes (b' :: T₂), L.flat (b' :: T₂) w) =
          starOn Db.flatCat (L.codes (b :: T₁)) (L.codes (b' :: T₂)) 1 1 (L.flat (b :: T₁) v)
            (L.flat (b' :: T₂) w) := by
        unfold joinL
        rw [ite_eq_right (L.codes_cons_ne b T₁), ite_eq_right (L.codes_cons_ne b' T₂)]
      rw [hj]
      have hm : mat (((L.tau (b :: T₁)).hom ⊗ₘ (L.tau (b' :: T₂)).hom) ≫ L.chiH b T₁ b' T₂) *ᵥ balancedVec v w =
          mat ((Gw.μ (D.wordObj (b :: T₁)) (D.wordObj (b' :: T₂))).hom ≫
            Gw.map (D.appendIso (b :: T₁) (b' :: T₂)).inv ≫ (L.tau (b :: (T₁ ++ b' :: T₂))).hom) *ᵥ
            balancedVec v w := by
        rw [L.coh_cons b T₁ b' T₂]
      rw [mat_comp_mulVec, mat_comp_mulVec, mat_comp_mulVec, mat_tensorHom_balancedVec] at hm
      have h1 := read_flatX Db (L.chi b T₁ b' T₂).hom
        (balancedVec (mat (L.tau (b :: T₁)).hom *ᵥ v) (mat (L.tau (b' :: T₂)).hom *ᵥ w))
      have hol : Db.flatCat.ol (L.bw (b :: (T₁ ++ b' :: T₂))) = Db.flatCat.ol (L.bw (b :: T₁) ⊗ L.bw (b' :: T₂)) := by
        rw [Db.flatCat.ol_tensor, L.ol_bw_cons, L.ol_bw_cons, L.ol_bw_cons]
        exact L.codes_append (b :: T₁) (b' :: T₂)
      have hfp : Db.flatCat.fP (L.codes (b :: T₁) ++ L.codes (b' :: T₂)) =
          Db.flatCat.fP (Db.flatCat.ol (L.bw (b :: T₁) ⊗ L.bw (b' :: T₂))) := by
        rw [Db.flatCat.ol_tensor, L.ol_bw_cons, L.ol_bw_cons]
      rw [L.read_chi, hfp] at h1
      simp only [FlatCat.osz] at h1
      rw [hol] at h1
      have h2 := fProgram_flatX Db (L.bw (b :: T₁) ⊗ L.bw (b' :: T₂))
        (balancedVec (mat (L.tau (b :: T₁)).hom *ᵥ v) (mat (L.tau (b' :: T₂)).hom *ᵥ w))
      simp only [FlatCat.osz] at h2
      rw [h2] at h1
      refine (congrArg (flatX Db (L.bw (b :: (T₁ ++ b' :: T₂)))) hm.symm).trans ?_
      refine h1.symm.trans ?_
      rw [flatX_balanced, tensorEnc_eq_starOn, L.ol_bw_cons, L.ol_bw_cons]
      rfl

end CarrierLetters

end Chi

end SymPlGH.Decision.Compile.Bal.OddCol
