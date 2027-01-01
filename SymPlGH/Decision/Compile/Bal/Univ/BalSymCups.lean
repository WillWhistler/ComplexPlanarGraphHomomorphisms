module

public import SymPlGH.Decision.Compile.Bal.Univ.BalSym
public import SymPlGH.Evaluation.Odd.Chains.BimDual
public import SymPlGH.Decision.Spaces.Pair.SharpCups
public import Mathlib.CategoryTheory.Monoidal.Rigid.Basic

/-!
# Sharp data with conjugate cups give symmetric shapes passing the checks of the symmetry

Lemmas 43.1 and 43.6, completeness direction. Conjugate cups `r : 1 → D̄ D`,
`s : 1 → D D̄` make `D̄` and `D` an exact pairing (`cupsPairing`, with the adjoint of `s` as
evaluation). A relabelling word functor carries conjugate cups to conjugate cups (`symR_cups`); in
the balanced word category the tensor product, coherence and adjoint are those of the bimodules, so an
exact pairing of two letters is one of their bimodules (`balPairing`), and the right dual of a
bimodule is unique up to isomorphism with the size of the bimodule (the genuine dual, `dual_snake`).
So the letters `D̄`, `D` of sharp data read in the balanced word category have the same size
(`balDims_letters`), and with the cups listed first the shape of the data is a symmetric shape passing
the checks of the symmetry (`balShape_symChecks_cups`); in particular the passing shape of sharp data
(`exists_balShapeData`) does.
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Compile.Bal

open CategoryTheory MonoidalCategory SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Words
open SymPlGH.Decision.Spaces.Sharp SymPlGH.Decision.Spaces.Pair SymPlGH.Decision.Spaces.Fibres
open SymPlGH.Evaluation.Odd.Chains SymPlGH.Evaluation.Odd.Chains.BimCat SymPlGH.Decision.Compile SymPlGH.Decision.Run Univ

universe u v u' v'

section Pairing

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : SymPlGH.MonoidalDagger C}

/-- **Conjugate cups are an exact pairing** of `D̄` and `D`, with coevaluation `r` and evaluation
the adjoint of `s`. -/
@[instance_reducible] def cupsPairing {D : Bool → C} {r : 𝟙_ C ⟶ D false ⊗ D true}
    {s : 𝟙_ C ⟶ D true ⊗ D false} (hc : ConjugateCups C d D r s) : ExactPairing (D false) (D true) where
  coevaluation' := r
  evaluation' := d.adjoint s
  coevaluation_evaluation' := by
    have hl : d.adjoint (λ_ (D true)).inv = (λ_ (D true)).hom := by
      rw [← d.adjoint_leftUnitor, d.adjoint_adjoint]
    have h := congrArg d.adjoint hc.1
    simp only [d.adjoint_comp, d.adjoint_rightUnitor, d.adjoint_whiskerLeft, d.adjoint_adjoint,
      d.adjoint_associator, d.adjoint_whiskerRight, hl, d.adjoint_id, Category.assoc] at h
    calc (D true ◁ r) ≫ (α_ (D true) (D false) (D true)).inv ≫ (d.adjoint s ▷ D true)
        = (ρ_ (D true)).hom ≫ ((ρ_ (D true)).inv ≫ (D true ◁ r) ≫ (α_ (D true) (D false) (D true)).inv ≫
            (d.adjoint s ▷ D true) ≫ (λ_ (D true)).hom) ≫ (λ_ (D true)).inv := by simp
      _ = _ := by rw [h, Category.id_comp]
  evaluation_coevaluation' := by
    have h := hc.2
    calc (r ▷ D false) ≫ (α_ (D false) (D true) (D false)).hom ≫ (D false ◁ d.adjoint s)
        = (λ_ (D false)).hom ≫ ((λ_ (D false)).inv ≫ (r ▷ D false) ≫ (α_ (D false) (D true) (D false)).hom ≫
            (D false ◁ d.adjoint s) ≫ (ρ_ (D false)).hom) ≫ (ρ_ (D false)).inv := by simp
      _ = _ := by rw [h, Category.id_comp]

end Pairing

/-! ### Conjugate cups along a relabelling word functor -/

section Relabel

variable {K : Type u} [Category.{v} K] [MonoidalCategory K] [Preadditive K] [Linear ℂ K]
  [MonoidalPreadditive K] [MonoidalLinear ℂ K]
variable {K' : Type u'} [Category.{v'} K'] [MonoidalCategory K'] [Preadditive K'] [Linear ℂ K']
  [MonoidalPreadditive K'] [MonoidalLinear ℂ K']
variable {dK : SymPlGH.MonoidalDagger K} {dK' : SymPlGH.MonoidalDagger K'}
variable {κ κ' Λ' : Type} {eΛ : Bool ≃ Λ'} {eκ : κ ≃ κ'}
variable {R : κ → K} {D : Bool → K} {R' : κ' → K'} {D' : Λ' → K'}
variable (Φ : RelabelFunctor dK dK' (gl R D) (gl R' D') (Sum.map eΛ eκ))

/-- **One snake along a relabelling word functor**: for letters `a`, `b` and maps
`t : 1 → D_a D_b`, `u : 1 → D_b D_a`, the snake `(λ⁻¹)(t ▷ D_a)(α)(D_a ◁ u*)(ρ)` of the images is the
image of the snake. -/
theorem symR_snake (a b : Bool) (t : real D .empty ⟶ real D (.tensor (.letter a) (.letter b)))
    (u : real D .empty ⟶ real D (.tensor (.letter b) (.letter a))) :
    (λ_ (D' (eΛ a))).inv ≫ (Φ.symR (U := .empty) (V := .tensor (.letter a) (.letter b)) rfl rfl t ▷ D' (eΛ a)) ≫
      (α_ (D' (eΛ a)) (D' (eΛ b)) (D' (eΛ a))).hom ≫
      (D' (eΛ a) ◁ dK'.adjoint (Φ.symR (U := .empty) (V := .tensor (.letter b) (.letter a)) rfl rfl u)) ≫
      (ρ_ (D' (eΛ a))).hom =
    Φ.symR (U := .letter a) (V := .letter a) rfl rfl ((λ_ (D a)).inv ≫ (t ▷ D a) ≫ (α_ (D a) (D b) (D a)).hom ≫
      (D a ◁ dK.adjoint u) ≫ (ρ_ (D a)).hom) := by
  have hl : Φ.symR (U := .letter a) (V := .tensor .empty (.letter a)) rfl rfl (λ_ (D a)).inv =
      (λ_ (D' (eΛ a))).inv :=
    symR_inv Φ (Iso.inv_hom_id _) (by rw [RelabelFunctor.symR_leftUnitor]; exact Iso.hom_inv_id _)
  have ht : Φ.symR (U := .tensor .empty (.letter a))
      (V := .tensor (.tensor (.letter a) (.letter b)) (.letter a)) rfl rfl (t ▷ D a) =
      Φ.symR (U := .empty) (V := .tensor (.letter a) (.letter b)) rfl rfl t ▷ D' (eΛ a) := by
    have h := RelabelFunctor.symR_tensor Φ t (𝟙 (real D (.letter a)))
    rw [RelabelFunctor.symR_id] at h
    simp only [MonoidalCategory.tensorHom_id] at h
    exact h
  have hu : Φ.symR (U := .tensor (.letter a) (.tensor (.letter b) (.letter a)))
      (V := .tensor (.letter a) .empty) rfl rfl (D a ◁ dK.adjoint u) =
      D' (eΛ a) ◁ dK'.adjoint (Φ.symR (U := .empty) (V := .tensor (.letter b) (.letter a)) rfl rfl u) := by
    have h := RelabelFunctor.symR_tensor Φ (𝟙 (real D (.letter a))) (dK.adjoint u)
    rw [RelabelFunctor.symR_id, RelabelFunctor.symR_adjoint] at h
    simp only [MonoidalCategory.id_tensorHom] at h
    exact h
  have hρ := RelabelFunctor.symR_rightUnitor Φ (.letter a)
  have hα := RelabelFunctor.symR_assoc Φ (.letter a) (.letter b) (.letter a)
  erw [RelabelFunctor.symR_comp Φ (U := .letter a) (V := .tensor .empty (.letter a)) (W := .letter a),
    RelabelFunctor.symR_comp Φ (U := .tensor .empty (.letter a))
      (V := .tensor (.tensor (.letter a) (.letter b)) (.letter a)) (W := .letter a),
    RelabelFunctor.symR_comp Φ (U := .tensor (.tensor (.letter a) (.letter b)) (.letter a))
      (V := .tensor (.letter a) (.tensor (.letter b) (.letter a))) (W := .letter a),
    RelabelFunctor.symR_comp Φ (U := .tensor (.letter a) (.tensor (.letter b) (.letter a)))
      (V := .tensor (.letter a) .empty) (W := .letter a)]
  erw [hl, ht, hα, hu, hρ]

/-- **Conjugate cups along a relabelling word functor** are conjugate cups. -/
theorem symR_cups {r : 𝟙_ K ⟶ D false ⊗ D true} {s : 𝟙_ K ⟶ D true ⊗ D false}
    (hc : ConjugateCups K dK D r s) :
    ConjugateCups K' dK' (fun b => D' (eΛ b))
      (Φ.symR (U := .empty) (V := .tensor (.letter false) (.letter true)) rfl rfl r)
      (Φ.symR (U := .empty) (V := .tensor (.letter true) (.letter false)) rfl rfl s) :=
  ⟨(symR_snake Φ true false s r).trans ((congrArg (Φ.symR (U := .letter true) (V := .letter true) rfl rfl) hc.1).trans
      (RelabelFunctor.symR_id Φ (.letter true))),
    (symR_snake Φ false true r s).trans ((congrArg (Φ.symR (U := .letter false) (V := .letter false) rfl rfl) hc.2).trans
      (RelabelFunctor.symR_id Φ (.letter false)))⟩

end Relabel

/-! ### Exact pairings of letters in the balanced word category -/

/-! ### Sizes of bimodules -/

/-- A matrix with a right inverse has at most as many rows as columns. -/
theorem card_le_of_mul_eq_one {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m]
    (P : Matrix m n ℂ) (Q : Matrix n m ℂ) (h : P * Q = 1) : Fintype.card m ≤ Fintype.card n := by
  have h1 := Matrix.rank_mul_le_right P Q
  rw [h, Matrix.rank_one] at h1
  exact h1.trans (Matrix.rank_le_card_height Q)

section Bim

variable {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K}

/-- **Isomorphic bimodules have the same size.** -/
theorem card_eq_of_iso {M N : BimCat F} (e : M ≅ N) :
    Fintype.card M.bim.ι = Fintype.card N.bim.ι := by
  have h1 : mat e.inv * mat e.hom = 1 := by
    rw [← mat_comp, e.hom_inv_id, mat_id]
  have h2 : mat e.hom * mat e.inv = 1 := by
    rw [← mat_comp, e.inv_hom_id, mat_id]
  exact le_antisymm (card_le_of_mul_eq_one _ _ h1) (card_le_of_mul_eq_one _ _ h2)

end Bim

section Bal

variable {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K} {L : Type}
  {A : L → BimCat F}

/-- **An exact pairing of the balanced word category is one of the bimodules.** -/
@[instance_reducible] def balPairing (X Y : BalObj A) [ExactPairing X Y] : ExactPairing X.bo Y.bo where
  coevaluation' := BalObj.hom (η_ X Y)
  evaluation' := BalObj.hom (ε_ X Y)
  coevaluation_evaluation' := ExactPairing.coevaluation_evaluation X Y
  evaluation_coevaluation' := ExactPairing.evaluation_coevaluation X Y

/-- **Objects of the balanced word category in exact pairing have balanced products of the same
size.** -/
theorem card_bo_eq (X Y : BalObj A) [ExactPairing X Y] :
    Fintype.card X.bo.bim.ι = Fintype.card Y.bo.bim.ι := by
  let M := X.bo
  let p : ExactPairing M (BimCat.dualObj M) :=
    { coevaluation' := M.dualCoev
      evaluation' := M.dualEv
      coevaluation_evaluation' := by
        have h := M.dual_snakeD
        calc (BimCat.dualObj M ◁ M.dualCoev) ≫ (α_ (BimCat.dualObj M) M (BimCat.dualObj M)).inv ≫
              (M.dualEv ▷ BimCat.dualObj M)
            = (ρ_ (BimCat.dualObj M)).hom ≫ ((ρ_ (BimCat.dualObj M)).inv ≫ (BimCat.dualObj M ◁ M.dualCoev) ≫
                (α_ (BimCat.dualObj M) M (BimCat.dualObj M)).inv ≫ (M.dualEv ▷ BimCat.dualObj M) ≫
                (λ_ (BimCat.dualObj M)).hom) ≫ (λ_ (BimCat.dualObj M)).inv := by simp
          _ = _ := by rw [h, Category.id_comp]
      evaluation_coevaluation' := by
        have h := M.dual_snake
        calc (M.dualCoev ▷ M) ≫ (α_ M (BimCat.dualObj M) M).hom ≫ (M ◁ M.dualEv)
            = (λ_ M).hom ≫ ((λ_ M).inv ≫ (M.dualCoev ▷ M) ≫ (α_ M (BimCat.dualObj M) M).hom ≫
                (M ◁ M.dualEv) ≫ (ρ_ M).hom) ≫ (ρ_ M).inv := by simp
          _ = _ := by rw [h, Category.id_comp] }
  exact card_eq_of_iso (M := BimCat.dualObj M) (rightDualIso p (balPairing X Y))

end Bal

/-! ### The letters of sharp data and the checks of the symmetry -/

section Sharp

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]
variable {κ : Type} {R : κ → C} {D : Bool → C} {d : SymPlGH.MonoidalDagger C}

variable (dims : List ℕ) (e : κ ≃ Fin (dims.length - 2))
  {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K} (A₀ : ℕ → BimCat F)
  (hcard : ∀ g, Fintype.card (A₀ g).bim.ι = dims.getD g 0)
  (Φ : WordFunctor d (BalObj.monoidalDagger A₀) (gl R D) (balW A₀ e))
  (Z : CentralLetters D d) (bs : RemainderMaps κ Bool R D) (hbs : ∀ i j, Finite (bs.idx i j))
  (E : Decompositions κ Bool R D) (sg : List (Σ U V : Word Bool, real D U ⟶ real D V))
  (consts G : List (Σ X Y : Word (Bool ⊕ κ), real (gl R D) X ⟶ real (gl R D) Y))
  (lit : ℕ → Option (List (List NumC))) (extra : List (List MTok × List MTok))

local notation "SK" => balSkel dims e A₀ hcard Φ Z bs hbs E sg consts G lit extra

variable {r : 𝟙_ C ⟶ D false ⊗ D true} {s : 𝟙_ C ⟶ D true ⊗ D false}

include e Φ hcard in
/-- **The letters `D̄`, `D` of sharp data have the same size** in the balanced word category of the
bimodules `A₀`. -/
theorem balDims_letters (hc : ConjugateCups C d D r s) : dims.getD 0 0 = dims.getD 1 0 := by
  have hc' := symR_cups (balΨ dims e A₀ Φ) hc
  let _ := cupsPairing hc'
  rw [← hcard 0, ← hcard 1]
  exact card_bo_eq (shD A₀ (boolFin false)) (shD A₀ (boolFin true))

/-- **Sharp data with conjugate cups listed first pass the checks of the symmetry**, with every
hypothesis on the cups that the pair criterion supplies: the shape of the data, with any query list,
is a symmetric shape and its flat matrices pass the checks of the symmetry. -/
theorem balShape_symChecks_cups {sg₀ : List (Σ U V : Word Bool, real D U ⟶ real D V)}
    (hsg : sg = cupsList r s ++ sg₀) (hc : ConjugateCups C d D r s) (hx : s ≫ Z.hb true (D false) = r)
    (qs : List (List ℕ × List ℕ × List (List ℕ))) :
    ((SK).shape.withQueries qs).SymShapeOK ∧ ((SK).shape.withQueries qs).SymChecks (SK).mats := by
  subst hsg
  exact balShape_symChecks dims e A₀ hcard Φ Z bs hbs E _ consts G lit extra rfl rfl hc hx
    (balDims_letters dims e A₀ hcard Φ hc) qs

include hbs in
/-- **Sharp data read in the balanced word category give a passing shape** (Lemmas 43.1 and 43.6 and Theorem 45.2): with
the conjugate cups `r`, `s` exchanged by the half-braiding listed
first among the symmetric generators, the shape of the data with a spanning query list has matrices
fitting their boxes, and the balanced word category is a model of it in which the data read from the
shape pass the listed checks; its action slots pass the action checks; it is a symmetric shape whose
flat matrices pass the checks of the symmetry; its letters have the sizes `dims`, its reference the
dimension `F.k`; its first slots hold the readings of the images of `consts` with the literal entries
`lit`, and the readings of the images of the maps `G` are generators of its whole category. -/
theorem exists_balShapeData {sg₀ : List (Σ U V : Word Bool, real D U ⟶ real D V)}
    (hsg : sg = cupsList r s ++ sg₀) (hc : ConjugateCups C d D r s) (hx : s ≫ Z.hb true (D false) = r)
    (h : AppendChecks (fullSpaces D d) bs (centralPassages R Z) E (listGens sg))
    (hH : ∀ i U j V, H (fullSpaces D d) bs i U j V = ⊤) :
    ∃ (s : Shape) (Am : ℕ → FM), (∀ k, Boxed (s.rows k) (s.cols k) (Am k)) ∧ s.ActionChecks Am ∧
      (∃ (Mo : Model s Am) (Da : Mo.WData), Da.Matches ∧ Mo.ListedChecksAt Da) ∧
      s.dims = dims ∧ s.kdim = F.k ∧ s.nsym = 2 ∧ s.extra = extra ∧
      (∀ n (hn : n < consts.length), s.litOf n = lit n ∧
        Am n = (balData A₀ dims hcard).flatCat.read (Φ.map consts[n].2.2)) ∧
      (∀ k, consts.length ≤ k → s.litOf k = none) ∧
      (∀ g ∈ G, ∃ c ∈ s.catGens, c.1 = gcodes e g.1 ∧ c.2.1 = gcodes e g.2.1 ∧
        Am c.2.2 = (balData A₀ dims hcard).flatCat.read (Φ.map g.2.2)) ∧
      s.SymShapeOK ∧ s.SymChecks Am := by
  obtain ⟨qs, hbx, ha, hM, hd, hk, hn, hx', hl, hl', hG⟩ :=
    exists_balShapeData_queries dims e A₀ hcard Φ Z bs hbs E sg consts G lit extra h hH
  obtain ⟨hok, hsym⟩ := balShape_symChecks_cups dims e A₀ hcard Φ Z bs hbs E sg consts G lit extra hsg hc hx qs
  exact ⟨_, _, hbx, ha, hM, hd, hk, hn, hx', hl, hl', hG, hok, hsym⟩

end Sharp

end SymPlGH.Decision.Compile.Bal
