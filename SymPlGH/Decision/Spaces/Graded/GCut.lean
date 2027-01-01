module

public import SymPlGH.Decision.Spaces.Graded.GInputs

/-!
# Cuts, paths and blocks

Section 44: these projections are inserted at every cut, including the ends, which writes each word as an
orthogonal sum of paths with given intermediate indices; an empty path at `i` is `e_i K`. For a path
`X : i → j`, `L(X) = D'_i X D_j` over `e_o K`, with `L(f) = 1_{D'_i} f 1_{D_j}`; for composable paths
`b_{X,Y} : L(XY) → L(X) L(Y)` inserts `a_j` at the join; for a nonempty path `P(X)` is the product of the
`L`'s on its individual letters and `J_X : L(X) → P(X)` the composite of all inner insertions; on an empty
path `P = L` and `J = 1`.

Words of the original problem are read through their lists of letters (`realL`, `phiW`, unitary). A path on a
list of letters from `i` to `k` (`Paths`) chooses the intermediate indices. `e_i = a_i a_i^*`. The objects
`L(X)` are `Lo`, the insertion at a join is `ins`, the cut letters of the corner are `CL` read by `Lc`, the
product of the `L`'s of the letters is the corner word `Pw`, and `J` inserts at all inner joins. The block of a
map at a pair of paths is `tildeL` (the map). Every map is the sum of its blocks (`L_eq_sum_blocks`), and is
recovered from `L(f)` at the ends (`recovery`).
-/

@[expose] public section

noncomputable section

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Decision.Spaces.Graded.Cut

open CategoryTheory MonoidalCategory SymPlGH.Decision.Spaces.Words SymPlGH.Decision.Spaces

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}
  {κ Λ : Type} {R : κ → C} {D : Λ → C}

variable (R D) in
/-- The reading of a list of letters, nested to the right. -/
@[reducible] def realL : List (Λ ⊕ κ) → C
  | [] => 𝟙_ C
  | l :: w => gl R D l ⊗ realL w

variable (R D) in
/-- Joining the readings of two lists. -/
def appL : (w w' : List (Λ ⊕ κ)) → realL R D w ⊗ realL R D w' ⟶ realL R D (w ++ w')
  | [], _ => (λ_ _).hom
  | l :: w, w' => (α_ _ _ _).hom ≫ gl R D l ◁ appL w w'

/-- The identification `appL` of concatenated letter lists is an isometry. -/
theorem appL_u : ∀ (w w' : List (Λ ⊕ κ)), appL R D w w' ≫ d.adjoint (appL R D w w') = 𝟙 _
  | [], _ => by simp [appL, d.adjoint_leftUnitor]
  | l :: w, w' => by
    simp only [appL, d.adjoint_comp, d.adjoint_whiskerLeft, d.adjoint_associator, Category.assoc]
    rw [← whiskerLeft_comp_assoc, appL_u w w']
    simp

/-- The identification `appL` of concatenated letter lists is a coisometry. -/
theorem appL_u' : ∀ (w w' : List (Λ ⊕ κ)), d.adjoint (appL R D w w') ≫ appL R D w w' = 𝟙 _
  | [], _ => by simp [appL, d.adjoint_leftUnitor]
  | l :: w, w' => by
    simp only [appL, d.adjoint_comp, d.adjoint_whiskerLeft, d.adjoint_associator, Category.assoc]
    rw [Iso.inv_hom_id_assoc, ← whiskerLeft_comp, appL_u' w w']
    simp

/-- The letters of a word. -/
def flatW : Word (Λ ⊕ κ) → List (Λ ⊕ κ)
  | .empty => []
  | .letter l => [l]
  | .tensor X Y => flatW X ++ flatW Y

variable (R D) in
/-- **A word read through its letters.** -/
def phiW : (X : Word (Λ ⊕ κ)) → real (gl R D) X ⟶ realL R D (flatW X)
  | .empty => 𝟙 _
  | .letter _ => (ρ_ _).inv
  | .tensor X Y => (phiW X ⊗ₘ phiW Y) ≫ appL R D _ _

/-- The flattening `phiW` of a word is an isometry. -/
theorem phiW_u : ∀ X : Word (Λ ⊕ κ), phiW R D X ≫ d.adjoint (phiW R D X) = 𝟙 _
  | .empty => by show 𝟙 _ ≫ d.adjoint (𝟙 _) = 𝟙 _; rw [d.adjoint_id, Category.id_comp]
  | .letter _ => by
    show (ρ_ _).inv ≫ d.adjoint (ρ_ _).inv = _
    rw [adjoint_rightUnitor_inv]; simp
  | .tensor X Y => by
    show ((phiW R D X ⊗ₘ phiW R D Y) ≫ appL R D _ _) ≫ d.adjoint ((phiW R D X ⊗ₘ phiW R D Y) ≫ appL R D _ _) = _
    rw [d.adjoint_comp, Category.assoc, ← Category.assoc (appL R D _ _), appL_u, Category.id_comp,
      adjoint_tensorHom, tensorHom_comp_tensorHom, phiW_u X, phiW_u Y, tensorHom_id, id_whiskerRight]

/-- The flattening `phiW` of a word is a coisometry. -/
theorem phiW_u' : ∀ X : Word (Λ ⊕ κ), d.adjoint (phiW R D X) ≫ phiW R D X = 𝟙 _
  | .empty => by show d.adjoint (𝟙 _) ≫ 𝟙 _ = 𝟙 _; rw [d.adjoint_id, Category.id_comp]
  | .letter _ => by
    show d.adjoint (ρ_ _).inv ≫ (ρ_ _).inv = _
    rw [adjoint_rightUnitor_inv]; simp; rfl
  | .tensor X Y => by
    show d.adjoint ((phiW R D X ⊗ₘ phiW R D Y) ≫ appL R D _ _) ≫ ((phiW R D X ⊗ₘ phiW R D Y) ≫ appL R D _ _) = _
    rw [d.adjoint_comp, Category.assoc, ← Category.assoc (d.adjoint (phiW R D X ⊗ₘ phiW R D Y)),
      adjoint_tensorHom, tensorHom_comp_tensorHom, phiW_u' X, phiW_u' Y, tensorHom_id, id_whiskerRight,
      Category.id_comp, appL_u']
    rfl

/-- A map between words read in the letters. -/
def listc {X Y : Word (Λ ⊕ κ)} (f : real (gl R D) X ⟶ real (gl R D) Y) :
    realL R D (flatW X) ⟶ realL R D (flatW Y) :=
  d.adjoint (phiW R D X) ≫ f ≫ phiW R D Y

/-- The list conjugate of a map conjugated back by the word identifications is the map. -/
theorem listc_recover {X Y : Word (Λ ⊕ κ)} (f : real (gl R D) X ⟶ real (gl R D) Y) :
    phiW R D X ≫ listc (d := d) f ≫ d.adjoint (phiW R D Y) = f := by
  unfold listc
  simp only [← Category.assoc]
  rw [phiW_u, Category.id_comp, Category.assoc, phiW_u, Category.comp_id]

/-! ### The projections of the bridges -/

variable (br : Bridges d R D)

/-- The projection `e_i = a_i a_i^*` of the unit. -/
def e (i : br.I) : 𝟙_ C ⟶ 𝟙_ C := br.a i ≫ d.adjoint (br.a i)

/-- Every bridge idempotent is self-adjoint. -/
theorem e_adj (i : br.I) : d.adjoint (e br i) = e br i := by
  simp [e, d.adjoint_comp, d.adjoint_adjoint]

/-- The bridge idempotents sum to the identity. -/
theorem e_sum : (∑ i ∈ @Finset.univ br.I br.fin, e br i) = 𝟙 _ := br.e_sum

/-- Distinct bridge idempotents are orthogonal. -/
theorem e_orth {i j : br.I} (h : i ≠ j) : e br i ≫ e br j = 0 := br.e_orth i j h

/-- Every bridge idempotent is idempotent. -/
theorem e_idem (i : br.I) : e br i ≫ e br i = e br i := by
  let _ := br.fin
  have h : e br i ≫ (∑ j, e br j) = e br i := by rw [e_sum, Category.comp_id]
  rw [Preadditive.comp_sum] at h
  rw [Finset.sum_eq_single i (fun j _ hj => e_orth br (Ne.symm hj)) (by simp)] at h
  exact h

/-! ### Paths, the objects `L` and the cut letters -/

/-- **The paths on a list of letters** from `i` to `k`: the indices at the inner cuts. -/
def Paths : List (Λ ⊕ κ) → br.I → br.I → Type
  | [], i, k => PLift (i = k)
  | _ :: w, _, k => Σ j : br.I, Paths w j k

/-- There are finitely many cut paths. -/
theorem paths_finite : ∀ (w : List (Λ ⊕ κ)) (i k : br.I), Finite (Paths br w i k)
  | [], _, _ => inferInstanceAs (Finite (PLift _))
  | _ :: w, _, k => by
    let _ := br.fin
    have := fun j => paths_finite w j k
    exact inferInstanceAs (Finite (Σ j : br.I, Paths br w j k))

instance (w : List (Λ ⊕ κ)) (i k : br.I) : Fintype (Paths br w i k) :=
  @Fintype.ofFinite _ (paths_finite br w i k)

/-- **The object `L(X) = D'_i X D_k`** of a path. -/
@[reducible] def Lo (w : List (Λ ⊕ κ)) (i k : br.I) : C := br.Db' i ⊗ (realL R D w ⊗ br.Db k)

/-- The cut letters of the corner: a letter with its two indices, or an empty path. -/
abbrev CL : Type := ((Λ ⊕ κ) × br.I × br.I) ⊕ (br.I × br.I)

/-- The objects `L` of the letters with their indices. -/
@[reducible] def LcD (t : (Λ ⊕ κ) × br.I × br.I) : C := Lo br [t.1] t.2.1 t.2.2

/-- The objects `L` of the empty paths. -/
@[reducible] def LcR (t : br.I × br.I) : C := Lo br [] t.1 t.2

/-- The objects `L` of the cut letters. -/
abbrev Lc : CL br → C := gl (LcR br) (LcD br)

/-- **The product `P(X)` of the `L`'s of the letters of a path**, a word in the cut letters. -/
def Pw : (w : List (Λ ⊕ κ)) → (i k : br.I) → Paths br w i k → Word (CL br)
  | [], i, k, _ => .letter (.inr (i, k))
  | [l], i, k, _ => .letter (.inl (l, i, k))
  | l :: l' :: w, i, k, ⟨j, q⟩ => .tensor (.letter (.inl (l, i, j))) (Pw (l' :: w) j k q)

/-- **The insertion `b` of `a_j` at the join** of two lists. -/
def ins (w w' : List (Λ ⊕ κ)) (i j k : br.I) : Lo br (w ++ w') i k ⟶ Lo br w i j ⊗ Lo br w' j k :=
  br.Db' i ◁ (d.adjoint (appL R D w w') ▷ br.Db k) ≫ br.Db' i ◁ (α_ _ _ _).hom ≫ (α_ _ _ _).inv ≫
    (br.Db' i ⊗ realL R D w) ◁ ((λ_ _).inv ≫ br.a j ▷ _ ≫ (α_ _ _ _).hom) ≫ (α_ _ _ _).inv ≫
      (α_ _ _ _).hom ▷ _

/-- **`J_X : L(X) → P(X)`**, all inner insertions. -/
def J : (w : List (Λ ⊕ κ)) → (i k : br.I) → (p : Paths br w i k) → Lo br w i k ⟶ real (Lc br) (Pw br w i k p)
  | [], _, _, _ => 𝟙 _
  | [_], _, _, _ => 𝟙 _
  | l :: l' :: w, i, k, ⟨j, q⟩ => ins br [l] (l' :: w) i j k ≫ Lo br [l] i j ◁ J (l' :: w) j k q

/-- **The block** of a map of the letters at two paths: `J_Y L(f) J_X^*`. -/
def tildeL {w w' : List (Λ ⊕ κ)} {i k : br.I} (p : Paths br w i k) (q : Paths br w' i k)
    (F : realL R D w ⟶ realL R D w') : real (Lc br) (Pw br w i k p) ⟶ real (Lc br) (Pw br w' i k q) :=
  d.adjoint (J br w i k p) ≫ br.Db' i ◁ (F ▷ br.Db k) ≫ J br w' i k q

/-- The block of a map between words of the original problem. -/
def tilde {X Y : Word (Λ ⊕ κ)} {i k : br.I} (p : Paths br (flatW X) i k) (q : Paths br (flatW Y) i k)
    (f : real (gl R D) X ⟶ real (gl R D) Y) :=
  tildeL br p q (listc (d := d) f)

/-! ### The blocks sum to the map -/

/-- Whiskering by a product of unit endomorphisms acting trivially on both sides is the identity. -/
theorem supp_gen {X Y : C} (s t : 𝟙_ C ⟶ 𝟙_ C) (hX : (ρ_ X).inv ≫ X ◁ s ≫ (ρ_ X).hom = 𝟙 X)
    (hY : (λ_ Y).inv ≫ t ▷ Y ≫ (λ_ Y).hom = 𝟙 Y) : X ◁ ((s ≫ t) ▷ Y) = 𝟙 _ := by
  have hX' : X ◁ s = 𝟙 _ := by
    calc X ◁ s = (ρ_ X).hom ≫ ((ρ_ X).inv ≫ X ◁ s ≫ (ρ_ X).hom) ≫ (ρ_ X).inv := by simp
      _ = 𝟙 _ := by rw [hX]; simp
  have hY' : t ▷ Y = 𝟙 _ := by
    calc t ▷ Y = (λ_ Y).hom ≫ ((λ_ Y).inv ≫ t ▷ Y ≫ (λ_ Y).hom) ≫ (λ_ Y).inv := by simp
      _ = 𝟙 _ := by rw [hY]; simp
  have e1 : X ◁ (s ▷ Y) = (α_ _ _ _).inv ≫ (X ◁ s) ▷ Y ≫ (α_ _ _ _).hom := by simp
  rw [comp_whiskerRight, whiskerLeft_comp, e1, hX', hY']
  simp

/-- An empty path between different indices has zero object `L`. -/
theorem Lo_nil_zero {i k : br.I} (h : i ≠ k) : 𝟙 (Lo br [] i k) = 0 := by
  have e := supp_gen (X := br.Db' i) (Y := br.Db k) (e br i) (e br k) (br.Db'_right i) (br.Db_left k)
  rw [e_orth br h, MonoidalPreadditive.zero_whiskerRight, MonoidalPreadditive.whiskerLeft_zero] at e
  exact e.symm

/-- Inserting an endomorphism of the unit after the first list. -/
def insE (w w' : List (Λ ⊕ κ)) (i k : br.I) (t : 𝟙_ C ⟶ 𝟙_ C) : Lo br (w ++ w') i k ⟶ Lo br (w ++ w') i k :=
  br.Db' i ◁ ((d.adjoint (appL R D w w') ≫ realL R D w ◁ ((λ_ _).inv ≫ t ▷ _ ≫ (λ_ _).hom) ≫
    appL R D w w') ▷ br.Db k)

/-- Inserting the identity of the unit gives the identity. -/
theorem insE_one (w w' : List (Λ ⊕ κ)) (i k : br.I) : insE br w w' i k (𝟙 _) = 𝟙 _ := by
  unfold insE
  simp only [id_whiskerRight, Category.id_comp, Iso.inv_hom_id, whiskerLeft_id, appL_u', whiskerLeft_id]

/-- Inserting a sum of unit endomorphisms is the sum of the insertions. -/
theorem insE_sum (w w' : List (Λ ⊕ κ)) (i k : br.I) {ι : Type} (s : Finset ι) (t : ι → (𝟙_ C ⟶ 𝟙_ C)) :
    insE br w w' i k (∑ x ∈ s, t x) = ∑ x ∈ s, insE br w w' i k (t x) := by
  unfold insE
  simp only [CategoryTheory.sum_whiskerRight, Preadditive.sum_comp, Preadditive.comp_sum,
    CategoryTheory.whiskerLeft_sum]

/-- The insertion at `j` followed by its adjoint is the insertion of the idempotent `e_j`. -/
theorem ins_ins (w w' : List (Λ ⊕ κ)) (i j k : br.I) :
    ins br w w' i j k ≫ d.adjoint (ins br w w' i j k) = insE br w w' i k (e br j) := by
  unfold ins insE e
  simp only [d.adjoint_comp, d.adjoint_whiskerLeft, d.adjoint_whiskerRight, d.adjoint_associator,
    adjoint_assoc_inv, adjoint_leftUnitor_inv, d.adjoint_adjoint]
  monoidal

/-- A sum over the paths of a word with a head is the double sum over the first cut and the paths
    of the tail. -/
theorem sum_paths_cons {M : Type*} [AddCommMonoid M] (l : Λ ⊕ κ) (w : List (Λ ⊕ κ)) (i k : br.I)
    (f : Paths br (l :: w) i k → M) :
    ∑ p, f p = @Finset.sum br.I M _ (@Finset.univ br.I br.fin) (fun j => ∑ q : Paths br w j k, f ⟨j, q⟩) := by
  let _ := br.fin
  exact (Fintype.sum_equiv (κ := Σ j, Paths br w j k)
    (Equiv.refl (Paths br (l :: w) i k)) f (fun x => f x) (fun _ => rfl)).trans
      (Fintype.sum_sigma (fun x : (Σ j, Paths br w j k) => f x))

/-- **The blocks of the paths sum to the identity of `L`** (every word is the orthogonal sum of its paths
with prescribed intermediate indices). -/
theorem sum_J : ∀ (w : List (Λ ⊕ κ)) (i k : br.I),
    ∑ p : Paths br w i k, J br w i k p ≫ d.adjoint (J br w i k p) = 𝟙 (Lo br w i k)
  | [], i, k => by
    by_cases h : i = k
    · subst h
      have : Unique (Paths br [] i i) := ⟨⟨⟨rfl⟩⟩, fun _ => rfl⟩
      rw [Fintype.sum_unique]
      show 𝟙 _ ≫ d.adjoint (𝟙 _) = _
      rw [d.adjoint_id, Category.id_comp]
    · have : IsEmpty (Paths br [] i k) := ⟨fun p => h p.down⟩
      rw [Finset.univ_eq_empty, Finset.sum_empty, Lo_nil_zero br h]
  | [l], i, k => by
    have : Unique (Paths br [l] i k) := ⟨⟨⟨k, ⟨rfl⟩⟩⟩, fun ⟨j, ⟨h⟩⟩ => by subst h; rfl⟩
    rw [Fintype.sum_unique]
    show 𝟙 _ ≫ d.adjoint (𝟙 _) = _
    rw [d.adjoint_id, Category.id_comp]
  | l :: l' :: w, i, k => by
    let _ := br.fin
    have ih := fun j => sum_J (l' :: w) j k
    rw [sum_paths_cons br l (l' :: w) i k]
    have e1 : ∀ j, ∑ q : Paths br (l' :: w) j k, J br (l :: l' :: w) i k ⟨j, q⟩ ≫
        d.adjoint (J br (l :: l' :: w) i k ⟨j, q⟩) = insE br [l] (l' :: w) i k (e br j) := by
      intro j
      have e2 : ∀ q : Paths br (l' :: w) j k, J br (l :: l' :: w) i k ⟨j, q⟩ ≫
          d.adjoint (J br (l :: l' :: w) i k ⟨j, q⟩) = ins br [l] (l' :: w) i j k ≫
            (Lo br [l] i j ◁ (J br (l' :: w) j k q ≫ d.adjoint (J br (l' :: w) j k q))) ≫
              d.adjoint (ins br [l] (l' :: w) i j k) := by
        intro q
        show (ins br [l] (l' :: w) i j k ≫ Lo br [l] i j ◁ J br (l' :: w) j k q) ≫
          d.adjoint (ins br [l] (l' :: w) i j k ≫ Lo br [l] i j ◁ J br (l' :: w) j k q) = _
        rw [d.adjoint_comp, d.adjoint_whiskerLeft]
        simp only [Category.assoc, whiskerLeft_comp]
      simp only [e2]
      rw [← Preadditive.comp_sum, ← Preadditive.sum_comp, ← CategoryTheory.whiskerLeft_sum, ih j,
        whiskerLeft_id, Category.id_comp]
      exact ins_ins br [l] (l' :: w) i j k
    simp only [e1]
    rw [← insE_sum, e_sum]
    exact insE_one br [l] (l' :: w) i k

/-- **`L(f)` is the sum of its blocks** `J_Y L(f) J_X^*`, recovered through the maps `J`. -/
theorem L_eq_sum_blocks {w w' : List (Λ ⊕ κ)} (i k : br.I) (F : realL R D w ⟶ realL R D w') :
    br.Db' i ◁ (F ▷ br.Db k) = ∑ p : Paths br w i k, ∑ q : Paths br w' i k,
      J br w i k p ≫ tildeL br p q F ≫ d.adjoint (J br w' i k q) := by
  have e1 : br.Db' i ◁ (F ▷ br.Db k) = (∑ p : Paths br w i k, J br w i k p ≫ d.adjoint (J br w i k p)) ≫
      br.Db' i ◁ (F ▷ br.Db k) ≫ (∑ q : Paths br w' i k, J br w' i k q ≫ d.adjoint (J br w' i k q)) := by
    rw [sum_J, sum_J, Category.id_comp, Category.comp_id]
  rw [e1, Preadditive.sum_comp]
  refine Finset.sum_congr rfl (fun p _ => ?_)
  rw [Preadditive.comp_sum, Preadditive.comp_sum]
  refine Finset.sum_congr rfl (fun q _ => ?_)
  unfold tildeL
  simp only [Category.assoc]

/-! ### Recovery at the ends -/

/-- The insertion of `a_i` and `a_k` at the two ends. -/
def ambG {X Di D'i Dk D'k : C} (ai : 𝟙_ C ⟶ Di ⊗ D'i) (ak : 𝟙_ C ⟶ Dk ⊗ D'k) :
    X ⟶ Di ⊗ ((D'i ⊗ (X ⊗ Dk)) ⊗ D'k) :=
  (λ_ X).inv ≫ ai ▷ X ≫ (Di ⊗ D'i) ◁ ((ρ_ X).inv ≫ X ◁ ak) ≫ (α_ _ _ _).hom ≫
    Di ◁ (D'i ◁ (α_ _ _ _).inv) ≫ Di ◁ (α_ _ _ _).inv

/-- The ambient map is natural. -/
@[reassoc]
theorem ambG_nat {X Y Di D'i Dk D'k : C} (ai : 𝟙_ C ⟶ Di ⊗ D'i) (ak : 𝟙_ C ⟶ Dk ⊗ D'k) (F : X ⟶ Y) :
    ambG ai ak ≫ Di ◁ ((D'i ◁ (F ▷ Dk)) ▷ D'k) = F ≫ ambG ai ak := by
  have h1 : (ρ_ X).inv ≫ X ◁ ak ≫ F ▷ (Dk ⊗ D'k) = F ≫ (ρ_ Y).inv ≫ Y ◁ ak := by
    rw [whisker_exchange, ← rightUnitor_inv_naturality_assoc]
  have h2 : (λ_ X).inv ≫ ai ▷ X ≫ (Di ⊗ D'i) ◁ F = F ≫ (λ_ Y).inv ≫ ai ▷ Y := by
    rw [← whisker_exchange, leftUnitor_inv_naturality_assoc]
  unfold ambG
  calc _ = (λ_ X).inv ≫ ai ▷ X ≫ (Di ⊗ D'i) ◁ ((ρ_ X).inv ≫ X ◁ ak ≫ F ▷ (Dk ⊗ D'k)) ≫ (α_ _ _ _).hom ≫
        Di ◁ (D'i ◁ (α_ _ _ _).inv) ≫ Di ◁ (α_ _ _ _).inv := by monoidal
    _ = ((λ_ X).inv ≫ ai ▷ X ≫ (Di ⊗ D'i) ◁ F) ≫ (Di ⊗ D'i) ◁ ((ρ_ Y).inv ≫ Y ◁ ak) ≫ (α_ _ _ _).hom ≫
        Di ◁ (D'i ◁ (α_ _ _ _).inv) ≫ Di ◁ (α_ _ _ _).inv := by
          rw [h1]; simp only [whiskerLeft_comp, Category.assoc]
    _ = _ := by rw [h2]; simp only [Category.assoc]

/-- The ambient map times its adjoint is the sandwich of the two bridge projections. -/
theorem ambG_proj {Y Di D'i Dk D'k : C} (ai : 𝟙_ C ⟶ Di ⊗ D'i) (ak : 𝟙_ C ⟶ Dk ⊗ D'k) :
    ambG (X := Y) ai ak ≫ d.adjoint (ambG ai ak) = (λ_ Y).inv ≫ ai ▷ Y ≫
      (Di ⊗ D'i) ◁ ((ρ_ Y).inv ≫ Y ◁ (ak ≫ d.adjoint ak) ≫ (ρ_ Y).hom) ≫ d.adjoint ai ▷ Y ≫ (λ_ Y).hom := by
  unfold ambG
  simp only [d.adjoint_comp, d.adjoint_whiskerLeft, d.adjoint_whiskerRight, d.adjoint_associator,
    adjoint_assoc_inv, adjoint_leftUnitor_inv, adjoint_rightUnitor_inv]
  monoidal

/-- **Recovery** (for Lemma 21.6): `f = (a_i^* 1 a_k^*)(1_{D_i} L(f) 1_{D'_k})(a_i 1 a_k)` summed
over the end indices. -/
theorem recovery_L {w w' : List (Λ ⊕ κ)} (F : realL R D w ⟶ realL R D w') :
    F = @Finset.sum br.I _ _ (@Finset.univ br.I br.fin) (fun i =>
      @Finset.sum br.I _ _ (@Finset.univ br.I br.fin) (fun k =>
        ambG (br.a i) (br.a k) ≫ br.Db i ◁ ((br.Db' i ◁ (F ▷ br.Db k)) ▷ br.Db' k) ≫
          d.adjoint (ambG (br.a i) (br.a k)))) := by
  let _ := br.fin
  simp only [ambG_nat_assoc, ambG_proj, ← Preadditive.comp_sum]
  have hs := e_sum br
  simp only [e] at hs
  simp only [← Preadditive.sum_comp, ← CategoryTheory.whiskerLeft_sum, ← Preadditive.comp_sum, hs]
  simp only [whiskerLeft_id, Category.id_comp, Iso.inv_hom_id, ← comp_whiskerRight_assoc,
    ← CategoryTheory.sum_whiskerRight, hs, id_whiskerRight, Iso.inv_hom_id, Category.comp_id]
  rw [← Preadditive.sum_comp, ← CategoryTheory.sum_whiskerRight, hs]
  simp

/-- **Recovery of an original map from its blocks** (for Lemma 21.6): read in the letters, `f` is recovered at the
ends from `L(f)`, and `L(f)` from the blocks. -/
theorem recovery {X Y : Word (Λ ⊕ κ)} (f : real (gl R D) X ⟶ real (gl R D) Y) :
    f = phiW R D X ≫ (@Finset.sum br.I _ _ (@Finset.univ br.I br.fin) (fun i =>
      @Finset.sum br.I _ _ (@Finset.univ br.I br.fin) (fun k =>
        ambG (br.a i) (br.a k) ≫ br.Db i ◁ ((∑ p : Paths br (flatW X) i k, ∑ q : Paths br (flatW Y) i k,
          J br _ i k p ≫ tilde br p q f ≫ d.adjoint (J br _ i k q)) ▷ br.Db' k) ≫
          d.adjoint (ambG (br.a i) (br.a k))))) ≫ d.adjoint (phiW R D Y) := by
  conv_lhs => rw [← listc_recover (d := d) f, recovery_L br (listc (d := d) f)]
  simp only [L_eq_sum_blocks br]
  rfl

end SymPlGH.Decision.Spaces.Graded.Cut
