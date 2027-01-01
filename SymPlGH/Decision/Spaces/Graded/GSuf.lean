module

public import SymPlGH.Decision.Spaces.Graded.GCtx

/-!
# Reductions followed by a suffix

Section 44 (adding a suffix inserts its cup at the innermost gap) and Lemma 44.1 (a reduction inside a
longer string). Admissibility at a strand is kept by appending a strand on the right (`GStrand.Adm.suffix`): the bent
map has the cup of the new strand inserted at the innermost gap. A reduction of `o` gives a reduction of `o q`
(`SPath.sufTo`), whose map is the original map with `q` passing (`SPath.sufTo_mapTo`); hence the comparison of two
reductions is kept by a suffix (`SPath.adm_suf`).
-/

@[expose] public section

noncomputable section

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Decision.Spaces.Graded

open CategoryTheory MonoidalCategory SymPlGH.Decision.Spaces.Words SymPlGH.Decision.Spaces

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}

open PObj

namespace GStrand

variable {τ : Type} {L : τ → C} {T : WordCat L d} (S S' : GStrand T)

/-- The insertion of the cup of `S'` at the innermost gap of `V V̄`. -/
def insC : S.V ⊗ S.Vb ⟶ (S.prod S').pv.X :=
  S.V ◁ ((λ_ S.Vb).inv ≫ S'.c ▷ S.Vb) ≫ S.V ◁ (α_ _ _ _).hom ≫ (α_ S.V S'.V (S'.Vb ⊗ S.Vb)).inv

/-- The cup insertion of a strand into a product is a member. -/
theorem mem_insC : Mem S.pv (S.prod S').pv (S.insC S') :=
  Mem.conj ((Pres.mem_ofUnitary _ _ _ _).comp (S.mem_wrap S'.mem_c))
    (Pres.mem_ofUnitary_adjoint ((S.prod S').F (ofWord T .empty)) _ ((S.prod S').lu_u _)
      ((S.prod S').lu_u' _))
    (Pres.mem_ofUnitary_adjoint (S.F (S'.F (ofWord T .empty))) (S.eP S' (ofWord T .empty).X)
      (eProgram_u S S' _) (eProgram_u' S S' _))
    (by
      simp only [d.adjoint_whiskerLeft, adjoint_leftUnitor_inv, adjoint_eP]
      unfold insC
      monoidal)

/-- **Admissibility is kept by a suffix** (for Lemma 44.1). -/
theorem Adm.suffix {A B : PObj T} {f : A.X ⊗ S.V ⟶ B.X ⊗ S.V} (hf : S.Adm f) :
    (S.prod S').Adm (A := A) (B := B) ((α_ A.X S.V S'.V).inv ≫ f ▷ S'.V ≫ (α_ B.X S.V S'.V).hom) := by
  unfold Adm at *
  have e : (S.prod S').bend ((α_ A.X S.V S'.V).inv ≫ f ▷ S'.V ≫ (α_ B.X S.V S'.V).hom) =
      S.bend f ≫ B.X ◁ S.insC S' := by
    have h1 : (S.prod S').bend ((α_ A.X S.V S'.V).inv ≫ f ▷ S'.V ≫ (α_ B.X S.V S'.V).hom) =
        𝟙 _ ⊗≫ A.X ◁ S.c ⊗≫ ((A.X ⊗ S.V) ◁ ((λ_ S.Vb).inv ≫ S'.c ▷ S.Vb) ≫
          f ▷ ((S'.V ⊗ S'.Vb) ⊗ S.Vb)) ⊗≫ 𝟙 (B.X ⊗ ((S.V ⊗ S'.V) ⊗ (S'.Vb ⊗ S.Vb))) := by
      unfold bend; monoidal
    rw [h1, whisker_exchange]
    unfold bend insC
    monoidal
  rw [e]
  exact hf.comp (Grading.Mem.whiskerLeft' (S.mem_insC S'))

end GStrand

variable {κ Λ : Type} {R : κ → C} {D : Λ → C}
  {G : ∀ X Y : Word (Λ ⊕ κ), Set (real (gl R D) X ⟶ real (gl R D) Y)}
  {Φ : Factors} {ltr : GLetter Φ.n → GLetS (d := d) G} (Rs : GRules ltr)

/-- The composition step of the suffix relation, for arbitrary maps. -/
theorem suf_comp_aux {A A' F Y Y' O O' Z Z' Q : C} (M' : A ⟶ F ⊗ Y') (R' : Y' ⟶ O' ⊗ Z') (θ : O' ⟶ O)
    (E : Z' ⟶ Z ⊗ Q) (M : A' ⟶ F ⊗ Y) (R : Y ⟶ O ⊗ Z) (S1 : A ⟶ A' ⊗ Q) (S2 : Y' ⟶ Y ⊗ Q)
    (ms : M' ≫ F ◁ S2 = S1 ≫ M ▷ Q ≫ (α_ _ _ _).hom)
    (ih : R' ≫ θ ▷ Z' ≫ O ◁ E = S2 ≫ R ▷ Q ≫ (α_ _ _ _).hom) :
    (M' ≫ F ◁ R' ≫ (α_ _ _ _).inv) ≫ (F ◁ θ) ▷ Z' ≫ (F ⊗ O) ◁ E =
      S1 ≫ (M ≫ F ◁ R ≫ (α_ _ _ _).inv) ▷ Q ≫ (α_ _ _ _).hom := by
  calc (M' ≫ F ◁ R' ≫ (α_ _ _ _).inv) ≫ (F ◁ θ) ▷ Z' ≫ (F ⊗ O) ◁ E
      = M' ≫ F ◁ (R' ≫ θ ▷ Z' ≫ O ◁ E) ≫ (α_ _ _ _).inv := by monoidal
    _ = (M' ≫ F ◁ S2) ≫ F ◁ (R ▷ Q ≫ (α_ _ _ _).hom) ≫ (α_ _ _ _).inv := by
        rw [ih]; simp only [whiskerLeft_comp, Category.assoc]
    _ = _ := by rw [ms]; monoidal

/-- The empty case of the suffix relation. -/
theorem suf_done_aux {A A' Q : C} (S : A ⟶ A' ⊗ Q) :
    (λ_ A).inv ≫ 𝟙_ C ◁ S = S ≫ (λ_ A').inv ▷ Q ≫ (α_ _ _ _).hom := by monoidal

namespace SPath

/-- **A reduction followed by a suffix**, into a given string equal to the concatenation. -/
def sufTo (q : List (GLetter Φ.n)) : {x : List (GLetter Φ.n)} → SPath Φ x →
    (x' : List (GLetter Φ.n)) → x' = x ++ q → SPath Φ x'
  | _, done _, x', _ => done x'
  | _, step s rest, x', hx =>
    step ⟨s.p, s.q ++ q, s.r, s.h,
        hx.trans ((congrArg (· ++ q) s.hw).trans (by simp only [List.append_assoc]))⟩
      (sufTo q rest _ (by simp only [StepD.out, List.append_assoc]))

/-- The objects of a reduction followed by a suffix are those of the reduction. -/
def sufθ (q : List (GLetter Φ.n)) : {x : List (GLetter Φ.n)} → (P : SPath Φ x) →
    (x' : List (GLetter Φ.n)) → (hx : x' = x ++ q) → ((P.sufTo q x' hx).obj Rs).X ⟶ (P.obj Rs).X
  | _, done _, _, _ => 𝟙 _
  | _, step s rest, _, _ => (s.obj Rs).X ◁ sufθ q rest _ _

/-- The inverse regrouping. -/
def sufθi (q : List (GLetter Φ.n)) : {x : List (GLetter Φ.n)} → (P : SPath Φ x) →
    (x' : List (GLetter Φ.n)) → (hx : x' = x ++ q) → (P.obj Rs).X ⟶ ((P.sufTo q x' hx).obj Rs).X
  | _, done _, _, _ => 𝟙 _
  | _, step s rest, _, _ => (s.obj Rs).X ◁ sufθi q rest _ _

/-- The suffix comparison is a member. -/
theorem mem_sufθ (q : List (GLetter Φ.n)) : ∀ {x : List (GLetter Φ.n)} (P : SPath Φ x)
    (x' : List (GLetter Φ.n)) (hx : x' = x ++ q), Mem ((P.sufTo q x' hx).obj Rs) (P.obj Rs) (P.sufθ Rs q x' hx)
  | _, done _, _, _ => Mem.id _
  | _, step _ rest, _, _ => Grading.Mem.whiskerLeft' (mem_sufθ q rest _ _)

/-- The suffix map `sufθi` is a map of presented objects. -/
theorem mem_sufθi (q : List (GLetter Φ.n)) : ∀ {x : List (GLetter Φ.n)} (P : SPath Φ x)
    (x' : List (GLetter Φ.n)) (hx : x' = x ++ q), Mem (P.obj Rs) ((P.sufTo q x' hx).obj Rs) (P.sufθi Rs q x' hx)
  | _, done _, _, _ => Mem.id _
  | _, step _ rest, _, _ => Grading.Mem.whiskerLeft' (mem_sufθi q rest _ _)

/-- **The map of a reduction followed by a suffix** is the map of the reduction with the suffix passing. -/
theorem sufTo_mapTo (q : List (GLetter Φ.n)) : ∀ {x : List (GLetter Φ.n)} (P : SPath Φ x)
    (x' : List (GLetter Φ.n)) (hx : x' = x ++ q) (y : List (GLetter Φ.n)) (h : P.last = y)
    (y' : List (GLetter Φ.n)) (hy : y' = y ++ q) (h' : (P.sufTo q x' hx).last = y'),
    (P.sufTo q x' hx).mapTo Rs h' ≫ P.sufθ Rs q x' hx ▷ (strS ltr y').V ≫
        (P.obj Rs).X ◁ (eqToHom (congrArg (fun l => (strS ltr l).V) hy) ≫ splitE ltr y q) =
      eqToHom (congrArg (fun l => (strS ltr l).V) hx) ≫ splitE ltr x q ≫ P.mapTo Rs h ▷ (strS ltr q).V ≫
        (α_ _ _ _).hom
  | _, done x, x', hx, y, h, y', hy, h' => by
    subst hx; subst h; subst hy
    show ((λ_ (strS ltr (x ++ q)).V).inv ≫ 𝟙_ C ◁ eqToHom (rfl : (strS ltr (x ++ q)).V = _)) ≫
        (𝟙 (𝟙_ C)) ▷ (strS ltr (x ++ q)).V ≫
          𝟙_ C ◁ (eqToHom (rfl : (strS ltr (x ++ q)).V = _) ≫ splitE ltr x q) =
      eqToHom (rfl : (strS ltr (x ++ q)).V = _) ≫ splitE ltr x q ≫
        ((λ_ (strS ltr x).V).inv ≫ 𝟙_ C ◁ eqToHom (rfl : (strS ltr x).V = _)) ▷ (strS ltr q).V ≫
          (α_ _ _ _).hom
    simp only [eqToHom_refl, whiskerLeft_id, Category.comp_id, Category.id_comp, id_whiskerRight]
    exact suf_done_aux (splitE ltr x q)
  | _, step s rest, x', hx, y, h, y', hy, h' => by
    subst hx; subst h; subst hy
    have ih := sufTo_mapTo q rest _ (by simp only [StepD.out, List.append_assoc]) rest.last rfl _ rfl h'
    have ms := StepD.map_suf Rs q s
    erw [mapTo_step]
    simp only [eqToHom_refl, Category.id_comp] at ih ms ⊢
    have e : (step s rest).mapTo Rs (rfl : (step s rest).last = rest.last) =
        s.map Rs ≫ (s.obj Rs).X ◁ rest.mapTo Rs rfl ≫ (α_ _ _ _).inv := mapTo_step Rs s rest rfl
    erw [e]
    rw [← Category.assoc (eqToHom _) (splitE ltr s.out q)] at ih
    exact suf_comp_aux _ _ _ _ _ _ _ _ ms ih

/-- The suffix comparison followed by its inverse is the identity. -/
theorem sufθ_hom_inv (q : List (GLetter Φ.n)) : ∀ {x : List (GLetter Φ.n)} (P : SPath Φ x)
    (x' : List (GLetter Φ.n)) (hx : x' = x ++ q), P.sufθ Rs q x' hx ≫ P.sufθi Rs q x' hx = 𝟙 _
  | _, done _, _, _ => Category.comp_id _
  | _, step s rest, _, _ => by
    show _ ◁ _ ≫ _ ◁ _ = _
    erw [← whiskerLeft_comp, sufθ_hom_inv q rest, whiskerLeft_id]
    rfl

/-- The adjoint of the suffix map `sufθi` is the reverse suffix map. -/
theorem adjoint_sufθi (q : List (GLetter Φ.n)) : ∀ {x : List (GLetter Φ.n)} (P : SPath Φ x)
    (x' : List (GLetter Φ.n)) (hx : x' = x ++ q), d.adjoint (P.sufθi Rs q x' hx) = P.sufθ Rs q x' hx
  | _, done _, _, _ => d.adjoint_id _
  | _, step s rest, _, _ => by
    show d.adjoint (_ ◁ _) = _ ◁ _
    rw [d.adjoint_whiskerLeft]
    exact congrArg _ (adjoint_sufθi q rest _ _)

/-- The map of a reduction followed by a suffix, solved. -/
theorem sufTo_mapTo' (q : List (GLetter Φ.n)) {x y : List (GLetter Φ.n)} (P : SPath Φ x) (h : P.last = y)
    (h' : (P.sufTo q (x ++ q) rfl).last = y ++ q) :
    (P.sufTo q (x ++ q) rfl).mapTo Rs h' = splitE ltr x q ≫ P.mapTo Rs h ▷ (strS ltr q).V ≫ (α_ _ _ _).hom ≫
      (P.obj Rs).X ◁ (splitS ltr y q).e.inv ≫ P.sufθi Rs q (x ++ q) rfl ▷ (strS ltr (y ++ q)).V := by
  have e := sufTo_mapTo Rs q P (x ++ q) rfl y h (y ++ q) rfl h'
  simp only [eqToHom_refl, Category.id_comp] at e
  rw [← reassoc_of% e]
  simp only [Category.assoc, ← whiskerLeft_comp_assoc, Iso.hom_inv_id, whiskerLeft_id, Category.id_comp,
    ← comp_whiskerRight, sufθ_hom_inv, id_whiskerRight, Category.comp_id]

/-- **The comparison of two reductions is kept by a suffix** (Section 44, suffix closure). -/
theorem adm_suf (q : List (GLetter Φ.n)) {x y : List (GLetter Φ.n)} (H J : SPath Φ x) (hH : H.last = y)
    (hJ : J.last = y)
    (hadm : (strS ltr y).Adm (A := J.obj Rs) (B := H.obj Rs) (d.adjoint (J.mapTo Rs hJ) ≫ H.mapTo Rs hH))
    (hH' : (H.sufTo q (x ++ q) rfl).last = y ++ q) (hJ' : (J.sufTo q (x ++ q) rfl).last = y ++ q) :
    (strS ltr (y ++ q)).Adm (A := (J.sufTo q (x ++ q) rfl).obj Rs) (B := (H.sufTo q (x ++ q) rfl).obj Rs)
      (d.adjoint ((J.sufTo q (x ++ q) rfl).mapTo Rs hJ') ≫ (H.sufTo q (x ++ q) rfl).mapTo Rs hH') := by
  have hS := (splitS ltr y q).symm.adm (GStrand.Adm.suffix (strS ltr y) (strS ltr q) hadm)
  have h2 := GStrand.Adm.post (mem_sufθi Rs q H (x ++ q) rfl)
    (GStrand.Adm.pre (mem_sufθ Rs q J (x ++ q) rfl) hS)
  refine GStrand.Adm.congr ?_ h2
  rw [sufTo_mapTo' Rs q H hH hH', sufTo_mapTo' Rs q J hJ hJ']
  simp only [SIso.symm, Iso.symm_hom, Iso.symm_inv, d.adjoint_comp, d.adjoint_whiskerLeft,
    d.adjoint_whiskerRight, adjoint_sufθi, (splitS ltr x q).e_adj, Category.assoc]
  have e1 : d.adjoint (splitS ltr y q).e.inv = (splitS ltr y q).e.hom := by
    rw [← (splitS ltr y q).e_adj, d.adjoint_adjoint]
  rw [e1]
  simp only [splitE, Iso.inv_hom_id_assoc, d.adjoint_associator, comp_whiskerRight, Category.assoc]

end SPath

end SymPlGH.Decision.Spaces.Graded
