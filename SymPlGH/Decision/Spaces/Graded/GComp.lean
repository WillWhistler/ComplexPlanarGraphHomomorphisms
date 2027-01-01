module

public import SymPlGH.Decision.Spaces.Graded.GPath

/-!
# The comparison lemma

Lemma 44.1, the comparison lemma: if `f : X → Y` is admissible and `L, M` are complete reductions of `Y, X`
respectively, then `L f M^*` is admissible.

The proof is the text's induction on (length, inversion count) of the common string, with the local confluence of
two distinct first steps as a hypothesis (`LocalConf`: two reductions beginning with the two steps reach a common
string with an admissible comparison; it is supplied by the overlap tests and the disjoint case). At matching first
steps the conjugated map is admissible by rule application (`StepD.adm`), and the induction applies at the smaller
string; for distinct first steps the two choices are completed through the common string and the three comparisons
multiply, the intermediate isometries cancelling (`comparison`, `comparison_conj`).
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

variable {τ : Type} {L : τ → C} {T : WordCat L d}

/-- **Admissibility is kept by a presented object on the left.** -/
theorem Adm.whisker_obj (S : GStrand T) (Z : PObj T) {A B : PObj T} {f : A.X ⊗ S.V ⟶ B.X ⊗ S.V}
    (hf : S.Adm f) :
    S.Adm (A := Z.tensor A) (B := Z.tensor B) ((α_ Z.X A.X S.V).hom ≫ Z.X ◁ f ≫ (α_ Z.X B.X S.V).inv) := by
  unfold Adm at *
  have e : S.bend ((α_ Z.X A.X S.V).hom ≫ Z.X ◁ f ≫ (α_ Z.X B.X S.V).inv) =
      Z.X ◁ S.bend f ≫ (α_ Z.X B.X _).inv := by
    unfold bend; monoidal
  rw [e]
  exact (Grading.Mem.whiskerLeft' hf).comp (Grading.Mem.assoc_inv _ _ _)

/-- Admissibility is invariant under equality of maps. -/
theorem Adm.congr {S : GStrand T} {A B : PObj T} {f g : A.X ⊗ S.V ⟶ B.X ⊗ S.V} (e : f = g)
    (hg : S.Adm g) : S.Adm f := e ▸ hg

end GStrand

variable {κ Λ : Type} {R : κ → C} {D : Λ → C}
  {G : ∀ X Y : Word (Λ ⊕ κ), Set (real (gl R D) X ⟶ real (gl R D) Y)}
  {Φ : Factors} {ltr : GLetter Φ.n → GLetS (d := d) G} (Rs : GRules ltr)

namespace SPath

/-- Concatenation of reductions. -/
def append : {w : List (GLetter Φ.n)} → (P : SPath Φ w) → SPath Φ P.last → SPath Φ w
  | _, done _, Q => Q
  | _, step s rest, Q => step s (append rest Q)

/-- The final string of a concatenated reduction is the final string of the second part. -/
theorem append_last : ∀ {w : List (GLetter Φ.n)} (P : SPath Φ w) (Q : SPath Φ P.last),
    (P.append Q).last = Q.last
  | _, done _, _ => rfl
  | _, step _ rest, Q => append_last rest Q

/-- The regrouping of the objects of a concatenation. -/
def assocM : {w : List (GLetter Φ.n)} → (P : SPath Φ w) → (Q : SPath Φ P.last) →
    (P.obj Rs).X ⊗ (Q.obj Rs).X ⟶ ((P.append Q).obj Rs).X
  | _, done _, _ => (λ_ _).hom
  | _, step s rest, Q => (α_ _ _ _).hom ≫ (s.obj Rs).X ◁ assocM rest Q

/-- The associativity map of two consecutive paths is a member. -/
theorem mem_assocM : ∀ {w : List (GLetter Φ.n)} (P : SPath Φ w) (Q : SPath Φ P.last),
    Mem ((P.obj Rs).tensor (Q.obj Rs)) ((P.append Q).obj Rs) (P.assocM Rs Q)
  | _, done _, Q => Mem.leftUnitor (Q.obj Rs)
  | _, step _ rest, Q => (Mem.assoc _ _ _).comp (Grading.Mem.whiskerLeft' (mem_assocM rest Q))

/-- The map of a reduction into a given final string. -/
def mapTo {w w' : List (GLetter Φ.n)} (P : SPath Φ w) (h : P.last = w') :
    (strS ltr w).V ⟶ (P.obj Rs).X ⊗ (strS ltr w').V :=
  P.map Rs ≫ (P.obj Rs).X ◁ eqToHom (congrArg (fun x => (strS ltr x).V) h)

/-- The map of a reduction with a first step is the step map followed by the map of the rest. -/
theorem mapTo_step {w w' : List (GLetter Φ.n)} (s : StepD Φ w) (X : SPath Φ s.out)
    (h : (step s X).last = w') :
    (step s X).mapTo Rs h = s.map Rs ≫ (s.obj Rs).X ◁ X.mapTo Rs h ≫ (α_ _ _ _).inv := by
  subst h
  show (s.map Rs ≫ (s.obj Rs).X ◁ X.map Rs ≫ (α_ _ _ _).inv) ≫ _ ◁ eqToHom rfl =
    s.map Rs ≫ (s.obj Rs).X ◁ (X.map Rs ≫ _ ◁ eqToHom rfl) ≫ (α_ _ _ _).inv
  simp only [eqToHom_refl, whiskerLeft_id, Category.comp_id]

/-- The map of a concatenated reduction is the map of the first part followed by that of the
    second. -/
theorem append_map : ∀ {w : List (GLetter Φ.n)} (P : SPath Φ w) (Q : SPath Φ P.last),
    (P.append Q).mapTo Rs (append_last P Q) = P.map Rs ≫ (P.obj Rs).X ◁ Q.map Rs ≫ (α_ _ _ _).inv ≫
      P.assocM Rs Q ▷ (strS ltr Q.last).V
  | _, done w, Q => by
    show Q.map Rs ≫ _ ◁ eqToHom rfl = (λ_ _).inv ≫ 𝟙_ C ◁ Q.map Rs ≫ (α_ _ _ _).inv ≫ (λ_ _).hom ▷ _
    simp only [eqToHom_refl, whiskerLeft_id, Category.comp_id]
    monoidal
  | _, step s rest, Q => by
    have ih := append_map rest Q
    refine (mapTo_step Rs s (rest.append Q) _).trans ?_
    show s.map Rs ≫ (s.obj Rs).X ◁ (rest.append Q).mapTo Rs (append_last rest Q) ≫ (α_ _ _ _).inv =
      (s.map Rs ≫ (s.obj Rs).X ◁ rest.map Rs ≫ (α_ _ _ _).inv) ≫
        ((s.obj Rs).X ⊗ (rest.obj Rs).X) ◁ Q.map Rs ≫ (α_ _ _ _).inv ≫
          ((α_ _ _ _).hom ≫ (s.obj Rs).X ◁ rest.assocM Rs Q) ▷ (strS ltr Q.last).V
    rw [ih]
    monoidal

/-- The map of a reduction followed by its adjoint is its scale times the identity. -/
theorem mapTo_iso {w w' : List (GLetter Φ.n)} (P : SPath Φ w) (h : P.last = w') :
    P.mapTo Rs h ≫ d.adjoint (P.mapTo Rs h) = ((P.scal Rs : ℝ) : ℂ) • 𝟙 _ := by
  subst h
  simp only [mapTo, eqToHom_refl, whiskerLeft_id, Category.comp_id]
  exact P.map_iso Rs

/-- Conjugation by a reduction into a given final string. -/
theorem adm_conjTo (hN : Rs.NChecks) {w w' : List (GLetter Φ.n)} (P : SPath Φ w) (h : P.last = w')
    {A B₀ : PObj (genWordCat d G)} {f : A.X ⊗ (strS ltr w).V ⟶ B₀.X ⊗ (strS ltr w).V}
    (hf : (strS ltr w).Adm f) :
    (strS ltr w').Adm (A := A.tensor (P.obj Rs)) (B := B₀.tensor (P.obj Rs))
      ((α_ _ _ _).hom ≫ A.X ◁ d.adjoint (P.mapTo Rs h) ≫ f ≫ B₀.X ◁ P.mapTo Rs h ≫ (α_ _ _ _).inv) := by
  subst h
  simp only [mapTo, eqToHom_refl, whiskerLeft_id, Category.comp_id]
  exact P.adm_conj Rs hN hf

/-- Concatenation along an equality of strings. -/
def appendTo {w x : List (GLetter Φ.n)} (P : SPath Φ w) (h : P.last = x) (Q : SPath Φ x) : SPath Φ w :=
  P.append (castP h.symm Q)

/-- The final string of a reduction appended at its end is the final string of the appended part. -/
theorem appendTo_last {w x : List (GLetter Φ.n)} (P : SPath Φ w) (h : P.last = x) (Q : SPath Φ x) :
    (P.appendTo h Q).last = Q.last := by
  subst h; exact append_last P Q

/-- The regrouping of the objects of a concatenation along an equality of strings. -/
def assocTo {w x : List (GLetter Φ.n)} (P : SPath Φ w) (h : P.last = x) (Q : SPath Φ x) :
    (P.obj Rs).X ⊗ (Q.obj Rs).X ⟶ ((P.appendTo h Q).obj Rs).X := by
  subst h; exact P.assocM Rs Q

/-- The reassociation of an appended reduction is a map of the presented objects. -/
theorem mem_assocTo {w x : List (GLetter Φ.n)} (P : SPath Φ w) (h : P.last = x) (Q : SPath Φ x) :
    Mem ((P.obj Rs).tensor (Q.obj Rs)) ((P.appendTo h Q).obj Rs) (P.assocTo Rs h Q) := by
  subst h; exact P.mem_assocM Rs Q

/-- The map of an appended reduction is the map of the first part followed by that of the second. -/
theorem appendTo_mapTo {w x w' : List (GLetter Φ.n)} (P : SPath Φ w) (h : P.last = x) (Q : SPath Φ x)
    (hQ : Q.last = w') (h' : (P.appendTo h Q).last = w') :
    (P.appendTo h Q).mapTo Rs h' = P.mapTo Rs h ≫ (P.obj Rs).X ◁ Q.mapTo Rs hQ ≫ (α_ _ _ _).inv ≫
      P.assocTo Rs h Q ▷ (strS ltr w').V := by
  subst h hQ
  have e := append_map Rs P Q
  simp only [mapTo, eqToHom_refl, whiskerLeft_id, Category.comp_id] at e ⊢
  exact e

/-- Reduction does not increase the measure of a string. -/
theorem measure_rtg {a b : List (GLetter Φ.n)} (h : Relation.ReflTransGen Φ.Step a b) :
    Φ.measure b ≤ Φ.measure a := by
  induction h with
  | refl => exact le_rfl
  | tail _ hs ih => exact le_trans (le_of_lt (Φ.step_measure_lt hs)) ih

/-- Reduction keeps strings valid. -/
theorem valid_rtg {a b : List (GLetter Φ.n)} (h : Relation.ReflTransGen Φ.Step a b) (hv : Φ.Valid a) :
    Φ.Valid b := by
  induction h with
  | refl => exact hv
  | tail _ hs ih => exact Φ.step_valid hs ih

end SPath

open SPath

/-- **Local confluence of two distinct first steps** (Lemma 44.1: for disjoint occurrences both rules are
applied in the two orders, and for intersecting occurrences the two tested paths are used inside the common
context; in either case the local composites `H, J` have `H J^*` admissible). -/
def LocalConf : Prop :=
  ∀ (w : List (GLetter Φ.n)), Φ.Valid w → ∀ (s₁ s₂ : StepD Φ w), s₁ ≠ s₂ →
    ∃ (x : List (GLetter Φ.n)) (H : SPath Φ s₁.out) (J : SPath Φ s₂.out)
      (hH : (step s₁ H).last = x) (hJ : (step s₂ J).last = x),
      (strS ltr x).Adm (A := (step s₂ J).obj Rs) (B := (step s₁ H).obj Rs)
        (d.adjoint ((step s₂ J).mapTo Rs hJ) ≫ (step s₁ H).mapTo Rs hH)

/-- The comparison of two complete reductions of a string. -/
def CompAt (w : List (GLetter Φ.n)) : Prop :=
  Φ.Valid w → ∀ (L M : SPath Φ w) (w' : List (GLetter Φ.n)) (hL : L.last = w') (hM : M.last = w'),
    Φ.Irreducible w' →
      (strS ltr w').Adm (A := M.obj Rs) (B := L.obj Rs) (d.adjoint (M.mapTo Rs hM) ≫ L.mapTo Rs hL)

/-- **The comparison of an admissible map** from the comparison of reductions at the same string. -/
theorem comp_conj (hN : Rs.NChecks) {w : List (GLetter Φ.n)} (hc : CompAt Rs w) (hv : Φ.Valid w)
    (L M : SPath Φ w) (w' : List (GLetter Φ.n)) (hL : L.last = w') (hM : M.last = w')
    (hi : Φ.Irreducible w') {A B₀ : PObj (genWordCat d G)}
    {f : A.X ⊗ (strS ltr w).V ⟶ B₀.X ⊗ (strS ltr w).V} (hf : (strS ltr w).Adm f) :
    (strS ltr w').Adm (A := A.tensor (M.obj Rs)) (B := B₀.tensor (L.obj Rs))
      ((α_ _ _ _).hom ≫ A.X ◁ d.adjoint (M.mapTo Rs hM) ≫ f ≫ B₀.X ◁ L.mapTo Rs hL ≫ (α_ _ _ _).inv) := by
  have h1 := GStrand.Adm.whisker_obj (strS ltr w') A (hc hv L M w' hL hM hi)
  have h2 := SPath.adm_conjTo Rs hN L hL hf
  have h3 := (h1.comp h2).smul ((L.scal Rs : ℂ))⁻¹
  convert h3 using 1
  have hs : ((L.scal Rs : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (L.scal_pos Rs).ne'
  have hX : ((α_ A.X (M.obj Rs).X (strS ltr w').V).hom ≫
        A.X ◁ (d.adjoint (M.mapTo Rs hM) ≫ L.mapTo Rs hL) ≫ (α_ A.X (L.obj Rs).X (strS ltr w').V).inv) ≫
      (α_ A.X (L.obj Rs).X (strS ltr w').V).hom ≫ A.X ◁ d.adjoint (L.mapTo Rs hL) ≫ f ≫
        B₀.X ◁ L.mapTo Rs hL ≫ (α_ B₀.X (L.obj Rs).X (strS ltr w').V).inv =
      ((L.scal Rs : ℝ) : ℂ) • ((α_ A.X (M.obj Rs).X (strS ltr w').V).hom ≫
        A.X ◁ d.adjoint (M.mapTo Rs hM) ≫ f ≫ B₀.X ◁ L.mapTo Rs hL ≫
          (α_ B₀.X (L.obj Rs).X (strS ltr w').V).inv) := by
    simp only [Category.assoc, Iso.inv_hom_id_assoc, whiskerLeft_comp]
    rw [← whiskerLeft_comp_assoc A.X (L.mapTo Rs hL) (d.adjoint (L.mapTo Rs hL)), SPath.mapTo_iso]
    simp only [MonoidalLinear.whiskerLeft_smul, whiskerLeft_id, Linear.smul_comp, Linear.comp_smul,
      Category.id_comp]
  rw [hX, smul_smul, inv_mul_cancel₀ hs, one_smul]

/-- **Matching first steps** (Lemma 44.1: at matching first rule occurrences the preliminary slides
are absorbed into `f`,
the rule is applied to both ends, and induction follows). -/
theorem comp_matching (hN : Rs.NChecks) {w : List (GLetter Φ.n)} (hv : Φ.Valid w) (s : StepD Φ w)
    (hc : CompAt Rs s.out) (L' M' : SPath Φ s.out) (w' : List (GLetter Φ.n))
    (hL : (step s L').last = w') (hM : (step s M').last = w') (hi : Φ.Irreducible w') :
    (strS ltr w').Adm (A := (step s M').obj Rs) (B := (step s L').obj Rs)
      (d.adjoint ((step s M').mapTo Rs hM) ≫ (step s L').mapTo Rs hL) := by
  have hφ0 := s.adm Rs (A := ofWord _ .empty) (B₀ := ofWord _ .empty) (hN s.r s.h).1 (hN s.r s.h).2
    (GStrand.Adm.id (S := strS ltr w) (ofWord _ .empty))
  have hφ := GStrand.Adm.post (Mem.leftUnitor _) (GStrand.Adm.pre (Mem.leftUnitor (s.obj Rs)).adjoint hφ0)
  have hv' : Φ.Valid s.out := Φ.step_valid s.step hv
  have h := comp_conj Rs hN hc hv' L' M' w' hL hM hi hφ
  rw [mapTo_step, mapTo_step]
  refine GStrand.Adm.congr ?_ h
  erw [d.adjoint_comp, d.adjoint_comp, adjoint_assoc_inv, d.adjoint_whiskerLeft, d.adjoint_leftUnitor]
  simp only [StepD.conj]
  monoidal

/-- **The comparison lemma** (Lemma 44.1) for complete reductions of a valid string, from local confluence. -/
theorem comparison (hN : Rs.NChecks) (hLC : LocalConf Rs) : ∀ w : List (GLetter Φ.n), CompAt Rs w := by
  intro w
  induction w using (InvImage.wf Φ.measure wellFounded_lt).induction with
  | h w ih =>
  intro hv L M w' hL hM hi
  cases L with
  | done =>
    cases M with
    | done =>
      have e : (d.adjoint ((done w).mapTo Rs hM) ≫ (done w).mapTo Rs hL) = 𝟙 _ := by
        subst hL
        show d.adjoint ((λ_ (strS ltr w).V).inv ≫ 𝟙_ C ◁ eqToHom rfl) ≫
          (λ_ (strS ltr w).V).inv ≫ 𝟙_ C ◁ eqToHom rfl = 𝟙 _
        simp only [eqToHom_refl, whiskerLeft_id, Category.comp_id, adjoint_leftUnitor_inv, Iso.hom_inv_id]
      rw [e]
      exact GStrand.Adm.id _
    | step s _ =>
      exfalso
      have hL' : w = w' := hL
      subst hL'
      exact hi _ s.step
  | step s₁ L' =>
    cases M with
    | done =>
      exfalso
      have hM' : w = w' := hM
      subst hM'
      exact hi _ s₁.step
    | step s₂ M' =>
      by_cases hs : s₁ = s₂
      · subst hs
        exact comp_matching Rs hN hv s₁ (ih _ (Φ.step_measure_lt s₁.step)) L' M' w' hL hM hi
      · obtain ⟨x, H, J, hH, hJ, hadm⟩ := hLC w hv s₁ s₂ hs
        obtain ⟨Q, hQ⟩ := SPath.exists_complete x
        have hPi : (step s₁ (H.appendTo hH Q)).last = w' := by
          have e := Φ.reduce_unique hv hv rfl (rtg (step s₁ (H.appendTo hH Q))) (rtg (step s₁ L'))
            (by
              show Φ.Irreducible (H.appendTo hH Q).last
              rw [show (H.appendTo hH Q).last = Q.last from appendTo_last H hH Q]; exact hQ)
            (by rw [hL]; exact hi)
          exact e.trans hL
        have hPj : (step s₂ (J.appendTo hJ Q)).last = w' := by
          have e := Φ.reduce_unique hv hv rfl (rtg (step s₂ (J.appendTo hJ Q))) (rtg (step s₁ L'))
            (by
              show Φ.Irreducible (J.appendTo hJ Q).last
              rw [show (J.appendTo hJ Q).last = Q.last from appendTo_last J hJ Q]; exact hQ)
            (by rw [hL]; exact hi)
          exact e.trans hL
        have hQw : Q.last = w' := by
          have e : (step s₁ (H.appendTo hH Q)).last = Q.last := appendTo_last H hH Q
          exact e.symm.trans hPi
        have hxw : Φ.measure x < Φ.measure w := by
          have h1 := measure_rtg (rtg H)
          have h2 := Φ.step_measure_lt s₁.step
          have hx : H.last = x := hH
          rw [hx] at h1
          exact lt_of_le_of_lt h1 h2
        have hvx : Φ.Valid x := by
          have hx : (step s₁ H).last = x := hH
          exact hx ▸ valid_rtg (rtg (step s₁ H)) hv
        have hc := comp_conj Rs hN (ih x hxw) hvx Q Q w' hQw hQw hi hadm
        have hc' : (strS ltr w').Adm (A := (step s₂ (J.appendTo hJ Q)).obj Rs)
            (B := (step s₁ (H.appendTo hH Q)).obj Rs)
            (d.adjoint ((step s₂ (J.appendTo hJ Q)).mapTo Rs hPj) ≫
              (step s₁ (H.appendTo hH Q)).mapTo Rs hPi) := by
          refine GStrand.Adm.congr ?_ (GStrand.Adm.post (mem_assocTo Rs (step s₁ H) hH Q)
            (GStrand.Adm.pre (mem_assocTo Rs (step s₂ J) hJ Q).adjoint hc))
          change d.adjoint (((step s₂ J).appendTo hJ Q).mapTo Rs hPj) ≫
            ((step s₁ H).appendTo hH Q).mapTo Rs hPi = _
          rw [appendTo_mapTo Rs (step s₁ H) hH Q hQw hPi, appendTo_mapTo Rs (step s₂ J) hJ Q hQw hPj]
          simp only [d.adjoint_comp, d.adjoint_whiskerLeft, d.adjoint_whiskerRight, adjoint_assoc_inv]
          monoidal
        have ha := comp_matching Rs hN hv s₁ (ih _ (Φ.step_measure_lt s₁.step)) L' (H.appendTo hH Q) w'
          hL hPi hi
        have hb := comp_matching Rs hN hv s₂ (ih _ (Φ.step_measure_lt s₂.step)) (J.appendTo hJ Q) M' w'
          hPj hM hi
        have hall := ((hb.comp hc').comp ha).smul
          ((((step s₂ (J.appendTo hJ Q)).scal Rs * (step s₁ (H.appendTo hH Q)).scal Rs : ℝ) : ℂ))⁻¹
        refine GStrand.Adm.congr ?_ hall
        have hs1 := (step s₂ (J.appendTo hJ Q)).scal_pos Rs
        have hs2 := (step s₁ (H.appendTo hH Q)).scal_pos Rs
        have hne : ((((step s₂ (J.appendTo hJ Q)).scal Rs * (step s₁ (H.appendTo hH Q)).scal Rs : ℝ) : ℂ))
            ≠ 0 := by exact_mod_cast (mul_pos hs1 hs2).ne'
        rw [eq_comm, inv_smul_eq_iff₀ hne]
        simp only [Category.assoc]
        rw [← Category.assoc ((step s₂ (J.appendTo hJ Q)).mapTo Rs hPj), mapTo_iso,
          Linear.smul_comp, Category.id_comp, Linear.comp_smul,
          ← Category.assoc ((step s₁ (H.appendTo hH Q)).mapTo Rs hPi), mapTo_iso,
          Linear.smul_comp, Category.id_comp, Linear.comp_smul, smul_smul]
        push_cast
        ring_nf

end SymPlGH.Decision.Spaces.Graded
