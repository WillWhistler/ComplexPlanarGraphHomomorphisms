module

public import SymPlGH.Decision.Compile.Bal.Graded.CutIdx
public import SymPlGH.Decision.Spaces.Graded.GComp
public import SymPlGH.Decision.Spaces.Graded.GDec

/-!
# Closed classes of maps and the maps of graded data

See Section 44. A class of maps of a monoidal dagger category closed under composition,
identities, linear combinations, adjoints, tensor products and the coherence maps (`DagClosed`) contains every map
built from maps of the class by these operations. For graded data whose cups `d_s`, second cups `c_s`, presenting maps
of the wraps of the unit and of the letters, rule maps `R : u → B_r v`, presenting maps of the objects `B_r` and `A_Z`,
embeddings `e_Z` and bridges `a_i` lie in the class, the following lie in the class:

* the strands of strings (`StrandIn`: the cup, the evaluation and the presenting maps of the presented wraps), the
  slides, the wraps of maps (`wrapO`) and the unbending along a strand;
* the regroupings of concatenations (`splitS`), the maps of the steps and of the reductions (`SPath.map`, `mapTo`) and
  the presenting maps of the objects of the reductions (Section 44);
* the normal shapes of mixed words (`nmap`, Section 44) and the presenting maps of their objects (`nobj`);
* the presenting maps of the flat presentations (`nestP`, `flatW`, `flatNobj`, `flatPath`, `flatPv`);
* the words read through their letters (`phiW`), and the insertions of the bridges at a join (`ins`), at all inner
  joins (`JI`) and at the two ends (`ambG`) (Section 44).
-/

@[expose] public section

noncomputable section

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Compile.Bal.OddCol

open CategoryTheory MonoidalCategory
open SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Words SymPlGH.Decision.Spaces.Graded
open SymPlGH.Decision.Compile.Bal.Graded

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}

/-! ### Closed classes of maps -/

/-- **A class of maps of a monoidal dagger category closed under its operations**: compositions, identities, linear
combinations, adjoints, tensor products and the coherence maps. -/
structure DagClosed (d : MonoidalDagger C) (P : ∀ {X Y : C}, (X ⟶ Y) → Prop) : Prop where
  comp : ∀ {X Y Z : C} {φ : X ⟶ Y} {χ : Y ⟶ Z}, P φ → P χ → P (φ ≫ χ)
  id : ∀ X : C, P (𝟙 X)
  add : ∀ {X Y : C} {φ χ : X ⟶ Y}, P φ → P χ → P (φ + χ)
  smul : ∀ {X Y : C} {φ : X ⟶ Y} (c : ℂ), P φ → P (c • φ)
  zero : ∀ {X Y : C}, P (0 : X ⟶ Y)
  adjoint : ∀ {X Y : C} {φ : X ⟶ Y}, P φ → P (d.adjoint φ)
  tensor : ∀ {X Y X' Y' : C} {φ : X ⟶ Y} {χ : X' ⟶ Y'}, P φ → P χ → P (φ ⊗ₘ χ)
  associator : ∀ X Y Z : C, P (α_ X Y Z).hom
  leftUnitor : ∀ X : C, P (λ_ X).hom
  rightUnitor : ∀ X : C, P (ρ_ X).hom

namespace DagClosed

variable {P : ∀ {X Y : C}, (X ⟶ Y) → Prop} (hP : DagClosed d P)
include hP

/-- The property is closed under left whiskering. -/
theorem whiskerLeft (Z : C) {X Y : C} {φ : X ⟶ Y} (h : P φ) : P (Z ◁ φ) := by
  rw [← MonoidalCategory.id_tensorHom]
  exact hP.tensor (hP.id Z) h

/-- The property is closed under right whiskering. -/
theorem whiskerRight {X Y : C} {φ : X ⟶ Y} (h : P φ) (Z : C) : P (φ ▷ Z) := by
  rw [← MonoidalCategory.tensorHom_id]
  exact hP.tensor h (hP.id Z)

/-- The inverse associator has the property. -/
theorem associator_inv (X Y Z : C) : P (α_ X Y Z).inv := by
  rw [← d.adjoint_associator]
  exact hP.adjoint (hP.associator X Y Z)

/-- The inverse left unitor has the property. -/
theorem leftUnitor_inv (X : C) : P (λ_ X).inv := by
  rw [← d.adjoint_leftUnitor]
  exact hP.adjoint (hP.leftUnitor X)

/-- The inverse right unitor has the property. -/
theorem rightUnitor_inv (X : C) : P (ρ_ X).inv := by
  rw [← d.adjoint_rightUnitor]
  exact hP.adjoint (hP.rightUnitor X)

/-- Identifications between equal objects have the property. -/
theorem eqToHom {X Y : C} (h : X = Y) : P (eqToHom h) := by
  subst h
  rw [eqToHom_refl]
  exact hP.id X

/-- The property is closed under finite sums. -/
theorem sum {X Y : C} {ι : Type*} (s : Finset ι) {φ : ι → (X ⟶ Y)} (h : ∀ i ∈ s, P (φ i)) :
    P (∑ i ∈ s, φ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact hP.zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact hP.add (h a (Finset.mem_insert_self a s)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

end DagClosed

/-- Closes a goal `P f` for a map `f` built by the operations of the category from maps for which a hypothesis is in
the context. -/
local macro "dag_close " h:term : tactic => `(tactic| repeat' (first
  | assumption
  | exact DagClosed.id $h _
  | exact DagClosed.associator $h _ _ _
  | exact DagClosed.associator_inv $h _ _ _
  | exact DagClosed.leftUnitor $h _
  | exact DagClosed.leftUnitor_inv $h _
  | exact DagClosed.rightUnitor $h _
  | exact DagClosed.rightUnitor_inv $h _
  | exact DagClosed.zero $h
  | exact DagClosed.eqToHom $h _
  | apply DagClosed.comp $h
  | apply DagClosed.whiskerLeft $h
  | apply DagClosed.whiskerRight $h
  | apply DagClosed.tensor $h
  | apply DagClosed.adjoint $h
  | apply DagClosed.add $h
  | apply DagClosed.smul $h))

/-! ### Presented objects and strands -/

section Strands

variable {τ : Type} {L : τ → C} {T : WordCat L d}

/-- **The presenting maps of a presented object lie in the class.** -/
def SumIn (P : ∀ {X Y : C}, (X ⟶ Y) → Prop) (A : PObj T) : Prop := ∀ i, P (A.j i)

/-- **A strand whose maps lie in the class**: its cup, its evaluation, and the presenting maps of the presented wrap
of every presented object whose presenting maps lie in the class. -/
structure StrandIn (P : ∀ {X Y : C}, (X ⟶ Y) → Prop) (S : GStrand T) : Prop where
  c : P S.c
  ev : P S.ev
  wr : ∀ A : PObj T, SumIn P A → SumIn P (S.F A)

/-- **An isomorphism of strands whose unitary of the strand objects lies in the class**, with its inverse. -/
def SIsoIn (P : ∀ {X Y : C}, (X ⟶ Y) → Prop) {S S' : GStrand T} (σ : SIso S S') : Prop := P σ.e.hom ∧ P σ.e.inv

variable {P : ∀ {X Y : C}, (X ⟶ Y) → Prop} (hP : DagClosed d P)
include hP

/-- The presented object of a word has its summands in the class. -/
theorem sumIn_ofWord (Q : Word τ) : SumIn P (PObj.ofWord T Q) := fun _ => hP.id _

/-- If every summand map of two presented objects has the property, so does every summand map of
    their tensor. -/
theorem sumIn_tensor {A B : PObj T} (hA : SumIn P A) (hB : SumIn P B) : SumIn P (A.tensor B) :=
  fun p => hP.tensor (hA p.1) (hB p.2)

/-- Transporting a presented object along a unitary in the class keeps its summands in the class. -/
theorem sumIn_ofUnitary {B : PObj T} (hB : SumIn P B) {X : C} {e : X ⟶ B.X} (he : P e)
    (h₁ : e ≫ d.adjoint e = 𝟙 X) (h₂ : d.adjoint e ≫ e = 𝟙 B.X) : SumIn P (Pres.ofUnitary B e h₁ h₂).obj :=
  fun i => hP.comp he (hB i)

/-- The regrouping of the wrap through a product strand lies in the class. -/
theorem eProgram_in (S S' : GStrand T) (X : C) : P (GStrand.eP S S' X) := by
  unfold GStrand.eP
  dag_close hP

/-- **The unit strand.** -/
theorem strandIn_unit : StrandIn P (GStrand.unit T) where
  c := hP.leftUnitor_inv _
  ev := hP.leftUnitor _
  wr A hA := sumIn_ofUnitary hP hA (e := GStrand.uU A.X) (hP.comp (hP.leftUnitor _) (hP.rightUnitor _))
    (GStrand.uU_u A.X) (GStrand.uU_u' A.X)

/-- **The nested product of two strands.** -/
theorem strandIn_prod {S S' : GStrand T} (hS : StrandIn P S) (hS' : StrandIn P S') : StrandIn P (S.prod S') where
  c := by
    have := hS.c
    have := hS'.c
    show P (S.c ≫ S.V ◁ ((λ_ S.Vb).inv ≫ S'.c ▷ S.Vb) ≫ S.V ◁ (α_ _ _ _).hom ≫
      (α_ S.V S'.V (S'.Vb ⊗ S.Vb)).inv)
    dag_close hP
  ev := by
    have := hS.ev
    have := hS'.ev
    show P ((α_ _ _ _).hom ≫ S'.Vb ◁ ((α_ _ _ _).inv ≫ S.ev ▷ S'.V ≫ (λ_ _).hom) ≫ S'.ev)
    dag_close hP
  wr A hA := sumIn_ofUnitary hP (hS.wr _ (hS'.wr A hA)) (eProgram_in hP S S' A.X) (GStrand.eProgram_u S S' A.X)
    (GStrand.eProgram_u' S S' A.X)

/-- The slide of a strand whose evaluation lies in the class. -/
theorem slide_in {S : GStrand T} (hS : P S.ev) (A : C) : P (S.slide A) := by
  unfold GStrand.slide
  dag_close hP

/-- The wrap of a map by a strand whose evaluation lies in the class. -/
theorem wrapO_in {S : GStrand T} (hS : P S.ev) {X Y : C} (Z : C) {h : X ⟶ Z ⊗ Y} (hh : P h) :
    P (S.wrapO Z h) := by
  have := slide_in hP hS Z
  unfold GStrand.wrapO
  dag_close hP

/-- The unbending along a strand whose evaluation lies in the class. -/
theorem unbend_in {S : GStrand T} (hS : P S.ev) {A B : C} {h : A ⟶ B ⊗ (S.V ⊗ S.Vb)} (hh : P h) :
    P (S.unbend h) := by
  unfold GStrand.unbend
  dag_close hP

/-! The isomorphisms of strands built from the coherence maps. -/

/-- Strand isomorphisms in the class are closed under composition. -/
theorem sIsoIn_trans {S S' S'' : GStrand T} {σ : SIso S S'} {σ' : SIso S' S''} (h : SIsoIn P σ)
    (h' : SIsoIn P σ') : SIsoIn P (σ.trans σ') :=
  ⟨hP.comp h.1 h'.1, hP.comp h'.2 h.2⟩

/-- Strand isomorphisms in the class are closed under products on the left. -/
theorem sIsoIn_prodLeft (Q : GStrand T) {S S' : GStrand T} {σ : SIso S S'} (h : SIsoIn P σ) :
    SIsoIn P (SIso.prodLeft Q σ) :=
  ⟨hP.whiskerLeft _ h.1, hP.whiskerLeft _ h.2⟩

/-- The associator of strands is in the class. -/
theorem sIsoIn_assoc (S₁ S₂ S₃ : GStrand T) : SIsoIn P (SIso.assoc S₁ S₂ S₃) :=
  ⟨hP.associator_inv _ _ _, hP.associator _ _ _⟩

/-- The left unitor of a strand is in the class. -/
theorem sIsoIn_unitL (S : GStrand T) : SIsoIn P (SIso.unitL S) :=
  ⟨hP.leftUnitor_inv _, hP.leftUnitor _⟩

/-- The step of a rule lies in the class when the rule and the evaluation of the prefix strand do. -/
theorem stepS_in (r : RuleD T) (hR : P r.R) (S Q : GStrand T) (hS : P S.ev) : P (r.stepS S Q) := by
  have := slide_in hP hS r.B.X
  unfold RuleD.stepS
  dag_close hP

end Strands

/-! ### Grading letters and strings -/

section Letters

variable {κ Λ : Type} {R : κ → C} {D : Λ → C} {G : ∀ X Y : Word (Λ ⊕ κ), Set (real (gl R D) X ⟶ real (gl R D) Y)}
  {P : ∀ {X Y : C}, (X ⟶ Y) → Prop} (hP : DagClosed d P)
include hP

/-- The comparison of wraps of a grading letter whose cup lies in the class. -/
theorem mu_in (g : Grading d) (hc : P g.cup) (A B : C) : P (g.mu A B) := by
  unfold Grading.mu Grading.kap
  dag_close hP

/-- **The presented wraps of words** (Section 44): the presenting maps lie in the class when those of the wraps of
the unit and of the letters and the cup do. -/
theorem wp_in {τ : Type} {L : τ → C} {T : WordCat L d} {g : Grading d} (W : WrapData T g) (hW : W.Checks)
    (hc : P g.cup) (hU : ∀ i, P (W.unit.j i)) (hL : ∀ l i, P ((W.letter l).j i)) :
    ∀ (w : Word τ) (i : (W.wp hW w).1.ι), P ((W.wp hW w).1.j i)
  | .empty, i => hU i
  | .letter l, i => hL l i
  | .tensor w₁ w₂, i =>
    hP.comp (hP.adjoint (mu_in hP g hc _ _)) (hP.tensor (wp_in W hW hc hU hL w₁ i.1) (wp_in W hW hc hU hL w₂ i.2))

/-- **The wrap of a presented object by a grading letter**, summand by summand. -/
theorem sumIn_wrapP (a : GLet (d := d) G) (hc : P a.g.cup) (hU : ∀ i, P (a.W.unit.j i))
    (hL : ∀ l i, P ((a.W.letter l).j i)) {A : PObj (genWordCat d G)} (hA : SumIn P A) : SumIn P (a.wrapP A) :=
  fun q => hP.comp (hP.whiskerLeft _ (hP.whiskerRight (hA q.1) _)) (wp_in hP a.W a.hW hc hU hL (A.P q.1) q.2)

/-- **The strand of one grading letter** (Section 44). -/
theorem strandIn_letter (a : GLetS (d := d) G) (hc : P a.g.cup) (hcR : P a.cupR) (hU : ∀ i, P (a.W.unit.j i))
    (hL : ∀ l i, P ((a.W.letter l).j i)) : StrandIn P (GStrand.letter a) where
  c := hcR
  ev := hP.adjoint hc
  wr _ hA := sumIn_wrapP hP a.toGLet hc hU hL hA

variable {Φ : Factors} (ltr : GLetter Φ.n → GLetS (d := d) G)

/-- **The strand of a string**, the nested product of the strands of its letters. -/
theorem strandIn_strS (hl : ∀ x, StrandIn P (GStrand.letter (ltr x))) :
    ∀ w, StrandIn P (Spaces.Graded.strS ltr w)
  | [] => strandIn_unit hP
  | x :: w => strandIn_prod hP (hl x) (strandIn_strS hl w)

/-- **The regrouping of a concatenation** into the nested product. -/
theorem sIsoIn_splitS : ∀ x y : List (GLetter Φ.n), SIsoIn P (splitS ltr x y)
  | [], _ => sIsoIn_unitL hP _
  | _ :: x, y => sIsoIn_trans hP (sIsoIn_prodLeft hP _ (sIsoIn_splitS x y)) (sIsoIn_assoc hP _ _ _)

end Letters

/-! ### Reductions -/

section Paths

variable {κ Λ : Type} {R : κ → C} {D : Λ → C} {G : ∀ X Y : Word (Λ ⊕ κ), Set (real (gl R D) X ⟶ real (gl R D) Y)}
  {P : ∀ {X Y : C}, (X ⟶ Y) → Prop} (hP : DagClosed d P)
  {Φ : Factors} {ltr : GLetter Φ.n → GLetS (d := d) G} (Rs : GRules ltr)
include hP

/-- **The map of a step** (Section 44): `R` at the bare occurrence and `B_r` slid to the left of the prefix. -/
theorem stepMap_in (hl : ∀ x, StrandIn P (GStrand.letter (ltr x))) (hR : ∀ r h, P (Rs.R r h))
    {w : List (GLetter Φ.n)} (s : StepD Φ w) : P (s.map Rs) := by
  have h₁ : SIsoIn P s.ι₁ :=
    sIsoIn_trans hP (sIsoIn_splitS hP ltr _ _) (sIsoIn_prodLeft hP _ (sIsoIn_splitS hP ltr _ _))
  have h₂ : SIsoIn P s.ι₂ :=
    sIsoIn_trans hP (sIsoIn_splitS hP ltr _ _) (sIsoIn_prodLeft hP _ (sIsoIn_splitS hP ltr _ _))
  have hst := stepS_in hP (Rs.rd s.r s.h) (hR s.r s.h) (Spaces.Graded.strS ltr s.p) (Spaces.Graded.strS ltr s.q)
    (strandIn_strS hP ltr hl s.p).ev
  have h₁' := h₁.1
  have h₂' := h₂.2
  unfold StepD.map
  dag_close hP

/-- **The map of a reduction** (Lemma 44.1). -/
theorem sPathMap_in (hl : ∀ x, StrandIn P (GStrand.letter (ltr x))) (hR : ∀ r h, P (Rs.R r h)) :
    ∀ {w : List (GLetter Φ.n)} (Pa : SPath Φ w), P (Pa.map Rs)
  | _, .done _ => hP.leftUnitor_inv _
  | _, .step s rest =>
    hP.comp (stepMap_in hP Rs hl hR s)
      (hP.comp (hP.whiskerLeft _ (sPathMap_in hl hR rest)) (hP.associator_inv _ _ _))

/-- The map of a reduction into a given final string. -/
theorem mapTo_in (hl : ∀ x, StrandIn P (GStrand.letter (ltr x))) (hR : ∀ r h, P (Rs.R r h))
    {w w' : List (GLetter Φ.n)} (Pa : SPath Φ w) (h : Pa.last = w') : P (Pa.mapTo Rs h) :=
  hP.comp (sPathMap_in hP Rs hl hR Pa) (hP.whiskerLeft _ (hP.eqToHom _))

end Paths

/-! ### Normal shapes of mixed words -/

section Normal

variable {κ Λ : Type} {R : κ → C} {D : Λ → C} {G : ∀ X Y : Word (Λ ⊕ κ), Set (real (gl R D) X ⟶ real (gl R D) Y)}
  {P : ∀ {X Y : C}, (X ⟶ Y) → Prop} (hP : DagClosed d P)
  (gc : GradedChecks (d := d) G) (gi : GradedInputs G gc)
include hP

/-- **The normal shape of a product** (Section 44): `A'` slid to the left of the first string by the
slide isometry, then the
strings joined. -/
theorem sigmaN_in (hl : ∀ x, StrandIn P (GStrand.letter (gc.ltr x))) (A A' : PObj (genWordCat d G))
    (x x' : List (GLetter gc.Φ.n)) :
    P (sigmaN gc.ltr A A' x x') := by
  have h₁ := wrapO_in hP (strandIn_strS hP gc.ltr hl x).ev A'.X (hP.id (A'.X ⊗ (Spaces.Graded.strS gc.ltr x').V))
  have h₂ := (sIsoIn_splitS hP gc.ltr x x').2
  unfold sigmaN
  dag_close hP

/-- **The normal shape of a mixed word** `X → A_X x`. -/
theorem nmap_in (hl : ∀ x, StrandIn P (GStrand.letter (gc.ltr x))) (he : ∀ x, P (gi.e x)) :
    ∀ X : Word (Λ ⊕ MK gc gi), P (nmap gc gi X)
  | .empty => hP.leftUnitor_inv _
  | .letter (.inl _) => hP.rightUnitor_inv _
  | .letter (.inr (.inl _)) => hP.rightUnitor_inv _
  | .letter (.inr (.inr (.inl _))) => hP.comp (hP.rightUnitor_inv _) (hP.leftUnitor_inv _)
  | .letter (.inr (.inr (.inr x))) => he x
  | .tensor X Y => hP.comp (hP.tensor (nmap_in hl he X) (nmap_in hl he Y)) (sigmaN_in hP gc hl _ _ _ _)

end Normal

/-! ### Flat presentations -/

section Flat

variable {P : ∀ {X Y : C}, (X ⟶ Y) → Prop} (hP : DagClosed d P)
include hP

/-- The joining of right-nested words. -/
theorem appN_in {Lt : Type} (V : Lt → C) : ∀ (l₁ l₂ : List (Option Lt)) (h₁ : l₁ ≠ []) (h₂ : l₂ ≠ []),
    P (appN V l₁ l₂ h₁ h₂).hom
  | [], _, h, _ => absurd rfl h
  | _ :: _, [], _, h => absurd rfl h
  | [_], _ :: _, _, _ => hP.id _
  | _ :: z :: l, y :: m, _, _ =>
    hP.comp (hP.associator _ _ _) (hP.whiskerLeft _ (appN_in V (z :: l) (y :: m) (by simp) (by simp)))

/-- **The associator coherence of a word with the right-nested word on its leaves.** -/
theorem toNest_in {Lt : Type} (V : Lt → C) : ∀ W : Word Lt, P (toNest V W).hom
  | .empty => hP.id _
  | .letter _ => hP.id _
  | .tensor U W => hP.comp (hP.tensor (toNest_in V U) (toNest_in V W)) (appN_in hP V _ _ _ _)

variable {κ Λ : Type} {R : κ → C} {D : Λ → C} {G : ∀ X Y : Word (Λ ⊕ κ), Set (real (gl R D) X ⟶ real (gl R D) Y)}

/-- The presentation moved to the right-nested words. -/
theorem sumIn_nestP {Y : C} {p : Pres (genWordCat d G) Y} (hp : SumIn P p.obj) : SumIn P (nestP p).obj :=
  fun i => hP.comp (hp i) (toNest_in hP (gl R D) (p.P i))

variable {Φ : Factors} (ltr : GLetter Φ.n → GLetS (d := d) G)

/-- **The right-nested wrap along a string** of a presented object. -/
theorem sumIn_flatW (hc : ∀ x, P (ltr x).g.cup) (hU : ∀ x i, P ((ltr x).W.unit.j i))
    (hL : ∀ x l i, P (((ltr x).W.letter l).j i)) :
    ∀ (u : List (GLetter Φ.n)) {A : PObj (genWordCat d G)}, SumIn P A → SumIn P (flatW ltr u A).obj
  | [], _, hA => (strandIn_unit hP).wr _ hA
  | a :: u, A, hA => sumIn_ofUnitary hP
      (sumIn_wrapP hP (ltr a).toGLet (hc a) (hU a) (hL a) (sumIn_nestP hP (sumIn_flatW hc hU hL u hA)))
      (eProgram_in hP (GStrand.letter (ltr a)) (Spaces.Graded.strS ltr u) A.X) _ _

/-- **The flat presentation of the presentation of `V V̄`** of the strand of a string. -/
theorem sumIn_flatPv (hc : ∀ x, P (ltr x).g.cup) (hU : ∀ x i, P ((ltr x).W.unit.j i))
    (hL : ∀ x l i, P (((ltr x).W.letter l).j i)) (x : List (GLetter Φ.n)) :
    SumIn P (GradRd.flatPv ltr x).obj :=
  sumIn_ofUnitary hP (sumIn_flatW hP ltr hc hU hL x (sumIn_ofWord hP _))
    (hP.whiskerLeft _ (hP.leftUnitor_inv _)) _ _

/-- **The flat presentation of the object of a reduction.** -/
theorem sumIn_flatPath (hc : ∀ x, P (ltr x).g.cup) (hU : ∀ x i, P ((ltr x).W.unit.j i))
    (hL : ∀ x l i, P (((ltr x).W.letter l).j i)) (Rs : GRules ltr) (hB : ∀ r h, SumIn P (Rs.B r h)) :
    ∀ {w : List (GLetter Φ.n)} (Pa : SPath Φ w), SumIn P (GradRd.flatPath Rs Pa).obj
  | _, .done _ => sumIn_ofWord hP _
  | _, .step sd rest => sumIn_tensor hP (sumIn_flatW hP ltr hc hU hL sd.p (hB sd.r sd.h))
      (sumIn_flatPath hc hU hL Rs hB rest)

/-- **The flat presentation of the presented object of a word of input letters.** -/
theorem sumIn_flatNobj (gc : GradedChecks (d := d) G) (gi : GradedInputs G gc) (hc : ∀ x, P (gc.ltr x).g.cup)
    (hU : ∀ x i, P ((gc.ltr x).W.unit.j i)) (hL : ∀ x l i, P (((gc.ltr x).W.letter l).j i))
    (hA : ∀ x, SumIn P (gi.A x)) : ∀ es : List gi.ι, SumIn P (GradRd.flatNobj gc gi es).obj
  | [] => sumIn_ofWord hP _
  | [e] => hA e
  | e :: e' :: es => sumIn_tensor hP (hA e)
      (sumIn_flatW hP gc.ltr hc hU hL (gi.v e) (sumIn_flatNobj gc gi hc hU hL hA (e' :: es)))

end Flat

/-! ### Cuts and bridges -/

section Cuts

variable {P : ∀ {X Y : C}, (X ⟶ Y) → Prop} (hP : DagClosed d P)
  {κo Λo : Type} {Ro : κo → C} {Do : Λo → C}
include hP

/-- Joining the readings of two lists of letters. -/
theorem appL_in : ∀ w w' : List (Λo ⊕ κo), P (Cut.appL Ro Do w w')
  | [], _ => hP.leftUnitor _
  | _ :: w, w' => hP.comp (hP.associator _ _ _) (hP.whiskerLeft _ (appL_in w w'))

/-- **A word read through its letters.** -/
theorem phiW_in : ∀ X : Word (Λo ⊕ κo), P (Cut.phiW Ro Do X)
  | .empty => hP.id _
  | .letter _ => hP.rightUnitor_inv _
  | .tensor X Y => hP.comp (hP.tensor (phiW_in X) (phiW_in Y)) (appL_in hP _ _)

variable (br : Bridges d Ro Do)

/-- **The insertion of a bridge at a join** (Section 44). -/
theorem ins_in (ha : ∀ i, P (br.a i)) (w w' : List (Λo ⊕ κo)) (i j k : br.I) : P (Cut.ins br w w' i j k) := by
  have h₁ := hP.adjoint (appL_in hP (Ro := Ro) (Do := Do) w w')
  have h₂ := ha j
  unfold Cut.ins
  dag_close hP

/-- **All inner insertions** along a word with given end and inner indices (Section 44). -/
theorem JI_in (ha : ∀ i, P (br.a i)) :
    ∀ (w : List (Λo ⊕ κo)) (i k : br.I) (p : List br.I), P (GradRd.JI br w i k p)
  | [], _, _, _ => hP.id _
  | [_], _, _, _ => hP.id _
  | _ :: _ :: _, _, _, [] => hP.zero
  | x :: x' :: w, i, k, j :: p =>
    hP.comp (ins_in hP br ha [x] (x' :: w) i j k) (hP.whiskerLeft _ (JI_in ha (x' :: w) j k p))

/-- **The insertion of bridges at the two ends** (Section 44). -/
theorem ambG_in {X Di D'i Dk D'k : C} {ai : 𝟙_ C ⟶ Di ⊗ D'i} {ak : 𝟙_ C ⟶ Dk ⊗ D'k} (hai : P ai) (hak : P ak) :
    P (Cut.ambG (X := X) ai ak) := by
  unfold Cut.ambG
  dag_close hP

end Cuts

end SymPlGH.Decision.Compile.Bal.OddCol
