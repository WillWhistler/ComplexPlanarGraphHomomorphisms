module

public import SymPlGH.Decision.Spaces.Graded.TransportLetter
public import SymPlGH.Decision.Spaces.Graded.GPath

/-!
# Strands carried along a word functor

Section 44, the grade wires, their conjugations and the allowed maps. A strand of the target
corresponds to a strand of the source
(`GStrand.Corr`) when its objects are the partners of the source objects under names, its cups and evaluations are
carried, its scalar is the same, and its presented wraps of corresponding presented objects correspond. The unit
strand, the strand of a carried grading letter and the nested products of corresponding strands correspond
(`GStrand.Corr.unit`, `GStrand.Corr.letter`, `GStrand.Corr.prod`), and so the strands of strings of carried letters
correspond (`GStrand.Corr.strS`). At corresponding strands the presented strand objects correspond
(`GStrand.Corr.pv`), bending is carried (`GStrand.Corr.bend`) and admissibility is carried
(`GStrand.Adm.corr`).
-/

@[expose] public section

noncomputable section

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Spaces.Graded

open CategoryTheory MonoidalCategory SymPlGH.Decision.Spaces.Words SymPlGH.Decision.Spaces.Pair
open SymPlGH.Decision.Compile.Bal SymPlGH.Tensor.Symmetry PObj

universe u v u' v'

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}
  {C' : Type u'} [Category.{v'} C'] [MonoidalCategory C'] [Preadditive C'] [Linear ℂ C']
  [MonoidalPreadditive C'] [MonoidalLinear ℂ C'] {d' : MonoidalDagger C'}
  {Nm : Type} {V : Nm → C} {W : Nm → C'}
  {κ Λ : Type} {R : κ → C} {D : Λ → C} {R' : κ → C'} {D' : Λ → C'}
  {Ψ : WordFunctor d d' V W} {ix : Λ ⊕ κ → Nm} {hV : ∀ x, V (ix x) = gl R D x}
  {hW : ∀ x, W (ix x) = gl R' D' x} {G : ∀ X Y : Word (Λ ⊕ κ), Set (real (gl R D) X ⟶ real (gl R D) Y)}

/-- **Presentations through corresponding unitaries correspond**: the unitary of the target is the carried unitary
of the source. -/
def PObj.Corr.ofUnitary' {B : PObj (genWordCat d G)} {B' : PObj (genWordCat d' (mapGens Ψ ix hV hW G))}
    {b : NPair V W B.X B'.X} (cB : B'.Corr Ψ ix hV hW B b) {X : C} {X' : C'} (a : NPair V W X X') (e : X ⟶ B.X)
    (he he') (e' : X' ⟶ B'.X) (hee : e' = tm Ψ a b e) (he₁ he₁') :
    (Pres.ofUnitary B' e' he₁ he₁').obj.Corr Ψ ix hV hW (Pres.ofUnitary B e he he').obj a where
  e := cB.e
  hP := cB.hP
  hj i := by
    change (e' ≫ B'.j i) ≫ eqToHom (congrArg (real (gl R' D')) (cB.hP i)) =
      tm Ψ a (NPair.word V W ix hV hW (B.P (cB.e i))) (e ≫ B.j (cB.e i))
    rw [Category.assoc, hee]
    exact (congrArg (tm Ψ a b e ≫ ·) (cB.hj i)).trans (tm_comp _ _ _ _ _).symm
  hw := cB.hw

variable (Ψ ix hV hW G) in
/-- **Strands corresponding along the word functor**: the objects are the partners of the source objects under
names, the cup and the evaluation are carried, the scalar is the same, and the presented wraps of corresponding
presented objects correspond. -/
structure GStrand.Corr (S' : GStrand (genWordCat d' (mapGens Ψ ix hV hW G))) (S : GStrand (genWordCat d G)) where
  nV : NPair V W S.V S'.V
  nVb : NPair V W S.Vb S'.Vb
  c : S'.c = tm Ψ (NPair.unit V W) (nV.tensor nVb) S.c
  ev : S'.ev = tm Ψ (nVb.tensor nV) (NPair.unit V W) S.ev
  lam : S'.lam = S.lam
  F : ∀ {A : PObj (genWordCat d G)} {A' : PObj (genWordCat d' (mapGens Ψ ix hV hW G))} {an : NPair V W A.X A'.X},
    A'.Corr Ψ ix hV hW A an → (S'.F A').Corr Ψ ix hV hW (S.F A) (nV.tensor (an.tensor nVb))

namespace GStrand.Corr

variable {S : GStrand (genWordCat d G)} {S' : GStrand (genWordCat d' (mapGens Ψ ix hV hW G))}

/-- **The presented strand objects of corresponding strands correspond.** -/
def pv (cS : GStrand.Corr Ψ ix hV hW G S' S) : S'.pv.Corr Ψ ix hV hW S.pv (cS.nV.tensor cS.nVb) :=
  PObj.Corr.ofUnitary' (cS.F (PObj.Corr.ofWord .empty)) (cS.nV.tensor cS.nVb) _ _ _ _
    (by
      rw [NPair.word_empty, tm_whiskerLeft, tm_leftUnitor_inv]) _ _

/-- **Bending along corresponding strands is carried.** -/
theorem bend (cS : GStrand.Corr Ψ ix hV hW G S' S) {A B : C} {A' B' : C'} (an : NPair V W A A')
    (bn : NPair V W B B') (f : A ⊗ S.V ⟶ B ⊗ S.V) :
    S'.bend (tm Ψ (an.tensor cS.nV) (bn.tensor cS.nV) f) =
      tm Ψ an (bn.tensor (cS.nV.tensor cS.nVb)) (S.bend f) := by
  unfold GStrand.bend
  rw [tm_comp _ (an.tensor (NPair.unit V W)), tm_comp _ (an.tensor (cS.nV.tensor cS.nVb)),
    tm_comp _ ((an.tensor cS.nV).tensor cS.nVb), tm_comp _ ((bn.tensor cS.nV).tensor cS.nVb), tm_rightUnitor_inv,
    tm_whiskerLeft, ← cS.c, tm_associator_inv, tm_whiskerRight, tm_associator]

end GStrand.Corr

/-- **Admissibility is carried** along corresponding strands and presented objects. -/
theorem GStrand.Adm.corr {S : GStrand (genWordCat d G)} {S' : GStrand (genWordCat d' (mapGens Ψ ix hV hW G))}
    (cS : GStrand.Corr Ψ ix hV hW G S' S) {A B : PObj (genWordCat d G)}
    {A' B' : PObj (genWordCat d' (mapGens Ψ ix hV hW G))} {an : NPair V W A.X A'.X} {bn : NPair V W B.X B'.X}
    (cA : A'.Corr Ψ ix hV hW A an) (cB : B'.Corr Ψ ix hV hW B bn) {f : A.X ⊗ S.V ⟶ B.X ⊗ S.V} (hf : S.Adm f) :
    S'.Adm (A := A') (B := B') (tm Ψ (an.tensor cS.nV) (bn.tensor cS.nV) f) := by
  unfold GStrand.Adm at hf ⊢
  rw [cS.bend]
  exact Mem.corr cA (cB.tensor cS.pv) hf

namespace GStrand.Corr

/-- **The unit strands correspond.** -/
def unit : GStrand.Corr Ψ ix hV hW G (GStrand.unit _) (GStrand.unit _) where
  nV := NPair.unit V W
  nVb := NPair.unit V W
  c := (tm_leftUnitor_inv (NPair.unit V W)).symm
  ev := (tm_leftUnitor (NPair.unit V W)).symm
  lam := rfl
  F {A A' an} cA := PObj.Corr.ofUnitary' cA ((NPair.unit V W).tensor (an.tensor (NPair.unit V W)))
    (GStrand.uU A.X) (GStrand.uU_u A.X) (GStrand.uU_u' A.X) (GStrand.uU A'.X)
    (by
      unfold GStrand.uU
      rw [tm_comp _ (an.tensor (NPair.unit V W)), tm_leftUnitor, tm_rightUnitor])
    (GStrand.uU_u A'.X) (GStrand.uU_u' A'.X)

/-- **The strand of a carried grading letter corresponds** to the strand of the letter. -/
def letter (a : GLetS (d := d) G) {s' sb' : C'} (ns : NPair V W a.g.s s') (nsb : NPair V W a.g.sb sb') :
    GStrand.Corr Ψ ix hV hW G (GStrand.letter (a.mapW Ψ ix hV hW ns nsb)) (GStrand.letter a) where
  nV := ns
  nVb := nsb
  c := rfl
  ev := (tm_adjoint (NPair.unit V W) (nsb.tensor ns) a.g.cup).symm
  lam := rfl
  F cA := PObj.Corr.pres (PObj.Corr.wrapP a.toGLet ns nsb cA)

variable {S₁ S₂ : GStrand (genWordCat d G)} {S₁' S₂' : GStrand (genWordCat d' (mapGens Ψ ix hV hW G))}

/-- **The nested products of corresponding strands correspond.** -/
def prod (c₁ : GStrand.Corr Ψ ix hV hW G S₁' S₁) (c₂ : GStrand.Corr Ψ ix hV hW G S₂' S₂) :
    GStrand.Corr Ψ ix hV hW G (S₁'.prod S₂') (S₁.prod S₂) where
  nV := c₁.nV.tensor c₂.nV
  nVb := c₂.nVb.tensor c₁.nVb
  c := by
    show S₁'.c ≫ S₁'.V ◁ ((λ_ S₁'.Vb).inv ≫ S₂'.c ▷ S₁'.Vb) ≫ S₁'.V ◁ (α_ _ _ _).hom ≫
      (α_ S₁'.V S₂'.V (S₂'.Vb ⊗ S₁'.Vb)).inv = _
    rw [c₁.c, c₂.c]
    show _ = tm Ψ _ _ (S₁.c ≫ S₁.V ◁ ((λ_ S₁.Vb).inv ≫ S₂.c ▷ S₁.Vb) ≫ S₁.V ◁ (α_ _ _ _).hom ≫
      (α_ S₁.V S₂.V (S₂.Vb ⊗ S₁.Vb)).inv)
    rw [tm_comp _ (c₁.nV.tensor c₁.nVb), tm_comp _ (c₁.nV.tensor ((c₂.nV.tensor c₂.nVb).tensor c₁.nVb)),
      tm_comp _ (c₁.nV.tensor (c₂.nV.tensor (c₂.nVb.tensor c₁.nVb))), tm_whiskerLeft,
      tm_comp _ ((NPair.unit V W).tensor c₁.nVb), tm_leftUnitor_inv, tm_whiskerRight, tm_whiskerLeft,
      tm_associator, tm_associator_inv]
  ev := by
    show (α_ _ _ _).hom ≫ S₂'.Vb ◁ ((α_ _ _ _).inv ≫ S₁'.ev ▷ S₂'.V ≫ (λ_ _).hom) ≫ S₂'.ev = _
    rw [c₁.ev, c₂.ev]
    show _ = tm Ψ _ _ ((α_ _ _ _).hom ≫ S₂.Vb ◁ ((α_ _ _ _).inv ≫ S₁.ev ▷ S₂.V ≫ (λ_ _).hom) ≫ S₂.ev)
    rw [tm_comp _ (c₂.nVb.tensor (c₁.nVb.tensor (c₁.nV.tensor c₂.nV))), tm_comp _ (c₂.nVb.tensor c₂.nV),
      tm_associator, tm_whiskerLeft, tm_comp _ ((c₁.nVb.tensor c₁.nV).tensor c₂.nV),
      tm_comp _ ((NPair.unit V W).tensor c₂.nV), tm_associator_inv, tm_whiskerRight, tm_leftUnitor]
  lam := by
    show S₁'.lam * S₂'.lam = S₁.lam * S₂.lam
    rw [c₁.lam, c₂.lam]
  F {A A' an} cA := PObj.Corr.ofUnitary' (c₁.F (c₂.F cA))
    ((c₁.nV.tensor c₂.nV).tensor (an.tensor (c₂.nVb.tensor c₁.nVb))) (GStrand.eP S₁ S₂ A.X)
    (GStrand.eProgram_u S₁ S₂ A.X) (GStrand.eProgram_u' S₁ S₂ A.X) (GStrand.eP S₁' S₂' A'.X)
    (by
      unfold GStrand.eP
      rw [tm_comp _ (c₁.nV.tensor (c₂.nV.tensor (an.tensor (c₂.nVb.tensor c₁.nVb)))), tm_associator,
        tm_whiskerLeft, tm_comp _ (c₂.nV.tensor ((an.tensor c₂.nVb).tensor c₁.nVb)), tm_whiskerLeft,
        tm_associator_inv, tm_associator_inv])
    (GStrand.eProgram_u S₁' S₂' A'.X) (GStrand.eProgram_u' S₁' S₂' A'.X)

end GStrand.Corr

/-! ### The strands of strings of carried letters -/

section Strings

variable {Φ : Factors} (ltr : GLetter Φ.n → GLetS (d := d) G) (sN sbN : GLetter Φ.n → Nm)
  (hs : ∀ a, (ltr a).g.s = V (sN a)) (hsb : ∀ a, (ltr a).g.sb = V (sbN a))

/-- The name of the object `s` of a letter. -/
@[reducible] def ltrNs (a : GLetter Φ.n) : NPair V W (ltr a).g.s (W (sN a)) := ⟨.letter (sN a), hs a, rfl⟩

/-- The name of the object `s̄` of a letter. -/
@[reducible] def ltrNsb (a : GLetter Φ.n) : NPair V W (ltr a).g.sb (W (sbN a)) := ⟨.letter (sbN a), hsb a, rfl⟩

variable (Ψ ix hV hW) in
/-- **The carried letters.** -/
@[reducible] def ltrW (a : GLetter Φ.n) : GLetS (d := d') (mapGens Ψ ix hV hW G) :=
  (ltr a).mapW Ψ ix hV hW (ltrNs ltr sN hs a) (ltrNsb ltr sbN hsb a)

/-- **The strand of a string of carried letters corresponds** to the strand of the string. -/
def GStrand.Corr.strS : (w : List (GLetter Φ.n)) →
    GStrand.Corr Ψ ix hV hW G (strS (ltrW Ψ ix hV hW ltr sN sbN hs hsb) w) (strS ltr w)
  | [] => GStrand.Corr.unit
  | a :: w => (GStrand.Corr.letter (ltr a) (ltrNs ltr sN hs a) (ltrNsb ltr sbN hsb a)).prod (GStrand.Corr.strS w)

end Strings

end SymPlGH.Decision.Spaces.Graded
