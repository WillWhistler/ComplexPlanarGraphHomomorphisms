module

public import SymPlGH.Decision.Compile.Bal.OddCol.CarryBlocks
public import SymPlGH.Decision.Spaces.Graded.TransportChecks
public import SymPlGH.Decision.Spaces.Graded.TransportLetter

/-!
# Carried flat presentations (Section 44)

Section 44 (the wraps of the right-nested words, `B_r` slid along the strings, the objects
of the complete reductions and the presentation of `V V̄`), completeness direction. Along a word functor the
right-nesting coherences of the alphabet are carried to those of the target alphabet (`mapA_toNest`), and the flat
presentations of carried graded checks correspond to those of the source: the presentation moved to the right-nested
words (`nestPCorr`), the right-nested wrap along a string (`flatWCorr`), the presentation of `V V̄` (`flatPvCorr`) and
the flat presentation of the object of a reduction (`flatPathCorr`), with the names of the strands and of the objects
of the reductions.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Compile.Bal.OddCol

open CategoryTheory MonoidalCategory
open SymPlGH.Decision.Compile SymPlGH.Decision.Compile.Bal SymPlGH.Decision.Compile.Bal.Graded
open SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Words SymPlGH.Decision.Spaces.Pair
open SymPlGH.Decision.Spaces.Graded

universe u v u' v'

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}
  {C' : Type u'} [Category.{v'} C'] [MonoidalCategory C'] [Preadditive C'] [Linear ℂ C']
  [MonoidalPreadditive C'] [MonoidalLinear ℂ C'] {d' : MonoidalDagger C'}
  {Nm : Type} {V : Nm → C} {W : Nm → C'}
  {κ Λ : Type} {R : κ → C} {D : Λ → C} {R' : κ → C'} {D' : Λ → C'}
  {Ψ : WordFunctor d d' V W} {ix : Λ ⊕ κ → Nm} {hV : ∀ x, V (ix x) = gl R D x}
  {hW : ∀ x, W (ix x) = gl R' D' x}

/-! ### The right-nesting coherences are carried -/

/-- **The joining of right-nested words is carried** to the joining of the target alphabet. -/
theorem mapA_appN : ∀ (l₁ l₂ : List (Option (Λ ⊕ κ))) (h₁ : l₁ ≠ []) (h₂ : l₂ ≠ []),
    mapA Ψ ix hV hW (X := .tensor (rnest l₁) (rnest l₂)) (Y := rnest (l₁ ++ l₂)) (appN (gl R D) l₁ l₂ h₁ h₂).hom =
      (appN (gl R' D') l₁ l₂ h₁ h₂).hom
  | [], _, h, _ => absurd rfl h
  | _ :: _, [], _, h => absurd rfl h
  | [x], y :: m, _, _ => mapA_id (.tensor (leafO x) (rnest (y :: m)))
  | x :: z :: l, y :: m, _, _ => by
    have h0 : (appN (gl R D) (x :: z :: l) (y :: m) (by simp) (by simp)).hom =
        (α_ (real (gl R D) (leafO x)) (real (gl R D) (rnest (z :: l))) (real (gl R D) (rnest (y :: m)))).hom ≫
          (𝟙 (real (gl R D) (leafO x)) ⊗ₘ (appN (gl R D) (z :: l) (y :: m) (by simp) (by simp)).hom) := by
      rw [MonoidalCategory.id_tensorHom]; rfl
    have h1 : (appN (gl R' D') (x :: z :: l) (y :: m) (by simp) (by simp)).hom =
        (α_ (real (gl R' D') (leafO x)) (real (gl R' D') (rnest (z :: l)))
          (real (gl R' D') (rnest (y :: m)))).hom ≫
          (𝟙 (real (gl R' D') (leafO x)) ⊗ₘ (appN (gl R' D') (z :: l) (y :: m) (by simp) (by simp)).hom) := by
      rw [MonoidalCategory.id_tensorHom]; rfl
    have e1 := mapA_comp (Ψ := Ψ) (ix := ix) (hV := hV) (hW := hW)
      (X := .tensor (.tensor (leafO x) (rnest (z :: l))) (rnest (y :: m)))
      (Y := .tensor (leafO x) (.tensor (rnest (z :: l)) (rnest (y :: m))))
      (Z := .tensor (leafO x) (rnest (z :: l ++ y :: m)))
      (α_ (real (gl R D) (leafO x)) (real (gl R D) (rnest (z :: l))) (real (gl R D) (rnest (y :: m)))).hom
      (𝟙 (real (gl R D) (leafO x)) ⊗ₘ (appN (gl R D) (z :: l) (y :: m) (by simp) (by simp)).hom)
    have e2 := mapA_associator (Ψ := Ψ) (ix := ix) (hV := hV) (hW := hW) (leafO x) (rnest (z :: l))
      (rnest (y :: m))
    have e3 := mapA_tensor (Ψ := Ψ) (ix := ix) (hV := hV) (hW := hW) (X := leafO x) (Y := leafO x)
      (X' := .tensor (rnest (z :: l)) (rnest (y :: m))) (Y' := rnest (z :: l ++ y :: m))
      (𝟙 (real (gl R D) (leafO x))) (appN (gl R D) (z :: l) (y :: m) (by simp) (by simp)).hom
    have e4 := mapA_id (Ψ := Ψ) (ix := ix) (hV := hV) (hW := hW) (leafO x)
    have e5 := mapA_appN (z :: l) (y :: m) (by simp) (by simp)
    rw [e4, e5] at e3
    rw [e2, e3] at e1
    rw [h0, h1]
    exact e1

/-- **The right-nesting coherence of a word is carried** to the coherence of the target alphabet. -/
theorem mapA_toNest : ∀ X : Word (Λ ⊕ κ),
    mapA Ψ ix hV hW (X := X) (Y := nest X) (toNest (gl R D) X).hom = (toNest (gl R' D') X).hom
  | .empty => mapA_id _
  | .letter _ => mapA_id _
  | .tensor U X => by
    have e1 := mapA_comp (Ψ := Ψ) (ix := ix) (hV := hV) (hW := hW) (X := .tensor U X)
      (Y := .tensor (nest U) (nest X)) (Z := rnest (leaves U ++ leaves X))
      ((toNest (gl R D) U).hom ⊗ₘ (toNest (gl R D) X).hom)
      (appN (gl R D) (leaves U) (leaves X) (leaves_ne U) (leaves_ne X)).hom
    have e2 := mapA_tensor (Ψ := Ψ) (ix := ix) (hV := hV) (hW := hW) (X := U) (Y := nest U) (X' := X)
      (Y' := nest X) (toNest (gl R D) U).hom (toNest (gl R D) X).hom
    rw [mapA_toNest U, mapA_toNest X] at e2
    rw [e2, mapA_appN] at e1
    exact e1

/-- The inverse right-nesting coherence of a word is carried. -/
theorem mapA_toNest_inv (X : Word (Λ ⊕ κ)) :
    mapA Ψ ix hV hW (X := nest X) (Y := X) (toNest (gl R D) X).inv = (toNest (gl R' D') X).inv := by
  rw [← adjoint_toNest, mapA_adjoint, mapA_toNest, adjoint_toNest]

/-! ### Corresponding flat presentations -/

variable {G : ∀ X Y : Word (Λ ⊕ κ), Set (real (gl R D) X ⟶ real (gl R D) Y)}

/-- The nesting identification commutes with transports along equalities of words. -/
theorem toNest_eqToHom {P Q : Word (Λ ⊕ κ)} (h : P = Q) :
    (toNest (gl R' D') P).hom ≫ eqToHom (congrArg (real (gl R' D')) (congrArg nest h)) =
      eqToHom (congrArg (real (gl R' D')) h) ≫ (toNest (gl R' D') Q).hom := by
  subst h
  simp

/-- **The presentations moved to the right-nested words correspond** when the presentations do. -/
def nestPCorr {Y : C} {Y' : C'} {p : Pres (genWordCat d G) Y}
    {p' : Pres (genWordCat d' (mapGens Ψ ix hV hW G)) Y'} {a : NPair V W Y Y'}
    (c : p'.obj.Corr Ψ ix hV hW p.obj a) : (nestP p').obj.Corr Ψ ix hV hW (nestP p).obj a where
  e := c.e
  hP i := congrArg nest (c.hP i)
  hj i := by
    change (p'.j i ≫ (toNest (gl R' D') (p'.P i)).hom) ≫
        eqToHom (congrArg (real (gl R' D')) (congrArg nest (c.hP i))) =
      tm Ψ a (NPair.word V W ix hV hW (nest (p.P (c.e i)))) (p.j (c.e i) ≫ (toNest (gl R D) (p.P (c.e i))).hom)
    rw [tm_comp _ (NPair.word V W ix hV hW (p.P (c.e i))), tm_word, mapA_toNest, Category.assoc,
      toNest_eqToHom (c.hP i), ← Category.assoc]
    exact congrArg (· ≫ (toNest (gl R' D') (p.P (c.e i))).hom) (c.hj i)
  hw := c.hw

section Strings

variable {Φ : Factors} (ltr : GLetter Φ.n → GLetS (d := d) G) (sN sbN : GLetter Φ.n → Nm)
  (hs : ∀ a, (ltr a).g.s = V (sN a)) (hsb : ∀ a, (ltr a).g.sb = V (sbN a))

/-- **The right-nested wraps along a string of carried letters correspond** to the right-nested wraps of the source,
with the names of the strands. -/
def flatWCorr : (u : List (GLetter Φ.n)) → {A : PObj (genWordCat d G)} →
    {A' : PObj (genWordCat d' (mapGens Ψ ix hV hW G))} → {an : NPair V W A.X A'.X} →
    A'.Corr Ψ ix hV hW A an →
    (flatW (ltrW Ψ ix hV hW ltr sN sbN hs hsb) u A').obj.Corr Ψ ix hV hW (flatW ltr u A).obj
      ((GStrand.Corr.strS ltr sN sbN hs hsb u).nV.tensor (an.tensor (GStrand.Corr.strS ltr sN sbN hs hsb u).nVb))
  | [], _, _, _, cA => GStrand.Corr.unit.F cA
  | a :: u, A, A', an, cA =>
    PObj.Corr.ofUnitary'
      ((GStrand.Corr.letter (Ψ := Ψ) (ix := ix) (hV := hV) (hW := hW) (ltr a) (ltrNs ltr sN hs a)
        (ltrNsb ltr sbN hsb a)).F (nestPCorr (flatWCorr u cA)))
      (((GStrand.Corr.letter (Ψ := Ψ) (ix := ix) (hV := hV) (hW := hW) (ltr a) (ltrNs ltr sN hs a)
          (ltrNsb ltr sbN hsb a)).nV.tensor (GStrand.Corr.strS ltr sN sbN hs hsb u).nV).tensor
        (an.tensor ((GStrand.Corr.strS ltr sN sbN hs hsb u).nVb.tensor
          (GStrand.Corr.letter (Ψ := Ψ) (ix := ix) (hV := hV) (hW := hW) (ltr a) (ltrNs ltr sN hs a)
            (ltrNsb ltr sbN hsb a)).nVb)))
      (GStrand.eP (GStrand.letter (ltr a)) (Spaces.Graded.strS ltr u) A.X) (GStrand.eProgram_u _ _ _)
      (GStrand.eProgram_u' _ _ _)
      (GStrand.eP (GStrand.letter (ltrW Ψ ix hV hW ltr sN sbN hs hsb a))
        (Spaces.Graded.strS (ltrW Ψ ix hV hW ltr sN sbN hs hsb) u) A'.X)
      (by
        unfold GStrand.eP
        rw [tm_comp _ ((GStrand.Corr.letter (Ψ := Ψ) (ix := ix) (hV := hV) (hW := hW) (ltr a) (ltrNs ltr sN hs a)
            (ltrNsb ltr sbN hsb a)).nV.tensor ((GStrand.Corr.strS ltr sN sbN hs hsb u).nV.tensor
            (an.tensor ((GStrand.Corr.strS ltr sN sbN hs hsb u).nVb.tensor
              (GStrand.Corr.letter (Ψ := Ψ) (ix := ix) (hV := hV) (hW := hW) (ltr a) (ltrNs ltr sN hs a)
                (ltrNsb ltr sbN hsb a)).nVb)))),
          tm_associator, tm_whiskerLeft,
          tm_comp _ ((GStrand.Corr.strS ltr sN sbN hs hsb u).nV.tensor
            ((an.tensor (GStrand.Corr.strS ltr sN sbN hs hsb u).nVb).tensor
              (GStrand.Corr.letter (Ψ := Ψ) (ix := ix) (hV := hV) (hW := hW) (ltr a) (ltrNs ltr sN hs a)
                (ltrNsb ltr sbN hsb a)).nVb)),
          tm_whiskerLeft, tm_associator_inv, tm_associator_inv])
      (GStrand.eProgram_u _ _ _) (GStrand.eProgram_u' _ _ _)

/-- **The presentations of `V V̄` of a string of carried letters correspond** to those of the source. -/
def flatPvCorr (x : List (GLetter Φ.n)) :
    (GradRd.flatPv (ltrW Ψ ix hV hW ltr sN sbN hs hsb) x).obj.Corr Ψ ix hV hW (GradRd.flatPv ltr x).obj
      ((GStrand.Corr.strS ltr sN sbN hs hsb x).nV.tensor (GStrand.Corr.strS ltr sN sbN hs hsb x).nVb) :=
  PObj.Corr.ofUnitary' (flatWCorr ltr sN sbN hs hsb x (PObj.Corr.ofWord .empty))
    ((GStrand.Corr.strS ltr sN sbN hs hsb x).nV.tensor (GStrand.Corr.strS ltr sN sbN hs hsb x).nVb) _ _ _ _
    (by rw [NPair.word_empty, tm_whiskerLeft, tm_leftUnitor_inv]) _ _

end Strings

/-- **The flat presentations of the objects of the reductions of carried graded checks correspond** to those of the
source, with the names of the objects of the reductions. -/
def flatPathCorr {gc : GradedChecks (d := d) G} (nc : ChecksNames V gc) :
    {w : List (GLetter gc.Φ.n)} → (P : SPath gc.Φ w) →
    (GradRd.flatPath (nc.rules Ψ ix hV hW) P).obj.Corr Ψ ix hV hW (GradRd.flatPath gc.Rs P).obj
      (nc.pathN Ψ ix hV hW P)
  | _, .done _ => PObj.Corr.ofWord .empty
  | _, .step sd rest => (flatWCorr gc.ltr nc.s nc.sb nc.hs nc.hsb sd.p
      (PObj.Corr.mapW Ψ ix hV hW (gc.Rs.B sd.r sd.h) (nc.nB sd.r sd.h))).tensor (flatPathCorr nc rest)

end SymPlGH.Decision.Compile.Bal.OddCol
