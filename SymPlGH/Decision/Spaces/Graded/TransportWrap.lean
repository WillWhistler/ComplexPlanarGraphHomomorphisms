module

public import SymPlGH.Decision.Spaces.Graded.TransportPres

/-!
# Grading letters and their wraps carried along a word functor

See Section 44. A grading letter whose objects `s`, `s̄` are named is carried along the word functor
(`Grading.mapW`): the partners of `s`, `s̄`, the carried cup and the same scalar. The wrap of a named object is named
by the wrap of its name (`NPair.wrap`), and the wraps of maps, the contraction of the middle pair, the comparison and
the outside actions are carried to those of the carried letter (`Grading.mapW_Fm`, `Grading.mapW_kap`,
`Grading.mapW_mu`, `Grading.mapW_rho`, `Grading.mapW_ell`). The presentation of the wrap of a product from
corresponding presentations of the wraps of the factors corresponds to the source one (`PObj.Corr.presTensor`). The
presentations of the wraps of the unit and of the letters are carried (`WrapData.mapW`) with their checks
(`WrapData.Checks.mapW`), and then the presented wrap of every word corresponds to the source one
(`WrapData.wpCorr`).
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

/-! ### The carried grading letter -/

section Grading

variable (Ψ : WordFunctor d d' V W) (g : Grading d) {s' sb' : C'} (ns : NPair V W g.s s')
  (nsb : NPair V W g.sb sb')

/-- **A grading letter carried along the word functor**, at named partners of its objects: the carried cup and the
same scalar. -/
@[reducible] def Grading.mapW : Grading d' where
  s := s'
  sb := sb'
  cup := tm Ψ (NPair.unit V W) (nsb.tensor ns) g.cup
  lam := g.lam
  lam_pos := g.lam_pos
  cup_iso := by rw [← tm_adjoint, ← tm_comp, g.cup_iso, tm_smul, tm_id]

variable {g}

/-- The wrap of a named object is named by the wrap of its name. -/
@[reducible] def NPair.wrap {A : C} {A' : C'} (a : NPair V W A A') :
    NPair V W (g.F A) ((g.mapW Ψ ns nsb).F A') :=
  ns.tensor (a.tensor nsb)

variable {Ψ}

/-- Transport carries the wrap of a map to the transported wrap. -/
theorem Grading.mapW_Fm {A B : C} {A' B' : C'} (a : NPair V W A A') (b : NPair V W B B') (f : A ⟶ B) :
    tm Ψ (NPair.wrap Ψ ns nsb a) (NPair.wrap Ψ ns nsb b) (g.Fm f) = (g.mapW Ψ ns nsb).Fm (tm Ψ a b f) := by
  unfold Grading.Fm
  rw [tm_whiskerLeft, tm_whiskerRight]

/-- The transferred map `kap` is the map `kap` of the carried grading. -/
theorem Grading.mapW_kap {X Y : C} {X' Y' : C'} (x : NPair V W X X') (y : NPair V W Y Y') :
    tm Ψ ((x.tensor nsb).tensor (ns.tensor y)) (x.tensor y) (g.kap X Y) = (g.mapW Ψ ns nsb).kap X' Y' := by
  unfold Grading.kap
  rw [tm_comp _ (x.tensor (nsb.tensor (ns.tensor y))), tm_associator, tm_whiskerLeft,
    tm_comp _ ((nsb.tensor ns).tensor y), tm_associator_inv, tm_comp _ ((NPair.unit V W).tensor y),
    tm_whiskerRight, tm_adjoint, tm_leftUnitor]

/-- The transferred map `mu` is the map `mu` of the carried grading. -/
theorem Grading.mapW_mu {A B : C} {A' B' : C'} (a : NPair V W A A') (b : NPair V W B B') :
    tm Ψ ((NPair.wrap Ψ ns nsb a).tensor (NPair.wrap Ψ ns nsb b)) (NPair.wrap Ψ ns nsb (a.tensor b)) (g.mu A B) =
      (g.mapW Ψ ns nsb).mu A' B' := by
  unfold Grading.mu
  rw [tm_comp _ (ns.tensor ((a.tensor nsb).tensor (ns.tensor (b.tensor nsb)))), tm_associator, tm_whiskerLeft,
    tm_comp _ (a.tensor (b.tensor nsb)), Grading.mapW_kap, tm_associator_inv]

/-- Transport carries the right structure map of the wrap to the transported one. -/
theorem Grading.mapW_rho {A : C} {A' : C'} (a : NPair V W A A') :
    tm Ψ ((NPair.wrap Ψ ns nsb a).tensor (NPair.wrap Ψ ns nsb (NPair.unit V W))) (NPair.wrap Ψ ns nsb a)
      (g.rho A) = (g.mapW Ψ ns nsb).rho A' := by
  unfold Grading.rho
  rw [tm_comp _ (NPair.wrap Ψ ns nsb (a.tensor (NPair.unit V W))), Grading.mapW_mu, Grading.mapW_Fm,
    tm_rightUnitor]

/-- Transport carries the left structure map of the wrap to the transported one. -/
theorem Grading.mapW_ell {B : C} {B' : C'} (b : NPair V W B B') :
    tm Ψ ((NPair.wrap Ψ ns nsb (NPair.unit V W)).tensor (NPair.wrap Ψ ns nsb b)) (NPair.wrap Ψ ns nsb b)
      (g.ell B) = (g.mapW Ψ ns nsb).ell B' := by
  unfold Grading.ell
  rw [tm_comp _ (NPair.wrap Ψ ns nsb ((NPair.unit V W).tensor b)), Grading.mapW_mu, Grading.mapW_Fm,
    tm_leftUnitor]

end Grading

/-! ### The presentation of the wrap of a product -/

section PresTensor

variable {Ψ : WordFunctor d d' V W} {ix : Λ ⊕ κ → Nm} {hV : ∀ x, V (ix x) = gl R D x}
  {hW : ∀ x, W (ix x) = gl R' D' x} {G : ∀ X Y : Word (Λ ⊕ κ), Set (real (gl R D) X ⟶ real (gl R D) Y)}
  {g : Grading d} {s' sb' : C'} {ns : NPair V W g.s s'} {nsb : NPair V W g.sb sb'}

/-- **The presentation of the wrap of a product corresponds** to the source one when the presentations of the wraps
of the factors do. -/
def PObj.Corr.presTensor {A B : C} {A' B' : C'} (a : NPair V W A A') (b : NPair V W B B')
    {pA : Pres (genWordCat d G) (g.F A)} {pB : Pres (genWordCat d G) (g.F B)}
    {pA' : Pres (genWordCat d' (mapGens Ψ ix hV hW G)) ((g.mapW Ψ ns nsb).F A')}
    {pB' : Pres (genWordCat d' (mapGens Ψ ix hV hW G)) ((g.mapW Ψ ns nsb).F B')}
    (cA : pA'.obj.Corr Ψ ix hV hW pA.obj (NPair.wrap Ψ ns nsb a))
    (cB : pB'.obj.Corr Ψ ix hV hW pB.obj (NPair.wrap Ψ ns nsb b)) (h h') :
    ((g.mapW Ψ ns nsb).presTensor pA' pB' h').obj.Corr Ψ ix hV hW (g.presTensor pA pB h).obj
      (NPair.wrap Ψ ns nsb (a.tensor b)) where
  e := cA.e.prodCongr cB.e
  hP p := congrArg₂ Word.tensor (cA.hP p.1) (cB.hP p.2)
  hj p := by
    change (d'.adjoint ((g.mapW Ψ ns nsb).mu A' B') ≫ (pA'.j p.1 ⊗ₘ pB'.j p.2)) ≫
        eqToHom (congrArg₂ (· ⊗ ·) (congrArg (real (gl R' D')) (cA.hP p.1))
          (congrArg (real (gl R' D')) (cB.hP p.2))) =
      tm Ψ (NPair.wrap Ψ ns nsb (a.tensor b))
        ((NPair.word V W ix hV hW (pA.P (cA.e p.1))).tensor (NPair.word V W ix hV hW (pB.P (cB.e p.2))))
        (d.adjoint (g.mu A B) ≫ (pA.j (cA.e p.1) ⊗ₘ pB.j (cB.e p.2)))
    rw [tm_comp _ ((NPair.wrap Ψ ns nsb a).tensor (NPair.wrap Ψ ns nsb b)), tm_adjoint, Grading.mapW_mu, tm_tensor,
      ← cA.hj p.1, ← cB.hj p.2, eqToHom_tensor_eq (congrArg (real (gl R' D')) (cA.hP p.1))
        (congrArg (real (gl R' D')) (cB.hP p.2)), Category.assoc, tensorHom_comp_tensorHom]
  hw p := by
    show pA'.w p.1 * pB'.w p.2 / g.lam = pA.w (cA.e p.1) * pB.w (cB.e p.2) / g.lam
    have h1 := cA.hw p.1
    have h2 := cB.hw p.2
    simp only [Pres.obj] at h1 h2
    rw [h1, h2]

end PresTensor

/-! ### The presentations of the wraps of the unit and of the letters -/

section WrapData

variable (Ψ : WordFunctor d d' V W) (ix : Λ ⊕ κ → Nm) (hV : ∀ x, V (ix x) = gl R D x)
  (hW : ∀ x, W (ix x) = gl R' D' x) {G : ∀ X Y : Word (Λ ⊕ κ), Set (real (gl R D) X ⟶ real (gl R D) Y)}
  {g : Grading d} {s' sb' : C'} (ns : NPair V W g.s s') (nsb : NPair V W g.sb sb')

/-- **The presentations of the wraps of the unit and of the letters carried along the word functor.** -/
@[reducible] def WrapData.mapW (Wd : WrapData (genWordCat d G) g) :
    WrapData (genWordCat d' (mapGens Ψ ix hV hW G)) (g.mapW Ψ ns nsb) where
  unit := Wd.unit.mapW Ψ ix hV hW (NPair.wrap Ψ ns nsb (NPair.unit V W))
  letter l := (Wd.letter l).mapW Ψ ix hV hW (NPair.wrap Ψ ns nsb (NPair.word V W ix hV hW (.letter l)))

variable {Ψ ix hV hW ns nsb}

/-- **The checks of the outside actions are carried.** -/
theorem WrapData.Checks.mapW {Wd : WrapData (genWordCat d G) g} (hWd : Wd.Checks) :
    (Wd.mapW Ψ ix hV hW ns nsb).Checks where
  rhoU := by
    have h := Mem.corr ((Corr.mapW Ψ ix hV hW Wd.unit.obj (NPair.wrap Ψ ns nsb (NPair.unit V W))).tensor
      (Corr.mapW Ψ ix hV hW Wd.unit.obj (NPair.wrap Ψ ns nsb (NPair.unit V W))))
      (Corr.mapW Ψ ix hV hW Wd.unit.obj (NPair.wrap Ψ ns nsb (NPair.unit V W))) hWd.rhoU
    rwa [Grading.mapW_rho] at h
  ellU := by
    have h := Mem.corr ((Corr.mapW Ψ ix hV hW Wd.unit.obj (NPair.wrap Ψ ns nsb (NPair.unit V W))).tensor
      (Corr.mapW Ψ ix hV hW Wd.unit.obj (NPair.wrap Ψ ns nsb (NPair.unit V W))))
      (Corr.mapW Ψ ix hV hW Wd.unit.obj (NPair.wrap Ψ ns nsb (NPair.unit V W))) hWd.ellU
    rwa [Grading.mapW_ell] at h
  rhoL l := by
    have h := Mem.corr ((Corr.mapW Ψ ix hV hW (Wd.letter l).obj
      (NPair.wrap Ψ ns nsb (NPair.word V W ix hV hW (.letter l)))).tensor
      (Corr.mapW Ψ ix hV hW Wd.unit.obj (NPair.wrap Ψ ns nsb (NPair.unit V W))))
      (Corr.mapW Ψ ix hV hW (Wd.letter l).obj (NPair.wrap Ψ ns nsb (NPair.word V W ix hV hW (.letter l))))
      (hWd.rhoL l)
    rwa [Grading.mapW_rho] at h
  ellL l := by
    have h := Mem.corr ((Corr.mapW Ψ ix hV hW Wd.unit.obj (NPair.wrap Ψ ns nsb (NPair.unit V W))).tensor
      (Corr.mapW Ψ ix hV hW (Wd.letter l).obj (NPair.wrap Ψ ns nsb (NPair.word V W ix hV hW (.letter l)))))
      (Corr.mapW Ψ ix hV hW (Wd.letter l).obj (NPair.wrap Ψ ns nsb (NPair.word V W ix hV hW (.letter l))))
      (hWd.ellL l)
    rwa [Grading.mapW_ell] at h

/-- **The presented wrap of every word corresponds to the source one** (Section 44): the wraps of the unit and of
the letters are carried, and the wrap of a product is presented from those of the factors. -/
def WrapData.wpCorr {Wd : WrapData (genWordCat d G) g} (hWd : Wd.Checks)
    (hW' : (Wd.mapW Ψ ix hV hW ns nsb).Checks) :
    ∀ P : Word (Λ ⊕ κ), ((Wd.mapW Ψ ix hV hW ns nsb).wp hW' P).1.obj.Corr Ψ ix hV hW (Wd.wp hWd P).1.obj
      (NPair.wrap Ψ ns nsb (NPair.word V W ix hV hW P))
  | .empty => Corr.mapW Ψ ix hV hW Wd.unit.obj (NPair.wrap Ψ ns nsb (NPair.unit V W))
  | .letter l =>
    Corr.mapW Ψ ix hV hW (Wd.letter l).obj (NPair.wrap Ψ ns nsb (NPair.word V W ix hV hW (.letter l)))
  | .tensor P Q => Corr.presTensor (NPair.word V W ix hV hW P) (NPair.word V W ix hV hW Q)
      (wpCorr hWd hW' P) (wpCorr hWd hW' Q) (Wd.proj_tensor _ _ (Wd.wp hWd P).2 (Wd.wp hWd Q).2)
      ((Wd.mapW Ψ ix hV hW ns nsb).proj_tensor _ _ (((Wd.mapW Ψ ix hV hW ns nsb).wp hW' P).2)
        (((Wd.mapW Ψ ix hV hW ns nsb).wp hW' Q).2))

end WrapData

end SymPlGH.Decision.Spaces.Graded
