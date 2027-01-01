module

public import SymPlGH.Decision.Spaces.Graded.TransportWrap

/-!
# Grading letters with their data carried along a word functor

See Section 44. A grading letter with its data (`GLet`) whose objects `s`, `s̄` are named is carried
along the word functor (`GLet.mapW`): the carried letter, the carried presentations of its wraps with their checks,
the wraps of the carried generators in the carried category (from the correspondence of the presented wraps of words),
the carried second cup with its snake and its membership. With the second snake carried, so is a grading letter with
both snakes (`GLetS.mapW`). The wrap of a presented object corresponding to a source one corresponds to the wrap of
the source one (`PObj.Corr.wrapP`).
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

/-- The grading functor sends transports to transports. -/
theorem Grading.Fm_eqToHom (g : Grading d) {A B : C} (p : A = B) : g.Fm (eqToHom p) = eqToHom (congrArg g.F p) := by
  subst p
  simp [Grading.Fm_id]

/-- The carried map from a named object cast along identifications. -/
theorem tm_cast_left {Ψ : WordFunctor d d' V W} {X Y : C} {X' Y' Z' : C'} (a : NPair V W X X')
    (b : NPair V W Y Y') (h' : Z' = X') (f : X ⟶ Y) :
    tm Ψ (a.cast rfl h') b f = eqToHom h' ≫ tm Ψ a b f := by
  subst h'
  simp [NPair.cast]

/-- The named pair of the empty word is the unit pair. -/
theorem NPair.word_empty {ix : Λ ⊕ κ → Nm} {hV : ∀ x, V (ix x) = gl R D x} {hW : ∀ x, W (ix x) = gl R' D' x} :
    NPair.word V W ix hV hW .empty = NPair.unit V W := rfl

section Letter

variable (Ψ : WordFunctor d d' V W) (ix : Λ ⊕ κ → Nm) (hV : ∀ x, V (ix x) = gl R D x)
  (hW : ∀ x, W (ix x) = gl R' D' x) {G : ∀ X Y : Word (Λ ⊕ κ), Set (real (gl R D) X ⟶ real (gl R D) Y)}

/-- **A grading letter with its data carried along the word functor**, at named partners of its objects. -/
@[reducible] def GLet.mapW (a : GLet (d := d) G) {s' sb' : C'} (ns : NPair V W a.g.s s')
    (nsb : NPair V W a.g.sb sb') : GLet (d := d') (mapGens Ψ ix hV hW G) where
  g := a.g.mapW Ψ ns nsb
  W := a.W.mapW Ψ ix hV hW ns nsb
  hW := a.hW.mapW
  hG X Y f hf := by
    obtain ⟨f₀, hf₀, rfl⟩ := hf
    have hW' := (WrapData.Checks.mapW (Ψ := Ψ) (ix := ix) (hV := hV) (hW := hW) (ns := ns) (nsb := nsb) a.hW)
    have h := Mem.corr (WrapData.wpCorr a.hW hW' X) (WrapData.wpCorr a.hW hW' Y) (a.hG X Y f₀ hf₀)
    rwa [Grading.mapW_Fm, tm_word] at h
  cupR := tm Ψ (NPair.unit V W) (ns.tensor nsb) a.cupR
  snake := by
    have h := congrArg (tm Ψ ns ns) a.snake
    rw [tm_id, tm_comp _ ((NPair.unit V W).tensor ns), tm_comp _ ((ns.tensor nsb).tensor ns),
      tm_comp _ (ns.tensor (nsb.tensor ns)), tm_comp _ (ns.tensor (NPair.unit V W)), tm_leftUnitor_inv,
      tm_whiskerRight, tm_associator, tm_whiskerLeft, tm_adjoint, tm_rightUnitor] at h
    exact h
  cupR_mem := by
    have hW' := (WrapData.Checks.mapW (Ψ := Ψ) (ix := ix) (hV := hV) (hW := hW) (ns := ns) (nsb := nsb) a.hW)
    have h := Mem.corr (Corr.ofWord (Ψ := Ψ) (ix := ix) (hV := hV) (hW := hW) (G := G) .empty)
      (WrapData.wpCorr a.hW hW' .empty) a.cupR_mem
    rw [tm_comp _ (ns.tensor nsb), tm_whiskerLeft, tm_leftUnitor_inv] at h
    exact h

/-- **A grading letter with both snakes carried along the word functor.** -/
@[reducible] def GLetS.mapW (a : GLetS (d := d) G) {s' sb' : C'} (ns : NPair V W a.g.s s')
    (nsb : NPair V W a.g.sb sb') : GLetS (d := d') (mapGens Ψ ix hV hW G) where
  toGLet := a.toGLet.mapW Ψ ix hV hW ns nsb
  snake2 := by
    have h := congrArg (tm Ψ nsb nsb) a.snake2
    rw [tm_id, tm_comp _ (nsb.tensor (NPair.unit V W)), tm_comp _ (nsb.tensor (ns.tensor nsb)),
      tm_comp _ ((nsb.tensor ns).tensor nsb), tm_comp _ ((NPair.unit V W).tensor nsb), tm_rightUnitor_inv,
      tm_whiskerLeft, tm_associator_inv, tm_whiskerRight, tm_adjoint, tm_leftUnitor] at h
    exact h

variable {Ψ ix hV hW}

/-- The presented wrap of a word corresponds to the source wrap of an identified word. -/
def WrapData.wpoCast {g : Grading d} {s' sb' : C'} {ns : NPair V W g.s s'} {nsb : NPair V W g.sb sb'}
    {Wd : WrapData (genWordCat d G) g} (hWd : Wd.Checks) (hW' : (Wd.mapW Ψ ix hV hW ns nsb).Checks)
    {P₁ P₂ : Word (Λ ⊕ κ)} (h : P₁ = P₂) :
    ((Wd.mapW Ψ ix hV hW ns nsb).wp hW' P₁).1.obj.Corr Ψ ix hV hW (Wd.wp hWd P₂).1.obj
      ((NPair.wrap Ψ ns nsb (NPair.word V W ix hV hW P₂)).cast rfl
        (congrArg (fun P => (g.mapW Ψ ns nsb).F (real (gl R' D') P)) h)) := by
  subst h
  exact WrapData.wpCorr hWd hW' P₁

/-- **The wrap of a corresponding presented object corresponds** to the wrap of the source one, summand by summand:
the wrap of the presenting map of a summand followed by the presented wrap of its word. -/
def PObj.Corr.wrapP (a : GLet (d := d) G) {s' sb' : C'} (ns : NPair V W a.g.s s') (nsb : NPair V W a.g.sb sb')
    {A : PObj (genWordCat d G)} {A' : PObj (genWordCat d' (mapGens Ψ ix hV hW G))} {an : NPair V W A.X A'.X}
    (cA : A'.Corr Ψ ix hV hW A an) :
    ((a.mapW Ψ ix hV hW ns nsb).wrapP A').Corr Ψ ix hV hW (a.wrapP A) (NPair.wrap Ψ ns nsb an) where
  e := Equiv.sigmaCongr cA.e fun i => (WrapData.wpoCast a.hW a.hW.mapW (cA.hP i)).e
  hP q := (WrapData.wpoCast a.hW a.hW.mapW (cA.hP q.1)).hP q.2
  hj q := by
    obtain ⟨i, r⟩ := q
    have h1 := cA.hj i
    have h2 := (WrapData.wpoCast a.hW a.hW.mapW (cA.hP i)).hj r
    rw [tm_cast_left] at h2
    have e1 : (a.wrapP A).j ((Equiv.sigmaCongr cA.e fun i => (WrapData.wpoCast a.hW a.hW.mapW (cA.hP i)).e) ⟨i, r⟩) =
        a.g.Fm (A.j (cA.e i)) ≫ (a.wpo (A.P (cA.e i))).j ((WrapData.wpoCast a.hW a.hW.mapW (cA.hP i)).e r) := rfl
    have e2 : ((a.mapW Ψ ix hV hW ns nsb).wrapP A').j ⟨i, r⟩ =
        (a.g.mapW Ψ ns nsb).Fm (A'.j i) ≫ ((a.mapW Ψ ix hV hW ns nsb).wpo (A'.P i)).j r := rfl
    rw [e1, e2]
    show _ = tm Ψ (NPair.wrap Ψ ns nsb an)
      (NPair.word V W ix hV hW ((a.wpo (A.P (cA.e i))).P ((WrapData.wpoCast a.hW a.hW.mapW (cA.hP i)).e r))) _
    rw [tm_comp _ (NPair.wrap Ψ ns nsb (NPair.word V W ix hV hW (A.P (cA.e i)))), Grading.mapW_Fm, ← h1,
      Grading.Fm_comp, Grading.Fm_eqToHom, Category.assoc, Category.assoc]
    exact congrArg ((a.g.mapW Ψ ns nsb).Fm (A'.j i) ≫ ·) h2
  hw q := by
    obtain ⟨i, r⟩ := q
    show A'.w i * ((a.mapW Ψ ix hV hW ns nsb).wpo (A'.P i)).w r =
      A.w (cA.e i) * (a.wpo (A.P (cA.e i))).w ((WrapData.wpoCast a.hW a.hW.mapW (cA.hP i)).e r)
    rw [cA.hw i, (WrapData.wpoCast a.hW a.hW.mapW (cA.hP i)).hw r]

end Letter

end SymPlGH.Decision.Spaces.Graded
