module

public import SymPlGH.Decision.Spaces.Graded.TransportRules
public import SymPlGH.Decision.Spaces.Graded.GChecks

/-!
# Graded checks carried along a word functor

See Section 44. Graded checks whose objects are named (`ChecksNames`: single names for `s`, `s̄` of
every grading letter, words of names for the objects `B_r`) are carried along the word functor: the letters
(`ChecksNames.ltr'`), the rules with the objects `B_r` carried to the words of their names and the isometries `R`
carried (`ChecksNames.rules`), each corresponding to the source rule (`ChecksNames.rdCorr`). A step and a reduction of
the same string have corresponding presented objects (`ChecksNames.stepCorr`, `ChecksNames.pathCorr`) and carried maps
(`ChecksNames.stepMap`, `ChecksNames.path_map`, `ChecksNames.path_map_to`). So the checks and the overlap tests are
carried (`ChecksNames.nchecks`, `ChecksNames.overlap`), and the graded checks are carried with the same factors
(`ChecksNames.mapC`).
-/

@[expose] public section

noncomputable section

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Spaces.Graded

open CategoryTheory MonoidalCategory SymPlGH.Decision.Spaces.Words SymPlGH.Decision.Spaces.Pair
open SymPlGH.Decision.Compile.Bal SymPlGH.Tensor.Symmetry PObj SPath

universe u v u' v'

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}
  {C' : Type u'} [Category.{v'} C'] [MonoidalCategory C'] [Preadditive C'] [Linear ℂ C']
  [MonoidalPreadditive C'] [MonoidalLinear ℂ C'] {d' : MonoidalDagger C'}
  {Nm : Type} {V : Nm → C} {W : Nm → C'}
  {κ Λ : Type} {R : κ → C} {D : Λ → C} {R' : κ → C'} {D' : Λ → C'}
  {G : ∀ X Y : Word (Λ ⊕ κ), Set (real (gl R D) X ⟶ real (gl R D) Y)}

variable (V) in
/-- **Names of the objects of graded checks**: the letters `s`, `s̄` of every grading letter are single names, the
objects `B_r` words of names. -/
structure ChecksNames (gc : GradedChecks (d := d) G) where
  s : GLetter gc.Φ.n → Nm
  sb : GLetter gc.Φ.n → Nm
  hs : ∀ a, (gc.ltr a).g.s = V (s a)
  hsb : ∀ a, (gc.ltr a).g.sb = V (sb a)
  B : ∀ r : Rule gc.Φ.n, r.Legal gc.Φ → Word Nm
  hB : ∀ r h, (gc.Rs.B r h).X = real V (B r h)

namespace ChecksNames

variable {gc : GradedChecks (d := d) G} (nc : ChecksNames V gc)

/-- The name of the object `B_r`. -/
@[reducible] def nB (r : Rule gc.Φ.n) (h : r.Legal gc.Φ) : NPair V W (gc.Rs.B r h).X (real W (nc.B r h)) :=
  ⟨nc.B r h, nc.hB r h, rfl⟩

variable (Ψ : WordFunctor d d' V W) (ix : Λ ⊕ κ → Nm) (hV : ∀ x, V (ix x) = gl R D x)
  (hW : ∀ x, W (ix x) = gl R' D' x)

/-- **The carried letters.** -/
@[reducible] def ltr' : GLetter gc.Φ.n → GLetS (d := d') (mapGens Ψ ix hV hW G) :=
  ltrW Ψ ix hV hW gc.ltr nc.s nc.sb nc.hs nc.hsb

/-- The correspondence of the strands of a string. -/
@[reducible] def strC (w : List (GLetter gc.Φ.n)) :
    GStrand.Corr Ψ ix hV hW G (strS (nc.ltr' Ψ ix hV hW) w) (strS gc.ltr w) :=
  GStrand.Corr.strS gc.ltr nc.s nc.sb nc.hs nc.hsb w

/-- **The carried rules**: the objects `B_r` carried to the words of their names, the isometries carried, the same
scalars. -/
def rules : GRules (nc.ltr' Ψ ix hV hW) where
  B r h := (gc.Rs.B r h).mapW Ψ ix hV hW (nc.nB r h)
  R r h := tm Ψ (nc.strC Ψ ix hV hW (r.lhs gc.Φ)).nV ((nc.nB r h).tensor (nc.strC Ψ ix hV hW r.rhs).nV)
    (gc.Rs.R r h)
  κ := gc.Rs.κ
  κ_pos := gc.Rs.κ_pos
  R_iso r h := by rw [← tm_adjoint, ← tm_comp, gc.Rs.R_iso, tm_smul, tm_id]

/-- **The carried rules correspond to the rules.** -/
@[reducible] def rdCorr (r : Rule gc.Φ.n) (h : r.Legal gc.Φ) :
    RuleD.Corr Ψ ix hV hW G ((nc.rules Ψ ix hV hW).rd r h) (gc.Rs.rd r h) where
  cU := nc.strC Ψ ix hV hW (r.lhs gc.Φ)
  cU' := nc.strC Ψ ix hV hW r.rhs
  nB := nc.nB r h
  cB := PObj.Corr.mapW Ψ ix hV hW (gc.Rs.B r h) (nc.nB r h)
  R := rfl
  κ := rfl

/-- **The checks are carried.** -/
theorem nchecks : (nc.rules Ψ ix hV hW).NChecks := fun r h =>
  ⟨(nc.rdCorr Ψ ix hV hW r h).nmem (PObj.Corr.ofWord .empty) (gc.nchecks r h).1,
    fun l => (nc.rdCorr Ψ ix hV hW r h).nmem (PObj.Corr.ofWord (.letter l)) ((gc.nchecks r h).2 l)⟩

/-! ### Steps -/

/-- The name of the presented object of a step. -/
@[reducible] def stepN {w : List (GLetter gc.Φ.n)} (s : StepD gc.Φ w) :
    NPair V W (s.obj gc.Rs).X (s.obj (nc.rules Ψ ix hV hW)).X :=
  (nc.strC Ψ ix hV hW s.p).nV.tensor ((nc.nB s.r s.h).tensor (nc.strC Ψ ix hV hW s.p).nVb)

/-- **The presented objects of a step correspond.** -/
def stepCorr {w : List (GLetter gc.Φ.n)} (s : StepD gc.Φ w) :
    (s.obj (nc.rules Ψ ix hV hW)).Corr Ψ ix hV hW (s.obj gc.Rs) (nc.stepN Ψ ix hV hW s) :=
  (nc.strC Ψ ix hV hW s.p).F (PObj.Corr.mapW Ψ ix hV hW (gc.Rs.B s.r s.h) (nc.nB s.r s.h))

/-- **The map of a step is carried.** -/
theorem stepMap {w : List (GLetter gc.Φ.n)} (s : StepD gc.Φ w) :
    s.map (nc.rules Ψ ix hV hW) = tm Ψ (nc.strC Ψ ix hV hW w).nV
      ((nc.stepN Ψ ix hV hW s).tensor (nc.strC Ψ ix hV hW s.out).nV) (s.map gc.Rs) := by
  obtain ⟨p, q, r, h, rfl⟩ := s
  have i1 : SIso.Corr (nc.strC Ψ ix hV hW (p ++ (r.lhs gc.Φ ++ q)))
      ((nc.strC Ψ ix hV hW p).prod ((nc.strC Ψ ix hV hW (r.lhs gc.Φ)).prod (nc.strC Ψ ix hV hW q)))
      (StepD.ι₁ (ltr := nc.ltr' Ψ ix hV hW) ⟨p, q, r, h, rfl⟩) (StepD.ι₁ (ltr := gc.ltr) ⟨p, q, r, h, rfl⟩) :=
    (SIso.Corr.splitS (Ψ := Ψ) (ix := ix) (hV := hV) (hW := hW) gc.ltr nc.s nc.sb nc.hs nc.hsb p _).trans
      (SIso.Corr.prodLeft _ (SIso.Corr.splitS gc.ltr nc.s nc.sb nc.hs nc.hsb _ q))
  have i2 : SIso.Corr (nc.strC Ψ ix hV hW (p ++ (r.rhs ++ q)))
      ((nc.strC Ψ ix hV hW p).prod ((nc.strC Ψ ix hV hW r.rhs).prod (nc.strC Ψ ix hV hW q)))
      (StepD.ι₂ (ltr := nc.ltr' Ψ ix hV hW) ⟨p, q, r, h, rfl⟩) (StepD.ι₂ (ltr := gc.ltr) ⟨p, q, r, h, rfl⟩) :=
    (SIso.Corr.splitS (Ψ := Ψ) (ix := ix) (hV := hV) (hW := hW) gc.ltr nc.s nc.sb nc.hs nc.hsb p _).trans
      (SIso.Corr.prodLeft _ (SIso.Corr.splitS gc.ltr nc.s nc.sb nc.hs nc.hsb _ q))
  have hst := (nc.rdCorr Ψ ix hV hW r h).stepS (nc.strC Ψ ix hV hW p) (nc.strC Ψ ix hV hW q)
  unfold StepD.map
  simp only [eqToHom_refl, Category.id_comp]
  rw [i1.e, hst, i2.e_inv,
    tm_comp _ ((nc.strC Ψ ix hV hW p).prod ((nc.strC Ψ ix hV hW (r.lhs gc.Φ)).prod (nc.strC Ψ ix hV hW q))).nV,
    tm_comp _ ((nc.stepN Ψ ix hV hW ⟨p, q, r, h, rfl⟩).tensor
      ((nc.strC Ψ ix hV hW p).prod ((nc.strC Ψ ix hV hW r.rhs).prod (nc.strC Ψ ix hV hW q))).nV),
    tm_whiskerLeft (nc.stepN Ψ ix hV hW ⟨p, q, r, h, rfl⟩)]
  rfl

/-! ### Reductions -/

/-- The name of the presented object of a reduction. -/
def pathN : {w : List (GLetter gc.Φ.n)} → (P : SPath gc.Φ w) →
    NPair V W (P.obj gc.Rs).X (P.obj (nc.rules Ψ ix hV hW)).X
  | _, .done _ => NPair.unit V W
  | _, .step s rest => (nc.stepN Ψ ix hV hW s).tensor (pathN rest)

/-- **The presented objects of a reduction correspond.** -/
def pathCorr : {w : List (GLetter gc.Φ.n)} → (P : SPath gc.Φ w) →
    (P.obj (nc.rules Ψ ix hV hW)).Corr Ψ ix hV hW (P.obj gc.Rs) (nc.pathN Ψ ix hV hW P)
  | _, .done _ => PObj.Corr.ofWord .empty
  | _, .step s rest => (nc.stepCorr Ψ ix hV hW s).tensor (pathCorr rest)

/-- **The map of a reduction is carried.** -/
theorem path_map : ∀ {w : List (GLetter gc.Φ.n)} (P : SPath gc.Φ w),
    P.map (nc.rules Ψ ix hV hW) = tm Ψ (nc.strC Ψ ix hV hW w).nV
      ((nc.pathN Ψ ix hV hW P).tensor (nc.strC Ψ ix hV hW P.last).nV) (P.map gc.Rs)
  | _, .done w => (tm_leftUnitor_inv (nc.strC Ψ ix hV hW w).nV).symm
  | _, .step s rest => by
    show s.map (nc.rules Ψ ix hV hW) ≫ (s.obj (nc.rules Ψ ix hV hW)).X ◁ rest.map (nc.rules Ψ ix hV hW) ≫
        (α_ _ _ _).inv = tm Ψ (nc.strC Ψ ix hV hW _).nV
        (((nc.stepN Ψ ix hV hW s).tensor (nc.pathN Ψ ix hV hW rest)).tensor (nc.strC Ψ ix hV hW rest.last).nV)
        (s.map gc.Rs ≫ (s.obj gc.Rs).X ◁ rest.map gc.Rs ≫ (α_ _ _ _).inv)
    rw [nc.stepMap Ψ ix hV hW s, path_map rest,
      tm_comp _ ((nc.stepN Ψ ix hV hW s).tensor (nc.strC Ψ ix hV hW s.out).nV),
      tm_comp _ ((nc.stepN Ψ ix hV hW s).tensor
        ((nc.pathN Ψ ix hV hW rest).tensor (nc.strC Ψ ix hV hW rest.last).nV)),
      tm_whiskerLeft (nc.stepN Ψ ix hV hW s) (nc.strC Ψ ix hV hW s.out).nV
        ((nc.pathN Ψ ix hV hW rest).tensor (nc.strC Ψ ix hV hW rest.last).nV),
      tm_associator_inv (nc.stepN Ψ ix hV hW s) (nc.pathN Ψ ix hV hW rest) (nc.strC Ψ ix hV hW rest.last).nV]

/-- **The map of a reduction into a given final string is carried.** -/
theorem path_map_to {w w' : List (GLetter gc.Φ.n)} (P : SPath gc.Φ w) (h : P.last = w') :
    P.mapTo (nc.rules Ψ ix hV hW) h = tm Ψ (nc.strC Ψ ix hV hW w).nV
      ((nc.pathN Ψ ix hV hW P).tensor (nc.strC Ψ ix hV hW w').nV) (P.mapTo gc.Rs h) := by
  subst h
  unfold SPath.mapTo
  simp only [eqToHom_refl, whiskerLeft_id, Category.comp_id]
  exact nc.path_map Ψ ix hV hW P

/-- **The overlap tests are carried.** -/
theorem overlap : OverlapTests (nc.rules Ψ ix hV hW) := by
  intro w hw s₁ s₂ hne hov hcov
  obtain ⟨x, H, J, hH, hJ, hA⟩ := gc.overlap w hw s₁ s₂ hne hov hcov
  refine ⟨x, H, J, hH, hJ, ?_⟩
  have h := GStrand.Adm.corr (nc.strC Ψ ix hV hW x) (nc.pathCorr Ψ ix hV hW (step s₂ J))
    (nc.pathCorr Ψ ix hV hW (step s₁ H)) hA
  rw [tm_comp _ (nc.strC Ψ ix hV hW w).nV, tm_adjoint, ← nc.path_map_to Ψ ix hV hW (step s₂ J) hJ,
    ← nc.path_map_to Ψ ix hV hW (step s₁ H) hH] at h
  exact h

/-- **The graded checks carried along the word functor**, with the same factors. -/
@[reducible] def mapC : GradedChecks (d := d') (mapGens Ψ ix hV hW G) where
  Φ := gc.Φ
  ltr := nc.ltr' Ψ ix hV hW
  Rs := nc.rules Ψ ix hV hW
  nchecks := nc.nchecks Ψ ix hV hW
  overlap := nc.overlap Ψ ix hV hW

end ChecksNames

end SymPlGH.Decision.Spaces.Graded
