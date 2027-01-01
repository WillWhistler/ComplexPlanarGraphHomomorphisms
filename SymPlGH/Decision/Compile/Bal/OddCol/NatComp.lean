module

public import SymPlGH.Decision.Compile.Bal.OddCol.NatCut
public import SymPlGH.Decision.Compile.Bal.OddCol.NatPrePost

/-!
# The listed maps of the graded table at the cut letters are realized maps

See Section 44. Every listed map of the graded table at the cut letters (`cutTab`) is the
image of a map of the ranges of the natural category under its word functor (`cutTab_compIn`):

* `NatB.tm_precomp`: maps carried along a word functor followed by the realized ranges of the natural category read on
  codes are realized maps;
* `CompsIn`, `CompsIn.ofGens`: the listed maps of graded checks and input letters in a class of maps, kept over an
  equal family of generators;
* `natB_tm_gΨ`, `compsIn_carried`, `cutTab_compIn`: the carried maps, the carried graded data and **the graded table
  at the cut letters**, its maps realized.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Compile.Bal.OddCol

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.CompactOpening SymPlGH.ComplexDagger
open SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Pair SymPlGH.Decision.Spaces.Words
open SymPlGH.Decision.Spaces.Graded SymPlGH.Decision.Loops.Cut SymPlGH.Decision.Compile.Bal.Graded
open SymPlGH.Evaluation.Odd.Chains SymPlGH.Evaluation.Odd.Chains.BimCat PObj

attribute [local instance] karoubiLinear
attribute [local instance] IdempotentCompletion.monoidal
attribute [local instance] CompactOpening.karoubi_monoidal_preadditive
attribute [local instance] CompactOpening.karoubi_monoidal_linear

universe u v u' v'

/-! ### Maps carried before the realized ranges -/

section Precomp

variable {K' : Type u} [Category.{v} K'] [MonoidalCategory K'] [Preadditive K'] [Linear ℂ K']
  [MonoidalPreadditive K'] [MonoidalLinear ℂ K'] {dK : MonoidalDagger K'}
  {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K}
  {Gk : BimFunctor dK F} {Λ : ℕ → K'} {A : ℕ → BimCat F} {vs : ∀ n, Gk.obj (Λ n) ≅ A n}
  {hv : UnitaryIsos (A₀ := fun n => Gk.obj (Λ n)) vs}
  {K₀ : Type u'} [Category.{v'} K₀] [MonoidalCategory K₀] [Preadditive K₀] [Linear ℂ K₀]
  [MonoidalPreadditive K₀] [MonoidalLinear ℂ K₀] {d₀ : MonoidalDagger K₀}
  {Nm : Type} {V₀ : Nm → K₀} {V₁ : Nm → K'}

/-- **Maps carried along a word functor followed by the realized ranges read on codes are realized maps.** -/
theorem NatB.tm_precomp (Ψ₁ : WordFunctor d₀ dK V₀ V₁) (code : Nm → ℕ) (hV₂ : ∀ l, Λ (code l) = V₁ l)
    {X Y : K₀} {X' Y' : BalObj A} (a : NPair V₀ (fun l => cLet _root_.id A (code l)) X X')
    (b : NPair V₀ (fun l => cLet _root_.id A (code l)) Y Y') (f : X ⟶ Y) :
    NatB Gk Λ vs hv (Spaces.Graded.tm (Ψ₁.comp (wfPrecomp (natΦ Gk Λ vs hv) hV₂)) a b f) := by
  unfold Spaces.Graded.tm
  refine NatB.comp (NatB.eqToHom _) (NatB.comp ?_ (NatB.eqToHom _))
  rw [WordFunctor.comp_map, wfPrecomp_map]
  unfold wfPmap
  exact NatB.comp (NatB.eqToHom _) (NatB.comp (NatB.natΦ_map _) (NatB.eqToHom _))

end Precomp

/-! ### Listed maps of graded data in a class of maps -/

section Comps

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}
  {κ Λ : Type} {R : κ → C} {D : Λ → C}

/-- **The listed maps of graded checks and input letters lie in a class of maps**: the cups, the presenting maps of
the wraps and of the objects `B_r`, the isometries `R`, the presenting maps of the objects `A_Z` and the embeddings. -/
structure CompsIn {G : ∀ X Y : Word (Λ ⊕ κ), Set (real (gl R D) X ⟶ real (gl R D) Y)}
    (gc : GradedChecks (d := d) G) (inp : GradedInputs G gc) (P : ∀ {X Y : C}, (X ⟶ Y) → Prop) : Prop where
  cup : ∀ a, P (gc.ltr a).g.cup
  cupR : ∀ a, P (gc.ltr a).cupR
  wrapU : ∀ a i, P ((gc.ltr a).W.unit.j i)
  wrapL : ∀ a l i, P (((gc.ltr a).W.letter l).j i)
  B : ∀ r h i, P ((gc.Rs.B r h).j i)
  R : ∀ r h, P (gc.Rs.R r h)
  A : ∀ x i, P ((inp.A x).j i)
  e : ∀ x, P (inp.e x)

/-- **The listed maps are kept over an equal family of generators.** -/
theorem CompsIn.ofGens {G₁ G₂ : ∀ X Y : Word (Λ ⊕ κ), Set (real (gl R D) X ⟶ real (gl R D) Y)} (h : G₁ = G₂)
    {gc : GradedChecks (d := d) G₁} {inp : GradedInputs G₁ gc} {P : ∀ {X Y : C}, (X ⟶ Y) → Prop}
    (H : CompsIn gc inp P) : CompsIn (gc.ofGens h) (inp.ofGens h) P := by
  subst h
  exact ⟨H.cup, H.cupR, H.wrapU, H.wrapL, H.B, H.R, H.A, H.e⟩

variable {C' : Type u'} [Category.{v'} C'] [MonoidalCategory C'] [Preadditive C'] [Linear ℂ C']
  [MonoidalPreadditive C'] [MonoidalLinear ℂ C'] {d' : MonoidalDagger C'}
  {Nm : Type} {V : Nm → C} {W : Nm → C'} {R' : κ → C'} {D' : Λ → C'}
  {G : ∀ X Y : Word (Λ ⊕ κ), Set (real (gl R D) X ⟶ real (gl R D) Y)}
  (Ψ : WordFunctor d d' V W) (ix : Λ ⊕ κ → Nm) (hV : ∀ x, V (ix x) = gl R D x)
  (hW : ∀ x, W (ix x) = gl R' D' x) {gc : GradedChecks (d := d) G} (nc : ChecksNames V gc)
  (inp : GradedInputs G gc) {Zc Ac : inp.ι → C'} (nZ : ∀ y, NPair V W (inp.Z y) (Zc y))
  (nA : ∀ y, NPair V W (inp.A y).X (Ac y))
  {ι₀ : Type} (Z₀ : ι₀ → C') (h₀ : ∀ y, 𝟙 (Z₀ y) = 0) (Zs : inp.ι → C') (uZ : ∀ y, Zs y ≅ Zc y)
  (huZ : ∀ y, d'.adjoint (uZ y).hom = (uZ y).inv)

/-- **The listed maps of carried graded data at new objects lie in a class of maps** containing the carried maps,
the identities and the zero maps, closed under composition, and containing the unitaries of the input letters. -/
theorem compsIn_reNamed {P : ∀ {X Y : C'}, (X ⟶ Y) → Prop}
    (hP : ∀ {X Y : C} {X' Y' : C'} (a : NPair V W X X') (b : NPair V W Y Y') (f : X ⟶ Y), P (tm Ψ a b f))
    (hid : ∀ X : C', P (𝟙 X)) (hzero : ∀ {X Y : C'}, P (0 : X ⟶ Y))
    (hcomp : ∀ {X Y Z : C'} {f : X ⟶ Y} {g : Y ⟶ Z}, P f → P g → P (f ≫ g)) (hu : ∀ y, P (uZ y).hom) :
    CompsIn (nc.mapC Ψ ix hV hW) (reNamedInputs Ψ ix hV hW nc inp nZ nA Z₀ h₀ Zs uZ huZ) P where
  cup _ := hP _ _ _
  cupR _ := hP _ _ _
  wrapU _ _ := hP _ _ _
  wrapL _ _ _ := hP _ _ _
  B _ _ _ := hP _ _ _
  R _ _ := hP _ _ _
  A x _ := by
    rcases x with y | y
    · exact hP _ _ _
    · exact hid _
  e x := by
    rcases x with y | y
    · exact hcomp (hu y) (hP _ _ _)
    · exact hzero

end Comps

/-! ### The graded table at the cut letters -/

section Tab

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}
  {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K}
  (Od : OddDetectorData d) (G₀ : BimFunctor d F)
  (e : 𝟙_ (NaturalComponent Od.Xs Od.gens) ⟶ 𝟙_ (NaturalComponent Od.Xs Od.gens))
  [Fact (UnitProj (tcDagger Od.Xs Od.gens) e)]
  {κ : Type} [Fintype κ] (R : κ → TargetRanges (symDagger (tcDagger Od.Xs Od.gens) e))
  (D : Bool → TargetRanges (symDagger (tcDagger Od.Xs Od.gens) e))
  (z : TargetRanges (symDagger (tcDagger Od.Xs Od.gens) e))
  (Gs : List (Σ X Y : Word (Bool ⊕ κ), real (gl R D) X ⟶ real (gl R D) Y))
  (gc : GradedChecks (d := DaggerKaroubi.monoidalDagger (symDagger (naturalDagger Od.Xs) e.hom))
    (symMoveGens e R D (listedGens Gs)))
  (inp : GradedInputs (symMoveGens e R D (listedGens Gs)) gc) [Fintype inp.ι]
  (Wc : Bool → natRanges Od) (Oc : Bool → BimCat F) (Ob' : List (natRanges Od))
  (cv : ∀ b, (natReal Od G₀).obj (Wc b) ≅ Oc b) (hcv : ∀ b, adj (cv b).hom = (cv b).inv)

/-- The realized maps of the balanced data with outer letters. -/
abbrev GNat {X Y : BalObj (gEA Od G₀ e R D z Gs gc inp Oc Ob')} (φ : X ⟶ Y) : Prop :=
  NatB (natReal Od G₀) (natLetter Od G₀ e R D z Wc (gOb Od e R D Gs gc inp Ob'))
    (natLetterIso Od G₀ e R D z Wc Oc (gOb Od e R D Gs gc inp Ob') cv)
    (natLetterIso_unitary Od G₀ e R D z Wc Oc (gOb Od e R D Gs gc inp Ob') cv hcv) φ

/-- **The maps carried along the word functor of the named objects are realized maps.** -/
theorem natB_tm_gΨ {X Y : TargetRanges (symDagger (naturalDagger Od.Xs) e.hom)}
    {X' Y' : BalObj (gEA Od G₀ e R D z Gs gc inp Oc Ob')}
    (a : NPair (gV Od e R D Gs gc inp) (fun l => cLet id (gEA Od G₀ e R D z Gs gc inp Oc Ob')
      (gcode Od G₀ e R D z Gs gc inp l)) X X')
    (b : NPair (gV Od e R D Gs gc inp) (fun l => cLet id (gEA Od G₀ e R D z Gs gc inp Oc Ob')
      (gcode Od G₀ e R D z Gs gc inp l)) Y Y') (f : X ⟶ Y) :
    GNat Od G₀ e R D z Gs gc inp Wc Oc Ob' cv hcv (tm (gΨ Od G₀ e R D z Gs gc inp Wc Oc Ob' cv hcv) a b f) :=
  NatB.tm_precomp (widenWF (gV Od e R D Gs gc inp)) (gcode Od G₀ e R D z Gs gc inp)
    (natLetter_gcode Od G₀ e R D z Gs gc inp Wc Ob') a b f

/-- **The maps carried along the word functor of the realized ranges are realized maps.** -/
theorem natB_tm_natExtΦ {X Y : natRanges Od} {X' Y' : BalObj (gEA Od G₀ e R D z Gs gc inp Oc Ob')}
    (a : NPair (natLetter Od G₀ e R D z Wc (gOb Od e R D Gs gc inp Ob'))
      (cLet id (gEA Od G₀ e R D z Gs gc inp Oc Ob')) X X')
    (b : NPair (natLetter Od G₀ e R D z Wc (gOb Od e R D Gs gc inp Ob'))
      (cLet id (gEA Od G₀ e R D z Gs gc inp Oc Ob')) Y Y') (f : X ⟶ Y) :
    GNat Od G₀ e R D z Gs gc inp Wc Oc Ob' cv hcv
      (tm (natExtΦ Od G₀ e R D z Wc Oc (gOb Od e R D Gs gc inp Ob') cv hcv) a b f) :=
  NatB.tm a b f

variable {ι₀ : Type} (Z₀ : ι₀ → BalObj (gEA Od G₀ e R D z Gs gc inp Oc Ob')) (h₀ : ∀ y, 𝟙 (Z₀ y) = 0)
  (Zs : inp.ι → BalObj (gEA Od G₀ e R D z Gs gc inp Oc Ob'))
  (uZ : ∀ y, Zs y ≅ cLet id (gEA Od G₀ e R D z Gs gc inp Oc Ob')
    (gcode Od G₀ e R D z Gs gc inp (.inr (objFin gc inp (Z_mem_objList gc inp y)))))
  (huZ : ∀ y, (BalObj.monoidalDagger (gEA Od G₀ e R D z Gs gc inp Oc Ob')).adjoint (uZ y).hom = (uZ y).inv)

/-- **The listed maps of the carried graded data are realized maps** when the unitaries of the input letters are. -/
theorem compsIn_carried (hu : ∀ y, GNat Od G₀ e R D z Gs gc inp Wc Oc Ob' cv hcv (uZ y).hom) :
    CompsIn (gChecks Od G₀ e R D z Gs gc inp Wc Oc Ob' cv hcv)
      (gInputs Od G₀ e R D z Gs gc inp Wc Oc Ob' cv hcv Z₀ h₀ Zs uZ huZ)
      (GNat Od G₀ e R D z Gs gc inp Wc Oc Ob' cv hcv) :=
  compsIn_reNamed (gΨ Od G₀ e R D z Gs gc inp Wc Oc Ob' cv hcv) .inl (gV_inl Od e R D Gs gc inp)
    (gW_inl Od G₀ e R D z Gs gc inp Oc Ob') (gNames Od e R D Gs gc inp) inp (gnZ Od G₀ e R D z Gs gc inp Oc Ob')
    (gnA Od G₀ e R D z Gs gc inp Oc Ob') Z₀ h₀ Zs uZ huZ
    (natB_tm_gΨ Od G₀ e R D z Gs gc inp Wc Oc Ob' cv hcv) (fun X => NatB.id X) NatB.zero
    (fun h₁ h₂ => NatB.comp h₁ h₂) hu

end Tab

/-! ### The graded table at the cut letters -/

section Cut

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}
  {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K}
  (Od : OddDetectorData d) (G₀ : BimFunctor d F)
  (e : 𝟙_ (NaturalComponent Od.Xs Od.gens) ⟶ 𝟙_ (NaturalComponent Od.Xs Od.gens))
  [Fact (UnitProj (tcDagger Od.Xs Od.gens) e)]
  {κ : Type} [Fintype κ] (R : κ → TargetRanges (symDagger (tcDagger Od.Xs Od.gens) e))
  (D : Bool → TargetRanges (symDagger (tcDagger Od.Xs Od.gens) e))
  (z : TargetRanges (symDagger (tcDagger Od.Xs Od.gens) e))
  (Gs : List (Σ X Y : Word (Bool ⊕ κ), real (gl R D) X ⟶ real (gl R D) Y))
  (gc : GradedChecks (d := DaggerKaroubi.monoidalDagger (symDagger (naturalDagger Od.Xs) e.hom))
    (symMoveGens e R D (listedGens Gs)))
  (inp : GradedInputs (symMoveGens e R D (listedGens Gs)) gc) [Fintype inp.ι]
  (Wc : Bool → natRanges Od) (Oc : Bool → BimCat F)
  (UB : UnitBridges (DaggerKaroubi.monoidalDagger (naturalDagger Od.Xs))
    (𝟙 (𝟙_ (TargetRanges (naturalDagger Od.Xs)))))
  (cv : ∀ b, (natReal Od G₀).obj (Wc b) ≅ Oc b) (hcv : ∀ b, adj (cv b).hom = (cv b).inv)
  (NZc : CLu Od UB → Prop) [DecidablePred NZc] (eJ : inp.ι ≃ {t // NZc t})
  (Rz : ∀ y, LcN Od G₀ e R D z Gs gc inp Wc UB (eJ y).1 ≅
    natLetter Od G₀ e R D z Wc (gOb Od e R D Gs gc inp (brObs Od UB))
      (gcode Od G₀ e R D z Gs gc inp (.inr (objFin gc inp (Z_mem_objList gc inp y)))))
  (hRz : ∀ y, (natRangesDagger Od).adjoint (Rz y).hom = (Rz y).inv)
  (hz₀ : ∀ t, ¬ NZc t → 𝟙 (LcN Od G₀ e R D z Gs gc inp Wc UB t) = 0)
  (hEq : mapGens (gΨ Od G₀ e R D z Gs gc inp Wc Oc (brObs Od UB) cv hcv) .inl (gV_inl Od e R D Gs gc inp)
      (gW_inl Od G₀ e R D z Gs gc inp Oc (brObs Od UB)) (symMoveGens e R D (listedGens Gs)) =
    listedGens (extGens (tcSymReal Od G₀ e) R D z (natOuter Od G₀ Oc (gOb Od e R D Gs gc inp (brObs Od UB))) Gs))
  (grade : inp.ι → Fin gc.Φ.n → ℤ) (hvG : ∀ y, inp.v y = normStr gc.Φ (grade y))

/-- **The listed maps of the graded table at the cut letters are realized maps.** -/
theorem cutTab_compIn : (cutTab Od G₀ e R D z Gs gc inp Wc Oc UB cv hcv NZc eJ Rz hRz hz₀ hEq grade hvG).CompIn
    (GNat Od G₀ e R D z Gs gc inp Wc Oc (brObs Od UB) cv hcv) := by
  have H := CompsIn.ofGens hEq (compsIn_carried Od G₀ e R D z Gs gc inp Wc Oc (brObs Od UB) cv hcv
    (fun t : {t // ¬ NZc t} => Cut.Lc (gBridges Od G₀ e R D z Gs gc inp Wc Oc UB cv hcv) t.1)
    (cut_zero Od G₀ e R D z Gs gc inp Wc Oc UB cv hcv NZc hz₀)
    (fun y => Cut.Lc (gBridges Od G₀ e R D z Gs gc inp Wc Oc UB cv hcv) (eJ y).1)
    (cutUZ Od G₀ e R D z Gs gc inp Wc Oc UB cv hcv NZc eJ Rz)
    (cutUZ_unitary Od G₀ e R D z Gs gc inp Wc Oc UB cv hcv NZc eJ Rz hRz)
    (fun y => natB_tm_natExtΦ Od G₀ e R D z Gs gc inp Wc Oc (brObs Od UB) cv hcv _ _ _))
  exact ⟨H.cup, H.cupR, H.wrapU, H.wrapL, H.B, H.R, H.A, H.e,
    fun i => natB_tm_natExtΦ Od G₀ e R D z Gs gc inp Wc Oc (brObs Od UB) cv hcv _ _ _⟩

end Cut

end SymPlGH.Decision.Compile.Bal.OddCol
