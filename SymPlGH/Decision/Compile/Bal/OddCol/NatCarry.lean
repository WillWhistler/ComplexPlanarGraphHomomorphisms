module

public import SymPlGH.Decision.Compile.Bal.OddCol.CarryBlocks
public import SymPlGH.Decision.Compile.Bal.OddCol.NatComp
public import SymPlGH.Decision.Compile.Bal.OddCol.DecClosed

@[expose] public section

attribute [local simp] Function.swap

/-!
# Realized maps between the words of the shape are carried (Section 44)

Theorem 44.4, at the sum of the corners: the completeness direction. The symmetric ranges of a unit
projection sit fully among the ranges of the identity (`widenPre`,
`widenMap_widenPre`, `widenWF_full`): every map between widened ranges is the widening of a map of the ranges. Hence a
realized map of the balanced data with outer letters between two words of the shape (a map of the natural category
between the words of the names, `GNat`) is the image under the word functor of the named objects of a map between the
same words of the symmetric ranges (`carriedW_of_gNat`, through `exists_mapA_comp_precomp`). In particular every
membership map of the answer tests of the decoding of the graded table at the cut letters is carried when the original
generators are realized maps (`cutTab_decMaps_carried`).
-/

noncomputable section

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Compile.Bal.OddCol

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.CompactOpening SymPlGH.ComplexDagger
open SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Pair SymPlGH.Decision.Spaces.Words
open SymPlGH.Decision.Spaces.Graded SymPlGH.Decision.Loops.Cut SymPlGH.Decision.Compile.Bal.Graded
open SymPlGH.Evaluation.Odd.Chains SymPlGH.Evaluation.Odd.Chains.BimCat

attribute [local instance] karoubiLinear
attribute [local instance] IdempotentCompletion.monoidal
attribute [local instance] CompactOpening.karoubi_monoidal_preadditive
attribute [local instance] CompactOpening.karoubi_monoidal_linear

universe u v u' v' u'' v''

/-! ### The widening is full -/

section Widen

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}
  {e : 𝟙_ C ⟶ 𝟙_ C} [Fact (UnitProj d e)]

/-- **A map between widened ranges is a map of the ranges**: the same arrow. -/
def widenPre {Y Y' : TargetRanges (symDagger d e)} (k : widen Y ⟶ widen Y') : Y ⟶ Y' :=
  ObjectProperty.homMk ⟨ObjectProperty.homMk k.hom.f.hom, by
    apply ObjectProperty.hom_ext
    exact congrArg (fun t => t.hom) k.hom.comm⟩

/-- Widening the preimage of a map between widened ranges gives the map. -/
theorem widenMap_widenPre {Y Y' : TargetRanges (symDagger d e)} (k : widen Y ⟶ widen Y') :
    widenMap (widenPre k) = k := rfl

/-- **The widening read on words is full.** -/
theorem widenWF_full {L : Type} (V : L → TargetRanges (symDagger d e)) {X Y : Word L}
    (k : real (fun l => widen (V l)) X ⟶ real (fun l => widen (V l)) Y) : ∃ g, (widenWF V).map g = k := by
  refine ⟨widenPre (eqToHom (real_widen V X).symm ≫ k ≫ eqToHom (real_widen V Y)), ?_⟩
  change widenW V _ = k
  unfold widenW
  rw [widenMap_widenPre]
  simp

end Widen

/-! ### Word functors and identifications of equal words -/

section Cast

variable {K : Type u} [Category.{v} K] [MonoidalCategory K] [Preadditive K] [Linear ℂ K]
  [MonoidalPreadditive K] [MonoidalLinear ℂ K]
  {K' : Type u'} [Category.{v'} K'] [MonoidalCategory K'] [Preadditive K'] [Linear ℂ K']
  [MonoidalPreadditive K'] [MonoidalLinear ℂ K']
  {dK : MonoidalDagger K} {dK' : MonoidalDagger K'} {L : Type} {V : L → K} {W : L → K'}

/-- **A realized map read back through identified words**: if the image of `f` is `φ` up to identifications of equal
objects, then the image of `f` conjugated by identifications of equal words is `φ` up to identifications. -/
theorem _root_.SymPlGH.Decision.Spaces.Pair.WordFunctor.eqToHom_map_conj_eq (Φ : WordFunctor dK dK' V W)
    {W₁ W₂ V₁ V₂ : Word L} (h₁ : W₁ = W₂)
    (h₂ : V₁ = V₂) {X' Y' : K'} (φ : X' ⟶ Y') (f : real V W₂ ⟶ real V V₂) (a : real W W₂ = X') (b : Y' = real W V₂)
    (hf : Φ.map f = eqToHom a ≫ φ ≫ eqToHom b) (c : real V W₁ = real V W₂) (c' : real V V₂ = real V V₁)
    (p : X' = real W W₁) (q : real W V₁ = Y') :
    eqToHom p ≫ Φ.map (eqToHom c ≫ f ≫ eqToHom c') ≫ eqToHom q = φ := by
  subst h₁ h₂
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id, hf, Category.assoc, eqToHom_trans,
    eqToHom_trans_assoc]

variable {K'' : Type u''} [Category.{v''} K''] [MonoidalCategory K''] [Preadditive K''] [Linear ℂ K'']
  [MonoidalPreadditive K''] [MonoidalLinear ℂ K''] {dK'' : MonoidalDagger K''} {Λ : ℕ → K'} {U : ℕ → K''}
  {κ Λ' : Type} {R : κ → K} {D : Λ' → K} {R' : κ → K''} {D' : Λ' → K''}

/-- **A word functor that is full, followed by a word functor read on codes, carries onto the images of the second**:
every image under the second word functor of a map between the words of codes of two words is, up to identifications
of equal objects, the image of a map between the two words. -/
theorem exists_mapA_comp_precomp (Φ₁ : WordFunctor dK dK' V W) (Φ₂ : WordFunctor dK' dK'' Λ U) (code : L → ℕ)
    (hV₂ : ∀ l, Λ (code l) = W l)
    (hfull : ∀ {X Y : Word L} (k : real W X ⟶ real W Y), ∃ g, Φ₁.map g = k)
    (ix : Λ' ⊕ κ → L) (hV : ∀ x, V (ix x) = gl R D x) (hW : ∀ x, U (code (ix x)) = gl R' D' x)
    {X Y : Word (Λ' ⊕ κ)} (k : real Λ (wmap code (wmap ix X)) ⟶ real Λ (wmap code (wmap ix Y)))
    (p : real (gl R' D') X = real U (wmap code (wmap ix X)))
    (q : real U (wmap code (wmap ix Y)) = real (gl R' D') Y) :
    ∃ f₀ : real (gl R D) X ⟶ real (gl R D) Y,
      mapA (Φ₁.comp (wfPrecomp Φ₂ hV₂)) ix hV hW f₀ = eqToHom p ≫ Φ₂.map k ≫ eqToHom q := by
  obtain ⟨g, hg⟩ := hfull (eqToHom (real_wmap_of hV₂ (wmap ix X)).symm ≫ k ≫
    eqToHom (real_wmap_of hV₂ (wmap ix Y)))
  refine ⟨eqToHom (real_wmap_of hV X).symm ≫ g ≫ eqToHom (real_wmap_of hV Y), ?_⟩
  rw [mapA_def, alphaF, WordFunctor.relabelT_map, wfPrecomp_map, wfPmap, WordFunctor.comp_map, wfPrecomp_map,
    wfPmap]
  simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, Category.comp_id]
  rw [hg]
  simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, Category.comp_id]

end Cast

/-! ### Realized maps between the words of the shape -/

section Nat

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

/-- The word of codes of a word of the shape in the balanced data with outer letters. -/
theorem word_real_gl (X : Word (Bool ⊕ κ)) :
    (real (gl (extR (tcSymReal Od G₀ e) R D z (natOuter Od G₀ Oc (gOb Od e R D Gs gc inp Ob')))
      (extD (tcSymReal Od G₀ e) R D z (natOuter Od G₀ Oc (gOb Od e R D Gs gc inp Ob')))) X).word =
      wmap (gcode Od G₀ e R D z Gs gc inp) (wmap .inl X) := by
  have h1 := real_congr_letters (fun x => (gW_inl Od G₀ e R D z Gs gc inp Oc Ob' x).symm) X
  have h2 := real_comp_wmap (W' := cLet id (gEA Od G₀ e R D z Gs gc inp Oc Ob'))
    (σ := fun x : Bool ⊕ κ => gcode Od G₀ e R D z Gs gc inp (.inl x)) X
  rw [h1, h2, real_cLet, wmap_comp]
  rfl

/-- **A realized map between two words of the shape is carried**: it is the image under the word functor of the
named objects of a map between the same words of the symmetric ranges. -/
theorem carriedW_of_gNat {X Y : Word (Bool ⊕ κ)}
    {φ : real (gl (extR (tcSymReal Od G₀ e) R D z (natOuter Od G₀ Oc (gOb Od e R D Gs gc inp Ob')))
        (extD (tcSymReal Od G₀ e) R D z (natOuter Od G₀ Oc (gOb Od e R D Gs gc inp Ob')))) X ⟶
      real (gl (extR (tcSymReal Od G₀ e) R D z (natOuter Od G₀ Oc (gOb Od e R D Gs gc inp Ob')))
        (extD (tcSymReal Od G₀ e) R D z (natOuter Od G₀ Oc (gOb Od e R D Gs gc inp Ob')))) Y}
    (h : GNat Od G₀ e R D z Gs gc inp Wc Oc Ob' cv hcv φ) :
    CarriedW (gΨ Od G₀ e R D z Gs gc inp Wc Oc Ob' cv hcv) .inl (gV_inl Od e R D Gs gc inp)
      (gW_inl Od G₀ e R D z Gs gc inp Oc Ob') φ := by
  have h' := h
  obtain ⟨f, hf⟩ := h'
  have hX := word_real_gl Od G₀ e R D z Gs gc inp Oc Ob' X
  have hY := word_real_gl Od G₀ e R D z Gs gc inp Oc Ob' Y
  have pX : real (gl (extR (tcSymReal Od G₀ e) R D z (natOuter Od G₀ Oc (gOb Od e R D Gs gc inp Ob')))
      (extD (tcSymReal Od G₀ e) R D z (natOuter Od G₀ Oc (gOb Od e R D Gs gc inp Ob')))) X =
      real (cLet id (gEA Od G₀ e R D z Gs gc inp Oc Ob'))
        (wmap (gcode Od G₀ e R D z Gs gc inp) (wmap .inl X)) := by
    rw [real_cLet, ← hX]
  have qY : real (cLet id (gEA Od G₀ e R D z Gs gc inp Oc Ob'))
        (wmap (gcode Od G₀ e R D z Gs gc inp) (wmap .inl Y)) =
      real (gl (extR (tcSymReal Od G₀ e) R D z (natOuter Od G₀ Oc (gOb Od e R D Gs gc inp Ob')))
        (extD (tcSymReal Od G₀ e) R D z (natOuter Od G₀ Oc (gOb Od e R D Gs gc inp Ob')))) Y := by
    rw [real_cLet, ← hY]
  obtain ⟨f₀, hf₀⟩ := exists_mapA_comp_precomp (widenWF (gV Od e R D Gs gc inp))
    (natΦ (natReal Od G₀) (natLetter Od G₀ e R D z Wc (gOb Od e R D Gs gc inp Ob'))
      (natLetterIso Od G₀ e R D z Wc Oc (gOb Od e R D Gs gc inp Ob') cv)
      (natLetterIso_unitary Od G₀ e R D z Wc Oc (gOb Od e R D Gs gc inp Ob') cv hcv))
    (gcode Od G₀ e R D z Gs gc inp) (natLetter_gcode Od G₀ e R D z Gs gc inp Wc Ob')
    (fun k => widenWF_full _ k) .inl (gV_inl Od e R D Gs gc inp) (gW_inl Od G₀ e R D z Gs gc inp Oc Ob')
    (eqToHom (congrArg (real (natLetter Od G₀ e R D z Wc (gOb Od e R D Gs gc inp Ob'))) hX.symm) ≫ f ≫
      eqToHom (congrArg (real (natLetter Od G₀ e R D z Wc (gOb Od e R D Gs gc inp Ob'))) hY))
    pX qY
  refine ⟨f₀, Eq.symm (hf₀.trans ?_)⟩
  exact WordFunctor.eqToHom_map_conj_eq (natΦ (natReal Od G₀) (natLetter Od G₀ e R D z Wc (gOb Od e R D Gs gc inp Ob'))
      (natLetterIso Od G₀ e R D z Wc Oc (gOb Od e R D Gs gc inp Ob') cv)
      (natLetterIso_unitary Od G₀ e R D z Wc Oc (gOb Od e R D Gs gc inp Ob') cv hcv)) hX.symm hY.symm φ f
    (real_cLet _) (real_cLet _).symm hf
    (congrArg (real (natLetter Od G₀ e R D z Wc (gOb Od e R D Gs gc inp Ob'))) hX.symm)
    (congrArg (real (natLetter Od G₀ e R D z Wc (gOb Od e R D Gs gc inp Ob'))) hY) pX qY

end Nat

/-! ### The answer tests of the decoding at the cut letters -/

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

/-- **The membership maps of the answer tests of the decoding of the graded table at the cut letters are carried**
when the original generators are realized maps (for Theorem 44.4): they are realized maps between words of the
shape. -/
theorem cutTab_decMaps_carried
    (hci : (cutTab Od G₀ e R D z Gs gc inp Wc Oc UB cv hcv NZc eJ Rz hRz hz₀ hEq grade hvG).CutIns)
    (gens : List (OrigGen (tcSymReal Od G₀ e) R D z (natOuter Od G₀ Oc (gOb Od e R D Gs gc inp (brObs Od UB)))))
    (hgens : ∀ og ∈ gens, GNat Od G₀ e R D z Gs gc inp Wc Oc (brObs Od UB) cv hcv og.φ) :
    ∀ μ ∈ (cutTab Od G₀ e R D z Gs gc inp Wc Oc UB cv hcv NZc eJ Rz hRz hz₀ hEq grade hvG).decMaps hci gens,
      CarriedW (gΨ Od G₀ e R D z Gs gc inp Wc Oc (brObs Od UB) cv hcv) .inl (gV_inl Od e R D Gs gc inp)
        (gW_inl Od G₀ e R D z Gs gc inp Oc (brObs Od UB)) μ.2.2 := fun μ hμ =>
  carriedW_of_gNat Od G₀ e R D z Gs gc inp Wc Oc (brObs Od UB) cv hcv
    ((cutTab Od G₀ e R D z Gs gc inp Wc Oc UB cv hcv NZc eJ Rz hRz hz₀ hEq grade hvG).decMaps_closed hci
      NatB.map_closed (cutTab_compIn Od G₀ e R D z Gs gc inp Wc Oc UB cv hcv NZc eJ Rz hRz hz₀ hEq grade hvG) gens
      hgens μ hμ)

end Cut

end SymPlGH.Decision.Compile.Bal.OddCol
