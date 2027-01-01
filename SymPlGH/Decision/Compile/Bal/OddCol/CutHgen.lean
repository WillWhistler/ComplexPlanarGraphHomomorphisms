module

public import SymPlGH.Decision.Compile.Bal.OddCol.CutMems
public import SymPlGH.Decision.Compile.Bal.OddCol.NatCarry

/-!
# Bounded expressions of the listed maps of the graded table at the cut letters (Section 44)

Theorem 44.4 (Lemma 43.8 is applied with `d₀` in place of `d`. The only additional tests that depend on the
resulting generator lists are those internal to Lemma 43.2 and the wraps of the generating arrows; since `T`
is full, the required maps belong to `T`) with Section 44 and Theorem 44.4. When every map
of the symmetric ranges of the natural category between words of at most `d₀` leaves in all has an expression of at
most `E₀` constructors in the moved listed generators of the shape, then every listed membership map of the graded
table at the cut letters and of the answer tests of its decoding, between words of at most `d₀` leaves in all, has an
expression of at most `E₀` constructors in the listed generators of the shape carried into the balanced data
(`cutTab_hgen`): it is the carried map of a map between the same words (`gTab_memList_carried`,
`cutTab_decMaps_carried`), and expressions are carried along the word functor of the named objects.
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
open SymPlGH.Evaluation.Odd.Chains SymPlGH.Evaluation.Odd.Chains.BimCat

attribute [local instance] karoubiLinear
attribute [local instance] IdempotentCompletion.monoidal
attribute [local instance] CompactOpening.karoubi_monoidal_preadditive
attribute [local instance] CompactOpening.karoubi_monoidal_linear

universe u v u' v'

section Generic

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}
  {C' : Type u'} [Category.{v'} C'] [MonoidalCategory C'] [Preadditive C'] [Linear ℂ C']
  [MonoidalPreadditive C'] [MonoidalLinear ℂ C'] {d' : MonoidalDagger C'}
  {Nm : Type} {V : Nm → C} {W : Nm → C'} {κ Λ : Type} {R : κ → C} {D : Λ → C} {R' : κ → C'} {D' : Λ → C'}
  {Ψ : WordFunctor d d' V W} {ix : Λ ⊕ κ → Nm} {hV : ∀ x, V (ix x) = gl R D x}
  {hW : ∀ x, W (ix x) = gl R' D' x}

/-- **A carried map between short words has a bounded expression in any family equal to the carried generators.** -/
theorem genN_of_carriedW_of_eq {G : ∀ X Y : Word (Λ ⊕ κ), Set (real (gl R D) X ⟶ real (gl R D) Y)}
    {G' : ∀ X Y : Word (Λ ⊕ κ), Set (real (gl R' D') X ⟶ real (gl R' D') Y)} (hG : mapGens Ψ ix hV hW G = G')
    {E₀ d₀ : ℕ} (hall : GenAll d R D G E₀ d₀) {X Y : Word (Λ ⊕ κ)} (hXY : wleaves X + wleaves Y ≤ d₀)
    {f : real (gl R' D') X ⟶ real (gl R' D') Y} (h : CarriedW Ψ ix hV hW f) : GenN d' R' D' G' E₀ f := by
  subst hG
  exact genN_of_carriedW hall hXY h

end Generic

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

/-- **Every listed map of the graded table at the cut letters and of the answer tests of its decoding has a bounded
expression in the listed generators of the shape** (Theorem 44.4 with Lemma 43.8): when every map of
the symmetric ranges
of the natural category between words of at most `d₀` leaves in all has an expression of at most `E₀` constructors in
the moved listed generators, when the original generators of the decoding are realized maps, and when every listed map
is a map between words of at most `d₀` leaves in all. -/
theorem cutTab_hgen {E₀ d₀ : ℕ}
    (hall : GenAll (DaggerKaroubi.monoidalDagger (symDagger (naturalDagger Od.Xs) e.hom))
      (fun i => symMove e (R i)) (fun a => symMove e (D a)) (symMoveGens e R D (listedGens Gs)) E₀ d₀)
    (hci : (cutTab Od G₀ e R D z Gs gc inp Wc Oc UB cv hcv NZc eJ Rz hRz hz₀ hEq grade hvG).CutIns)
    (gens : List (OrigGen (tcSymReal Od G₀ e) R D z (natOuter Od G₀ Oc (gOb Od e R D Gs gc inp (brObs Od UB)))))
    (hgens : ∀ og ∈ gens, GNat Od G₀ e R D z Gs gc inp Wc Oc (brObs Od UB) cv hcv og.φ)
    (hleaf : ∀ μ ∈ (cutTab Od G₀ e R D z Gs gc inp Wc Oc UB cv hcv NZc eJ Rz hRz hz₀ hEq grade hvG).memList ++
      (cutTab Od G₀ e R D z Gs gc inp Wc Oc UB cv hcv NZc eJ Rz hRz hz₀ hEq grade hvG).decMaps hci gens,
      wleaves μ.1 + wleaves μ.2.1 ≤ d₀) :
    ∀ μ ∈ (cutTab Od G₀ e R D z Gs gc inp Wc Oc UB cv hcv NZc eJ Rz hRz hz₀ hEq grade hvG).memList ++
      (cutTab Od G₀ e R D z Gs gc inp Wc Oc UB cv hcv NZc eJ Rz hRz hz₀ hEq grade hvG).decMaps hci gens,
      GenN (BalObj.monoidalDagger (extA (tcSymReal Od G₀ e) R D z
          (natOuter Od G₀ Oc (gOb Od e R D Gs gc inp (brObs Od UB)))))
        (extR (tcSymReal Od G₀ e) R D z (natOuter Od G₀ Oc (gOb Od e R D Gs gc inp (brObs Od UB))))
        (extD (tcSymReal Od G₀ e) R D z (natOuter Od G₀ Oc (gOb Od e R D Gs gc inp (brObs Od UB))))
        (listedGens (extGens (tcSymReal Od G₀ e) R D z (natOuter Od G₀ Oc (gOb Od e R D Gs gc inp (brObs Od UB))) Gs))
        E₀ μ.2.2 := by
  have h₁ : ∀ μ ∈ (cutTab Od G₀ e R D z Gs gc inp Wc Oc UB cv hcv NZc eJ Rz hRz hz₀ hEq grade hvG).memList,
      CarriedW (gΨ Od G₀ e R D z Gs gc inp Wc Oc (brObs Od UB) cv hcv) .inl (gV_inl Od e R D Gs gc inp)
        (gW_inl Od G₀ e R D z Gs gc inp Oc (brObs Od UB)) μ.2.2 := by
    intro μ h
    exact gTab_memList_carried Od G₀ e R D z Gs gc inp Wc Oc (brObs Od UB) cv hcv hEq _ _ _ _ _ _ _ _ _ _ _ _ μ h
  have h₂ := cutTab_decMaps_carried Od G₀ e R D z Gs gc inp Wc Oc UB cv hcv NZc eJ Rz hRz hz₀ hEq grade hvG hci
    gens hgens
  intro μ hμ
  have h₃ := List.mem_append.1 hμ
  have hc : CarriedW (gΨ Od G₀ e R D z Gs gc inp Wc Oc (brObs Od UB) cv hcv) .inl (gV_inl Od e R D Gs gc inp)
      (gW_inl Od G₀ e R D z Gs gc inp Oc (brObs Od UB)) μ.2.2 := by
    cases h₃ with
    | inl h => exact h₁ μ h
    | inr h => exact h₂ μ h
  exact genN_of_carriedW_of_eq hEq hall (hleaf μ hμ) hc

end SymPlGH.Decision.Compile.Bal.OddCol
