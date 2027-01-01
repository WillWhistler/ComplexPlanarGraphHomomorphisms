module

public import SymPlGH.Evaluation.Odd.Detectors.NativeLifts
public import SymPlGH.Evaluation.Odd.Detectors.Alpha.LiftDuals
public import SymPlGH.Evaluation.Odd.Detectors.Alpha.LiftIota
public import SymPlGH.Evaluation.Odd.Detectors.Alpha.LiftPair

/-!
# The Gram identity of the pair criterion and the self-mates of the lifts on the native span (Section 44)

Section 44 (the identity of Lemma 15.16(b) at the full chain, the Frobenius dualities of the chains; the
ambient arrows are the spans of the native diagrams).

The words of the lifts over the native span read their powers, inclusions, squares and the Frobenius cups of their
chain words by the underlying maps (`native_powRead`, `native_liftIncl`, `native_liftSquare`, `native_wcup`,
`native_wshift`, `native_wrevIso`, `native_wcupPow`), so the Gram identity of the pair criterion for the lifts
(`Gram`) and their self-mates (`SelfMate`) hold for the native lifts (`native_gram`, `native_selfMate`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Detectors.Alpha

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains
  SymPlGH.Evaluation.Odd.Detectors

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C} {act : ActualClass d}
  {D : ChainData d act} {Pk : Type} {S : Pk → D.ProbeSide} [D.FamilyLaws S] {Ξ : Type} {side : Ξ → Pk}
  (X : ∀ x, TotalZeroLift (S (side x)))

-- The recursion of the powers on a variable exponent unfolds only without smart unfolding.
set_option smartUnfolding false in
/-- **The native powers of a probe read on their chain words by the underlying maps.** -/
theorem native_powRead (b : Pk) : ∀ n, (powRead (nativeLifts X) b n).1 = powRead X b n
  | 0 => rfl
  | n + 1 => by
    change (S b).probe.obj ◁ (powRead (nativeLifts X) b n).1 = (S b).probe.obj ◁ powRead X b n
    rw [native_powRead b n]
    rfl

-- The recursion of the powers on a variable exponent unfolds only without smart unfolding.
set_option smartUnfolding false in
/-- **The native inclusions of the lifts into their chain words have the underlying inclusions.** -/
theorem native_liftIncl (x : Ξ) : (liftIncl (nativeLifts X) x).hom.1 = (liftIncl X x).hom := by
  change (X x).incl ≫ (powRead (nativeLifts X) (side x) (X x).n).1 = (X x).incl ≫ powRead X (side x) (X x).n
  rw [native_powRead]
  rfl

-- The reading of the chain words on a variable exponent unfolds only without smart unfolding.
set_option smartUnfolding false in
/-- **The identifications of equal native chain words have the underlying identifications.** -/
theorem native_eqToHom_pwW (b : Pk) {m m' : ℕ} (h : m = m') :
    (eqToHom (congrArg (pwW (nativeLifts X) b) h)).hom.1 = (eqToHom (congrArg (pwW X b) h)).hom := by
  subst h
  rfl

variable (hn : ∀ x, (X x).n = 2)

-- The recursion of the powers on a variable exponent unfolds only without smart unfolding.
set_option smartUnfolding false in
/-- **The native inclusions of the lifts into the squares of their probes have the underlying inclusions.** -/
theorem native_liftSquare (x : Ξ) : (liftSquare (nativeLifts X) hn x).hom.1 = (liftSquare X hn x).hom := by
  change (liftIncl (nativeLifts X) x).hom.1 ≫ (eqToHom (congrArg (pwW (nativeLifts X) (side x)) (hn x))).hom.1 ≫
      ((S (side x)).probe.obj ◁ (ρ_ (S (side x)).probe.obj).hom) =
    (liftIncl X x).hom ≫ (eqToHom (congrArg (pwW X (side x)) (hn x))).hom ≫
      ((S (side x)).probe.obj ◁ (ρ_ (S (side x)).probe.obj).hom)
  rw [native_liftIncl, native_eqToHom_pwW X (side x) (hn x)]
  rfl

-- The recursion of the powers on a variable exponent unfolds only without smart unfolding.
set_option smartUnfolding false in
/-- **The Gram identity of the pair criterion for the native lifts** (Section 44) from that of the lifts. -/
theorem native_gram (gram : Gram X hn) : Gram (nativeLifts X) hn := fun x => by
  obtain ⟨s, hs, e⟩ := gram x
  refine ⟨s, hs, NativeSpan.hom_ext ?_⟩
  change (s : ℂ) • (((S (side x)).probe.obj ◁ d.adjoint (S (side x)).probe.mul) ≫ (α_ _ _ _).inv ≫
      ((d.adjoint (liftSquare (nativeLifts X) hn x).hom.1 ≫ (liftSquare (nativeLifts X) hn x).hom.1) ▷
        (S (side x)).probe.obj) ≫ (α_ _ _ _).hom ≫ ((S (side x)).probe.obj ◁ (S (side x)).probe.mul)) = 𝟙 _
  rw [native_liftSquare]
  exact e

/-! ### The self-mates -/

-- The recursion of the chain words on a variable exponent unfolds only without smart unfolding.
set_option smartUnfolding false in
/-- **The native nested cups of the chain words have the underlying nested cups.** -/
theorem native_wcup (b : Pk) :
    ∀ n, (wcup (d := NativeSpan.dagger act) (nativeLifts X) b n).hom.1 = (wcup (d := d) X b n).hom
  | 0 => rfl
  | n + 1 => by
    change nestCup ((S b).probe.unit ≫ d.adjoint (S b).probe.mul)
        (wcup (d := NativeSpan.dagger act) (nativeLifts X) b n).hom.1 =
      nestCup ((S b).probe.unit ≫ d.adjoint (S b).probe.mul) (wcup (d := d) X b n).hom
    rw [native_wcup b n]
    rfl

-- The recursion of the chain words on a variable exponent unfolds only without smart unfolding.
set_option smartUnfolding false in
/-- The native chain shifts are the chain shifts. -/
theorem native_wshift (b : Pk) : ∀ n, (wshift (nativeLifts X) b n).hom.hom.1 = (wshift X b n).hom.hom
  | 0 => rfl
  | n + 1 => by
    change (α_ (S b).probe.obj (aread (lobj X) (powWord (Ξ := Ξ) b n)) (S b).probe.obj).hom ≫
        ((S b).probe.obj ◁ (wshift (nativeLifts X) b n).hom.hom.1) =
      (α_ (S b).probe.obj (aread (lobj X) (powWord (Ξ := Ξ) b n)) (S b).probe.obj).hom ≫
        ((S b).probe.obj ◁ (wshift X b n).hom.hom)
    rw [native_wshift b n]
    rfl

-- The recursion of the chain words on a variable exponent unfolds only without smart unfolding.
set_option smartUnfolding false in
/-- The native reversal isomorphisms are the reversal isomorphisms. -/
theorem native_wrevIso (b : Pk) : ∀ n, (wrevIso (nativeLifts X) b n).hom.hom.1 = (wrevIso X b n).hom.hom
  | 0 => rfl
  | n + 1 => by
    change ((wrevIso (nativeLifts X) b n).hom.hom.1 ▷ (S b).probe.obj) ≫ (wshift (nativeLifts X) b n).hom.hom.1 =
      ((wrevIso X b n).hom.hom ▷ (S b).probe.obj) ≫ (wshift X b n).hom.hom
    rw [native_wrevIso b n, native_wshift]
    rfl

-- The recursion of the chain words on a variable exponent unfolds only without smart unfolding.
set_option smartUnfolding false in
/-- **The native Frobenius cups of the chain words have the underlying cups.** -/
theorem native_wcupPow (b : Pk) (n : ℕ) :
    (wcupPow (d := NativeSpan.dagger act) (nativeLifts X) b n).hom.1 = (wcupPow (d := d) X b n).hom := by
  change (wcup (d := NativeSpan.dagger act) (nativeLifts X) b n).hom.1 ≫
      (aread (lobj X) (powWord (Ξ := Ξ) b n) ◁ (wrevIso (nativeLifts X) b n).hom.hom.1) =
    (wcup (d := d) X b n).hom ≫ (aread (lobj X) (powWord (Ξ := Ξ) b n) ◁ (wrevIso X b n).hom.hom)
  rw [native_wcup, native_wrevIso]
  rfl

-- The recursion of the chain words on a variable exponent unfolds only without smart unfolding.
set_option smartUnfolding false in
/-- **The native lifts are their own mates** (Section 44) when the lifts are. -/
theorem native_selfMate (mate : SelfMate (d := d) X) : SelfMate (d := NativeSpan.dagger act) (nativeLifts X) :=
  fun x => InducedCategory.hom_ext (NativeSpan.hom_ext (by
    have e := congrArg InducedCategory.Hom.hom (mate x)
    change (wcupPow (d := NativeSpan.dagger act) (nativeLifts X) (side x) (X x).n).hom.1 ≫
        ((d.adjoint (liftIncl (nativeLifts X) x).hom.1 ≫ (liftIncl (nativeLifts X) x).hom.1) ▷
          aread (lobj X) (powWord (Ξ := Ξ) (side x) (X x).n)) =
      (wcupPow (d := NativeSpan.dagger act) (nativeLifts X) (side x) (X x).n).hom.1 ≫
        (aread (lobj X) (powWord (Ξ := Ξ) (side x) (X x).n) ◁
          (d.adjoint (liftIncl (nativeLifts X) x).hom.1 ≫ (liftIncl (nativeLifts X) x).hom.1))
    rw [native_wcupPow, native_liftIncl]
    exact e))

end SymPlGH.Evaluation.Odd.Detectors.Alpha
