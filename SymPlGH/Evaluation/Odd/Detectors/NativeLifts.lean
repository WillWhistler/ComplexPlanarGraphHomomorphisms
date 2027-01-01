module

public import SymPlGH.Evaluation.Odd.Detectors.NativeProbes
public import SymPlGH.Evaluation.Odd.Detectors.Alpha.Lifted
public import SymPlGH.Evaluation.Odd.Detectors.Alpha.LiftPassages
public import SymPlGH.Literature.CompactOpeningRegularRepresentation

/-!
# The total-zero lifts of a chain datum on the native span (Section 44, Lemma 15.16)

Section 44 (the detectors are the lifts with their own passages; the ambient arrows are the spans of
the native diagrams), Lemma 15.16 (the lifts and their passages through the words, the anchor rule),
Lemma 15.16 (the realized units, the symmetry of the crossings).

The total-zero lifts of a lawful family of probe sides and the hypotheses of the lift detectors, read on the native span
over the native chain datum, keeping every underlying map:

* `TotalZeroLift.native`: **a total-zero lift on the native span**, with the maps of its passages through the letters
  and the words (`native_letterPassage_map`, `native_wordPassage_map`);
* `native_wordNatural`, `TotalZeroLift.native_anchorLaw`: the naturality equation on the words and the anchor rule;
* `Alpha.native_powIncl`, `Alpha.native_lincl`, `Alpha.native_liftCross`: the realizations and the crossings of the
  lifts; `Alpha.native_liftSymm`, `Alpha.native_fix`, `Alpha.native_hut`, `Alpha.native_hru`: the symmetry of the
  crossings, the fixed tensors of units, the realized units passed literally, and the left inverses of the units;
* `NativeSpan.rowState`, `NativeSpan.finiteDimensional`, `NativeSpan.unit_ne_zero`: the faithful positive states, the
  finite dimension of the maps and the nonzero unit of the native span.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Detectors

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains
open SymPlGH.Decision.Spaces.Pair (lact ract)

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C} {act : ActualClass d} {D : ChainData d act}

namespace TotalZeroLift

-- The recursion of the powers on a variable exponent unfolds only without smart unfolding.
set_option smartUnfolding false in
/-- **A total-zero lift read on the native span**: the same range and inclusion, whose projection passes the native
passages of the powers. -/
def native {s : D.ProbeSide} (hm : s.probe.mul ∈ act.actual) (hu : s.probe.unit ∈ act.actual)
    (X : TotalZeroLift s) : TotalZeroLift (s.native hm hu) where
  n := X.n
  range := NativeSpan.of act X.range
  incl := NativeSpan.actualMk X.incl X.incl_actual
  incl_actual := X.incl_actual
  incl_iso := NativeSpan.hom_ext X.incl_iso
  passes b := NativeSpan.hom_ext (by
    change ((d.adjoint X.incl ≫ X.incl) ▷ D.letter b) ≫ ((s.native hm hu).powerPassage b X.n).map.1 =
      ((s.native hm hu).powerPassage b X.n).map.1 ≫ (D.letter b ◁ (d.adjoint X.incl ≫ X.incl))
    rw [s.native_powerPassage_map hm hu]
    exact X.passes b)

variable {s : D.ProbeSide} (hm : s.probe.mul ∈ act.actual) (hu : s.probe.unit ∈ act.actual) (X : TotalZeroLift s)

-- The recursion of the powers on a variable exponent unfolds only without smart unfolding.

-- The recursion of the powers on a variable exponent unfolds only without smart unfolding.
set_option smartUnfolding false in
/-- **The passages of a native lift through the letters have the maps of the passages of the lift.** -/
theorem native_letterPassage_map (b : Bool) :
    ((X.native hm hu).letterPassage b).map.1 = (X.letterPassage b).map := by
  change (X.incl ▷ D.letter b) ≫ ((s.native hm hu).powerPassage b X.n).map.1 ≫ (D.letter b ◁ d.adjoint X.incl) =
    (X.incl ▷ D.letter b) ≫ (s.powerPassage b X.n).map ≫ (D.letter b ◁ d.adjoint X.incl)
  rw [s.native_powerPassage_map hm hu]
  rfl

-- The recursion of the words on a variable word unfolds only without smart unfolding.
set_option smartUnfolding false in
/-- **The passages of a native lift through the words have the maps of the passages of the lift.** -/
theorem native_wordPassage_map (T : List Bool) :
    ((X.native hm hu).wordPassage T).map.1 = (X.wordPassage T).map :=
  D.native_cablePassage_map (X.native_letterPassage_map hm hu) T

-- The recursion of the words on a variable word unfolds only without smart unfolding.
set_option smartUnfolding false in
/-- **The naturality equation on the words for a native lift is the naturality equation for the underlying map.** -/
theorem native_wordNatural {T T' : List Bool} (f : D.native.wordObj T ⟶ D.native.wordObj T') :
    WordNatural (X.native hm hu).wordPassage f ↔ WordNatural X.wordPassage f.1 := by
  unfold WordNatural
  constructor
  · intro h
    have h1 := congrArg Subtype.val h
    change (X.range ◁ f.1) ≫ ((X.native hm hu).wordPassage T').map.1 =
      ((X.native hm hu).wordPassage T).map.1 ≫ (f.1 ▷ X.range) at h1
    rwa [native_wordPassage_map, native_wordPassage_map] at h1
  · intro h
    apply NativeSpan.hom_ext
    change (X.range ◁ f.1) ≫ ((X.native hm hu).wordPassage T').map.1 =
      ((X.native hm hu).wordPassage T).map.1 ≫ (f.1 ▷ X.range)
    rw [native_wordPassage_map, native_wordPassage_map]
    exact h

-- The recursion of the words on a variable word unfolds only without smart unfolding.
set_option smartUnfolding false in
/-- **The anchor rule for a native lift** (Lemma 15.16) from the anchor rule of the lift. -/
theorem native_anchorLaw (law : Alpha.AnchorLaw X.wordPassage) : Alpha.AnchorLaw (X.native hm hu).wordPassage := by
  intro T T' f hf g h z ρ hgf hg hh hρ hz
  rw [native_wordNatural] at hg hh ⊢
  exact law T T' f.1 hf g.1 h.1 z.1 ρ.1 (congrArg Subtype.val hgf) hg hh (congrArg Subtype.val hρ)
    (congrArg Subtype.val hz)

end TotalZeroLift

end SymPlGH.Evaluation.Odd.Detectors

namespace SymPlGH.Evaluation.Odd.Detectors.Alpha

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains
  SymPlGH.Evaluation.Odd.Detectors

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C} {act : ActualClass d}
  {D : ChainData d act} {Pk : Type} {S : Pk → D.ProbeSide} [D.FamilyLaws S]
  (real : ∀ b, ProbeRealization D (S b)) {Ξ : Type} {side : Ξ → Pk} (X : ∀ x, TotalZeroLift (S (side x)))

/-- The realizations of the probes of a lawful family read on the native span. -/
abbrev nativeReal : ∀ b, ProbeRealization D.native (D.nativeSides S b) :=
  fun b => (real b).native (ChainData.FamilyLaws.mul_actual (S := S) b) (ChainData.FamilyLaws.unit_actual (S := S) b)

/-- The total-zero lifts of a lawful family read on the native span. -/
abbrev nativeLifts : ∀ x, TotalZeroLift (D.nativeSides S (side x)) :=
  fun x => (X x).native (ChainData.FamilyLaws.mul_actual (S := S) (side x))
    (ChainData.FamilyLaws.unit_actual (S := S) (side x))

-- The recursion of the powers of a word on a variable exponent unfolds only without smart unfolding.
set_option smartUnfolding false in
/-- **The powers of the native realizations have the underlying powers of the realizations.** -/
theorem native_powIncl (b : Pk) : ∀ n, (powIncl (nativeReal real) b n).1 = powIncl real b n
  | 0 => rfl
  | n + 1 => by
    change ((real b).incl ⊗ₘ (powIncl (nativeReal real) b n).1) ≫
        (D.native.appendInv (real b).word (pw (real b).word n)).1 =
      ((real b).incl ⊗ₘ powIncl real b n) ≫ D.appendInv (real b).word (pw (real b).word n)
    rw [native_powIncl b n, D.native_appendInv]
    rfl

-- The match of the letters of the alphabet on a variable letter unfolds only without smart unfolding.
set_option smartUnfolding false in
/-- **The native realizations of the letters of the alphabet have the underlying realizations.** -/
theorem native_lincl : ∀ l, (lincl (nativeReal real) (nativeLifts X) l).1 = lincl real X l
  | .inl _ => rfl
  | .inr (.inl _) => rfl
  | .inr (.inr x) => by
    change (X x).incl ≫ (powIncl (nativeReal real) (side x) (X x).n).1 = (X x).incl ≫ powIncl real (side x) (X x).n
    rw [native_powIncl]
    rfl

-- The recursion of the words on a variable word unfolds only without smart unfolding.
set_option smartUnfolding false in
/-- **The native crossings of the lifts have the underlying crossings.** -/
theorem native_liftCross (x y : Ξ) : (liftCross (nativeReal real) (nativeLifts X) x y).1 = liftCross real X x y := by
  change ((X x).range ◁ (lincl (nativeReal real) (nativeLifts X) (.inr (.inr y))).1) ≫
      ((nativeLifts X x).wordPassage (lword real X (.inr (.inr y)))).map.1 ≫
      (d.adjoint (lincl (nativeReal real) (nativeLifts X) (.inr (.inr y))).1 ▷ (X x).range) =
    ((X x).range ◁ lincl real X (.inr (.inr y))) ≫ ((X x).wordPassage (lword real X (.inr (.inr y)))).map ≫
      (d.adjoint (lincl real X (.inr (.inr y))) ▷ (X x).range)
  rw [native_lincl, TotalZeroLift.native_wordPassage_map]
  rfl

/-- **The symmetry of the crossings of the native lifts** (Section 15). -/
theorem native_liftSymm (symm : LiftSymm real X) : LiftSymm (nativeReal real) (nativeLifts X) := fun x y =>
  NativeSpan.hom_ext (by
    change (liftCross (nativeReal real) (nativeLifts X) x y).1 ≫ (liftCross (nativeReal real) (nativeLifts X) y x).1 =
      𝟙 _
    rw [native_liftCross, native_liftCross]
    exact symm x y)

-- The recursion of the powers on a variable exponent unfolds only without smart unfolding.
set_option smartUnfolding false in
/-- **The native projections of the lifts fix the native tensors of units** (Section 15). -/
theorem native_fix (fix : ∀ x, (S (side x)).unitPow (X x).n ≫ (X x).proj = (S (side x)).unitPow (X x).n) :
    ∀ x, (D.nativeSides S (side x)).unitPow (nativeLifts X x).n ≫ (nativeLifts X x).proj =
      (D.nativeSides S (side x)).unitPow (nativeLifts X x).n := fun x =>
  NativeSpan.hom_ext (by
    change ((D.nativeSides S (side x)).unitPow (X x).n).1 ≫ (X x).proj =
      ((D.nativeSides S (side x)).unitPow (X x).n).1
    rw [ChainData.ProbeSide.native_unitPow]
    exact fix x)

-- The recursion of the words on a variable word unfolds only without smart unfolding.
set_option smartUnfolding false in
/-- **The realized units of the native family are passed literally by the native probes** (Section 15). -/
theorem native_hut (hut : ∀ a b, (D.probeWordPassage (S a) (real b).word).Transparent
    ((S b).probe.unit ≫ (real b).incl)) :
    ∀ a b, (D.native.probeWordPassage (D.nativeSides S a) (nativeReal real b).word).Transparent
      ((D.nativeSides S b).probe.unit ≫ (nativeReal real b).incl) := fun a b =>
  NativeSpan.hom_ext (by
    change (ρ_ (S a).probe.obj).inv ≫ ((S a).probe.obj ◁ ((S b).probe.unit ≫ (real b).incl)) ≫
        (D.native.probeWordPassage (D.nativeSides S a) (real b).word).map.1 =
      (λ_ (S a).probe.obj).inv ≫ (((S b).probe.unit ≫ (real b).incl) ▷ (S a).probe.obj)
    rw [D.native_probeWordPassage_map]
    exact hut a b)

end SymPlGH.Evaluation.Odd.Detectors.Alpha

namespace SymPlGH.Evaluation.Odd.Structure.NativeSpan

open CategoryTheory MonoidalCategory SymPlGH.ComplexDagger

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C} {act : ActualClass d}

/-- **A faithful positive state of an object, read on the native maps.** -/
def rowState {P : C} (h : d.toComplexDagger.RowState P) : (dagger act).toComplexDagger.RowState (of act P) where
  functional := h.functional.comp (act.span P P).subtype
  hermitian a := h.hermitian a.1
  positive X f := h.positive X.obj f.1
  faithful X f hf := hom_ext (h.faithful X.obj f.1 hf)

/-- **The native maps between two objects form a finite-dimensional space** when the maps of `C` do. -/
theorem finiteDimensional (fin : ∀ X Y : C, FiniteDimensional ℂ (X ⟶ Y)) (X Y : NativeSpan act) :
    FiniteDimensional ℂ (X ⟶ Y) := by
  have := fin X.obj Y.obj
  exact FiniteDimensional.finiteDimensional_submodule (act.span X.obj Y.obj)

/-- **The unit of the native span is nonzero** when that of `C` is. -/
theorem unit_ne_zero (ne : 𝟙 (𝟙_ C) ≠ 0) : 𝟙 (𝟙_ (NativeSpan act)) ≠ 0 := fun h =>
  ne (congrArg Subtype.val h)

end SymPlGH.Evaluation.Odd.Structure.NativeSpan
