module

public import SymPlGH.Evaluation.Odd.Structure.NativeSpan
public import SymPlGH.Evaluation.Odd.Detectors.Lifts
public import SymPlGH.Evaluation.Odd.Detectors.Alpha.Realized

/-!
# The chains of a support pair on the native span (Section 44)

See Section 44 (the ambient arrows are the native spans; the chains, positions, probes and passages
are actual), (Lemma 15.16).

The data of the chains of a support pair whose maps are actual, read on the native span of the actual class: every map
keeps its underlying map of `C`, so every equation between composites of actual maps holds on the native span.

* `FrobeniusAlgebra.native`, `Passage.native`: a Frobenius algebra with actual product and unit, a passage with actual
  map;
* `ChainData.native`: **the chain datum read on the native span**, with the same letters, positions, probes and
  passages; its words are the words of `C` (`ChainData.native_wordObj`, `ChainData.native_letter`), and its cabled
  passages and the comparisons of its words have the underlying maps (`ChainData.native_cablePassage_map`,
  `ChainData.native_appendInv`);
* `ChainData.ProbeSide.native`: a probe side with actual product and unit read on the native span, with the same
  powers (`native_power`) and the maps of the passages of the powers (`native_powerPassage_map`).

The words, letters and powers are recursions on a variable word, letter or exponent; their native and underlying forms
agree definitionally once the recursion unfolds, which it does without smart unfolding.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Structure

open CategoryTheory MonoidalCategory

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C} (act : ActualClass d)

namespace FrobeniusAlgebra

/-- **A Frobenius algebra with actual product and unit, read on the native span.** -/
def native (A : FrobeniusAlgebra d) (hm : A.mul ∈ act.actual) (hu : A.unit ∈ act.actual) :
    FrobeniusAlgebra (NativeSpan.dagger act) where
  obj := NativeSpan.of act A.obj
  mul := NativeSpan.actualMk A.mul hm
  unit := NativeSpan.actualMk A.unit hu
  mul_assoc := NativeSpan.hom_ext A.mul_assoc
  unit_mul := NativeSpan.hom_ext A.unit_mul
  mul_unit := NativeSpan.hom_ext A.mul_unit
  special := NativeSpan.hom_ext A.special
  frobenius := NativeSpan.hom_ext A.frobenius

end FrobeniusAlgebra

namespace Passage

/-- **A passage with actual map, read on the native span.** -/
def native {D X : C} (p : Passage d D X) (hp : p.map ∈ act.actual) :
    Passage (NativeSpan.dagger act) (NativeSpan.of act D) (NativeSpan.of act X) where
  map := NativeSpan.actualMk p.map hp
  unitary_left := NativeSpan.hom_ext p.unitary_left
  unitary_right := NativeSpan.hom_ext p.unitary_right

end Passage

end SymPlGH.Evaluation.Odd.Structure

namespace SymPlGH.Evaluation.Odd.Chains

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Structure

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C} {act : ActualClass d}

namespace ChainData

variable (D : ChainData d act)

/-- **The chain datum read on the native span**: the same letters, cup, cap, seed, positions, probes and passages, all
of them actual. -/
def native : ChainData (NativeSpan.dagger act) (NativeSpan.nativeAct act) where
  W := NativeSpan.of act D.W
  Wd := NativeSpan.of act D.Wd
  cup := NativeSpan.actualMk D.cup D.cup_actual
  cap := NativeSpan.actualMk D.cap D.cap_actual
  cup_actual := D.cup_actual
  cap_actual := D.cap_actual
  snake_W := NativeSpan.hom_ext D.snake_W
  snake_Wd := NativeSpan.hom_ext D.snake_Wd
  seed := NativeSpan.actualMk D.seed D.seed_actual
  seed_actual := D.seed_actual
  seed_iso := NativeSpan.hom_ext D.seed_iso
  hL := D.hL
  hR := D.hR
  zL i := NativeSpan.actualMk (D.zL i) (D.zL_actual i)
  zR j := NativeSpan.actualMk (D.zR j) (D.zR_actual j)
  zL_idem i j := by
    ext
    have h := D.zL_idem i j
    split_ifs at h ⊢
    · exact h
    · exact h
  zR_idem i j := by
    ext
    have h := D.zR_idem i j
    split_ifs at h ⊢
    · exact h
    · exact h
  zL_actual i := D.zL_actual i
  zR_actual j := D.zR_actual j
  P := D.P.native act D.P_mul_actual D.P_unit_actual
  Q := D.Q.native act D.Q_mul_actual D.Q_unit_actual
  P_mul_actual := D.P_mul_actual
  P_unit_actual := D.P_unit_actual
  Q_mul_actual := D.Q_mul_actual
  Q_unit_actual := D.Q_unit_actual
  P_positions := ⟨fun i => NativeSpan.hom_ext (D.P_positions.1 i), fun j => NativeSpan.hom_ext (D.P_positions.2 j)⟩
  Q_positions := ⟨fun i => NativeSpan.hom_ext (D.Q_positions.1 i), fun j => NativeSpan.hom_ext (D.Q_positions.2 j)⟩
  R := D.R.native act D.R_actual
  Rd := D.Rd.native act D.Rd_actual
  S := D.S.native act D.S_actual
  Sd := D.Sd.native act D.Sd_actual
  R_actual := D.R_actual
  Rd_actual := D.Rd_actual
  S_actual := D.S_actual
  Sd_actual := D.Sd_actual
  R_mul := NativeSpan.hom_ext D.R_mul
  R_unit := NativeSpan.hom_ext D.R_unit
  Rd_mul := NativeSpan.hom_ext D.Rd_mul
  Rd_unit := NativeSpan.hom_ext D.Rd_unit
  S_mul := NativeSpan.hom_ext D.S_mul
  S_unit := NativeSpan.hom_ext D.S_unit
  Sd_mul := NativeSpan.hom_ext D.Sd_mul
  Sd_unit := NativeSpan.hom_ext D.Sd_unit
  R_seed := NativeSpan.hom_ext D.R_seed
  S_seed := NativeSpan.hom_ext D.S_seed
  R_mate := NativeSpan.hom_ext D.R_mate
  S_mate := NativeSpan.hom_ext D.S_mate
  finite := NativeSpan.nativeAct_finite D.finite
  zL_sum := by
    ext
    exact (map_sum (act.span _ _).subtype _ _).trans D.zL_sum
  zR_sum := by
    ext
    exact (map_sum (act.span _ _).subtype _ _).trans D.zR_sum

-- The recursion of the words on a variable word unfolds only without smart unfolding.

-- The match of the letters on a variable letter unfolds only without smart unfolding.

-- The recursion of the words on a variable word unfolds only without smart unfolding.
set_option smartUnfolding false in
/-- **The cabled passages of the native chain datum have the cabled maps**: passages through the letters of the native
datum with the maps of passages of `D` are cabled along every word to the map of the cabled passage of `D`. -/
theorem native_cablePassage_map {A : C}
    {p' : ∀ b, Passage (NativeSpan.dagger act) (NativeSpan.of act A) (D.native.letter b)}
    {p : ∀ b, Passage d A (D.letter b)} (h : ∀ b, (p' b).map.1 = (p b).map) :
    ∀ T, (D.native.cablePassage p' T).map.1 = (D.cablePassage p T).map
  | [] => rfl
  | b :: T => by
    change (α_ A (D.letter b) (D.wordObj T)).inv ≫ ((p' b).map.1 ▷ D.wordObj T) ≫
        (α_ (D.letter b) A (D.wordObj T)).hom ≫ (D.letter b ◁ (D.native.cablePassage p' T).map.1) ≫
        (α_ (D.letter b) (D.wordObj T) A).inv =
      (α_ A (D.letter b) (D.wordObj T)).inv ≫ ((p b).map ▷ D.wordObj T) ≫
        (α_ (D.letter b) A (D.wordObj T)).hom ≫ (D.letter b ◁ (D.cablePassage p T).map) ≫
        (α_ (D.letter b) (D.wordObj T) A).inv
    rw [h b, native_cablePassage_map h T]
    rfl

-- The recursion of the words on a variable word unfolds only without smart unfolding.
set_option smartUnfolding false in
/-- **The comparison of the word `T T'` of the native datum with the product of the words has the underlying map of
`D`.** -/
theorem native_appendInv : ∀ T T' : List Bool, (D.native.appendInv T T').1 = D.appendInv T T'
  | [], _ => rfl
  | b :: T, T' => by
    change (α_ (D.letter b) (D.wordObj T) (D.wordObj T')).hom ≫ (D.letter b ◁ (D.native.appendInv T T').1) =
      (α_ (D.letter b) (D.wordObj T) (D.wordObj T')).hom ≫ (D.letter b ◁ D.appendInv T T')
    rw [native_appendInv T T']
    rfl

namespace ProbeSide

variable {D}

/-- **A probe side with actual product and unit, read on the native span.** -/
def native (s : D.ProbeSide) (hm : s.probe.mul ∈ act.actual) (hu : s.probe.unit ∈ act.actual) :
    D.native.ProbeSide where
  probe := s.probe.native act hm hu
  toW := s.toW.native act s.toW_actual
  toWd := s.toWd.native act s.toWd_actual
  toW_actual := s.toW_actual
  toWd_actual := s.toWd_actual

variable (s : D.ProbeSide) (hm : s.probe.mul ∈ act.actual) (hu : s.probe.unit ∈ act.actual)

/-- The passages of a native probe side through the letters have the maps of the passages of the probe side. -/
theorem native_letterPassage_map (b : Bool) : ((s.native hm hu).letterPassage b).map.1 = (s.letterPassage b).map := by
  cases b <;> rfl

-- The recursion of the powers on a variable exponent unfolds only without smart unfolding.

-- The recursion of the powers on a variable exponent unfolds only without smart unfolding.
set_option smartUnfolding false in
/-- **The passages of the powers of a native probe side have the maps of the passages of the powers.** -/
theorem native_powerPassage_map (b : Bool) :
    ∀ n, ((s.native hm hu).powerPassage b n).map.1 = (s.powerPassage b n).map
  | 0 => rfl
  | n + 1 => by
    change (α_ s.probe.obj (s.power n) (D.letter b)).hom ≫
        (s.probe.obj ◁ ((s.native hm hu).powerPassage b n).map.1) ≫
        (α_ s.probe.obj (D.letter b) (s.power n)).inv ≫ (((s.native hm hu).letterPassage b).map.1 ▷ s.power n) ≫
        (α_ (D.letter b) s.probe.obj (s.power n)).hom =
      (α_ s.probe.obj (s.power n) (D.letter b)).hom ≫ (s.probe.obj ◁ (s.powerPassage b n).map) ≫
        (α_ s.probe.obj (D.letter b) (s.power n)).inv ≫ ((s.letterPassage b).map ▷ s.power n) ≫
        (α_ (D.letter b) s.probe.obj (s.power n)).hom
    rw [native_powerPassage_map b n, native_letterPassage_map]
    rfl

end ProbeSide

end ChainData

end SymPlGH.Evaluation.Odd.Chains
