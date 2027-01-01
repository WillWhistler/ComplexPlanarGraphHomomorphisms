module

public import SymPlGH.Evaluation.Odd.Chains.NativeChains
public import SymPlGH.Evaluation.Odd.Detectors.ProbeFamily
public import SymPlGH.Evaluation.Odd.Detectors.Realization
public import SymPlGH.Evaluation.Odd.Detectors.Alpha.NestedCup
public import SymPlGH.Evaluation.Odd.Detectors.Alpha.Lifted
public import SymPlGH.Evaluation.Odd.Chains.ChartData
public import SymPlGH.Evaluation.Odd.Chains.FullSupport

/-!
# The probes, realizations and charts of a chain datum on the native span (Section 44)

Section 44 (the ambient arrows are the spans of the native diagrams; the probes, their realizations, the charts
and the maps into the products of probe sides are actual), Lemma 15.16.

The inputs of the lift detectors whose maps are actual, read on the native span of the actual class over the native
chain datum (`ChainData.native`), keeping every underlying map:

* `ChainData.native_probeWordPassage_map`: the passages of a native probe side through the words have the maps of the
  passages of the probe side; `ChainData.ProbeSide.native_unitPow`: the tensors of units of its powers;
* `ChainData.nativeSides`, `ChainData.familyLaws_native`: **a lawful family of probe sides on the native span**;
* `Detectors.ProbeRealization.native`, `Detectors.FamBridge.native`: the realizations of the probes and the bridge of
  a family;
* `ChainData.UnitRealization.native`: a realization of a probe by a nested cup at an actual cut (a position,
  `UnitRealization.pos_actual`), with the underlying retraction (`UnitRealization.native_retract`);
* `ChainData.SidePsi.native`, `ChainData.AlgebraChart.native`, `ChainData.ChartData.native`: the maps `Ψ`
  and the chart data;
* `ChainData.native_fullSupport`: the full support of the wires.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Chains.ChainData

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Detectors
open SymPlGH.Decision.Spaces.Pair (lact ract)

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C} {act : ActualClass d} (D : ChainData d act)

-- The recursion of the words on a variable word unfolds only without smart unfolding.
set_option smartUnfolding false in
/-- **The passages of a native probe side through the words have the maps of the passages of the probe side.** -/
theorem native_probeWordPassage_map (s : D.ProbeSide) (hm : s.probe.mul ∈ act.actual)
    (hu : s.probe.unit ∈ act.actual) (T : List Bool) :
    (D.native.probeWordPassage (s.native hm hu) T).map.1 = (D.probeWordPassage s T).map :=
  D.native_cablePassage_map (s.native_letterPassage_map hm hu) T

-- The recursion of the powers on a variable exponent unfolds only without smart unfolding.
set_option smartUnfolding false in
/-- **The tensors of units of a native probe side have the underlying tensors of units.** -/
theorem ProbeSide.native_unitPow (s : D.ProbeSide) (hm : s.probe.mul ∈ act.actual)
    (hu : s.probe.unit ∈ act.actual) : ∀ n, ((s.native hm hu).unitPow n).1 = s.unitPow n
  | 0 => rfl
  | n + 1 => by
    change (λ_ (𝟙_ C)).inv ≫ (s.probe.unit ⊗ₘ ((s.native hm hu).unitPow n).1) =
      (λ_ (𝟙_ C)).inv ≫ (s.probe.unit ⊗ₘ s.unitPow n)
    rw [ProbeSide.native_unitPow s hm hu n]
    rfl

variable {Pk : Type} (S : Pk → D.ProbeSide) [D.FamilyLaws S]

/-- **The probe sides of a lawful family read on the native span.** -/
abbrev nativeSides : Pk → D.native.ProbeSide :=
  fun p => (S p).native (FamilyLaws.mul_actual (S := S) p) (FamilyLaws.unit_actual (S := S) p)

/-- **A lawful family of probe sides is lawful on the native span**: its laws are equations between composites of
actual maps. -/
instance familyLaws_native : D.native.FamilyLaws (D.nativeSides S) where
  mul_actual p := FamilyLaws.mul_actual (S := S) p
  unit_actual p := FamilyLaws.unit_actual (S := S) p
  positions p := ⟨fun i => NativeSpan.hom_ext ((FamilyLaws.positions (S := S) p).1 i),
    fun j => NativeSpan.hom_ext ((FamilyLaws.positions (S := S) p).2 j)⟩
  seed p := NativeSpan.hom_ext (FamilyLaws.seed (S := S) p)
  laws p := ⟨NativeSpan.hom_ext (FamilyLaws.laws (S := S) p).mulW,
    NativeSpan.hom_ext (FamilyLaws.laws (S := S) p).mulWd,
    NativeSpan.hom_ext (FamilyLaws.laws (S := S) p).unitW, NativeSpan.hom_ext (FamilyLaws.laws (S := S) p).unitWd,
    NativeSpan.hom_ext (FamilyLaws.laws (S := S) p).mate⟩

end SymPlGH.Evaluation.Odd.Chains.ChainData

namespace SymPlGH.Evaluation.Odd.Detectors

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C} {act : ActualClass d} {D : ChainData d act}

-- The recursion of the words on a variable word unfolds only without smart unfolding.
set_option smartUnfolding false in
/-- **A realization of a probe read on the native span**: the same word and the same inclusion. -/
def ProbeRealization.native {s : D.ProbeSide} (hm : s.probe.mul ∈ act.actual) (hu : s.probe.unit ∈ act.actual)
    (R : ProbeRealization D s) : ProbeRealization D.native (s.native hm hu) where
  word := R.word
  incl := NativeSpan.actualMk R.incl R.incl_actual
  incl_actual := R.incl_actual
  incl_iso := NativeSpan.hom_ext R.incl_iso

-- The recursion of the words on a variable word unfolds only without smart unfolding.
set_option smartUnfolding false in
/-- **The bridge of a lawful family read on the native span**: the realizations of the probes, with the projection rule
of the passages of the probes through the realization words. -/
def FamBridge.native {Pk : Type} {S : Pk → D.ProbeSide} [D.FamilyLaws S] (B : FamBridge D S) :
    FamBridge D.native (D.nativeSides S) where
  real p := (B.real p).native _ _
  rule a b := NativeSpan.hom_ext (by
    change ((S a).probe.obj ◁ (d.adjoint (B.real b).incl ≫ (B.real b).incl)) ≫
        (D.native.probeWordPassage (D.nativeSides S a) (B.real b).word).map.1 =
      (D.native.probeWordPassage (D.nativeSides S a) (B.real b).word).map.1 ≫
        ((d.adjoint (B.real b).incl ≫ (B.real b).incl) ▷ (S a).probe.obj)
    rw [D.native_probeWordPassage_map]
    exact B.rule a b)

end SymPlGH.Evaluation.Odd.Detectors

namespace SymPlGH.Evaluation.Odd.Chains.ChainData

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Detectors
open SymPlGH.Decision.Spaces.Pair (lact ract)

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C} {act : ActualClass d} {D : ChainData d act}

/-- **A realization of a probe by a nested cup, read on the native span** at an actual cut. -/
def UnitRealization.native {s : D.ProbeSide} (hm : s.probe.mul ∈ act.actual) (hu : s.probe.unit ∈ act.actual)
    (U : D.UnitRealization s) (hpos : U.pos ∈ act.actual) : D.native.UnitRealization (s.native hm hu) where
  incl := NativeSpan.actualMk U.incl U.incl_actual
  incl_actual := U.incl_actual
  incl_iso := NativeSpan.hom_ext U.incl_iso
  pos := NativeSpan.actualMk U.pos hpos
  κ := U.κ
  κ_ne := U.κ_ne
  unit_eq := NativeSpan.hom_ext U.unit_eq
  n := U.n
  n_ne := U.n_ne
  norm_eq := NativeSpan.hom_ext U.norm_eq

/-- **The cut of a realization at a position is actual.** -/
theorem UnitRealization.pos_actual {s : D.ProbeSide} (U : D.UnitRealization s) (hU : U.AtPosition) :
    U.pos ∈ act.actual := by
  rcases hU with ⟨i, hi⟩ | ⟨j, hj⟩
  · rw [hi]
    exact D.zL_actual i
  · rw [hj]
    exact D.zR_actual j

-- The match of the letters on a variable letter unfolds only without smart unfolding.
set_option smartUnfolding false in
/-- **The maps `Ψ` into the product of two probe sides, read on the native span.** -/
def SidePsi.native {s t : D.ProbeSide} (hms : s.probe.mul ∈ act.actual) (hus : s.probe.unit ∈ act.actual)
    (hmt : t.probe.mul ∈ act.actual) (hut : t.probe.unit ∈ act.actual) {c₀ : Fin D.hL × Fin D.hR}
    (P : D.SidePsi s t c₀) : D.native.SidePsi (s.native hms hus) (t.native hmt hut) c₀ where
  Ψ b := NativeSpan.actualMk (P.Ψ b) (P.Ψ_actual b)
  Ψ_actual b := P.Ψ_actual b
  Ψ_supp b := NativeSpan.hom_ext (P.Ψ_supp b)
  Ψ_coev b := by
    obtain ⟨x, hx, e⟩ := P.Ψ_coev b
    refine ⟨x, hx, NativeSpan.hom_ext ?_⟩
    cases b <;> exact e
  Ψ_iso b := by
    obtain ⟨κ, hκ, e⟩ := P.Ψ_iso b
    exact ⟨κ, hκ, NativeSpan.hom_ext e⟩

-- The match of the letters on a variable letter unfolds only without smart unfolding.
set_option smartUnfolding false in
/-- **An algebra of the charts read on the native span**, at actual positions. -/
def AlgebraChart.native {ho hp : ℕ} {zo : Fin ho → (𝟙_ C ⟶ 𝟙_ C)} {zp : Fin hp → (𝟙_ C ⟶ 𝟙_ C)}
    (hzo : ∀ i, zo i ∈ act.actual) (hzp : ∀ x, zp x ∈ act.actual) (A : D.AlgebraChart zo zp) :
    D.native.AlgebraChart (fun i => NativeSpan.actualMk (zo i) (hzo i))
      (fun x => NativeSpan.actualMk (zp x) (hzp x)) where
  π b := NativeSpan.actualMk (A.π b) (A.π_actual b)
  π_actual b := A.π_actual b
  π_idem b := NativeSpan.hom_ext (A.π_idem b)
  π_sa b := NativeSpan.hom_ext (A.π_sa b)
  π_coev b := by
    cases b
    exacts [NativeSpan.hom_ext (A.π_coev false), NativeSpan.hom_ext (A.π_coev true)]
  π_mid b i := NativeSpan.hom_ext (A.π_mid b i)
  π_exp b x := by
    obtain ⟨c, hc, e⟩ := A.π_exp b x
    exact ⟨c, hc, NativeSpan.hom_ext e⟩
  θ := NativeSpan.actualMk A.θ A.θ_actual
  θ_actual := A.θ_actual
  θ_left := NativeSpan.hom_ext A.θ_left
  θ_right := NativeSpan.hom_ext A.θ_right
  θ_coev := by
    obtain ⟨s, hs, e⟩ := A.θ_coev
    exact ⟨s, hs, NativeSpan.hom_ext e⟩
  supp b o x x' i p hp hsa hne hpz h0 :=
    A.supp b o x x' i p.1 (congrArg Subtype.val hp) (congrArg Subtype.val hsa)
      (fun h1 => hne (NativeSpan.hom_ext h1)) (congrArg Subtype.val hpz) (congrArg Subtype.val h0)

-- The match of the letters on a variable letter unfolds only without smart unfolding.
set_option smartUnfolding false in
/-- **The chart data of a position read on the native span.** -/
def ChartData.native {c₀ : Fin D.hL × Fin D.hR} (CD : D.ChartData c₀) : D.native.ChartData c₀ where
  A := CD.A.native D.zL_actual D.zR_actual
  B := CD.B.native D.zR_actual D.zL_actual
  Ψ b := NativeSpan.actualMk (CD.Ψ b) (CD.Ψ_actual b)
  Ψ_actual b := CD.Ψ_actual b
  Ψ_supp b := NativeSpan.hom_ext (CD.Ψ_supp b)
  Ψ_coev b := by
    obtain ⟨x, hx, e⟩ := CD.Ψ_coev b
    refine ⟨x, hx, NativeSpan.hom_ext ?_⟩
    cases b <;> exact e
  Ψ_iso b := by
    obtain ⟨κ, hκ, e⟩ := CD.Ψ_iso b
    exact ⟨κ, hκ, NativeSpan.hom_ext e⟩

/-- **The wires of the native chain datum have full support** when those of `D` have: a nonzero self-adjoint
idempotent of the unit of the native span is one of `C`. -/
theorem native_fullSupport (h : D.FullSupport) : D.native.FullSupport where
  W c e he hsa hne h0 := h.W c e.1 (congrArg Subtype.val he) (congrArg Subtype.val hsa)
    (fun h1 => hne (NativeSpan.hom_ext h1)) (congrArg Subtype.val h0)
  Wd c e he hsa hne h0 := h.Wd c e.1 (congrArg Subtype.val he) (congrArg Subtype.val hsa)
    (fun h1 => hne (NativeSpan.hom_ext h1)) (congrArg Subtype.val h0)

end SymPlGH.Evaluation.Odd.Chains.ChainData
