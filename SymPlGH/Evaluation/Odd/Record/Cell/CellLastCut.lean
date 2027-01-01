module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellLastNative
public import SymPlGH.Evaluation.Odd.Chains.BimWordsRows
public import SymPlGH.Util.WithoutInfoTrees
public import SymPlGH.Evaluation.Odd.Record.CellJ.Notation
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellHost.Notation

/-!
# The vacuum at the cell read on each component of the closed arrows natural for both strands (Lemmas 15.16 and 15.17,
# Lemma 15.17)

Lemmas 15.16 and 15.17 (the projection onto the crossed-central part).

* `AWords.unitFlip_of_letters`, `AWords.mulFlip_of_letters`: a point or a product of a detector of the words over an
  alphabet that passes every letter as required passes every word;
* `lact_sum`: the action of a finite sum of closed arrows is the sum of their actions;
* `sepMorW_lact`: **the separability projection of the cuts by a central projection is the cut of the separability
  projection**;
* `finitePowerRays_smul_actual`: at whole finite type the powers of a multiple of an actual endomorphism lie on finitely
  many rays.

For two total-zero lifts with vacua on their letters and symmetric crossings, with the native twist (`liftVacuaNative`):

* `liftCore`: the crossings of the two vacua up to the closed arrows, each vacuum algebra being its own vacuum
  (`VacuumCrossingsCore.ofBraided`; the units and the products pass every word); `liftHost`: the twisted host with its
  self-passage; `liftCore_vacZ`: the centre projection of the vacuum is the loop projection of the host;
  `liftCore_powers`: the finite power rays of the diagram `G` at whole finite type;
* `liftStrand_natural_of_comm`: a closed arrow acting equally on both sides of the letters of the lifts is natural for
  their strands (`natural_of_unitCommutes`);
* `LiftCupClosures`: the equal closures of the cups of the two vacua cut by a closed arrow, the
  `VacuumCrossingsCore.CutCupClosures` of `liftCore` (`liftCore_cutCupClosures_iff`);
* `lift_exists_rangeCentre`: **on every minimal natural projection `o` with nonzero vacua on which the closures of the
  cups of the vacua agree, the vacuum is a range vacuum of the host** whose projection, product, unit and self-passage
  are the cuts by `o` of the identity, the product, the unit and the self-passage of the host, of its own dimension
  `d_B` (Lemmas 15.16 and 15.17); `lift_rangeCentre_centre`: its centre projection is the cut of the loop projection
  of the host;
* `lift_components`: `e` is covered, on the host, by the components with nonzero vacua.

At an outer opening whose last two slots carry the cell `c₀ = (l₀, r₀)`, with the vacua at the cell twisted by the
native twist (`CellLastNative`), under the anchor rule `vacLaw` of Lemma 15.16 (`cellVacLift_anchorLaw`) and the
symmetry `symm` of Lemma 15.16 for the two vacuum lifts at the cell (`cellLastLiftSymm`):

* `cellLastCore`, `cellLastPos` (the position `e = z^L_{l₀} z^R_{r₀}` of the cell, a projection of the unit natural
  for both strands), `cellLast_rows`, `cellLast_fin`, `cellLast_powers`;
* `CellLastCupClosures`: the equal closures of the cups of the two vacua at the cell cut by a closed arrow (supplied on
  the components by `cellLast_cutCupClosures`, Record/CellLastClosures);
* `cellLast_exists_rangeCentre`, `cellLast_rangeCentre_centre`, `cellLast_components`: the statements above at the
  cell.
-/

@[expose] public section

set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

/-! ### Points and products passing every word -/

namespace SymPlGH.Evaluation.Odd.Detectors.Alpha

open CategoryTheory MonoidalCategory SymPlGH.Decision.Spaces.Pair

universe u v

without_info_trees
variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C} {L : Type} {f : L → C}

/-- **A point of a detector of the words passing every letter literally passes every word literally.** -/
theorem AWords.unitFlip_of_letters (Xd : DetectorPassage (AWords.dagger d f)) (e : 𝟙_ (AWords f) ⟶ Xd.obj)
    (h : ∀ l, Xd.UnitFlip e (FreeMonoidalCategory.of l)) : ∀ T : FreeMonoidalCategory L, Xd.UnitFlip e T
  | .of l => h l
  | .unit => DetectorPassage.unitFlip_unit Xd e
  | .tensor A B => (AWords.unitFlip_of_letters Xd e h A).tensor (AWords.unitFlip_of_letters Xd e h B)

/-- **A product of a detector of the words passing every letter as the cable of its inputs passes every word so.** -/
theorem AWords.mulFlip_of_letters (Xd : DetectorPassage (AWords.dagger d f)) (m : Xd.obj ⊗ Xd.obj ⟶ Xd.obj)
    (h : ∀ l, Xd.MulFlip m (FreeMonoidalCategory.of l)) : ∀ T : FreeMonoidalCategory L, Xd.MulFlip m T
  | .of l => h l
  | .unit => DetectorPassage.mulFlip_unit Xd m
  | .tensor A B => (AWords.mulFlip_of_letters Xd m h A).tensor (AWords.mulFlip_of_letters Xd m h B)

end SymPlGH.Evaluation.Odd.Detectors.Alpha

/-! ### Cuts by central projections -/

namespace SymPlGH.Evaluation.Odd.Fine

open CategoryTheory MonoidalCategory SymPlGH SymPlGH.Decision.Spaces.Pair SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Symmetric

universe u v

without_info_trees
variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {D : MonoidalDagger C}

/-- The action of a finite sum of closed arrows is the sum of their actions. -/
theorem lact_sum {ι : Type*} (s : Finset ι) (z : ι → (𝟙_ C ⟶ 𝟙_ C)) (X : C) :
    lact (∑ i ∈ s, z i) X = ∑ i ∈ s, lact (z i) X := by
  let φ : (𝟙_ C ⟶ 𝟙_ C) →+ (X ⟶ X) :=
    { toFun := fun o => lact o X
      map_zero' := by simp [lact]
      map_add' := fun a b => by
        simp only [lact, MonoidalPreadditive.add_whiskerRight, Preadditive.add_comp, Preadditive.comp_add] }
  exact map_sum φ z s

/-- **The separability projection of the cuts by a central projection is the cut of the separability projection**
(Lemma 15.17 on a component): for a self-adjoint idempotent closed arrow `o` acting equally on both sides of `X`. -/
theorem sepMorW_lact {o : 𝟙_ C ⟶ 𝟙_ C} (ho : UnitProj D o) {X : C} (hX : lact o X = ract o X) (m : X ⊗ X ⟶ X)
    (η : 𝟙_ C ⟶ X) (c : X ⊗ X ⟶ X ⊗ X) :
    sepMorW D (lact o (X ⊗ X) ≫ m) (η ≫ lact o X) (lact o (X ⊗ X) ≫ c) = lact o X ≫ sepMorW D m η c := by
  have hid : ∀ Y : C, lact o Y ≫ lact o Y = lact o Y := fun Y => lact_idem_of ho.idem Y
  have nat_assoc : ∀ {Y Z W : C} (g : Y ⟶ Z) (h : Z ⟶ W), lact o Y ≫ g ≫ h = g ≫ lact o Z ≫ h :=
    fun g h => by rw [← Category.assoc, lact_natural, Category.assoc]
  have idem_assoc : ∀ {Y W : C} (h : Y ⟶ W), lact o Y ≫ lact o Y ≫ h = lact o Y ≫ h :=
    fun h => by rw [← Category.assoc, hid]
  have e1 : (η ≫ lact o X) ≫ D.adjoint (lact o (X ⊗ X) ≫ m) = (η ≫ D.adjoint m) ≫ lact o (X ⊗ X) := by
    rw [D.adjoint_comp, adjoint_lact_of ho.sa]
    simp only [Category.assoc]
    rw [← Category.assoc (lact o X) (D.adjoint m), lact_natural, Category.assoc, hid]
  have e2 : (lact o (X ⊗ X) ≫ c) ≫ lact o (X ⊗ X) ≫ m = lact o (X ⊗ X) ≫ c ≫ m := by
    rw [Category.assoc, ← nat_assoc c m, idem_assoc]
  have e3 : X ◁ lact o (X ⊗ X) = lact o (X ⊗ (X ⊗ X)) := by rw [whiskerLeft_lact, ← hX, ← lact_tensor]
  have e4 : lact o (X ⊗ X) ▷ X = lact o ((X ⊗ X) ⊗ X) := (lact_tensor o (X ⊗ X) X).symm
  unfold sepMorW
  rw [e1, e2, comp_whiskerRight, e4, MonoidalCategory.whiskerLeft_comp, e3]
  simp only [Category.assoc]
  rw [← nat_assoc (X ◁ (c ≫ m)), idem_assoc, ← nat_assoc (α_ X X X).hom, idem_assoc,
    ← nat_assoc ((η ≫ D.adjoint m) ▷ X), ← nat_assoc (λ_ X).inv]

/-- **The powers of a multiple of an actual endomorphism lie on finitely many rays** at whole finite
type (Section 15): up
to the power of the scalar they are actual, and a nonzero scalar keeps the ray. -/
theorem finitePowerRays_smul_actual {act : ActualClass D} (finite : Chains.ActualFiniteRays act) {X : C}
    {g : X ⟶ X} (hg : g ∈ act.actual) (c : ℂ) :
    (projectiveRay ℂ '' Set.range fun n : ℕ => (End.of (c • g) ^ (n + 1)).asHom).Finite := by
  have hpow : ∀ n : ℕ, (End.of (c • g) ^ (n + 1)).asHom = c ^ (n + 1) • (End.of g ^ (n + 1)).asHom := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ (End.of (c • g)) (n + 1), pow_succ (End.of g) (n + 1), End.mul_asHom, End.mul_asHom, ih]
      change (c • g) ≫ (c ^ (n + 1) • (End.of g ^ (n + 1)).asHom) =
        c ^ (n + 1 + 1) • (g ≫ (End.of g ^ (n + 1)).asHom)
      rw [Linear.smul_comp, Linear.comp_smul, smul_smul]
      first | refine congrArg (fun t => t • _) ?_ | congr 1
      ring
  have hact : ∀ n : ℕ, (End.of g ^ (n + 1)).asHom ∈ act.actual := by
    intro n
    induction n with
    | zero => simpa using hg
    | succ n ih =>
      rw [pow_succ, End.mul_asHom]
      exact act.comp_mem hg ih
  refine ((finite X X).insert ⊥).subset ?_
  rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩
  show projectiveRay ℂ (End.of (c • g) ^ (n + 1)).asHom ∈
    insert ⊥ {L : Submodule ℂ (X ⟶ X) | ∃ f ∈ act.actual, f ≠ 0 ∧ L = ℂ ∙ f}
  rw [hpow n]
  by_cases h0 : c ^ (n + 1) • (End.of g ^ (n + 1)).asHom = 0
  · left
    rw [h0]
    exact projectiveRay_zero ℂ
  · right
    have hc : c ^ (n + 1) ≠ 0 := fun h => h0 (by rw [h, zero_smul])
    have hG : (End.of g ^ (n + 1)).asHom ≠ 0 := fun h => h0 (by rw [h, smul_zero])
    refine ⟨_, hact n, hG, ?_⟩
    exact Submodule.span_singleton_smul_eq (IsUnit.mk0 _ hc) _

end SymPlGH.Evaluation.Odd.Fine

/-! ### The cut route for two vacua of lifts with the native twist -/

namespace SymPlGH.Evaluation.Odd.Detectors.Alpha

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains
  SymPlGH.Decision.Spaces.Pair SymPlGH.Evaluation.Odd.Fine
open SymPlGH.Evaluation.Odd.Selection (VacuumBlocksRead)
open SymPlGH.Evaluation.Symmetric (sepMorW)

universe u v

without_info_trees
variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C} {act : ActualClass d}

section NativeCut

without_info_trees
variable {D : ChainData d act} {Pk : Type} {S : Pk → D.ProbeSide} [D.FamilyLaws S]
  (real : ∀ b, ProbeRealization D (S b)) (ru : ∀ b, (S b).probe.obj ⟶ 𝟙_ C)
  {side : Bool → Pk} (X : ∀ x, TotalZeroLift (S (side x)))
  (hru : ∀ b, (S b).probe.unit ≫ ru b = 𝟙 _)
  (fix : ∀ x, (S (side x)).unitPow (X x).n ≫ (X x).proj = (S (side x)).unitPow (X x).n)
  (hut : ∀ a b, (D.probeWordPassage (S a) (real b).word).Transparent ((S b).probe.unit ≫ (real b).incl))
  (law : ∀ x, AnchorLaw (X x).wordPassage) (V : ∀ x, LiftVacuum X x) (symm : LiftSymm real X)

/-- **The twisted host of the two vacua with the native twist and its self-passage** (Lemmas 15.16 and 15.17). -/
abbrev liftHost : VacuumPassage (AWords.dagger d (lobj X)) :=
  (liftVacuaNative real ru X hru fix hut law V symm).vacuumPassage
    (liftVacPassages_symm real ru X hru fix hut law V symm)

/-- **The crossings of the two vacua of the lifts up to the closed arrows** (Lemma 15.16): each
vacuum algebra is its own
vacuum, and the units and the products of the vacua pass every word, letter by letter. -/
def liftCore (hne : ∀ p, 𝟙 (V p).alg.obj ≠ 0) :
    VacuumCrossingsCore (CutVacua.ofBraided (liftVacuaNative real ru X hru fix hut law V symm) hne) :=
  VacuumCrossingsCore.ofBraided (liftVacuaNative real ru X hru fix hut law V symm) hne
    (liftVacPassages_symm real ru X hru fix hut law V symm)
    (fun p T => AWords.unitFlip_of_letters ((liftVacuaNative real ru X hru fix hut law V symm).X p) (V p).alg.unit
      (fun l => (V p).flipUnit real ru hru fix hut law l) T)
    (fun p T => AWords.mulFlip_of_letters ((liftVacuaNative real ru X hru fix hut law V symm).X p) (V p).alg.mul
      (fun l => (V p).flipMul real ru hru fix hut law l) T)

/-- The centre projection of the vacuum is the loop projection of the host. -/
theorem liftCore_vacZ (hne : ∀ p, 𝟙 (V p).alg.obj ≠ 0) :
    (liftCore real ru X hru fix hut law V symm hne).vacZ =
      (liftHost real ru X hru fix hut law V symm).regular.loopProj :=
  VacuumCrossingsCore.ofBraided_vacZ _ _ _ _ _

/-- **The finite power rays of the diagram `G` of the vacuum** (Lemma 15.17: its serial powers are
realisable at one boundary): `G` is a multiple of the actual composite of the loop projection and
the unscaled product, at whole finite
type. -/
theorem liftCore_powers (finite : ActualFiniteRays act)
    (hs : ∀ {Y Z : C} {g : Y ⟶ Z}, g ∈ act.actual → (((V true).s : ℂ)⁻¹ * ((V false).s : ℂ)⁻¹) • g ∈ act.actual)
    (hne : ∀ p, 𝟙 (V p).alg.obj ≠ 0) :
    (projectiveRay ℂ '' Set.range fun n : ℕ =>
      (End.of (liftCore real ru X hru fix hut law V symm hne).vacG ^ (n + 1)).asHom).Finite := by
  obtain ⟨m₀, hm, hm₀⟩ : ∃ m₀ : (CutVacua.ofBraided (liftVacuaNative real ru X hru fix hut law V symm) hne).hostObj ⊗
      (CutVacua.ofBraided (liftVacuaNative real ru X hru fix hut law V symm) hne).hostObj ⟶
        (CutVacua.ofBraided (liftVacuaNative real ru X hru fix hut law V symm) hne).hostObj,
      (CutVacua.ofBraided (liftVacuaNative real ru X hru fix hut law V symm) hne).vacMul =
        (RangeClosure.k (V true).s * RangeClosure.k (V false).s) • m₀ ∧ m₀ ∈ (aWordsAct act (lobj X)).actual :=
    ⟨_, (CutVacua.ofBraided_vacMul _ hne).trans (liftVacuaNative_mul_eq real ru X hru fix hut law V symm),
      liftVacuaNative_mul₀_actual real ru X hru fix hut law V⟩
  obtain ⟨Zl, hZl, hZ⟩ : ∃ Zl, (liftCore real ru X hru fix hut law V symm hne).vacZ = Zl ∧
      Zl ∈ (aWordsAct act (lobj X)).actual :=
    ⟨_, liftCore_vacZ real ru X hru fix hut law V symm hne, liftVacua_centre_actual real ru X hru fix hut law V symm hs⟩
  obtain ⟨a, ha⟩ : ∃ a : ℂ, a = RangeClosure.k (V true).s * RangeClosure.k (V false).s := ⟨_, rfl⟩
  rw [← ha] at hm
  have hG : (liftCore real ru X hru fix hut law V symm hne).vacG =
      (a * (starRingEnd ℂ) a) • (Zl ≫ (AWords.dagger d (lobj X)).adjoint m₀ ≫ (Zl ⊗ₘ Zl) ≫ m₀ ≫ Zl) := by
    have hadj : (AWords.dagger d (lobj X)).adjoint (a • m₀) =
        (starRingEnd ℂ) a • (AWords.dagger d (lobj X)).adjoint m₀ :=
      LinearMap.map_smulₛₗ _ _ _
    unfold VacuumCrossingsCore.vacG
    rw [hZl, hm, hadj]
    simp only [Linear.smul_comp, Linear.comp_smul, smul_smul]
  have hG₀ : (Zl ≫ (AWords.dagger d (lobj X)).adjoint m₀ ≫ (Zl ⊗ₘ Zl) ≫ m₀ ≫ Zl) ∈
      (aWordsAct act (lobj X)).actual :=
    (aWordsAct act (lobj X)).comp_mem hZ ((aWordsAct act (lobj X)).comp_mem ((aWordsAct act (lobj X)).adjoint_mem hm₀)
      ((aWordsAct act (lobj X)).comp_mem (actual_tensorHom (aWordsAct act (lobj X)) hZ hZ)
        ((aWordsAct act (lobj X)).comp_mem hm₀ hZ)))
  refine finitePowerRays_of_linearMap (InducedCategory.homLinearEquiv (R := ℂ)).toLinearMap
    (InducedCategory.homLinearEquiv (R := ℂ)).injective (fun _ _ => rfl) _ ?_
  change (projectiveRay ℂ '' Set.range fun n : ℕ =>
    (End.of (liftCore real ru X hru fix hut law V symm hne).vacG.hom ^ (n + 1)).asHom).Finite
  rw [hG]
  exact finitePowerRays_smul_actual finite hG₀ _

/-- **A closed arrow acting equally on both sides of the letters of the lifts is natural for their strands.** -/
theorem liftStrand_natural_of_comm (e : 𝟙_ C ⟶ 𝟙_ C) (h : ∀ x, UnitCommutes e (X x).range) (p : Bool) :
    (liftStrand real ru X hru fix hut law p).Natural
      (InducedCategory.homMk e : 𝟙_ (AWords (lobj X)) ⟶ 𝟙_ (AWords (lobj X))) :=
  natural_of_unitCommutes _ (InducedCategory.hom_ext (h p))

/-- **The equal closures of the cups of the two vacua cut by a closed arrow** (Lemma 15.16: the two positive
closures agree): for every arrow of a vacuum algebra natural for both strands, the closures on the two legs of the
cup of the vacuum have equal cuts by `o`. This is the `VacuumCrossingsCore.CutCupClosures` of `liftCore`
(`liftCore_cutCupClosures_iff`), stated without the nonvanishing of the vacua. -/
def LiftCupClosures (o : 𝟙_ (AWords (lobj X)) ⟶ 𝟙_ (AWords (lobj X))) : Prop :=
  ∀ (p : Bool) (f : (V p).alg.obj ⟶ (V p).alg.obj), (∀ p', (liftStrand real ru X hru fix hut law p').Natural f) →
    o ≫ (((V p).alg.unit ≫ (AWords.dagger d (lobj X)).adjoint (V p).alg.mul) ≫ ((V p).alg.obj ◁ f) ≫
      (AWords.dagger d (lobj X)).adjoint ((V p).alg.unit ≫ (AWords.dagger d (lobj X)).adjoint (V p).alg.mul)) =
    o ≫ (((V p).alg.unit ≫ (AWords.dagger d (lobj X)).adjoint (V p).alg.mul) ≫ (f ▷ (V p).alg.obj) ≫
      (AWords.dagger d (lobj X)).adjoint ((V p).alg.unit ≫ (AWords.dagger d (lobj X)).adjoint (V p).alg.mul))

/-- The equal closures of the cups of the vacua are the cut cup closures of the crossings of the vacua. -/
theorem liftCore_cutCupClosures_iff (hne : ∀ p, 𝟙 (V p).alg.obj ≠ 0)
    (o : 𝟙_ (AWords (lobj X)) ⟶ 𝟙_ (AWords (lobj X))) :
    (liftCore real ru X hru fix hut law V symm hne).CutCupClosures o ↔
      LiftCupClosures real ru X hru fix hut law V o :=
  Iff.rfl

/-- **The centre projection of the range vacuum on a component is the cut of the loop projection of the host**
(Lemma 15.17): the separability projection of the cuts by the component is the cut of the separability projection. -/
theorem lift_rangeCentre_centre {o : 𝟙_ (AWords (lobj X)) ⟶ 𝟙_ (AWords (lobj X))}
    (hproj : UnitProj (AWords.dagger d (lobj X)) o) (hnat : ∀ p, (liftStrand real ru X hru fix hut law p).Natural o)
    (Vr : RangeCentre (AWords.dagger d (lobj X)) (liftHost real ru X hru fix hut law V symm).obj)
    (hm : Vr.mul = lact o ((liftHost real ru X hru fix hut law V symm).obj ⊗
        (liftHost real ru X hru fix hut law V symm).obj) ≫ (liftHost real ru X hru fix hut law V symm).mul)
    (hu : Vr.unit = (liftHost real ru X hru fix hut law V symm).unit ≫
        lact o (liftHost real ru X hru fix hut law V symm).obj)
    (hsf : Vr.self = lact o ((liftHost real ru X hru fix hut law V symm).obj ⊗
        (liftHost real ru X hru fix hut law V symm).obj) ≫ (liftHost real ru X hru fix hut law V symm).self.map) :
    sepMorW (AWords.dagger d (lobj X)) Vr.mul Vr.unit Vr.self =
      lact o (liftHost real ru X hru fix hut law V symm).obj ≫
        (liftHost real ru X hru fix hut law V symm).regular.loopProj := by
  have hA : ∀ p, lact o (V p).alg.obj = ract o (V p).alg.obj := fun p =>
    lact_eq_ract o (fun Y => (liftStrand real ru X hru fix hut law p).pass Y) (hnat p)
      ((liftStrand real ru X hru fix hut law p).unit)
  have hH : lact o (liftHost real ru X hru fix hut law V symm).obj =
      ract o (liftHost real ru X hru fix hut law V symm).obj :=
    Fine.unitCommutes_tensor (hA true) (hA false)
  rw [hm, hu, hsf]
  exact sepMorW_lact hproj hH _ _ _

/-- **A natural projection of the unit is covered, on the host, by the components with nonzero vacua below it**
(for Lemma 15.17): finitely many pairwise orthogonal minimal natural projections below `e` with nonzero vacua whose
actions on the host sum to the action of `e`; the components with a zero vacuum act by zero on the host. -/
theorem lift_components (rows : ∀ Y : C, d.toComplexDagger.RowState Y)
    (fin : ∀ Y Z : C, FiniteDimensional ℂ (Y ⟶ Z)) (e : 𝟙_ (AWords (lobj X)) ⟶ 𝟙_ (AWords (lobj X)))
    (he : UnitProj (AWords.dagger d (lobj X)) e) (hnate : ∀ p, (liftStrand real ru X hru fix hut law p).Natural e) :
    ∃ (k : ℕ) (o : Fin k → (𝟙_ (AWords (lobj X)) ⟶ 𝟙_ (AWords (lobj X)))),
      (∀ i, UnitProj (AWords.dagger d (lobj X)) (o i) ∧ (∀ p, (liftStrand real ru X hru fix hut law p).Natural (o i)) ∧
        (∀ z, (∀ p, (liftStrand real ru X hru fix hut law p).Natural z) → ∃ c : ℂ, o i ≫ z ≫ o i = c • o i) ∧
        o i ≫ e = o i ∧ ∀ p, lact (o i) (V p).alg.obj ≠ 0) ∧
      (∀ i j, i ≠ j → o i ≫ o j = 0) ∧
      lact e (liftHost real ru X hru fix hut law V symm).obj =
        ∑ i, lact (o i) (liftHost real ru X hru fix hut law V symm).obj := by
  classical
  by_cases hne : ∀ p, 𝟙 (V p).alg.obj ≠ 0
  · obtain ⟨k, O', hO, horth, hsum⟩ := (liftCore real ru X hru fix hut law V symm hne).exists_components
      (AWords.rowState (lobj X) rows) (AWords.finiteDimensional (lobj X) fin) he hnate
    -- the components with a zero vacuum act by zero on the host
    have hzero : ∀ i, ¬ (∀ p, lact (O' i) (V p).alg.obj ≠ 0) →
        lact (O' i) (liftHost real ru X hru fix hut law V symm).obj = 0 := by
      intro i hi
      simp only [not_forall, ne_eq, not_not] at hi
      obtain ⟨p, hp0⟩ := hi
      have hA : ∀ p, lact (O' i) (V p).alg.obj = ract (O' i) (V p).alg.obj := fun p =>
        lact_eq_ract (O' i) (fun Y => (liftStrand real ru X hru fix hut law p).pass Y) ((hO i).2.1 p)
          ((liftStrand real ru X hru fix hut law p).unit)
      have ht : lact (O' i) (V true).alg.obj ⊗ₘ lact (O' i) (V false).alg.obj =
          lact (O' i) ((V true).alg.obj ⊗ (V false).alg.obj) :=
        lact_tensorHom_of (hO i).1.idem (hA true) _
      change lact (O' i) ((V true).alg.obj ⊗ (V false).alg.obj) = 0
      rw [← ht]
      cases p
      · rw [hp0, MonoidalPreadditive.tensor_zero]
      · rw [hp0, MonoidalPreadditive.zero_tensor]
    let J := {i : Fin k // ∀ p, lact (O' i) (V p).alg.obj ≠ 0}
    let eq := Fintype.equivFin J
    refine ⟨Fintype.card J, fun j => O' (eq.symm j).1,
      fun j => ⟨(hO _).1, (hO _).2.1, (hO _).2.2.1, (hO _).2.2.2.1, (eq.symm j).2⟩,
      fun i j hij => horth _ _ (fun h => hij (eq.symm.injective (Subtype.ext h))), ?_⟩
    rw [← hsum, lact_sum]
    calc ∑ i, lact (O' i) (liftHost real ru X hru fix hut law V symm).obj
        = ∑ i ∈ Finset.univ.filter (fun i => ∀ p, lact (O' i) (V p).alg.obj ≠ 0),
            lact (O' i) (liftHost real ru X hru fix hut law V symm).obj := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun i _ => ?_
          by_cases hi : ∀ p, lact (O' i) (V p).alg.obj ≠ 0
          · rw [ite_eq_left hi]
          · rw [ite_eq_right hi, hzero i hi]
      _ = ∑ x : J, lact (O' x.1) (liftHost real ru X hru fix hut law V symm).obj :=
          Finset.sum_subtype _ (fun i => by simp) (fun i => lact (O' i) (liftHost real ru X hru fix hut law V symm).obj)
      _ = ∑ j, lact (O' (eq.symm j).1) (liftHost real ru X hru fix hut law V symm).obj :=
          (Fintype.sum_equiv eq.symm _ _ (fun _ => rfl)).symm
  · -- a vacuum letter vanishes, and so does the host
    simp only [not_forall, ne_eq, not_not] at hne
    obtain ⟨p, hp0⟩ := hne
    refine ⟨0, Fin.elim0, fun i => i.elim0, fun i => i.elim0, ?_⟩
    have hH : 𝟙 (liftHost real ru X hru fix hut law V symm).obj = 0 := by
      change 𝟙 ((V true).alg.obj ⊗ (V false).alg.obj) = 0
      rw [← MonoidalCategory.id_tensorHom_id]
      cases p
      · rw [hp0, MonoidalPreadditive.tensor_zero]
      · rw [hp0, MonoidalPreadditive.zero_tensor]
    rw [Finset.univ_eq_empty, Finset.sum_empty, ← Category.comp_id (lact e _), hH, Limits.comp_zero]

end NativeCut

end SymPlGH.Evaluation.Odd.Detectors.Alpha

/-! ### The vacuum at the cell on its components -/

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors
open SymPlGH.Evaluation.Symmetric (sepMorW)
open SymPlGH.Evaluation.Odd.Selection (VacuumBlocksRead)
open scoped Kronecker


without_info_trees
open scoped Notation.ExtC

without_info_trees
open scoped RNatCell.Notation.EDagC

without_info_trees
open scoped RNatCell.Notation.EActC

without_info_trees
open scoped Notation.Lifts_cellJ

without_info_trees
open scoped Notation.UReal_cellJ

without_info_trees
open scoped Notation.Fix_cellJ

without_info_trees
open scoped Notation.Hut_cellJ

without_info_trees
open scoped Notation.Vac

without_info_trees
open scoped RNatCell.Notation.LObj

without_info_trees
open scoped RNatCell.Notation.AW

without_info_trees
open scoped Notation.Strand_2

without_info_trees
open scoped RNatCell.Notation.HostN

without_info_trees
open scoped Notation.CentreN

without_info_trees
open scoped Notation.Pos

without_info_trees
variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (M : pair.ShoreMatrices C finite S.charts)
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ M.X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ M.X.palette.rightOrder}
  (xfer : FineToLocal D period M.X hl hr)
  (O : OuterOpening S.outer) {r : ℕ} {V : Matrix (Fin O.k) (Fin r) ℂ}
  (hV : CornerData O.res.refAlg V) (hp : V * Vᴴ ∈ O.res.refAlg)
  (pDL : CPass O.res V M.DL) (pAR : CPass O.res V M.AR) (pL1 : CPass O.res V M.L1)
  (pLv : CPass O.res V M.Lv) (pAL : CPass O.res V M.AL) (pR1 : CPass O.res V M.R1)
  (pRv : CPass O.res V M.Rv) (pDR : CPass O.res V M.DR) (positive : 0 < q)
  (conj : D.presentation.field.K →+* D.presentation.field.K)
  (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
  (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
    D.presentation.field.complexEmbedding root = balancedCopyScale n)
  (d : FineCodeData M.X S.charts.right S.charts.left)
  (l₀ : Fin (M.outerFamily.slotCount O.sort false))
  (hl₀ : M.outerFamily.slotAt O.sort false l₀ = Fin.castSucc (Fin.last O.n))
  (r₀ : Fin (M.outerFamily.slotCount O.sort true))
  (hr₀ : M.outerFamily.slotAt O.sort true r₀ = Fin.last (O.n + 1))
  (hw : M.w ∈ (FramedCyclicPresentation.localPalette D period).currentCodeMapBank
      (shores (.empty : Word (Letter (FramedCyclicPresentation.localPalette D period))))
      (shores (leftWord D period 1))
      (currents (.empty : Word (Letter (FramedCyclicPresentation.localPalette D period))))
      (currents (leftWord D period 1)) (SymPlGH.Record.Direct.emptyChart q) (wordPinChart (leftWord D period 1)))
  (vacLaw : ∀ x, Detectors.Alpha.AnchorLaw
    ((cellVacLift M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw
      x).wordPassage))
  (symm : Detectors.Alpha.LiftSymm
    (D := cellExt M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw)
    (S := (cellExt M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw).side)
    (side := id)
    (fun k => (cellUnitReal M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw
      k).toReal)
    (cellVacLift M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw))

/-! #### The cut route at the cell -/

/-- **The crossings of the vacua at the cell up to the closed arrows** (Lemma 15.16): the
passages of the two lifts with the native twist, each vacuum algebra being its own vacuum. -/
noncomputable def cellLastCore (hne : ∀ p, 𝟙 ((Vac) p).alg.obj ≠ 0) :=
  Detectors.Alpha.liftCore (D := ExtC) (S := (ExtC).side) (side := id) (fun k => ((UReal) k).toReal)
    (fun k => ((UReal) k).retract) (Lifts) (fun k => ((UReal) k).unit_retract) (Fix) (Hut) vacLaw (Vac) symm hne

/-- **The position of the cell** `e = z^L_{l₀} z^R_{r₀}` as a closed arrow of the words over the alphabet. -/
noncomputable def cellLastPos : 𝟙_ (Detectors.Alpha.AWords (LObj)) ⟶ 𝟙_ (Detectors.Alpha.AWords (LObj)) :=
  InducedCategory.homMk (cellPosE M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀
    hr₀ hw)

/-- The position of the cell is a self-adjoint idempotent closed arrow. -/
theorem cellLastPos_proj : UnitProj (AW) (Pos) :=
  ⟨InducedCategory.hom_ext (cellPosE_idem M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀
    hl₀ r₀ hr₀ hw),
   InducedCategory.hom_ext (cellPosE_adjoint M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀
    hl₀ r₀ hr₀ hw)⟩

/-- The position of the cell acts equally on both sides of the letter of each vacuum lift. -/
theorem cellLastPos_lift (p : Bool) :
    UnitCommutes (cellPosE M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw)
      ((Lifts) p).range :=
  Detectors.Alpha.unitCommutes_of_isometry _
    (cellLastι_iso M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw p)
    (cellPosE_side M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw p)

/-- **The position of the cell is natural for both strands**: it acts equally on both sides of their letters. -/
theorem cellLastPos_natural (p : Bool) : (Strand p).Natural (Pos) :=
  Detectors.Alpha.liftStrand_natural_of_comm (D := ExtC) (S := (ExtC).side) (side := id) (fun k => ((UReal) k).toReal)
    (fun k => ((UReal) k).retract) (Lifts) (fun k => ((UReal) k).unit_retract) (Fix) (Hut) vacLaw _
    (cellLastPos_lift M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw) p

/-- **The scales of the two vacua at the cell multiply to a positive integer, which keeps the actual maps actual.** -/
theorem cellLast_scale_actual {Y Z : ReadWords.Words (ReadWords.extRead (cellOpenedAct M xfer O hV hp pDL pAR pL1 pLv
    pAL pR1 pRv pDR positive conj keep roots C finite) (pairPreCell M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR l₀
    r₀).toShores.read)} {g : Y ⟶ Z} (hg : g ∈ (EActC).actual) :
    ((((Vac) true).s : ℂ)⁻¹ * (((Vac) false).s : ℂ)⁻¹) • g ∈ (EActC).actual := by
  have e : ((((Vac) true).s : ℂ)⁻¹ * (((Vac) false).s : ℂ)⁻¹) =
      ((cellVacScale M d true * cellVacScale M d false : ℕ) : ℂ) := by
    change ((((((cellVacScale M d true : ℕ) : ℝ))⁻¹ : ℝ) : ℂ))⁻¹ *
      ((((((cellVacScale M d false : ℕ) : ℝ))⁻¹ : ℝ) : ℂ))⁻¹ = _
    rw [Complex.ofReal_inv, Complex.ofReal_inv, inv_inv, inv_inv, Complex.ofReal_natCast, Complex.ofReal_natCast,
      Nat.cast_mul]
  rw [e]
  exact cellExtAct_natCast M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw
    _ (Nat.mul_ne_zero (cellVacScale_pos M d true).ne' (cellVacScale_pos M d false).ne') hg

/-- **The equal closures of the cups of the two vacua at the cell cut by a closed arrow** (Lemma 15.16;
`Detectors.Alpha.LiftCupClosures` at the cell, supplied on the components by `cellLast_cutCupClosures`). -/
abbrev CellLastCupClosures (o : 𝟙_ (Detectors.Alpha.AWords (LObj)) ⟶ 𝟙_ (Detectors.Alpha.AWords (LObj))) : Prop :=
  Detectors.Alpha.LiftCupClosures (D := ExtC) (S := (ExtC).side) (side := id) (fun k => ((UReal) k).toReal)
    (fun k => ((UReal) k).retract) (Lifts) (fun k => ((UReal) k).unit_retract) (Fix) (Hut) vacLaw (Vac) o

end SymPlGH.Evaluation.Odd.Record
