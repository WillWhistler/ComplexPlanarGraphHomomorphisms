module

public import SymPlGH.Evaluation.Odd.Record.OddRNatDatum
public import SymPlGH.Evaluation.Odd.Record.Cell.CellLastClosures
public import SymPlGH.Evaluation.Odd.Record.Cell.CellVacLaws
public import SymPlGH.Evaluation.Odd.Record.Cell.CellVacSymm
public import SymPlGH.Evaluation.Odd.Record.Cell.CellLastCount

/-!
# The cell of the last pair of slots at a support pair, its components and one block dimension (Lemmas 15.16 and 15.17)

Lemma 15.16 (the vacuum of the cut, its self-passage, the components of the unit),
Lemma 15.17 (in the super fibre functor the graded-simple blocks `B_i`, `i` in a finite set `I`, of the vacuum
`B = C_0` all have one dimension `d_B`: the serial powers are actual at one boundary, so by the powers rule there is
one nonzero eigenvalue), with Lemma 15.16 (the support pair and its charged inputs).

* `Fine.eq_pow_of_finitePowerRays`: an endomorphism with finitely many power rays acting on two nonzero arrows by
  nonzero scalars has a positive power at which the two scalars agree (the powers rule).
* `Detectors.Alpha.liftColumn`: the column `m^* (1 ⊗ Z) m` of the twisted host of two vacuum lifts, with `Z` the
  projection onto the centre; its powers lie on finitely many rays (`liftColumn_powers`), and on a component with a
  range vacuum it acts by `d_B⁻¹` (`lact_liftColumn`).
* `Detectors.Alpha.LiftCentres`, `nonempty_liftCentres`: the components with nonzero vacua below a natural
  projection, each with a range vacuum and a `VacuumBlocksRead`, and **one block dimension `d_B`** for all components
  acting nonzero on the host; the column acts by `d_B⁻¹` on every component.
* `RNatSort`: the sorts of the new codes (the grades, the centre, the comparison sorts of the two fused letters).
* `RNatCell S C finite`: the inputs of the cell of the last pair of slots at a support pair, `exists_rnatCell`, the
  anchor laws and the symmetry of the lifts at the cell (`RNatCell.vacLaw`, `RNatCell.symm`), and the components with
  one block dimension (`RNatCell.Centres`, `RNatCell.nonempty_centres`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Fine

open CategoryTheory

universe u v

/-- **The powers rule for two eigen-arrows**: if the powers of `K` lie on finitely many rays and `K` acts on two
nonzero arrows `e`, `e'` by the nonzero scalars `c`, `c'`, then `c ^ N = c' ^ N` for some `N > 0`. -/
theorem eq_pow_of_finitePowerRays {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] {X : C} {K : X ⟶ X}
    (hK : (projectiveRay ℂ '' Set.range fun n : ℕ => (End.of K ^ (n + 1)).asHom).Finite)
    {e e' : X ⟶ X} {c c' : ℂ} (he : e ≫ K = c • e) (he' : e' ≫ K = c' • e') (hc : c ≠ 0) (hc' : c' ≠ 0)
    (h0 : e ≠ 0) (h0' : e' ≠ 0) : ∃ N : ℕ, 0 < N ∧ c ^ N = c' ^ N := by
  have hpow : ∀ {f : X ⟶ X} {a : ℂ}, f ≫ K = a • f → ∀ n : ℕ,
      f ≫ (End.of K ^ (n + 1)).asHom = a ^ (n + 1) • f := by
    intro f a hf n
    induction n with
    | zero => simpa using hf
    | succ n ih =>
      rw [pow_succ (End.of K) (n + 1), End.mul_asHom]
      change f ≫ K ≫ (End.of K ^ (n + 1)).asHom = _
      rw [← Category.assoc, hf, Linear.smul_comp, ih, smul_smul, ← pow_succ']
  obtain ⟨n₁, n₂, hlt, heq⟩ := hK.exists_lt_map_eq_of_forall_mem
    (f := fun n : ℕ => projectiveRay ℂ (End.of K ^ (n + 1)).asHom)
    (fun n => Set.mem_image_of_mem (projectiveRay ℂ)
      (Set.mem_range_self (f := fun n : ℕ => (End.of K ^ (n + 1)).asHom) n))
  have hmem : (End.of K ^ (n₁ + 1)).asHom ∈ projectiveRay ℂ (End.of K ^ (n₂ + 1)).asHom := by
    have h := Submodule.mem_span_singleton_self (R := ℂ) (End.of K ^ (n₁ + 1)).asHom
    change (End.of K ^ (n₁ + 1)).asHom ∈ projectiveRay ℂ (End.of K ^ (n₁ + 1)).asHom at h
    exact heq ▸ h
  obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp hmem
  -- the relation `c ^ (n₁ + 1) = t c ^ (n₂ + 1)` on each eigen-arrow
  have hrel : ∀ {f : X ⟶ X} {a : ℂ}, f ≫ K = a • f → f ≠ 0 → a ^ (n₁ + 1) = t * a ^ (n₂ + 1) := by
    intro f a hf hf0
    have e1 := hpow hf n₁
    have e2 := hpow hf n₂
    rw [← ht, Linear.comp_smul, e2, smul_smul] at e1
    have e3 : (a ^ (n₁ + 1) - t * a ^ (n₂ + 1)) • f = 0 := by rw [sub_smul, e1, sub_self]
    rcases smul_eq_zero.mp e3 with h | h
    · exact (sub_eq_zero.mp h)
    · exact absurd h hf0
  set N := n₂ - n₁ with hN
  have hN0 : 0 < N := Nat.sub_pos_of_lt hlt
  have hsplit : n₂ + 1 = (n₁ + 1) + N := by omega
  have hone : ∀ {a : ℂ}, a ≠ 0 → a ^ (n₁ + 1) = t * a ^ (n₂ + 1) → t * a ^ N = 1 := by
    intro a ha h
    rw [hsplit, pow_add a (n₁ + 1) N] at h
    have hp : a ^ (n₁ + 1) ≠ 0 := pow_ne_zero _ ha
    have h' : a ^ (n₁ + 1) * 1 = a ^ (n₁ + 1) * (t * a ^ N) := by
      rw [mul_one]
      calc a ^ (n₁ + 1) = t * (a ^ (n₁ + 1) * a ^ N) := h
        _ = a ^ (n₁ + 1) * (t * a ^ N) := by ring
    exact (mul_left_cancel₀ hp h').symm
  have h1 := hone hc (hrel he h0)
  have h2 := hone hc' (hrel he' h0')
  have ht0 : t ≠ 0 := by
    intro h
    rw [h, zero_mul] at h1
    exact zero_ne_one h1
  exact ⟨N, hN0, mul_left_cancel₀ ht0 (h1.trans h2.symm)⟩

end SymPlGH.Evaluation.Odd.Fine

namespace SymPlGH.Evaluation.Odd.Detectors.Alpha

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains
  SymPlGH.Decision.Spaces.Pair SymPlGH.Evaluation.Odd.Fine
open SymPlGH.Evaluation.Odd.Selection (VacuumBlocksRead)
open SymPlGH.Evaluation.Symmetric (sepMorW)

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C} {act : ActualClass d}

/-- The cut of a column by an idempotent closed arrow acting equally on both sides: the cuts inside move to the
input. -/
theorem lact_column_cut {o : 𝟙_ C ⟶ 𝟙_ C} (ho : o ≫ o = o) {H : C} (m' : H ⟶ H ⊗ H) (L : H ⟶ H)
    (m : H ⊗ H ⟶ H) :
    m' ≫ lact o (H ⊗ H) ≫ lact o (H ⊗ H) ≫ (H ◁ L) ≫ lact o (H ⊗ H) ≫ m = lact o H ≫ m' ≫ (H ◁ L) ≫ m := by
  have hid := lact_idem_of ho (H ⊗ H)
  rw [reassoc_of% hid, ← reassoc_of% (lact_natural o (H ◁ L)), reassoc_of% hid,
    ← reassoc_of% (lact_natural o m')]

section Column

variable {D : ChainData d act} {Pk : Type} {S : Pk → D.ProbeSide} [D.FamilyLaws S]
  (real : ∀ b, ProbeRealization D (S b)) (ru : ∀ b, (S b).probe.obj ⟶ 𝟙_ C)
  {side : Bool → Pk} (X : ∀ x, TotalZeroLift (S (side x)))
  (hru : ∀ b, (S b).probe.unit ≫ ru b = 𝟙 _)
  (fix : ∀ x, (S (side x)).unitPow (X x).n ≫ (X x).proj = (S (side x)).unitPow (X x).n)
  (hut : ∀ a b, (D.probeWordPassage (S a) (real b).word).Transparent ((S b).probe.unit ≫ (real b).incl))
  (law : ∀ x, AnchorLaw (X x).wordPassage) (V : ∀ x, LiftVacuum X x) (symm : LiftSymm real X)

/-- **The column of the twisted host** `m^* (1 ⊗ Z) m`, with `Z` the projection onto the centre (Lemma 15.17: the
column `μ^* (1 ⊗ Z) μ`). -/
abbrev liftColumn :
    (liftHost real ru X hru fix hut law V symm).obj ⟶ (liftHost real ru X hru fix hut law V symm).obj :=
  (AWords.dagger d (lobj X)).adjoint (liftHost real ru X hru fix hut law V symm).mul ≫
    ((liftHost real ru X hru fix hut law V symm).obj ◁
      (liftHost real ru X hru fix hut law V symm).regular.loopProj) ≫
    (liftHost real ru X hru fix hut law V symm).mul

/-- **The powers of the column of the host lie on finitely many rays** at whole finite type: the column is a multiple
of the actual composite of the unscaled product, its adjoint and the projection onto the centre. -/
theorem liftColumn_powers (finite : ActualFiniteRays act)
    (hs : ∀ {Y Z : C} {g : Y ⟶ Z}, g ∈ act.actual → (((V true).s : ℂ)⁻¹ * ((V false).s : ℂ)⁻¹) • g ∈ act.actual) :
    (projectiveRay ℂ '' Set.range fun n : ℕ =>
      (End.of (liftColumn real ru X hru fix hut law V symm) ^ (n + 1)).asHom).Finite := by
  obtain ⟨m₀, hm, hm₀⟩ : ∃ m₀ : (liftHost real ru X hru fix hut law V symm).obj ⊗
      (liftHost real ru X hru fix hut law V symm).obj ⟶ (liftHost real ru X hru fix hut law V symm).obj,
      (liftHost real ru X hru fix hut law V symm).mul =
        (RangeClosure.k (V true).s * RangeClosure.k (V false).s) • m₀ ∧ m₀ ∈ (aWordsAct act (lobj X)).actual :=
    ⟨_, liftVacuaNative_mul_eq real ru X hru fix hut law V symm,
      liftVacuaNative_mul₀_actual real ru X hru fix hut law V⟩
  have hZ : (liftHost real ru X hru fix hut law V symm).regular.loopProj ∈ (aWordsAct act (lobj X)).actual := by
    rw [VacuumPassage.regular_loopProj]
    exact liftVacua_centre_actual real ru X hru fix hut law V symm hs
  obtain ⟨a, ha⟩ : ∃ a : ℂ, a = RangeClosure.k (V true).s * RangeClosure.k (V false).s := ⟨_, rfl⟩
  rw [← ha] at hm
  have hadj : (AWords.dagger d (lobj X)).adjoint (a • m₀) =
      (starRingEnd ℂ) a • (AWords.dagger d (lobj X)).adjoint m₀ :=
    LinearMap.map_smulₛₗ _ _ _
  have hK : liftColumn real ru X hru fix hut law V symm =
      (a * (starRingEnd ℂ) a) • ((AWords.dagger d (lobj X)).adjoint m₀ ≫
        ((liftHost real ru X hru fix hut law V symm).obj ◁
          (liftHost real ru X hru fix hut law V symm).regular.loopProj) ≫ m₀) := by
    unfold liftColumn
    rw [hm, hadj]
    simp only [Linear.smul_comp, Linear.comp_smul, smul_smul]
  have hK₀ : ((AWords.dagger d (lobj X)).adjoint m₀ ≫
      ((liftHost real ru X hru fix hut law V symm).obj ◁
        (liftHost real ru X hru fix hut law V symm).regular.loopProj) ≫ m₀) ∈ (aWordsAct act (lobj X)).actual :=
    (aWordsAct act (lobj X)).comp_mem ((aWordsAct act (lobj X)).adjoint_mem hm₀)
      ((aWordsAct act (lobj X)).comp_mem ((aWordsAct act (lobj X)).whiskerLeft_mem _ hZ) hm₀)
  refine finitePowerRays_of_linearMap (InducedCategory.homLinearEquiv (R := ℂ)).toLinearMap
    (InducedCategory.homLinearEquiv (R := ℂ)).injective (fun _ _ => rfl) _ ?_
  change (projectiveRay ℂ '' Set.range fun n : ℕ =>
    (End.of (liftColumn real ru X hru fix hut law V symm).hom ^ (n + 1)).asHom).Finite
  rw [hK]
  exact finitePowerRays_smul_actual finite hK₀ _

/-- **On a component with a range vacuum the column acts by `d_B⁻¹`** (Lemma 15.17, the centre column cut by the
component): the column of the range vacuum is the cut of the column of the host. -/
theorem lact_liftColumn {o : 𝟙_ (AWords (lobj X)) ⟶ 𝟙_ (AWords (lobj X))}
    (hproj : UnitProj (AWords.dagger d (lobj X)) o) (hnat : ∀ p, (liftStrand real ru X hru fix hut law p).Natural o)
    (Vr : RangeCentre (AWords.dagger d (lobj X)) (liftHost real ru X hru fix hut law V symm).obj)
    (he : Vr.e = lact o (liftHost real ru X hru fix hut law V symm).obj)
    (hm : Vr.mul = lact o ((liftHost real ru X hru fix hut law V symm).obj ⊗
        (liftHost real ru X hru fix hut law V symm).obj) ≫ (liftHost real ru X hru fix hut law V symm).mul)
    (hu : Vr.unit = (liftHost real ru X hru fix hut law V symm).unit ≫
        lact o (liftHost real ru X hru fix hut law V symm).obj)
    (hsf : Vr.self = lact o ((liftHost real ru X hru fix hut law V symm).obj ⊗
        (liftHost real ru X hru fix hut law V symm).obj) ≫ (liftHost real ru X hru fix hut law V symm).self.map) :
    lact o (liftHost real ru X hru fix hut law V symm).obj ≫ liftColumn real ru X hru fix hut law V symm =
      ((Vr.dB : ℂ))⁻¹ • lact o (liftHost real ru X hru fix hut law V symm).obj := by
  have hZ := lift_rangeCentre_centre real ru X hru fix hut law V symm hproj hnat Vr hm hu hsf
  have hcol := Vr.centre_column
  rw [hZ, hm, he] at hcol
  have hA : ∀ p, lact o (V p).alg.obj = ract o (V p).alg.obj := fun p =>
    lact_eq_ract o (fun Y => (liftStrand real ru X hru fix hut law p).pass Y) (hnat p)
      ((liftStrand real ru X hru fix hut law p).unit)
  have hHc : lact o (liftHost real ru X hru fix hut law V symm).obj =
      ract o (liftHost real ru X hru fix hut law V symm).obj :=
    Fine.unitCommutes_tensor (hA true) (hA false)
  have e3 : (liftHost real ru X hru fix hut law V symm).obj ◁ lact o (liftHost real ru X hru fix hut law V symm).obj =
      lact o ((liftHost real ru X hru fix hut law V symm).obj ⊗ (liftHost real ru X hru fix hut law V symm).obj) := by
    rw [whiskerLeft_lact, ← hHc, ← lact_tensor]
  rw [(AWords.dagger d (lobj X)).adjoint_comp, adjoint_lact_of hproj.sa, MonoidalCategory.whiskerLeft_comp, e3]
    at hcol
  rw [← hcol]
  simp only [Category.assoc]
  exact (lact_column_cut hproj.idem _ _ _).symm

/-- **The components of a natural projection with their range vacua and one block dimension** (for
Lemma 15.17): finitely many pairwise orthogonal minimal natural projections below `e` with nonzero vacua covering `e`
on the host, each with a range vacuum whose projection, product, unit and self-passage are the cuts of those of the
host, of the dimension of a `VacuumBlocksRead`; one dimension `d_B` of the blocks for every component acting nonzero
on the host, the column acting by `d_B⁻¹` on every component, and the closure of the centre projection of each range
vacuum by its cup the number of its blocks times the component. -/
structure LiftCentres (e : 𝟙_ (AWords (lobj X)) ⟶ 𝟙_ (AWords (lobj X))) where
  k : ℕ
  o : Fin k → (𝟙_ (AWords (lobj X)) ⟶ 𝟙_ (AWords (lobj X)))
  Vr : Fin k → RangeCentre (AWords.dagger d (lobj X)) (liftHost real ru X hru fix hut law V symm).obj
  W : Fin k → VacuumBlocksRead
  dB : ℕ
  dB_pos : 0 < dB
  proj : ∀ i, UnitProj (AWords.dagger d (lobj X)) (o i)
  natural : ∀ i p, (liftStrand real ru X hru fix hut law p).Natural (o i)
  minimal : ∀ i z, (∀ p, (liftStrand real ru X hru fix hut law p).Natural z) → ∃ c : ℂ, o i ≫ z ≫ o i = c • o i
  below : ∀ i, o i ≫ e = o i
  vacua : ∀ i p, lact (o i) (V p).alg.obj ≠ 0
  orth : ∀ i j, i ≠ j → o i ≫ o j = 0
  cover : lact e (liftHost real ru X hru fix hut law V symm).obj =
    ∑ i, lact (o i) (liftHost real ru X hru fix hut law V symm).obj
  e_eq : ∀ i, (Vr i).e = lact (o i) (liftHost real ru X hru fix hut law V symm).obj
  mul_eq : ∀ i, (Vr i).mul = lact (o i) ((liftHost real ru X hru fix hut law V symm).obj ⊗
    (liftHost real ru X hru fix hut law V symm).obj) ≫ (liftHost real ru X hru fix hut law V symm).mul
  unit_eq : ∀ i, (Vr i).unit = (liftHost real ru X hru fix hut law V symm).unit ≫
    lact (o i) (liftHost real ru X hru fix hut law V symm).obj
  self_eq : ∀ i, (Vr i).self = lact (o i) ((liftHost real ru X hru fix hut law V symm).obj ⊗
    (liftHost real ru X hru fix hut law V symm).obj) ≫ (liftHost real ru X hru fix hut law V symm).self.map
  dB_eq : ∀ i, (Vr i).dB = ((W i).dB : ℝ)
  one : ∀ i, lact (o i) (liftHost real ru X hru fix hut law V symm).obj ≠ 0 → (W i).dB = dB
  column : ∀ i, lact (o i) (liftHost real ru X hru fix hut law V symm).obj ≫
    liftColumn real ru X hru fix hut law V symm =
      ((dB : ℂ))⁻¹ • lact (o i) (liftHost real ru X hru fix hut law V symm).obj
  count : ∀ i, frobeniusClosure (AWords.dagger d (lobj X)) (Vr i).mul (Vr i).unit
    (sepMorW (AWords.dagger d (lobj X)) (Vr i).mul (Vr i).unit (Vr i).self) = ((W i).r : ℂ) • o i

/-- **The components with their range vacua and one block dimension exist** (for Lemma 15.17): the
components of `e` (`lift_components`), the range vacuum on each (`lift_exists_rangeCentre`), and the powers rule on
the column (`liftColumn_powers`, `lact_liftColumn`, `eq_pow_of_finitePowerRays`) for one block dimension. -/
theorem nonempty_liftCentres (rows : ∀ Y : C, d.toComplexDagger.RowState Y)
    (fin : ∀ Y Z : C, FiniteDimensional ℂ (Y ⟶ Z)) (finite : ActualFiniteRays act)
    (hs : ∀ {Y Z : C} {g : Y ⟶ Z}, g ∈ act.actual → (((V true).s : ℂ)⁻¹ * ((V false).s : ℂ)⁻¹) • g ∈ act.actual)
    (e : 𝟙_ (AWords (lobj X)) ⟶ 𝟙_ (AWords (lobj X))) (he : UnitProj (AWords.dagger d (lobj X)) e)
    (hnate : ∀ p, (liftStrand real ru X hru fix hut law p).Natural e)
    (hclos : ∀ o : 𝟙_ (AWords (lobj X)) ⟶ 𝟙_ (AWords (lobj X)), UnitProj (AWords.dagger d (lobj X)) o →
      (∀ p, (liftStrand real ru X hru fix hut law p).Natural o) →
      (∀ z, (∀ p, (liftStrand real ru X hru fix hut law p).Natural z) → ∃ c : ℂ, o ≫ z ≫ o = c • o) →
      LiftCupClosures real ru X hru fix hut law V o) :
    Nonempty (LiftCentres real ru X hru fix hut law V symm e) := by
  classical
  obtain ⟨k, o, hO, horth, hsum⟩ := lift_components real ru X hru fix hut law V symm rows fin e he hnate
  have hex : ∀ i, ∃ (Vr : RangeCentre (AWords.dagger d (lobj X)) (liftHost real ru X hru fix hut law V symm).obj)
      (W : VacuumBlocksRead), Vr.e = lact (o i) (liftHost real ru X hru fix hut law V symm).obj ∧
      Vr.mul = lact (o i) ((liftHost real ru X hru fix hut law V symm).obj ⊗
        (liftHost real ru X hru fix hut law V symm).obj) ≫ (liftHost real ru X hru fix hut law V symm).mul ∧
      Vr.unit = (liftHost real ru X hru fix hut law V symm).unit ≫
        lact (o i) (liftHost real ru X hru fix hut law V symm).obj ∧
      Vr.self = lact (o i) ((liftHost real ru X hru fix hut law V symm).obj ⊗
        (liftHost real ru X hru fix hut law V symm).obj) ≫ (liftHost real ru X hru fix hut law V symm).self.map ∧
      Vr.dB = (W.dB : ℝ) ∧
      frobeniusClosure (AWords.dagger d (lobj X)) Vr.mul Vr.unit
        (sepMorW (AWords.dagger d (lobj X)) Vr.mul Vr.unit Vr.self) = (W.r : ℂ) • o i := fun i =>
    lift_exists_rangeCentre_count real ru X hru fix hut law V symm rows fin finite hs (hO i).1 (hO i).2.1 (hO i).2.2.1
      (hO i).2.2.2.2 (hclos (o i) (hO i).1 (hO i).2.1 (hO i).2.2.1)
  choose Vr W hVr using hex
  have hcol : ∀ i, lact (o i) (liftHost real ru X hru fix hut law V symm).obj ≫
      liftColumn real ru X hru fix hut law V symm =
        ((((W i).dB : ℕ) : ℂ))⁻¹ • lact (o i) (liftHost real ru X hru fix hut law V symm).obj := fun i => by
    have h := lact_liftColumn real ru X hru fix hut law V symm (hO i).1 (hO i).2.1 (Vr i) (hVr i).1 (hVr i).2.1
      (hVr i).2.2.1 (hVr i).2.2.2.1
    rw [(hVr i).2.2.2.2.1, Complex.ofReal_natCast] at h
    exact h
  have hK := liftColumn_powers real ru X hru fix hut law V symm finite hs
  have hpos : ∀ i, (((W i).dB : ℕ) : ℂ)⁻¹ ≠ 0 := fun i =>
    inv_ne_zero (Nat.cast_ne_zero.mpr (W i).dB_pos.ne')
  -- one block dimension on the components acting nonzero on the host
  have heq : ∀ i j, lact (o i) (liftHost real ru X hru fix hut law V symm).obj ≠ 0 →
      lact (o j) (liftHost real ru X hru fix hut law V symm).obj ≠ 0 → (W i).dB = (W j).dB := by
    intro i j hi hj
    obtain ⟨N, hN, hpow⟩ := eq_pow_of_finitePowerRays hK (hcol i) (hcol j) (hpos i) (hpos j) hi hj
    rw [inv_pow, inv_pow, inv_inj, ← Nat.cast_pow, ← Nat.cast_pow, Nat.cast_inj] at hpow
    exact Nat.pow_left_injective hN.ne' hpow
  have hcols : ∀ (dB : ℕ), (∀ i, lact (o i) (liftHost real ru X hru fix hut law V symm).obj ≠ 0 → (W i).dB = dB) →
      ∀ i, lact (o i) (liftHost real ru X hru fix hut law V symm).obj ≫ liftColumn real ru X hru fix hut law V symm =
        ((dB : ℂ))⁻¹ • lact (o i) (liftHost real ru X hru fix hut law V symm).obj := by
    intro dB hdB i
    by_cases hi : lact (o i) (liftHost real ru X hru fix hut law V symm).obj = 0
    · rw [hi, Limits.zero_comp, smul_zero]
    · rw [hcol i, hdB i hi]
  by_cases hnz : ∃ i, lact (o i) (liftHost real ru X hru fix hut law V symm).obj ≠ 0
  · obtain ⟨i₀, hi₀⟩ := hnz
    exact ⟨⟨k, o, Vr, W, (W i₀).dB, (W i₀).dB_pos, fun i => (hO i).1, fun i => (hO i).2.1, fun i => (hO i).2.2.1,
      fun i => (hO i).2.2.2.1, fun i => (hO i).2.2.2.2, horth, hsum, fun i => (hVr i).1, fun i => (hVr i).2.1,
      fun i => (hVr i).2.2.1, fun i => (hVr i).2.2.2.1, fun i => (hVr i).2.2.2.2.1, fun i hi => heq i i₀ hi hi₀,
      hcols _ fun i hi => heq i i₀ hi hi₀, fun i => (hVr i).2.2.2.2.2⟩⟩
  · simp only [not_exists, ne_eq, not_not] at hnz
    exact ⟨⟨k, o, Vr, W, 1, Nat.one_pos, fun i => (hO i).1, fun i => (hO i).2.1, fun i => (hO i).2.2.1,
      fun i => (hO i).2.2.2.1, fun i => (hO i).2.2.2.2, horth, hsum, fun i => (hVr i).1, fun i => (hVr i).2.1,
      fun i => (hVr i).2.2.1, fun i => (hVr i).2.2.2.1, fun i => (hVr i).2.2.2.2.1, fun i hi => absurd (hnz i) hi,
      hcols _ fun i hi => absurd (hnz i) hi, fun i => (hVr i).2.2.2.2.2⟩⟩

end Column

end SymPlGH.Evaluation.Odd.Detectors.Alpha

/-! ### The inputs of the cell at a support pair -/

namespace SymPlGH.Evaluation.Frames.CodeFamily.Carrier

/-- Two carriers with the same passages are equal. -/
theorem eq_of_pass {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} {Y : Type} [Fintype Y] [DecidableEq Y]
    {a b : F.Carrier Y} (h : ∀ s, a.pass s = b.pass s) : a = b := by
  cases a
  cases b
  congr
  exact funext h

end SymPlGH.Evaluation.Frames.CodeFamily.Carrier

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors
open SymPlGH.Evaluation.Odd.Selection (VacuumBlocksRead)
open SymPlGH.Evaluation.Symmetric (sepMorW)
open scoped Kronecker

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}

/-- **The sorts of the new codes** (Lemma 15.17): the grades, the centre and the comparison
sorts of the two fused letters. -/
inductive RNatSort
  | grade
  | centre
  | comp (j : Fin 2)
  deriving DecidableEq, Fintype

/-- **The inputs of the cell of the last pair of slots at a support pair** (for Lemma 15.17): a
conjugation and the square roots `√n`, `n ≤ q`, and `√m`, `m ≤ q ^ 2`, of the frame, the matrices of the shores with
both transfers of the banks and their seed at the flat field as a member, the fine code data, and an outer opening with
algebraic coordinates whose last two slots have the sorts `false` and `true`. -/
structure RNatCell (S : ChargedSupportInputs D period pair) (C : FramedCyclicPresentation D period)
    (finite : C.HasFiniteRawType) [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] where
  conj : D.presentation.field.K →+* D.presentation.field.K
  keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a)
  roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
    D.presentation.field.complexEmbedding root = balancedCopyScale n
  roots₂ : ∀ m ≤ q ^ 2, ∃ root : D.presentation.field.K,
    D.presentation.field.complexEmbedding root = balancedCopyScale m
  M : pair.ShoreMatrices C finite S.charts
  hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ M.X.palette.leftOrder
  hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ M.X.palette.rightOrder
  xfer : FineToLocal D period M.X hl hr
  lxfer : LocalToFine D period M.X hl hr
  d : FineCodeData M.X S.charts.right S.charts.left
  O : OuterOpening S.outer
  algebraic : ∀ x i, IsAlgebraic ℚ (O.res.ι x i)
  cellLast : O.sort (Fin.castSucc (Fin.last O.n)) = false ∧ O.sort (Fin.last (O.n + 1)) = true
  hw : M.w ∈ (FramedCyclicPresentation.localPalette D period).currentCodeMapBank
      (shores (.empty : Word (Letter (FramedCyclicPresentation.localPalette D period))))
      (shores (leftWord D period 1))
      (currents (.empty : Word (Letter (FramedCyclicPresentation.localPalette D period))))
      (currents (leftWord D period 1)) (SymPlGH.Record.Direct.emptyChart q) (wordPinChart (leftWord D period 1))

/-- **The inputs of the cell exist at every support pair** of a frame with a conjugation and square roots: the
matrices of the shores at the seed of the flat field with both transfers, the fine code data and an outer opening with
algebraic coordinates and the cell last (the recipe of `exists_oddRNatDatum` at a general support pair). -/
theorem exists_rnatCell (S : ChargedSupportInputs D period pair) (C : FramedCyclicPresentation D period)
    (finite : C.HasFiniteRawType) (roots : D.ConjugationRoots) [Nonempty pair.rightSupport]
    [Nonempty pair.leftSupport] : Nonempty (RNatCell S C finite) := by
  have positive : 0 < q := by
    obtain ⟨x⟩ := (inferInstance : Nonempty pair.rightSupport)
    exact Fin.pos x.1
  have sqrts₂ := roots.2
  obtain ⟨⟨conj, keep⟩, sqrts⟩ := roots.lower
  obtain ⟨M, hl, hr, xfer, lxfer⟩ := pair.exists_shoreMatrices_transfer₂ C finite S.charts conj keep sqrts
  obtain ⟨d⟩ := (ShoreMatrices.unitSeed M).X.nonempty_fineCodeData S.charts.right S.charts.rightForm S.charts.left
    S.charts.leftForm
  obtain ⟨O, hO, hcell⟩ := exists_outerOpening_algebraic_cellLast S
  exact ⟨{ conj := conj, keep := keep, roots := sqrts, roots₂ := sqrts₂, M := ShoreMatrices.unitSeed M, hl := hl,
           hr := hr, xfer := xfer, lxfer := lxfer, d := d, O := O, algebraic := hO, cellLast := hcell,
           hw := unitSeed_w_mem M xfer positive sqrts }⟩

namespace RNatCell

variable {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period}
  {finite : C.HasFiniteRawType} [Nonempty pair.rightSupport] [Nonempty pair.leftSupport]
  (X : RNatCell S C finite)

include X in
/-- The colours are positive: the right support is a nonempty set of colours. -/
theorem positive : 0 < q := by
  obtain ⟨x⟩ := (inferInstance : Nonempty pair.rightSupport)
  exact Fin.pos x.1

/-- The whole reference is a unitary corner. -/
theorem h_vv : (1 : Matrix (Fin X.O.k) (Fin X.O.k) ℂ) * (1 : Matrix (Fin X.O.k) (Fin X.O.k) ℂ)ᴴ = 1 := by
  rw [conjTranspose_one, Matrix.mul_one]

/-- The index of the slot of sort `false` of the cell among the slots of that sort. -/
def lastSlotL : Fin (X.M.outerFamily.slotCount X.O.sort false) :=
  Classical.choose (X.M.outerFamily.exists_slotAt_eq X.O.sort _ X.cellLast.1)

/-- The last left slot of the outer family is the slot `n` of the false sort. -/
theorem lastSlotL_spec : X.M.outerFamily.slotAt X.O.sort false X.lastSlotL = Fin.castSucc (Fin.last X.O.n) :=
  Classical.choose_spec (X.M.outerFamily.exists_slotAt_eq X.O.sort _ X.cellLast.1)

/-- The index of the slot of sort `true` of the cell among the slots of that sort. -/
def lastSlotR : Fin (X.M.outerFamily.slotCount X.O.sort true) :=
  Classical.choose (X.M.outerFamily.exists_slotAt_eq X.O.sort _ X.cellLast.2)

/-- The last right slot of the outer family is the slot `n + 1` of the true sort. -/
theorem lastSlotR_spec : X.M.outerFamily.slotAt X.O.sort true X.lastSlotR = Fin.last (X.O.n + 1) :=
  Classical.choose_spec (X.M.outerFamily.exists_slotAt_eq X.O.sort _ X.cellLast.2)

set_option hygiene false in
local notation "ExtC" => cellExt X.M X.xfer X.O (corner_one X.O.res) (one_mem_refAlg' X.O.res)
  (cpass_whole X.O.res X.M.DL) (cpass_whole X.O.res X.M.AR) (cpass_whole X.O.res X.M.L1)
  (cpass_whole X.O.res X.M.Lv) (cpass_whole X.O.res X.M.AL) (cpass_whole X.O.res X.M.R1)
  (cpass_whole X.O.res X.M.Rv) (cpass_whole X.O.res X.M.DR) X.positive X.conj X.keep X.roots X.lastSlotL
  X.lastSlotL_spec X.lastSlotR X.lastSlotR_spec X.hw

set_option hygiene false in
local notation "Lifts" => cellVacLift X.M X.xfer X.O (corner_one X.O.res) (one_mem_refAlg' X.O.res)
  (cpass_whole X.O.res X.M.DL) (cpass_whole X.O.res X.M.AR) (cpass_whole X.O.res X.M.L1)
  (cpass_whole X.O.res X.M.Lv) (cpass_whole X.O.res X.M.AL) (cpass_whole X.O.res X.M.R1)
  (cpass_whole X.O.res X.M.Rv) (cpass_whole X.O.res X.M.DR) X.positive X.conj X.keep X.roots X.d X.lastSlotL
  X.lastSlotL_spec X.lastSlotR X.lastSlotR_spec X.hw

set_option hygiene false in
local notation "UReal" => cellUnitReal X.M X.xfer X.O (corner_one X.O.res) (one_mem_refAlg' X.O.res)
  (cpass_whole X.O.res X.M.DL) (cpass_whole X.O.res X.M.AR) (cpass_whole X.O.res X.M.L1)
  (cpass_whole X.O.res X.M.Lv) (cpass_whole X.O.res X.M.AL) (cpass_whole X.O.res X.M.R1)
  (cpass_whole X.O.res X.M.Rv) (cpass_whole X.O.res X.M.DR) X.positive X.conj X.keep X.roots X.lastSlotL
  X.lastSlotL_spec X.lastSlotR X.lastSlotR_spec X.hw

/-- **The anchor laws of the two vacuum lifts at the cell** (Lemma 15.16, `cellVacLift_anchorLaw`). -/
theorem vacLaw : ∀ x, Detectors.Alpha.AnchorLaw ((Lifts) x).wordPassage :=
  cellVacLift_anchorLaw X.M X.xfer X.O (corner_one X.O.res) (one_mem_refAlg' X.O.res)
    (cpass_whole X.O.res X.M.DL) (cpass_whole X.O.res X.M.AR) (cpass_whole X.O.res X.M.L1)
    (cpass_whole X.O.res X.M.Lv) (cpass_whole X.O.res X.M.AL) (cpass_whole X.O.res X.M.R1)
    (cpass_whole X.O.res X.M.Rv) (cpass_whole X.O.res X.M.DR) X.positive X.conj X.keep X.roots X.d X.lastSlotL
    X.lastSlotL_spec X.lastSlotR X.lastSlotR_spec X.hw X.h_vv X.lxfer

/-- **The symmetry of the two vacuum lifts at the cell** (Lemma 15.16, `cellLastLiftSymm`). -/
theorem symm : Detectors.Alpha.LiftSymm (D := ExtC) (S := (ExtC).side) (side := id)
    (fun k => ((UReal) k).toReal) (Lifts) :=
  cellLastLiftSymm X.M X.xfer X.O (corner_one X.O.res) (one_mem_refAlg' X.O.res)
    (cpass_whole X.O.res X.M.DL) (cpass_whole X.O.res X.M.AR) (cpass_whole X.O.res X.M.L1)
    (cpass_whole X.O.res X.M.Lv) (cpass_whole X.O.res X.M.AL) (cpass_whole X.O.res X.M.R1)
    (cpass_whole X.O.res X.M.Rv) (cpass_whole X.O.res X.M.DR) X.positive X.conj X.keep X.roots X.d X.lastSlotL
    X.lastSlotL_spec X.lastSlotR X.lastSlotR_spec X.hw X.h_vv X.lxfer

set_option hygiene false in
local notation "Fix" => cellLastLift_fix X.M X.xfer X.O (corner_one X.O.res) (one_mem_refAlg' X.O.res)
  (cpass_whole X.O.res X.M.DL) (cpass_whole X.O.res X.M.AR) (cpass_whole X.O.res X.M.L1)
  (cpass_whole X.O.res X.M.Lv) (cpass_whole X.O.res X.M.AL) (cpass_whole X.O.res X.M.R1)
  (cpass_whole X.O.res X.M.Rv) (cpass_whole X.O.res X.M.DR) X.positive X.conj X.keep X.roots X.d
  X.lastSlotL X.lastSlotL_spec X.lastSlotR X.lastSlotR_spec X.hw

set_option hygiene false in
local notation "Hut" => cellHut X.M X.xfer X.O (corner_one X.O.res) (one_mem_refAlg' X.O.res)
  (cpass_whole X.O.res X.M.DL) (cpass_whole X.O.res X.M.AR) (cpass_whole X.O.res X.M.L1)
  (cpass_whole X.O.res X.M.Lv) (cpass_whole X.O.res X.M.AL) (cpass_whole X.O.res X.M.R1)
  (cpass_whole X.O.res X.M.Rv) (cpass_whole X.O.res X.M.DR) X.positive X.conj X.keep X.roots X.lastSlotL
  X.lastSlotL_spec X.lastSlotR X.lastSlotR_spec X.hw

set_option hygiene false in
local notation "Vac" => cellLastVacuum X.M X.xfer X.O (corner_one X.O.res) (one_mem_refAlg' X.O.res)
  (cpass_whole X.O.res X.M.DL) (cpass_whole X.O.res X.M.AR) (cpass_whole X.O.res X.M.L1)
  (cpass_whole X.O.res X.M.Lv) (cpass_whole X.O.res X.M.AL) (cpass_whole X.O.res X.M.R1)
  (cpass_whole X.O.res X.M.Rv) (cpass_whole X.O.res X.M.DR) X.positive X.conj X.keep X.roots X.d
  X.lastSlotL X.lastSlotL_spec X.lastSlotR X.lastSlotR_spec X.hw

set_option hygiene false in
local notation "EDagC" => ReadWords.dagger (ReadWords.extRead (cellOpenedAct X.M X.xfer X.O (corner_one X.O.res)
  (one_mem_refAlg' X.O.res) (cpass_whole X.O.res X.M.DL) (cpass_whole X.O.res X.M.AR) (cpass_whole X.O.res X.M.L1)
  (cpass_whole X.O.res X.M.Lv) (cpass_whole X.O.res X.M.AL) (cpass_whole X.O.res X.M.R1)
  (cpass_whole X.O.res X.M.Rv) (cpass_whole X.O.res X.M.DR) X.positive X.conj X.keep X.roots C finite)
  (pairPreCell X.M X.O (corner_one X.O.res) (one_mem_refAlg' X.O.res) (cpass_whole X.O.res X.M.DL)
    (cpass_whole X.O.res X.M.AR) (cpass_whole X.O.res X.M.L1) (cpass_whole X.O.res X.M.Lv) (cpass_whole X.O.res X.M.AL)
    (cpass_whole X.O.res X.M.R1) (cpass_whole X.O.res X.M.Rv) (cpass_whole X.O.res X.M.DR) X.lastSlotL
    X.lastSlotR).toShores.read) (BimCat.bimMonoidalDagger (F := cornerRefFrobenius (corner_one X.O.res)))

set_option hygiene false in
local notation "LObj" => Detectors.Alpha.lobj (D := ExtC) (S := (ExtC).side) (side := id) (Lifts)

set_option hygiene false in
local notation "AW" => Detectors.Alpha.AWords.dagger (EDagC) (LObj)

set_option hygiene false in
local notation "Strand" => Detectors.Alpha.liftStrand (D := ExtC) (S := (ExtC).side) (side := id)
  (fun k => ((UReal) k).toReal) (fun k => ((UReal) k).retract) (Lifts) (fun k => ((UReal) k).unit_retract) (Fix) (Hut)
  X.vacLaw

set_option hygiene false in
local notation "HostN" => cellLastHostN X.M X.xfer X.O (corner_one X.O.res) (one_mem_refAlg' X.O.res)
  (cpass_whole X.O.res X.M.DL) (cpass_whole X.O.res X.M.AR) (cpass_whole X.O.res X.M.L1)
  (cpass_whole X.O.res X.M.Lv) (cpass_whole X.O.res X.M.AL) (cpass_whole X.O.res X.M.R1)
  (cpass_whole X.O.res X.M.Rv) (cpass_whole X.O.res X.M.DR) X.positive X.conj X.keep X.roots X.d
  X.lastSlotL X.lastSlotL_spec X.lastSlotR X.lastSlotR_spec X.hw X.vacLaw X.symm

set_option hygiene false in
local notation "CentreN" => cellLastCentreN X.M X.xfer X.O (corner_one X.O.res) (one_mem_refAlg' X.O.res)
  (cpass_whole X.O.res X.M.DL) (cpass_whole X.O.res X.M.AR) (cpass_whole X.O.res X.M.L1)
  (cpass_whole X.O.res X.M.Lv) (cpass_whole X.O.res X.M.AL) (cpass_whole X.O.res X.M.R1)
  (cpass_whole X.O.res X.M.Rv) (cpass_whole X.O.res X.M.DR) X.positive X.conj X.keep X.roots X.d
  X.lastSlotL X.lastSlotL_spec X.lastSlotR X.lastSlotR_spec X.hw X.vacLaw X.symm

set_option hygiene false in
local notation "Pos" => cellLastPos X.M X.xfer X.O (corner_one X.O.res) (one_mem_refAlg' X.O.res)
  (cpass_whole X.O.res X.M.DL) (cpass_whole X.O.res X.M.AR) (cpass_whole X.O.res X.M.L1)
  (cpass_whole X.O.res X.M.Lv) (cpass_whole X.O.res X.M.AL) (cpass_whole X.O.res X.M.R1)
  (cpass_whole X.O.res X.M.Rv) (cpass_whole X.O.res X.M.DR) X.positive X.conj X.keep X.roots X.d
  X.lastSlotL X.lastSlotL_spec X.lastSlotR X.lastSlotR_spec X.hw

/-- **The components of the cell with their range vacua and one block dimension** (Lemmas 15.16 and 15.17): the
components of the position of the cell (`cellLast_components`), the range vacua on them
(`cellLast_exists_rangeCentre`), one dimension `d_B` and the column acting by `d_B⁻¹` (`Detectors.Alpha.LiftCentres` at
the cell). -/
abbrev Centres :=
  Detectors.Alpha.LiftCentres (D := ExtC) (S := (ExtC).side) (side := id) (fun k => ((UReal) k).toReal)
    (fun k => ((UReal) k).retract) (Lifts) (fun k => ((UReal) k).unit_retract) (Fix) (Hut) X.vacLaw (Vac) X.symm (Pos)

/-- **The components of the cell with their range vacua and one block dimension exist**, the closures by
`cellLast_cutCupClosures`. -/
theorem nonempty_centres : Nonempty X.Centres :=
  Detectors.Alpha.nonempty_liftCentres (D := ExtC) (S := (ExtC).side) (side := id) (fun k => ((UReal) k).toReal)
    (fun k => ((UReal) k).retract) (Lifts) (fun k => ((UReal) k).unit_retract) (Fix) (Hut) X.vacLaw (Vac) X.symm
    (fun Y => ReadWords.wordRows _ Y) (fun Y Z => ReadWords.word_finiteDimensional _ Y Z) (ExtC).finite
    (fun hg => cellLast_scale_actual X.M X.xfer X.O (corner_one X.O.res) (one_mem_refAlg' X.O.res)
      (cpass_whole X.O.res X.M.DL) (cpass_whole X.O.res X.M.AR) (cpass_whole X.O.res X.M.L1)
      (cpass_whole X.O.res X.M.Lv) (cpass_whole X.O.res X.M.AL) (cpass_whole X.O.res X.M.R1)
      (cpass_whole X.O.res X.M.Rv) (cpass_whole X.O.res X.M.DR) X.positive X.conj X.keep X.roots X.d
      X.lastSlotL X.lastSlotL_spec X.lastSlotR X.lastSlotR_spec X.hw hg) (Pos)
    (cellLastPos_proj X.M X.xfer X.O (corner_one X.O.res) (one_mem_refAlg' X.O.res)
      (cpass_whole X.O.res X.M.DL) (cpass_whole X.O.res X.M.AR) (cpass_whole X.O.res X.M.L1)
      (cpass_whole X.O.res X.M.Lv) (cpass_whole X.O.res X.M.AL) (cpass_whole X.O.res X.M.R1)
      (cpass_whole X.O.res X.M.Rv) (cpass_whole X.O.res X.M.DR) X.positive X.conj X.keep X.roots X.d
      X.lastSlotL X.lastSlotL_spec X.lastSlotR X.lastSlotR_spec X.hw)
    (cellLastPos_natural X.M X.xfer X.O (corner_one X.O.res) (one_mem_refAlg' X.O.res)
      (cpass_whole X.O.res X.M.DL) (cpass_whole X.O.res X.M.AR) (cpass_whole X.O.res X.M.L1)
      (cpass_whole X.O.res X.M.Lv) (cpass_whole X.O.res X.M.AL) (cpass_whole X.O.res X.M.R1)
      (cpass_whole X.O.res X.M.Rv) (cpass_whole X.O.res X.M.DR) X.positive X.conj X.keep X.roots X.d
      X.lastSlotL X.lastSlotL_spec X.lastSlotR X.lastSlotR_spec X.hw X.vacLaw)
    (fun _ hproj hnat hmin => cellLast_cutCupClosures X.M X.xfer X.O (corner_one X.O.res) (one_mem_refAlg' X.O.res)
      (cpass_whole X.O.res X.M.DL) (cpass_whole X.O.res X.M.AR) (cpass_whole X.O.res X.M.L1)
      (cpass_whole X.O.res X.M.Lv) (cpass_whole X.O.res X.M.AL) (cpass_whole X.O.res X.M.R1)
      (cpass_whole X.O.res X.M.Rv) (cpass_whole X.O.res X.M.DR) X.positive X.conj X.keep X.roots X.d
      X.lastSlotL X.lastSlotL_spec X.lastSlotR X.lastSlotR_spec X.hw X.vacLaw hproj hnat hmin)

/-- **The dual of the wire of the left shore is the left carrier of grade `N − 1`.** -/
theorem Lv_eq : X.M.Lv = S.W (period - 1) :=
  Frames.CodeFamily.Carrier.eq_of_pass fun s => by
    cases s
    · rw [X.M.Lv_false, (S.passW (period - 1)).2]
    · rw [X.M.Lv_true, (S.passW (period - 1)).1]

end RNatCell

end SymPlGH.Evaluation.Odd.Record
