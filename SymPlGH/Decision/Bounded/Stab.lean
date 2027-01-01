module

public import SymPlGH.Decision.Bounded.Interval
public import SymPlGH.Decision.Bounded.Witness
public import SymPlGH.Decision.Spaces.Sharp.Generators
public import SymPlGH.Decision.Spaces.Pair.UnitAction

/-!
# Strict increases of the generated symmetry and the stabilizers

Lemma 43.8 uses the same realization for every `𝒮_m`. With `G_m` the unitaries on `n` coordinates fixing the
images of the states of lengths at most `m`, the images of the `𝒮_m` word maps are precisely the
`G_m`-invariants; consequently a strict increase to `𝒮_{m_{a+1}}` gives a unitary in `G_{m_a}` violating some
new state equation.

The symmetric words are read by jointly faithful ordinary readings (`JointRead`, Lemma 43.1: there are at
most `k` ordinary readings which jointly detect equality): `a` readings, the
`i`-th in `n i ≤ p` coordinates per letter, jointly injective, each carrying the value of every diagram to its
ordinary value, with self-adjoint idempotents `o i` of the unit whose left actions cut every map to the `i`-th
reading. An ordinary fibre is one such reading (`JointRead.ofFibre`). `FixAt m u` says that the unitaries `u i`
fix the `i`-th readings of the listed states of length at most `m`. A map whose readings are invariant under every
such tuple lies in `stSpaces m` (`mem_stSpaces_of_fixed`: for each reading the fixed-tensor statement gives a
generated map with the same `i`-th reading, as in `exists_symGenerators`; the sum of these maps cut
by the `o i` has all the readings of the map). Hence if `stSpaces m'` is not contained in `stSpaces m`, some listed
state of length at most `m'` has a reading not fixed by some tuple with `FixAt m` (`exists_unfixed`), and a
coordinate of the difference is a polynomial of degree at most `m'` in the real coordinates of the tuples
(`jcoords`), vanishing at every tuple with `FixAt m'` and not at that one (`exists_witness`).
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Bounded

open CategoryTheory MonoidalCategory MvPolynomial
open SymPlGH.CompactOpening SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Words
open SymPlGH.Decision.Spaces.Sharp SymPlGH.Decision.Spaces.Pair SymPlGH.Decision.Compile.Bal
open SymPlGH.Decision.Spaces.Fibres SymPlGH.Decision.Compile
open scoped Matrix Kronecker

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]
variable {D : Bool → C} {d : MonoidalDagger C}
variable (fin : ∀ X Y : C, FiniteDimensional ℂ (X ⟶ Y))
variable {Z : CentralLetters D d} {r : 𝟙_ C ⟶ D false ⊗ D true} {s : 𝟙_ C ⟶ D true ⊗ D false} {p : ℕ}

variable (Z r s p) in
/-- **Jointly faithful ordinary readings** of the maps between words (Lemma 43.1, ordinary fibres and their
sizes): `a` readings, the `i`-th with `n i ≤ p` coordinates per letter, jointly injective, each carrying the value
of every diagram to its ordinary value, and self-adjoint idempotents `o i` of the unit whose left action cuts a map
to its `i`-th reading. -/
structure JointRead where
  /-- The number of readings. -/
  a : ℕ
  /-- The number of coordinates of a letter in each reading. -/
  n : Fin a → ℕ
  n_le : ∀ i, n i ≤ p
  /-- The readings. -/
  read : ∀ (i : Fin a) (U V : Word Bool), (real D U ⟶ real D V) →ₗ[ℂ] Word.Mat (fun _ => n i) U V
  injective : ∀ {U V : Word Bool} (f : real D U ⟶ real D V), (∀ i, read i U V f = 0) → f = 0
  read_evalW : ∀ (i : Fin a) {G' : Word Bool → Word Bool → Type} (ev : ∀ {X Y}, G' X Y → (real D X ⟶ real D Y))
    {X Y : Word Bool} (Dg : Diagram (Std G') X Y),
    read i X Y (evalW Z r s ev Dg) = (ordinary (n i) G' (fun g => read i _ _ (ev g))).read' Dg
  /-- The idempotents of the unit cutting to each reading. -/
  o : Fin a → (𝟙_ C ⟶ 𝟙_ C)
  read_cut : ∀ (i j : Fin a) {U V : Word Bool} (y : real D U ⟶ real D V),
    read j U V (lact (o i) (real D U) ≫ y) = if i = j then read j U V y else 0

variable (J : JointRead Z r s p)

/-- The unitaries `u i` fix the `i`-th readings of the listed states of length at most `m`. -/
def FixAt (m : ℕ) (u : ∀ i, Matrix (Fin (J.n i)) (Fin (J.n i)) ℂ) : Prop :=
  ∀ i, ∀ g ∈ statesList (D := D) fin m,
    actR (u i) g.2.1 * J.read i g.1 g.2.1 g.2.2 = J.read i g.1 g.2.1 g.2.2 * actR (u i) g.1

/-- The list of target states up to length `m` is contained in the list up to every larger length. -/
theorem statesList_mono {m m' : ℕ} (h : m ≤ m') {g : Σ U V : Word Bool, real D U ⟶ real D V}
    (hg : g ∈ statesList fin m) : g ∈ statesList fin m' := by
  obtain ⟨l, hl, hmem⟩ := List.mem_flatMap.1 hg
  exact List.mem_flatMap.2 ⟨l, mem_boolLists m' l ((length_le_of_mem_boolLists m hl).trans h), hmem⟩

/-- A unitary fixing the images of the states up to length `m'` fixes those up to every shorter
    length `m ≤ m'`. -/
theorem fixAt_anti {m m' : ℕ} (h : m ≤ m') {u : ∀ i, Matrix (Fin (J.n i)) (Fin (J.n i)) ℂ}
    (hu : FixAt fin J m' u) : FixAt fin J m u := fun i g hg => hu i g (statesList_mono fin h hg)

/-- Every listed state starts at the empty word and ends at a word of length at most `m`. -/
theorem mem_statesList {m : ℕ} {g : Σ U V : Word Bool, real D U ⟶ real D V} (hg : g ∈ statesList fin m) :
    g.1 = .empty ∧ wlen g.2.1 ≤ m := by
  obtain ⟨l, hl, hmem⟩ := List.mem_flatMap.1 hg
  obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hmem
  exact ⟨rfl, by rw [wlen_canonL]; exact length_le_of_mem_boolLists m hl⟩

/-- The listed states as an indexed family. -/
def stIdx (m : ℕ) : Fin (statesList (D := D) fin m).length → Σ X Y : Word Bool, real D X ⟶ real D Y :=
  fun i => (statesList fin m)[i]

/-- Every diagram value over the listed states, with cups, caps and flips, lies in `stSpaces m`
(for `m ≥ 6`, so that the flips are among its maps). -/
theorem evalW_mem_stSpaces (dw : Word Bool → Word Bool) (pairW : ∀ V, ExactPairing (real D (dw V)) (real D V))
    (hdw : ∀ V, wlen (dw V) = wlen V) {m : ℕ} (hm : 6 ≤ m) :
    ∀ {X Y : Word Bool} (Dg : Diagram (Std (finGen (stIdx (D := D) fin m))) X Y),
      evalW Z r s (finGenMap (stIdx fin m)) Dg ∈ (stSpaces (d := d) fin r s m).S X Y := by
  intro X Y Dg
  induction Dg with
  | gen x =>
    cases x with
    | given g =>
      obtain ⟨i, hX, hY⟩ := g
      subst hX hY
      have h := gen_mem_stSpaces (d := d) fin r s (g := stIdx fin m i)
        (List.mem_append_right _ (List.getElem_mem _))
      simpa [evalW, finGenMap] using h
    | coev b =>
      cases b
      · exact gen_mem_stSpaces (d := d) fin r s (g := ⟨.empty, .tensor (.letter false) (.letter true), r⟩)
          (List.mem_append_left _ (by simp [cupsList]))
      · exact gen_mem_stSpaces (d := d) fin r s (g := ⟨.empty, .tensor (.letter true) (.letter false), s⟩)
          (List.mem_append_left _ (by simp [cupsList]))
    | ev b =>
      cases b
      · exact (stSpaces (d := d) fin r s m).adjoint_mem (gen_mem_stSpaces (d := d) fin r s
          (g := ⟨.empty, .tensor (.letter true) (.letter false), s⟩) (List.mem_append_left _ (by simp [cupsList])))
      · exact (stSpaces (d := d) fin r s m).adjoint_mem (gen_mem_stSpaces (d := d) fin r s
          (g := ⟨.empty, .tensor (.letter false) (.letter true), r⟩) (List.mem_append_left _ (by simp [cupsList])))
    | flip a b =>
      exact map_mem_stSpaces fin r s dw pairW hdw (by simp only [wlen]; omega) _
  | id X => exact (stSpaces (d := d) fin r s m).id_mem X
  | assoc X Y W => exact (stSpaces (d := d) fin r s m).assoc_mem X Y W
  | unitL X => exact (stSpaces (d := d) fin r s m).leftUnitor_mem X
  | unitR X => exact (stSpaces (d := d) fin r s m).rightUnitor_mem X
  | comp f g ihf ihg => exact (stSpaces (d := d) fin r s m).comp_mem ihf ihg
  | tensor f g ihf ihg => exact (stSpaces (d := d) fin r s m).tensor_mem ihf ihg
  | adjoint f ih => exact (stSpaces (d := d) fin r s m).adjoint_mem ih

omit [MonoidalPreadditive C] [MonoidalLinear ℂ C] in
/-- The action of the identity on the coordinates of a word is the identity. -/
theorem actR_one {k : ℕ} : ∀ W : Word Bool, actR (1 : Matrix (Fin k) (Fin k) ℂ) W = 1
  | .empty => rfl
  | .letter b => by cases b <;> simp [actR]
  | .tensor X Y => by
    show actR (1 : Matrix (Fin k) (Fin k) ℂ) X ⊗ₖ actR (1 : Matrix (Fin k) (Fin k) ℂ) Y = 1
    rw [actR_one X, actR_one Y, Matrix.one_kronecker_one]

/-- **The left action of an endomorphism of the unit lies in the generated symmetry.** -/
theorem lact_mem_stSpaces {m : ℕ} (f : 𝟙_ C ⟶ 𝟙_ C) (U : Word Bool) :
    lact f (real D U) ∈ (stSpaces (d := d) fin r s m).S U U := by
  have hf : f ∈ (stSpaces (d := d) fin r s m).S .empty .empty :=
    canonState_mem_stSpaces fin r s [] (Nat.zero_le m) f
  have h1 : (f ⊗ₘ 𝟙 (real D U)) ∈ (stSpaces (d := d) fin r s m).S (.tensor .empty U) (.tensor .empty U) :=
    (stSpaces (d := d) fin r s m).tensor_mem hf ((stSpaces (d := d) fin r s m).id_mem U)
  have e : lact f (real D U) = (λ_ (real D U)).inv ≫ (f ⊗ₘ 𝟙 (real D U)) ≫ (λ_ (real D U)).hom := by
    rw [MonoidalCategory.tensorHom_id]
    rfl
  rw [e]
  exact (stSpaces (d := d) fin r s m).comp_mem ((stSpaces (d := d) fin r s m).leftUnitor_inv_mem U)
    ((stSpaces (d := d) fin r s m).comp_mem h1 ((stSpaces (d := d) fin r s m).leftUnitor_mem U))

/-- **Invariant maps lie in the generated symmetry** (Lemma 43.8, joint calculation with jointly faithful
readings): a map whose `i`-th reading commutes with `u i` for every tuple of unitaries fixing the readings of the
listed states of length at most `m` lies in `stSpaces m`. -/
theorem mem_stSpaces_of_fixed (hF : FixedTensorsStatement) (dw : Word Bool → Word Bool)
    (pairW : ∀ V, ExactPairing (real D (dw V)) (real D V)) (hdw : ∀ V, wlen (dw V) = wlen V)
    {m : ℕ} (hm : 6 ≤ m) {U W : Word Bool} (f : real D U ⟶ real D W)
    (hf : ∀ u : ∀ i, Matrix (Fin (J.n i)) (Fin (J.n i)) ℂ, (∀ i, u i ∈ Matrix.unitaryGroup (Fin (J.n i)) ℂ) →
      FixAt fin J m u → ∀ i, actR (u i) W * J.read i U W f = J.read i U W f * actR (u i) U) :
    f ∈ (stSpaces (d := d) fin r s m).S U W := by
  classical
  let gs := stIdx (D := D) fin m
  -- for each reading, a generated map with the reading of `f`
  have hcomp : ∀ i, ∃ y ∈ Submodule.span ℂ (Set.range (evalW Z r s (finGenMap gs) :
      Diagram (Std (finGen gs)) U W → (real D U ⟶ real D W))), J.read i U W y = J.read i U W f := by
    intro i
    let t : ∀ {X Y : Word Bool}, (real D X ⟶ real D Y) → Word.Mat (fun _ : Bool => J.n i) X Y :=
      fun {X Y} g => J.read i X Y g
    let tL : Reading (finGen gs) (J.n i) := fun {X Y} g' => t (finGenMap gs g')
    let one : ∀ j, Matrix (Fin (J.n j)) (Fin (J.n j)) ℂ := fun j => 1
    have hfix : ∀ u ∈ Matrix.unitaryGroup (Fin (J.n i)) ℂ, Carries (pos := id) u (finGen gs) tL tL →
        FixAt fin J m (Function.update one i u) := by
      intro u _ hc j g hg
      by_cases hj : j = i
      · subst hj
        rw [Function.update_self]
        obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hg
        have h := hc (⟨⟨k, hk⟩, rfl, rfl⟩ : finGen gs (gs ⟨k, hk⟩).1 (gs ⟨k, hk⟩).2.1)
        simp only [tL, t, finGenMap, eqToHom_refl, Category.id_comp, Category.comp_id] at h
        rw [actR_eq_act, actR_eq_act]
        exact h
      · rw [Function.update_of_ne hj, actR_one, actR_one, Matrix.one_mul, Matrix.mul_one]
    have hunit : ∀ u ∈ Matrix.unitaryGroup (Fin (J.n i)) ℂ, ∀ j,
        Function.update one i u j ∈ Matrix.unitaryGroup (Fin (J.n j)) ℂ := by
      intro u hu j
      by_cases hj : j = i
      · subst hj
        rw [Function.update_self]
        exact hu
      · rw [Function.update_of_ne hj]
        exact one_mem _
    have hw : t f ∈ (ordinary (J.n i) (finGen gs) tL).homSpan U W :=
      map_mem_of_equivariant' hF (t f) fun u hu hc => by
        have h := hf _ (hunit u hu) (hfix u hu hc) i
        rw [Function.update_self] at h
        rwa [actR_eq_act, actR_eq_act] at h
    have hread : ∀ Dg : Diagram (Std (finGen gs)) U W,
        J.read i U W (evalW Z r s (finGenMap gs) Dg) = (ordinary (J.n i) (finGen gs) tL).read' Dg :=
      fun Dg => J.read_evalW i (finGenMap gs) Dg
    have himage : (J.read i U W) '' Set.range (evalW Z r s (finGenMap gs) :
        Diagram (Std (finGen gs)) U W → (real D U ⟶ real D W)) =
        Set.range ((ordinary (J.n i) (finGen gs) tL).read' : Diagram (Std (finGen gs)) U W → _) := by
      rw [← Set.range_comp]
      exact congrArg Set.range (funext hread)
    have hw' : t f ∈ (Submodule.span ℂ (Set.range (evalW Z r s (finGenMap gs) :
        Diagram (Std (finGen gs)) U W → (real D U ⟶ real D W)))).map (J.read i U W) := by
      rw [Submodule.map_span, himage]
      exact hw
    obtain ⟨y, hy, hyf⟩ := hw'
    exact ⟨y, hy, hyf⟩
  choose y hy hyf using hcomp
  -- the cut maps add up to `f`
  have hspan : ∀ i, y i ∈ (stSpaces (d := d) fin r s m).S U W := fun i =>
    Submodule.span_le.2 (Set.range_subset_iff.2 fun Dg => evalW_mem_stSpaces fin dw pairW hdw hm Dg) (hy i)
  have hsum : f = ∑ i, lact (J.o i) (real D U) ≫ y i := by
    refine sub_eq_zero.1 (J.injective _ fun j => ?_)
    rw [map_sub, map_sum, sub_eq_zero]
    simp_rw [J.read_cut]
    rw [Finset.sum_ite_eq' Finset.univ j, ite_eq_left (Finset.mem_univ _), hyf j]
  rw [hsum]
  exact Submodule.sum_mem _ fun i _ => (stSpaces (d := d) fin r s m).comp_mem
    (lact_mem_stSpaces fin (J.o i) U) (hspan i)

/-- **A strict increase gives an unfixed state.** -/
theorem exists_unfixed (hF : FixedTensorsStatement) (dw : Word Bool → Word Bool)
    (pairW : ∀ V, ExactPairing (real D (dw V)) (real D V)) (hdw : ∀ V, wlen (dw V) = wlen V)
    {m m' : ℕ} (hm : 6 ≤ m)
    (hstrict : ¬ ∀ U V, (stSpaces (d := d) fin r s m').S U V ≤ (stSpaces (d := d) fin r s m).S U V) :
    ∃ g ∈ statesList (D := D) fin m', ∃ u : ∀ i, Matrix (Fin (J.n i)) (Fin (J.n i)) ℂ,
      (∀ i, u i ∈ Matrix.unitaryGroup (Fin (J.n i)) ℂ) ∧ FixAt fin J m u ∧
        ∃ i, actR (u i) g.2.1 * J.read i g.1 g.2.1 g.2.2 ≠ J.read i g.1 g.2.1 g.2.2 * actR (u i) g.1 := by
  by_contra hno
  push Not at hno
  apply hstrict
  intro U V
  refine genS_le (d := d) (gens := listGens (stGens fin r s m')) (stSpaces (d := d) fin r s m) (fun X Y f hf => ?_) U V
  rcases List.mem_append.1 (show ⟨X, Y, f⟩ ∈ stGens fin r s m' from hf) with hc | hst
  · exact gen_mem_stSpaces (d := d) fin r s (g := ⟨X, Y, f⟩) (List.mem_append_left _ hc)
  · exact mem_stSpaces_of_fixed fin J hF dw pairW hdw hm f fun u hu hfx i => hno _ hst u hu hfx i

/-- **The real coordinates of a tuple of matrices** placed among `K` variables. -/
def jcoords {K : ℕ} (ι : (Σ i, Fin (J.n i) × Fin (J.n i) × Bool) ↪ Fin K)
    (u : ∀ i, Matrix (Fin (J.n i)) (Fin (J.n i)) ℂ) : Fin K → ℝ :=
  fun v => ∑ c, if ι c = v then coordVal (u c.1) c.2 else 0

/-- The coordinates of a family of matrices at an embedded index are the corresponding real
    coordinates. -/
theorem jcoords_apply {K : ℕ} (ι : (Σ i, Fin (J.n i) × Fin (J.n i) × Bool) ↪ Fin K)
    (u : ∀ i, Matrix (Fin (J.n i)) (Fin (J.n i)) ℂ) (c : Σ i, Fin (J.n i) × Fin (J.n i) × Bool) :
    jcoords J ι u (ι c) = coordVal (u c.1) c.2 := by
  unfold jcoords
  rw [Finset.sum_eq_single c]
  · simp
  · intro b _ hb
    simp [ι.injective.ne hb]
  · simp

/-- **The witness polynomial of a strict increase** (Lemma 43.8), in the real coordinates of the tuples
`jcoords ι`. -/
theorem exists_witness {K : ℕ} (ι : (Σ i, Fin (J.n i) × Fin (J.n i) × Bool) ↪ Fin K)
    (hF : FixedTensorsStatement) (dw : Word Bool → Word Bool)
    (pairW : ∀ V, ExactPairing (real D (dw V)) (real D V)) (hdw : ∀ V, wlen (dw V) = wlen V)
    {m m' : ℕ} (hm : 6 ≤ m)
    (hstrict : ¬ ∀ U V, (stSpaces (d := d) fin r s m').S U V ≤ (stSpaces (d := d) fin r s m).S U V) :
    ∃ P : MvPolynomial (Fin K) ℂ, P.totalDegree ≤ m' ∧
      (∀ u' : ∀ i, Matrix (Fin (J.n i)) (Fin (J.n i)) ℂ, (∀ i, u' i ∈ Matrix.unitaryGroup (Fin (J.n i)) ℂ) →
        FixAt fin J m' u' → evalR (jcoords J ι u') P = 0) ∧
      ∃ u : ∀ i, Matrix (Fin (J.n i)) (Fin (J.n i)) ℂ, (∀ i, u i ∈ Matrix.unitaryGroup (Fin (J.n i)) ℂ) ∧
        FixAt fin J m u ∧ evalR (jcoords J ι u) P ≠ 0 := by
  obtain ⟨g, hg, u, hu, hfx, i, hne⟩ := exists_unfixed fin J hF dw pairW hdw hm hstrict
  obtain ⟨hX, hlen⟩ := mem_statesList fin hg
  obtain ⟨X, W, t⟩ := g
  simp only at hX hlen hne
  subst hX
  set v : Matrix (Word.Index (fun _ => J.n i) W) Unit ℂ := J.read i .empty W t
  have hne' : actR (u i) W * v - v ≠ 0 := by
    intro h
    apply hne
    rw [sub_eq_zero] at h
    rw [h]
    show v = v * 1
    rw [Matrix.mul_one]
  obtain ⟨a, b, hab⟩ : ∃ a b, (actR (u i) W * v - v) a b ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hne' (Matrix.ext hall)
  cases b
  let ιi : Fin (J.n i) × Fin (J.n i) × Bool ↪ Fin K := (Function.Embedding.sigmaMk i).trans ι
  have hx : ∀ u' : ∀ j, Matrix (Fin (J.n j)) (Fin (J.n j)) ℂ, ∀ c, jcoords J ι u' (ιi c) = coordVal (u' i) c :=
    fun u' c => jcoords_apply J ι u' ⟨i, c⟩
  refine ⟨fixPoly ιi W v a, (totalDegree_fixPoly_le ιi W v a).trans hlen, ?_, u, hu, hfx, ?_⟩
  · intro u' _ hfx'
    rw [evalR_fixPoly_of (hx u')]
    have h := hfx' i _ hg
    simp only at h
    have h1 : actR (u' i) W * v = v := by
      rw [show v = J.read i .empty W t from rfl, h]
      show J.read i .empty W t * 1 = _
      rw [Matrix.mul_one]
    rw [h1, sub_self, Matrix.zero_apply]
  · rw [evalR_fixPoly_of (hx u)]
    exact hab

end SymPlGH.Decision.Bounded
