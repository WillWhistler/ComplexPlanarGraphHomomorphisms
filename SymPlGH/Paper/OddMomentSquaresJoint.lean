module

public import SymPlGH.Decision.Bounded.Stab

/-!
# Generators for the symmetric words of a target whose scalars have several minimal projections

Lemma 43.6 (a), with Lemma 43.1: the further tensors. The scalars of the family may have several minimal
projections; on each of them the generated maps have ordinary coordinates, and together these coordinates are
faithful (`JointRead`). For one reading `t` in `n` coordinates the ideal of the fixing equations of all word maps, in
the polynomial ring of the entries of `u` and `ū`, is finitely generated (Hilbert's basis theorem), so a unitary
fixing the readings of finitely many word maps fixes the readings of all (`exists_fixing_finite`). Taking these
finitely many maps for every reading, and the projections `o i` of the unit that cut a map to its `i`-th reading,
every word map is a linear combination of values of diagrams in them, the cups, the caps and the flips: for each
reading the fixed-tensor statement of Theorem 13.32 gives a generated map with the same `i`-th reading, and the sum
of these maps cut by the `o i` has all the readings of the map (`exists_symGenerators_joint`).
-/

@[expose] public section

noncomputable section

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.OddMoment

open CategoryTheory MonoidalCategory MvPolynomial
open SymPlGH.CompactOpening SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Words
open SymPlGH.Decision.Spaces.Sharp SymPlGH.Decision.Spaces.Pair SymPlGH.Decision.Bounded
open SymPlGH.Decision.Spaces.Fibres
open OrderedCoordinateMatrix Word
open scoped Matrix Kronecker

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]
variable {D : Bool → C} {d : MonoidalDagger C}
variable {Z : CentralLetters D d} {r : 𝟙_ C ⟶ D false ⊗ D true} {s : 𝟙_ C ⟶ D true ⊗ D false} {p : ℕ}

/-- **Finitely many word maps fix the readings of all** (Hilbert's basis theorem): for a reading `t` of the word
maps in `n` coordinates there is a finite family of word maps such that every matrix `u` whose action commutes with
the readings of the family commutes with the readings of all word maps. -/
theorem exists_fixing_finite (n : ℕ)
    (t : ∀ {X Y : Word Bool}, (real D X ⟶ real D Y) → Word.Mat (fun _ : Bool => n) X Y) :
    ∃ (ι : Type) (_ : Finite ι) (gs : ι → Σ X Y : Word Bool, real D X ⟶ real D Y),
      ∀ u : Matrix (Fin n) (Fin n) ℂ,
        (∀ k, act id u (gs k).2.1 * t (gs k).2.2 = t (gs k).2.2 * act id u (gs k).1) →
          ∀ {X Y : Word Bool} (g : real D X ⟶ real D Y), act id u Y * t g = t g * act id u X := by
  classical
  let S : Set (MvPolynomial (UVar n) ℂ) :=
    {P | ∃ (X Y : Word Bool) (g : real D X ⟶ real D Y) (a : Index (fun _ : Bool => n) Y)
      (b : Index (fun _ : Bool => n) X), P = fixPoly (t g) a b}
  have hfg : (Ideal.span S).FG := IsNoetherian.noetherian _
  obtain ⟨S', hS'S, hspan⟩ := (Submodule.fg_span_iff_fg_span_finset_subset S).mp hfg
  have hmem : ∀ P : S', ∃ (X Y : Word Bool) (g : real D X ⟶ real D Y)
      (a : Index (fun _ : Bool => n) Y) (b : Index (fun _ : Bool => n) X),
      (P : MvPolynomial (UVar n) ℂ) = fixPoly (t g) a b := fun P => hS'S P.2
  choose X Y g a b hP using hmem
  refine ⟨S', inferInstance, fun P => ⟨X P, Y P, g P⟩, fun u hu X' Y' g' => ?_⟩
  let ev : MvPolynomial (UVar n) ℂ →+* ℂ := eval (uPoint u)
  have hS' : ∀ P ∈ (S' : Set (MvPolynomial (UVar n) ℂ)), ev P = 0 := by
    intro P hPm
    rw [show P = fixPoly (t (g ⟨P, hPm⟩)) (a ⟨P, hPm⟩) (b ⟨P, hPm⟩) from hP ⟨P, hPm⟩]
    have e := congrFun (congrFun (fixPoly_eval u (t (g ⟨P, hPm⟩))) (a ⟨P, hPm⟩)) (b ⟨P, hPm⟩)
    simp only [Matrix.map_apply] at e
    change ev _ = 0
    rw [e, hu ⟨P, hPm⟩, sub_self, Matrix.zero_apply]
  have hker : Ideal.span S ≤ RingHom.ker ev := by
    change Submodule.span _ S ≤ _
    rw [hspan]
    exact Ideal.span_le.mpr fun P hPm => hS' P hPm
  rw [← sub_eq_zero]
  ext a' b'
  have hz := hker (Ideal.subset_span ⟨X', Y', g', a', b', rfl⟩)
  rw [RingHom.mem_ker] at hz
  have e := congrFun (congrFun (fixPoly_eval u (t g')) a') b'
  simp only [Matrix.map_apply] at e
  rw [Matrix.zero_apply, ← e]
  exact hz

/-- The map of a generator of an indexed list at its own words. -/
theorem finGenMap_self {ι : Type} (gs : ι → Σ X Y : Word Bool, real D X ⟶ real D Y) (k : ι) :
    finGenMap gs (⟨k, rfl, rfl⟩ : finGen gs (gs k).1 (gs k).2.1) = (gs k).2.2 := by
  change 𝟙 _ ≫ (gs k).2.2 ≫ 𝟙 _ = _
  rw [Category.id_comp, Category.comp_id]

/-- The diagram of the left action of a generator of the empty word on a word. -/
def lactDiagram {G : Word Bool → Word Bool → Type} (x : G .empty .empty) (U : Word Bool) :
    Diagram (Std G) U U :=
  .comp (.adjoint (.unitL U)) (.comp (.tensor (.gen (.given x)) (.id U)) (.unitL U))

/-- The value of the diagram of the left action is the left action of the value of the generator. -/
theorem evalW_lactDiagram {G : Word Bool → Word Bool → Type} (ev : ∀ {X Y}, G X Y → (real D X ⟶ real D Y))
    (x : G .empty .empty) (U : Word Bool) :
    evalW Z r s ev (lactDiagram x U) = lact (ev x) (real D U) := by
  change d.adjoint (λ_ (real D U)).hom ≫ (ev x ⊗ₘ 𝟙 (real D U)) ≫ (λ_ (real D U)).hom = _
  rw [d.adjoint_leftUnitor, MonoidalCategory.tensorHom_id]
  rfl

/-- **Generators for the symmetric words with jointly faithful ordinary readings** (Lemma 43.6 (a), with
Lemma 43.1): a finite list of word maps of the target whose diagrams, with the cups, caps and flips, span all word
maps, when the scalars of the target have several minimal projections. -/
theorem exists_symGenerators_joint (hF : FixedTensorsStatement) (J : JointRead Z r s p) :
    ∃ (ι : Type) (_ : Finite ι) (gs : ι → Σ X Y : Word Bool, real D X ⟶ real D Y),
      ∀ (U W : Word Bool) (f : real D U ⟶ real D W),
        f ∈ Submodule.span ℂ (Set.range (evalW Z r s (finGenMap gs) :
          Diagram (Std (finGen gs)) U W → (real D U ⟶ real D W))) := by
  choose ιs hιs G hG using fun i => exists_fixing_finite (D := D) (J.n i) (fun {X Y} g => J.read i X Y g)
  let gs : (Σ i, ιs i) ⊕ Fin J.a → Σ X Y : Word Bool, real D X ⟶ real D Y :=
    Sum.elim (fun k => G k.1 k.2) (fun i => ⟨.empty, .empty, J.o i⟩)
  have : ∀ i, Finite (ιs i) := hιs
  refine ⟨(Σ i, ιs i) ⊕ Fin J.a, inferInstance, gs, fun U W f => ?_⟩
  set Sp := Submodule.span ℂ (Set.range (evalW Z r s (finGenMap gs) :
    Diagram (Std (finGen gs)) U W → (real D U ⟶ real D W)))
  -- for each reading, a generated map with the reading of `f`
  have hcomp : ∀ i, ∃ y ∈ Sp, J.read i U W y = J.read i U W f := by
    intro i
    let tL : Reading (finGen gs) (J.n i) := fun {X Y} g' => J.read i X Y (finGenMap gs g')
    have hcarry : ∀ u ∈ Matrix.unitaryGroup (Fin (J.n i)) ℂ, Carries (pos := id) u (finGen gs) tL tL →
        act id u W * J.read i U W f = J.read i U W f * act id u U := by
      intro u _ hc
      refine hG i u (fun k => ?_) f
      have h := hc (⟨Sum.inl ⟨i, k⟩, rfl, rfl⟩ : finGen gs (gs (Sum.inl ⟨i, k⟩)).1 (gs (Sum.inl ⟨i, k⟩)).2.1)
      simp only [tL] at h
      rw [finGenMap_self] at h
      exact h
    have hw : J.read i U W f ∈ (ordinary (J.n i) (finGen gs) tL).homSpan U W :=
      map_mem_of_equivariant' hF (J.read i U W f) hcarry
    have hread : ∀ Dg : Diagram (Std (finGen gs)) U W,
        J.read i U W (evalW Z r s (finGenMap gs) Dg) = (ordinary (J.n i) (finGen gs) tL).read' Dg :=
      fun Dg => J.read_evalW i (finGenMap gs) Dg
    have himage : (J.read i U W) '' Set.range (evalW Z r s (finGenMap gs) :
        Diagram (Std (finGen gs)) U W → (real D U ⟶ real D W)) =
        Set.range ((ordinary (J.n i) (finGen gs) tL).read' : Diagram (Std (finGen gs)) U W → _) := by
      rw [← Set.range_comp]
      exact congrArg Set.range (funext hread)
    have hw' : J.read i U W f ∈ Sp.map (J.read i U W) := by
      rw [Submodule.map_span, himage]
      exact hw
    obtain ⟨y, hy, hyf⟩ := hw'
    exact ⟨y, hy, hyf⟩
  choose y hy hyf using hcomp
  -- the cut maps add up to `f`
  have hsum : f = ∑ i, lact (J.o i) (real D U) ≫ y i := by
    refine sub_eq_zero.1 (J.injective _ fun j => ?_)
    rw [map_sub, map_sum, sub_eq_zero]
    simp_rw [J.read_cut]
    rw [Finset.sum_ite_eq' Finset.univ j, ite_eq_left (Finset.mem_univ _), hyf j]
  -- the cut of a generated map is generated
  have hcut : ∀ i, ∀ z ∈ Sp, lact (J.o i) (real D U) ≫ z ∈ Sp := by
    intro i z hz
    let x : finGen gs .empty .empty := ⟨Sum.inr i, rfl, rfl⟩
    have hx : finGenMap gs x = J.o i := finGenMap_self gs (Sum.inr i)
    let Lm : (real D U ⟶ real D W) →ₗ[ℂ] (real D U ⟶ real D W) :=
      { toFun := fun z => lact (J.o i) (real D U) ≫ z
        map_add' := fun a b => Preadditive.comp_add _ _ _ _ _ _
        map_smul' := fun c a => Linear.comp_smul _ _ _ _ _ _ }
    have hle : Sp ≤ Sp.comap Lm := by
      refine Submodule.span_le.2 (Set.range_subset_iff.2 fun Dg => ?_)
      change lact (J.o i) (real D U) ≫ evalW Z r s (finGenMap gs) Dg ∈ Sp
      have e : lact (J.o i) (real D U) ≫ evalW Z r s (finGenMap gs) Dg =
          evalW Z r s (finGenMap gs) (.comp (lactDiagram x U) Dg) := by
        change _ = evalW Z r s (finGenMap gs) (lactDiagram x U) ≫ evalW Z r s (finGenMap gs) Dg
        rw [evalW_lactDiagram, hx]
      rw [e]
      exact Submodule.subset_span ⟨_, rfl⟩
    exact hle hz
  rw [hsum]
  exact Submodule.sum_mem _ fun i _ => hcut i _ (hy i)

end SymPlGH.Paper.OddMoment
