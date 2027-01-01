module

public import SymPlGH.Structure.Lift.Reduction
public import SymPlGH.Structure.Lift.PowerSpecialization
public import SymPlGH.Problem.AmplitudeRegularizedQuery
public import SymPlGH.Problem.RankOneTensorRelabel

/-!
# The reverse direction of the ordinary lift

Lemma 20.5: hardness of the lift `D` gives hardness of the edge `B`.

The proof here uses no vertex-weight gadget. Raise the positive part of
every entry to the power `s + 1` (`scaledEntries`), a multiplicative
homomorphism of the entry group with inverse on its image. For `s` large
the raised edge `B'` has a **regular** base `b^{s+1}`: every active profile
stays nonzero at every positive degree (largest-level argument), and degree
zero is the class size. Then

  `Hard D → Hard D'' → Hard D' → Hard B' → Hard B`,

where `D''` raises the positive part of the lift, `D'` is the lift of `B'`
with the same levels, profile and multiplicities (equal to `D''` up to
relabelling the copies), `D' → B'` is the regularized query
at the true base, and `B' → B` is the homomorphism.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Structure.OrdinaryLift

open PlanarCounting.Statement SymPlGH.GHStatement SymPlGH.Assembly SymPlGH.Structure.Tools
open scoped BigOperators Classical

variable {q : ℕ}

/-- Hardness depends only on the value function. -/
theorem isTuringHard_of_value_eq {q r : ℕ} (F : ExactFieldPresentation)
    (M : SymmetricInteraction F.K q) (N : SymmetricInteraction F.K r)
    (same : value (⟨F, M⟩ : Presentation q) = value (⟨F, N⟩ : Presentation r))
    (hard : SymPlGH.GHStatement.IsTuringHard (⟨F, N⟩ : Presentation r)) :
    SymPlGH.GHStatement.IsTuringHard (⟨F, M⟩ : Presentation q) := by
  unfold SymPlGH.GHStatement.IsTuringHard at hard ⊢
  rw [same]
  exact hard

/-- A product of entries with exponents one at two places. -/
theorem prod_pow_two_singles {I K : Type} [Fintype I] [DecidableEq I] [CommMonoid K]
    (f : I → K) (a b : I) :
    ∏ i, f i ^ ((Pi.single a 1 : I → ℕ) i + (Pi.single b 1 : I → ℕ) i) = f a * f b := by
  simp only [pow_add, Finset.prod_mul_distrib]
  congr 1
  · rw [Finset.prod_eq_single a (fun c _ hc => by simp [hc]) (by simp)]
    simp
  · rw [Finset.prod_eq_single b (fun c _ hc => by simp [hc]) (by simp)]
    simp

/-- A two-by-two minor identity transfers along a specialization. -/
theorem minor_transfer {I K : Type} [Fintype I] [DecidableEq I] [Field K] {e e' : I → K}
    (special : IsZeroPreservingSpecialization e e') (ne : ∀ i, e i ≠ 0) (a b c d : I)
    (h : e a * e b = e c * e d) : e' a * e' b = e' c * e' d := by
  have := special.2 (Pi.single a 1 + Pi.single b 1) (Pi.single c 1 + Pi.single d 1)
  simp only [Pi.add_apply, prod_pow_two_singles] at this
  exact this (mul_ne_zero (ne a) (ne b)) h

/-- Proportionality of zero-free rows is the vanishing of the minors with a
fixed column. -/
theorem rowProportional_iff_minors {K : Type} [Field K] (M : SymmetricInteraction K q)
    (ne : ∀ i j, M.table i j ≠ 0) (k0 : Fin q) (x x' : Fin q) :
    RowProportional M x x' ↔ ∀ k, M.table x k * M.table x' k0 = M.table x k0 * M.table x' k := by
  constructor
  · rintro ⟨c, _, hrow⟩ k
    rw [hrow k, hrow k0]
    ring
  · intro h
    refine ⟨M.table x k0 / M.table x' k0, div_ne_zero (ne _ _) (ne _ _), fun k => ?_⟩
    field_simp [ne x' k0]
    rw [h k]

namespace Input

variable (I : Input q)

/-- The moduli are symmetric. -/
theorem ρ_symm (x y : Fin q) : I.ρ x y = I.ρ y x := by
  have h : (I.ρ x y : ℝ) = I.ρ y x := by rw [← norm_A, ← norm_A, a_symm]
  exact_mod_cast h

/-- The table as a function of entry positions. -/
def entries (p : Fin q × Fin q) : I.P.field.K := I.M.table p.1 p.2

/-- The moduli as a function of entry positions. -/
def moduli (p : Fin q × Fin q) : ℚ := I.ρ p.1 p.2

/-- The entries have the moduli as absolute values. -/
theorem entries_norm (p : Fin q × Fin q) : ‖I.ι (I.entries p)‖ = (I.moduli p : ℝ) := by
  exact I.norm_A p.1 p.2

/-- The edge with positive parts raised to the power `s + 1`. -/
def raised (s : ℕ) : SymmetricInteraction I.P.field.K q where
  table x y := scaledEntries I.entries I.moduli s (x, y)
  symmetric x y := by
    simp only [scaledEntries, entries, moduli]
    rw [I.M.symmetric, I.ρ_symm]

/-- The raised presentation `B'`. -/
abbrev P' (s : ℕ) : Presentation q := { I.P with interaction := I.raised s }

/-- The raised table is a zero-preserving specialization of the interaction. -/
theorem raised_special (s : ℕ) : IsZeroPreservingSpecialization
    (fun p : Fin q × Fin q => I.P.interaction.table p.1 p.2)
    (fun p : Fin q × Fin q => (I.raised s).table p.1 p.2) :=
  specialization_scaled I.entries_norm s

/-- The interaction is a zero-preserving specialization of the raised table. -/
theorem raised_unspecial (s : ℕ) : IsZeroPreservingSpecialization
    (fun p : Fin q × Fin q => (I.raised s).table p.1 p.2)
    (fun p : Fin q × Fin q => I.P.interaction.table p.1 p.2) :=
  specialization_unscaled I.entries_norm (fun p => I.ρ_pos p.1 p.2) s

/-- The raised table has no zero entries. -/
theorem raised_ne (s : ℕ) (x y : Fin q) : (I.raised s).table x y ≠ 0 := by
  change I.M.table x y * algebraMap ℚ I.P.field.K (I.ρ x y ^ s) ≠ 0
  exact mul_ne_zero (I.table_ne_zero x y)
    ((map_ne_zero _).mpr (pow_ne_zero _ (I.ρ_pos x y).ne'))

/-- Raising keeps the proportional classes. -/
theorem raised_proportional_iff (s : ℕ) (x x' : Fin q) :
    RowProportional (I.raised s) x x' ↔ RowProportional I.M x x' := by
  rw [rowProportional_iff_minors _ (I.raised_ne s) I.y0,
    rowProportional_iff_minors _ I.table_ne_zero I.y0]
  constructor
  · intro h k
    exact minor_transfer (I.raised_unspecial s) (fun p => I.raised_ne s p.1 p.2)
      (x, k) (x', I.y0) (x, I.y0) (x', k) (h k)
  · intro h k
    exact minor_transfer (I.raised_special s) (fun p => I.table_ne_zero p.1 p.2)
      (x, k) (x', I.y0) (x, I.y0) (x', k) (h k)

end Input

/-! ### Class indices of an arbitrary interaction -/

section Generic

variable {K : Type} [Field K] (M : SymmetricInteraction K q)

/-- A member of a class index. -/
def memOf (c : Fin (Fintype.card (TwinClass M))) : Fin q :=
  twinRepresentative M ((twinClassEquivFin M).symm c)

/-- The member of a class has that class index. -/
theorem memOf_index (c : Fin (Fintype.card (TwinClass M))) : twinClassIndex M (memOf M c) = c := by
  simp [memOf, twinClassIndex, twinClassOf_representative]

/-- Colours with the same class index have the same twin class. -/
theorem classOf_eq_of_index {x x' : Fin q} (h : twinClassIndex M x = twinClassIndex M x') :
    twinClassOf M x = twinClassOf M x' :=
  (twinClassEquivFin M).injective h

/-- Two colours lie in the same twin class exactly when their rows are proportional. -/
theorem classOf_eq_iff (x x' : Fin q) :
    twinClassOf M x = twinClassOf M x' ↔ RowProportional M x x' :=
  ⟨fun h => Quotient.exact h, fun h => Quotient.sound h⟩

/-- Two colours have the same class index exactly when their rows are proportional. -/
theorem index_eq_iff (x x' : Fin q) :
    twinClassIndex M x = twinClassIndex M x' ↔ RowProportional M x x' := by
  rw [← classOf_eq_iff]
  exact ⟨classOf_eq_of_index M, fun h => congrArg (twinClassEquivFin M) h⟩

end Generic

namespace Input

variable (I : Input q) (s : ℕ)

/-- Raising keeps the class indices. -/
theorem index_raised_iff (x x' : Fin q) :
    twinClassIndex (I.raised s) x = twinClassIndex (I.raised s) x' ↔
      twinClassIndex I.M x = twinClassIndex I.M x' := by
  rw [index_eq_iff, index_eq_iff, I.raised_proportional_iff]

/-- The class representative of the raised edge. -/
def o' (x : Fin q) : Fin q := twinRepresentative (I.raised s) (twinClassOf (I.raised s) x)

/-- The raised representative has the twin class of the colour. -/
theorem o'_class (x : Fin q) : twinClassOf I.M (I.o' s x) = twinClassOf I.M x := by
  rw [classOf_eq_iff, ← I.raised_proportional_iff s, ← classOf_eq_iff]
  exact twinClassOf_representative _ _

/-- A rational number as an element of the coefficient field. -/
abbrev alg (z : ℚ) : I.P.field.K := algebraMap ℚ I.P.field.K z

/-- The raised entry is the entry times the power of the modulus. -/
theorem raised_apply (x k : Fin q) :
    (I.raised s).table x k = I.M.table x k * I.alg (I.ρ x k ^ s) := rfl

/-- Each raised row is a scalar multiple of the raised row of its representative. -/
theorem raised_eq_lam (x k : Fin q) :
    (I.raised s).table x k = (I.lam x * I.alg (I.β x ^ s)) * (I.raised s).table (I.o x) k := by
  rw [raised_apply, raised_apply, I.table_eq_lam, I.ρ_eq, mul_pow]
  simp only [alg, map_mul]
  ring

/-- The field image of a nonzero rational is nonzero. -/
theorem alg_ne_zero {z : ℚ} (h : z ≠ 0) : I.alg z ≠ 0 := (map_ne_zero _).mpr h

/-- Every proportionality factor is nonzero. -/
theorem lam_ne_zero (x : Fin q) : I.lam x ≠ 0 := twinAmplitude_ne_zero _ _

/-- The twin amplitude of the raised edge. -/
theorem lam'_eq (x : Fin q) :
    twinAmplitude (I.raised s) x =
      I.lam x * I.alg (I.β x ^ s) / (I.lam (I.o' s x) * I.alg (I.β (I.o' s x) ^ s)) := by
  have row := twinAmplitude_row (I.raised s) x I.y0
  have hx := I.raised_eq_lam s x I.y0
  have ho := I.raised_eq_lam s (I.o' s x) I.y0
  rw [I.o_eq_of_class (I.o'_class s x)] at ho
  change (I.raised s).table x I.y0 =
    twinAmplitude (I.raised s) x * (I.raised s).table (I.o' s x) I.y0 at row
  have ne := I.raised_ne s (I.o x) I.y0
  have den : I.lam (I.o' s x) * I.alg (I.β (I.o' s x) ^ s) ≠ 0 :=
    mul_ne_zero (I.lam_ne_zero _) (I.alg_ne_zero (pow_ne_zero _ (I.β_pos _).ne'))
  rw [eq_div_iff den]
  apply mul_right_cancel₀ ne
  rw [mul_assoc, ← ho, ← row, hx]

/-- The class factor of the raised twin amplitudes. -/
def C (x : Fin q) : I.P.field.K :=
  I.alg (I.unit x ^ (s + 1)) / (I.ξ (I.o' s x) * I.alg (I.β (I.o' s x) ^ (s + 1)))

/-- The twin amplitude of the raised table splits into a scale, a phase and a base power. -/
theorem lam'_split (x : Fin q) :
    twinAmplitude (I.raised s) x = (I.C s x * I.ξ x) * I.alg (I.base x ^ (s + 1)) := by
  rw [I.lam'_eq, C, I.lam_eq, I.lam_eq, I.β_split x]
  have ξne : I.ξ (I.o' s x) ≠ 0 := fun h => by
    have := I.ξ_pow_h (I.o' s x)
    rw [h, zero_pow (I.h_pos).ne'] at this
    exact zero_ne_one this
  have βne := I.alg_ne_zero (pow_ne_zero (s + 1) (I.β_pos (I.o' s x)).ne')
  simp only [← eq_ratCast (algebraMap ℚ I.P.field.K), alg, map_mul, map_pow, mul_pow]
  field_simp
  ring

/-- Colours in the same raised class have equal scales. -/
theorem c_eq_of {x x' : Fin q} (h : twinClassIndex (I.raised s) x = twinClassIndex (I.raised s) x') :
    I.C s x = I.C s x' := by
  have hM : twinClassOf I.M x = twinClassOf I.M x' :=
    classOf_eq_of_index _ ((I.index_raised_iff s x x').mp h)
  have ho : I.o' s x = I.o' s x' := by
    unfold o'
    rw [classOf_eq_of_index _ h]
  unfold C
  rw [I.unit_eq_of hM, ho]

end Input

/-! ### The lift of the raised edge -/

/-- A sum over a subtype is the sum of the indicator-weighted values. -/
theorem sum_subtype_ite {β : Type} [AddCommMonoid β] (pred : Fin q → Prop) [DecidablePred pred]
    (g : Fin q → β) : ∑ x : {i // pred i}, g x.val = ∑ x, if pred x then g x else 0 := by
  rw [← Finset.sum_filter]
  exact (Finset.sum_subtype (Finset.univ.filter pred) (fun x => by simp) g).symm

namespace Input

variable (I : Input q) (s : ℕ)

/-- The class of the original edge under a class of the raised edge. -/
def cP (c : Fin (Fintype.card (TwinClass (I.raised s)))) : I.Cl :=
  twinClassIndex I.M (memOf (I.raised s) c)

/-- A colour lies in the raised twin class `c` exactly when it lies in the original twin class
    `I.cP s c`. -/
theorem fibre_iff (c : Fin (Fintype.card (TwinClass (I.raised s)))) (x : Fin q) :
    twinClassIndex (I.raised s) x = c ↔ twinClassIndex I.M x = I.cP s c := by
  conv_lhs => rw [← memOf_index (I.raised s) c]
  exact I.index_raised_iff s x _

/-- The raised level moment coefficients are the original coefficients. -/
theorem coef_raised (c : Fin (Fintype.card (TwinClass (I.raised s)))) (d : ℕ) (a : Fin I.n) :
    levelMomentCoefficient (Fibre := TwinFiber (I.raised s))
        (fun _ x => I.levIdx x.val) (fun _ x => I.ξ x.val) c d a =
      I.coefK (I.cP s c) d a := by
  unfold coefK levelMomentCoefficient
  change ∑ x : {i // twinClassIndex (I.raised s) i = c}, _ =
    ∑ x : {i // twinClassIndex I.M i = I.cP s c}, _
  rw [sum_subtype_ite (fun i => twinClassIndex (I.raised s) i = c)
      (fun x => if I.levIdx x = a then I.ξ x ^ d else 0),
    sum_subtype_ite (fun i => twinClassIndex I.M i = I.cP s c)
      (fun x => if I.levIdx x = a then I.ξ x ^ d else 0)]
  apply Finset.sum_congr rfl
  intro x _
  simp only [I.fibre_iff s c x]

/-- The record of the lift of the raised edge, with the same levels,
profile and multiplicities and the base `b^{s+1}`. -/
def data' : CanonicalAmplitudeLiftData (I.P' s) I.n I.h :=
  m1Lift (I.P' s) I.h_pos (fun _ x => I.levIdx x.val) (fun a => I.alg (I.b a ^ (s + 1))) I.ν
    (fun _ x => I.ξ x.val) (fun _ x => I.ξ_pow_h x.val)
    (fun c => I.C s (memOf (I.raised s) c)) (fun c r => I.ω (I.cP s c) r) I.p
    (by
      intro c x
      change twinAmplitude (I.raised s) x.val = _
      rw [I.lam'_split, I.c_eq_of s (x.2.trans (memOf_index _ c).symm), I.b_levIdx])
    (fun c r a => (I.coef_raised s c r.val a).trans (I.coefK_eq _ r a)) I.admissible

end Input

/-! ### A regular power -/

namespace Input

variable (I : Input q)

/-- The embedding of a rational is its complex value. -/
theorem ι_alg (z : ℚ) : I.ι (I.alg z) = (z : ℂ) := eq_ratCast (I.ι.comp (algebraMap ℚ _)) z

/-- The square of `b a` is the level value over the reference level. -/
theorem b_sq (a : Fin I.n) : I.b a ^ 2 = I.value a / I.L I.ostar := by
  unfold b base
  rw [div_pow, I.β_sq, I.β_sq, I.atLevel_L, I.L_row, I.o_eq_of_class (I.atLevel_class _)]
  have h1 := (I.L_pos (I.o I.ostar)).ne'
  have h2 := (I.L_pos I.ostar).ne'
  field_simp

/-- Every base value is positive. -/
theorem b_pos (a : Fin I.n) : 0 < I.b a := I.base_pos _

/-- The level ratios `b` are distinct. -/
theorem b_injective : Function.Injective I.b := by
  intro a a' h
  apply I.value_injective
  have h2 := congrArg (· ^ 2) h
  simp only [b_sq] at h2
  have hL := (I.L_pos I.ostar).ne'
  field_simp at h2
  exact h2

/-- For all large enough `m`, every nonzero profile row gives a nonzero power sum of the level
    ratios. -/
theorem exists_regular_power : ∃ N : ℕ, ∀ m ≥ N, ∀ r : Fin I.h, I.p r ≠ 0 →
    ∑ a, I.ι (I.p r a) * (((I.b a : ℚ) : ℝ) : ℂ) ^ m ≠ 0 := by
  have all : ∀ᶠ m in Filter.atTop, ∀ r : Fin I.h, I.p r ≠ 0 →
      ∑ a, I.ι (I.p r a) * (((I.b a : ℚ) : ℝ) : ℂ) ^ m ≠ 0 := by
    rw [Filter.eventually_all]
    intro r
    by_cases hr : I.p r = 0
    · exact Filter.Eventually.of_forall fun _ h => absurd hr h
    · have ne : (fun a => I.ι (I.p r a)) ≠ 0 := by
        intro h0
        apply hr
        funext a
        have := congrFun h0 a
        simp only [Pi.zero_apply] at this ⊢
        exact (map_eq_zero_iff _ I.ι.injective).mp this
      exact (eventually_powerSum_ne_zero (fun a => ((I.b a : ℚ) : ℝ))
        (fun a => by exact_mod_cast I.b_pos a)
        (fun a a' h => I.b_injective (by simp only at h; exact_mod_cast h))
        _ ne).mono fun _ h _ => h
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp all
  exact ⟨N, hN⟩

/-- The chosen exponent: the base `b^{s+1}` is regular. -/
def s0 : ℕ := Classical.choose I.exists_regular_power

/-- The degree zero coefficients of each class have nonzero sum. -/
theorem coefK_zero_sum (c : I.Cl) : ∑ a, I.coefK c 0 a ≠ 0 := by
  have hcount : ∑ a, I.coefK c 0 a =
      ((Finset.univ.filter (fun x => twinClassIndex I.M x = c)).card : I.P.field.K) := by
    unfold coefK levelMomentCoefficient
    simp only [pow_zero]
    rw [Finset.sum_comm]
    change ∑ x : {i // twinClassIndex I.M i = c}, ∑ a, (if I.levIdx x.val = a then (1 : I.P.field.K)
      else 0) = _
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, mul_one]
    rw [Fintype.card_subtype]
  rw [hcount]
  intro h
  have := congrArg I.ι h
  rw [map_natCast, map_zero, Nat.cast_eq_zero] at this
  exact (Finset.card_pos.mpr ⟨I.mem c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, I.mem_index c⟩⟩).ne'
    this

/-- The reverse data at the chosen exponent has a regular base. -/
theorem regular : (I.data' I.s0).RegularBase (I.P' I.s0) (I.data' I.s0).base := by
  intro d ⟨a0, ha0⟩
  change ∑ a, I.p ⟨d % I.h, _⟩ a * I.alg (I.b a ^ (I.s0 + 1)) ^ d ≠ 0
  set r : Fin I.h := ⟨d % I.h, Nat.mod_lt _ I.h_pos⟩
  have active : I.p r ≠ 0 := fun h => ha0 (congrFun h a0)
  rcases Nat.eq_zero_or_pos d with rfl | dpos
  · simp only [pow_zero, mul_one]
    have act : I.Active r.val := by
      by_contra h
      apply active
      funext a
      simp [p, h]
    have hp : ∀ a, I.p r a = I.coefK (I.ref r.val act).1 r.val a := fun a => by simp [p, act]
    simp only [hp]
    have : r.val = 0 := by simp [r]
    have key := I.coefK_zero_sum (I.ref r.val act).1
    rw [← this] at key
    exact key
  · intro h
    have spec := (Classical.choose_spec I.exists_regular_power) ((I.s0 + 1) * d)
      (le_trans (Nat.le_succ _) (Nat.le_mul_of_pos_right _ dpos)) r active
    apply spec
    have := congrArg I.ι h
    rw [map_sum, map_zero] at this
    rw [← this]
    apply Finset.sum_congr rfl
    intro a _
    rw [map_mul, map_pow, ι_alg, pow_mul]
    push_cast
    rfl

end Input

/-! ### The raised lift and the relabelling -/

namespace Input

variable (I : Input q) (s : ℕ)

/-- The lift table times the base factors is the original table. -/
theorem lift_table (i j : Fin I.N) :
    I.lift.interaction.table i j * (I.alg (I.base (I.E i)) * I.alg (I.base (I.E j))) =
      I.M.table (I.E i) (I.E j) := by
  have h := m1CopyEntry I.P I.data (momentExpansionFinEquiv i) (momentExpansionFinEquiv j)
  erw [Equiv.symm_apply_apply, Equiv.symm_apply_apply] at h
  have hb : ∀ z : MomentExpansionColor (MultiplicityFibre I.data.level I.data.multiplicity),
      I.data.base (I.data.level z.1 z.2.1) = I.alg (I.base z.2.1.val) := by
    intro z
    change ((I.b (I.levIdx z.2.1.val) : ℚ) : I.P.field.K) = _
    rw [I.b_levIdx, alg, eq_ratCast]
  rw [hb, hb] at h
  exact h.symm

/-- The moduli of the lift entries. -/
def liftModuli (p : Fin I.N × Fin I.N) : ℚ :=
  I.ρ (I.E p.1) (I.E p.2) / (I.base (I.E p.1) * I.base (I.E p.2))

/-- The lift entries as a function of positions. -/
def liftEntries (p : Fin I.N × Fin I.N) : I.P.field.K := I.lift.interaction.table p.1 p.2

/-- The lift entries have the lift moduli as absolute values. -/
theorem liftEntries_norm (p : Fin I.N × Fin I.N) :
    ‖I.ι (I.liftEntries p)‖ = (I.liftModuli p : ℝ) := by
  have h := congrFun (congrFun I.lift_entry p.1) p.2
  change I.ι (I.liftEntries p) = _ at h
  rw [h]
  simp only [copyTable, w, norm_mul, norm_inv, norm_A, liftModuli]
  have nb : ∀ z, ‖((I.base z : ℚ) : ℂ)‖ = (I.base z : ℝ) := fun z => by
    have : ((I.base z : ℚ) : ℂ) = (((I.base z : ℚ) : ℝ) : ℂ) := by push_cast; rfl
    rw [this, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by exact_mod_cast I.base_pos z)]
  rw [nb, nb]
  push_cast
  field_simp

/-- The lift moduli are positive. -/
theorem liftModuli_pos (p : Fin I.N × Fin I.N) : 0 < I.liftModuli p :=
  div_pos (I.ρ_pos _ _) (mul_pos (I.base_pos _) (I.base_pos _))

/-- The lift with its positive parts raised. -/
def raisedLift : SymmetricInteraction I.P.field.K I.N where
  table i j := scaledEntries I.liftEntries I.liftModuli s (i, j)
  symmetric i j := by
    change I.liftEntries (i, j) * algebraMap ℚ _ (I.liftModuli (i, j) ^ s) =
      I.liftEntries (j, i) * algebraMap ℚ _ (I.liftModuli (j, i) ^ s)
    have h1 : I.liftEntries (i, j) = I.liftEntries (j, i) := I.lift.interaction.symmetric i j
    have h2 : I.liftModuli (i, j) = I.liftModuli (j, i) := by
      simp only [liftModuli]
      rw [I.ρ_symm, mul_comm (I.base (I.E i))]
    rw [h1, h2]

/-- Copies of a colour, whatever the class numbering. -/
def flatten (M' : SymmetricInteraction I.P.field.K q) :
    (Σ c : Fin (Fintype.card (TwinClass M')), Σ x : TwinFiber M' c, Fin (I.ν (I.levIdx x.val))) ≃
      Σ x : Fin q, Fin (I.ν (I.levIdx x)) where
  toFun z := ⟨z.2.1.val, z.2.2⟩
  invFun w := ⟨twinClassIndex M' w.1, ⟨⟨w.1, rfl⟩, w.2⟩⟩
  left_inv := by
    rintro ⟨c, ⟨x, hx⟩, k⟩
    subst hx
    rfl
  right_inv := by
    rintro ⟨x, k⟩
    rfl

/-- The number of copies of the raised lift. -/
abbrev N' : ℕ := Fintype.card (MomentExpansionColor
  (MultiplicityFibre (I.data' s).level (I.data' s).multiplicity))

/-- The relabelling of the copies. -/
def relabel : Fin I.N ≃ Fin (I.N' s) :=
  (momentExpansionFinEquiv.trans ((I.flatten I.M).trans (I.flatten (I.raised s)).symm)).trans
    momentExpansionFinEquiv.symm

/-- Relabelling reads the expansion colour. -/
theorem relabel_E (i : Fin I.N) :
    (momentExpansionFinEquiv (I.relabel s i)).2.1.val = I.E i := by
  unfold relabel
  erw [Equiv.trans_apply, Equiv.apply_symm_apply]
  rfl

/-- The powered lift table times the powered base factors is the original table. -/
theorem lift'_table (i j : Fin (I.N' s)) :
    ((I.data' s).presentation (I.P' s)).interaction.table i j *
        (I.alg (I.base (momentExpansionFinEquiv i).2.1.val ^ (s + 1)) *
          I.alg (I.base (momentExpansionFinEquiv j).2.1.val ^ (s + 1))) =
      (I.raised s).table (momentExpansionFinEquiv i).2.1.val (momentExpansionFinEquiv j).2.1.val := by
  have h := m1CopyEntry (I.P' s) (I.data' s) (momentExpansionFinEquiv i) (momentExpansionFinEquiv j)
  erw [Equiv.symm_apply_apply, Equiv.symm_apply_apply] at h
  have hb : ∀ z : MomentExpansionColor
      (MultiplicityFibre (I.data' s).level (I.data' s).multiplicity),
      (I.data' s).base ((I.data' s).level z.1 z.2.1) = I.alg (I.base z.2.1.val ^ (s + 1)) := by
    intro z
    change I.alg (I.b (I.levIdx z.2.1.val) ^ (s + 1)) = _
    rw [I.b_levIdx]
  rw [hb, hb] at h
  exact h.symm

/-- The raised lift is the relabelled lift presentation. -/
theorem raisedLift_relabel (i j : Fin I.N) :
    (I.raisedLift s).table i j =
      ((I.data' s).presentation (I.P' s)).interaction.table (I.relabel s i) (I.relabel s j) := by
  have h' := I.lift'_table s (I.relabel s i) (I.relabel s j)
  rw [I.relabel_E, I.relabel_E] at h'
  have h := I.lift_table i j
  have bne : ∀ z (k : ℕ), I.alg (I.base z ^ k) ≠ 0 := fun z k =>
    I.alg_ne_zero (pow_ne_zero _ (I.base_pos z).ne')
  have bne1 : ∀ z, I.alg (I.base z) ≠ 0 := fun z => by simpa using bne z 1
  rw [← eq_div_iff (mul_ne_zero (bne _ _) (bne _ _))] at h'
  rw [h']
  change I.liftEntries (i, j) * I.alg (I.liftModuli (i, j) ^ s) = _
  rw [← eq_div_iff (mul_ne_zero (bne1 _) (bne1 _))] at h
  rw [show I.liftEntries (i, j) = _ from h]
  simp only [liftModuli, raised_apply]
  simp only [alg, map_div₀, map_mul, map_pow, div_pow, mul_pow]
  field_simp
  ring

/-! ### The chain -/

/-- Lemma 20.5: hardness of the ordinary lift gives hardness of the edge. -/
theorem hard_of_lift (hard : IsTuringHard I.lift) : IsTuringHard I.P := by
  let s := I.s0
  -- the lift to its raised copy
  have step1 : IsTuringHard ({ I.lift with interaction := I.raisedLift s } : Presentation I.N) :=
    (specialization_transfers { I.lift with interaction := I.raisedLift s } I.lift.interaction
      (specialization_unscaled I.liftEntries_norm I.liftModuli_pos s)).2 hard
  -- relabelling to the lift of the raised edge
  have same : SymPlGH.GHStatement.value ({ I.lift with interaction := I.raisedLift s } :
      Presentation I.N) = SymPlGH.GHStatement.value ((I.data' s).presentation (I.P' s)) := by
    funext input
    exact value_eq_of_matrix_relabel { I.lift with interaction := I.raisedLift s }
      ((I.data' s).presentation (I.P' s)).interaction (I.relabel s) (I.raisedLift_relabel s) input
  have step2 : IsTuringHard ((I.data' s).presentation (I.P' s)) :=
    isTuringHard_of_value_eq I.P.field _ (I.raisedLift s) same.symm step1
  -- the regularized query at the true base
  have step3 := (I.data' s).regularized_hardness_transfer (I.P' s) (I.data' s).base I.regular step2
  have same' : SymPlGH.GHStatement.value (I.P' s) =
      SymPlGH.GHStatement.value ((I.data' s).regularizedPresentation (I.P' s) (I.data' s).base) := by
    funext input
    exact value_eq_amplitudeWithLevelPresentation (I.P' s) (I.data' s).level (I.data' s).torsion
      (I.data' s).base (I.data' s).amplitude_factor input
  have step4 : IsTuringHard (I.P' s) :=
    isTuringHard_of_value_eq I.P.field (I.raised s) _ same' step3
  exact (specialization_transfers I.P (I.raised s) (I.raised_special s)).2 step4

end Input

end SymPlGH.Structure.OrdinaryLift

namespace SymPlGH.Assembly

/-- Lemma 20.5 in ordinary mode, proved. -/
theorem ordinaryLiftReverse : OrdinaryLiftReverse := fun I hard => I.hard_of_lift hard

/-- Lemma 20.5: the lift reduction from the sorted lift alone. -/
theorem liftReduction_of_sorted (sorted : SortedLiftReduction) : LiftReduction :=
  liftReduction_of ordinaryLiftReverse sorted

end SymPlGH.Assembly

end
