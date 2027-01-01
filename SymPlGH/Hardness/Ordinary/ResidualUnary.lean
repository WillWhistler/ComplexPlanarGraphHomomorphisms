module

public import SymPlGH.Hardness.Ordinary.ResidualLift
public import SymPlGH.Structure.Rectangular.OrdinaryUnaryTest
public import SymPlGH.Problem.NumberFieldRoots

/-!
# The unary test on approximable tensors Lemma 31.1 and Section 36

Lemma 31.1, used in Lemma 36.3 through the lift of a residual
diagonal.

An approximable even unary is a limit of scaled actual unaries, whose
nonzero entries have torsion ratios in the number field of the presentation
(the ordinary unary test). The ratios of two entries of the approximants lie
in the finite set of roots of unity of that field, so a limit ratio is one of
them; if it is a positive real number it is one (`ApproxEven.unary_eq`). The
diagonal of an approximable binary is an approximable unary (identification
of the two marks), so its positive entries are equal (`ApproxEven.diag_eq`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Hardness.Ordinary

open SymPlGH.Assembly SymPlGH.FiniteType PlanarCounting.Statement SymPlGH.GHStatement SymPlGH
  Filter Topology
open scoped BigOperators ComplexConjugate

variable {q : ℕ} {P : Presentation q} {L : OrdLift P}

/-- **(Lemma 31.1) for approximable unaries**: two positive entries are equal. -/
theorem ApproxEven.unary_eq (nh : ¬ IsTuringHard P) {T : (Fin 1 → Fin L.order) → ℂ}
    (hT : T ∈ ApproxEven P L 1) {a b : Fin 1 → Fin L.order} {ra rb : ℝ} (ha : T a = ra)
    (hb : T b = rb) (hra : 0 < ra) (hrb : 0 < rb) : ra = rb := by
  have := SymPlGH.FiniteType.ExactFieldPresentation.numberField P.field
  rw [approxEven_eq_closure] at hT
  obtain ⟨S, hS, lim⟩ := mem_closure_iff_seq_limit.mp hT
  choose c A hA hSA using hS
  have limA := tendsto_pi_nhds.mp lim a
  have limB := tendsto_pi_nhds.mp lim b
  rw [ha] at limA
  rw [hb] at limB
  -- eventually both entries are nonzero
  have evA : ∀ᶠ j in atTop, S j a ≠ 0 :=
    limA.eventually (isOpen_ne.mem_nhds (show (ra : ℂ) ≠ 0 by exact_mod_cast hra.ne'))
  have evB : ∀ᶠ j in atTop, S j b ≠ 0 :=
    limB.eventually (isOpen_ne.mem_nhds (show (rb : ℂ) ≠ 0 by exact_mod_cast hrb.ne'))
  -- the finite set of roots of unity, embedded
  set Z : Set ℂ := P.field.complexEmbedding '' {z : P.field.K | ∃ k : ℕ, 0 < k ∧ z ^ k = 1}
  have hZ : Z.Finite := (SymPlGH.Problem.finite_roots_of_unity_in_number_field P.field.K).image _
  have inZ : ∀ᶠ j in atTop, S j a / S j b ∈ Z := by
    filter_upwards [evA, evB] with j hja hjb
    obtain ⟨f, hf, c', hc', hfA⟩ := hA j
    have hSa : S j a = c j * A j a := by rw [hSA j]
    have hSb : S j b = c j * A j b := by rw [hSA j]
    let rep : Fin L.order → Fin q := classRep P L
    have hrep : ∀ x : Fin 1 → Fin L.order, (fun i => L.rowClass (rep (x i))) = x := fun x => by
      funext i; exact classRep_spec P L _
    have ea := hfA (fun i => rep (a i))
    have eb := hfA (fun i => rep (b i))
    rw [hrep] at ea eb
    have hAa : A j a ≠ 0 := fun h => hja (by rw [hSa, h, mul_zero])
    have hAb : A j b ≠ 0 := fun h => hjb (by rw [hSb, h, mul_zero])
    have hfa : f (fun i => rep (a i)) ≠ 0 := fun h => by
      rw [h, map_zero] at ea; exact (mul_ne_zero hc' hAa) ea.symm
    have hfb : f (fun i => rep (b i)) ≠ 0 := fun h => by
      rw [h, map_zero] at eb; exact (mul_ne_zero hc' hAb) eb.symm
    have htor := Structure.Rectangular.ordinary_unaryTest P L nh f hf _ _ hfa hfb
    obtain ⟨k, hk, hzk⟩ := isOfFinOrder_iff_pow_eq_one.mp htor
    refine ⟨_, ⟨k, hk, hzk⟩, ?_⟩
    have hcj : c j ≠ 0 := fun h => hja (by rw [hSa, h, zero_mul])
    rw [map_div₀, ea, eb, hSa, hSb]
    field_simp
  have limQ : Tendsto (fun j => S j a / S j b) atTop (𝓝 ((ra : ℂ) / rb)) :=
    limA.div limB (by exact_mod_cast hrb.ne')
  have mem_z : ((ra : ℂ) / rb) ∈ Z := hZ.isClosed.mem_of_tendsto limQ inZ
  obtain ⟨z, ⟨k, hk, hzk⟩, hz⟩ := mem_z
  have hpow : ((ra : ℂ) / rb) ^ k = 1 := by rw [← hz, ← map_pow, hzk, map_one]
  have hreal : ((ra / rb : ℝ) : ℂ) ^ k = 1 := by push_cast; exact hpow
  have hpos : 0 < ra / rb := div_pos hra hrb
  have h1 : (ra / rb) ^ k = 1 := by exact_mod_cast hreal
  have h2 : ra / rb = 1 := (pow_eq_one_iff_of_nonneg hpos.le hk.ne').mp h1
  field_simp at h2
  linarith

/-- **(Lemma 31.1) for approximable binaries**: positive diagonal entries are
equal. -/
theorem ApproxEven.diag_eq (nh : ¬ IsTuringHard P) {B : (Fin 2 → Fin L.order) → ℂ}
    (hB : B ∈ ApproxEven P L 2) {u v : Fin L.order} {ru rv : ℝ} (hu : B ![u, u] = ru)
    (hv : B ![v, v] = rv) (hru : 0 < ru) (hrv : 0 < rv) : ru = rv := by
  have hM := ApproxEven.merge (a := 0) (b := 1) hB
  have e : ∀ w : Fin L.order, (fun x : Fin (0 + 1) → Fin L.order => B (copyGatherPins (b := 1) x))
      (fun _ => w) = B ![w, w] := fun w => by
    show B (copyGatherPins (b := 1) (fun _ : Fin (0 + 1) => w)) = B ![w, w]
    congr 1; funext i; fin_cases i <;> rfl
  exact ApproxEven.unary_eq nh hM ((e u).trans hu) ((e v).trans hv) hru hrv

end SymPlGH.Hardness.Ordinary
