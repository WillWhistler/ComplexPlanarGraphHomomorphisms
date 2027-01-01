module

public import SymPlGH.Hardness.Sorted.PumpOneRead
public import SymPlGH.FiniteType.ReturnSorted

/-!
# The fixed pump in the polynomial closure of the actual tables

See Lemma 28.4: the limit `Π = lim_j Φ^j` can be applied to a
native return while preserving both properties, since it belongs to the
Zariski closure by ordinary convergence; and Lemma 29.9: the union is a
Zariski-closed cone, its preimage under compression at the fixed
block is closed, and it contains every actual tensor at the neutral two-row
boundary, so by conic membership it contains `R`.

The set of actual tables at the neutral two-row boundary, read on the row
classes, is `actualSet`: the class-level readings of members of
`sortedExactTables (Matrix.of B) h` (connected, two distinct row
terminals of degree exactly `h`), up to a complex scalar.

For the actual pump `t` with class-level reading `c₀ Y` and `l ≥ 1`:
* the parallel power `t^{∘l}` is a plane row tensor whose terminals have
  degree `l h` (`rowTensors_pow`); it is not used as a member of the set;
* every `Φ^j(Y^{∘l})`, `j ≥ 1`, is the class-level reading of an
  iterated annulus of `t^{∘l}`, a plane row tensor whose two new
  terminals have degree `h` (`mem_ann`, `ann_read`), and by the
  connection step of Lemma 7.9 (`sortedConnect`) a complex multiple
  of a member of `sortedExactTables (Matrix.of B) h`
  (`phiIter_mem_actualSet`);
* hence `Π(Y^{∘l})` lies in the polynomial closure of `actualSet`
  (`piMat_mem_closure_actualSet`).

`Φ` only depends on the core up to unimodular row and column gauges
(`phi_gauge`), so it may be taken at the core of the lift or at any
gauge-equivalent Hadamard core.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Hardness.Sorted.PumpOne

open PlanarHom SymPlGH SymPlGH.FiniteType SymPlGH.Assembly
open scoped BigOperators Classical ComplexConjugate

section Gauge

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- `Φ` is linear. -/
theorem phi_smul [Nonempty ι] (K : Matrix ι ι ℂ) (c : ℂ) (X : Matrix ι ι ℂ) :
    Channel.phi K (c • X) = c • Channel.phi K X := by
  ext r r'
  simp only [Channel.phi_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun s' _ => ?_
  ring

/-- **`Φ` is invariant under unimodular gauges** of the core. -/
theorem phi_gauge [Nonempty ι] (K : Matrix ι ι ℂ) (ρ σ : ι → ℂ) (hρ : ∀ a, conj (ρ a) * ρ a = 1)
    (hσ : ∀ a, conj (σ a) * σ a = 1) :
    Channel.phi (Matrix.of fun a b => ρ a * K a b * σ b) = Channel.phi K := by
  funext X
  ext r r'
  simp only [Channel.phi_apply]
  refine congrArg (HMul.hMul _) ?_
  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun s' _ => ?_
  refine congrArg (· * X s s') ?_
  rw [Channel.annulus_eq, Channel.annulus_eq]
  have hsum : (∑ c, Matrix.of (fun a b => ρ a * K a b * σ b) r c *
      conj (Matrix.of (fun a b => ρ a * K a b * σ b) s c) *
      Matrix.of (fun a b => ρ a * K a b * σ b) s' c *
      conj (Matrix.of (fun a b => ρ a * K a b * σ b) r' c)) =
      (ρ r * conj (ρ s) * ρ s' * conj (ρ r')) *
        ∑ c, K r c * conj (K s c) * K s' c * conj (K r' c) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    simp only [Matrix.of_apply, map_mul]
    have h := hσ c
    calc _ = (ρ r * conj (ρ s) * ρ s' * conj (ρ r')) * (conj (σ c) * σ c) ^ 2 *
          (K r c * conj (K s c) * K s' c * conj (K r' c)) := by ring
      _ = _ := by rw [h]; ring
  rw [hsum, map_mul]
  have unit : ∀ a, Complex.normSq (ρ a) = 1 := fun a => by
    have := hρ a
    rw [mul_comm, Complex.mul_conj] at this
    exact_mod_cast this
  simp only [map_mul, Complex.normSq_conj, unit, one_mul]

end Gauge

variable {l r : ℕ} {K : Type} [Field K] (ι : K →+* ℂ) {B : Fin l → Fin r → K}
  (P : PeriodicLift fun x y => ι (B x y))

/-- **The actual tables at the neutral two-row boundary**, read on the
row classes up to a complex scalar. -/
def actualSet : Set (Fin P.order × Fin P.order → ℂ) :=
  {G | ∃ t ∈ sortedExactTables (Matrix.of B) P.period, ∃ c : ℂ,
    ∀ x y, G (P.rowClass x, P.rowClass y) = c * ι (t x y)}

/-- The iterated annuli of the parallel power of an actual table read as
the iterates of `Φ`. -/
theorem exists_iterate_reading {t : Matrix (Fin l) (Fin l) K}
    (ht : t ∈ sortedExactTables (Matrix.of B) P.period) {c₀ : ℂ} (hc₀ : c₀ ≠ 0)
    (Y : Matrix (Fin P.order) (Fin P.order) ℂ)
    (hY : ∀ x y, ι (t x y) = c₀ * Y (P.rowClass x) (P.rowClass y))
    (H : Matrix (Fin P.order) (Fin P.order) ℂ) (hH : Channel.phi H = Channel.phi P.core)
    (n : ℕ) (j : ℕ) :
    ∃ f ∈ rowTensors (Matrix.of B) 2, ∃ c : ℂ, c ≠ 0 ∧ ∀ x y,
      ι (f ![Sum.inl x, Sum.inl y]) =
        c * (Channel.phi H)^[j] (Matrix.of fun a b => Y a b ^ (n + 1))
          (P.rowClass x) (P.rowClass y) := by
  obtain ⟨m, hm⟩ : ∃ m, P.period = m + 1 := ⟨P.period - 1, by have := P.period_pos; omega⟩
  induction j with
  | zero =>
    obtain ⟨f₀, hf₀, htf⟩ := sorted_exact_mem ht
    refine ⟨fun p => f₀ p ^ (n + 1), rowTensors_pow (Matrix.of B) hf₀ n, c₀ ^ (n + 1),
      pow_ne_zero _ hc₀, fun x y => ?_⟩
    simp only [Function.iterate_zero, id_eq, Matrix.of_apply, map_pow, ← htf, hY, mul_pow]
  | succ j ih =>
    obtain ⟨f, hf, c, hc, hread⟩ := ih
    refine ⟨ann (Matrix.of B) m f, mem_ann (Matrix.of B) m hf, annConst ι P m * c,
      mul_ne_zero (annConst_ne_zero ι P m) hc, fun x y => ?_⟩
    rw [ann_read ι P m hm (c • (Channel.phi H)^[j] (Matrix.of fun a b => Y a b ^ (n + 1)))
      (fun s s' => by rw [hread]; rfl) x y]
    have : Nonempty (Fin P.order) := ⟨⟨0, P.order_pos⟩⟩
    rw [Function.iterate_succ_apply', ← hH, phi_smul, Matrix.smul_apply, smul_eq_mul]
    ring

/-- **Every `Φ^j(Y^{∘l})` is an actual table** at the neutral two-row
boundary: the member of `sortedExactTables` is the connected reset of
the iterated plane annulus of `t^{∘l}`. The closure argument uses it
for `j ≥ 1` only. -/
theorem phiIter_mem_actualSet {t : Matrix (Fin l) (Fin l) K}
    (ht : t ∈ sortedExactTables (Matrix.of B) P.period) {c₀ : ℂ} (hc₀ : c₀ ≠ 0)
    (Y : Matrix (Fin P.order) (Fin P.order) ℂ)
    (hY : ∀ x y, ι (t x y) = c₀ * Y (P.rowClass x) (P.rowClass y))
    (H : Matrix (Fin P.order) (Fin P.order) ℂ) (hH : Channel.phi H = Channel.phi P.core)
    (n : ℕ) (j : ℕ) :
    (fun p : Fin P.order × Fin P.order =>
      (Channel.phi H)^[j] (Matrix.of fun a b => Y a b ^ (n + 1)) p.1 p.2) ∈ actualSet ι P := by
  obtain ⟨f, hf, c, hc, hread⟩ := exists_iterate_reading ι P ht hc₀ Y hY H hH n j
  have tc : TwinConstant P.rowClass (Matrix.of fun x y => ι (f ![Sum.inl x, Sum.inl y])) := by
    intro x x' y y' hx hy
    simp only [Matrix.of_apply, hread, hx, hy]
  obtain ⟨t', ht', c', hc'⟩ := sortedConnect P f hf tc
  refine ⟨t', ht', c⁻¹ * c', fun x y => ?_⟩
  have e := congrFun (congrFun hc' x) y
  simp only [Matrix.of_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, hread] at e
  simp only
  rw [mul_assoc, ← e, ← mul_assoc, inv_mul_cancel₀ hc, one_mul]

/-- **The fixed pump is in the polynomial closure of the actual tables**:
`Π(Y^{∘l}) ∈ closure(actualSet)` for `l ≥ 1`. -/
theorem piMat_mem_closure_actualSet {t : Matrix (Fin l) (Fin l) K}
    (ht : t ∈ sortedExactTables (Matrix.of B) P.period) {c₀ : ℂ} (hc₀ : c₀ ≠ 0)
    (Y : Matrix (Fin P.order) (Fin P.order) ℂ)
    (hY : ∀ x y, ι (t x y) = c₀ * Y (P.rowClass x) (P.rowClass y))
    (H : Matrix (Fin P.order) (Fin P.order) ℂ) (hK : H.IsHadamard)
    (hH : Channel.phi H = Channel.phi P.core) (n : ℕ) :
    haveI : Nonempty (Fin P.order) := ⟨⟨0, P.order_pos⟩⟩
    (fun p : Fin P.order × Fin P.order =>
      Channel.piMat hK (Matrix.of fun a b => Y a b ^ (n + 1)) p.1 p.2) ∈
        SymPlGH.polynomialClosure (actualSet ι P) :=
  haveI : Nonempty (Fin P.order) := ⟨⟨0, P.order_pos⟩⟩
  Channel.piMat_mem_polynomialClosure hK _ _ fun j _ =>
    SymPlGH.subset_polynomialClosure _ (phiIter_mem_actualSet ι P ht hc₀ Y hY H hH n j)

end SymPlGH.Hardness.Sorted.PumpOne
