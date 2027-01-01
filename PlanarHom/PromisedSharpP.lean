/-
Extracted from `planar-homomorphisms-lean/PlanarHom/PromisedSharpPHardness.lean`,
commit `9428e8f8abc4ce6ee4d6e3b484675afdd2330df8` (Apache 2.0).
See `licenses/PlanarHom-Apache-2.0.txt`.
-/

module

public import PlanarHom.NondeterministicSharpP

@[expose] public section

noncomputable section
namespace PlanarHom.Complexity

/-- The total raw-bit natural counting problem, with the source's exact codec. -/
def countingProblem (f : Bits → ℕ) : PromiseProblem :=
  ⟨fun _ => True, fun x => BitEncoding.nat.encode (f x)⟩

/-- Promise hardness for independently defined accepting-path counts. A single
machine must work against every extension and make only promised queries. -/
def PromisedSharpPHard (P : PromiseProblem) : Prop :=
  ∀ f : Bits → ℕ, SharpP f →
    Nonempty (PromisePolyTimeTuringReduction (countingProblem f) P)

/-- The certificate-source version, with the same promised oracle model. -/
def PromisedCertificateSharpPHard (P : PromiseProblem) : Prop :=
  ∀ f : Bits → ℕ, CertificateSharpP f →
    Nonempty (PromisePolyTimeTuringReduction (countingProblem f) P)

/-- One concrete machine works for every oracle extension, and its transcript
records valid queries and pays for their answers. -/
theorem PromisedSharpPHard.uniform_machine {P : PromiseProblem} (h : PromisedSharpPHard P)
    (f : Bits → ℕ) (hf : SharpP f) :
    ∃ (m : OracleTM2) (p : Polynomial ℕ),
      ∀ oracle : Bits → Bits, (∀ q, P.valid q → oracle q = P.value q) →
      ∀ x, ∃ steps cost qs,
        m.Run oracle (m.initial x) (m.final (BitEncoding.nat.encode (f x))) steps cost qs ∧
        cost ≤ p.eval x.length ∧ qs.length ≤ p.eval x.length ∧
        ∀ q a, (q, a) ∈ qs → P.valid q ∧ q.length + a.length ≤ p.eval x.length := by
  obtain ⟨r⟩ := h f hf
  refine ⟨r.machine, r.time, fun oracle ho x => ?_⟩
  obtain ⟨steps, cost, qs, hr, hcost, hvalid⟩ := r.computes oracle ho x trivial
  exact ⟨steps, cost, qs, hr, hcost, hr.query_count_le.trans hcost,
    fun q a hqa => ⟨hvalid q a hqa, (hr.query_answer_length_le hqa).trans hcost⟩⟩

/-- Any total oracle agreeing with a promised-hard problem on valid inputs
inherits hardness of the same independently defined #P source class. -/
theorem PromisedSharpPHard.extension {P : PromiseProblem} (h : PromisedSharpPHard P)
    (oracle : Bits → Bits) (ho : ∀ q, P.valid q → oracle q = P.value q) :
    SharpPHard oracle := by
  intro f hf
  obtain ⟨r⟩ := h f hf
  refine ⟨{ machine := r.machine, time := r.time, computes := ?_ }⟩
  intro x
  obtain ⟨steps, cost, qs, hr, hcost, _⟩ := r.computes oracle ho x trivial
  exact ⟨steps, cost, qs, hr, hcost⟩

/-- A total binary oracle as a promise with every word valid. -/
def totalOracleProblem (oracle : Bits → Bits) : PromiseProblem :=
  ⟨fun _ => True, oracle⟩

/-- For total promises, promised hardness is ordinary oracle hardness. -/
theorem promisedSharpPHard_total_iff (oracle : Bits → Bits) :
    PromisedSharpPHard (totalOracleProblem oracle) ↔ SharpPHard oracle := by
  constructor
  · intro h
    exact h.extension oracle (fun _ _ => rfl)
  · intro h f hf
    obtain ⟨r⟩ := h f hf
    refine ⟨{ machine := r.machine, time := r.time, computes := ?_ }⟩
    intro oracle' ho x _
    have he : oracle' = oracle := funext (fun q => ho q trivial)
    subst oracle'
    obtain ⟨steps, cost, qs, hr, hcost⟩ := r.computes x
    exact ⟨steps, cost, qs, hr, hcost, fun _ _ _ => trivial⟩

end PlanarHom.Complexity
