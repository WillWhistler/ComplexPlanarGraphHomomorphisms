module

public import SymPlGH.Algorithm.Basic
public import Mathlib.Computability.RE

/-!
# Total unbounded search

`totalSearch` packages `Partrec.rfindOpt` as a `TotalAlgorithm`, given a
computable trial and a successful trial on every input. `selectWitness`
derives a total computable choice function for a computable relation that
has a witness for every input.

Used by the decision procedure, Sections 40 and 45 (all searches whose totality is proved separately).
No list enumeration, success predicate or termination proof is hidden in
the output type.
-/

@[expose] public section

namespace SymPlGH.Algorithm

variable {X Y : Type} [Primcodable X] [Primcodable Y]

/-- Unbounded search with a proof of termination on every input gives a total
algorithm whose value is returned by some trial (Lemma 45.3). -/
theorem totalSearch (trial : X → ℕ → Option Y) (eff : Computable₂ trial)
    (terminates : ∀ x, ∃ n y, y ∈ trial x n) :
    ∃ a : TotalAlgorithm X Y, ∀ x, ∃ n, a.run x ∈ trial x n := by
  have dom (x : X) : (Nat.rfindOpt (trial x)).Dom :=
    Nat.rfindOpt_dom.mpr (terminates x)
  let pick (x : X) := (Nat.rfindOpt (trial x)).get (dom x)
  have hits (x : X) : pick x ∈ Nat.rfindOpt (trial x) := Part.get_mem (dom x)
  exact ⟨⟨pick, (Partrec.rfindOpt eff).of_eq_tot hits⟩,
    fun x => Nat.rfindOpt_spec (hits x)⟩

/-- A computable relation with a witness for every input has a total
computable choice of witnesses (Lemma 45.3). -/
theorem selectWitness {X Y : Type} [Primcodable X] [Primcodable Y]
    (R : X → Y → Prop) (test : ComputablePred fun p : X × Y => R p.1 p.2)
    (complete : ∀ x, ∃ y, R x y) :
    ∃ a : TotalAlgorithm X Y, ∀ x, R x (a.run x) := by
  classical
  let f (x : X) (y : Y) := bif decide (R x y) then some y else none
  have eff : Computable₂ f :=
    (Computable.cond test.decide (Computable.option_some.comp Computable.snd)
      (Computable.const none)).to₂
  have done (x : X) : ∃ n y, y ∈ (Encodable.decode n : Option Y).bind (f x) := by
    obtain ⟨y,h⟩ := complete x
    exact ⟨Encodable.encode y, y, by simp [Encodable.encodek, f, h]⟩
  obtain ⟨a, correct⟩ := totalSearch _ (Computable.bind_decode_iff.mpr eff) done
  refine ⟨a, ?_⟩
  intro x
  obtain ⟨n,h⟩ := correct x
  cases hdec : (Encodable.decode n : Option Y) with
  | none => simp [hdec] at h
  | some y =>
    by_cases hy : R x y
    · have eq : a.run x = y := by simpa [hdec, f, hy, eq_comm] using h
      exact eq.symm ▸ hy
    · simp [hdec, f, hy] at h

end SymPlGH.Algorithm
