module

public import SymPlGH.Paper.Section14PlusKeyGatePass

/-! # Crossings assembled by the partial word evaluator -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.StepsDiscs
open Matrix SymPlGH SymPlGH.Record.Direct SymPlGH.Evaluation.Odd.Record SymPlGH.Paper.Section14Record
open PlanarCounting.Statement (ExactFieldPresentation)
variable {L : ExactFieldPresentation} {R : RecordDatum L}
  {n : ℕ} {H : Type} [Group H] {T : LiftedLetters R n H} {S : CouponSignature n}

namespace GateValue
variable {C : GateData T S}


variable {ι : Type} {lo : ι → Fin n} {Old : ι → Prop} {U V : List (Fin n)}
  {F G J : List ι → (ℕ → ℕ) → Option (GateValue C)}

def WordPass (lo : ι → Fin n) (Old : ι → Prop) (U : List (Fin n))
    (F : List ι → (ℕ → ℕ) → Option (GateValue C)) : Prop :=
  ∀ xs ns, (∀ a ∈ xs, Old a) → ∀ {f}, F xs ns = some f →
    Passes lo U (fun x j => F [x] (fun _ => j)) xs ns f

theorem WordPass.of_split
    (h₀ : ∀ ns {f}, F [] ns = some f → f = ids C U)
    (h₁ : ∀ x xs ns, (∀ a ∈ x :: xs, Old a) → ∀ {χ}, F (x :: xs) ns = some χ →
      ∃ f g, F [x] (fun _ => ns 0) = some f ∧ F xs (fun i => ns (i+1)) = some g ∧
        f.Moves [lo x] U U ∧ χ = rightSteps f g [lo x] (xs.map lo)) :
    WordPass lo Old U F :=
  fun _ _ hold _ h => Passes.of_split lo U Old F h₀ h₁ hold h

theorem WordPass.stack (hf : WordPass lo Old U F) (hg : WordPass lo Old V G)
    (e : ∀ xs ns, J xs ns = (F xs ns).bind fun f => (G xs ns).map fun g => stackSteps f g U V) :
    WordPass lo Old (U ++ V) J := by
  intro xs ns hold j hj
  rw [e,Option.bind_eq_some_iff] at hj
  obtain ⟨f,hf',he⟩ := hj
  obtain ⟨g,hg',rfl⟩ := Option.map_eq_some_iff.mp he
  refine (hf _ _ hold hf').stack (hg _ _ hold hg') ?_
  intro x k a b ha hb
  rw [e,ha,hb]
  rfl

theorem WordPass.stack_rev (hf : WordPass lo Old U F) (hg : WordPass lo Old V G)
    (e : ∀ xs ns, J xs ns = (G xs ns).bind fun g => (F xs ns).map fun f => stackSteps f g U V) :
    WordPass lo Old (U ++ V) J := by
  refine hf.stack hg ?_
  intro xs ns
  rw [e]
  cases G xs ns <;> cases F xs ns <;> rfl

theorem WordPass.twice (hf : WordPass lo Old U F) :
    WordPass lo Old (U ++ U) (fun xs ns => (F xs ns).map fun f => stackSteps f f U U) := by
  refine hf.stack hf ?_
  intro xs ns
  cases F xs ns <;> rfl


end GateValue
end SymPlGH.Paper.StepsDiscs
