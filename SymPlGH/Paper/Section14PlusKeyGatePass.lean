module

public import SymPlGH.Paper.Section14PlusKeyGateGrid

/-! # Stacking complete families of letter crossings -/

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


variable {ι : Type} {lo : ι → Fin n} {U V : List (Fin n)}
  {F G J : ι → ℕ → Option (GateValue C)}

/-- The crossing through a list is built out of the indicated one-letter gates. -/
inductive Passes (lo : ι → Fin n) (U : List (Fin n)) (F : ι → ℕ → Option (GateValue C)) :
    List ι → (ℕ → ℕ) → GateValue C → Prop where
  | nil (ns : ℕ → ℕ) : Passes lo U F [] ns (ids C U)
  | cons {x : ι} {xs : List ι} {ns : ℕ → ℕ} {f g : GateValue C}
      (hf : F x (ns 0) = some f) (hm : f.Moves [lo x] U U)
      (hg : Passes lo U F xs (fun i => ns (i+1)) g) :
      Passes lo U F (x :: xs) ns (rightSteps f g [lo x] (xs.map lo))

variable {xs : List ι} {ns : ℕ → ℕ} {f g : GateValue C}

theorem Passes.moves (h : Passes lo U F xs ns f) : f.Moves (xs.map lo) U U := by
  induction h with
  | nil => exact ⟨(List.append_nil _).symm,rfl⟩
  | cons _ hm _ ih => exact hm.rightSteps ih

theorem Passes.stack (hf : Passes lo U F xs ns f) (hg : Passes lo V G xs ns g)
    (φ : ∀ x j a b, F x j = some a → G x j = some b → J x j = some (stackSteps a b U V)) :
    Passes lo (U ++ V) J xs ns (stackSteps f g U V) := by
  induction hf generalizing g with
  | nil ns =>
    cases hg
    rw [stackSteps, ids_tensor_ids, show ids C (U ++ V) ≫ₗ ids C (U ++ V) = ids C (U ++ V)
      from ids_comp (ids C _)]
    exact .nil _
  | cons h₁ m₁ t₁ ih =>
    cases hg with
    | cons h₂ m₂ t₂ =>
      rw [stackSteps_rightSteps m₁ t₁.moves m₂ t₂.moves]
      exact .cons (φ _ _ _ _ h₁ h₂) (m₁.stackSteps m₂) (ih t₂)

theorem Passes.of_split (lo : ι → Fin n) (U : List (Fin n)) (Old : ι → Prop)
    (word : List ι → (ℕ → ℕ) → Option (GateValue C))
    (h₀ : ∀ ns {f}, word [] ns = some f → f = ids C U)
    (h₁ : ∀ x xs ns, (∀ a ∈ x :: xs, Old a) → ∀ {χ}, word (x :: xs) ns = some χ →
      ∃ f g, word [x] (fun _ => ns 0) = some f ∧ word xs (fun i => ns (i+1)) = some g ∧
        f.Moves [lo x] U U ∧ χ = rightSteps f g [lo x] (xs.map lo))
    (hold : ∀ a ∈ xs, Old a) (h : word xs ns = some f) :
    Passes lo U (fun x j => word [x] (fun _ => j)) xs ns f := by
  induction xs generalizing ns f with
  | nil => rw [h₀ ns h]; exact .nil _
  | cons x xs ih =>
    obtain ⟨a,b,ha,hb,hm,hg⟩ := h₁ x xs ns hold h
    rw [hg]
    exact .cons ha hm (ih (fun e he => hold e (List.mem_cons_of_mem _ he)) hb)


end GateValue
end SymPlGH.Paper.StepsDiscs
