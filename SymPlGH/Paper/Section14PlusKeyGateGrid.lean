module

public import SymPlGH.Paper.Section14PlusKeyGateInter

/-!
# Factoring the crossings of stacked colour wires

Crossing the two parts of a word in sequence commutes with stacking two
layers of crossings. The interchange of the two middle squares takes place
on disjoint strands.
-/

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

/-- A crossing of a word `A` taking the colour word `U` to `V`. -/
def Moves (f : GateValue C) (A U V : List (Fin n)) : Prop :=
  f.src = U ++ A ∧ f.tgt = A ++ V

/-- Pass the colours first through `A`, then through `B`. -/
def rightSteps (f g : GateValue C) (A B : List (Fin n)) : GateValue C :=
  f ⊠ₗ ids C B ≫ₗ ids C A ⊠ₗ g

/-- First the inner layer passes the word, then the outer layer. -/
def stackSteps (f g : GateValue C) (U V : List (Fin n)) : GateValue C :=
  ids C U ⊠ₗ g ≫ₗ f ⊠ₗ ids C V

/-- The order of `chiGXW`: loop, branch, dual colour. -/
def branchSteps (f g : GateValue C) (U V V' : List (Fin n)) : GateValue C :=
  (ids C U ⊠ₗ ids C V) ⊠ₗ g ≫ₗ ids C U ⊠ₗ (g ⊠ₗ ids C V') ≫ₗ f ⊠ₗ (ids C V' ⊠ₗ ids C V')

variable {A B U V W U₀ U₁ U₂ V₀ V₁ V₂ : List (Fin n)} {f f' g g' : GateValue C}

theorem Moves.ids (C : GateData T S) (A : List (Fin n)) : (ids C A).Moves A [] [] :=
  ⟨rfl, (List.append_nil A).symm⟩

theorem Moves.rightSteps (hf : f.Moves A U V) (hg : g.Moves B V W) :
    (rightSteps f g A B).Moves (A ++ B) U W := by
  have h : (f ⊠ₗ GateValue.ids C B).tgt = (GateValue.ids C A ⊠ₗ g).src := by simp [hf.2, hg.1]
  exact ⟨by rw [GateValue.rightSteps, src_comp h]; simp [hf.1], by rw [GateValue.rightSteps, tgt_comp h]; simp [hg.2]⟩

theorem Moves.stackSteps (hf : f.Moves A U₀ U₁) (hg : g.Moves A V₀ V₁) :
    (stackSteps f g U₀ V₁).Moves A (U₀ ++ V₀) (U₁ ++ V₁) := by
  have h : (GateValue.ids C U₀ ⊠ₗ g).tgt = (f ⊠ₗ GateValue.ids C V₁).src := by simp [hf.1, hg.2]
  exact ⟨by rw [GateValue.stackSteps, src_comp h]; simp [hg.1], by rw [GateValue.stackSteps, tgt_comp h]; simp [hf.2]⟩


private theorem middleSteps (a b c d b' c' : GateValue C)
    (hab : a.tgt = b.src) (hbc : b.tgt = c.src) (hcd : c.tgt = d.src)
    (hab' : a.tgt = b'.src) (hbc' : b'.tgt = c'.src) (hcd' : c'.tgt = d.src)
    (e : b ≫ₗ c = b' ≫ₗ c') : (a ≫ₗ b) ≫ₗ c ≫ₗ d = (a ≫ₗ b') ≫ₗ c' ≫ₗ d := by
  rw [comp_assoc a b _ hab (by rw [src_comp hcd, hbc]), ← comp_assoc b c d hbc hcd, e,
    comp_assoc b' c' d hbc' hcd', ← comp_assoc a b' _ hab' (by rw [src_comp hcd', hbc'])]

theorem ids_tensor_steps (U : List (Fin n)) (a b : GateValue C) (h : a.tgt = b.src) :
    ids C U ⊠ₗ (a ≫ₗ b) = (ids C U ⊠ₗ a) ≫ₗ (ids C U ⊠ₗ b) := by
  rw [tensor_comp _ _ _ _ rfl h, show ids C U ≫ₗ ids C U = ids C U from ids_comp (ids C U)]

theorem steps_tensor_ids (a b : GateValue C) (V : List (Fin n)) (h : a.tgt = b.src) :
    (a ≫ₗ b) ⊠ₗ ids C V = (a ⊠ₗ ids C V) ≫ₗ (b ⊠ₗ ids C V) := by
  rw [tensor_comp _ _ _ _ h rfl, show ids C V ≫ₗ ids C V = ids C V from ids_comp (ids C V)]

theorem leftStep_first (a b : GateValue C) :
    (a ⊠ₗ ids C b.src) ≫ₗ (ids C a.tgt ⊠ₗ b) = a ⊠ₗ b := by
  rw [tensor_comp _ _ _ _ rfl rfl, comp_ids, ids_comp]

theorem rightStep_first (a b : GateValue C) :
    (ids C a.src ⊠ₗ b) ≫ₗ (a ⊠ₗ ids C b.tgt) = a ⊠ₗ b := by
  rw [tensor_comp _ _ _ _ rfl rfl, ids_comp, comp_ids]

theorem swapSteps (a b : GateValue C) :
    (ids C a.src ⊠ₗ b) ≫ₗ (a ⊠ₗ ids C b.tgt) = (a ⊠ₗ ids C b.src) ≫ₗ (ids C a.tgt ⊠ₗ b) :=
  (rightStep_first a b).trans (leftStep_first a b).symm

theorem rightSteps_ids (C : GateData T S) (A B : List (Fin n)) :
    rightSteps (ids C A) (ids C B) A B = ids C (A ++ B) := by
  rw [rightSteps, ids_tensor_ids]
  exact ids_comp (ids C (A ++ B))

theorem rightSteps_nil_left (hf : f.Moves A U V) :
    rightSteps (ids C U) f [] A = f := by
  rw [rightSteps, ids_tensor_ids, ids_nil_tensor, ← hf.1, ids_comp]

theorem rightSteps_nil_right (hf : f.Moves A U V) :
    rightSteps f (ids C V) A [] = f := by
  rw [rightSteps, ids_tensor_ids, tensor_ids_nil, ← hf.2, comp_ids]

theorem stackSteps_nil_left (hf : f.Moves A U V) :
    stackSteps (ids C A) f [] V = f := by
  rw [stackSteps, ids_tensor_ids, ids_nil_tensor, ← hf.2, comp_ids]

theorem stackSteps_nil_right (hf : f.Moves A U V) :
    stackSteps f (ids C A) U [] = f := by
  rw [stackSteps, ids_tensor_ids, tensor_ids_nil, ← hf.1, ids_comp]

/-- A rectangle of crossings can be read by rows or by columns. -/
theorem stackSteps_rightSteps
    (hf : f.Moves A U₀ U₁) (hf' : f'.Moves B U₁ U₂)
    (hg : g.Moves A V₀ V₁) (hg' : g'.Moves B V₁ V₂) :
    stackSteps (rightSteps f f' A B) (rightSteps g g' A B) U₀ V₂ =
      rightSteps (stackSteps f g U₀ V₁) (stackSteps f' g' U₁ V₂) A B := by
  unfold stackSteps rightSteps
  rw [ids_tensor_steps _ _ _ (by simp [hg.2, hg'.1]),
      steps_tensor_ids _ _ _ (by simp [hf.2, hf'.1]),
      steps_tensor_ids _ _ _ (by simp [hf.1, hg.2]),
      ids_tensor_steps _ _ _ (by simp [hf'.1, hg'.2])]
  simp only [tensor_assoc, ids_tensor_ids]
  apply middleSteps
  · simp [hg.2, hg'.1]
  · simp [hf.1, hg'.2]
  · simp [hf.2, hf'.1]
  · simp [hf.1, hg.2]
  · simp [hf.2, hg'.1]
  · simp [hf'.1, hg'.2]
  · rw [← tensor_assoc (ids C U₀) (ids C A) g', ids_tensor_ids,
        ← tensor_assoc (ids C A) (ids C U₁) g', ids_tensor_ids]
    simpa only [hf.1, hf.2, hg'.1, hg'.2] using swapSteps f g'

/-- Three passes agree with the two equal inner layers under the dual layer. -/
theorem branchSteps_eq (hf : f.Moves A U₀ U₁) (hg : g.Moves A V₀ V₁) :
    branchSteps f g U₀ V₀ V₁ = stackSteps f (stackSteps g g V₀ V₁) U₀ (V₁ ++ V₁) := by
  unfold branchSteps stackSteps
  rw [ids_tensor_steps _ _ _ (by simp [hg.1, hg.2]),
    comp_assoc _ _ _ (by simp [hg.1, hg.2]) (by simp [hf.1, hg.2]),
    tensor_assoc (ids C U₀) (ids C V₀) g, ids_tensor_ids]

theorem Moves.branchSteps (hf : f.Moves A U₀ U₁) (hg : g.Moves A V₀ V₁) :
    (branchSteps f g U₀ V₀ V₁).Moves A (U₀ ++ (V₀ ++ V₀)) (U₁ ++ (V₁ ++ V₁)) := by
  rw [branchSteps_eq hf hg]
  exact hf.stackSteps (hg.stackSteps hg)

/-- The three passes of `chiGXW` factor through the intermediate colours. -/
theorem branchSteps_rightSteps
    (hf : f.Moves A U₀ U₁) (hf' : f'.Moves B U₁ U₂)
    (hg : g.Moves A V₀ V₁) (hg' : g'.Moves B V₁ V₂) :
    branchSteps (rightSteps f f' A B) (rightSteps g g' A B) U₀ V₀ V₂ =
      rightSteps (branchSteps f g U₀ V₀ V₁) (branchSteps f' g' U₁ V₁ V₂) A B := by
  rw [branchSteps_eq (hf.rightSteps hf') (hg.rightSteps hg'), stackSteps_rightSteps hg hg' hg hg',
      stackSteps_rightSteps hf hf' (hg.stackSteps hg) (hg'.stackSteps hg'),
      branchSteps_eq hf hg, branchSteps_eq hf' hg']


end GateValue
end SymPlGH.Paper.StepsDiscs
