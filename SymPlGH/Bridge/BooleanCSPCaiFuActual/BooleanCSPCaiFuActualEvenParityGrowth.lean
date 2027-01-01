module

public import SymPlGH.Bridge.BooleanCSPCaiFuActual.BooleanCSPCaiFuActualLowParityExtension
public import SymPlGH.Bridge.Palette.PaletteLastFirstJoinValue
public import SymPlGH.Bridge.PaletteActual.PaletteActualBoundaryMirrorLastCollar

/-!
# Growing an actual left even-parity gate

A unit right equality cap turns the final leg of a left ternary even
parity gate to the right shore. A single adjacent join with an older
left even-parity boundary adds one exposed left port. The output order
is the two ternary survivors followed by the older survivors.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Core.CaiFu
open scoped BigOperators

variable {K : Type} [Field K] {palette : Palette K 2}

theorem parity_turn_word :
    Fin.snoc (Fin.init (fun _ : Fin 3 => true)) false =
      Fin.snoc (fun _ : Fin 2 => true) false := by
  funext i
  cases i using Fin.lastCases with
  | last => rfl
  | cast j => rfl

theorem parity_old_word (k : ℕ) :
    (fun _ : Fin (k + 2) => true) =
      Fin.cons true (fun _ : Fin (k + 1) => true) := by
  funext i
  cases i using Fin.cases with
  | zero => rfl
  | succ j => rfl

theorem parity_output_word (k : ℕ) :
    Fin.append (fun _ : Fin 2 => true)
      (fun _ : Fin (k + 1) => true) =
      (fun _ : Fin (2 + (k + 1)) => true) := by
  funext i
  cases i using Fin.addCases with
  | left j => simp
  | right j => simp

/-- One actual planar growth step. The two first output ports come
from the ternary gate, followed by the older gate's remaining ports. -/
noncomputable def caiFuActualLeftEvenParityStep
    (k : ℕ)
    (old : PaletteFormalBoundary palette
      (fun _ : Fin (k + 2) => true))
    (ternary : PaletteFormalBoundary palette
      (fun _ : Fin 3 => true))
    (rightEq : PaletteFormalBoundary palette
      (fun _ : Fin 2 => false)) :
    PaletteFormalBoundary palette
      (fun _ : Fin (k + 3) => true) :=
  (((lastFirstJoin (a := 2) (b := k + 1) (by decide) palette
      (fun _ => true) (fun _ => true)
      ((ternary.turnLastByCap rightEq).relabelColour parity_turn_word)
      (old.relabelColour (parity_old_word k))).relabelColour
        (parity_output_word k)).castPortCount (by omega)).relabelColour rfl

/-- The coefficient table of one physical growth step is the
one-wire contraction of the exact ternary and older tables. -/
theorem caiFuActualLeftEvenParityStep_sum
    (k : ℕ)
    (old : PaletteFormalBoundary palette
      (fun _ : Fin (k + 2) => true))
    (ternary : PaletteFormalBoundary palette
      (fun _ : Fin 3 => true))
    (rightEq : PaletteFormalBoundary palette
      (fun _ : Fin 2 => false))
    (hright : ∀ x y : Fin 2, rightEq.sourceValue ![x,y] =
      if x = y then 1 else 0)
    (left : Fin 2 → Fin 2)
    (right : Fin (k + 1) → Fin 2) :
    (caiFuActualLeftEvenParityStep k old ternary rightEq).sourceValue
      ((Fin.append left right) ∘
        Fin.cast (by omega : k + 3 = 2 + (k + 1))) =
      ∑ x : Fin 2,
        ternary.sourceValue (Fin.snoc left x) *
          old.sourceValue (Fin.cons x right) := by
  have hcap : rightEq.sourceValue =
      fun bits : Fin 2 → Fin 2 =>
        if bits 0 = bits 1 then (1 : K) else 0 := by
    funext bits
    have hbits : bits = ![bits 0, bits 1] := by
      funext i
      fin_cases i <;> rfl
    rw [hbits]
    exact hright _ _
  simp only [caiFuActualLeftEvenParityStep,
    PaletteFormalBoundary.sourceValue_relabelColour,
    PaletteFormalBoundary.sourceValue_castPortCount]
  have hcast :
      ((Fin.append left right ∘
        Fin.cast (by omega : k + 3 = 2 + (k + 1))) ∘
        Fin.cast (by omega : 2 + (k + 1) = k + 3)) =
      Fin.append left right := by
    funext i
    congr 1
  rw [hcast]
  rw [lastFirstJoin_value]
  simp only [PaletteFormalBoundary.sourceValue_relabelColour,
    ternary.sourceValue_turnLastByEqualityCap rightEq hcap]

private theorem evenParity_oneWire_sum (a b : ℕ) :
    (∑ x : Fin 2,
      (if (a + x.val) % 2 = 0 then (1 : K) else 0) *
        (if (x.val + b) % 2 = 0 then 1 else 0)) =
      if (a + b) % 2 = 0 then 1 else 0 := by
  have ha : a % 2 = 0 ∨ a % 2 = 1 := by omega
  have hb : b % 2 = 0 ∨ b % 2 = 1 := by omega
  rcases ha with ha | ha <;> rcases hb with hb | hb
  all_goals
    simp [Fin.sum_univ_two, Nat.add_mod, ha, hb]

private theorem parityWeight_snoc
    {n : ℕ} (left : Fin n → Fin 2) (last : Fin 2) :
    booleanHammingWeight (Fin.snoc left last) =
      booleanHammingWeight left + last.val := by
  simp [booleanHammingWeight, Fin.sum_univ_castSucc]

private theorem parityWeight_cons
    {n : ℕ} (first : Fin 2) (right : Fin n → Fin 2) :
    booleanHammingWeight (Fin.cons first right) =
      first.val + booleanHammingWeight right := by
  simp [booleanHammingWeight, Fin.sum_univ_succ]

private theorem parityWeight_append
    {m n : ℕ} (left : Fin m → Fin 2) (right : Fin n → Fin 2) :
    booleanHammingWeight (Fin.append left right) =
      booleanHammingWeight left + booleanHammingWeight right := by
  simp [booleanHammingWeight, Fin.sum_univ_add]

/-- The physical growth step is exactly the unit even-parity table,
including its port order. No characteristic assumption is used. -/
theorem caiFuActualLeftEvenParityStep_table
    (k : ℕ)
    (old : PaletteFormalBoundary palette
      (fun _ : Fin (k + 2) => true))
    (ternary : PaletteFormalBoundary palette
      (fun _ : Fin 3 => true))
    (rightEq : PaletteFormalBoundary palette
      (fun _ : Fin 2 => false))
    (hold : old.sourceValue =
      (caiFuEvenParitySignature (F := K) (k + 2)).table)
    (hternary : ternary.sourceValue =
      (caiFuEvenParitySignature (F := K) 3).table)
    (hright : ∀ x y : Fin 2, rightEq.sourceValue ![x,y] =
      if x = y then 1 else 0) :
    (caiFuActualLeftEvenParityStep k old ternary rightEq).sourceValue =
      (caiFuEvenParitySignature (F := K) (k + 3)).table := by
  funext bits
  let outer : Fin (2 + (k + 1)) → Fin 2 :=
    bits ∘ Fin.cast (by omega : 2 + (k + 1) = k + 3)
  let left : Fin 2 → Fin 2 := outer ∘ Fin.castAdd (k + 1)
  let right : Fin (k + 1) → Fin 2 := outer ∘ Fin.natAdd 2
  have hsplit : Fin.append left right = outer :=
    Fin.append_castAdd_natAdd
  have hbits :
      bits = (Fin.append left right) ∘
        Fin.cast (by omega : k + 3 = 2 + (k + 1)) := by
    rw [hsplit]
    funext i
    rfl
  rw [hbits, caiFuActualLeftEvenParityStep_sum k old ternary
    rightEq hright left right]
  simp only [hold, hternary, caiFuEvenParitySignature,
    parityWeight_snoc, parityWeight_cons]
  rw [evenParity_oneWire_sum]
  congr 1
  rw [caiFuHammingWeight_cast
    (by omega : k + 3 = 2 + (k + 1)) (Fin.append left right),
    parityWeight_append]

/-- Every positive arity has an actual planar left even-parity
boundary. The unary and binary bases are actual; each larger gate is
obtained by one right equality collar and one adjacent join with the
actual ternary parity gate. -/
theorem caiFuActualLeftEvenParity_all
    (resources : CaiFuActualLowParityResources palette)
    (rightEq : PaletteFormalBoundary palette
      (fun _ : Fin 2 => false))
    (hright : ∀ x y : Fin 2, rightEq.sourceValue ![x,y] =
      if x = y then 1 else 0) :
    ∀ arity : ℕ, 0 < arity →
      ∃ gate : PaletteFormalBoundary palette
        (fun _ : Fin arity => true),
        gate.sourceValue =
          (caiFuEvenParitySignature (F := K) arity).table := by
  intro arity
  induction arity using Nat.strong_induction_on with
  | ind arity ih =>
    intro positive
    by_cases hone : arity = 1
    · subst arity
      exact ⟨resources.zero, resources.zero_table⟩
    by_cases htwo : arity = 2
    · subst arity
      exact ⟨resources.binary, resources.binary_table⟩
    obtain ⟨k, rfl⟩ : ∃ k, arity = k + 3 :=
      ⟨arity - 3, by omega⟩
    obtain ⟨old, hold⟩ := ih (k + 2) (by omega) (by omega)
    exact ⟨caiFuActualLeftEvenParityStep k old
      resources.ternary rightEq,
      caiFuActualLeftEvenParityStep_table k old
        resources.ternary rightEq hold
        resources.ternary_table hright⟩

/-- A selected actual left parity boundary at a fixed positive
arity, retaining the exact canonical table. -/
noncomputable def CaiFuActualLowParityResources.evenGate
    (resources : CaiFuActualLowParityResources palette)
    (rightEq : PaletteFormalBoundary palette
      (fun _ : Fin 2 => false))
    (hright : ∀ x y : Fin 2, rightEq.sourceValue ![x,y] =
      if x = y then 1 else 0)
    (arity : ℕ) (positive : 0 < arity) :
    PaletteFormalBoundary palette (fun _ : Fin arity => true) :=
  Classical.choose (caiFuActualLeftEvenParity_all
    resources rightEq hright arity positive)

/-- With an identity right equality, the even parity gate of positive arity built from the
    low-parity resources has the even parity signature as its value. -/
theorem CaiFuActualLowParityResources.evenGate_table
    (resources : CaiFuActualLowParityResources palette)
    (rightEq : PaletteFormalBoundary palette
      (fun _ : Fin 2 => false))
    (hright : ∀ x y : Fin 2, rightEq.sourceValue ![x,y] =
      if x = y then 1 else 0)
    (arity : ℕ) (positive : 0 < arity) :
    (resources.evenGate rightEq hright arity positive).sourceValue =
      (caiFuEvenParitySignature (F := K) arity).table :=
  Classical.choose_spec (caiFuActualLeftEvenParity_all
    resources rightEq hright arity positive)

end SymPlGH.Bridge
