module

public import SymPlGH.Evaluation.Odd.Detectors.Lifts
public import SymPlGH.Evaluation.Odd.Structure.NativeSpan

/-!
# The actions of a host of two realized probes on the wire and its dual (Lemma 15.17)

Lemma 15.17 (`J` is brought through `W^v`, and the two `C` legs act by the right action and the left action
at the matching cut, the pair being inserted between a dual and a direct wire; the order of the product of `J` is
the one for which this action is an algebra action), Section 15 (the cup and the cap of the wire).

On the chains of a support pair, a word `Wᵛ W ⋯ Wᵛ W` of alternating letters (`IsAlt`) acts on `W` from the right by
contracting each `W Wᵛ` by the cap (`rContract`), and on `Wᵛ` from the left by contracting each `W Wᵛ` by the cap
(`lContract`); both are actual. Two objects realized in alternating words by maps `ι₁`, `ι₂` give a host
`C = P₁ ⊗ P₂` acting on `W` from the right (`hostRight`) and on `Wᵛ` from the left (`hostLeft`), and a pair of hosts
inserted between `W` and `Wᵛ` acts on the pair `W ⊗ Wᵛ` by the right action of its first leg on `W` and the left
action of its second leg on `Wᵛ` (`pairMiddle`), actual when the realizations are (`pairMiddle_actual`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Chains

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Structure

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C} {act : ActualClass d}

/-- **An alternating word** `Wᵛ W ⋯ Wᵛ W`. -/
def IsAlt : List Bool → Prop
  | [] => True
  | true :: false :: T => IsAlt T
  | _ => False

namespace ChainData

variable (D : ChainData d act)

/-- **The right action of an alternating word on the wire**: each `W Wᵛ` contracted by the cap. -/
def rContract : ∀ T : List Bool, D.W ⊗ D.wordObj T ⟶ D.W
  | [] => (ρ_ D.W).hom
  | true :: false :: T => (α_ D.W D.Wd (D.W ⊗ D.wordObj T)).inv ≫ (D.cap ▷ (D.W ⊗ D.wordObj T)) ≫
      (λ_ (D.W ⊗ D.wordObj T)).hom ≫ rContract T
  | [true] => 0
  | true :: true :: _ => 0
  | false :: _ => 0

/-- **The left action of an alternating word on the dual wire**: each `W Wᵛ` contracted by the cap. -/
def lContract : ∀ T : List Bool, D.wordObj T ⊗ D.Wd ⟶ D.Wd
  | [] => (λ_ D.Wd).hom
  | true :: false :: T => (α_ D.Wd (D.W ⊗ D.wordObj T) D.Wd).hom ≫ (D.Wd ◁ (α_ D.W (D.wordObj T) D.Wd).hom) ≫
      (D.Wd ◁ (D.W ◁ lContract T)) ≫ (D.Wd ◁ D.cap) ≫ (ρ_ D.Wd).hom
  | [true] => 0
  | true :: true :: _ => 0
  | false :: _ => 0

variable {P₁ P₂ : C} {T₁ T₂ : List Bool} (ι₁ : P₁ ⟶ D.wordObj T₁) (ι₂ : P₂ ⟶ D.wordObj T₂)

/-- **The right action of the host `P₁ ⊗ P₂` on the wire** through the realizations of its two letters. -/
def hostRight : D.W ⊗ (P₁ ⊗ P₂) ⟶ D.W :=
  (α_ D.W P₁ P₂).inv ≫ (((D.W ◁ ι₁) ≫ D.rContract T₁) ▷ P₂) ≫ (D.W ◁ ι₂) ≫ D.rContract T₂

/-- **The left action of the host `P₁ ⊗ P₂` on the dual wire** through the realizations of its two letters. -/
def hostLeft : (P₁ ⊗ P₂) ⊗ D.Wd ⟶ D.Wd :=
  (α_ P₁ P₂ D.Wd).hom ≫ (P₁ ◁ ((ι₂ ▷ D.Wd) ≫ D.lContract T₂)) ≫ (ι₁ ▷ D.Wd) ≫ D.lContract T₁

/-- **The action of a pair of hosts in the middle of the pair** `W ⊗ Wᵛ` (Lemma 15.17): the first leg acts on `W` from
the right, the second on `Wᵛ` from the left. -/
def pairMiddle : (D.W ⊗ ((P₁ ⊗ P₂) ⊗ (P₁ ⊗ P₂))) ⊗ D.Wd ⟶ D.W ⊗ D.Wd :=
  (α_ D.W ((P₁ ⊗ P₂) ⊗ (P₁ ⊗ P₂)) D.Wd).hom ≫ (D.W ◁ (α_ (P₁ ⊗ P₂) (P₁ ⊗ P₂) D.Wd).hom) ≫
    (α_ D.W (P₁ ⊗ P₂) ((P₁ ⊗ P₂) ⊗ D.Wd)).inv ≫ (D.hostRight ι₁ ι₂ ⊗ₘ D.hostLeft ι₁ ι₂)

variable {ι₁ ι₂}

end ChainData

end SymPlGH.Evaluation.Odd.Chains
