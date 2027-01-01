module

public import SymPlGH.Evaluation.Ordinary.Record.Q.QPathSigns

/-!
# The bit value of a closed expression from the local phase forms of its atoms

See Lemma 17.27 and Section 17 (the fixed fourth-root constants).

The bit part of an atom has a **local phase form** (`QLocalPhase`): at the twist `τ` its entry at the output and input
coordinates is zero off the local rows, and on them the fourth-root phase of a local exponent plus `τ` times the sum of
twice the local right-attachment term and a fixed exponent of the atom. A wire assignment of an expression reads every atom at
its ports (`PExpr.occVal`, `PExpr.atomOf`) and its weight is the indicator of the identities (`PExpr.idInd`) times the
product of the atoms at their ports (`wireWtT_eq_prod`). So when the wire assignments of a closed expression are a
Boolean space on which the local rows and identities are an affine system, the local exponents sum to a phase `Q` and
the local attachment terms are linear forms, the bit value at a twist constant on the paths is the phase sum of
`bitValue_pathWeights` (`bitValue_of_localPhase`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.LabelProp

open SymPlGH.Core SymPlGH.Evaluation.Odd.Record Matrix
open scoped BigOperators Kronecker

variable {n : ℕ} {A : Type} {inp out : A → List (Fin n)} {μ : Fin n → ℕ}

/-- **A local function read at an occurrence**: the value of `F` at the atom of the occurrence and the coordinates at
its ports, read from a wire assignment and the boundary coordinates. -/
def PExpr.occVal (μ : Fin n → ℕ) {β : Type} (F : ∀ a, WordIdx μ (out a) → WordIdx μ (inp a) → β) :
    ∀ {u v : List (Fin n)} (e : PExpr A inp out u v), POcc e → PWires μ e → WordIdx μ v → WordIdx μ u → β
  | _, _, .atom a, _, _, o, i => F a o i
  | _, _, .id _, k, _, _, _ => (k : Empty).elim
  | _, _, .comp f g, k, x, o, i =>
      Sum.elim (fun k => PExpr.occVal μ F f k x.1 x.2.1 i) (fun k => PExpr.occVal μ F g k x.2.2 o x.2.1) k
  | _, _, .tensor (u := u) (v := v) (u' := u') (v' := v') f g, k, x, o, i =>
      Sum.elim (fun k => PExpr.occVal μ F f k x.1 (appendEquiv μ v v' o).1 (appendEquiv μ u u' i).1)
        (fun k => PExpr.occVal μ F g k x.2 (appendEquiv μ v v' o).2 (appendEquiv μ u u' i).2) k

/-- **The atom at an occurrence.** -/
def PExpr.atomOf : ∀ {u v : List (Fin n)} (e : PExpr A inp out u v), POcc e → A
  | _, _, .atom a, _ => a
  | _, _, .id _, k => (k : Empty).elim
  | _, _, .comp f g, k => Sum.elim (PExpr.atomOf f) (PExpr.atomOf g) k
  | _, _, .tensor f g, k => Sum.elim (PExpr.atomOf f) (PExpr.atomOf g) k

/-- **Local functions combine at every occurrence.** -/
theorem occVal_comb {β₁ β₂ β₃ γ : Type} (Φ : A → β₁ → β₂ → β₃ → γ)
    (F₁ : ∀ a, WordIdx μ (out a) → WordIdx μ (inp a) → β₁)
    (F₂ : ∀ a, WordIdx μ (out a) → WordIdx μ (inp a) → β₂) (F₃ : ∀ a, WordIdx μ (out a) → WordIdx μ (inp a) → β₃) :
    ∀ {u v : List (Fin n)} (e : PExpr A inp out u v) (k : POcc e) (x : PWires μ e) (o : WordIdx μ v)
      (i : WordIdx μ u), PExpr.occVal μ (fun a o i => Φ a (F₁ a o i) (F₂ a o i) (F₃ a o i)) e k x o i =
        Φ (PExpr.atomOf e k) (PExpr.occVal μ F₁ e k x o i) (PExpr.occVal μ F₂ e k x o i) (PExpr.occVal μ F₃ e k x o i)
  | _, _, .atom _, _, _, _, _ => rfl
  | _, _, .id _, k, _, _, _ => (k : Empty).elim
  | _, _, .comp f g, k, x, o, i => by
    rcases (k : POcc f ⊕ POcc g) with k | k
    · exact occVal_comb Φ F₁ F₂ F₃ f k x.1 x.2.1 i
    · exact occVal_comb Φ F₁ F₂ F₃ g k x.2.2 o x.2.1
  | _, _, .tensor f g, k, x, _, _ => by
    rcases (k : POcc f ⊕ POcc g) with k | k
    · exact occVal_comb Φ F₁ F₂ F₃ f k x.1 _ _
    · exact occVal_comb Φ F₁ F₂ F₃ g k x.2 _ _

variable {K : Type} [CommRing K]

/-- **The indicator of the identities of an expression** at a wire assignment and the boundary coordinates. -/
def PExpr.idInd (μ : Fin n → ℕ) : ∀ {u v : List (Fin n)} (e : PExpr A inp out u v), PWires μ e → WordIdx μ v →
    WordIdx μ u → K
  | _, _, .atom _, _, _, _ => 1
  | _, _, .id _, _, o, i => if o = i then 1 else 0
  | _, _, .comp f g, x, o, i => PExpr.idInd μ g x.2.2 o x.2.1 * PExpr.idInd μ f x.1 x.2.1 i
  | _, _, .tensor (u := u) (v := v) (u' := u') (v' := v') f g, x, o, i =>
      PExpr.idInd μ f x.1 (appendEquiv μ v v' o).1 (appendEquiv μ u u' i).1 *
        PExpr.idInd μ g x.2 (appendEquiv μ v v' o).2 (appendEquiv μ u u' i).2

/-- The indicator of the identities is zero or one. -/
theorem idInd_eq_zero_or_one : ∀ {u v : List (Fin n)} (e : PExpr A inp out u v) (x : PWires μ e) (o : WordIdx μ v)
    (i : WordIdx μ u), PExpr.idInd (K := K) μ e x o i = 0 ∨ PExpr.idInd (K := K) μ e x o i = 1
  | _, _, .atom _, _, _, _ => Or.inr rfl
  | _, _, .id _, _, o, i => by
    by_cases h : o = i
    · exact Or.inr (by simp [PExpr.idInd, h])
    · exact Or.inl (by simp [PExpr.idInd, h])
  | _, _, .comp f g, x, o, i => by
    rcases idInd_eq_zero_or_one f x.1 x.2.1 i with h | h <;>
      rcases idInd_eq_zero_or_one g x.2.2 o x.2.1 with h' | h' <;> simp [PExpr.idInd, h, h']
  | _, _, .tensor (u := u) (v := v) (u' := u') (v' := v') f g, x, o, i => by
    rcases idInd_eq_zero_or_one f x.1 (appendEquiv μ v v' o).1 (appendEquiv μ u u' i).1 with h | h <;>
      rcases idInd_eq_zero_or_one g x.2 (appendEquiv μ v v' o).2 (appendEquiv μ u u' i).2 with h' | h' <;>
      simp [PExpr.idInd, h, h']

/-- **The weight of a wire assignment is the indicator of the identities times the product of the atoms at their
ports.** -/
theorem wireWtT_eq_prod (M : ∀ a, Fin 2 → Matrix (WordIdx μ (out a)) (WordIdx μ (inp a)) K) :
    ∀ {u v : List (Fin n)} (e : PExpr A inp out u v) (τ : POcc e → Fin 2) (x : PWires μ e) (o : WordIdx μ v)
      (i : WordIdx μ u), PExpr.wireWtT μ M e τ x o i =
        PExpr.idInd μ e x o i * ∏ k, PExpr.occVal μ (fun a o i => M a (τ k) o i) e k x o i
  | _, _, .atom a, τ, x, o, i => by
    change M a (τ ()) o i = 1 * ∏ k : Unit, M a (τ k) o i
    rw [Fintype.prod_unique, one_mul]
  | _, _, .id _, τ, x, o, i => by
    change (if o = i then 1 else 0) = (if o = i then 1 else 0) * ∏ k : Empty, _
    rw [Finset.univ_eq_empty, Finset.prod_empty, mul_one]
  | _, _, .comp f g, τ, x, o, i => by
    change PExpr.wireWtT μ M g (τ ∘ Sum.inr) x.2.2 o x.2.1 * PExpr.wireWtT μ M f (τ ∘ Sum.inl) x.1 x.2.1 i =
      PExpr.idInd μ g x.2.2 o x.2.1 * PExpr.idInd μ f x.1 x.2.1 i * ∏ k : POcc f ⊕ POcc g, _
    rw [wireWtT_eq_prod M f, wireWtT_eq_prod M g, Fintype.prod_sum_type]
    simp only [PExpr.occVal, Sum.elim_inl, Sum.elim_inr]
    ac_rfl
  | _, _, .tensor f g, τ, x, o, i => by
    change PExpr.wireWtT μ M f (τ ∘ Sum.inl) x.1 _ _ * PExpr.wireWtT μ M g (τ ∘ Sum.inr) x.2 _ _ =
      PExpr.idInd μ f x.1 _ _ * PExpr.idInd μ g x.2 _ _ * ∏ k : POcc f ⊕ POcc g, _
    rw [wireWtT_eq_prod M f, wireWtT_eq_prod M g, Fintype.prod_sum_type]
    simp only [PExpr.occVal, Sum.elim_inl, Sum.elim_inr]
    ac_rfl

variable (ι : K)

open Classical in
/-- **The local phase form of the bit parts** (Lemma 17.27, Clifford summands): at the twist `τ` the entry of the bit
part of an atom vanishes off its local rows, and on them it is the fourth-root phase of the local exponent plus `τ`
times the sum of twice the local right-attachment term and the fixed exponent of the atom. -/
structure QLocalPhase (Bt : ∀ a, Fin 2 → Matrix (WordIdx μ (out a)) (WordIdx μ (inp a)) K) where
  rows : ∀ a, WordIdx μ (out a) → WordIdx μ (inp a) → Prop
  phase : ∀ a, WordIdx μ (out a) → WordIdx μ (inp a) → ZMod 4
  att : ∀ a, WordIdx μ (out a) → WordIdx μ (inp a) → ZMod 2
  κ : A → ZMod 4
  form : ∀ a τ o i, Bt a τ o i =
    if rows a o i then fourthPhase ι (phase a o i + (τ.val : ZMod 4) * (evenLift (att a o i) + κ a)) else 0

variable {ι} {P V W : Type} [Fintype P] [DecidableEq P] [AddCommGroup V] [Module (ZMod 2) V] [Fintype V]
  [AddCommGroup W] [Module (ZMod 2) W] [DecidableEq W]

end SymPlGH.Evaluation.Ordinary.TypedRecord.LabelProp
