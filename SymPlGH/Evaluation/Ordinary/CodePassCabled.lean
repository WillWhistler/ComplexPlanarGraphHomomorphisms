module

public import SymPlGH.Evaluation.Ordinary.ClassStateCodePass
public import SymPlGH.Evaluation.Odd.TypedRealization
public import SymPlGH.Evaluation.Symmetric.CodeExtras

/-!
# The passage of the code past a tensor word is cabled

Lemmas 17.6 and 17.8, Lemma 17.16 (the passage is braided). The passage matrix of the code range past a tensor word
`A ⊗ B` is the cabled product of the passages past `A` and past `B` (`codePass_tensor`): the forward hexagon of the
passage of the family, with the code projection carried from the input of the second passage to the input of the
first by naturality. Compressed by isometric charts, a cabled product of two passages is the cabled product of the
compressions (`compress_cabled`): the range projections of the charts on the strands beside each passage drop out,
and the code projection is absorbed by the first passage. Past the empty word the passage of the code range of an
ordinary sheet is the code projection between the unit constraints (`codePass_empty_lift`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Ordinary

open SymPlGH.Decision.Spaces Word OrderedCoordinateMatrix Matrix SymPlGH.Evaluation.Symmetric
  SymPlGH.Evaluation.Structural SymPlGH.Evaluation.Parity
open scoped Matrix Kronecker

section Assoc

variable {α β γ α' β' γ' : Type} [Fintype α] [Fintype β] [Fintype γ] [Fintype α'] [Fintype β'] [Fintype γ']
  [DecidableEq α] [DecidableEq β] [DecidableEq γ] [DecidableEq α'] [DecidableEq β'] [DecidableEq γ']

end Assoc

section Cabled

variable {a b k : Type} [Fintype a] [Fintype b] [Fintype k] [DecidableEq a] [DecidableEq b] [DecidableEq k]

local notation "A₁" => ofEquiv (Equiv.prodAssoc k a b)
local notation "A₂" => ofEquiv (Equiv.prodAssoc a k b)
local notation "A₃" => ofEquiv (Equiv.prodAssoc a b k)
local notation "𝟙a" => (1 : Matrix a a ℂ)
local notation "𝟙b" => (1 : Matrix b b ℂ)

end Cabled

section Passage

variable {F₁ : Alphabet Unit} (Φ : TypedFamily F₁) (Kin : CodeOpeningInput Φ.passage)

end Passage

section Compress

variable {a b k α β κ : Type} [Fintype a] [Fintype b] [Fintype k] [Fintype α] [Fintype β] [Fintype κ]
  [DecidableEq a] [DecidableEq b] [DecidableEq k] [DecidableEq α] [DecidableEq β] [DecidableEq κ]

local notation "A₁" => ofEquiv (Equiv.prodAssoc k a b)
local notation "A₂" => ofEquiv (Equiv.prodAssoc a k b)
local notation "A₃" => ofEquiv (Equiv.prodAssoc a b k)
local notation "a₁" => ofEquiv (Equiv.prodAssoc κ α β)
local notation "a₂" => ofEquiv (Equiv.prodAssoc α κ β)
local notation "a₃" => ofEquiv (Equiv.prodAssoc α β κ)

end Compress

section Empty

variable {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {M : Matrix (Fin q) (Fin q) K}
  (L : SymPlGH.Assembly.OrdinaryLift fun x y => ι (M x y)) (hdiag : ∀ a, L.core a a = 1) (scale : L.scale = 1)
  (frt : SymPlGH.FiniteType.OrdinaryFRT M)

end Empty

end SymPlGH.Evaluation.Ordinary
