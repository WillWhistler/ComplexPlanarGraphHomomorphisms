module

public import SymPlGH.Core.Native.NativeSourceOneNetworkValue

/-!
# Contract a product of wire columns at their original receiving sites
-/

@[expose] public section

noncomputable section
set_option quotPrecheck false

namespace SymPlGH.NativeOwner

open scoped Classical BigOperators

variable {I E K : Type} [Fintype I] [Fintype E] [DecidableEq I] [DecidableEq E]
  [CommSemiring K] {X : E → Type}
  [∀ e, Fintype (X e)]

section SourceColours

variable {E S A C : Type} [Fintype E] [Fintype S] [Fintype A] [Fintype C]
  [DecidableEq E] [DecidableEq S] [DecidableEq A]
  {X : E → Type} [∀ e, Fintype (X e)]
  (source target : E → S ⊕ A) (owner : E → S) (owns : ∀ e, source e = .inl (owner e))

local notation "Out[" s "]" => {e : E // source e = .inl s}
local notation "In[" v "]" => {e : E // target e = v}

variable (coeff : S → C → ℂ)
  (column : ∀ (s : S) (e : {e : E // source e = .inl s}), C → X e.val → ℂ)
  (sink : ∀ v : S ⊕ A, ((e : {e : E // target e = v}) → X e.val) → ℂ)
  (T : ∀ v, EntranceCoupon source target X v)

private def originalIncidence : ((s : S) × Out[s]) ≃ E :=
  Equiv.ofBijective (fun p => p.2.val) (by
    constructor
    · rintro ⟨a,⟨e,here⟩⟩ ⟨b,⟨f,there⟩⟩ same
      change e = f at same
      subst f
      have atOwner : a = b := Sum.inl.inj (here.symm.trans there)
      subst b
      rfl
    · intro e
      exact ⟨⟨owner e,⟨e,owns e⟩⟩,rfl⟩)

private def atWire (σ : S → C) (e : E) : X e → ℂ :=
  column (owner e) ⟨e,owns e⟩ (σ (owner e))

end SourceColours

end SymPlGH.NativeOwner
