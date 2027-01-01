module

public import SymPlGH.Algorithm.Bands.FnAppend
public import SymPlGH.Algorithm.Bands.FnValues
public import SymPlGH.Even.Direct.ValueWordSize

/-!
# The base nodes of the function program of the value word

Lemma 14.37 (operation 2: the functions of the value word are products and powers of the codes of the
bands). The reduction on addresses and the reconstruction of the values extend the function program by composite
nodes only (`rstepF_compAppend`, the products and powers `fpPowBit`), so every base node of the function program of
the value word is the code of a band of the system (`base_mem_valueWordF`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Algorithm.Bands

variable {B : Type}

/-- **The base nodes of a program are among those of another.** -/
def BasesWithin (fp fp' : List (FnNode B)) : Prop := ∀ b, FnNode.base b ∈ fp' → FnNode.base b ∈ fp

/-- The bases of a function program lie within themselves. -/
theorem BasesWithin.refl (fp : List (FnNode B)) : BasesWithin fp fp := fun _ h => h

/-- Containment of the bases is transitive. -/
theorem BasesWithin.trans {fp fp' fp'' : List (FnNode B)} (h : BasesWithin fp fp') (h' : BasesWithin fp' fp'') :
    BasesWithin fp fp'' := fun b hb => h b (h' b hb)

end SymPlGH.Algorithm.Bands
