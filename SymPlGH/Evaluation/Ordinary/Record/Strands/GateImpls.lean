module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.UnitImpl
public import SymPlGH.Evaluation.Ordinary.Record.Compiler.CompilerRoles

/-!
# The implementers of the gates at a reading

See Lemmas 17.27, 17.19 and 17.8.

At a reading the gates that move the blocks of the neutral algebra carry implementers (`UnitImpl`) at every
orientation and pair of labels (`GateImpls`): an edge on the rows and on the columns of its output (the two super
anti-isomorphisms `Ψ`, `Φ` of the edge identities), a line exchange on its two sides, an even and an odd field on the
two sides of their line endpoint, and an odd leaf at its endpoint. The trivial implementers
(`GateImpls.refl`) give the units themselves; `GateImpls.Alg`
asks the entries to be algebraic.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

/-- **The implementers of the gates at a reading** (Lemma 17.27): at every orientation and pair of labels,
those of an edge on the rows and on the columns of its output, of a line exchange on its two sides, of an even and an
odd field on the two sides, and of an odd leaf. -/
structure GateImpls (Blk : Type) (B N : ℕ) (J₀ : Type) where
  edgeΨ : Bool → J₀ → J₀ → UnitImpl Blk B
  edgeΦ : Bool → J₀ → J₀ → UnitImpl Blk B
  exchL : LineLetter N → Bool → J₀ → J₀ → UnitImpl Blk B
  exchR : LineLetter N → Bool → J₀ → J₀ → UnitImpl Blk B
  evenFieldL : Fin N → J₀ → J₀ → UnitImpl Blk B
  evenFieldR : Fin N → J₀ → J₀ → UnitImpl Blk B
  oddFieldL : Fin N → Bool → J₀ → J₀ → UnitImpl Blk B
  oddFieldR : Fin N → Bool → J₀ → J₀ → UnitImpl Blk B
  oddLeaf : Fin N → Bool → J₀ → J₀ → UnitImpl Blk B

/-- The trivial implementers at every gate. -/
def GateImpls.refl (Blk : Type) (B N : ℕ) (J₀ : Type) : GateImpls Blk B N J₀ where
  edgeΨ _ _ _ := UnitImpl.refl Blk B
  edgeΦ _ _ _ := UnitImpl.refl Blk B
  exchL _ _ _ _ := UnitImpl.refl Blk B
  exchR _ _ _ _ := UnitImpl.refl Blk B
  evenFieldL _ _ _ := UnitImpl.refl Blk B
  evenFieldR _ _ _ := UnitImpl.refl Blk B
  oddFieldL _ _ _ _ := UnitImpl.refl Blk B
  oddFieldR _ _ _ _ := UnitImpl.refl Blk B
  oddLeaf _ _ _ _ := UnitImpl.refl Blk B

/-- **An implementer with algebraic entries**: the entries of its matrices and of their inverses are algebraic. -/
def UnitImpl.Alg {Blk : Type} {B : ℕ} (J : UnitImpl Blk B) : Prop :=
  ∀ i r s, IsAlgebraic ℚ (J.W i r s) ∧ IsAlgebraic ℚ (J.Wi i r s)

/-- **The implementers of the gates with algebraic entries** (Section 17: the implementer is read off from the
image matrix units). -/
structure GateImpls.Alg {Blk : Type} {B N : ℕ} {J₀ : Type} (I : GateImpls Blk B N J₀) : Prop where
  edgeΨ : ∀ o a c, (I.edgeΨ o a c).Alg
  edgeΦ : ∀ o a c, (I.edgeΦ o a c).Alg
  exchL : ∀ ℓ o a c, (I.exchL ℓ o a c).Alg
  exchR : ∀ ℓ o a c, (I.exchR ℓ o a c).Alg
  evenFieldL : ∀ r a c, (I.evenFieldL r a c).Alg
  evenFieldR : ∀ r a c, (I.evenFieldR r a c).Alg
  oddFieldL : ∀ r o a c, (I.oddFieldL r o a c).Alg
  oddFieldR : ∀ r o a c, (I.oddFieldR r o a c).Alg
  oddLeaf : ∀ r o a c, (I.oddLeaf r o a c).Alg

end SymPlGH.Evaluation.Ordinary.TypedRecord
