module

public import SymPlGH.Hardness.Ordinary.BlockRestriction
public import SymPlGH.Bridge.Challenge.ChallengeFramedEncoding
public import SymPlGH.Complexity.Structured.Definition

/-!
# The rooted compilation of a Holant palette restricted to a block

Lemma 31.6 at the level of atoms. A
plane Holant palette whose signatures vanish unless all their arguments
share a block of `blockOf ∘ colour` is compiled into plane binary graphs over
labels `M` with one extra free root joined by the block tie
(`[blockOf x = blockOf y]`) to one variable of every connected component of the
Holant code. With the root pinned at a colour `c₀`, every component lies in
the block of `c₀`, so the rooted value is the Holant value of the palette
restricted to that block (`restrictBlock`: signatures set to zero off the
block). Codes without edges need no tie: their value is block-independent
and equal on both sides.

`RootedHolantCompile` is the statement of that compilation; the rooted
value is `rootedClassValue` with the identity class map at
root `0`, which the rooted probe query computes.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Hardness.Ordinary

open SymPlGH.Statement SymPlGH.Bridge
open PlanarHom.Complexity PlanarHom.Complexity.MixedCode
open SymPlGH.MixedRootedClass
open scoped Classical

variable {K : Type} [Field K] {d : ℕ} {C B : Type}

/-- A signature restricted to a block: zero unless every argument lies in
the block `β₀`. -/
def restrictBlockSignature (blockOf : C → B) (colour : Fin d → C) (β₀ : B)
    (σ : SymPlGH.Statement.Signature K d) : SymPlGH.Statement.Signature K d :=
  ⟨σ.arity, fun x => if ∀ p, blockOf (colour (x p)) = β₀ then σ.table x else 0⟩

/-- **The palette restricted to a block**, on the same colours. -/
def restrictBlock (pal : Palette K d) (blockOf : C → B) (colour : Fin d → C) (β₀ : B) : Palette K d :=
  ⟨pal.left.map (restrictBlockSignature blockOf colour β₀),
    pal.right.map (restrictBlockSignature blockOf colour β₀)⟩

/-- **The rooted compilation** of the plane Holant problem of `pal` into
plane binary graphs over `M` satisfying `good`: a polynomial-time writer
of connected plane rooted graphs satisfying `good`, the root being the
free root, whose rooted value at every colour `c₀` is the Holant value of `pal` restricted
to the block of `c₀`, read through `ι`. -/
structure RootedHolantCompile (good : MixedCode → Prop) (pal : SymPlGH.Statement.Presentation d)
    (F : PlanarCounting.Statement.ExactFieldPresentation) [Fintype C] {b : ℕ}
    (M : Fin b → Matrix C C F.K) (ι : pal.K →+* F.K) (colour : Fin d → C) (blockOf : C → B) where
  writer : SymPlGH.Complexity.Structured.Program (PlaneInput pal) (ℕ × MixedCode)
    (planeInputBitEncoding pal) (BitEncoding.nat.prod MixedCode.encoding).toFinEncoding
  valid : ∀ input, RootedValid b (writer.run input) ∧ good (writer.run input).2
  value : ∀ (input : PlaneInput pal) (c₀ : C),
    rootedClassValue M id c₀ (writer.run input) =
      ι (holant (restrictBlock pal.palette blockOf colour (blockOf c₀)) input.val)

/-- The rooted compilation exists. -/
def RootedHolantCompileOn (good : MixedCode → Prop) (pal : SymPlGH.Statement.Presentation d)
    (F : PlanarCounting.Statement.ExactFieldPresentation) [Fintype C] {b : ℕ}
    (M : Fin b → Matrix C C F.K) (ι : pal.K →+* F.K) (colour : Fin d → C) (blockOf : C → B) : Prop :=
  Nonempty (RootedHolantCompile good pal F M ι colour blockOf)

end SymPlGH.Hardness.Ordinary
