module

public import SymPlGH.Hardness.Ordinary.CableLiftAccess
public import SymPlGH.Hardness.Ordinary.MomentAtomAssembly

/-!
# The moment form from the lifted atoms of the cables

See Lemmas 37.2 and 37.4 and Theorem 37.6.
On every live cable `b = (i, p, k)` the restriction of the cabled CSP to the
class `(i, p, k)` is the plane Holant problem of the core block palette. When
the cable is drawn with width two (`CableSetting`: the base strand with its
F-block, the tag strand with its outer class) and every atom of the core
palette, its conjugate mirror, `eq3`, the zero binary and the identity have
lifted drawings (`CableLiftStatement`), the core palette has atom access
(`cableAtomStatement_of_lift`), and the supported form of the moments follows
(`momentFormTheorem_of_cableLifts`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Hardness.Ordinary.Moments

open SymPlGH.Hardness.Ordinary SymPlGH.Hardness.Sorted SymPlGH.Hardness.Sorted.Cycles
open SymPlGH.MixedRootedPair SymPlGH.Assembly PlanarCounting.Statement SymPlGH.GHStatement
open scoped ComplexConjugate

/-- **The lifted atoms of the cables** (Lemmas 37.3 and 37.5): at every separated
chart of a selected pump, every live cable of every moment that is not
identically zero is drawn with width two over binary labels with access to the
host, over an exact field closed under conjugation carrying the core block
palette, with lifted drawings of the atoms of the core palette, their
conjugate mirrors, `eq3`, the zero binary and the identity. -/
def CableLiftStatement : Prop :=
  ∀ {q : ℕ} (P : Presentation q) (L : OrdLift P), (∀ a, L.core a a = 1) → 2 ≤ L.order →
    ¬ IsTuringHard P → ∀ X, IsExtremalPump P L X → ∀ C : SeparatedChart P L X,
      ∀ n, (∃ c, classMoment L n c ≠ 0) → ∀ b : Cable C, Live C n b →
        ∃ (F : ExactFieldPresentation) (_ : ∀ z ∈ coeffField F, conj z ∈ coeffField F)
          (_ : ∀ {k : ℕ} {f : SymPlGH.Hardness.Sorted.Cycles.Tensor C.e}, f ∈ blockPaletteCore C n b k →
            ∀ l : List (PlanarHom.Boolean.Cube C.e), l.length = k → f l ∈ coeffField F)
          (S : CableSetting P F C.e),
          (∀ {k : ℕ} {f : SymPlGH.Hardness.Sorted.Cycles.Tensor C.e}, AtomTensor (blockPaletteCore C n b) k f →
            Nonempty (LiftedAtom S k f)) ∧ Nonempty (LiftedIdentity S)

/-- **The atom access of the cables from their lifted atoms.** -/
theorem cableAtomStatement_of_lift (cable : PairCableCofacial) (glue : PairGlueCofacial)
    (lifts : CableLiftStatement) : CableAtomStatement := by
  intro q P L hdiag hord nh X hX C n hn b hb
  obtain ⟨F, hS, hcore, S, hatoms, ⟨ident⟩⟩ := lifts P L hdiag hord nh X hX C n hn b hb
  exact ⟨F, hS, hcore, _, (Fintype.equivFin (PlanarHom.Boolean.Cube C.e)).symm,
    atomAccess_of_lifted cable glue S _ (fun hf => Classical.choice (hatoms hf)) ident _⟩

/-- **S3** (Theorem 37.6) from the crossed test on the outer code, the
graph writer and its open form, the Holant product interpolation, the plane
statements for two roots and the lifted atoms of the cables. -/
theorem momentFormTheorem_of_cableLifts (stmt : OCodeTestStatement)
    (writer : ∀ (F : ExactFieldPresentation) {e d : ℕ} (cube : Fin d ≃ PlanarHom.Boolean.Cube e),
      PumpOne.GraphHolantWriter F cube)
    (openWriter : OpenGraphWriter) (interp : HolantProductInterpolation)
    (cable : PairCableCofacial) (glue : PairGlueCofacial) (lifts : CableLiftStatement) :
    MomentFormTheorem :=
  momentFormTheorem_of_cableAtoms stmt writer openWriter interp (cableAtomStatement_of_lift cable glue lifts)

end SymPlGH.Hardness.Ordinary.Moments
