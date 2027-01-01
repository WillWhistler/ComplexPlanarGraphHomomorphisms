module

public import SymPlGH.Statement.Classification

@[expose] public section

noncomputable section

/-!
# Connected gadgets, torsion values and blocks of finite type

The vocabulary of the two criteria of finite type of a symmetric matrix by
gadgets with one or two terminals (Section 46.5).

* A multigraph is connected when every two of its vertices, terminals
  included, are joined by a chain of edges (`IsConnectedGraph`); a connected
  gadget is a gadget whose graph is connected (`IsConnectedGadgetValue`).
* A function is torsion when any two of its nonzero values differ by a root
  of unity; the zero function is torsion (`IsTorsion`).
* A block of a matrix has finite type in the sense of condition (a) of
  Lemma 46.12 when it is an isolated colour, or a twinned Hadamard matrix of
  finite type (such a block has no zero entry, so it is nonbipartite), or a
  bipartite block whose matrix between the two sides is a twinned Hadamard
  matrix of the bipartite kind and of finite type as a bipartite block
  (`BlockHasFiniteType`).
-/

namespace SymPlGH.Classification

open PlanarCounting.Statement

/-- **A connected multigraph**: every two vertices are joined by a chain of
edges. -/
def IsConnectedGraph {W E : Type} (G : MultiGraph W E) : Prop :=
  ∀ u v, Relation.EqvGen (fun a b => ∃ e, G.src e = a ∧ G.dst e = b) u v

/-- **The value of a connected gadget** with `n` terminals: a gadget with a
terminal drawing whose graph, terminals included, is connected. -/
def IsConnectedGadgetValue {C : Type} [Fintype C] (M : C → C → Qbar) (n : ℕ)
    (f : (Fin n → C) → Qbar) : Prop :=
  ∃ (V E : Type) (_ : Fintype V) (_ : Fintype E) (G : MultiGraph (Fin n ⊕ V) E),
    Nonempty (TerminalDrawing G) ∧ IsConnectedGraph G ∧ f = gadgetValue M G

/-- **A torsion function**: any two of its nonzero values differ by a root of
unity. The zero function is torsion. -/
def IsTorsion {I : Type} (f : I → Qbar) : Prop :=
  ∀ i j, f i ≠ 0 → f j ≠ 0 → IsRootOfUnity (f i / f j)

open Classical in
/-- **A block of finite type**, condition (a) of Lemma 46.12 for the block with
colours `S`: it is an isolated colour (one colour, with entry zero); or the
matrix of `M` on `S` is a twinned Hadamard matrix of finite type; or the
colours of `S` fall into two sides with zero entries inside each side, and the
matrix between the sides is a twinned Hadamard matrix of the bipartite kind
and has finite type as a bipartite block. -/
def BlockHasFiniteType {X : Type} [Fintype X] (M : X → X → Qbar) (S : Set X) : Prop :=
  (∃ x, S = {x} ∧ M x x = 0) ∨
    (IsTwinnedHadamard (fun x y : S => M x.1 y.1) ∧ FiniteType (fun x y : S => M x.1 y.1)) ∨
    ∃ side : S → Bool, (∀ x y : S, side x = side y → M x.1 y.1 = 0) ∧
      IsTwinnedHadamardBlock
        (fun (x : {x : S // side x = false}) (y : {y : S // side y = true}) => M x.1.1 y.1.1) ∧
      FiniteTypeBlock
        (fun (x : {x : S // side x = false}) (y : {y : S // side y = true}) => M x.1.1 y.1.1)

end SymPlGH.Classification
