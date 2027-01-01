module

public import SymPlGH.Hardness.Sorted.PumpPhysicalDrawing
public import SymPlGH.Problem.Native.NativeSchurPayment
public import SymPlGH.Hardness.Sorted.CyclesMirror
public import SymPlGH.Problem.HolantRootedConnected

/-!
# (Section 28): the data of a drawn palette of atoms

See Section 28. The plane Holant problem of a palette of atoms on
the bit labels reduces to the host through the physical network of the
atoms. `PumpAtomData host pal` collects what that reduction reads:

* the twin-phase lift of the sorted edge (`D`, `B = κ · phase · core ·
  phase`), the uniform widths of the classes on the two shores, the labels
  of the classes (`lab`), the cube colours and the block;
* for every atom of `pal` and for its conjugate mirror, a drawing on the
  classes with the normalized phase moments (`DrawnAtom`): a
  `SignatureDrawing` of the atom times a nonzero scalar, with one sort,
  every private vertex on an edge, and every edge read through a physical
  label as the shore mask times the charged class table;
* the physical labels on all native colours, among them the identity, the
  block tie of the free root and the label tie;
* the nonhardness of the host.

The access of the physical labels to the host is a separate hypothesis of
the reduction. For labels that read piecewise on the pairs of shores as
zero, the identity, a placed label of one paid native language, or a
Hadamard power of a placed label (`PaidPiece`), it is
`binaryPaletteAccessOn_of_paidPieces`.
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace SymPlGH.Hardness.Sorted.Pump

open PlanarHom SymPlGH SymPlGH.TwoSorted SymPlGH.TwoSorted.TwinPhaseCompletionData
open PlanarCounting.Statement Channel
open PlanarHom.Boolean (Cube)
open scoped BigOperators Classical

variable {F : ExactFieldPresentation} {l r q : ℕ}

/-- How a physical label reads on one pair of shores: zero, the identity,
a label of the paid language placed on that pair, or a Hadamard power of
such a placed label (a bundle of parallel edges). -/
inductive PaidPiece {D : TwinPhaseCompletionData F l r q q} {s₁ s₂ : Fin 2}
    {A : Matrix (Fin (l + r)) (Fin (l + r)) F.K} (Q : D.PaidNativeSchurBinary s₁ s₂ A) {b : ℕ}
    (M : Fin b → Matrix (Fin (l + r)) (Fin (l + r)) F.K) (j : Fin b) (s t : Fin 2) : Prop
  | zero : (∀ x y, nativeColourTag x = s → nativeColourTag y = t → M j x y = 0) →
      PaidPiece Q M j s t
  | identity : (∀ x y, nativeColourTag x = s → nativeColourTag y = t →
      M j x y = if x = y then 1 else 0) → PaidPiece Q M j s t
  | placed (i : Fin Q.count) : Q.policy i s t →
      (∀ x y, nativeColourTag x = s → nativeColourTag y = t → M j x y = Q.tables i x y) →
      PaidPiece Q M j s t
  | power (i : Fin Q.count) (p : ℕ) : Q.policy i s t →
      (∀ x y, nativeColourTag x = s → nativeColourTag y = t → M j x y = Q.tables i x y ^ p) →
      PaidPiece Q M j s t

/-- **A drawn atom**: the atom `f` of arity `n`, times a nonzero scalar,
at the block `l₀` of a signature drawn on the classes with the normalized
phase moments, whose edges read through the physical labels `M` as a nonzero constant of
their kind times the shore mask times the charged class table. -/
structure DrawnAtom (D : TwinPhaseCompletionData F l r q q) (w : Fin 2 → ℕ) {k e a d b : ℕ}
    (lab : Fin q ≃ Lab k e × Fin a) {S : Type} (tag : Fin q → S) (s₀ : S)
    (tables : Fin b → Matrix (Fin q) (Fin q) ℂ) (charge : Fin b → ℤ) (cube : Fin d ≃ Cube e)
    (l₀ : Fin k) (tag₀ : Fin 2) (M : Fin b → Matrix (Fin (l + r)) (Fin (l + r)) F.K)
    (readScale : Fin b → F.K) (n : ℕ) (f : Cycles.Tensor e) where
  scale : ℂ
  scale_ne : scale ≠ 0
  scale_mem : ∃ c : F.K, F.complexEmbedding c = scale
  sig : SymPlGH.Statement.Signature (Fin k → ℂ) d
  arity : sig.arity = n
  table : ∀ x : Fin sig.arity → Fin d, sig.table x l₀ = scale * f (List.ofFn fun p => cube (x p))
  drawing : SignatureDrawing lab tag tables charge D.period (phaseMoment D w) cube sig
  single : ∀ v, drawing.sort v = s₀
  portSide : ∀ p, drawing.side (.inl p) = tag₀
  incident : ∀ v : drawing.V, ∃ ε, drawing.graph.src ε = .inr v ∨ drawing.graph.dst ε = .inr v
  portConnected : SymPlGH.HolantNetwork.PortConnected drawing.graph
  reads : ∀ ε x y, F.complexEmbedding (M (drawing.kind ε) x y) =
    F.complexEmbedding (readScale (drawing.kind ε)) *
    (if nativeColourTag x = drawing.side (drawing.graph.src ε) ∧
        nativeColourTag y = drawing.side (drawing.graph.dst ε) then 1 else 0) *
      (((nativeAmplitude D x / nativeAmplitude D y) ^ charge (drawing.kind ε) : ℂˣ) : ℂ) *
        tables (drawing.kind ε) (D.quotientClass x) (D.quotientClass y)

/-- **The data of a drawn palette of atoms** (for Theorem 28.1) for the host, over
the exact field `F` of the lift of the sorted edge. -/
structure PumpAtomData {h : ℕ} (host : SymPlGH.GHStatement.Presentation h)
    (F : ExactFieldPresentation) {e : ℕ} (pal : ℕ → Set (Cycles.Tensor e)) where
  l : ℕ
  r : ℕ
  q : ℕ
  D : TwinPhaseCompletionData F l r q q
  B : Fin l → Fin r → F.K
  κ : F.K
  κ_ne : κ ≠ 0
  scaled : ∀ x y, B x y = κ * (D.leftPhase x * D.core (D.leftClass x) (D.rightClass y) *
    D.rightPhase y)
  w : Fin 2 → ℕ
  widths : ∀ s c, Nat.card {x : crossDomains l r s // D.quotientClass x.val = c} = w s
  w_ne : ∀ s, w s ≠ 0
  notHard : ¬ SymPlGH.GHStatement.IsTuringHard host
  k : ℕ
  a : ℕ
  lab : Fin q ≃ Lab k e × Fin a
  d : ℕ
  cube : Fin d ≃ Cube e
  l₀ : Fin k
  S : Type
  tag : Fin q → S
  s₀ : S
  htag : ∀ c, tag c = s₀
  b : ℕ
  tables : Fin b → Matrix (Fin q) (Fin q) ℂ
  charge : Fin b → ℤ
  M : Fin b → Matrix (Fin (l + r)) (Fin (l + r)) F.K
  readScale : Fin b → F.K
  readScale_ne : ∀ j, readScale j ≠ 0
  identityLabel : Fin b
  identity : ∀ x y, M identityLabel x y = if x = y then 1 else 0
  blockTieLabel : Fin b
  tag₀ : Fin 2
  blockOf : Fin (l + r) → Fin k ⊕ Fin (l + r)
  blockOf_eq : ∀ x, blockOf x =
    if nativeColourTag x = tag₀ then .inl (lab (D.quotientClass x)).1.1 else .inr x
  blockTie : ∀ x y, M blockTieLabel x y = if blockOf x = blockOf y then 1 else 0
  labelTieLabel : Fin b
  labelTie : ∀ x y, nativeColourTag x = tag₀ → nativeColourTag y = tag₀ →
    M labelTieLabel x y = if (lab (D.quotientClass x)).1 = (lab (D.quotientClass y)).1 then 1 else 0
  drawn : ∀ n f, f ∈ pal n → DrawnAtom D w lab tag s₀ tables charge cube l₀ tag₀ M readScale n f
  drawnMirror : ∀ n f, f ∈ pal n → DrawnAtom D w lab tag s₀ tables charge cube l₀ tag₀ M readScale n
    (Cycles.mirrorT f)

end SymPlGH.Hardness.Sorted.Pump
