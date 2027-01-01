module

public import SymPlGH.Hardness.Sorted.CyclesAssemble
public import SymPlGH.Hardness.Sorted.CyclesFrameClass
public import SymPlGH.Hardness.Sorted.CyclesAccess
public import SymPlGH.Hardness.Sorted.CyclesExtractPalette
public import SymPlGH.Hardness.Sorted.PaletteAccess
public import SymPlGH.Hardness.Sorted.CyclesRealizeAtoms

/-!
# Planar #CSP on a cube with tied Ising interactions: the statements

Theorems 27.1 and 27.6. A finite signature set
`atoms` on the domain `𝔽₂ᵉ` (numbered by `cube : Fin d ≃ Cube e`) over an
exact number field `F` defines the planar counting CSP `Pl-#CSP(atoms)`.
In edge language (Theorem 27.1) it is the plane Holant
problem `cspPresentation F atoms`: the atoms and the ternary equality on
one side, the binary identity on the other. A variable of degree `k > 0`
is a cycle of `k` ternary equalities with the joins subdivided by the
identity, and so one call of this problem computes the ordinary plane sum.

The gadgets of the set are the members of `R(atoms ∪ Y)` (`GenMem`): plane
contractions of the atoms, their conjugate mirrors, the ternary equality
and the tied frame edges. The conclusion of the theorem
(`MatchgateProducts`) is Cycles (1): every nonzero gadget of positive
arity has a Hadamard transform that is, over the tie classes, a product of
Boolean matchgate signatures, supported on the tuples of one sum.

There are two hypotheses on the binary gadgets:

* `TiedFrameStatement`: the frame of the binary gadgets (the component
  through `J` of their closure) is the tied Ising family of Polynomials
  (1), with the tie classes given by `grp`;
* `StrictIsingStatement`: the binary gadgets contain a strict Ising
  interaction `c ∏ⱼ rⱼ^[xⱼ ≠ yⱼ]` with `0 < rⱼ < 1`. Under nonhardness the
  frame theorem (Lemma 21.5) then supplies the tie classes and the
  tied frame.

The access predicates (`HolantAccess`, `AtomAccessTo`, `BaseAccessTo`,
`BalancedAccessTo`) state reductions to the plane Holant problem of any
target palette. At a Pl-GH host they are the access statements of the
hardness proofs (`Cycles.BaseAccess`, `Moments.AtomAccess`,
`Sorted.PaletteAccess`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.Standalone.CSPHard

open SymPlGH.Hardness.Sorted SymPlGH.Hardness.Sorted.Cycles
open SymPlGH.Statement SymPlGH.Reduction.Exact
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.IsingProbes
open PlanarHom.Boolean (Cube)
open scoped ComplexConjugate

variable {e d : ℕ}

/-! ### The problem -/

/-- The ternary equality on `d` colours. -/
def eqSig (K : Type) [Field K] (d : ℕ) : SymPlGH.Statement.Signature K d :=
  ⟨3, fun a => if a 0 = a 1 ∧ a 1 = a 2 then 1 else 0⟩

/-- The palette of `Pl-#CSP(atoms)` in edge language: the atoms and the
ternary equality on the left, the binary identity on the right. -/
def cspPalette {K : Type} [Field K] (atoms : List (SymPlGH.Statement.Signature K d))
    : Palette K d :=
  ⟨atoms ++ [eqSig K d], [Extract.idSig K d]⟩

/-- **The planar #CSP of a finite signature set** over an exact field, as a
plane Holant problem. -/
def cspPresentation (F : ExactFieldPresentation)
    (atoms : List (SymPlGH.Statement.Signature F.K d)) :
    Presentation d :=
  exactPresentation F (cspPalette atoms)

/-- The atoms as complex tensors on the cube, by arity. -/
def atomTensors (F : ExactFieldPresentation) (cube : Fin d ≃ Cube e)
    (atoms : List (SymPlGH.Statement.Signature F.K d)) : ℕ → Set (Cycles.Tensor e) :=
  fun n => {f | ∃ σ ∈ atoms, σ.arity = n ∧ f = signatureTensor F.complexEmbedding cube σ}

/-- The signature set is closed under conjugate reflection: the conjugate of
each atom with its legs in reversed order is an atom. -/
def MirrorClosed (F : ExactFieldPresentation) (cube : Fin d ≃ Cube e)
    (atoms : List (SymPlGH.Statement.Signature F.K d)) : Prop :=
  ∀ {n : ℕ} {f : Cycles.Tensor e}, f ∈ atomTensors F cube atoms n →
    mirrorT f ∈ atomTensors F cube atoms n

/-! ### Access to a target plane Holant problem -/

/-- The plane Holant problem of `P` is evaluated by one costed finite query
of the plane Holant problem of `T`. -/
def HolantAccess {d' : ℕ} (T : Presentation d') (P : Presentation d) : Prop :=
  Nonempty (StructuredFiniteQuery (SymPlGH.Bridge.planeInputBitEncoding P)
    (SymPlGH.Bridge.planeInputBitEncoding T)
    (SymPlGH.Bridge.valueBitEncoding P) (SymPlGH.Bridge.valueBitEncoding T)
    (SymPlGH.Bridge.planarHolantTarget P) (SymPlGH.Bridge.planarHolantTarget T))

/-- **Atom access to `T`**: every finite palette over `F` with atoms, their
conjugate mirrors, `eq3` and the zero binary on the left (read through the
complex embedding on the cube colours) and the identity on the right has
access to `T`. -/
def AtomAccessTo {d' : ℕ} (T : Presentation d') (F : ExactFieldPresentation)
    (pal : ℕ → Set (Cycles.Tensor e)) (cube : Fin d ≃ Cube e) : Prop :=
  ∀ pal' : Palette F.K d,
    (∀ σ ∈ pal'.left, ∃ f : Cycles.Tensor e, AtomTensor pal σ.arity f ∧
      ∀ l : List (Cube e), l.length = σ.arity → f l = signatureTensor F.complexEmbedding cube σ l) →
    (∀ σ ∈ pal'.right, ∃ h : σ.arity = 2,
      ∀ x, σ.table x = if x ⟨0, by omega⟩ = x ⟨1, by omega⟩ then 1 else 0) →
    HolantAccess T (exactPresentation F pal')

/-- **Base access to `T`**: as `AtomAccessTo`, with every tied frame edge with
weights in the coefficient field among the left signatures. -/
def BaseAccessTo {d' : ℕ} (T : Presentation d') {G : Type} (group : Fin e → G)
    (F : ExactFieldPresentation) (pal : ℕ → Set (Cycles.Tensor e)) (cube : Fin d ≃ Cube e) : Prop :=
  ∀ pal' : Palette F.K d,
    (∀ σ ∈ pal'.left, ∃ f : Cycles.Tensor e, BaseTensor group
      F.complexEmbedding.fieldRange pal σ.arity f ∧
      ∀ l : List (Cube e), l.length = σ.arity → f l = signatureTensor F.complexEmbedding cube σ l) →
    (∀ σ ∈ pal'.right, ∃ h : σ.arity = 2,
      ∀ x, σ.table x = if x ⟨0, by omega⟩ = x ⟨1, by omega⟩ then 1 else 0) →
    HolantAccess T (exactPresentation F pal')

open PlanarCounting.Statement SymPlGH.GHStatement PlanarHom.Complexity
  PlanarHom.Complexity.MixedCode in
/-- Balanced plane graphs over the binary palette `M` on the cube, with
charges `charge`, are evaluated by one costed finite query of the plane
Holant problem of `T`. -/
def BalancedAccessTo {d' b : ℕ} (T : SymPlGH.Statement.Presentation d') (F : ExactFieldPresentation)
    (M : Fin b → CubeMatrix e F.K) (charge : Fin b → ℤ) : Prop :=
  Nonempty (StructuredFiniteQuery
    (SymPlGH.BitEncoding.restrict encoding.toFinEncoding (BalancedPlaneValid charge))
    (SymPlGH.Bridge.planeInputBitEncoding T) (numberFieldEncoding F.planarHomBasis).toFinEncoding
    (SymPlGH.Bridge.valueBitEncoding T)
    (fun g : {g // BalancedPlaneValid charge g} =>
      totalEvaluation M (fun l : Fin 0 => l.elim0) (fun _ => 1) g.val)
    (SymPlGH.Bridge.planarHolantTarget T))

/-! ### The conclusion -/

/-- **Cycles (1) with the parity**: every nonzero gadget of positive arity has
a Hadamard transform of matchgate product form over the tie classes,
supported on the tuples of one sum `ε`, a label constant on tie classes. -/
def MatchgateProducts {G : Type} (group : Fin e → G) (S : Subfield ℂ)
    (pal : ℕ → Set (Cycles.Tensor e)) :
    Prop :=
  ∀ {n : ℕ} {f : Cycles.Tensor e}, GenMem group S pal (n + 1) f →
    (∃ x : Fin (n + 1) → Cube e, f (List.ofFn x) ≠ 0) →
    ProdMG group (n + 1) (fun as => walshL as f) ∧
      ∃ ε : Cube e, IsConst group ε ∧ ∀ as : List (Cube e), as.length = n + 1 →
        walshL as f ≠ 0 → listSum as = ε

/-! ### The theorems -/

/-- **Planar #CSP on a cube with a tied Ising frame** (Theorem 27.1, hard side).
For a finite signature set on `𝔽₂ᵉ`, `e ≥ 1`, over an exact field closed
under conjugation, closed under conjugate reflection, whose frame of binary
gadgets is the tied Ising family with tie classes `grp`: if `Pl-#CSP(atoms)`
is not #P-hard, every nonzero gadget is a matchgate product over the tie
classes. -/
def TiedFrameStatement : Prop :=
  ∀ (F : ExactFieldPresentation) {e d m : ℕ} (cube : Fin d ≃ Cube e) (grp : Fin e → Fin m)
    (atoms : List (SymPlGH.Statement.Signature F.K d)), 0 < e →
    (∀ z ∈ coeffField F, conj z ∈ coeffField F) → MirrorClosed F cube atoms →
    ∀ frame : TiedBinaryFrame grp F.K, frame.matrices = frameZero F (atomTensors F cube atoms) →
    ¬ SymPlGH.Statement.IsTuringHard (cspPresentation F atoms) →
    MatchgateProducts grp (coeffField F) (atomTensors F cube atoms)

/-- **Planar #CSP on a cube with tied Ising interactions** (Theorem 27.1 and Lemma 21.5, hard side).
For a finite signature set on `𝔽₂ᵉ`, `e ≥ 1`, over an
exact field closed under conjugation, closed under conjugate reflection,
whose binary gadgets contain a strict Ising interaction
`c ∏ⱼ rⱼ^[xⱼ ≠ yⱼ]` (`c ≠ 0`, `0 < rⱼ < 1`): if `Pl-#CSP(atoms)` is not
#P-hard, there are tie classes `grp` of the bits whose tied Ising family is
the frame of the binary gadgets, and every nonzero gadget is a matchgate
product over these tie classes. -/
def StrictIsingStatement : Prop :=
  ∀ (F : ExactFieldPresentation) {e d : ℕ} (cube : Fin d ≃ Cube e)
    (atoms : List (SymPlGH.Statement.Signature F.K d)), 0 < e →
    (∀ z ∈ coeffField F, conj z ∈ coeffField F) → MirrorClosed F cube atoms →
    (∃ f : Cycles.Tensor e, GenPal (coeffField F) (atomTensors F cube atoms) 2 f ∧
      ∃ (c : ℂ) (r : Fin e → ℝ), c ∈ coeffField F ∧ c ≠ 0 ∧ (∀ j, 0 < r j ∧ r j < 1) ∧
        ∀ x y : Cube e, f [x, y] = c * (PlanarHom.Boolean.tensor r x y : ℂ)) →
    ¬ SymPlGH.Statement.IsTuringHard (cspPresentation F atoms) →
    ∃ (m : ℕ) (grp : Fin e → Fin m) (frame : TiedBinaryFrame grp F.K),
      Function.Surjective grp ∧ frame.matrices = frameZero F (atomTensors F cube atoms) ∧
        MatchgateProducts grp (coeffField F) (atomTensors F cube atoms)

end SymPlGH.Paper.Standalone.CSPHard
