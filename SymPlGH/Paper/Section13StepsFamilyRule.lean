module

public import SymPlGH.Evaluation.Frames.CodeFamily
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# Several label wires: the statement (Lemma 13.17)

Let `L_s`, `s : σ`, be label wires with label sets `X s`, identified with `ℂ^{X s}` by their bases. A
string of these wires is a list `u : List σ` of kinds; its space has the basis of the label strings
`KindStr X u`. The *diagrams of the sets `X s`* are the linear combinations of the maps between the
strings built from the copying tensors `cp_s`, the vectors `1_s` of the standard bases, their
adjoints, and the exchanges of two factors of any kinds (`famDiagrams`, the span of the values with the
exchange of the formal diagrams `WireDiagram`); the basis vectors of the labels in a set `S s` may be
added to the generators.

`FamRuleStatement S P` is the statement of Lemma 13.17 for passages `P s t` of `L_s` through `L_t`: there
is one linear map `Φ` from the diagrams to the maps between the strings of the same kinds that
respects composition, juxtaposition and adjoints, carries the copying tensors, the vectors `1_s` and
the basis vectors in `S` to themselves and the exchange of a factor of the kind `s` with one of the
kind `t` to `P s t` (`FamIsRule`); it is injective, preserves `tr(f^* g)`, so that a linear relation
holds among diagrams iff it holds among their images, and its values are linear combinations of
realisable maps when the generators and the passages are realisable.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.StepsFamilyRule

open Matrix
open scoped Matrix Kronecker

variable {σ : Type} [DecidableEq σ] (X : σ → Type) [∀ s, Fintype (X s)] [∀ s, DecidableEq (X s)]

/-- The label strings of a string of kinds. -/
def KindStr : List σ → Type
  | [] => Unit
  | s :: u => X s × KindStr u

instance instFintypeStr : ∀ u : List σ, Fintype (KindStr X u)
  | [] => inferInstanceAs (Fintype Unit)
  | s :: u => @instFintypeProd _ _ _ (instFintypeStr u)

instance instDecEqStr : ∀ u : List σ, DecidableEq (KindStr X u)
  | [] => inferInstanceAs (DecidableEq Unit)
  | s :: u => @instDecidableEqProd _ _ _ (instDecEqStr u)

/-- A string of the concatenated kinds is a pair of strings. -/
def strAppend : ∀ u u' : List σ, KindStr X (u ++ u') ≃ KindStr X u × KindStr X u'
  | [], _ => (Equiv.uniqueProd _ Unit).symm
  | s :: u, u' => (Equiv.prodCongr (Equiv.refl (X s)) (strAppend u u')).trans
      (Equiv.prodAssoc (X s) (KindStr X u) (KindStr X u')).symm

/-- A map between strings of the kinds `u` and `v`. -/
abbrev SMat (v u : List σ) := Matrix (KindStr X v) (KindStr X u) ℂ

variable {X}

/-- **Juxtaposition** of two maps between strings. -/
def sjuxt {u v u' v' : List σ} (A : SMat X v u) (B : SMat X v' u') : SMat X (v ++ v') (u ++ u') :=
  Matrix.of fun y x => A (strAppend X v v' y).1 (strAppend X u u' x).1 *
    B (strAppend X v v' y).2 (strAppend X u u' x).2

variable (X)

/-- The copying tensor `cp_s : L_s → L_s ⊗ L_s`. -/
def scp (s : σ) : SMat X [s, s] [s] :=
  Matrix.of fun y x => if y.1 = x.1 ∧ y.2.1 = x.1 then 1 else 0

/-- The vector `1_s = ∑_a e_a`. -/
def sones (s : σ) : SMat X [s] [] := Matrix.of fun _ _ => 1

/-- The basis vector `e_a` of `L_s`. -/
def sbasis (s : σ) (a : X s) : SMat X [s] [] := Matrix.of fun y _ => if y.1 = a then 1 else 0

/-- A map of two factors of the kinds `s, t` to the kinds `t, s`, from a passage matrix. -/
def spass (s t : σ) (P : Matrix (X t × X s) (X s × X t) ℂ) : SMat X [t, s] [s, t] :=
  Matrix.of fun y x => P (y.1, y.2.1) (x.1, x.2.1)

/-- The exchange `e_a ⊗ e_b ↦ e_b ⊗ e_a` of a factor of the kind `s` with one of the kind `t`. -/
def sexch (s t : σ) : Matrix (X t × X s) (X s × X t) ℂ :=
  Matrix.of fun y x => if y.1 = x.2 ∧ y.2 = x.1 then 1 else 0

/-- **The generators of the diagrams**: the copying tensors, the vectors `1_s`, their adjoints, the
exchanges of two factors of any kinds, and the basis vectors of the labels in `S s` with their
adjoints. -/
inductive FamGen (S : ∀ s, Set (X s)) : List σ → List σ → Type
  | cp (s : σ) : FamGen S [s] [s, s]
  | cpAdj (s : σ) : FamGen S [s, s] [s]
  | ones (s : σ) : FamGen S [] [s]
  | onesAdj (s : σ) : FamGen S [s] []
  | swap (s t : σ) : FamGen S [s, t] [t, s]
  | basis (s : σ) (a : X s) (ha : a ∈ S s) : FamGen S [] [s]
  | basisAdj (s : σ) (a : X s) (ha : a ∈ S s) : FamGen S [s] []

variable {X}

/-- The value of a generator, with `P s t` for the exchange of the kinds `s, t`. -/
def famGenVal {S : ∀ s, Set (X s)} (P : ∀ s t, Matrix (X t × X s) (X s × X t) ℂ) :
    {u v : List σ} → FamGen X S u v → SMat X v u
  | _, _, .cp s => scp X s
  | _, _, .cpAdj s => (scp X s)ᴴ
  | _, _, .ones s => sones X s
  | _, _, .onesAdj s => (sones X s)ᴴ
  | _, _, .swap s t => spass X s t (P s t)
  | _, _, .basis s a _ => sbasis X s a
  | _, _, .basisAdj s a _ => (sbasis X s a)ᴴ

variable (X)

/-- **The formal diagrams**: expressions in the generators built by composition and juxtaposition. -/
inductive WireDiagram (S : ∀ s, Set (X s)) : List σ → List σ → Type
  | id (u : List σ) : WireDiagram S u u
  | gen {u v : List σ} (g : FamGen X S u v) : WireDiagram S u v
  | comp {u v w : List σ} (f : WireDiagram S u v) (g : WireDiagram S v w) : WireDiagram S u w
  | tensor {u v u' v' : List σ} (f : WireDiagram S u v) (g : WireDiagram S u' v') :
      WireDiagram S (u ++ u') (v ++ v')

variable {X}

/-- The value of a formal diagram, with `P s t` for the exchange of the kinds `s, t`. -/
def WireDiagram.eval {S : ∀ s, Set (X s)} (P : ∀ s t, Matrix (X t × X s) (X s × X t) ℂ) :
    {u v : List σ} → WireDiagram X S u v → SMat X v u
  | _, _, .id _ => 1
  | _, _, .gen g => famGenVal P g
  | _, _, .comp f g => WireDiagram.eval P g * WireDiagram.eval P f
  | _, _, .tensor f g => sjuxt (WireDiagram.eval P f) (WireDiagram.eval P g)

variable (X)

/-- **The diagrams of the sets `X s`** from the strings of the kinds `u` to those of the kinds `v`: the
linear combinations of the values with the exchanges of the formal diagrams. -/
def famDiagrams (S : ∀ s, Set (X s)) (u v : List σ) : Submodule ℂ (SMat X v u) :=
  Submodule.span ℂ (Set.range fun t : WireDiagram X S u v => t.eval (sexch X))

/-- **The properties of the rule**: `Φ` respects composition, juxtaposition and adjoints, carries the
copying tensors, the vectors `1_s` and the basis vectors in `S` to themselves, and the exchange of
the kinds `s, t` to the passage `P s t`. -/
structure FamIsRule (S : ∀ s, Set (X s)) (P : ∀ s t, Matrix (X t × X s) (X s × X t) ℂ)
    (Φ : ∀ u v : List σ, famDiagrams X S u v →ₗ[ℂ] SMat X v u) : Prop where
  one : ∀ u (h : (1 : SMat X u u) ∈ famDiagrams X S u u), Φ u u ⟨1, h⟩ = 1
  mul : ∀ {u v w : List σ} (A : famDiagrams X S v w) (B : famDiagrams X S u v)
    (h : A.1 * B.1 ∈ famDiagrams X S u w), Φ u w ⟨A.1 * B.1, h⟩ = Φ v w A * Φ u v B
  juxt : ∀ {u v u' v' : List σ} (A : famDiagrams X S u v) (B : famDiagrams X S u' v')
    (h : sjuxt A.1 B.1 ∈ famDiagrams X S (u ++ u') (v ++ v')),
    Φ (u ++ u') (v ++ v') ⟨sjuxt A.1 B.1, h⟩ = sjuxt (Φ u v A) (Φ u' v' B)
  adjoint : ∀ {u v : List σ} (A : famDiagrams X S u v) (h : A.1ᴴ ∈ famDiagrams X S v u),
    Φ v u ⟨A.1ᴴ, h⟩ = (Φ u v A)ᴴ
  copy : ∀ s (h : scp X s ∈ famDiagrams X S [s] [s, s]), Φ [s] [s, s] ⟨scp X s, h⟩ = scp X s
  ones : ∀ s (h : sones X s ∈ famDiagrams X S [] [s]), Φ [] [s] ⟨sones X s, h⟩ = sones X s
  exchange : ∀ s t (h : spass X s t (sexch X s t) ∈ famDiagrams X S [s, t] [t, s]),
    Φ [s, t] [t, s] ⟨spass X s t (sexch X s t), h⟩ = spass X s t (P s t)
  basis : ∀ s (a : X s), a ∈ S s → ∀ (h : sbasis X s a ∈ famDiagrams X S [] [s]),
    Φ [] [s] ⟨sbasis X s a, h⟩ = sbasis X s a

/-- **Realisable maps** between strings: a class of maps containing the identities and closed under
composition, juxtaposition and adjoints. -/
structure FamRealisable where
  mem : ∀ {v u : List σ}, SMat X v u → Prop
  one_mem : ∀ u, mem (1 : SMat X u u)
  mul_mem : ∀ {u v w : List σ} {A : SMat X w v} {B : SMat X v u}, mem A → mem B → mem (A * B)
  juxt_mem : ∀ {u v u' v' : List σ} {A : SMat X v u} {B : SMat X v' u'}, mem A → mem B →
    mem (sjuxt A B)
  adjoint_mem : ∀ {u v : List σ} {A : SMat X v u}, mem A → mem Aᴴ

/-- **The statement of Lemma 13.17** for passages `P s t` and the basis vectors of the labels in `S s`
among the generators. -/
def FamRuleStatement (S : ∀ s, Set (X s)) (P : ∀ s t, Matrix (X t × X s) (X s × X t) ℂ) : Prop :=
  ∃ Φ : ∀ u v : List σ, famDiagrams X S u v →ₗ[ℂ] SMat X v u,
    FamIsRule X S P Φ ∧ (∀ Ψ, FamIsRule X S P Ψ → Ψ = Φ) ∧
    (∀ u v, Function.Injective (Φ u v)) ∧
    (∀ u v (A B : famDiagrams X S u v),
      ((Φ u v A)ᴴ * Φ u v B).trace = ((A : SMat X v u)ᴴ * (B : SMat X v u)).trace) ∧
    (∀ u v {ι : Type} (w : Finset ι) (c : ι → ℂ) (A : ι → famDiagrams X S u v),
      ∑ i ∈ w, c i • (A i : SMat X v u) = 0 ↔ ∑ i ∈ w, c i • Φ u v (A i) = 0) ∧
    (∀ R : FamRealisable X, (∀ s, R.mem (scp X s)) → (∀ s, R.mem (sones X s)) →
      (∀ s t, R.mem (spass X s t (P s t))) → (∀ s, ∀ a ∈ S s, R.mem (sbasis X s a)) →
      ∀ u v (A : famDiagrams X S u v), Φ u v A ∈ Submodule.span ℂ {M : SMat X v u | R.mem M})

end SymPlGH.Paper.StepsFamilyRule
