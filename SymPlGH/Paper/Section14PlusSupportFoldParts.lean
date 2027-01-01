module

public import SymPlGH.Paper.Section14PlusSupportFold

/-!
# Segments of definitions of a fold (for the proof of Lemma 14.36)

A segment of definitions of a fold of Lemma 12.9 (`FoldSegment`) is computed from the context and the index `B` at
which it starts, denotes its relations wherever the relations before `B` are those it needs (`Need`), has its unions
preserved and its fibres on label congruences, and exports named relations at indices computed by a program
(`SegNamedAt`: the relations named by an earlier segment, the need of a later one).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Problem.CaiChen SymPlGH.Evaluation.Summation
open SymPlGH.Core (LabelCongruence)

/-! ## Segments of definitions of a fold -/

section Segment

variable {Context : Type} (bits : BitEncoding Context) {q r : ℕ} (φ : Fin q → Fin q → Fin q → Fin q)
  (arity : Context → ℕ) (dom : (x : Context) → (Fin (arity x) → Fin q) → Prop)
  (lab : (x : Context) → ℕ → (Fin (arity x) → Fin q) → Fin r)

/-- **A segment of definitions of a fold**: definitions computed from the context and the index `B` at which they
start, their relations, which they denote wherever the relations before `B` satisfy `Need`, with the unions preserved
and the fibres on label congruences; and relations named by keys, at indices computed by a program. -/
structure FoldSegment (Need : (x : Context) → ℕ → (ℕ → (Fin (arity x) → Fin q) → Prop) → Prop)
    (Key : Type) (keyBits : BitEncoding Key) where
  P : Program (Context × ℕ) (FoldDefs r) (prodBitEncoding bits natBitEncoding) (foldDefsBits r)
  rel : (x : Context) → ℕ → (Fin (arity x) → Fin q) → Prop
  denote : ∀ x B (R : ℕ → (Fin (arity x) → Fin q) → Prop), Need x B R →
    (∀ k < (P.run (x, B)).length, R (B + k) = rel x k) → DenotesAt (dom x) (lab x) B (P.run (x, B)) R
  closed : ∀ x B k (h : k < (P.run (x, B)).length), (P.run (x, B))[k].2 = none → PreservesRelation φ (rel x k)
  cong : ∀ x B (R : ℕ → (Fin (arity x) → Fin q) → Prop), Need x B R →
    (∀ k < (P.run (x, B)).length, R (B + k) = rel x k) →
    ∀ k (h : k < (P.run (x, B)).length), ∀ ref ∈ (P.run (x, B))[k].2, LabelCongruence φ (R ref.1) (lab x ref.2.1)
  named : (x : Context) → Key → (Fin (arity x) → Fin q) → Prop
  idxP : Program ((Context × ℕ) × Key) ℕ (prodBitEncoding (prodBitEncoding bits natBitEncoding) keyBits)
    natBitEncoding
  idx_spec : ∀ x B k, B ≤ idxP.run ((x, B), k) ∧ idxP.run ((x, B), k) < B + (P.run (x, B)).length ∧
    rel x (idxP.run ((x, B), k) - B) = named x k

/-- **The relations named by the keys of an earlier segment**, at the indices of its program: the need of a later
segment. -/
def SegNamedAt {Key : Type} {keyBits : BitEncoding Key}
    (idxP : Program (Context × Key) ℕ (prodBitEncoding bits keyBits) natBitEncoding)
    (named : (x : Context) → Key → (Fin (arity x) → Fin q) → Prop) (x : Context) (B : ℕ)
    (R : ℕ → (Fin (arity x) → Fin q) → Prop) : Prop :=
  ∀ k, idxP.run (x, k) < B ∧ R (idxP.run (x, k)) = named x k

end Segment


end SymPlGH.Paper.Section14Record
