module

public import SymPlGH.Paper.Section14PlusSupportFoldParts
public import SymPlGH.Paper.Section14PlusFoldEnvDiscs

/-!
# From segments of definitions to the facts of the list of the fold over the discs (proof of Lemma 14.36)

A segment of definitions (`FoldSegment`) placed at an index `B` of the list of the fold, with the relations of the
list at its indices its own relations and the relations before `B` those it needs, gives the facts of that part of the
list: it denotes the relations of the list, its unions are preserved and its fibres are taken of label congruences
(`FoldSegment.facts_at`). At the programs of the fold over the discs (`PlusDiscFoldPrograms`) this gives the fields
`denCls`, `closedCls`, `congCls` of `PlusDiscFoldFacts` from a segment at the second part (`FoldSegment.cls_facts`) and
`denDisc`, `closedDisc`, `congDisc` from a segment at the third part (`FoldSegment.disc_facts`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Problem.CaiChen SymPlGH.Evaluation.Summation
open SymPlGH.Evaluation.Odd.Record
open SymPlGH.Core (LabelCongruence)

variable {Context : Type} {bits : BitEncoding Context} {q r : ℕ} {φ : Fin q → Fin q → Fin q → Fin q}
  {arity : Context → ℕ} {dom : (x : Context) → (Fin (arity x) → Fin q) → Prop}
  {lab : (x : Context) → ℕ → (Fin (arity x) → Fin q) → Fin r}
  {Need : (x : Context) → ℕ → (ℕ → (Fin (arity x) → Fin q) → Prop) → Prop} {Key : Type} {keyBits : BitEncoding Key}

/-- **A segment placed at an index gives the facts of its part of the list**: when the part is the segment at `B`,
the relations of the list at its indices are those of the segment, and the relations before `B` are those it needs, the
part denotes the relations of the list at `B`, its unions are preserved and its fibres are taken of label
congruences. -/
theorem FoldSegment.facts_at (Sg : FoldSegment bits φ arity dom lab Need Key keyBits) (x : Context) (B : ℕ)
    (l : FoldDefs r) (hl : l = Sg.P.run (x, B)) (R : ℕ → (Fin (arity x) → Fin q) → Prop) (hN : Need x B R)
    (hR : ∀ k < l.length, R (B + k) = Sg.rel x k) :
    DenotesAt (dom x) (lab x) B l R ∧
      (∀ i (h : i < l.length), l[i].2 = none → PreservesRelation φ (R (B + i))) ∧
      (∀ i (h : i < l.length), ∀ ref ∈ l[i].2, LabelCongruence φ (R ref.1) (lab x ref.2.1)) := by
  subst hl
  refine ⟨Sg.denote x B R hN hR, fun i h hn => ?_, Sg.cong x B R hN hR⟩
  rw [hR i h]
  exact Sg.closed x B i h hn

variable {E : Type} {eE : BitEncoding E}

/-- **A segment at the second part** gives the fields `denCls`, `closedCls`, `congCls` of the facts of the list. -/
theorem FoldSegment.cls_facts (P : PlusDiscFoldPrograms bits r eE) (Sg : FoldSegment bits φ arity dom lab Need Key keyBits)
    (hP : ∀ x B, P.clsP.run (P.envProgram.run x, B) = Sg.P.run (x, B))
    (rel : (x : Context) → ℕ → (Fin (arity x) → Fin q) → Prop)
    (hN : ∀ x, Need x (P.segLab x).length (rel x))
    (hR : ∀ x, ∀ k < (P.segCls x).length, rel x ((P.segLab x).length + k) = Sg.rel x k) :
    (∀ x, DenotesAt (dom x) (lab x) (P.segLab x).length (P.segCls x) (rel x)) ∧
      (∀ x i (h : i < (P.segCls x).length), (P.segCls x)[i].2 = none →
        PreservesRelation φ (rel x ((P.segLab x).length + i))) ∧
      (∀ x i (h : i < (P.segCls x).length), ∀ ref ∈ (P.segCls x)[i].2, LabelCongruence φ (rel x ref.1) (lab x ref.2.1)) :=
  ⟨fun x => (Sg.facts_at x _ _ (hP x _) (rel x) (hN x) (hR x)).1,
    fun x => (Sg.facts_at x _ _ (hP x _) (rel x) (hN x) (hR x)).2.1,
    fun x => (Sg.facts_at x _ _ (hP x _) (rel x) (hN x) (hR x)).2.2⟩

/-- **A segment at the third part** gives the fields `denDisc`, `closedDisc`, `congDisc` of the facts of the list. -/
theorem FoldSegment.disc_facts (P : PlusDiscFoldPrograms bits r eE)
    (Sg : FoldSegment bits φ arity dom lab Need Key keyBits)
    (hP : ∀ x B, P.discP.run (P.envProgram.run x, B) = Sg.P.run (x, B))
    (rel : (x : Context) → ℕ → (Fin (arity x) → Fin q) → Prop)
    (hN : ∀ x, Need x ((P.segLab x).length + (P.segCls x).length) (rel x))
    (hR : ∀ x, ∀ k < (P.segDisc x).length,
      rel x ((P.segLab x).length + (P.segCls x).length + k) = Sg.rel x k) :
    (∀ x, DenotesAt (dom x) (lab x) ((P.segLab x).length + (P.segCls x).length) (P.segDisc x) (rel x)) ∧
      (∀ x i (h : i < (P.segDisc x).length), (P.segDisc x)[i].2 = none →
        PreservesRelation φ (rel x ((P.segLab x).length + (P.segCls x).length + i))) ∧
      (∀ x i (h : i < (P.segDisc x).length), ∀ ref ∈ (P.segDisc x)[i].2,
        LabelCongruence φ (rel x ref.1) (lab x ref.2.1)) :=
  ⟨fun x => (Sg.facts_at x _ _ (hP x _) (rel x) (hN x) (hR x)).1,
    fun x => (Sg.facts_at x _ _ (hP x _) (rel x) (hN x) (hR x)).2.1,
    fun x => (Sg.facts_at x _ _ (hP x _) (rel x) (hN x) (hR x)).2.2⟩

end SymPlGH.Paper.Section14Record
