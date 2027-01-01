module

public import SymPlGH.Paper.Section14RecordMoveWBTermMergeLegs
public import SymPlGH.Paper.Section14RecordMoveWBTermMergeVerts
public import SymPlGH.Paper.Section14RecordMoveClearVertexTrees
public import SymPlGH.Paper.Section14RecordMoveWLPHubMerged

/-!
# The unshaded bigon on records: the chain of the deleted `P` (Theorem 14.10)

Below the root strip of the visit, the first child of the COPY vertex of the vertex of `d` is the stack on the corner
leaf of the deleted `P`; the record tree has there the chain of `P`: its crossing on the corner, or the corner alone.
The crossing reads the stack: its near side the first sides, its far side the second sides; the bare corner stands for
a stack of empty strips (`chain_sides`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack

theorem stackA_dropE : ∀ ps : StripStack, stackA (dropE ps) = stackA ps
  | [] => rfl
  | (W, a, b) :: ps => by
    unfold dropE
    rw [List.filter_cons]
    by_cases h : keepStrip (W, a, b) = true
    · rw [if_pos h]
      simp only [stackA]
      exact congrArg _ (stackA_dropE ps)
    · rw [if_neg h]
      have ha : a = [] := by
        simp only [keepStrip, Bool.not_eq_true', Bool.and_eq_false_iff, Bool.not_eq_eq_eq_not, Bool.not_false,
          List.isEmpty_iff] at h
        cases a with
        | nil => rfl
        | cons x l => simp [keepStrip] at h
      simp only [stackA, ha, List.nil_append]
      exact stackA_dropE ps

theorem stackB_dropE : ∀ ps : StripStack, stackB (dropE ps) = stackB ps
  | [] => rfl
  | (W, a, b) :: ps => by
    unfold dropE
    rw [List.filter_cons]
    by_cases h : keepStrip (W, a, b) = true
    · rw [if_pos h]
      simp only [stackB]
      exact congrArg (· ++ b) (stackB_dropE ps)
    · rw [if_neg h]
      have hb : b = [] := by
        cases b with
        | nil => rfl
        | cons x l => simp [keepStrip] at h
      simp only [stackB, hb, List.append_nil]
      exact stackB_dropE ps

/-- **The chain of the deleted `P` reads the stack on its corner**: below the root crossing `ρ` reading the root
strip, the first child of the record tree is the crossing of `P` on its corner, whose sides are the sides of the
stack, or the corner alone, when the stack has empty sides. -/
theorem chain_sides {ws : WordProgram} {nm : Naming} {ρ : Option (ℕ × ℕ × Bool)} {W : Word} {a b : List ℕ}
    {ps : StripStack} {k : ℕ} {Tr : CForest} {body Ar : RTree} {rest : RForest} {kN : ℕ}
    (hroot : MergeRootOK ws nm ρ W a b) (hbody : body = .equality (.cons Ar rest) ∨ body = Ar)
    (hAr : Ar.chainTo kN = true)
    (h : CTree.Merged ((wrapRoot ρ body).toCTree ws nm) (CTree.strip W a b (.copy (.cons (stackOn ps (.leaf k)) Tr))).clean) :
    (∃ κ p inv, Ar = .crossing κ p inv (.corner kN) ∧
      stackA ps = names nm κ nearSide 0 (crossWord ws p inv).length ∧
      stackB ps = names nm κ farSide 0 (crossWord ws p inv).length) ∨
    (Ar = .corner kN ∧ stackA ps = [] ∧ stackB ps = []) := by
  have hb := merged_body_of_root hroot (fun e => CTree.clean_strip_ne _ e) h
  have hc := merged_chain hAr hbody (clean_stackOn_leaf_ne_copy k ps) hb
  have hAc : (stackOn ps (.leaf k)).clean = stackOn (dropE ps) (.leaf k) := by
    rw [← stackOn_open, clean_stackOn, stackOn_open]
    rfl
  rw [hAc] at hc
  match Ar, hAr, hc with
  | .corner c, hAr, hc =>
    simp only [RTree.chainTo, decide_eq_true_eq] at hAr
    subst hAr
    have := merged_leaf_inv hc
    have hP : dropE ps = [] := by
      cases hP : dropE ps with
      | nil => rfl
      | cons x P => rw [hP] at this; obtain ⟨W, a, b⟩ := x; simp [stackOn] at this
    refine Or.inr ⟨rfl, ?_, ?_⟩
    · rw [← stackA_dropE, hP]; rfl
    · rw [← stackB_dropE, hP]; rfl
  | .crossing κ p inv (.corner c), hAr, hc =>
    simp only [RTree.chainTo, decide_eq_true_eq] at hAr
    subst hAr
    simp only [RTree.toCTree] at hc
    obtain ⟨P, C, e, -, ea, eb, -, -, hm⟩ := merged_strip_inv hc
    rw [merged_leaf_inv hm] at e
    have hP := (stackOn_leaf_inj e).1
    refine Or.inl ⟨κ, p, inv, rfl, ?_, ?_⟩
    · rw [← stackA_dropE, hP, ea]
    · rw [← stackB_dropE, hP, eb]

end SymPlGH.Paper.Section14Record
