module

public import SymPlGH.Even.Direct.LabelsCoveredReads
public import SymPlGH.Even.Direct.OwnerMarksCut

/-!
# The labels read at the nodes of a state are covered by starts

Lemma 14.34.

Every node lists, among its starts, the reads of the strand starts read at its ports, whatever the offset of their
variables (`readsMarks_label_mem`). So the labels read by the carried positions at the ports of a coupon node and by
the read layers of every node are covered by starts of some node (`portEntry_covered`, `readsEntry_covered`), and the
labels read at the nodes of a state are covered by starts as soon as those read by the carried positions of the owner
recipes are (`labelsCovered_of_owners`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation} {R : RecordDatum L}

/-- The labels of the reads of a row do not depend on the offset of their variables. -/
theorem readsMarks_fst (P : DecoProgram) (endOf : ℕ → Bool) (row : List (ℕ × Bool)) :
    ∀ (n n' : ℕ) (pieces : List (StrandStart × (ℕ × ℕ × ℕ))),
      (readsMarks P endOf row n pieces).map Prod.fst = (readsMarks P endOf row n' pieces).map Prod.fst
  | _, _, [] => rfl
  | n, n', st :: rest => by
      simp only [readsMarks]
      split_ifs
      · simp only [List.map_cons]
        rw [readsMarks_fst P endOf row (n + 1) (n' + 1) rest]
      · exact readsMarks_fst P endOf row n n' rest

section Nodes

variable {K : Type} [Field K] [StarRing K]
  (X : CompressedExpansion R.signature) (NT : NodeTables R.signature) (T : ReplayTable K)
  (progOf : MacroState → DecoProgram) (raOf : MacroState → ℕ → ℕ)
  (cutsAtOf : MacroState → ℕ → List (ℕ × ℕ × ℕ × ℕ))
  (segsAt : MacroState → ℕ → List (ℕ × Bool × Bool × ℕ)) (cwOf cvOf : MacroState → MacroVertex → ℕ → List AccTerm)
  (rdOf : MacroState → ℕ × Bool → List Bool) (memOf : MacroState → MacroVertex → ℕ × Bool × Bool × ℕ → AccTerm)

/-- **Every node lists the reads of the strand starts read at its ports among its starts**, at any offset of their
variables. -/
theorem readsMarks_label_mem (p : MacroState) (v : MacroVertex) (n : ℕ) {m : (ℕ × ℕ) × ℕ}
    (hm : m ∈ readsMarks (compressDeco progOf wrapperAddr p) (readEnd (compressDeco progOf wrapperAddr p)) v.2 n
      (startPieces progOf wrapperAddr p)) :
    ∃ s ∈ (nodeMarksOfF NT T progOf wrapperAddr raOf cutsAtOf segsAt memOf p v).1, s.1 = m.1 := by
  have key : ∀ n', m.1 ∈ (readsMarks (compressDeco progOf wrapperAddr p) (readEnd (compressDeco progOf wrapperAddr p))
      v.2 n' (startPieces progOf wrapperAddr p)).map Prod.fst := by
    intro n'
    rw [← readsMarks_fst _ _ _ n n']
    exact List.mem_map_of_mem hm
  obtain ⟨kind, row⟩ := v
  cases kind with
  | inl l =>
    simp only [nodeMarksOfF, nodeMarksOf]
    split_ifs
    · obtain ⟨s, hs, hsl⟩ := List.mem_map.mp (key _)
      exact ⟨s, hs, hsl⟩
    · simp only [couponNodeMarks]
      obtain ⟨s, hs, hsl⟩ := List.mem_map.mp (key _)
      exact ⟨s, List.mem_append_right _ hs, hsl⟩
  | inr recipe =>
    simp only [nodeMarksOfF, ownerMarksF]
    obtain ⟨s, hs, hsl⟩ := List.mem_map.mp (key _)
    exact ⟨s, List.mem_append_right _ hs, hsl⟩

/-- **The labels read at the nodes of a state are covered by starts once those read at its owner recipes are**
(Lemma 14.34): the carried positions at the ports of a coupon node and those of the read layers read letters
of the ports, whose labels are read at the nodes, when the decorated program of the state extends that of its ribbons,
the segments of every ribbon spell its word, both ends of every ribbon are ports and the replay reproduces the
drawing. -/
theorem labelsCovered_of_owners (hprog : ∀ p, ∃ more, progOf p = ribbonProgram p ++ more) {p : MacroState}
    (hhist : p.StartsHistory) (hopp : p.1.OppositeEnds) (hports : ∀ v ∈ p.1.2.2, ∀ q ∈ v.2, q.1 ∈ p.1.2.1.map Prod.fst)
    (hseg : ∀ v ∈ p.1.2.2, ∀ q ∈ v.2, segDecoWord (compressDeco progOf wrapperAddr p) (segsAt p (wrapperAddr p q.1)) =
      (compressDeco progOf wrapperAddr p).word (wrapperAddr p q.1))
    (howners : ∀ v ∈ p.1.2.2, ∀ recipe, v.1 = .inr recipe →
      ∀ e ∈ passCarried NT (compressWords progOf wrapperAddr p) (raOf p) (cutsAtOf p) (segsAt p) (cwOf p v) (cvOf p v)
        (compressDeco progOf wrapperAddr p) recipe 0 0 [],
      ∀ t', (decoWordAt (compressDeco progOf wrapperAddr p) e.2.1.1 e.2.1.2.2)[e.2.1.2.1]? = some t' →
        ∃ v' ∈ p.1.2.2, ∃ s ∈ (nodeMarksOfF NT T progOf wrapperAddr raOf cutsAtOf segsAt memOf p v').1, s.1 = t'.2.1) :
    LabelsCovered (compressDeco progOf wrapperAddr p)
      (nodeCarriedOf X NT T progOf wrapperAddr raOf cutsAtOf segsAt cwOf cvOf rdOf)
      (nodeMarksOfF NT T progOf wrapperAddr raOf cutsAtOf segsAt memOf) p := by
  intro v hv e he t' ht
  -- a read covered at some node lifts to its starts
  have lift : (∃ v' ∈ p.1.2.2, ∃ m ∈ readsMarks (compressDeco progOf wrapperAddr p)
      (readEnd (compressDeco progOf wrapperAddr p)) v'.2 0 (startPieces progOf wrapperAddr p), m.1 = t'.2.1) →
      ∃ v' ∈ p.1.2.2, ∃ s ∈ (nodeMarksOfF NT T progOf wrapperAddr raOf cutsAtOf segsAt memOf p v').1, s.1 = t'.2.1 := by
    rintro ⟨v', hv', m, hm, hml⟩
    obtain ⟨s, hs, hsl⟩ := readsMarks_label_mem NT T progOf raOf cutsAtOf segsAt memOf p v' 0 hm
    exact ⟨v', hv', s, hs, hsl.trans hml⟩
  unfold nodeCarriedOf at he
  rcases List.mem_append.mp he with he | he
  · obtain ⟨kind, row⟩ := v
    cases kind with
    | inl l =>
      simp only at he
      exact lift (portEntry_covered hprog hhist hopp (segsAt p) (readEnd (compressDeco progOf wrapperAddr p))
        (fun _ => 0) (hports _ hv) (hseg _ hv) 1 _ he ht)
    | inr recipe =>
      simp only at he
      exact howners _ hv recipe rfl e he t' ht
  · exact lift (readsEntry_covered hprog hhist hopp (segsAt p) (readEnd (compressDeco progOf wrapperAddr p))
      (fun _ => 0) _ _ _ _ _ (hports _ hv) (hseg _ hv) _ _ _ he ht)

end Nodes

end SymPlGH.Record.Direct
