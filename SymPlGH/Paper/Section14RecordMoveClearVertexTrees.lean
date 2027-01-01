module

public import SymPlGH.Paper.Section14RecordMoveClearVertex
public import SymPlGH.Paper.Section14RecordMoveM2Bridge
public import SymPlGH.Paper.Section14RecordMoveWBBareSpec

/-!
# The normal form of a cleaned tree of the state (proof of Theorem 14.10, `Clearing`)

A tree of the state without empty equality tensors has the normal form of its cleaned tree (`CTree.clean`): an
equality tensor with one further leg moves the stack to that leg in both (`pushes_clean`, `pushes_of_clean`). With the
cleaning of re-rooted trees (`CTree.clean_rerootIn`), the normal form of a re-rooted tree of the state is a normal form
of the re-rooted cleaned tree (`pushes_rerootIn_clean`), which is the tree the record describes.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Decision.Even.Open

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner

/-! ## Trees without empty equality tensors -/

mutual
/-- **A tree without empty equality tensors whose strips have one leg on each side for each letter.** -/
def CTree.Good : CTree → Prop
  | .copy cs => cs ≠ .nil ∧ CForest.Good cs
  | .strip W a b c => a.length = W.length ∧ b.length = W.length ∧ CTree.Good c
  | .decoder _ _ => True
  | .leaf _ => True

/-- A forest of good trees. -/
def CForest.Good : CForest → Prop
  | .nil => True
  | .cons t rest => CTree.Good t ∧ CForest.Good rest
end

theorem CForest.cons_ne_nil' (t : CTree) (rest : CForest) : CForest.cons t rest ≠ .nil := fun h => by cases h

mutual
/-- A good tree does not clean to an empty equality tensor. -/
theorem CTree.Good.clean_ne : ∀ {t : CTree}, t.Good → t.clean.isEmptyCopy = false
  | .copy .nil, h => absurd rfl h.1
  | .copy (.cons c rest), h => by
    have h₁ := CTree.Good.clean_ne h.2.1
    rw [CTree.clean_copy, CForest.clean_cons, h₁]
    simp only [Bool.false_eq_true, ↓reduceIte]
    unfold CForest.collapse
    split
    · next t heq =>
      obtain ⟨rfl, -⟩ := CForest.cons.inj heq
      exact h₁
    · rfl
  | .strip W a b c, h => by
    rw [CTree.clean_strip_eq]
    split_ifs
    · exact CTree.Good.clean_ne h.2.2
    · rfl
  | .decoder _ _, _ => rfl
  | .leaf _, _ => rfl
end

/-- The cleaned forest of a nonempty forest of good trees. -/
theorem CForest.Good.clean_cons (t : CTree) (rest : CForest) (h : (CForest.cons t rest).Good) :
    (CForest.cons t rest).clean = .cons t.clean rest.clean := by
  rw [CForest.clean_cons, (CTree.Good.clean_ne h.1)]
  rfl

end SymPlGH.Decision.Even.Open

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack

/-! ## Stacks without their empty strips -/

/-- A strip through a nonempty word, or with a leg. -/
def keepStrip (x : Word × List ℕ × List ℕ) : Bool := !(x.1.isEmpty && x.2.1.isEmpty && x.2.2.isEmpty)

/-- The stack without its strips through the empty word with no legs. -/
def dropE (ps : StripStack) : StripStack := ps.filter keepStrip

/-- The names of a gap at the kept strips of a stack. -/
def dropB (ps : StripStack) (block : List (List ℕ × List ℕ)) : List (List ℕ × List ℕ) :=
  ((ps.zip block).filter fun q => keepStrip q.1).map Prod.snd

theorem keepStrip_false {x : Word × List ℕ × List ℕ} : keepStrip x = false ↔ (x.1 = [] ∧ x.2.1 = [] ∧ x.2.2 = []) := by
  obtain ⟨W, a, b⟩ := x
  simp [keepStrip, List.isEmpty_iff, and_assoc]

theorem dropE_cons (x : Word × List ℕ × List ℕ) (ps : StripStack) :
    dropE (x :: ps) = if keepStrip x then x :: dropE ps else dropE ps := by
  unfold dropE
  rw [List.filter_cons]

theorem dropE_append (ps qs : StripStack) : dropE (ps ++ qs) = dropE ps ++ dropE qs := by
  unfold dropE; rw [List.filter_append]

/-- **A cleaned stack over a cleaned tree** drops the empty strips. -/
theorem clean_stackOn : ∀ (ps : StripStack) (C : CTree),
    (Decision.Even.Open.stackOn ps C).clean = Decision.Even.Open.stackOn (dropE ps) C.clean
  | [], C => rfl
  | x :: ps, C => by
    obtain ⟨W, a, b⟩ := x
    show (CTree.strip W a b (Decision.Even.Open.stackOn ps C)).clean = _
    rw [CTree.clean_strip_eq, dropE_cons, clean_stackOn ps C]
    by_cases h : W = [] ∧ a = [] ∧ b = []
    · obtain ⟨rfl, rfl, rfl⟩ := h
      simp [keepStrip]
    · rw [if_neg h]
      have hk : keepStrip (W, a, b) = true := by
        cases hh : keepStrip (W, a, b)
        · exact absurd (keepStrip_false.mp hh) h
        · rfl
      rw [if_pos hk]
      rfl

/-- The lengths of the names of a gap. -/
abbrev BlockOK (ps : StripStack) (block : List (List ℕ × List ℕ)) : Prop :=
  List.Forall₂ (fun (x : Word × List ℕ × List ℕ) (gp : List ℕ × List ℕ) =>
    gp.1.length = x.1.length ∧ gp.2.length = x.1.length) ps block

theorem dropB_facts : ∀ {ps : StripStack} {block : List (List ℕ × List ℕ)}, BlockOK ps block → SidesOK ps →
    BlockOK (dropE ps) (dropB ps block) ∧
      dropE (stackLeft ps block) = stackLeft (dropE ps) (dropB ps block) ∧
      dropE (stackRight ps block) = stackRight (dropE ps) (dropB ps block) ∧
      cupBlock (dropE ps) (dropB ps block) = cupBlock ps block
  | [], [], .nil, _ => ⟨.nil, rfl, rfl, rfl⟩
  | x :: ps, gp :: block, .cons hx hb, hs => by
    obtain ⟨W, a, b⟩ := x
    obtain ⟨u, g⟩ := gp
    have hs' : SidesOK ps := fun y hy => hs y (List.mem_cons_of_mem _ hy)
    obtain ⟨ih₁, ih₂, ih₃, ih₄⟩ := dropB_facts hb hs'
    have hab := hs (W, a, b) List.mem_cons_self
    simp only at hx hab
    have hdB : dropB ((W, a, b) :: ps) ((u, g) :: block) =
        if keepStrip (W, a, b) then (u, g) :: dropB ps block else dropB ps block := by
      unfold dropB
      simp only [List.zip_cons_cons, List.filter_cons]
      split <;> rfl
    by_cases hW : W = []
    · subst hW
      have ha : a = [] := List.length_eq_zero_iff.mp (by simpa using hab.1)
      have hb' : b = [] := List.length_eq_zero_iff.mp (by simpa using hab.2)
      have hu : u = [] := List.length_eq_zero_iff.mp (by simpa using hx.1)
      have hg : g = [] := List.length_eq_zero_iff.mp (by simpa using hx.2)
      subst ha hb' hu hg
      have hk : keepStrip (([] : Word), ([] : List ℕ), ([] : List ℕ)) = false := rfl
      rw [hdB, dropE_cons, if_neg (by simp [hk]), if_neg (by simp [hk])]
      refine ⟨ih₁, ?_, ?_, ?_⟩
      · show dropE ((([] : Word), ([] : List ℕ), ([] : List ℕ)) :: stackLeft ps block) = _
        rw [dropE_cons, if_neg (by simp [hk]), ih₂]
      · show dropE ((([] : Word), ([] : List ℕ).reverse, ([] : List ℕ)) :: stackRight ps block) = _
        rw [dropE_cons, if_neg (by simp [keepStrip]), ih₃]
      · rw [ih₄]
        simp [cupBlock]
    · have hk : keepStrip (W, a, b) = true := by
        cases hh : keepStrip (W, a, b)
        · exact absurd (keepStrip_false.mp hh).1 hW
        · rfl
      rw [hdB, dropE_cons, if_pos hk, if_pos hk]
      have hkL : keepStrip (W, a, u) = true := by
        cases hh : keepStrip (W, a, u)
        · exact absurd (keepStrip_false.mp hh).1 hW
        · rfl
      have hkR : keepStrip (W, g.reverse, b) = true := by
        cases hh : keepStrip (W, g.reverse, b)
        · exact absurd (keepStrip_false.mp hh).1 hW
        · rfl
      refine ⟨.cons hx ih₁, ?_, ?_, ?_⟩
      · show dropE ((W, a, u) :: stackLeft ps block) = (W, a, u) :: stackLeft (dropE ps) (dropB ps block)
        rw [dropE_cons, if_pos hkL, ih₂]
      · show dropE ((W, g.reverse, b) :: stackRight ps block) =
          (W, g.reverse, b) :: stackRight (dropE ps) (dropB ps block)
        rw [dropE_cons, if_pos hkR, ih₃]
      · simp only [cupBlock, List.map_cons, List.reverse_cons, List.flatten_append] at ih₄ ⊢
        rw [Prod.mk.injEq, Prod.mk.injEq] at ih₄
        rw [ih₄.1, ih₄.2.1, ih₄.2.2]

/-! ## The normal form and the cleaning -/

/-- **The normal form of a good tree, cleaned chain by chain, is one of its cleaned tree** below the stack without its
empty strips, with the same cups. -/
theorem pushes_clean : ∀ {ps : StripStack} {X : CTree} {ch : List CTree} {cu : List (Word × List ℕ × List ℕ)},
    Pushes ps X ch cu → X.Good → SidesOK ps → Pushes (dropE ps) X.clean (ch.map CTree.clean) cu := by
  intro ps X ch cu h
  induction h with
  | leaf ps k =>
    intro _ _
    simp only [List.map_cons, List.map_nil, clean_stackOn]
    exact .leaf _ k
  | decoder ps d a =>
    intro _ _
    simp only [List.map_cons, List.map_nil, clean_stackOn]
    exact .decoder _ d a
  | nil ps => intro hX; exact absurd rfl hX.1
  | strip ps S a b c chains cups _ ih =>
    intro hX hs
    have hs' : SidesOK (ps ++ [(S, a, b)]) := by
      intro y hy
      rcases List.mem_append.mp hy with hy | hy
      · exact hs y hy
      · rw [List.mem_singleton] at hy; subst hy; exact ⟨hX.1, hX.2.1⟩
    have h₁ := ih hX.2.2 hs'
    rw [dropE_append, dropE_cons] at h₁
    rw [CTree.clean_strip_eq]
    by_cases hW : S = [] ∧ a = [] ∧ b = []
    · obtain ⟨rfl, rfl, rfl⟩ := hW
      rw [if_pos ⟨rfl, rfl, rfl⟩]
      simpa [keepStrip, dropE] using h₁
    · rw [if_neg hW]
      have hk : keepStrip (S, a, b) = true := by
        cases hh : keepStrip (S, a, b)
        · exact absurd (keepStrip_false.mp hh) hW
        · rfl
      rw [if_pos hk] at h₁
      exact .strip _ S a b c.clean _ cups (by simpa [dropE] using h₁)
  | one ps c chains cups _ ih =>
    intro hX hs
    have hc : (CTree.copy (.cons c .nil)).clean = c.clean := by
      rw [CTree.clean_copy, CForest.Good.clean_cons c .nil hX.2]
      rfl
    rw [hc]
    exact ih hX.2.1 hs
  | cons ps c c' cs block chains chains' cups cups' hb _ _ ih₁ ih₂ =>
    intro hX hs
    have hX' : (CForest.cons c (.cons c' cs)).Good := hX.2
    obtain ⟨hB, hL, hR, hC⟩ := dropB_facts hb hs
    have e₁ : (CTree.copy (.cons c (.cons c' cs))).clean =
        .copy (.cons c.clean (.cons c'.clean cs.clean)) := by
      rw [CTree.clean_copy, CForest.Good.clean_cons c _ hX', CForest.Good.clean_cons c' cs hX'.2]
      rfl
    have h₁ := ih₁ hX'.1 (sidesOK_left hb hs)
    rw [hL] at h₁
    have h₂ := ih₂ ⟨CForest.cons_ne_nil' _ _, hX'.2⟩ (sidesOK_right hb hs)
    rw [hR] at h₂
    have h₂' : Pushes (stackRight (dropE ps) (dropB ps block)) (.copy (.cons c'.clean cs.clean))
        (chains'.map CTree.clean) cups' := by
      rw [CTree.clean_copy, CForest.Good.clean_cons c' cs hX'.2] at h₂
      cases hcs : cs.clean with
      | nil =>
        rw [hcs] at h₂
        exact .one _ _ _ _ h₂
      | cons u us =>
        rw [hcs] at h₂
        exact h₂
    rw [e₁, List.map_append, ← hC]
    exact .cons _ c.clean c'.clean cs.clean _ _ _ cups cups' hB h₁ h₂'

end SymPlGH.Paper.Section14Record
