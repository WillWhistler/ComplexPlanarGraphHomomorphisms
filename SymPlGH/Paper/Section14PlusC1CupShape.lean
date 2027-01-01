module

public import SymPlGH.Paper.Section14PlusC1CupAtom

/-!
# The paths into the local tensors of the discs of the nodes (Lemma 14.36)

For the discs of the nodes: the paths into the local tensors of a juxtaposition of constructions (C1)
(`LamInB.append_left`, `LamInB.append_right`, `LamInB.of_append`), of the wraps by the duals of items
(`LamIn.into_wrapItems`, `LamIn.from_wrapItems`), of the disc of the map of a rotated form with the seams (`LamIn.rotDisc'`,
`LamIn.of_rotDisc'`: the disc of the map of the form at `rotInnerPath`, or a local tensor of an inclusion or an adjoint,
all of whose parts are local tensors), and of the disc of a detached tree (`LamIn.detachedDisc_local`: every part of its
local tensors is a local tensor).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Record SymPlGH.Paper.Decorations

section Generic

variable {W A : Type}

theorem LamInB.append_left {bb : Body W A} :
    ∀ {ba : Body W A} {P : List Step} {l : Term W A} {s : List Step}, LamInB ba P l s → LamInB (ba.append bb) P l s
  | _, _, _, _, .disc h => .disc h
  | _, _, _, _, .discR h => .discR (LamInB.append_left h)
  | _, _, _, _, .legR h => .legR (LamInB.append_left h)

theorem LamInB.append_right : ∀ {ba bb : Body W A} {P : List Step} {l : Term W A} {s : List Step},
    LamInB bb P l s → LamInB (ba.append bb) (tensRs ba.items.length ++ P) l s
  | .nil, _, _, _, _, h => by simpa [Body.append, Body.items, tensRs] using h
  | .disc d r, _, _, _, _, h => by
      simp only [Body.append, Body.items, List.length_cons, tensRs, List.cons_append]
      exact .discR (LamInB.append_right h)
  | .leg w r, _, _, _, _, h => by
      simp only [Body.append, Body.items, List.length_cons, tensRs, List.cons_append]
      exact .legR (LamInB.append_right h)

theorem LamInB.of_append : ∀ {ba bb : Body W A} {P : List Step} {l : Term W A} {s : List Step},
    LamInB (ba.append bb) P l s → LamInB ba P l s ∨ ∃ P', P = tensRs ba.items.length ++ P' ∧ LamInB bb P' l s
  | .nil, _, P, _, _, h => Or.inr ⟨P, by simp [Body.items, tensRs], by simpa [Body.append] using h⟩
  | .disc d r, bb, _, _, _, h => by
      simp only [Body.append] at h
      rcases h with ⟨hd⟩ | ⟨hr⟩
      · exact Or.inl (.disc hd)
      · rcases LamInB.of_append hr with h | ⟨P', rfl, h⟩
        · exact Or.inl (.discR h)
        · exact Or.inr ⟨P', by simp [Body.items, tensRs], h⟩
  | .leg w r, bb, _, _, _, h => by
      simp only [Body.append] at h
      rcases h with _ | _ | ⟨hr⟩
      rcases LamInB.of_append hr with h | ⟨P', rfl, h⟩
      · exact Or.inl (.legR h)
      · exact Or.inr ⟨P', by simp [Body.items, tensRs], h⟩

/-- The steps under `n` wraps commute with the steps into one more wrap. -/
theorem p36WrapSteps_comm : ∀ (n : ℕ),
    p36WrapSteps n ++ [Step.compR, Step.compR, Step.tens_r, Step.tens_l] =
      [Step.compR, Step.compR, Step.tens_r, Step.tens_l] ++ p36WrapSteps n
  | 0 => rfl
  | n + 1 => by
      simp only [p36WrapSteps, List.append_assoc]
      rw [p36WrapSteps_comm n]

theorem p36WrapSteps_comm' (n : ℕ) (R : List Step) :
    p36WrapSteps n ++ Step.compR :: Step.compR :: Step.tens_r :: Step.tens_l :: R =
      Step.compR :: Step.compR :: Step.tens_r :: Step.tens_l :: (p36WrapSteps n ++ R) := by
  have := congrArg (· ++ R) (p36WrapSteps_comm n)
  simpa using this

end Generic

variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram)

theorem LamIn.into_wrapItems : ∀ (items : List Item) {Δ : Disc Letter (Piece P)} {Q : List Step}
    {l : Term Letter (Piece P)} {s : List Step}, LamIn Δ Q l s →
    LamIn (wrapItems Cat ws Δ items) (p36WrapSteps items.length ++ Q) l s
  | [], _, _, _, _, h => by simpa [wrapItems, p36WrapSteps] using h
  | it :: rest, Δ, Q, l, s, h => by
      have := LamIn.into_wrapItems rest (LamIn.wrap (p := []) (Y := WordNode.dualWord (discLetters Cat ws [it]))
        (chi := .ident (WordNode.dualWord (discLetters Cat ws [it]))) h)
      simp only [wrapItems, List.length_cons, p36WrapSteps]
      rw [p36WrapSteps_comm'] at this
      simpa using this

theorem LamIn.from_wrapItems : ∀ (items : List Item) {Δ : Disc Letter (Piece P)} {Q : List Step}
    {l : Term Letter (Piece P)} {s : List Step}, LamIn (wrapItems Cat ws Δ items) Q l s →
    ∃ Q', Q = p36WrapSteps items.length ++ Q' ∧ LamIn Δ Q' l s
  | [], _, Q, _, _, h => ⟨Q, by simp [p36WrapSteps], by simpa [wrapItems] using h⟩
  | it :: rest, Δ, Q, l, s, h => by
      simp only [wrapItems] at h
      obtain ⟨Q₁, rfl, h₁⟩ := LamIn.from_wrapItems rest h
      rcases h₁ with _ | _ | _ | ⟨h₂⟩
      refine ⟨_, ?_, h₂⟩
      simp only [List.length_cons, p36WrapSteps, List.cons_append, List.nil_append]
      exact p36WrapSteps_comm' _ _

end SymPlGH.Paper.Section14Composite
