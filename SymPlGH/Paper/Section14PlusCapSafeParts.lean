module

public import SymPlGH.Paper.Section14PlusCapSafePairs

/-! Pairings through the operations on node parts of the expansion. -/

@[expose] public section

namespace SymPlGH.Paper.Section14Composite

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Record

theorem Body.safePairs_append {W A : Type} {K : Kinds W A} {Q : W → Prop} :
    ∀ a b : Body W A, Body.SafePairs K Q a → Body.SafePairs K Q b → Body.SafePairs K Q (a.append b)
  | .nil, _, _, hb => hb
  | .disc _ r, b, ha, hb => by
    rw [Body.SafePairs] at ha
    rw [Body.append, Body.SafePairs]
    exact ⟨ha.1, Body.safePairs_append r b ha.2 hb⟩
  | .leg _ r, b, ha, hb => by
    rw [Body.SafePairs] at ha
    rw [Body.append, Body.SafePairs]
    exact Body.safePairs_append r b ha hb

variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram) (Q : Letter → Prop)

theorem safePairs_wrapItems : ∀ (Δ : Disc Letter (Piece P)) (l : List Item),
    Disc.SafePairs (plusKinds Cat ws) Q Δ → Disc.SafePairs (plusKinds Cat ws) Q (wrapItems Cat ws Δ l)
  | _, [], h => h
  | Δ, _ :: rest, h => safePairs_wrapItems _ rest (by rw [Disc.SafePairs]; exact h)

def NodeParts.SafePairs (np : NodeParts P) : Prop :=
  (∀ Δ, np.disc = some Δ → Disc.SafePairs (plusKinds Cat ws) Q Δ) ∧
    (∀ b, np.body = some b → Body.SafePairs (plusKinds Cat ws) Q b)

variable {Cat ws Q}

theorem safePairs_of_disc {np : NodeParts P} {Δ : Disc Letter (Piece P)} (hd : np.disc = some Δ)
    (hb : np.body = some (.disc Δ .nil)) (h : Disc.SafePairs (plusKinds Cat ws) Q Δ) :
    NodeParts.SafePairs Cat ws Q np := by
  refine ⟨fun Δ' e => ?_, fun b e => ?_⟩
  · rw [hd] at e
    cases e
    exact h
  · rw [hb] at e
    cases e
    rw [Body.SafePairs, Body.SafePairs]
    exact ⟨h, trivial⟩

variable (Cat ws Q)

theorem safePairs_compParts {na nm : NodeParts P}
    (hm : ∀ b, nm.body = some b → Body.SafePairs (plusKinds Cat ws) Q b) :
    NodeParts.SafePairs Cat ws Q (compParts Cat ws na nm) := by
  unfold compParts
  split
  · rename_i l b hl hb
    split_ifs
    · apply safePairs_of_disc rfl rfl
      rw [Disc.SafePairs]
      exact hm b hb
    · exact ⟨(fun _ e => by cases e), (fun _ e => by cases e)⟩
  · exact ⟨(fun _ e => by cases e), (fun _ e => by cases e)⟩

theorem safePairs_regroupParts {na nb : NodeParts P} {Ts : Option (List Item)}
    (ha : ∀ Δ, na.disc = some Δ → Disc.SafePairs (plusKinds Cat ws) Q Δ)
    (hb : ∀ b, nb.body = some b → Body.SafePairs (plusKinds Cat ws) Q b) :
    NodeParts.SafePairs Cat ws Q (regroupParts Cat ws na nb Ts) := by
  unfold regroupParts
  rcases hd : na.disc with _ | Δ <;> rcases hp : nb.port with _ | t <;> rcases Ts with _ | Ts <;>
    simp only <;> try exact safePairs_compParts Cat ws Q hb
  split_ifs
  · exact safePairs_of_disc rfl rfl (ha Δ hd)
  · exact safePairs_compParts Cat ws Q hb

end SymPlGH.Paper.Section14Composite
