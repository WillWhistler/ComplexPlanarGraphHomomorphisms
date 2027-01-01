module

public import SymPlGH.Paper.Section14PlusLightNodeSimLaws
public import SymPlGH.Paper.Section14PlusRotNodeSim

/-!
# The valuations at the local tensors of the maps of rotated forms as a box (Lemma 14.36, with Lemma 14.43)

The valuations giving the list `1` or nothing at every local tensor of a map of a rotated form (`RotListOne`) form the
box `rotOneBox`: they are joined, and they leave free every list of keys without keys of maps of rotated forms and of
their transports.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

variable {d : ℕ}

theorem rotListOne_eq_keyBox (c₁ : Fin d) : RotListOne c₁ = KeyBox (rotOneBox c₁) := by
  ext α
  constructor
  · intro h k
    cases k with
    | rot i j o =>
        cases o with
        | none =>
            rcases h i j with h | h
            · exact Or.inl h
            · exact Or.inr h
        | some _ => trivial
    | _ => trivial
  · intro h i j
    exact h (.rot i j none)

theorem joinClosed_rotListOne (c₁ : Fin d) : JoinClosed (RotListOne c₁) := by
  rw [rotListOne_eq_keyBox]
  exact joinClosed_keyBox _

theorem keysFree_rotListOne (c₁ : Fin d) {ks : List PlusVarKey} (hks : ∀ k ∈ ks, ¬ k.IsRotTrans) :
    KeysFree (RotListOne c₁) ks := by
  rw [rotListOne_eq_keyBox]
  exact keysFree_keyBox_of_rotTrans (rotOneBox_nonempty c₁) (rotOneBox_of_not c₁) hks

theorem rotListOne_nonempty (c₁ : Fin d) : (RotListOne c₁).Nonempty :=
  ⟨fun _ => none, fun _ _ => Or.inl rfl⟩

end SymPlGH.Paper.Section14Record
