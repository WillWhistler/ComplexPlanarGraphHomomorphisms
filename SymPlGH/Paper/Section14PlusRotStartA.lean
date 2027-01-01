module

public import SymPlGH.Paper.Section14PlusLightNodeSimRot

/-!
# The valuations of the simulation at the maps of rotated forms (Lemma 14.36, with Lemma 14.43)

The valuations `RotStartA c₁` give at every local tensor of a map of a rotated form in the disc (`.rot i j none`) the
list `1` (its code `c₁`) or nothing, at the reader at the source of an inclusion of a rotation past no port
(`.rot i j (some _)`) nothing, and anything elsewhere: the box `rotStartBox c₁` (`KeyBox`). They are joined
(`joinClosed_rotStartA`), nonempty (`rotStartA_nonempty`), they leave free every list of keys without keys of maps of
rotated forms and of their transports (`keysFree_rotStartA`), and they lie in `RotListOne c₁`
(`rotStartA_subset_rotListOne`) and give nothing at the readers at the sources of the inclusions of rotations past no
port (`rotStartA_rot_some`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

variable {d : ℕ}

/-- **The box of the valuations at the maps of rotated forms**: the list `1` or nothing at a local tensor, nothing at
the reader at the source of an inclusion of a rotation past no port, anything elsewhere. -/
def rotStartBox (c₁ : Fin d) : PlusVarKey → Set (Option (Fin d))
  | .rot _ _ none => {none, some c₁}
  | .rot _ _ (some _) => {none}
  | _ => Set.univ

/-- **The valuations of the simulation at the maps of rotated forms.** -/
def RotStartA (c₁ : Fin d) : Set (PlusVarKey → Option (Fin d)) := KeyBox (rotStartBox c₁)

theorem rotStartBox_nonempty (c₁ : Fin d) (k : PlusVarKey) : (rotStartBox c₁ k).Nonempty := by
  cases k with
  | rot i j o => cases o <;> simp [rotStartBox]
  | _ => exact Set.univ_nonempty

theorem rotStartBox_of_not (c₁ : Fin d) (k : PlusVarKey) (hk : ¬ k.IsRotTrans) : rotStartBox c₁ k = Set.univ := by
  cases k with
  | rot i j o => exact absurd trivial hk
  | _ => rfl

theorem joinClosed_rotStartA (c₁ : Fin d) : JoinClosed (RotStartA c₁) := joinClosed_keyBox _

theorem rotStartA_nonempty (c₁ : Fin d) : (RotStartA c₁).Nonempty := by
  refine ⟨fun _ => none, fun k => ?_⟩
  cases k with
  | rot i j o => cases o <;> simp [rotStartBox]
  | _ => trivial

theorem keysFree_rotStartA (c₁ : Fin d) {ks : List PlusVarKey} (hks : ∀ k ∈ ks, ¬ k.IsRotTrans) :
    KeysFree (RotStartA c₁) ks :=
  keysFree_keyBox_of_rotTrans (rotStartBox_nonempty c₁) (rotStartBox_of_not c₁) hks

theorem rotStartA_subset_rotListOne (c₁ : Fin d) : RotStartA c₁ ⊆ RotListOne c₁ := by
  intro α hα i j
  have h := hα (.rot i j none)
  simp only [rotStartBox, Set.mem_insert_iff, Set.mem_singleton_iff] at h
  exact h

theorem rotStartA_rot_some (c₁ : Fin d) {α : PlusVarKey → Option (Fin d)} (hα : α ∈ RotStartA c₁) (i j : ℕ)
    (o : ℕ × ℕ) : α (.rot i j (some o)) = none := by
  have h := hα (.rot i j (some o))
  simpa [rotStartBox] using h

end SymPlGH.Paper.Section14Record
