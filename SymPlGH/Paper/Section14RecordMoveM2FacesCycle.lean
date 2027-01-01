module

public import SymPlGH.Paper.Section14RecordMoveM2FacesRead
public import SymPlGH.Decision.Even.Open.Cycles

/-!
# The entries of a face listed as a cycle of the walk (Lemma 14.23)

When the darts of a face are listed as a cycle of the face walk, the dart before a dart in the list is the dart before
it in the walk. So the entries of the darts of a face, each with the dart before it in the list
(`FaceMatch`), are the entries of each dart with the dart before it in the walk (`forall₂_entries_iff`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Open

variable {Dt : Type}

/-- **The dart before a dart of a cycle list** is the dart before it in the list. -/
theorem IsCycleList.inv_getElem {φ : Equiv.Perm Dt} {L : List Dt} (hL : IsCycleList φ L) (k : ℕ) (hk : k < L.length) :
    φ⁻¹ L[k] = (L.rotate (L.length - 1))[k]'(by rw [List.length_rotate]; exact hk) := by
  have hpos : 0 < L.length := by omega
  rw [List.getElem_rotate]
  have hj : (k + (L.length - 1)) % L.length < L.length := Nat.mod_lt _ hpos
  have h := hL.2.2 ((k + (L.length - 1)) % L.length) hj
  have e : ((k + (L.length - 1)) % L.length + 1) % L.length = k := by
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, show k + (L.length - 1) + 1 = k + L.length by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt hk]
  simp only [e] at h
  rw [← h]
  simp

/-- **The entries of a face listed as a cycle of the walk**: a relation holds along the list with the rotated list
exactly when it holds at each dart with the dart before it in the walk. -/
theorem forall₂_entries_iff {β : Type} {φ : Equiv.Perm Dt} {L : List Dt} (hL : IsCycleList φ L) (P : Dt × Dt → β → Prop)
    (its : List β) :
    List.Forall₂ P (L.zip (L.rotate (L.length - 1))) its ↔
      its.length = L.length ∧ ∀ (k : ℕ) (h : k < L.length) (h' : k < its.length), P (L[k], φ⁻¹ L[k]) its[k] := by
  rw [List.forall₂_iff_get]
  simp only [List.length_zip, List.length_rotate, Nat.min_self, List.get_eq_getElem, List.getElem_zip]
  constructor
  · rintro ⟨hlen, h⟩
    refine ⟨hlen.symm, fun k hk hk' => ?_⟩
    have := h k (by simpa using hk) hk'
    rw [IsCycleList.inv_getElem hL k hk]
    exact this
  · rintro ⟨hlen, h⟩
    refine ⟨hlen.symm, fun k hk hk' => ?_⟩
    have hk₁ : k < L.length := by simpa using hk
    have := h k hk₁ hk'
    rw [IsCycleList.inv_getElem hL k hk₁] at this
    exact this

end SymPlGH.Paper.Section14Record
