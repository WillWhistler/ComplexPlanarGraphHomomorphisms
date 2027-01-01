module

public import SymPlGH.Paper.Section14RecordMoveWBTermVacDiskOrder
public import SymPlGH.Paper.Section14RecordMoveWBTermVacInvDisk

/-!
# The unshaded bigon on records: the site of the vacuum step from the faces (Theorem 14.10)

From the two faces of the record that the vacuum step touches, the disk (holding `i` and `φ i`, listed from `φ i` or
with an empty entry of `i`) and the face of `kb`, and from the places of the sides of the crossing above the leaf of
`Q` in their entries, the record has the site of the step (`VacSite`, `vac_site_of`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

/-- **An item inside the entry of a dart of a face stands inside the reading of the face.** -/
theorem vac_reading_split {E : ℕ → List RItem} {L : List ℕ} {x : ℕ} (hx : x ∈ L) {S B' : List RItem} {c : RItem}
    (hE : E x = S ++ c :: B') : ∃ A B, ((L.map E).reverse.flatten) = A ++ c :: B := by
  obtain ⟨L₁, L₂, rfl⟩ := List.append_of_mem hx
  refine ⟨(L₂.map E).reverse.flatten ++ S, B' ++ (L₁.map E).reverse.flatten, ?_⟩
  simp [List.map_append, List.reverse_append, List.flatten_append, hE, List.append_assoc]

/-- **The site of the vacuum step.** -/
theorem vac_site_of {K : RecordKit} {letters : List ℕ} {r : Record} (hs : StageInv K letters r) {i : ℕ}
    {fD fB : List ℕ × List (List RItem) × ℕ} (hfD : fD ∈ r.faces) (hiD : i ∈ fD.1) (hfB : fB ∈ r.faces)
    (hkB : r.graph.vacKb i ∈ fB.1) (hkD : r.graph.vacKb i ∉ fD.1) (hφi : r.graph.vacPhi i ≠ i)
    (horder : fD.1 = [r.graph.vacPhi i, i] ∨ (fD.1 = [i, r.graph.vacPhi i] ∧ r.vacEntryOf i = []))
    (hnearE : ∀ κ p inv, r.vacCross i = some (κ, p, inv) →
      ∃ E₀, r.vacEntryOf (r.graph.vacPhi i) = E₀ ++ [⟨κ, some false, p⟩])
    (hfarE : ∀ κ p inv, r.vacCross i = some (κ, p, inv) →
      ∃ S B', r.vacEntryOf (r.graph.vacKb i) = S ++ ⟨κ, some true, p⟩ :: B')
    (hbeyB : r.vacCross i = none → r.graph.vacBeyond i ∈ fB.1) : VacSite r i := by
  have hnd := hs.facesNodup.1
  obtain ⟨hfi, hgD⟩ := vac_face_of_mem hnd hfD hiD
  obtain ⟨hfj, hgB⟩ := vac_face_of_mem hnd hfB hkB
  have hED := vac_entries_eq hnd hfD (hs.facesNodup.2.2 fD hfD)
  have hEB := vac_entries_eq hnd hfB (hs.facesNodup.2.2 fB hfB)
  refine ⟨hfi, hfj, fun h => hkD ?_, fun κ p inv hc => ?_, fun κ p inv hc => ?_, fun hc => ?_, fun hc => ?_⟩
  · rw [hgD, h, ← hgB]; exact hkB
  · obtain ⟨E₀, hE₀⟩ := hnearE κ p inv hc
    rw [← hgD, show Record.faceReading fD = fD.2.1.reverse.flatten from rfl, hED]
    rcases horder with h | ⟨h, hi⟩
    · exact ⟨r.vacEntryOf i ++ E₀, by rw [h]; simp [hE₀]⟩
    · exact ⟨E₀, by rw [h]; simp [hE₀, hi]⟩
  · obtain ⟨S, B', hSB⟩ := hfarE κ p inv hc
    rw [← hgB, show Record.faceReading fB = fB.2.1.reverse.flatten from rfl, hEB]
    exact vac_reading_split hkB hSB
  · rw [← hgD]
    refine ⟨?_, ?_⟩
    · rcases horder with h | ⟨h, -⟩ <;> rw [h] <;> simp
    · rw [hED]
      rcases horder with h | ⟨h, hi⟩
      · rw [h]; simp
      · rw [h, List.idxOf_cons_ne _ (Ne.symm hφi)]; simp [hi]
  · rw [← hgB]; exact hbeyB hc

end SymPlGH.Paper.Section14Record
