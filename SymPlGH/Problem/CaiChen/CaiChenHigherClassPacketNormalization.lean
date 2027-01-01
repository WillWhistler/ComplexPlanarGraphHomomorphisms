module

public import SymPlGH.Problem.CaiChen.CaiChenHigherClassPacketSelectorSemantic

/-!
# Normalizing a selected physical higher class row

The physical representative is normalized using the fixed exact
presentation. A zero class label returns no packet. On an occupied
class the representative is nonzero, and its normalized vector
reconstructs the actual marginal row from one pivot coordinate.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Core
open SymPlGH.Statement
open SymPlGH.Complexity.Structured

section

variable {d n : ℕ} (P : Presentation d)
    (f : (Fin (n + 1) → Fin d) → P.K)
    (packet : LocalHigherRowPacket P f)
    (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (hmalTsev : IsMalTsev operation)
    (entries : List (SplitLocalClassEntry P))
    (hentries : IsPhysicalHigherClassEntryFamily
      P f packet operation entries)
    (target : Fin n → Fin d)

include hmalTsev hentries

/-- An absent class has no matching entry, so normalization receives
the explicit zero field row. -/
theorem higherClassNormalizedPacketSelector_none_of_label_none
    (hlabel : packet.label target = none) :
    (higherClassNormalizedPacketSelectorProgram
      P default operation).run
        (List.ofFn target, entries) = none := by
  have hselected :=
    higherClassFirstMatchingEntry_none_of_label_none
      P f packet default operation hmalTsev entries
      hentries target hlabel
  rw [higherClassNormalizedPacketSelectorProgram_run,
    hselected]
  have hzero :=
    (normalizedFieldRowPacketProgram_none_iff_zero
      P default (fun _ : Fin d => (0 : P.K))).2 (by
        funext colour
        rfl)
  simpa [List.ofFn_const] using hzero

/-- On an occupied class, the selector prints the normalized
physical representative and a nonzero pivot. Its vector reconstructs
every coordinate of the actual higher marginal row. -/
theorem higherClassNormalizedPacketSelector_some_of_label_some
    (classId : Fin d)
    (hlabel : packet.label target = some classId) :
    ∃ (pivot : Fin d) (vector : Fin d → P.K),
      (higherClassNormalizedPacketSelectorProgram
        P default operation).run
          (List.ofFn target, entries) =
            some (pivot, List.ofFn vector) ∧
      ∀ child : Fin d,
        f (Fin.snoc target child) =
          f (Fin.snoc target pivot) * vector child := by
  obtain ⟨selected, hselected, hmem, hclass⟩ :=
    higherClassFirstMatchingEntry_some_of_label_some
      P f packet default operation hmalTsev entries
        hentries target classId hlabel
  have hselectedLabel : packet.label target =
      some selected.1 := by
    rw [hclass]
    exact hlabel
  have hrep : selected.2.1 =
      List.ofFn (packet.vector selected.1) :=
    (hentries.1 selected hmem).1
  have hrepNonzero : packet.vector selected.1 ≠ 0 :=
    hentries.2.2 target selected.1 hselectedLabel
  obtain ⟨pivot, hnormal, _, _, hrecover⟩ :=
    normalizedFieldRowPacketProgram_nonzero
      P default (packet.vector selected.1) hrepNonzero
  let vector : Fin d → P.K :=
    fun child =>
      (packet.vector selected.1 pivot)⁻¹ *
        packet.vector selected.1 child
  refine ⟨pivot, vector, ?_, ?_⟩
  · rw [higherClassNormalizedPacketSelectorProgram_run,
      hselected]
    simpa only [Option.getD_some, hrep, vector] using
      hnormal
  · intro child
    obtain ⟨_, hrow⟩ :=
      packet.row_some target selected.1 hselectedLabel
    calc
      f (Fin.snoc target child) =
          packet.scale target *
            packet.vector selected.1 child :=
        hrow child
      _ = packet.scale target *
            (packet.vector selected.1 pivot *
              vector child) := by
        rw [hrecover child]
      _ = (packet.scale target *
            packet.vector selected.1 pivot) *
              vector child := by
        rw [mul_assoc]
      _ = f (Fin.snoc target pivot) *
            vector child := by
        rw [hrow pivot]

/-- The selector satisfies the exact local zero/pivot row contract
for one completed higher marginal. -/
theorem higherClassNormalizedPacketSelector_localRows :
    ((higherClassNormalizedPacketSelectorProgram
      P default operation).run
        (List.ofFn target, entries) = none →
      ∀ child : Fin d, f (Fin.snoc target child) = 0) ∧
    (∀ (pivot : Fin d) (printed : List P.K),
      (higherClassNormalizedPacketSelectorProgram
        P default operation).run
          (List.ofFn target, entries) =
            some (pivot, printed) →
      ∃ vector : Fin d → P.K,
        printed = List.ofFn vector ∧
        ∀ child : Fin d,
          f (Fin.snoc target child) =
            f (Fin.snoc target pivot) * vector child) := by
  cases hlabel : packet.label target with
  | none =>
      have hnone :=
        higherClassNormalizedPacketSelector_none_of_label_none
          P f packet default operation hmalTsev entries
            hentries target hlabel
      constructor
      · intro _ child
        exact packet.row_zero target hlabel child
      · intro pivot printed hsome
        rw [hnone] at hsome
        cases hsome
  | some classId =>
      obtain ⟨pivot, vector, hsome, hrow⟩ :=
        higherClassNormalizedPacketSelector_some_of_label_some
          P f packet default operation hmalTsev entries
            hentries target classId hlabel
      constructor
      · intro hnone
        rw [hsome] at hnone
        cases hnone
      · intro selected printed hselected
        rw [hsome] at hselected
        obtain ⟨rfl, rfl⟩ := Option.some.inj hselected
        exact ⟨vector, rfl, hrow⟩

end

end SymPlGH.Problem.CaiChen
