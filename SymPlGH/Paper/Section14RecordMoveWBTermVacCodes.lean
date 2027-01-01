module

public import SymPlGH.Paper.Section14RecordMoveWBTermVacFacesConj

/-!
# The unshaded bigon on records: the darts of the vacuum step in the dart code (Theorem 14.10)

When the dart code of a record follows the darts of a state through an enumeration `e`, its inverse rotation follows
the inverse rotation (`vac_Linv_e`), and the darts the vacuum step reads, `φ i`, `kb`, the dart beyond the stem and the
corner name of `kb`, are those of the state (`vac_codes`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

/-- **The inverse rotation of a dart code that follows a state.** -/
theorem vac_Linv_e {Dt : Type} [Fintype Dt] {S : SymPlGH.Source.PermutationSystem Dt} {c : DartCode}
    {e : Dt ≃ Fin c.count} (hL : ∀ x, (e (S.left x)).val = c.L (e x).val) (y : Dt) :
    c.Linv (e y).val = (e (S.left⁻¹ y)).val := by
  unfold DartCode.Linv
  have hy : c.L (e (S.left⁻¹ y)).val = (e y).val := by rw [← hL]; simp
  have hex : ∃ j ∈ List.range c.count, decide (c.L j = (e y).val) = true :=
    ⟨(e (S.left⁻¹ y)).val, List.mem_range.mpr (e _).isLt, decide_eq_true hy⟩
  obtain ⟨j, hj⟩ := Option.isSome_iff_exists.mp (List.find?_isSome.mpr hex)
  rw [hj, Option.getD_some]
  have hjr := List.mem_range.mp (List.mem_of_find?_eq_some hj)
  have hjp : c.L j = (e y).val := by simpa using List.find?_some hj
  have : (e.symm ⟨j, hjr⟩) = S.left⁻¹ y := by
    have h1 : (e (S.left (e.symm ⟨j, hjr⟩))).val = (e y).val := by rw [hL]; simpa using hjp
    have h2 : S.left (e.symm ⟨j, hjr⟩) = y := e.injective (Fin.ext h1)
    rw [← h2]; simp
  rw [← this]; simp

/-- **The darts of the vacuum step in the dart code**: `φ i`, `kb`, the dart beyond the stem. -/
theorem vac_codes {Dt : Type} [Fintype Dt] {S : SymPlGH.Source.PermutationSystem Dt} {c : DartCode}
    {e : Dt ≃ Fin c.count} (hL : ∀ x, (e (S.left x)).val = c.L (e x).val)
    (hR : ∀ x, (e (S.right x)).val = c.R (e x).val) (d : Dt) :
    c.vacPhi (e d).val = (e (facePerm S d)).val ∧ c.vacKb (e d).val = (e (S.left⁻¹ (S.right d))).val ∧
      c.vacBeyond (e d).val = (e (S.right (S.left⁻¹ (S.left⁻¹ (S.right d))))).val := by
  have hk : c.vacKb (e d).val = (e (S.left⁻¹ (S.right d))).val := by
    unfold DartCode.vacKb; rw [← hR, vac_Linv_e hL]
  refine ⟨?_, hk, ?_⟩
  · unfold DartCode.vacPhi DartCode.F
    rw [← hR, ← hL]; rfl
  · unfold DartCode.vacBeyond
    rw [hk, vac_Linv_e hL, hR]

end SymPlGH.Paper.Section14Record
