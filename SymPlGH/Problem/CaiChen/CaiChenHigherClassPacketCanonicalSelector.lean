module

public import SymPlGH.Problem.CaiChen.CaiChenEntryRayProbe
public import SymPlGH.Problem.CaiChen.CaiChenHigherClassPacketNormalization

/-!
# A class selector reads the canonical row packet

The representative and any member of its class normalize to the
same first pivot and vector. The witness selector therefore gives
the exact packet of the actual marginal, without reading its entries.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Problem.CaiChen

open SymPlGH.Core SymPlGH.Statement SymPlGH.Complexity.Structured

/-- Membership in a printed class frame gives the same packet as
normalizing the target row by a direct numerical read. -/
theorem higherClassNormalizedPacketSelector_eq_normalizedRow {d n : ℕ}
    (P : Presentation d) (f : (Fin (n + 1) → Fin d) → P.K)
    (packet : LocalHigherRowPacket P f)
    (fallback : Fin d) (operation : Fin d → Fin d → Fin d → Fin d)
    (malTsev : IsMalTsev operation) (entries : List (SplitLocalClassEntry P))
    (valid : IsPhysicalHigherClassEntryFamily P f packet operation entries)
    (target : Fin n → Fin d) :
    (higherClassNormalizedPacketSelectorProgram P fallback operation).run (List.ofFn target, entries) =
      (normalizedFieldRowPacketProgram P fallback).run (List.ofFn (nonplanarRowVector f target)) := by
  cases named : packet.label target with
  | none =>
      rw [higherClassNormalizedPacketSelector_none_of_label_none P f packet fallback
        operation malTsev entries valid target named]
      symm
      apply (normalizedFieldRowPacketProgram_none_iff_zero P fallback _).mpr
      funext c
      exact packet.row_zero target named c
  | some j =>
      obtain ⟨entry, selected, member, tag⟩ :=
        higherClassFirstMatchingEntry_some_of_label_some P f packet fallback operation
          malTsev entries valid target j named
      have physical := (valid.1 entry member).1
      have representative : packet.vector j ≠ 0 := valid.2.2 target j named
      obtain ⟨scaleNonzero, values⟩ := packet.row_some target j named
      have scale : nonplanarRowVector f target = packet.scale target • packet.vector j := by
        funext colour
        exact values colour
      have rowRay : projectiveRay P.K (nonplanarRowVector f target) =
          projectiveRay P.K (packet.vector j) := by
        rw [scale, projectiveRay_smul_nonzero _ _ scaleNonzero]
      have targetLive : nonplanarRowVector f target ≠ 0 := by
        intro zero
        exact representative ((projectiveRay_eq_bot_iff P.K _).mp
          (rowRay.symm.trans ((projectiveRay_eq_bot_iff P.K _).mpr zero)))
      rw [higherClassNormalizedPacketSelectorProgram_run, selected, Option.getD_some, physical, tag]
      exact (normalizedFieldRowPacketProgram_eq_iff_ray_eq P fallback _ _ representative targetLive).mpr rowRay.symm

end SymPlGH.Problem.CaiChen
