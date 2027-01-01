module

public import SymPlGH.Core.Finite.FiniteGroupCopyQuadraticQuotientPolar
public import SymPlGH.Core.Finite.FiniteGroupCopyCharacterDescent

/-!
# Polar character transport from surviving fibers to a quotient

On the homogeneous noncancellation subgroup, the polar character in
the vertical variable is trivial on the vertical radical. It thus
descends to the radical quotient, additively in the horizontal
displacement. A nondegenerate quotient phase identifies these
characters with quotient elements.
-/

@[expose] public section

namespace SymPlGH.Core

open scoped Classical

variable {A : Type*} [AddCommGroup A]
variable {L : AddSubgroup A} {q : L → ℂ}

/-- The vertical polar character of a surviving horizontal
displacement. -/
noncomputable def GroupCopyQuadraticPhase.verticalPolarCharacter
    (hq : GroupCopyQuadraticPhase L q)
    (H : AddSubgroup L)
    (x : hq.verticalNoncancellationSubgroup H) :
    AddChar H ℂ :=
  (hq.polarAddChar x.val).compAddMonoidHom H.subtype

/-- The polar character vanishes on the vertical radical precisely
because the horizontal displacement belongs to the noncancellation
subgroup. -/
theorem GroupCopyQuadraticPhase.verticalPolarCharacter_radical_one
    (hq : GroupCopyQuadraticPhase L q)
    (H : AddSubgroup L)
    (x : hq.verticalNoncancellationSubgroup H)
    (r : H) (hr : r ∈ (hq.restrict H).radical) :
    hq.verticalPolarCharacter H x r = 1 :=
  x.property r hr

/-- Descend the vertical polar character to the radical quotient. -/
noncomputable def GroupCopyQuadraticPhase.verticalQuotientCharacter
    (hq : GroupCopyQuadraticPhase L q)
    (H : AddSubgroup L)
    (x : hq.verticalNoncancellationSubgroup H) :
    AddChar (H ⧸ (hq.restrict H).radical) ℂ :=
  groupCopyCharacterQuotient (hq.restrict H).radical
    (hq.verticalPolarCharacter H x)
    (hq.verticalPolarCharacter_radical_one H x)

/-- The vertical quotient character on a class is the polarisation. -/
theorem GroupCopyQuadraticPhase.verticalQuotientCharacter_mk
    (hq : GroupCopyQuadraticPhase L q)
    (H : AddSubgroup L)
    (x : hq.verticalNoncancellationSubgroup H)
    (h : H) :
    hq.verticalQuotientCharacter H x
        (QuotientAddGroup.mk' (hq.restrict H).radical h) =
      groupCopyPolarization L q x.val h.val := by
  unfold verticalQuotientCharacter
  rw [groupCopyCharacterQuotient_mk]
  rfl

/-- The quotient polar character varies additively with the
horizontal displacement. -/
noncomputable def GroupCopyQuadraticPhase.verticalQuotientCharacterHom
    (hq : GroupCopyQuadraticPhase L q)
    (H : AddSubgroup L) :
    hq.verticalNoncancellationSubgroup H →+
      AddChar (H ⧸ (hq.restrict H).radical) ℂ where
  toFun x := hq.verticalQuotientCharacter H x
  map_zero' := by
    apply AddChar.ext
    intro c
    obtain ⟨h, rfl⟩ :=
      QuotientAddGroup.mk'_surjective (hq.restrict H).radical c
    rw [hq.verticalQuotientCharacter_mk, AddChar.zero_apply]
    simp [groupCopyPolarization, hq.at_zero, hq.ne_zero h.val]
  map_add' := by
    intro x y
    apply AddChar.ext
    intro c
    obtain ⟨h, rfl⟩ :=
      QuotientAddGroup.mk'_surjective (hq.restrict H).radical c
    rw [hq.verticalQuotientCharacter_mk, AddChar.add_apply,
      hq.verticalQuotientCharacter_mk,
      hq.verticalQuotientCharacter_mk]
    exact hq.polar_add_left x.val y.val h.val

/-- Restrict the descended quotient character to the full-support
subgroup used by the complex quadratic-phase interface. -/
noncomputable def GroupCopyQuadraticPhase.verticalQuotientTopCharacterHom
    (hq : GroupCopyQuadraticPhase L q)
    (H : AddSubgroup L) :
    hq.verticalNoncancellationSubgroup H →+
      AddChar (⊤ : AddSubgroup (H ⧸ (hq.restrict H).radical)) ℂ where
  toFun x := (hq.verticalQuotientCharacter H x).compAddMonoidHom
    (⊤ : AddSubgroup (H ⧸ (hq.restrict H).radical)).subtype
  map_zero' := by
    apply AddChar.ext
    intro c
    change hq.verticalQuotientCharacter H 0 c.val = 1
    have h := congrArg
      (fun χ : AddChar (H ⧸ (hq.restrict H).radical) ℂ => χ c.val)
      (hq.verticalQuotientCharacterHom H).map_zero
    change hq.verticalQuotientCharacter H 0 c.val = 1 at h
    exact h
  map_add' := by
    intro x y
    apply AddChar.ext
    intro c
    change hq.verticalQuotientCharacter H (x + y) c.val =
      hq.verticalQuotientCharacter H x c.val *
        hq.verticalQuotientCharacter H y c.val
    have h := congrArg
      (fun χ : AddChar (H ⧸ (hq.restrict H).radical) ℂ => χ c.val)
      ((hq.verticalQuotientCharacterHom H).map_add x y)
    change hq.verticalQuotientCharacter H (x + y) c.val =
      hq.verticalQuotientCharacter H x c.val *
        hq.verticalQuotientCharacter H y c.val at h
    exact h

/-- A nondegenerate quotient phase represents each surviving vertical
polar character by one quotient element, additively in the
horizontal displacement. -/
noncomputable def GroupCopyQuadraticPhase.verticalPolarTransport
    (hq : GroupCopyQuadraticPhase L q)
    (H : AddSubgroup L) [Fintype H]
    (qbar : H ⧸ (hq.restrict H).radical → ℂ)
    (hbar : GroupCopyQuadraticPhase
      (⊤ : AddSubgroup (H ⧸ (hq.restrict H).radical))
      (fun x => qbar x.val))
    (hzero : hbar.radical = ⊥) :
    hq.verticalNoncancellationSubgroup H →+
      (H ⧸ (hq.restrict H).radical) := by
  letI : Fintype (H ⧸ (hq.restrict H).radical) := Fintype.ofFinite _
  letI : Fintype
      (⊤ : AddSubgroup (H ⧸ (hq.restrict H).radical)) :=
    Fintype.ofFinite _
  exact AddSubgroup.topEquiv.toAddMonoidHom.comp
    ((hbar.polarAddEquiv hzero).symm.toAddMonoidHom.comp
      (hq.verticalQuotientTopCharacterHom H))

/-- The transported quotient element has exactly the prescribed
polar character on every original vertical coordinate. -/
theorem GroupCopyQuadraticPhase.verticalPolarTransport_spec
    (hq : GroupCopyQuadraticPhase L q)
    (H : AddSubgroup L) [Fintype H]
    (qbar : H ⧸ (hq.restrict H).radical → ℂ)
    (hbar : GroupCopyQuadraticPhase
      (⊤ : AddSubgroup (H ⧸ (hq.restrict H).radical))
      (fun x => qbar x.val))
    (hzero : hbar.radical = ⊥)
    (x : hq.verticalNoncancellationSubgroup H) (h : H) :
    groupCopyPolarization
      (⊤ : AddSubgroup (H ⧸ (hq.restrict H).radical))
      (fun z => qbar z.val)
      (⟨hq.verticalPolarTransport H qbar hbar hzero x,
        AddSubgroup.mem_top _⟩ :
        (⊤ : AddSubgroup (H ⧸ (hq.restrict H).radical)))
      (⟨QuotientAddGroup.mk' (hq.restrict H).radical h,
        AddSubgroup.mem_top _⟩ :
        (⊤ : AddSubgroup (H ⧸ (hq.restrict H).radical))) =
      groupCopyPolarization L q x.val h.val := by
  classical
  letI : Fintype (H ⧸ (hq.restrict H).radical) := Fintype.ofFinite _
  letI : Fintype
      (⊤ : AddSubgroup (H ⧸ (hq.restrict H).radical)) :=
    Fintype.ofFinite _
  let E := hbar.polarAddEquiv hzero
  let χ := hq.verticalQuotientTopCharacterHom H x
  have hpolar := congrArg
    (fun f : AddChar
      (⊤ : AddSubgroup (H ⧸ (hq.restrict H).radical)) ℂ =>
      f (⟨QuotientAddGroup.mk' (hq.restrict H).radical h,
        AddSubgroup.mem_top _⟩ :
        (⊤ : AddSubgroup (H ⧸ (hq.restrict H).radical))))
    (E.apply_symm_apply χ)
  change hbar.polarAddChar (E.symm χ)
      (⟨QuotientAddGroup.mk' (hq.restrict H).radical h,
        AddSubgroup.mem_top _⟩ :
        (⊤ : AddSubgroup (H ⧸ (hq.restrict H).radical))) =
      groupCopyPolarization L q x.val h.val at hpolar ⊢
  simpa only [χ, verticalQuotientTopCharacterHom,
    verticalQuotientCharacter_mk] using hpolar

end SymPlGH.Core
