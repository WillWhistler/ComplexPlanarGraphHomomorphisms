module

public import SymPlGH.Evaluation.Ordinary.Record.Q.QKindTables

/-!
# The flagged entries of the kinds of a type Q record at the carriers

See Lemma 17.27.

The block of a guarded role is carried by one of its letters, the carrier, the other letters routing the matrix
indices (`TagKeyBlocks`: the multiplicity strands of its `X`). So the entry of the program of a coupon that reads the
twist of a type Q record is the entry of its carrier (`carrierPos`), and for a reader of an `X` the entry of its
multiplicity strand (`readerFlag`); roles without an `X` have no flagged entry (`xFlagC`). The carrier entry of a role
is not a crossing (`carrierPos_kind_ne_zero`), nor is any entry of a reader, so the flagged positions of the programs
of the coupons and the readers are not crossings (`xFlagC_kind_ne_zero`, the hypothesis `hxk` of `qTM_flag_kind`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open SymPlGH.Core SymPlGH.Evaluation.Odd.Record LabelProp Strand Ribbon

namespace Ribbon

/-! ## The carriers of the roles -/

section Carriers

variable {N : ℕ} {W : Type}

/-- **The position of the carrier entry in the program of a role** (the carriers of `TagKeyBlocks`): the entry of the
multiplicity strands of the `X` of a split, a cup, a cap, an edge, an odd field, an odd leaf and a line exchange; the
roles without an `X` have none. -/
def carrierPos : CompiledRole N W → Option ℕ
  | .split o => some (if o then 2 else 1)
  | .cup o => some (if o then 3 else 2)
  | .cap o => some (if o then 1 else 2)
  | .edge o => some (5 + if o then 2 else 1)
  | .oddField _ _ => some 3
  | .oddLeaf _ _ => some 1
  | .exch _ o => some (8 + if o then 2 else 1)
  | _ => none

variable {L C D : ℕ} (words : W → List (LineLetter N)) (blockC : W → Fin C)

/-- **The carrier entry of a role is not a crossing.** -/
theorem carrierPos_kind_ne_zero (k : CompiledRole N W) (j : ℕ) (hj : carrierPos k = some j)
    (e : LocalEntry (lettersOf 1 (slotCount N L C) D) (slotCount N L C))
    (he : (roleProg (D := D) words blockC k)[j]? = some e) : e.1.1 ≠ 0 := by
  cases k <;> simp only [carrierPos, reduceCtorEq, Option.some.injEq] at hj <;> subst hj
  all_goals rename_i ob
  all_goals cases ob
  all_goals simp [roleProg, slotE, tabEntry] at he
  all_goals subst he
  all_goals simp

/-- A carrier position belongs to a role that is not read at its faces. -/
theorem isPlain_of_carrierPos (k : CompiledRole N W) (j : ℕ) (hj : carrierPos k = some j) : isPlain k = false := by
  cases k <;> simp_all [carrierPos, isPlain]

end Carriers

/-! ## The flagged positions of the programs of the coupons and the readers -/

section Flags

variable {N : ℕ} {W : Type} {Lp : PlanarCounting.Statement.ExactFieldPresentation}
  {T : TypedRecordTables Lp} (ρ : CompiledRoles T N W) (roleOf : Fin T.signature.coupons → CompiledRole N W)
  {d nJ : ℕ} [NeZero d] [NeZero (closedSlots N T * posBound ρ roleOf (d := d))]

/-- **The flagged position of the reader of a letter**: the multiplicity strand of a typed `X` (the third strand of
`X_true`, the second of `X_false`). -/
def readerFlag (x : Fin T.letters) : Option ℕ :=
  if ρ.letter (.odd true) = x then some 2 else if ρ.letter (.odd false) = x then some 1 else none

/-- **The flagged positions of the programs of the coupons and the readers**: the carrier of the role of a coupon, the
multiplicity strand of the reader of a typed `X`. -/
def xFlagC : Fin (withReaders T.signature).coupons → Option ℕ :=
  couponsWithReaders (fun c => carrierPos (roleOf c)) (readerFlag ρ)

/-- The kind of a keyed entry is the kind of the entry. -/
theorem keyE_kind {m : ℕ} (i : ℕ) (e : LocalEntry m (closedSlots N T)) :
    (keyE ρ roleOf (d := d) i e).1.1 = e.1.1 := rfl

/-- Mapping an entry preserves its kind. -/
theorem mapEntry_kind {m m' R R' : ℕ} (fl : Fin m → Fin m') (ft : Fin R → Fin R') (e : LocalEntry m R) :
    (mapEntry fl ft e).1.1 = e.1.1 := rfl

/-- **No flagged position of the programs of the coupons and the readers is a crossing** (the hypothesis `hxk` of the
kinds, in the form not a crossing). -/
theorem xFlagC_kind_ne_zero : ∀ c j e, xFlagC ρ roleOf c = some j →
    (progsLc ρ roleOf (d := d) (nJ := nJ) c)[j]? = some e → e.1.1 ≠ 0 := by
  intro c j e hj he
  refine Fin.addCases (motive := fun c => xFlagC ρ roleOf c = some j →
    (progsLc ρ roleOf (d := d) (nJ := nJ) c)[j]? = some e → e.1.1 ≠ 0) (fun c hj he => ?_) (fun x _ he => ?_) c hj he
  · simp only [xFlagC, couponsWithReaders, Fin.addCases_left] at hj
    simp only [progsLc, couponsWithReaders, Fin.addCases_left, couponLLc, couponLCP, couponLSP, couponLSPT,
      roleProgT_of_not_plain _ _ _ (isPlain_of_carrierPos _ _ hj), List.getElem?_mapIdx, List.getElem?_map,
      Option.map_eq_some_iff] at he
    obtain ⟨e₁, ⟨e₂, ⟨e₃, ⟨e₄, h4, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := he
    rw [keyE_kind, mapEntry_kind, mapEntry_kind]
    exact carrierPos_kind_ne_zero _ _ _ _ hj _ h4
  · simp only [progsLc, couponsWithReaders, Fin.addCases_right, readerLLc, readerLC, readerLS,
      List.getElem?_map, Option.map_eq_some_iff] at he
    obtain ⟨e₁, ⟨e₂, h2, rfl⟩, rfl⟩ := he
    obtain ⟨_, _, k, rfl⟩ := mem_readerProg (List.mem_of_getElem? h2)
    rw [keyE_kind, mapEntry_kind, mapEntry_kind]
    exact one_ne_zero

end Flags

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
