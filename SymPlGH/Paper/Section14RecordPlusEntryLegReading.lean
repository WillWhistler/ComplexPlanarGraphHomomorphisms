module

public import SymPlGH.Even.Direct.TurnValues

/-!
# The slot printed by one member of the typed oracle (Section 14.10, Lemma 14.47; Lemma 14.37)

A member of an oracle table typed at the lifts of its letters (`TypedSelL`) prints, at every selected letter, a slot
of the typed letter of its datum (`den_typedSelL_typed`); at a reference datum the global slot of that slot is the
image of the global slot of the start of its label under the value of the product of the member and the decorations of
the datum (`turnValue_of_slotRel`), at a start variable read by the start reader of its label. So the first slot
printed by a member whose datum is a reference is the image of the start variable under that value
(`memberSlot_typed`): the reading of one member, as the reading of the turn coordinates of an expression
(`turnSlot_typed`) is of all its word nodes at once.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

section Member

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H] [Fintype H]
  {T : LiftedLetters RT R₀.letters H} {lo : Letter → Fin R₀.letters} {tl : Letter → H → Letter}
  {loT : Letter → Fin RT.letters} {A : H → Matrix RT.Reg RT.Reg L.K} {act : H → RT.Perms → RT.Perms}
  {readers : Fin R₀.letters → ℕ} {hreaders : ∀ l a, RT.readerCount (T.lo l a) = readers a}
  {τ : H → Equiv.Perm (Σ s, Fin (RT.slots s))} (hτ : SlotTwist T A act readers hreaders τ)
  (st : ℕ × ℕ → H × Fin R₀.letters)

/-- **The global slot of a reference datum is the image of the start under the value of its group word**: at a slot
of a datum `dl` at position `m` of the data, related to it, the global slot is the image of the global slot of the
start of the label of `dl` under the value of the product of its member and its decorations over the base. -/
theorem turnValue_of_slotRel (D₀ : DecoReading R₀) (untyped : Fin RT.letters → Fin R₀.letters) (P : DecoProgram)
    (base : List GroupWordNode) (hbase : base[0]? = some .one) (leaf : ℕ → RT.Perms × H)
    (data : List (SlotDatum RT)) (m : ℕ) (dl : ℕ × DecoLetter) (hdm : data[m]? = some (.inl dl))
    (e : Σ a : Fin RT.letters, Fin (RT.readerCount a))
    (hrel : SlotRel hτ st D₀ untyped P (pairValue hτ.act hτ.mul base leaf) (loT := loT) e (.inl dl)) :
    ∃ is : Fin (RT.slots (RT.letterSort (T.lo (st dl.2.2.1).1 (st dl.2.2.1).2))),
      is.val = (D₀.start dl.2.2.1 (untyped (loT dl.2.1))).val ∧
      (⟨RT.letterSort e.1, RT.readerSlot e.1 e.2⟩ : Σ s, Fin (RT.slots s)) =
        turnValue H τ base P data leaf m ⟨RT.letterSort (T.lo (st dl.2.2.1).1 (st dl.2.2.1).2), is⟩ := by
  obtain ⟨x, i⟩ := e
  obtain ⟨-, is, his, heq⟩ := hrel
  refine ⟨is, his, ?_⟩
  have hes : ∀ e ∈ turnEntries H base P data, e.1 < base.length ∧ ∀ h ∈ e.2, h < base.length := by
    intro e he
    obtain ⟨sd', -, rfl⟩ := List.mem_map.mp he
    cases sd' with
    | inl dl' =>
        refine ⟨guardAddr_lt hbase _, fun h hh => ?_⟩
        obtain ⟨h', -, rfl⟩ := List.mem_map.mp hh
        exact guardAddr_lt hbase _
    | inr _ => exact ⟨(List.getElem?_eq_some_iff.mp hbase).1, fun h hh => absurd hh List.not_mem_nil⟩
  obtain ⟨-, -, hval⟩ := productWords_spec
    (fun j => (⟨(leaf j).1, (leaf j).2⟩ : RT.Perms ⋊[actHom hτ.act hτ.mul] H)) _ base hes
  have hent : (turnEntries H base P data)[m]? =
      some (guardAddr base dl.1, (dl.2.2.2.map (decoOfAddr H P)).map (guardAddr base)) := by
    simp [turnEntries, hdm]
  obtain ⟨w, hw, hwv⟩ := hval m _ hent
  unfold turnValue
  rw [heq, show (productWords base (turnEntries H base P data)).2.getD m 0 = w by
    rw [List.getD_eq_getElem?_getD, hw, Option.getD_some]]
  rw [pairValue_list hτ.act hτ.mul, ← listHom_apply hτ.act hτ.mul]
  congr 2
  change _ = groupWordValue (productWords base (turnEntries H base P data)).1
    (fun j => (⟨(leaf j).1, (leaf j).2⟩ : RT.Perms ⋊[actHom hτ.act hτ.mul] H)) w
  rw [hwv, groupWordValue_guardAddr hbase, List.map_map]
  unfold decoPair
  congr 1
  rw [List.map_map]
  apply congrArg List.prod
  refine List.map_congr_left fun k _ => ?_
  exact (groupWordValue_guardAddr hbase _ _).symm

/-- **The first slot printed by a typed member whose first datum is a reference** (the reading of one member of the
oracle table): when the member `σ` at the offset `off` is typed at the lifts of its letters, the first slot `u`
printed by the typed oracle at `off` is a slot `i` of a letter `x` whose global slot is the image of the global slot of
the start variable `sv`, read by its reader, under the value of the product of the member and the decorations of the
datum, wherever that datum stands in a list of data. -/
theorem memberSlot_typed [RT.PrincipalReaders] {d : ℕ} (hr : ∀ a, RT.readerCount a ≤ d) (hpos : ∀ a, 0 < readers a)
    (hreaders₀ : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a) (hlo : ∀ x l, loT (tl x l) = T.lo l (lo x))
    (hdual : ∀ x l, tl (dualLetter x) (T.σ (lo x) * l) = dualLetter (tl x l))
    (hsd : ∀ y, RT.letterSort (loT (dualLetter y)) = RT.letterSort (loT y)) (D₀ : DecoReading R₀)
    (untyped : Fin RT.letters → Fin R₀.letters) (hcount : ∀ a, R₀.readerCount (untyped a) = RT.readerCount a)
    (P : DecoProgram) (base : List GroupWordNode) (hbase : base[0]? = some .one) (leaf : ℕ → RT.Perms × H)
    (κ : ℕ → H)
    (hκ : ∀ i u, TypesNode T lo st (fun h => (pairValue hτ.act hτ.mul base leaf h).right) P i u →
      TypesNode T lo st (fun h => (pairValue hτ.act hτ.mul base leaf h).right) P i (κ i))
    (turns : List (ℕ × DecoSel R₀ ℕ)) (lifts : List (List H)) (off : ℕ) (σ : DecoSel R₀ ℕ)
    (hσ : turns.lookup off = some σ)
    (hsel : TypedSelL T lo st (fun h => (pairValue hτ.act hτ.mul base leaf h).right) P σ (lifts.getD off []))
    (dl : ℕ × DecoLetter) (hdl : (selDataL T lo tl hreaders₀ P σ (lifts.getD off []))[0]? = some (.inl dl))
    (kind : ℕ → LabShape RT.letters) (ps : List ℕ) (sv : ℕ) (y : List (Fin d))
    (hstart : kind (ps.getD sv 0) = .reader (T.lo (st dl.2.2.1).1 (st dl.2.2.1).2) ∧
      (y[sv]?).map Fin.val = some (D₀.start dl.2.2.1 (untyped (loT dl.2.1))).val)
    (data : List (SlotDatum RT)) (m : ℕ) (hdm : data[m]? = some (.inl dl)) :
    ∃ u : Fin d, (selTurns hr (DecoSel.den (typedDecoProgram T lo tl P)
        (tdReading D₀ loT untyped hcount (fun h => (pairValue hτ.act hτ.mul base leaf h).left) P act κ)
        (tdOracleL T lo hreaders₀ P (tableOracle turns fun m => (pairValue hτ.act hτ.mul base leaf m).left) lifts
          off)))[0]? = some u ∧
      ∃ (x : Fin RT.letters) (i : Fin (RT.readerCount x)), u.val = i.val ∧
        ∀ (xs : Fin RT.letters) (is : Fin (RT.readerCount xs)), kind (ps.getD sv 0) = .reader xs →
          (y[sv]?).map Fin.val = some is.val →
          (⟨RT.letterSort x, RT.readerSlot x i⟩ : Σ s, Fin (RT.slots s)) =
            turnValue H τ base P data leaf m ⟨RT.letterSort xs, RT.readerSlot xs is⟩ := by
  have key := den_typedSelL_typed hτ st hpos hreaders₀ hlo hdual hsd D₀ untyped hcount P
    (pairValue hτ.act hτ.mul base leaf) κ hκ σ (lifts.getD off []) hsel
  obtain ⟨e, he, hrel⟩ := forall₂_getElem? key hdl
  have hor : tdOracleL T lo hreaders₀ P (tableOracle turns fun m => (pairValue hτ.act hτ.mul base leaf m).left) lifts
      off = typedSelL T lo hreaders₀ P (σ.map fun h => (pairValue hτ.act hτ.mul base leaf h).left)
        (lifts.getD off []) := by
    simp only [tdOracleL, tableOracle, hσ, Option.getD_some]
  refine ⟨⟨e.2.val, lt_of_lt_of_le e.2.isLt (hr e.1)⟩, ?_, e.1, e.2, rfl, ?_⟩
  · rw [hor]
    simp only [selTurns, List.getElem?_map, he, Option.map_some]
  · intro xs is hks hy
    obtain ⟨is₀, his₀, hv⟩ := turnValue_of_slotRel hτ st D₀ untyped P base hbase leaf data m dl hdm e hrel
    rw [hv]
    have hx : xs = T.lo (st dl.2.2.1).1 (st dl.2.2.1).2 := by
      rw [hstart.1] at hks
      exact (LabShape.reader.inj hks).symm
    subst hx
    have hv' : is.val = is₀.val := by
      rw [hstart.2] at hy
      simp only [Option.some.injEq] at hy
      rw [his₀, hy]
    have hs : (⟨RT.letterSort (T.lo (st dl.2.2.1).1 (st dl.2.2.1).2), is₀⟩ : Σ s, Fin (RT.slots s)) =
        ⟨RT.letterSort (T.lo (st dl.2.2.1).1 (st dl.2.2.1).2), RT.readerSlot (T.lo (st dl.2.2.1).1 (st dl.2.2.1).2) is⟩ :=
      Sigma.ext rfl (heq_of_eq (Fin.ext (by rw [RT.readerSlot_val]; exact hv'.symm)))
    rw [hs]

end Member

end SymPlGH.Record.Direct
