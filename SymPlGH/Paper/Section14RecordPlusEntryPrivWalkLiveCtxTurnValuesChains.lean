module

public import SymPlGH.Paper.Section14RecordPlusEntryPrivWalkLiveCtxTurnValuesSorts
public import SymPlGH.Paper.Section14RecordPlusEntryPrivReadingLifts

/-!
# A reference datum reached by a chain is typed at its start (Section 14.10, Lemma 14.47;
Lemma 14.37)

A reference datum labelled `(v, 0)` by a variable `v` of a closed expression is typed at its start reader of the route
read at the marks of the variables (`SlotSort`) as soon as a bijection following the list of the product of its member
and its decorations carries a typed letter of the leaf of the reader of `v` to a typed letter of the sort of the letter
of the datum (`SlotChain`, `slotSort_of_slotChain`): the start reader is the reader of the kind of `v`, which is the
typed letter of its leaf (`leafEntry_eq_of_liftKind`), and the bijection carries its sort by the twist of the value
(`follows_listHom_sort`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Record.EvenProg (inPC outPC)

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} [RT.PrincipalReaders] {H : Type} [Group H] [Fintype H]
  (T : LiftedLetters RT R₀.letters H) (loT : Letter → Fin RT.letters) {A : H → Matrix RT.Reg RT.Reg L.K}
  {act : H → RT.Perms → RT.Perms} {hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a}
  {τ : H → Equiv.Perm (Σ s, Fin (RT.slots s))} (hτ : SlotTwist T A act R₀.readerCount hreaders τ)
  (X : CompressedExpansion R₀.signature) (ws : WordProgram) (pv : ℕ → RT.Perms ⋊[actHom hτ.act hτ.mul] H)
  (P : DecoProgram) (c : CExpr R₀.signature)

/-- **A reference datum reached by a chain from the reader of the variable of its label** (Lemma 14.47): a
typed letter `a` of the leaf of the reader of the variable `v` of its label in `c`, and a bijection following the list
of the product of its member and its decorations from `a` to a typed letter `a'` of the sort of the letter of the
datum. -/
def SlotChain (d : ℕ × DecoLetter) : Prop :=
  ∃ (x₀ : ℕ × ℕ) (a a' : Fin RT.letters) (φ : Equiv.Perm ℕ), (x₀, d.2.2.1.1) ∈ varLetters c 0 0 ∧
    LeafEntry T (inPC T X ws) (outPC T X ws) X ws 1 c 0 x₀ a ∧
    Follows φ (listHom hτ.act hτ.mul (pv d.1 * decoPair hτ pv P d.2)) a a' ∧
    RT.letterSort a' = RT.letterSort (loT d.2.1)

variable {T loT hτ X ws pv P c}

/-- **A reference datum labelled by a variable and reached by a chain is typed at its start**: at
the start readers of the route of a closed expression read at the marks of its variables. -/
theorem slotSort_of_slotChain (hpos : ∀ a, 0 < R₀.readerCount a) {E : OExpr R₀.signature [] []} {ps : List ℕ}
    (hE : CExpr.expandVars X ws c = some (⟨[], [], E⟩, ps)) (mk : StartMarks) (hmk : mk.1 = varMarks (nVars c))
    (a₀ : ℕ × ℕ → Fin R₀.letters) {d : ℕ × DecoLetter} (h0 : d.2.2.1.2 = 0)
    (hch : SlotChain T loT hτ X ws pv P c d) :
    SlotSort T loT hτ (routeStart T X ws c mk a₀) pv P d := by
  obtain ⟨x₀, a, a', φ, hv, ha, hf, hcar⟩ := hch
  obtain ⟨-, hvlt, b, hb⟩ := varKinds_of_varLetters c 0 0 hv
  simp only [Nat.zero_add, Nat.sub_zero] at hvlt hb
  have hkv := varKinds_eq_offsets T X ws c
  have hvl : d.2.2.1.1 < (CExpr.liftOffsets T X ws c).length := by
    rw [← List.length_map (f := Prod.fst), ← hkv]
    exact (List.getElem?_eq_some_iff.mp hb).1
  obtain ⟨⟨o, π⟩, hx⟩ : ∃ x, (CExpr.liftOffsets T X ws c)[d.2.2.1.1]? = some x :=
    ⟨_, List.getElem?_eq_getElem hvl⟩
  have ho : o = some b := by
    have := hb
    rw [hkv, List.getElem?_map, hx] at this
    simpa using this
  subst ho
  have hl : d.2.2.1 = (d.2.2.1.1, 0) := by rw [← h0]
  have hst : routeStart T X ws c mk a₀ d.2.2.1 = (π, b) := by
    rw [hl]
    simp [routeStart, hmk, find?_varMarks (nVars c) hvlt, hx]
  have hab : a = T.lo π b :=
    leafEntry_eq_of_liftKind T X ws hE _ hv ha (liftKind_var_of_offset T X ws hE hx)
  subst hab
  have hF := follows_listHom_sort hτ hpos hf
  unfold SlotSort
  rw [hst]
  exact hF.symm.trans hcar

/-! ## The value of a reference slot and the start readers over a longer program -/

variable (T hτ) in
/-- **The value of a reference slot is the list of the product of its member and its decorations** at the values of the
group words: at a base whose first node is the unit. -/
theorem turnValue_at_inl_pair (base : List GroupWordNode) (hbase : base[0]? = some .one)
    (leaf : ℕ → RT.Perms × H) (P : DecoProgram) (data : List (SlotDatum RT))
    {m : ℕ} {dl : ℕ × DecoLetter} (hdm : data[m]? = some (.inl dl)) :
    turnValue H τ base P data leaf m =
      listHom hτ.act hτ.mul (pairValue hτ.act hτ.mul base leaf dl.1 *
        decoPair hτ (pairValue hτ.act hτ.mul base leaf) P dl.2) := by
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
  symm
  unfold turnValue
  rw [show (productWords base (turnEntries H base P data)).2.getD m 0 = w by
    rw [List.getD_eq_getElem?_getD, hw, Option.getD_some]]
  rw [pairValue_list hτ.act hτ.mul, ← listHom_apply hτ.act hτ.mul]
  apply congrArg (listHom hτ.act hτ.mul)
  change _ = groupWordValue (productWords base (turnEntries H base P data)).1
    (fun j => (⟨(leaf j).1, (leaf j).2⟩ : RT.Perms ⋊[actHom hτ.act hτ.mul] H)) w
  rw [hwv, groupWordValue_guardAddr hbase, List.map_map]
  unfold decoPair
  congr 1
  rw [List.map_map]
  apply congrArg List.prod
  refine List.map_congr_left fun k _ => ?_
  exact (groupWordValue_guardAddr hbase _ _).symm

/-- **A reference slot followed from the reader of the variable of its label is reached by a chain**: a bijection
following the value of the slot (`turnValue`) from a typed letter of the leaf of the reader of the variable of its
label to a typed letter of the sort of its letter gives `SlotChain` at the values of the group words. -/
theorem slotChain_of_follows (base : List GroupWordNode) (hbase : base[0]? = some .one) (leaf : ℕ → RT.Perms × H)
    (data : List (SlotDatum RT)) {m : ℕ} {dl : ℕ × DecoLetter} (hdm : data[m]? = some (.inl dl))
    (h : ∃ (x₀ : ℕ × ℕ) (a a' : Fin RT.letters) (φ : Equiv.Perm ℕ), (x₀, dl.2.2.1.1) ∈ varLetters c 0 0 ∧
      LeafEntry T (inPC T X ws) (outPC T X ws) X ws 1 c 0 x₀ a ∧
      Follows φ (turnValue H τ base P data leaf m) a a' ∧ RT.letterSort a' = RT.letterSort (loT dl.2.1)) :
    SlotChain T loT hτ X ws (pairValue hτ.act hτ.mul base leaf) P c dl := by
  obtain ⟨x₀, a, a', φ, hv, ha, hf, he⟩ := h
  rw [turnValue_at_inl_pair T hτ base hbase leaf P data hdm] at hf
  exact ⟨x₀, a, a', φ, hv, ha, hf, he⟩

variable (T X) in
/-- **The offsets of the variables of an expression with its ports in a program are those over a longer program.** -/
theorem liftOffsets_append (more : WordProgram) :
    ∀ (c : CExpr R₀.signature), c.PortsBelow ws.length →
      CExpr.liftOffsets T X (ws ++ more) c = CExpr.liftOffsets T X ws c
  | .occ _, _ => rfl
  | .read _, _ => rfl
  | .select _, _ => rfl
  | .identity _, _ => rfl
  | .cup _, _ => rfl
  | .cap _, _ => rfl
  | .table _ _ _, _ => rfl
  | .comp f g, h => by
      simp only [CExpr.liftOffsets]; rw [liftOffsets_append more f h.1, liftOffsets_append more g h.2]
  | .tensor f g, h => by
      simp only [CExpr.liftOffsets]
      rw [liftOffsets_append more f h.1, liftOffsets_append more g h.2, outLettersC_append more trivial g h.2]

variable (T X) in
/-- **The start readers of the route of an expression with its ports in a program are those over a longer
program.** -/
theorem routeStart_append (more : WordProgram) (c : CExpr R₀.signature) (hc : c.PortsBelow ws.length)
    (mk : StartMarks) (a₀ : ℕ × ℕ → Fin R₀.letters) :
    routeStart T X (ws ++ more) c mk a₀ = routeStart T X ws c mk a₀ := by
  funext lab
  simp only [routeStart, liftOffsets_append T X more c hc]

end SymPlGH.Paper.Section14Record
