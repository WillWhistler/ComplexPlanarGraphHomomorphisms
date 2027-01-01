module

public import SymPlGH.Paper.Section14RecordPlusEntryPrivWalkLiveCtxTurnValuesChains

/-!
# A reference datum typed at its start is reached by a chain (Section 14.10, Lemma 14.47;
Lemma 14.37)

The list of a value follows the move of its slot permutation from a typed letter `T.lo l a` to `T.lo (l t⁻¹) a`, `t` the
twist of the value (`follows_listHom`). So a reference datum typed at its start (`SlotSort`) whose label is a variable
read at a typed letter of the sort of its start reader is reached by a chain (`SlotChain`, `slotChain_of_slotSort`), the
converse of `slotSort_of_slotChain`. At the value of a reference slot read off the group words (`turnValue`), the
same holds for a bijection following the value of the slot (`slotFollows_of_slotSort`), and the sort of the end depends
only on the sort of the start and on the value (`slotFollows_congr`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Record.EvenProg (inPC outPC)

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} [RT.PrincipalReaders] {H : Type} [Group H] [Fintype H]
  {T : LiftedLetters RT R₀.letters H} {loT : Letter → Fin RT.letters} {A : H → Matrix RT.Reg RT.Reg L.K}
  {act : H → RT.Perms → RT.Perms} {hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a}
  {τ : H → Equiv.Perm (Σ s, Fin (RT.slots s))} {hτ : SlotTwist T A act R₀.readerCount hreaders τ}
  {X : CompressedExpansion R₀.signature} {ws : WordProgram} {pv : ℕ → RT.Perms ⋊[actHom hτ.act hτ.mul] H}
  {P : DecoProgram} {c : CExpr R₀.signature}

/-- **A reference datum typed at its start is reached by a chain**: when a variable letter `x₀` of
the variable of its label is read at a typed letter `a` of the sort of the start reader `st` of its label. -/
theorem slotChain_of_slotSort (hpos : ∀ a, 0 < R₀.readerCount a) (st : ℕ × ℕ → H × Fin R₀.letters)
    {d : ℕ × DecoLetter} {x₀ : ℕ × ℕ} {a : Fin RT.letters} (hv : (x₀, d.2.2.1.1) ∈ varLetters c 0 0)
    (ha : LeafEntry T (inPC T X ws) (outPC T X ws) X ws 1 c 0 x₀ a)
    (hsa : RT.letterSort a = RT.letterSort (T.lo (st d.2.2.1).1 (st d.2.2.1).2))
    (hs : SlotSort T loT hτ st pv P d) :
    SlotChain T loT hτ X ws pv P c d := by
  obtain ⟨la, aa, rfl⟩ := leafEntry_lo ha
  set V := pv d.1 * decoPair hτ pv P d.2 with hV
  have hf := follows_listHom hτ V la aa
  refine ⟨x₀, _, _, _, hv, ha, hf, ?_⟩
  have h1 := letterSort_mul_right_congr hτ hpos V.right⁻¹ hsa
  rw [h1]
  exact hs

/-- **A bijection following the value of a reference slot from a typed letter of the sort of the start reader of its
label ends at the sort of its letter exactly when the datum is typed at its start** (only the sort of the end is
determined): at the values of the group words. -/
theorem slotFollows_of_slotSort (hpos : ∀ a, 0 < R₀.readerCount a) (st : ℕ × ℕ → H × Fin R₀.letters)
    (base : List GroupWordNode) (hbase : base[0]? = some .one) (leaf : ℕ → RT.Perms × H)
    (data : List (SlotDatum RT)) {m : ℕ} {dl : ℕ × DecoLetter} (hdm : data[m]? = some (.inl dl))
    {x₀ : ℕ × ℕ} {a : Fin RT.letters} (hv : (x₀, dl.2.2.1.1) ∈ varLetters c 0 0)
    (ha : LeafEntry T (inPC T X ws) (outPC T X ws) X ws 1 c 0 x₀ a)
    (hsa : RT.letterSort a = RT.letterSort (T.lo (st dl.2.2.1).1 (st dl.2.2.1).2))
    (hs : SlotSort T loT hτ st (pairValue hτ.act hτ.mul base leaf) P dl) :
    ∃ (x₀ : ℕ × ℕ) (a a' : Fin RT.letters) (φ : Equiv.Perm ℕ), (x₀, dl.2.2.1.1) ∈ varLetters c 0 0 ∧
      LeafEntry T (inPC T X ws) (outPC T X ws) X ws 1 c 0 x₀ a ∧
      Follows φ (turnValue H τ base P data leaf m) a a' ∧ RT.letterSort a' = RT.letterSort (loT dl.2.1) := by
  obtain ⟨x₁, b, b', φ, h1, h2, h3, h4⟩ := slotChain_of_slotSort hpos st hv ha hsa hs
  refine ⟨x₁, b, b', φ, h1, h2, ?_, h4⟩
  rw [turnValue_at_inl_pair T hτ base hbase leaf P data hdm]
  exact h3

omit [RT.PrincipalReaders] [Fintype H] in
/-- **A bijection following a value from a letter follows it from every letter of the same sort**, to a letter of the
same sort as its end: the transfer of the chain condition of a slot between two expressions with the same value. -/
theorem slotFollows_congr {Φ Ψ : Equiv.Perm (Σ s, Fin (RT.slots s))} (hΦ : Φ = Ψ) {φ : Equiv.Perm ℕ}
    {a a' b : Fin RT.letters} (hf : Follows φ Φ a a') (hab : RT.letterSort a = RT.letterSort b) :
    Follows φ Ψ b a' := by
  subst hΦ
  exact hf.congr_sort hab rfl

end SymPlGH.Paper.Section14Record
