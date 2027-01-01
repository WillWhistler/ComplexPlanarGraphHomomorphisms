module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveWLPConcreteEmitLink
public import SymPlGH.Paper.Section14RecordWiringSeriesKinds

/-!
# The old nodes in the emitted vector (Lemma 14.39 (b))

Let the content `C` of the bigon be replaced by the emitted vector `E = emitE side B₀ H₀ J`, where `pM` is the
letter of the exposed wire, `pD` its dual, the base vector `B₀` and the gathering map `H₀` carry no occurrence of a
node of the program, and the runs of the map `J` follow those of `C` (`FormRunsS`). Every node of the program other
than `pM` and `pD` occurs in no port of `pM` or `pD` (`emit_noReach_occ_any`), so in `E` it occurs only inside `J`,
and every occurrence there has an occurrence of the same letter of the node in `C` (`emitE_occ_any`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit}

section Occ

variable {ws : WordProgram} {pM pD : ℕ}

/-- **No node other than `pM` and `pD` occurs in a port of `pM` or of `pD`.** -/
theorem emit_noReach_occ_any (hFR : Cat.FlatReach) (hB : Backward ws)
    (hpM : ∃ c o, ws.getD pM .empty = .letter c o) (hpD : ws.getD pD .empty = .dual pM) (hDl : pD < ws.length)
    {q : ℕ} (hql : q < ws.length) (hqM : q ≠ pM) (hqD : q ≠ pD) (b : Bool) :
    portOccs (Cat.plusProgram ws) (Cat.flatAddr ws q) (Cat.flatAddr ws pM, b) = [] ∧
      portOccs (Cat.plusProgram ws) (Cat.flatAddr ws q) (Cat.flatAddr ws pD, b) = [] := by
  have hMl : pM < ws.length := (lt_of_dual_occ hB hpD hDl).trans hDl
  refine ⟨hFR ws hB pM q hMl hql (fun h => hqM (progReach_letter hpM h)) b,
    hFR ws hB pD q hDl hql (fun h => ?_) b⟩
  rcases progReach_dual_letter hpM hpD h with h1 | h1
  · exact hqD h1
  · exact hqM h1

end Occ

section Emit

variable {s : Record} {side : Bool} {B₀ H₀ J C : CExpr P.R.signature} {pM pD : ℕ}
  {back fwd : ℕ × ℕ → ℕ × ℕ} {bBack bFwd : ℕ → OccBlock → OccBlock} {NewM NewC : ℕ × ℕ → Prop}

/-- **An old node occurs in the emitted vector only where it occurs in the content**: every occurrence of the letter
`p` of a node other than `pM` and `pD` in `E` has an occurrence of the letter `p` of the node in `C`. -/
theorem emitE_occ_any (X : FormRunsS Cat K s J C back fwd bBack bFwd NewM NewC) (hFR : Cat.FlatReach)
    (hB : Backward s.program) (hpM : ∃ c o, s.program.getD pM .empty = .letter c o)
    (hpD : s.program.getD pD .empty = .dual pM) (hDl : pD < s.program.length)
    (hB₀ : ∀ q < s.program.length, ∀ B, ¬ OccAt (Cat.plusProgram s.program) B₀ (Cat.flatAddr s.program q) B)
    (hH₀ : ∀ q < s.program.length, ∀ B, ¬ OccAt (Cat.plusProgram s.program) H₀ (Cat.flatAddr s.program q) B) :
    ∀ q < s.program.length, q ≠ pM → q ≠ pD → ∀ p x,
      OccLetter (Cat.plusProgram s.program)
        (emitE side B₀ H₀ J (Cat.flatAddr s.program pM) (Cat.flatAddr s.program pD)) (Cat.flatAddr s.program q) p x →
      ∃ y, OccLetter (Cat.plusProgram s.program) C (Cat.flatAddr s.program q) p y := by
  intro q hql hqM hqD p x hx
  obtain ⟨hp, B, hB', rfl⟩ := (occLetter_iff _ _ _ _ _).mp hx
  have nMD := emit_noReach_occ_any (Cat := Cat) hFR hB hpM hpD hDl hql hqM hqD false
  rcases emitE_occ_cases hB' with ⟨B', h⟩ | ⟨B', h⟩ | ⟨-, -, h⟩ | ⟨-, -, h⟩ | ⟨-, h⟩
  · exact absurd h (hB₀ q hql B')
  · exact absurd h (hH₀ q hql B')
  · cases side <;> simp only [emitCup, Bool.false_eq_true, ite_false, ite_true, nMD.1, nMD.2] at h <;>
      exact absurd h List.not_mem_nil
  · rw [nMD.2] at h; exact absurd h List.not_mem_nil
  · exact ⟨_, (occLetter_iff _ _ _ _ _).mpr ⟨hp, _, X.block q hql _ h, rfl⟩⟩

end Emit

section Swap

variable {K : RecordKit} {s s' : Record} {fi κ₀ pD : ℕ} {side : Bool} {E C : CExpr P.R.signature}
  {NewE GoneC : ℕ × ℕ → Prop} {bE fE : ℕ × ℕ → ℕ × ℕ} {TE OE : List ((ℕ × ℕ) × Bool)}

/-- **A content swapped in its face keeps the old occurrences**: when every occurrence of an old letter in the new
content `E` has one in the old content `C`, and no old node occurs in a port of the node `pD` of the new readout leaf,
every occurrence of an old letter after the swap has one before it. -/
theorem Record.SwapContent.oldOccs
    (HS : Record.SwapContent Cat K s s' fi κ₀ pD side E C NewE GoneC bE fE TE OE) {N : ℕ}
    (hE : ∀ q < N, ∀ p x, OccLetter (Cat.plusProgram s.program) E (Cat.flatAddr s.program q) p x →
      ∃ y, OccLetter (Cat.plusProgram s.program) C (Cat.flatAddr s.program q) p y)
    (hD : ∀ q < N, ∀ b, portOccs (Cat.plusProgram s.program) (Cat.flatAddr s.program q)
      (Cat.flatAddr s.program pD, b) = []) :
    Record.OldOccs Cat K N s s' := by
  intro q hq p x hx
  have hnt : Record.nodeTagged Cat K s' = Record.nodeTagged Cat K s := nodeTagged_congr HS.program HS.exprs
  cases x with
  | content f y =>
    obtain ⟨hf, hy⟩ := hx
    rw [HS.program, hnt] at hy
    by_cases hfi : f = fi
    · subst hfi
      rw [HS.newC] at hy
      obtain ⟨y', hy'⟩ := hE q hq p y hy
      exact ⟨.content f y', HS.fi_lt, by rw [HS.oldC]; exact hy'⟩
    · have hc : Record.faceContent s' f = Record.faceContent s f := by
        unfold Record.faceContent; rw [HS.other f hfi]
      rw [hc] at hy
      exact ⟨.content f y, by rw [← HS.length]; exact hf, hy⟩
  | side κ c k =>
    obtain ⟨hp, hit, p', hp', kd, hkd, rfl⟩ := hx
    have hsd : Record.sideDual s' κ c = Record.sideDual s κ c := by unfold Record.sideDual; rw [HS.invs]
    rw [HS.program, hsd] at hkd
    have hil : Record.itemLen Cat s' = Record.itemLen Cat s := itemLen_of_program Cat HS.program
    rw [hil] at hp
    have hold : (κ, p') ∈ Record.crossingItems s ∨ ∃ d, (κ, p', d) ∈ Record.readoutItems s := by
      rcases hp' with h | ⟨d, h⟩
      · exact .inl ((HS.cross κ p').mp h)
      · rcases (HS.readouts κ p' d).mp h with h' | ⟨-, rfl, -⟩
        · exact .inr ⟨d, h'⟩
        · rw [hD q hq] at hkd; exact absurd hkd List.not_mem_nil
    have hκ : κ ≠ κ₀ := by
      rintro rfl
      rcases hold with h | ⟨d, h⟩
      · exact HS.freshCross p' h
      · exact HS.freshRead p' d h
    refine ⟨.side κ c _, hp, ?_, p', hold, kd, hkd, rfl⟩
    rcases hit with ⟨p'', h, hc⟩ | ⟨p'', d, h, hc⟩
    · exact .inl ⟨p'', (HS.cross κ p'').mp h, hc⟩
    · rcases (HS.readouts κ p'' d).mp h with h' | ⟨h', -, -⟩
      · exact .inr ⟨p'', d, h', hc⟩
      · exact absurd h' hκ

end Swap

section Shells

variable {s : Record} {J C U G H : CExpr P.R.signature} {pM pD : ℕ}
  {back fwd : ℕ × ℕ → ℕ × ℕ} {bBack bFwd : ℕ → OccBlock → OccBlock} {NewM NewC : ℕ × ℕ → Prop}

theorem occAt_comp_ex {W : WordProgram} {f g : CExpr P.R.signature} {Q : ℕ} {B : OccBlock}
    (h : OccAt W (.comp f g) Q B) : (∃ B', OccAt W f Q B') ∨ ∃ B', OccAt W g Q B' := by
  rcases occAt_comp0' h with ⟨-, h⟩ | ⟨-, h⟩
  · exact .inl ⟨_, h⟩
  · exact .inr ⟨_, h⟩

theorem occAt_tensor_ex {W : WordProgram} {f g : CExpr P.R.signature} {Q : ℕ} {B : OccBlock}
    (h : OccAt W (.tensor f g) Q B) : (∃ B', OccAt W f Q B') ∨ ∃ B', OccAt W g Q B' := by
  rcases occAt_tensor0' h with ⟨-, h⟩ | ⟨-, h⟩
  · exact .inl ⟨_, h⟩
  · exact .inr ⟨_, h⟩

theorem not_occAt_cup {W : WordProgram} {a : ℕ × Bool} {Q : ℕ} (h0 : portOccs W Q a = []) (B : OccBlock) :
    ¬ OccAt W (CExpr.cup (S := P.R.signature) a) Q B := fun h => by
  have := (occAt_cup_iff.mp h).2.2; rw [h0] at this; exact List.not_mem_nil this

theorem not_occAt_ident {W : WordProgram} {a : ℕ × Bool} {Q : ℕ} (h0 : portOccs W Q a = []) (B : OccBlock) :
    ¬ OccAt W (CExpr.identity (S := P.R.signature) a) Q B := fun h => by
  have := (occAt_ident_iff.mp h).2.2; rw [h0] at this; exact List.not_mem_nil this

/-- **An occurrence in a shell around `J` lies in `J`, so it has one in the content**: when every occurrence in the
shell `c` is one in `J`, every occurrence of a letter of an old node in `c` has one in `C`. -/
theorem occLetter_of_shell (X : FormRunsS Cat K s J C back fwd bBack bFwd NewM NewC) {c : CExpr P.R.signature}
    {q : ℕ} (hql : q < s.program.length)
    (hc : ∀ B, OccAt (Cat.plusProgram s.program) c (Cat.flatAddr s.program q) B →
      ∃ B', OccAt (Cat.plusProgram s.program) J (Cat.flatAddr s.program q) B') (p : ℕ) (x : ℕ × ℕ)
    (hx : OccLetter (Cat.plusProgram s.program) c (Cat.flatAddr s.program q) p x) :
    ∃ y, OccLetter (Cat.plusProgram s.program) C (Cat.flatAddr s.program q) p y := by
  obtain ⟨hp, B, hB, -⟩ := (occLetter_iff _ _ _ _ _).mp hx
  obtain ⟨B', hB'⟩ := hc B hB
  exact ⟨_, (occLetter_iff _ _ _ _ _).mpr ⟨hp, _, X.block q hql _ hB', rfl⟩⟩

variable (hFR : Cat.FlatReach) (hB : Backward s.program) (hpM : ∃ c o, s.program.getD pM .empty = .letter c o)
  (hpD : s.program.getD pD .empty = .dual pM) (hDl : pD < s.program.length)
include hFR hB hpM hpD hDl

/-- **The old occurrences of the emitted vector on the left side with another wire.** -/
theorem emitLE_occ_any (X : FormRunsS Cat K s J C back fwd bBack bFwd NewM NewC)
    (hG : ∀ q < s.program.length, ∀ B, ¬ OccAt (Cat.plusProgram s.program) G (Cat.flatAddr s.program q) B)
    (hH : ∀ q < s.program.length, ∀ B, ¬ OccAt (Cat.plusProgram s.program) H (Cat.flatAddr s.program q) B) :
    ∀ q < s.program.length, q ≠ pM → q ≠ pD → ∀ p x,
      OccLetter (Cat.plusProgram s.program)
        (emitLE G H J (Cat.flatAddr s.program pM, false) (Cat.flatAddr s.program pD, false))
        (Cat.flatAddr s.program q) p x →
      ∃ y, OccLetter (Cat.plusProgram s.program) C (Cat.flatAddr s.program q) p y := by
  intro q hql hqM hqD
  have nMD := emit_noReach_occ_any (Cat := Cat) hFR hB hpM hpD hDl hql hqM hqD false
  refine occLetter_of_shell X hql fun B h => ?_
  rcases occAt_comp_ex h with ⟨B', h⟩ | ⟨B', h⟩
  · exact absurd h (hG q hql B')
  rcases occAt_comp_ex h with ⟨B', h⟩ | ⟨B', h⟩
  · rcases occAt_tensor_ex h with ⟨B', h⟩ | ⟨B', h⟩
    · exact absurd h (hH q hql B')
    · exact absurd h (not_occAt_cup nMD.1 B')
  · rcases occAt_tensor_ex h with ⟨B', h⟩ | ⟨B', h⟩
    · exact ⟨B', h⟩
    · exact absurd h (not_occAt_ident nMD.2 B')

/-- **The old occurrences of the emitted vector on the right side with another wire.** -/
theorem emitRE_occ_any (X : FormRunsS Cat K s J C back fwd bBack bFwd NewM NewC)
    (hG : ∀ q < s.program.length, ∀ B, ¬ OccAt (Cat.plusProgram s.program) G (Cat.flatAddr s.program q) B)
    (hH : ∀ q < s.program.length, ∀ B, ¬ OccAt (Cat.plusProgram s.program) H (Cat.flatAddr s.program q) B) :
    ∀ q < s.program.length, q ≠ pM → q ≠ pD → ∀ p x,
      OccLetter (Cat.plusProgram s.program)
        (emitRE G H J (Cat.flatAddr s.program pD, false) (Cat.flatAddr s.program pD, false))
        (Cat.flatAddr s.program q) p x →
      ∃ y, OccLetter (Cat.plusProgram s.program) C (Cat.flatAddr s.program q) p y := by
  intro q hql hqM hqD
  have nMD := emit_noReach_occ_any (Cat := Cat) hFR hB hpM hpD hDl hql hqM hqD false
  refine occLetter_of_shell X hql fun B h => ?_
  rcases occAt_comp_ex h with ⟨B', h⟩ | ⟨B', h⟩
  · exact absurd h (hG q hql B')
  rcases occAt_comp_ex h with ⟨B', h⟩ | ⟨B', h⟩
  · rcases occAt_tensor_ex h with ⟨B', h⟩ | ⟨B', h⟩
    · exact absurd h (not_occAt_cup nMD.2 B')
    · exact absurd h (hH q hql B')
  · rcases occAt_tensor_ex h with ⟨B', h⟩ | ⟨B', h⟩
    · exact absurd h (not_occAt_ident nMD.2 B')
    · exact ⟨B', h⟩

/-- **The old occurrences of the emitted vector on the left side without another wire.** -/
theorem emitNLE_occ_any (X : FormRunsS Cat K s J C back fwd bBack bFwd NewM NewC)
    (hU : ∀ q < s.program.length, ∀ B, ¬ OccAt (Cat.plusProgram s.program) U (Cat.flatAddr s.program q) B) :
    ∀ q < s.program.length, q ≠ pM → q ≠ pD → ∀ p x,
      OccLetter (Cat.plusProgram s.program)
        (emitNLE U J (Cat.flatAddr s.program pM, false) (Cat.flatAddr s.program pD, false))
        (Cat.flatAddr s.program q) p x →
      ∃ y, OccLetter (Cat.plusProgram s.program) C (Cat.flatAddr s.program q) p y := by
  intro q hql hqM hqD
  have nMD := emit_noReach_occ_any (Cat := Cat) hFR hB hpM hpD hDl hql hqM hqD false
  refine occLetter_of_shell X hql fun B h => ?_
  rcases occAt_comp_ex h with ⟨B', h⟩ | ⟨B', h⟩
  · exact absurd h (hU q hql B')
  rcases occAt_comp_ex h with ⟨B', h⟩ | ⟨B', h⟩
  · exact absurd h (not_occAt_cup nMD.1 B')
  · rcases occAt_tensor_ex h with ⟨B', h⟩ | ⟨B', h⟩
    · exact ⟨B', h⟩
    · exact absurd h (not_occAt_ident nMD.2 B')

/-- **The old occurrences of the emitted vector on the right side without another wire.** -/
theorem emitNRE_occ_any (X : FormRunsS Cat K s J C back fwd bBack bFwd NewM NewC)
    (hU : ∀ q < s.program.length, ∀ B, ¬ OccAt (Cat.plusProgram s.program) U (Cat.flatAddr s.program q) B) :
    ∀ q < s.program.length, q ≠ pM → q ≠ pD → ∀ p x,
      OccLetter (Cat.plusProgram s.program)
        (emitNRE U J (Cat.flatAddr s.program pD, false) (Cat.flatAddr s.program pD, false))
        (Cat.flatAddr s.program q) p x →
      ∃ y, OccLetter (Cat.plusProgram s.program) C (Cat.flatAddr s.program q) p y := by
  intro q hql hqM hqD
  have nMD := emit_noReach_occ_any (Cat := Cat) hFR hB hpM hpD hDl hql hqM hqD false
  refine occLetter_of_shell X hql fun B h => ?_
  rcases occAt_comp_ex h with ⟨B', h⟩ | ⟨B', h⟩
  · exact absurd h (hU q hql B')
  rcases occAt_comp_ex h with ⟨B', h⟩ | ⟨B', h⟩
  · exact absurd h (not_occAt_cup nMD.2 B')
  · rcases occAt_tensor_ex h with ⟨B', h⟩ | ⟨B', h⟩
    · exact absurd h (not_occAt_ident nMD.2 B')
    · exact ⟨B', h⟩

end Shells

end SymPlGH.Paper.Section14Record
