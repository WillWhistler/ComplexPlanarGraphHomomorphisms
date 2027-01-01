module

public import SymPlGH.Even.Direct.TD.TDCapCancelL
public import SymPlGH.Even.Direct.TD.TDReaders

/-!
# The read entries of a live cap at the typed datum

Lemma 14.34, read at the typed datum (Lemmas 14.24, 14.34 and 14.37).

At a read pair of a cap, a letter `u` on a run of the first port typed at `l₁` with the member `a` and its dual on the
mirrored run of the second port typed at `l₂ = σ_u l₁` with the member `b`, the two reads are the images of one global
slot `z` under the lists of `a` and of `b` times the decorations of `u`. When the two reads have one slot, the two
lists agree at `z`, so a position carried at the entering letter under `m` is carried at the leaving letter under
`m a⁻¹ b`, and conversely under `m b⁻¹ a` (`tdCarried_capPair`): the read entries of a live cap hold as the carried
entries they repeat.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

section Slots

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} (mr : MemberReading R₀ RT) (P : DecoProgram)

/-- **The letters of the decorated letters of segments** are the letters of the segments. -/
theorem tagLetters_segTags {G : Type} : ∀ (S : List (ℕ × Bool)) (M : List G), S.length ≤ M.length →
    mr.tagLetters (segTags P S M) = (S.map (mr.segLettersR P)).flatten
  | [], _, _ => by simp [segTags, MemberReading.tagLetters]
  | _ :: _, [], h => by simp at h
  | s :: S, m :: M, h => by
      have ih := tagLetters_segTags S M (by simpa using h)
      simp only [segTags, List.zipWith_cons_cons, List.flatten_cons, List.map_cons] at ih ⊢
      rw [mr.tagLetters_append, ih]
      congr 1
      simp [MemberReading.tagLetters, MemberReading.segLettersR, Function.comp_def]

/-- **Equal slots of a port read under two lists of members give equal slots at a run of one letter**: read from a
lift, the letter of the run `i` is read at the lift after the runs before it under the member of the run. -/
theorem slot_run_of_den (segs : ℕ → List (ℕ × Bool)) (q : ℕ × Bool) {ms ms' : List AccTerm}
    (hl : ms.length = (segs q.1).length) (hl' : ms'.length = (segs q.1).length) (ev : AccTerm → mr.M)
    (l : mr.Lift)
    (hden : (mr.den P l ((runSel segs q ms).map ev)).map (fun s => (s.2 : ℕ)) =
      (mr.den P l ((runSel segs q ms').map ev)).map (fun s => (s.2 : ℕ)))
    {i : ℕ} (hi : i < (segs q.1).length) {u : DecoLetter}
    (hu : decoWordAt P ((portSegsW segs q).getD i (0, false)).1 ((portSegsW segs q).getD i (0, false)).2 = [u]) :
    ((mr.sel (mr.afterSegs P l ((portSegsW segs q).take i)) (ev (ms.getD i .one)) u).2 : ℕ) =
      (mr.sel (mr.afterSegs P l ((portSegsW segs q).take i)) (ev (ms'.getD i .one)) u).2 := by
  set S := portSegsW segs q with hS
  have hLS : S.length = (segs q.1).length := length_portSegsW segs q
  have hiS : i < S.length := by rw [hLS]; exact hi
  have hsplit : ∀ M : List AccTerm, M.length = (segs q.1).length →
      (mr.den P l ((runSel segs q M).map ev)).map (fun s => (s.2 : ℕ)) =
        (mr.readTagged l (segTags P (S.take i) ((M.map ev).take i))).map (fun s => (s.2 : ℕ)) ++
          ((mr.sel (mr.afterSegs P l (S.take i)) (ev (M.getD i .one)) u).2 : ℕ) ::
            (mr.readTagged (mr.step (mr.afterSegs P l (S.take i)) (mr.lo u.1))
              (segTags P (S.drop (i + 1)) ((M.map ev).drop (i + 1)))).map (fun s => (s.2 : ℕ)) := by
    intro M hM
    have hiM : i < (M.map ev).length := by rw [List.length_map, hM]; exact hi
    rw [runSel_map_any, MemberReading.den_runSel_reading]
    show (mr.readTagged l (segTags P S (M.map ev))).map _ = _
    have hSd : S = S.take i ++ (S.getD i (0, false)) :: S.drop (i + 1) := by
      rw [List.getD_eq_getElem _ _ hiS, ← List.drop_eq_getElem_cons hiS, List.take_append_drop]
    have hMd : M.map ev = (M.map ev).take i ++ ev (M.getD i .one) :: (M.map ev).drop (i + 1) := by
      rw [← List.getD_map M AccTerm.one ev, List.getD_eq_getElem _ _ hiM, ← List.drop_eq_getElem_cons hiM,
        List.take_append_drop]
    have hlt : (S.take i).length = ((M.map ev).take i).length := by
      simp only [List.length_take, List.length_map, hM, hLS]
    have hlet : mr.tagLetters (segTags P (S.take i) ((M.map ev).take i)) =
        ((S.take i).map (mr.segLettersR P)).flatten := tagLetters_segTags mr P _ _ (le_of_eq hlt)
    conv_lhs => rw [hSd, hMd]
    rw [segTags_append P _ _ _ _ hlt, MemberReading.readTagged_append, List.map_append, hlet]
    simp only [segTags, List.zipWith_cons_cons, List.flatten_cons, hu, List.map_cons, List.map_nil,
      List.cons_append, List.nil_append, MemberReading.readTagged, List.map_cons]
    rfl
  have e := hden
  rw [hsplit ms hl, hsplit ms' hl'] at e
  have hlen : ((mr.readTagged l (segTags P (S.take i) ((ms.map ev).take i))).map (fun s => (s.2 : ℕ))).length =
      ((mr.readTagged l (segTags P (S.take i) ((ms'.map ev).take i))).map (fun s => (s.2 : ℕ))).length := by
    simp only [List.length_map, MemberReading.length_readTagged]
    have h1 := congrArg List.length (tagLetters_segTags mr P (S.take i) ((ms.map ev).take i)
      (by simp [hl, hLS]))
    have h2 := congrArg List.length (tagLetters_segTags mr P (S.take i) ((ms'.map ev).take i)
      (by simp [hl', hLS]))
    simp only [MemberReading.tagLetters, List.length_map] at h1 h2
    rw [h1, h2]
  exact (List.cons.inj (List.append_inj e hlen).2).1

end Slots

section TD

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H] [Fintype H]
  (T : LiftedLetters RT R₀.letters H) (lo : Letter → Fin R₀.letters) (tl : Letter → H → Letter)
  (loT : Letter → Fin RT.letters) {A : H → Matrix RT.Reg RT.Reg L.K} {act : H → RT.Perms → RT.Perms}
  {hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a}
  {τ : H → Equiv.Perm (Σ s, Fin (RT.slots s))} (hτ : SlotTwist T A act R₀.readerCount hreaders τ)
  (pv : ℕ → RT.Perms ⋊[actHom hτ.act hτ.mul] H) (D₀ : DecoReading R₀)
  (untyped : Fin RT.letters → Fin R₀.letters) (hcount : ∀ a, R₀.readerCount (untyped a) = RT.readerCount a)
  (P : DecoProgram) (κ : ℕ → H) (st : ℕ × ℕ → H × Fin R₀.letters)
variable [RT.PrincipalReaders]

local notation "𝕄" => RT.Perms ⋊[actHom hτ.act hτ.mul] H
local notation "𝓡" => rdTD T lo tl loT hτ pv D₀ untyped hcount P κ

/-- **A carried position moves across a read pair of one slot** (Lemmas 14.24 and 14.34). Let `u` be
the letter of a run of the first port, typed at `l₁` with the member `a`, and its dual the letter of
the mirrored run of the second port, typed at `l₂ = σ_u l₁` with the member `b`, the two reads of one slot. A position
carried at `u` under `m` is carried at its dual under `m a⁻¹ b`, and a position carried at the dual under `m` is
carried at `u` under `m b⁻¹ a`. -/
theorem tdCarried_capPair (I : TDInputs T lo tl loT hτ pv D₀ untyped P κ st) {u : DecoLetter} {sF sP : ℕ × Bool}
    (hF : decoWordAt P sF.1 sF.2 = [u]) (hP : decoWordAt P sP.1 sP.2 = [DecoLetter.dual u]) {l1 l2 : H}
    (h21 : l2 = T.σ (lo u.1) * l1) {a b : 𝕄}
    (ha : TypesPort T lo st (fun h => (pv h).right) P sF (l1 * a.right))
    (hb : TypesPort T lo st (fun h => (pv h).right) P sP (l2 * b.right))
    (hslot : (((𝓡).sel l1 a u).2 : ℕ) = ((𝓡).sel l2 b (DecoLetter.dual u)).2)
    {d : ℕ} (c : CExpr RT.signature) (y : List (Fin d)) (i : ℕ) (m : 𝕄) :
    (TDCarried T lo hτ pv D₀ P st c y (sF.1, 0, sF.2) i m →
      TDCarried T lo hτ pv D₀ P st c y (sP.1, 0, sP.2) i (m * a⁻¹ * b)) ∧
    (TDCarried T lo hτ pv D₀ P st c y (sP.1, 0, sP.2) i m →
      TDCarried T lo hτ pv D₀ P st c y (sF.1, 0, sF.2) i (m * b⁻¹ * a)) := by
  obtain ⟨is₀, his₀, rA⟩ := globalSlot_singleTD T lo tl loT hτ pv D₀ untyped hcount P κ st I hF l1 a ha
  obtain ⟨is₁, his₁, rB₀⟩ := globalSlot_singleTD T lo tl loT hτ pv D₀ untyped hcount P κ st I hP l2 b hb
  have hv₁ : is₁.val = is₀.val := his₁.trans ((I.startDual u.2.1 u.1).trans his₀.symm)
  have rB : (⟨RT.letterSort ((𝓡).sel l2 b (DecoLetter.dual u)).1,
      RT.readerSlot _ ((𝓡).sel l2 b (DecoLetter.dual u)).2⟩ :
      Σ s, Fin (RT.slots s)) = listHom hτ.act hτ.mul (b * decoPairU hτ.act hτ.mul pv u) ⟨_, is₀⟩ :=
    rB₀.trans (congrArg (⇑(listHom hτ.act hτ.mul (b * decoPairU hτ.act hτ.mul pv u))) (sigma_slot_ext rfl hv₁))
  have hsort : (listHom hτ.act hτ.mul (a * decoPairU hτ.act hτ.mul pv u) ⟨_, is₀⟩).1 =
      (listHom hτ.act hτ.mul (b * decoPairU hτ.act hτ.mul pv u) ⟨_, is₀⟩).1 := by
    rw [← rA, ← rB]
    subst h21
    exact (letterSort_dualRead_td T lo tl loT hτ pv D₀ untyped hcount P κ st I u l1 a b).symm
  have hab : listHom hτ.act hτ.mul (a * decoPairU hτ.act hτ.mul pv u) ⟨_, is₀⟩ =
      listHom hτ.act hτ.mul (b * decoPairU hτ.act hτ.mul pv u) ⟨_, is₀⟩ :=
    globalSlot_ext hsort (by rw [← rA, ← rB]; simp only [RecordDatum.readerSlot_val]; exact hslot)
  have hmove : ∀ x y' : 𝕄, listHom hτ.act hτ.mul (x * decoPairU hτ.act hτ.mul pv u) ⟨_, is₀⟩ =
      listHom hτ.act hτ.mul (y' * decoPairU hτ.act hτ.mul pv u) ⟨_, is₀⟩ → ∀ g : 𝕄,
      listHom hτ.act hτ.mul (g * x⁻¹ * y' * decoPairU hτ.act hτ.mul pv u) ⟨_, is₀⟩ =
        listHom hτ.act hτ.mul (g * decoPairU hτ.act hτ.mul pv u) ⟨_, is₀⟩ := by
    intro x y' hxy g
    rw [show g * x⁻¹ * y' * decoPairU hτ.act hτ.mul pv u = g * x⁻¹ * (y' * decoPairU hτ.act hτ.mul pv u) by group,
      show g * decoPairU hτ.act hτ.mul pv u = g * x⁻¹ * (x * decoPairU hτ.act hτ.mul pv u) by group,
      map_mul (listHom hτ.act hτ.mul) (g * x⁻¹) (y' * decoPairU hτ.act hτ.mul pv u),
      map_mul (listHom hτ.act hτ.mul) (g * x⁻¹) (x * decoPairU hτ.act hτ.mul pv u), Equiv.Perm.mul_apply,
      Equiv.Perm.mul_apply, hxy]
  refine ⟨fun hE => ?_, fun hE => ?_⟩
  · obtain ⟨-, t', a', iv, is, ht', hk, hy, his, heq⟩ := hE
    have et' : t' = u := by
      simp only [hF, List.getElem?_cons_zero, Option.some.injEq] at ht'
      exact ht'.symm
    subst et'
    have hz : (⟨_, is⟩ : Σ s, Fin (RT.slots s)) = ⟨_, is₀⟩ := sigma_slot_ext rfl (his.trans his₀.symm)
    refine ⟨⟨_, hb⟩, DecoLetter.dual t', a', iv, is₀, by simp [hP], hk, hy,
      his₀.trans (I.startDual t'.2.1 t'.1).symm, ?_⟩
    rw [heq, hz]
    exact (hmove a b hab m).symm
  · obtain ⟨-, t', a', iv, is, ht', hk, hy, his, heq⟩ := hE
    have et' : t' = DecoLetter.dual u := by
      simp only [hP, List.getElem?_cons_zero, Option.some.injEq] at ht'
      exact ht'.symm
    subst et'
    have hz : (⟨_, is⟩ : Σ s, Fin (RT.slots s)) = ⟨_, is₀⟩ :=
      sigma_slot_ext rfl (his.trans ((I.startDual u.2.1 u.1).trans his₀.symm))
    refine ⟨⟨_, ha⟩, u, a', iv, is₀, by simp [hF], hk, hy, his₀, ?_⟩
    rw [heq, hz]
    exact (hmove b a hab.symm m).symm

end TD

end SymPlGH.Record.Direct
