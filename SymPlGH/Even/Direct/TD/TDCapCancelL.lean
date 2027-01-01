module

public import SymPlGH.Even.Direct.TD.TDLiftedRuns
public import SymPlGH.Even.Direct.TD.TDCapCancel

/-!
# The cap cancellation of the lifted elimination at the typed datum

Lemmas 14.23 and 14.34, read at the lifts of Lemmas 14.24, 14.34 and 14.37.

At the cap of the two ends of a ribbon of a state read at a right lift `ρ`, the run `i` of the flipped port starts at
the lift after the letter of the mirrored run of the port when that run is one letter (`runLiftL_flip_single`). So
when the runs of the two ports of the cap state are typed at the typed datum at the admissible values, the four reads
of every read pair of one letter cancel at the carried lifts `tdCl` (`capCancelL_td_at`, from `capPairTD`). The runs
are so typed when the cap state is typed from the left lifts of its ports read at `ρ`, the members read at the twists
of the leaves and of the frames (`capRunsTypedL_of_segTyped`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

section Flip

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} [RT.PrincipalReaders] {H : Type} [Group H]
    (P : DecoProgram)
  (mr : MemberReading R₀ RT) {outP : CExpr R₀.signature → H} {pl : H → ℕ × Bool → mr.Lift}
  {segs : ℕ → List (ℕ × Bool)} {addr : ℕ → ℕ}

/-- **The run of the flipped end paired with a run of one letter at the lifts** (Section 14): when the mirrored run
`N - 1 - i` of the port ending at `lam` is one letter `w`, the run `i` of the other end starts at the lift after `w`,
read from the start of the mirrored run. -/
theorem runLiftL_flip_single (hS : mr.StepDual) (hPL : PortLiftsL P mr outP pl segs addr) (lam : H) (q : ℕ × Bool)
    {i : ℕ} (hi : i < (segs q.1).length) {w : DecoLetter}
    (hw : decoWordAt P ((portSegsW segs q).getD ((segs q.1).length - 1 - i) (0, false)).1
      ((portSegsW segs q).getD ((segs q.1).length - 1 - i) (0, false)).2 = [w]) :
    runLiftL P mr pl segs (permLift (portPermL outP addr q) lam) (q.1, !q.2) i =
      mr.step (runLiftL P mr pl segs lam q ((segs q.1).length - 1 - i)) (mr.lo w.1) := by
  rw [runLiftL_flip hS hPL lam q i hi.le]
  unfold runLiftL
  have hlen : (portSegsW segs q).length = (segs q.1).length := by
    unfold portSegsW; split_ifs <;> simp
  have hlt : (segs q.1).length - 1 - i < (portSegsW segs q).length := by
    rw [hlen]; omega
  rw [show (segs q.1).length - i = ((segs q.1).length - 1 - i) + 1 by omega, List.take_add_one,
    List.getElem?_eq_getElem hlt, Option.toList_some, mr.afterSegs_append]
  have hsg : (portSegsW segs q)[(segs q.1).length - 1 - i] =
      (portSegsW segs q).getD ((segs q.1).length - 1 - i) (0, false) := by
    rw [List.getD_eq_getElem _ _ hlt]
  rw [hsg]
  simp only [MemberReading.afterSegs, List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil,
    List.append_nil, MemberReading.segLettersR, hw]
  rfl

end Flip

section TD

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} [RT.PrincipalReaders] {H : Type} [Group H] [Fintype H]
  (T : LiftedLetters RT R₀.letters H) (lo : Letter → Fin R₀.letters) (tl : Letter → H → Letter)
  (loT : Letter → Fin RT.letters) {A : H → Matrix RT.Reg RT.Reg L.K} {act : H → RT.Perms → RT.Perms}
  {hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a}
  {τ : H → Equiv.Perm (Σ s, Fin (RT.slots s))} (hτ : SlotTwist T A act R₀.readerCount hreaders τ)
  (pv : ℕ → RT.Perms ⋊[actHom hτ.act hτ.mul] H) (D₀ : DecoReading R₀)
  (untyped : Fin RT.letters → Fin R₀.letters) (hcount : ∀ a, R₀.readerCount (untyped a) = RT.readerCount a)
  (P : DecoProgram) (κ : ℕ → H) (st : ℕ × ℕ → H × Fin R₀.letters)

local notation "𝕄" => RT.Perms ⋊[actHom hτ.act hτ.mul] H
local notation "𝓡" => rdTD T lo tl loT hτ pv D₀ untyped hcount P κ

/-- **The read pairs of a cap of a state read at a right lift cancel at the typed datum**
(Lemmas 14.23, 14.24, 14.34 and 14.37): when the runs of the two ports of the cap state read at `ρ`
are typed at the admissible values, its read pairs are one letter and its two ports carry one member per run, the
four reads of every read pair cancel at the carried lifts `tdCl` (the condition of `CapCancelL` at `ρ` and `row`). -/
theorem capCancelL_td_at (I : TDInputs T lo tl loT hτ pv D₀ untyped P κ st) (outP : CExpr R₀.signature → H)
    (Adm : H → CExpr R₀.signature → (ℕ → 𝕄) → (ℕ → 𝕄) → Prop) (pl : H → ℕ × Bool → H)
    (segs : ℕ → List (ℕ × Bool)) (addr : ℕ → ℕ) (ent : ℕ × Bool → List Bool)
    (hPL : PortLiftsL P 𝓡 outP pl segs addr) {p' : ℕ × Bool} {x : NodeWG R₀.signature R₀} (ρ : H)
    (row : List (ℕ × Bool))
    (htyped : ∀ leaf fr : ℕ → 𝕄, Adm ρ x.1 leaf fr →
      (∀ i < (segs p'.1).length, TypesPort T lo st (fun h => (pv h).right) P
        ((portSegsW segs (p'.1, !p'.2)).getD i (0, false))
        ((id (runLiftL P 𝓡 pl segs (permLift (portPermL outP addr p') (permLift (rowPermL outP addr row) ρ))
          (p'.1, !p'.2) i) : H) * (((x.2.1.headD []).getD i .one).eval leaf fr).right)) ∧
      (∀ j < (segs p'.1).length, TypesPort T lo st (fun h => (pv h).right) P ((portSegsW segs p').getD j (0, false))
        ((id (runLiftL P 𝓡 pl segs (permLift (rowPermL outP addr row) ρ) p' j) : H) *
          ((((x.2.1.drop 1).headD []).getD j .one).eval leaf fr).right)))
    (hpairs : CapReadsG (𝓡).M P segs ent p' x) (hl0 : (x.2.1.headD []).length = (segs p'.1).length)
    (hl1 : ((x.2.1.drop 1).headD []).length = (segs p'.1).length) :
    ∀ i < (x.2.1.headD []).length, (readEntry segs ent p' x i).isSome →
      if (ent (p'.1, !p'.2)).getD i false then
        ReadPairCancelL P 𝓡 Adm (fun _ t g => (tdCl T lo tl loT hτ pv D₀ untyped hcount P κ t g : H)) ρ x
          (runLetterW segs (p'.1, !p'.2) i)
          (runLetterW segs p' (((x.2.1.drop 1).headD []).length - 1 - i)) ((x.2.1.headD []).getD i .one)
          (((x.2.1.drop 1).headD []).reverse.getD i .one)
          (runLiftL P 𝓡 pl segs (permLift (portPermL outP addr p') (permLift (rowPermL outP addr row) ρ))
            (p'.1, !p'.2) i)
      else
        ReadPairCancelL P 𝓡 Adm (fun _ t g => (tdCl T lo tl loT hτ pv D₀ untyped hcount P κ t g : H)) ρ x
          (runLetterW segs p' (((x.2.1.drop 1).headD []).length - 1 - i))
          (runLetterW segs (p'.1, !p'.2) i) (((x.2.1.drop 1).headD []).reverse.getD i .one)
          ((x.2.1.headD []).getD i .one)
          (runLiftL P 𝓡 pl segs (permLift (rowPermL outP addr row) ρ) p'
            (((x.2.1.drop 1).headD []).length - 1 - i)) := by
  intro i hi hsome
  have hi' : i < (segs p'.1).length := lt_of_lt_of_eq hi hl0
  have hone := (hpairs i hi).1 hsome
  have hpw := portSegsW_pair segs p' hi'
  set sP := (portSegsW segs p').getD ((segs p'.1).length - 1 - i) (0, false)
  simp only [hpw] at hone
  obtain ⟨u, hu⟩ : ∃ u, decoWordAt P sP.1 (!sP.2) = [u] :=
    List.length_eq_one_iff.mp (by rw [length_decoWordAt]; exact hone)
  have huP : decoWordAt P sP.1 sP.2 = [DecoLetter.dual u] := by
    have := decoWordAt_not (P := P) sP.1 (!sP.2)
    rw [Bool.not_not, hu] at this
    simpa using this
  have hF : decoWordAt P ((portSegsW segs (p'.1, !p'.2)).getD i (0, false)).1
      ((portSegsW segs (p'.1, !p'.2)).getD i (0, false)).2 = [u] := by
    rw [hpw]; exact hu
  have hS : (𝓡).StepDual := stepDual_tdMemberReading T lo tl hreaders _ hτ.act hτ.mul pv I.mate
  set lam := permLift (rowPermL outP addr row) ρ
  have hlift := runLiftL_flip_single P (𝓡) hS hPL lam p' hi' huP
  have h21 : (runLiftL P 𝓡 pl segs lam p' ((segs p'.1).length - 1 - i) : H) =
      T.σ (lo u.1) * (id (runLiftL P 𝓡 pl segs (permLift (portPermL outP addr p') lam) (p'.1, !p'.2) i) : H) := by
    rw [hlift]
    show _ = T.σ (lo u.1) * (T.σ (lo (dualLetter u.1)) * _)
    rw [I.mate]
    exact (mul_inv_cancel_left _ _).symm
  have hrev : ((x.2.1.drop 1).headD []).reverse.getD i .one =
      ((x.2.1.drop 1).headD []).getD ((segs p'.1).length - 1 - i) .one := by
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      List.getElem?_reverse (by rw [hl1]; exact hi'), hl1]
  have typed : ∀ leaf fr : ℕ → 𝕄, Adm ρ x.1 leaf fr →
      TypesPort T lo st (fun h => (pv h).right) P ((portSegsW segs (p'.1, !p'.2)).getD i (0, false))
        ((id (runLiftL P 𝓡 pl segs (permLift (portPermL outP addr p') lam) (p'.1, !p'.2) i) : H) *
          (((x.2.1.headD []).getD i .one).eval leaf fr).right) ∧
      TypesPort T lo st (fun h => (pv h).right) P sP
        ((id (runLiftL P 𝓡 pl segs lam p' ((segs p'.1).length - 1 - i)) : H) *
          ((((x.2.1.drop 1).headD []).reverse.getD i .one).eval leaf fr).right) := by
    intro leaf fr hA
    obtain ⟨r0, r1⟩ := htyped leaf fr hA
    refine ⟨r0 i hi', ?_⟩
    rw [hrev]
    exact r1 ((segs p'.1).length - 1 - i) (by omega)
  split_ifs
  · intro t _ _ leaf fr hA uE uL hE hL hpre
    have euE : uE = u := by
      simp only [runLetterW, hpw, hu, List.getElem?_cons_zero, Option.some.injEq] at hE
      exact hE.symm
    have euL : uL = DecoLetter.dual u := by
      rw [hl1] at hL
      change (decoWordAt P sP.1 sP.2)[0]? = some uL at hL
      rw [huP, List.getElem?_cons_zero, Option.some.injEq] at hL
      exact hL.symm
    rw [hl1] at hpre
    rw [euE, euL] at hpre ⊢
    obtain ⟨tA, tB⟩ := typed leaf fr hA
    rw [show (𝓡).step (runLiftL P 𝓡 pl segs (permLift (portPermL outP addr p') lam) (p'.1, !p'.2) i)
        ((𝓡).lo u.1) = runLiftL P 𝓡 pl segs lam p' ((segs p'.1).length - 1 - i) from h21.symm]
    exact (capPairTD T lo tl loT hτ pv D₀ untyped hcount P κ st I hF huP h21 tA tB _).1 hpre
  · intro t _ _ leaf fr hA uE uL hE hL hpre
    have euE : uE = DecoLetter.dual u := by
      rw [hl1] at hE
      change (decoWordAt P sP.1 sP.2)[0]? = some uE at hE
      rw [huP, List.getElem?_cons_zero, Option.some.injEq] at hE
      exact hE.symm
    have euL : uL = u := by
      simp only [runLetterW, hpw, hu, List.getElem?_cons_zero, Option.some.injEq] at hL
      exact hL.symm
    rw [hl1] at hpre ⊢
    rw [euE, euL] at hpre ⊢
    obtain ⟨tA, tB⟩ := typed leaf fr hA
    rw [show (𝓡).step (runLiftL P 𝓡 pl segs lam p' ((segs p'.1).length - 1 - i))
        ((𝓡).lo (DecoLetter.dual u).1) =
          runLiftL P 𝓡 pl segs (permLift (portPermL outP addr p') lam) (p'.1, !p'.2) i from hlift.symm]
    exact (capPairTD T lo tl loT hτ pv D₀ untyped hcount P κ st I hF huP h21 tA tB _).2 hpre

/-- **The runs of the two ports of a cap state are typed at the typed datum at a right lift**
(Lemmas 14.34 and 14.37): when the cap state is typed from the left lifts of its ports read at `ρ` (`rowPortLift`), the
members read at the twists `lf` of the leaves and `ν` of the frames, its runs are typed at every admissible value whose
leaves and frames have these twists. -/
theorem capRunsTypedL_of_segTyped (X : CompressedExpansion R₀.signature) (hX : X.letterOf = lo) {ws : WordProgram}
    {outP : CExpr R₀.signature → H} (hout : ∀ c, outP c = wordPerm T.σ (outLettersC X ws c)) (addr : ℕ → ℕ)
    (segs : ℕ → List (ℕ × Bool)) (Adm : H → CExpr R₀.signature → (ℕ → 𝕄) → (ℕ → 𝕄) → Prop) {lf ν : ℕ → H}
    {p' : ℕ × Bool} {x : NodeWG R₀.signature R₀} (ρ : H) (row : List (ℕ × Bool))
    (hz : ∀ k i, RunIdx ((p'.1, !p'.2) :: p' :: row) x k i →
      SegTyped T X.letterOf st (fun h => (pv h).right) P
        (portSegsW segs (((p'.1, !p'.2) :: p' :: row).getD k (0, false)))
        (rowPortLift T X ws addr ((p'.1, !p'.2) :: p' :: row) ρ k) i (((x.2.1.getD k []).getD i .one).eval lf ν))
    (hadm : ∀ leaf fr : ℕ → 𝕄, Adm ρ x.1 leaf fr → (∀ i, (leaf i).right = lf i) ∧ ∀ f, (fr f).right = ν f)
    (hl0 : (x.2.1.headD []).length = (segs p'.1).length)
    (hl1 : ((x.2.1.drop 1).headD []).length = (segs p'.1).length) :
    ∀ leaf fr : ℕ → 𝕄, Adm ρ x.1 leaf fr →
      (∀ i < (segs p'.1).length, TypesPort T lo st (fun h => (pv h).right) P
        ((portSegsW segs (p'.1, !p'.2)).getD i (0, false))
        ((id (runLiftL P 𝓡 (fun (lam : H) (q : ℕ × Bool) => (permLift (portPermL outP addr q) lam : H)) segs
          (permLift (portPermL outP addr p') (permLift (rowPermL outP addr row) ρ)) (p'.1, !p'.2) i) : H) *
            (((x.2.1.headD []).getD i .one).eval leaf fr).right)) ∧
      (∀ j < (segs p'.1).length, TypesPort T lo st (fun h => (pv h).right) P ((portSegsW segs p').getD j (0, false))
        ((id (runLiftL P 𝓡 (fun (lam : H) (q : ℕ × Bool) => (permLift (portPermL outP addr q) lam : H)) segs
          (permLift (rowPermL outP addr row) ρ) p' j) : H) *
            ((((x.2.1.drop 1).headD []).getD j .one).eval leaf fr).right)) := by
  intro leaf fr hA
  obtain ⟨hl, hf⟩ := hadm leaf fr hA
  have hcons : permLift (rowPermL outP addr (p' :: row)) ρ =
      permLift (portPermL outP addr p') (permLift (rowPermL outP addr row) ρ) := by
    simp only [rowPermL, permLift, mul_inv_rev, mul_assoc]
  have h0 : x.2.1.getD 0 [] = x.2.1.headD [] := by cases x.2.1 <;> rfl
  have h1 : x.2.1.getD 1 [] = (x.2.1.drop 1).headD [] := by
    rcases x.2.1 with _ | ⟨_, _ | ⟨_, _⟩⟩ <;> rfl
  refine ⟨fun i hi => ?_, fun j hj => ?_⟩
  · have hs := hz 0 i ⟨by simp, by rw [h0, hl0]; exact hi⟩
    rw [h0] at hs
    have := runTypedL_of_segTyped T lo tl loT hτ pv D₀ untyped hcount P κ st X hX hout addr segs
      ((p'.1, !p'.2) :: p' :: row) ρ (k := 0) (by simp) i _ hs hl hf
    simpa only [List.getD_cons_zero, List.drop_one, List.tail_cons, Nat.zero_add, hcons] using this
  · have hs := hz 1 j ⟨by simp, by rw [h1, hl1]; exact hj⟩
    rw [h1] at hs
    have := runTypedL_of_segTyped T lo tl loT hτ pv D₀ untyped hcount P κ st X hX hout addr segs
      ((p'.1, !p'.2) :: p' :: row) ρ (k := 1) (by simp) j _ hs hl hf
    simpa only [List.getD_cons_succ, List.getD_cons_zero, List.drop_succ_cons, List.drop_zero] using this

end TD

end SymPlGH.Record.Direct
