module

public import SymPlGH.Even.Direct.Lifted.LiftedElimLift

/-!
# The move of the cup into the cap from the twist of the members

Lemma 14.23 (the snake), read at the lifts of Lemma 14.34. The root of a state with no
input, read at a right lift, is its top label followed by its twist (`ι top * mk tw`). A twist multiplied into a member
moves the lift it is read from (`TwistReads`), so the moved runs of a port read at the lift of the cup are the runs
read at the lift of the cap, moved back by the top label (`slots_readTagged_mk`). This gives the law `RotMoveL` of
the rotation (`rotMoveL_of_twist`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation}

section Twist

variable {R₀ RT : RecordDatum L} {H : Type} [Group H] (mr : MemberReading R₀ RT) (mk : H →* mr.M)
  (sh : mr.Lift → H → mr.Lift)

/-- **A twist multiplied into a member moves the lift it is read from** (Lemma 14.34): a letter read at a lift
under a member twisted by `h` has the slot of the letter read under the member at the lift moved by `h`, and moving
the lift commutes with the lift after a letter. -/
def TwistReads : Prop :=
  (∀ (l : mr.Lift) (h : H) (x : mr.M) (t : DecoLetter), ((mr.sel l (mk h * x) t).2 : ℕ) = (mr.sel (sh l h) x t).2) ∧
    ∀ (l : mr.Lift) (h : H) (a : Fin R₀.letters), mr.step (sh l h) a = sh (mr.step l a) h

variable {mr mk sh}

/-- Members twisted by `h` read the slots of the members at the lifts moved by `h`. -/
theorem slots_readTagged_mk (hT : TwistReads mr mk sh) (h : H) :
    ∀ (l : mr.Lift) (w : List (DecoLetter × mr.M)),
      (mr.readTagged l (w.map fun a => (a.1, mk h * a.2))).map (fun s => (s.2 : ℕ)) =
        (mr.readTagged (sh l h) w).map (fun s => (s.2 : ℕ))
  | _, [] => rfl
  | l, a :: w => by
      simp only [List.map_cons, MemberReading.readTagged, List.cons.injEq]
      refine ⟨hT.1 l h a.2 a.1, ?_⟩
      rw [slots_readTagged_mk hT h _ w, hT.2]

end Twist

section MoveL

variable {R₀ RT : RecordDatum L} {H : Type} [Group H]
  {T : LiftedLetters RT R₀.letters H} {d : ℕ} (code : RT.Perms ↪ Fin d) (act : H → RT.Perms → RT.Perms)
  {inProgram outP : CExpr R₀.signature → H} {X : CompressedExpansion R₀.signature} {ws : WordProgram}
  {P : DecoProgram} {mr : MemberReading R₀ RT} {pl : H → ℕ × Bool → mr.Lift} {segs : ℕ → List (ℕ × Bool)}
  {addr : ℕ → ℕ} {Rd : H → (ℕ → mr.M) → CExpr R₀.signature → List (Fin d) → Prop}
  {Adm : H → CExpr R₀.signature → (ℕ → mr.M) → (ℕ → mr.M) → Prop}
  {mk : H →* mr.M} {sh : mr.Lift → H → mr.Lift}

/-- **The move law of the rotation from the twist of the members** (Lemmas 14.23 and 14.34): when the root of
a state with no input, whose permutations of words compose, is its top label followed by its twist at its lift at
every admissible value (`hroot`), a twist multiplied into a member
moves its lift (`TwistReads`), the flipped end at the cap is read at the lift of the cup moved back by the twist
(`hpl`), and the letters of the runs are the typed letters from the lifts of the ports, the first half of the cap is
the first half of the cup moved by the top label (`RotMoveL`). -/
theorem rotMoveL_of_twist (hT : TwistReads mr mk sh)
    (hin : ∀ c, inProgram c = wordPerm T.σ (inLettersC X ws c))
    (hout : ∀ c, outP c = wordPerm T.σ (outLettersC X ws c))
    (HL : RunLettersL T X ws P mr outP pl segs addr)
    (hroot : ∀ (ρ : H) (leaf fr : ℕ → mr.M) (c : CExpr R₀.signature) (y : List (Fin d)), Rd ρ leaf c y →
      inLen ws c = 0 → PermsL inProgram outP c → Adm ρ c leaf fr →
        (rootTerm c 0).eval leaf fr = mr.ι (topCL code act inProgram outP c y ρ) * mk (permTwist (inProgram c) (outP c) ρ))
    (hpl : ∀ (ρ : H) (p : ℕ × Bool) (row : List (ℕ × Bool)) (c : CExpr R₀.signature),
      outP c = rowPermL outP addr (p :: row) → inLen ws c = 0 →
      pl (permLift (portPermL outP addr p) (permLift (rowPermL outP addr row) (permLift (portPermL outP addr p) ρ)))
          (p.1, !p.2) =
        sh (pl (permLift (portPermL outP addr p) ρ) (p.1, !p.2))
          (permTwist (inProgram c) (outP c) (permLift (portPermL outP addr p) ρ))⁻¹) :
    RotMoveL T code act inProgram outP X ws P mr Adm pl segs addr Rd := by
  intro ρ leaf fr p row c y ms hc hc0 hP hA hR hms k hk
  set ρx := permLift (portPermL outP addr p) ρ with hρx
  set tw := permTwist (inProgram c) (outP c) ρx with htw
  set top := topCL code act inProgram outP c y ρx with htop
  set lA := pl ρx (p.1, !p.2) with hlA
  set lB := pl (permLift (portPermL outP addr p) (permLift (rowPermL outP addr row) ρx)) (p.1, !p.2) with hlB
  have hr := hroot ρx leaf fr c y hR hc0 hP hA
  -- the members of the cup: the twist and the inverse of the top label multiplied into those of the cap
  have hmem : ((ms.map fun a => AccTerm.mul (.inv (rootTerm c 0)) a).reverse).map (AccTerm.eval leaf fr) =
      (ms.reverse.map (AccTerm.eval leaf fr)).map fun m => mk tw⁻¹ * (mr.ι top⁻¹ * m) := by
    simp only [List.map_reverse, List.map_map]
    congr 1
    refine List.map_congr_left fun a _ => ?_
    simp only [Function.comp_apply, AccTerm.eval, hr, mul_inv_rev, map_inv, mul_assoc]
    rfl
  set Lm := ms.reverse.map (AccTerm.eval leaf fr) with hLm
  have hlen : Lm.length = (segs p.1).length := by simp [hLm, hms]
  set B1 := mr.den P lB ((runSel segs (p.1, !p.2) ms.reverse).map (AccTerm.eval leaf fr)) with hB1
  have eA : RT.posOf (mr.den P lA ((runSel segs (p.1, !p.2)
      (ms.map fun a => AccTerm.mul (.inv (rootTerm c 0)) a).reverse).map (AccTerm.eval leaf fr))) =
      RT.posOf (SelWord.move top⁻¹ B1) := by
    have e : Lm.map (fun m => mk tw⁻¹ * (mr.ι top⁻¹ * m)) =
        (Lm.map fun m => mr.ι top⁻¹ * m).map fun m => mk tw⁻¹ * m := by
      simp only [List.map_map]; rfl
    refine posOf_eq_of_vals ?_
    rw [hB1, runSel_map_any, hmem, runSel_map_any, MemberReading.den_runSel_reading,
      MemberReading.den_runSel_reading, ← hLm,
      e, runTags_map, runTags_map,
      slots_readTagged_mk hT, ← mr.readTagged_ι_mul, hlA, hlB, hpl ρ p row c hc hc0]
  have hlm : permLift (portPermL outP addr (p.1, !p.2)) (permLift (portPermL outP addr p)
      (permLift (rowPermL outP addr row) ρx)) = LiftedLetters.snakeMoveLift inProgram outP (portAt addr p) c ρ := by
    show _ = permLift (inProgram (.identity ((portAt addr p).1, !(portAt addr p).2))) (permLift (outP c) ρx)
    rw [hc, rowPermL, permLift_mul, hin, portPermL_eq addr hout]
    rfl
  have hL : SelWord.letters B1 = T.word ((portWordAt ws ((portAt addr p).1, !(portAt addr p).2)).map X.letterOf)
      (LiftedLetters.snakeMoveLift inProgram outP (portAt addr p) c ρ) := by
    rw [hB1, runSel_map_any, HL _ (p.1, !p.2) _ hlen, hlm]
    rfl
  have hkl : k < (T.word ((portWordAt ws ((portAt addr p).1, !(portAt addr p).2)).map X.letterOf)
      (LiftedLetters.snakeMoveLift inProgram outP (portAt addr p) c ρ)).length := by
    rw [LiftedLetters.length_word, List.length_map]
    show k < (portWordAt ws (addr p.1, !p.2)).length
    rw [portWordAt_flip, length_dualWord]; exact hk
  rw [eA, posOf_move, hL, movePos_getElem (R := RT) _ _ _ k hkl, List.getElem?_eq_getElem hkl, moveAtOpt_some]
  exact ((moveAtEquiv top _).apply_symm_apply _).symm

end MoveL

end SymPlGH.Record.Direct
