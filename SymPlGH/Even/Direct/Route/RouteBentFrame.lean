module

public import SymPlGH.Even.Direct.Route.RouteBentDeco
public import SymPlGH.Even.Direct.TD.TDWordPrograms
public import SymPlGH.Even.Direct.TD.TDHandles

/-!
# The frame of the bent transport of the walk at the lifts

Lemma 14.37, at the lifts of the letters (Lemma 14.24). A transport of the walk at the lifts is read
by the programs of the untyped walk on the input made of the base of
the environment at the lifts and of its frame (`wBridgeProgram`), whose one token carries the port of the key of its decorated
input word (`wTrTokProgram`). On that input:

* the key of the decorated input word is the reference of the input oracle value (`tbKeyProgram_wBridge`), and the bounded
  read selects the new current of the port word of the key at the slot of the turns (`tbMP_wBridge`), so the selected
  letter of the bounded read is a letter of the new current (`fst_of_slotSel_eq`);
* on a frame at the twist `1` whose input is its oracle word (`InputCT`), the decorated input word of the key is the
  input (`den_ref_of_inputCT`); on an input moved by a label at a lift, it is the typed selected word of the moved
  selection at the lifts (`den_ref_eq_selWord_moveSel`);
* the output of the transport read at its new current (`trOutB`) is the selected letter of the bounded read followed by
  the travelling part of the decorated input word (`den_trOutB_ref`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct.CompileProg (NB)
open SymPlGH.Evaluation.Odd.Record.EvenProg (LedgerOps Tok WEnvL WFrame LiftSt NoDupRef)

/-! ## The selected letter of the bounded read -/

section Slot

variable {L : ExactFieldPresentation} {R : RecordDatum L} {d : ℕ}

/-- **A bounded read selecting one letter selects a letter of the current it reads.** -/
theorem fst_of_slotSel_eq {c : Fin R.letters} {τ : List (Fin d)} {m : Σ a : Fin R.letters, Fin (R.readerCount a)}
    (h : slotSel c τ = [m]) : m.1 = c := by
  match τ, h with
  | [j], h =>
      simp only [slotSel] at h
      split_ifs at h with hj
      exact (congrArg Sigma.fst (List.cons.inj h).1).symm

end Slot

/-! ## The key of the transport at the bridged frame -/

section Frame

variable {L : ExactFieldPresentation} {RT : RecordDatum L} {laws : RT.Laws} {M : MoritaLines RT laws}
  {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ} (Tb : EvenTables M hsize Λ val)
  (LB : LedgerOps Λ) (Gl : List ℕ) (R₀ : RecordDatum L) (d : ℕ) {H : Type} [Group H] [Fintype H] [DecidableEq H]
  (trLabel : ℕ)

omit [Group H] in
/-- **The key of a transport at the bridged frame is the reference of its input oracle value.** -/
theorem tbKeyProgram_wBridge (Ir : ℕ → DecoSel RT RT.Perms) (e : WEnvL Tb Gl R₀ H d) (t p yv off : ℕ)
    (st : LiftSt H RT.Perms) (xs : List (Tok RT × (H × H)))
    (hinputs : EvenProg.otAt e.2.2.2.2.2 off = (Ir off).tokens) {i : ℕ} {g : RT.Perms} {fb : Bool}
    (hIr : Ir off = .ref i g fb) :
    (EvenProg.tbKeyProgram Tb LB Gl d).run
        ((wBridgeProgram Tb LB Gl R₀ d (wTrTokProgram Tb LB Gl R₀ d trLabel)).run (e, (t, p, yv, off, st, xs))) =
      some (i, g, fb) := by
  rw [wBridgeProgram_run]
  simp only [EvenProg.tbKeyProgram, EvenProg.refKeyProgram_run, EvenProg.lIrT_run, EvenProg.lOff_run]
  rw [hinputs, EvenProg.refKey_tokens, hIr]
  rfl

end Frame

/-! ## The decorated input and output of the transport -/

section Words

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} (P : DecoProgram) (D : DecoReading RT) (trLabel : ℕ)

/-- **On a frame at the twist `1` whose input is its oracle word, the decorated input word of the key is the input.** -/
theorem den_ref_of_inputCT (Or Ir : ℕ → DecoSel RT RT.Perms) (s t : ℕ × Bool) (off : ℕ) (σ : DecoSel RT RT.Perms)
    (hin : InputCT (R₀ := R₀) P D trLabel Or Ir (.table trLabel s t) off 1 σ) {i : ℕ} {g : RT.Perms} {fb : Bool}
    (hIr : Ir off = .ref i g fb) :
    DecoSel.den P D (.ref i g fb) = DecoSel.den P D σ := by
  have h := hin rfl
  rw [hIr, inv_one, SelWord.move_one] at h
  exact h.symm

/-- **The output of the transport read at its new current is the selected letter of the bounded read followed by the
travelling part of the decorated input word** (Lemma 14.37). -/
theorem den_trOutB_ref {d : ℕ} (c : Fin RT.letters) (τ : List (Fin d))
    (m : Σ a : Fin RT.letters, Fin (RT.readerCount a)) (hm : slotSel c τ = [m]) (σ : (decoAlg P D).Sel)
    {i : ℕ} {g : RT.Perms} {fb : Bool} (hσ : DecoSel.den P D (.ref i g fb) = (decoAlg P D).den σ) :
    (decoAlg P D).den (trOutB (decoAlg P D) c (pw (eraseDecorated P) i (!fb)).dropLast.length τ σ) =
      m :: (DecoSel.den P D (.ref i g fb)).dropLast := by
  have hlen : (pw (eraseDecorated P) i (!fb)).dropLast.length = (DecoSel.den P D (.ref i g fb)).length - 1 := by
    rw [List.length_dropLast, length_pw_erase (P := P) i (!fb), length_den_ref]
  unfold trOutB
  rw [(decoAlg P D).den_cat, (decoAlg P D).den_lit, (decoAlg P D).den_take _ σ, hm, ← hσ, hlen,
    ← List.dropLast_eq_take]
  rfl

end Words

/-! ## The selected input and output of a transport visit at the lifts -/

section Visit

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {laws : RT.Laws} {H : Type} [Group H] [Fintype H]
  (T : LiftedLetters RT R₀.letters H) (readers : Fin R₀.letters → ℕ)
  (hreaders : ∀ l a, RT.readerCount (T.lo l a) = readers a)
  (un : Fin RT.letters → Fin R₀.letters) (hun : ∀ x, RT.readerCount x = readers (un x))
  (act : H → RT.Perms → RT.Perms) (PT : DecoProgram) (DT : DecoReading RT) (hunlo : ∀ l a, un (T.lo l a) = a)
  (hS : T.ActsOnSorts readers hreaders act)
  (hcons : ∀ (a : ℕ) (m : RT.Perms) (b : Bool), SelWord.letters (DecoSel.den PT DT (.ref a m b)) =
    T.word ((SelWord.letters (DecoSel.den PT DT (.ref a m b))).map un) (refLift T un PT DT a b))

local notation "AL" => liftSelTyped T readers hreaders un hun act PT DT hunlo hS hcons

include hunlo in
/-- **The decorated input word of the key of a transport is the typed selected word of its input at the lifts**
(Lemma 14.24): on an input at the twist `1` that is its oracle word, typed from the lift `l`. -/
theorem den_ref_eq_selWord (trLabel : ℕ) (Or Ir : ℕ → DecoSel RT RT.Perms) (s t : ℕ × Bool) (off : ℕ) (σ : (AL).Sel)
    (hin : InputCT (R₀ := R₀) PT DT trLabel Or Ir (.table trLabel s t) off 1 σ.1) {i : ℕ} {g : RT.Perms} {fb : Bool}
    (hIr : Ir off = .ref i g fb) (w : List (Fin R₀.letters)) (l : H)
    (hlet : SelWord.letters (DecoSel.den PT DT σ.1) = T.word w l) :
    DecoSel.den PT DT (.ref i g fb) = T.selWord readers hreaders ((AL).den σ) l :=
  (den_ref_of_inputCT PT DT trLabel Or Ir s t off σ.1 hin hIr).trans
    (selWord_untypeSel T readers hreaders un hun hunlo _ w l hlet).symm

/-- A move by the label `1` keeps a typed term. -/
theorem move_one_liftSelTyped (hmul : ∀ t a b, act t (a * b) = act t a * act t b) (l : H) (σ : (AL).Sel) :
    ((AL).move 1 l σ).1 = σ.1 :=
  moveTyped_one T readers hreaders un hun act PT DT hmul l σ.1

variable {mat : ∀ k, Matrix (WordIdx T.dim (R₀.signature.output k)) (WordIdx T.dim (R₀.signature.input k)) L.K}
  (I : T.CouponImage mat) (lo₀ : Letter → Fin R₀.letters)
  (table₀ : ℕ → (u v : Word) → Option (OExpr R₀.signature (u.map lo₀) (v.map lo₀))) (ws : WordProgram)
  (couponOut : Fin RT.signature.coupons → RT.Perms → SelWord RT → SelWord RT) (cl : ℕ → Fin RT.letters)
  (tr : Letter → ℕ → ℕ) (trLabel : ℕ) {d : ℕ} (hr : ∀ a, RT.readerCount a ≤ d)

omit [Fintype H] in
/-- **The output of the word handle at a transport is the selected letter of the bounded read followed by the
travelling part of the decorated input word of its key** (Lemma 14.37). -/
theorem den_memoHoutS_tr (Or Ir : ℕ → DecoSel RT RT.Perms) (s t : ℕ × Bool) (ρ : H) (off : ℕ)
    (σ : (decoAlg PT DT).Sel) {i : ℕ} {g : RT.Perms} {fb : Bool} (hIr : Ir off = .ref i g fb)
    (m : Σ a : Fin RT.letters, Fin (RT.readerCount a))
    (hm : slotSel (cl (trW tr (pw (eraseDecorated PT) i (!fb)).dropLast (lastCur (pw (eraseDecorated PT) i (!fb)))))
      (selTurns hr (DecoSel.den PT DT (Or off))) = [m])
    (hσ : DecoSel.den PT DT (.ref i g fb) = (decoAlg PT DT).den σ) :
    DecoSel.den PT DT (memoHoutS (R₀ := R₀) laws T I lo₀ table₀ ws PT DT couponOut cl tr trLabel hr Or Ir
        (.table trLabel s t) ρ off σ) = m :: (DecoSel.den PT DT (.ref i g fb)).dropLast := by
  have hmo : (memoHoutS (R₀ := R₀) laws T I lo₀ table₀ ws PT DT couponOut cl tr trLabel hr Or Ir
      (.table trLabel s t) ρ off σ : DecoSel RT RT.Perms) = match Ir off with
      | .ref i _ fb => trOutB (decoAlg PT DT) (cl (trW tr (pw (eraseDecorated PT) i (!fb)).dropLast
          (lastCur (pw (eraseDecorated PT) i (!fb))))) (pw (eraseDecorated PT) i (!fb)).dropLast.length
          (selTurns hr (DecoSel.den PT DT (Or off))) σ
      | _ => σ := ite_eq_left rfl
  rw [hmo, hIr]
  exact den_trOutB_ref PT DT _ _ m hm σ hσ

variable (couponOutL : H → Fin R₀.signature.coupons → RT.Perms → TSel readers → TSel readers)
  (code : RT.Perms ↪ Fin d)

include hunlo in
/-- **The output selection at the lifts of a transport is the selected letter of the bounded read followed by the
travelling part of the decorated input word of its key**, as an untyped selected word: the output handle at the lifts
at the table node, on the input moved by the label `1`, where the input is its oracle word at the twist `1`. -/
theorem den_tdHoutL_tr (hmul : ∀ t a b, act t (a * b) = act t a * act t b) (Or Ir : ℕ → DecoSel RT RT.Perms)
    (s t : ℕ × Bool) (y : List (Fin d)) (off : ℕ) (ρ l : H) (σ : (AL).Sel)
    (hin : InputCT (R₀ := R₀) PT DT trLabel Or Ir (.table trLabel s t) off 1 σ.1) {i : ℕ} {g : RT.Perms} {fb : Bool}
    (hIr : Ir off = .ref i g fb) (m : Σ a : Fin RT.letters, Fin (RT.readerCount a))
    (hm : slotSel (cl (trW tr (pw (eraseDecorated PT) i (!fb)).dropLast (lastCur (pw (eraseDecorated PT) i (!fb)))))
      (selTurns hr (DecoSel.den PT DT (Or off))) = [m]) :
    (AL).den (tdHoutL (laws := laws) T readers hreaders un hun act PT DT hunlo hS hcons I lo₀ table₀ ws couponOut cl tr
        trLabel hr couponOutL code Or Ir (.table trLabel s t) y off ρ ((AL).move 1 l σ)) =
      untypeSel readers un hun (m :: (DecoSel.den PT DT (.ref i g fb)).dropLast) := by
  rw [den_tdHoutL_word T readers hreaders un hun act PT DT hunlo hS hcons I lo₀ table₀ ws couponOut cl tr trLabel hr
    couponOutL code Or Ir (c := .table trLabel s t) trivial y off ρ]
  congr 1
  refine den_memoHoutS_tr T PT DT I lo₀ table₀ ws couponOut cl tr trLabel hr Or Ir s t ρ off _ hIr m hm ?_
  rw [move_one_liftSelTyped T readers hreaders un hun act PT DT hunlo hS hcons hmul l σ]
  exact den_ref_of_inputCT PT DT trLabel Or Ir s t off σ.1 hin hIr

end Visit

end SymPlGH.Record.Direct
