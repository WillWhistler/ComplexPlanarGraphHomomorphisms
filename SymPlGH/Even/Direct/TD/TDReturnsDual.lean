module

public import SymPlGH.Even.Direct.Lifted.LiftedLiveVertices
public import SymPlGH.Even.Direct.Lifted.LiftedEntryTyped
public import SymPlGH.Even.Direct.OwnerCutStarts

/-!
# The returns of the circles at the typed datum read the dual of the letter of their cut

Lemmas 14.34 and 14.36, read at the typed datum (Lemmas 14.24 and 14.37).

The reader of a cut has the kind of the letter of its cut, and the return of its circle reads the dual letter at the
same variable. A position carried at the typed datum needs of the kind of its variable only the sort of a typed
letter at some lift (`SlotAtTD`): a typed port has a slot at the typed datum at every kind and lift with the sort of
the typed letter at its carried lift (`slotAtTD_of_sort`). The typed letter of the dual of a letter at the lift moved
by the permutation of the letter has the sort of the typed letter (`letterSort_dual_lift`), so a return is carried at
the kind of the letter of its cut (`hretO_tdD`). A port is typed by some twist exactly when its node is
(`exists_typesPort_iff`), and the carried positions of a recipe at a right lift forget their lifts to the carried
positions but the returns (`map_fst_passCarriedLL`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

local notation "Recipe" => SymPlGH.Record.Direct.Expr

variable {L : ExactFieldPresentation}

section Ports

variable {R₀ RT : RecordDatum L} {H : Type} [Group H]
  (T : LiftedLetters RT R₀.letters H) (lo : Letter → Fin R₀.letters) (st : ℕ × ℕ → H × Fin R₀.letters)
  (tw : ℕ → H) (P : DecoProgram)

/-- **A port is typed by some twist exactly when its node is.** -/
theorem exists_typesPort_iff (n : ℕ) (b : Bool) :
    (∃ u, TypesPort T lo st tw P (n, b) u) ↔ ∃ u, TypesNode T lo st tw P n u := by
  cases b
  · simp only [TypesPort, Bool.false_eq_true, ↓reduceIte]
    constructor
    · rintro ⟨u, hu⟩
      exact ⟨_, hu⟩
    · rintro ⟨u, hu⟩
      refine ⟨wordPerm T.σ (((P.word n).map Prod.fst).map lo) * u, ?_⟩
      rwa [inv_mul_cancel_left]
  · simp only [TypesPort, ↓reduceIte]

end Ports

section CarriedL

variable {R₀ RT : RecordDatum L} {H : Type} [Group H]
  (NT : NodeTables R₀.signature) (ws : WordProgram) (ra : ℕ → ℕ) (cutsAt : ℕ → List (ℕ × ℕ × ℕ × ℕ))
  (segs : ℕ → List (ℕ × Bool × Bool × ℕ)) (cw cv : ℕ → List AccTerm)
  (mr : MemberReading R₀ RT) (P : DecoProgram) (outP : CExpr R₀.signature → H) (pl : H → ℕ × Bool → mr.Lift)

/-- **The carried positions of a recipe at a right lift, without their lifts, are its carried positions but the
returns of its circles.** -/
theorem map_fst_passCarriedLL : ∀ (ρ : H) (r : Recipe) (offW offV : ℕ) (ms : List AccTerm),
    (passCarriedLL NT ws ra cutsAt segs cw cv mr P outP pl ρ r offW offV ms).map Prod.fst =
      passCarriedR NT ws ra cutsAt segs cw cv P r offW offV ms
  | ρ, .coupon l s t, offW, offV, ms => by
      simp only [passCarriedLL, passCarriedR, passCarried]
      cases hL : NT.listOne l
      · simp only [Bool.false_eq_true, ↓reduceIte]
        cases hk : NT.occOf l (ws.word (ra s)) (ws.word (ra t)) with
        | none => rfl
        | some k =>
            simp only [List.map_append, MemberReading.map_fst_carriedAtL]
            cases decoderLeg NT ws l (ra t) k <;> simp [MemberReading.map_fst_carriedAtL]
      · simp only [↓reduceIte, List.map_append, MemberReading.map_fst_freshCarriedL, inCarried]
        cases inReadOf NT ws l (ra s) (ra t) <;> simp [MemberReading.map_fst_freshCarriedL]
  | _, .identity _, _, _, _ => rfl
  | _, .cup _, _, _, _ => rfl
  | _, .cap w, _, offV, ms => by simp [passCarriedLL, passCarriedR]
  | ρ, .comp f g, offW, offV, ms => by
      simp only [passCarriedLL, passCarriedR, List.map_append, map_fst_passCarriedLL ρ f,
        map_fst_passCarriedLL ρ g]
  | ρ, .tensor f g, offW, offV, ms => by
      simp only [passCarriedLL, passCarriedR, List.map_append, map_fst_passCarriedLL _ f,
        map_fst_passCarriedLL ρ g]

end CarriedL

section Returns

variable {R : RecordDatum L}

/-- **The other reading of a decorated word of one letter is the dual letter.** -/
theorem decoWordAt_not_single (P : DecoProgram) {n : ℕ} {b : Bool} {t : DecoLetter} (h : decoWordAt P n b = [t]) :
    decoWordAt P n (!b) = [DecoLetter.dual t] := by
  cases b
  · simp only [decoWordAt, Bool.false_eq_true, ↓reduceIte, Bool.not_false] at h ⊢
    obtain ⟨w, hw⟩ : ∃ w, P.word n = [w] := by
      have hl := congrArg List.length h
      simp only [List.length_map, List.length_reverse, List.length_singleton] at hl
      exact List.length_eq_one_iff.mp hl
    rw [hw] at h
    simp only [List.reverse_singleton, List.map_cons, List.map_nil, List.cons.injEq, and_true] at h
    rw [hw, ← h]
    obtain ⟨⟨a, c⟩, e⟩ := w
    simp [DecoLetter.dual]
  · simp only [decoWordAt, ↓reduceIte, Bool.not_true, Bool.false_eq_true] at h ⊢
    rw [h]
    rfl

variable (NT : NodeTables R.signature) (ws : WordProgram) (ra : ℕ → ℕ) (cutsAt : ℕ → List (ℕ × ℕ × ℕ × ℕ))
  (segs : ℕ → List (ℕ × Bool × Bool × ℕ))
  (P : DecoProgram) (X : CompressedExpansion R.signature) (carries : Fin R.signature.coupons → Bool)
  (cw cv : ℕ → List AccTerm)
  (tabV : ℕ → ℕ → ℕ → List AccTerm → List AccTerm → Option (DecoSel R AccTerm)) (rail : Letter → Bool)
  (TableOK : ℕ → ℕ → ℕ → List AccTerm → List AccTerm → Option (DecoSel R AccTerm) → Prop)
  (letterCup : ∀ a : Letter, OExpr R.signature [] [X.letterOf a, X.letterOf (dualLetter a)])

/-- **The return of a circle reads the segment of its cut the other way, at the variable of the reader of the cut.** -/
theorem passCuts_pair : ∀ (r : Recipe) (offW offV offT : ℕ) (ms : List AccTerm),
    ∀ q ∈ passCuts NT ws ra cutsAt segs cw cv X letterCup r offW offV offT ms,
      ∃ e ∈ passCarriedR NT ws ra cutsAt segs cw cv P r offW offV ms, e.2.2 = q.1.2.2 ∧
        e.2.1.1 = q.1.2.1.1 ∧ e.2.1.2.2 = !q.1.2.1.2.2
  | .coupon _ _ _, _, _, _, _, _, hq => by simp [passCuts] at hq
  | .identity _, _, _, _, _, _, hq => by simp [passCuts] at hq
  | .cup _, _, _, _, _, _, hq => by simp [passCuts] at hq
  | .cap w, _, offV, offT, ms, q, hq => by
      simp only [passCuts, List.mem_map] at hq
      obtain ⟨ci, hci, rfl⟩ := hq
      exact ⟨_, List.mem_map.mpr ⟨ci, hci, rfl⟩, rfl, rfl, by simp⟩
  | .comp f g, offW, offV, offT, ms, q, hq => by
      simp only [passCuts, List.mem_append] at hq
      rcases hq with hq | hq
      · obtain ⟨e, he, h⟩ := passCuts_pair f _ _ _ _ q hq
        exact ⟨e, List.mem_append_left _ he, h⟩
      · obtain ⟨e, he, h⟩ := passCuts_pair g _ _ _ _ q hq
        exact ⟨e, List.mem_append_right _ he, h⟩
  | .tensor f g, offW, offV, offT, ms, q, hq => by
      simp only [passCuts, List.mem_append] at hq
      rcases hq with hq | hq
      · obtain ⟨e, he, h⟩ := passCuts_pair f _ _ _ _ q hq
        exact ⟨e, List.mem_append_left _ he, h⟩
      · obtain ⟨e, he, h⟩ := passCuts_pair g _ _ _ _ q hq
        exact ⟨e, List.mem_append_right _ he, h⟩

/-- **The return of a circle reads at the variable of the reader of its cut the dual of the letter of the cut**
(Section 12): the variable has the kind of the dual of the letter the return reads. -/
theorem passCuts_kinds (hws : ∀ a, (P.word a).map Prod.fst = ws.word a) (D : DecoReading R)
    (hlo : D.lo = X.letterOf) (hNT : ∀ a, NT.readLetter a = X.letterOf a) :
    ∀ (r : Recipe) (offW offV offT : ℕ) (ms : List AccTerm),
    WordsOK NT ws ra cutsAt segs P X carries r →
    AtomsOK NT ws ra cutsAt segs cw cv tabV rail TableOK r offW offV ms →
    ms.length = (r.segSrc segs ra).length →
    ∀ q ∈ passCuts NT ws ra cutsAt segs cw cv X letterCup r offW offV offT ms, ∃ u,
      (decoWordAt P q.1.2.1.1 q.1.2.1.2.2)[q.1.2.1.2.1]? = some u ∧ offV ≤ q.1.2.2 ∧
        (CExpr.varKinds (recipeC NT ws ra cutsAt r))[q.1.2.2 - offV]? = some (some (D.lo (dualLetter u.1)))
  | .coupon _ _ _, _, _, _, _, _, _, _, q, hq => by simp [passCuts] at hq
  | .identity _, _, _, _, _, _, _, _, q, hq => by simp [passCuts] at hq
  | .cup _, _, _, _, _, _, _, _, q, hq => by simp [passCuts] at hq
  | .cap w, offW, offV, offT, ms, hW, hA, hl, q, hq => by
      simp only [passCuts, List.mem_map] at hq
      obtain ⟨ci, hci, rfl⟩ := hq
      have hcw : (cutsAt w)[ci.2]? = some ci.1 := List.mem_zipIdx_iff_getElem?.mp hci
      obtain ⟨-, -, hone, -, hlen1⟩ := hW.2 ci.1 (List.mem_of_getElem? hcw)
      obtain ⟨u, hu⟩ := List.length_eq_one_iff.mp hlen1
      have hdw : decoWordAt P ((segs (ra w)).getD ci.1.1 (0, false, false, 0)).1
          ((segs (ra w)).getD ci.1.1 (0, false, false, 0)).2.1 = [u] := by
        rw [← hu, ← hone]
        simp [segDecoWord]
      have hwu : ws.word ci.1.2.2.1 = [u.1] := by rw [← hws, hu]; rfl
      refine ⟨DecoLetter.dual u, ?_, Nat.le_add_right _ _, ?_⟩
      · show (decoWordAt P ((segs (ra w)).getD ci.1.1 (0, false, false, 0)).1
          (!((segs (ra w)).getD ci.1.1 (0, false, false, 0)).2.1))[0]? = some (DecoLetter.dual u)
        rw [decoWordAt_not_single P hdw]
        rfl
      · show (CExpr.varKinds (cutCap (readLetterAt NT ws) (ra w) ((cutsAt w).map Prod.snd)))[offV + ci.2 - offV]? = _
        rw [varKinds_cutCap, Nat.add_sub_cancel_left, List.getElem?_map, List.getElem?_map, hcw]
        obtain ⟨⟨a, c⟩, e⟩ := u
        simp [readLetterAt, portWordAt, hwu, hNT, hlo, DecoLetter.dual, dualLetter]
  | .comp f g, offW, offV, offT, ms, hW, hA, hl, q, hq => by
      have hK : CExpr.varKinds (recipeC NT ws ra cutsAt (.comp f g)) =
          CExpr.varKinds (recipeC NT ws ra cutsAt f) ++ CExpr.varKinds (recipeC NT ws ra cutsAt g) := rfl
      have hlg : (memOut NT ws ra cutsAt segs cw cv f offW offV ms).length = (g.segSrc segs ra).length := by
        rw [length_memOut NT ws ra cutsAt segs cw cv tabV rail P X carries TableOK f offW offV ms hW.1 hA.1 hl,
          length_eq_of_key hW.2.2]
      simp only [passCuts, List.mem_append] at hq
      rcases hq with hq | hq
      · obtain ⟨u, hu, hb, hk⟩ := passCuts_kinds hws D hlo hNT f offW offV offT ms hW.1 hA.1 hl q hq
        have hlt := (passCarried_vars NT ws ra cutsAt segs cw cv tabV rail P X carries TableOK hws f offW offV
          ms hW.1 hA.1 hl q.1 (passCuts_sub NT ws ra cutsAt segs cw cv P X letterCup f offW offV offT ms q hq)).2
        refine ⟨u, hu, hb, ?_⟩
        rw [hK, List.getElem?_append_left (by simp only [nVars] at hlt; omega)]
        exact hk
      · obtain ⟨u, hu, hb, hk⟩ := passCuts_kinds hws D hlo hNT g _ _ _ _ hW.2.1 hA.2 hlg q hq
        refine ⟨u, hu, by omega, ?_⟩
        rw [hK, List.getElem?_append_right (by simp only [nVars] at hb ⊢; omega)]
        rw [show q.1.2.2 - offV - (CExpr.varKinds (recipeC NT ws ra cutsAt f)).length =
          q.1.2.2 - (offV + nVars (recipeC NT ws ra cutsAt f)) by simp only [nVars]; omega]
        exact hk
  | .tensor f g, offW, offV, offT, ms, hW, hA, hl, q, hq => by
      have hK : CExpr.varKinds (recipeC NT ws ra cutsAt (.tensor f g)) =
          CExpr.varKinds (recipeC NT ws ra cutsAt f) ++ CExpr.varKinds (recipeC NT ws ra cutsAt g) := rfl
      have hl' : ms.length = (f.segSrc segs ra).length + (g.segSrc segs ra).length := by
        simpa [Expr.segSrc] using hl
      have hlf : (armIn NT ws ra cutsAt segs f g offV ms).length = (f.segSrc segs ra).length := by
        simp [armIn]; omega
      simp only [passCuts, List.mem_append] at hq
      rcases hq with hq | hq
      · obtain ⟨u, hu, hb, hk⟩ := passCuts_kinds hws D hlo hNT f offW offV offT _ hW.1 hA.1 hlf q hq
        have hlt := (passCarried_vars NT ws ra cutsAt segs cw cv tabV rail P X carries TableOK hws f offW offV
          _ hW.1 hA.1 hlf q.1 (passCuts_sub NT ws ra cutsAt segs cw cv P X letterCup f offW offV offT _ q hq)).2
        refine ⟨u, hu, hb, ?_⟩
        rw [hK, List.getElem?_append_left (by simp only [nVars] at hlt; omega)]
        exact hk
      · obtain ⟨u, hu, hb, hk⟩ := passCuts_kinds hws D hlo hNT g _ _ _ _ hW.2 hA.2 (by simp; omega) q hq
        refine ⟨u, hu, by omega, ?_⟩
        rw [hK, List.getElem?_append_right (by simp only [nVars] at hb ⊢; omega)]
        rw [show q.1.2.2 - offV - (CExpr.varKinds (recipeC NT ws ra cutsAt f)).length =
          q.1.2.2 - (offV + nVars (recipeC NT ws ra cutsAt f)) by simp only [nVars]; omega]
        exact hk

end Returns

section RetTD

variable {R₀ RT : RecordDatum L} {H : Type} [Group H] [Fintype H]
  (T : LiftedLetters RT R₀.letters H) (lo : Letter → Fin R₀.letters) (tl : Letter → H → Letter)
  (loT : Letter → Fin RT.letters) {A : H → Matrix RT.Reg RT.Reg L.K} {act : H → RT.Perms → RT.Perms}
  {hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a}
  {τ : H → Equiv.Perm (Σ s, Fin (RT.slots s))} (hτ : SlotTwist T A act R₀.readerCount hreaders τ)
  (pv : ℕ → RT.Perms ⋊[actHom hτ.act hτ.mul] H) (D₀ : DecoReading R₀)
  (untyped : Fin RT.letters → Fin R₀.letters) (hcount : ∀ a, R₀.readerCount (untyped a) = RT.readerCount a)
  (P : DecoProgram) (κ : ℕ → H) (st : ℕ × ℕ → H × Fin R₀.letters) {d : ℕ} (hr : ∀ a, RT.readerCount a ≤ d)

omit [Fintype H] in
/-- **The typed letter of the dual of a letter at the lift moved by the permutation of the letter has the sort of
the typed letter** (Lemma 14.24: the global sort of a reader does not change across the letter). -/
theorem letterSort_dual_lift (I : TDInputs T lo tl loT hτ pv D₀ untyped P κ st) (x : Letter) (c : H) :
    RT.letterSort (T.lo (T.σ (lo x) * c) (lo (dualLetter x))) = RT.letterSort (T.lo c (lo x)) := by
  rw [← I.lo_tl (dualLetter x), I.dual x c, I.sortDual, I.lo_tl]

include hr in
/-- **A typed port has a slot at the typed datum at every kind with the sort of its carried letter**
(Lemmas 14.24, 14.34, 14.36 and 14.37): when the typed letter of the kind `a₀` at the lift `l₀` has
the sort of the typed
letter at the
carried lift `tdCl`, the slot of the letter read at `tdCl` under its member is carried there at the kind `a₀`. -/
theorem slotAtTD_of_sort [RT.PrincipalReaders]
    (I : TDInputs T lo tl loT hτ pv D₀ untyped P κ st) {l l₀ : H} {a₀ : Fin R₀.letters}
    {t : ℕ × ℕ × Bool} {g : RT.Perms ⋊[actHom hτ.act hτ.mul] H} {t' : DecoLetter}
    (ht' : (decoWordAt P t.1 t.2.2)[t.2.1]? = some t')
    (hty : ∃ u, TypesPort T lo st (fun h => (pv h).right) P (t.1, t.2.2) u)
    (hsort : RT.letterSort (T.lo l₀ a₀) =
      RT.letterSort (T.lo (tdCl T lo tl loT hτ pv D₀ untyped hcount P κ t g) (lo t'.1))) :
    ∃ v : Fin d, (v : ℕ) = (((rdTD T lo tl loT hτ pv D₀ untyped hcount P κ).sel
        (tdCl T lo tl loT hτ pv D₀ untyped hcount P κ t g : H) g t').2 : ℕ) ∧
      SlotAtTD T lo hτ pv D₀ P st d l (some a₀) v.val t g := by
  obtain ⟨u, hu⟩ := hty
  obtain ⟨is, his, hglob⟩ := globalSlot_tdKey T lo tl loT hτ pv D₀ untyped hcount P κ st I t.1 t.2.2
    (portTwist T lo P κ (t.1, t.2.2) * g.right⁻¹) g t.2.1 t' ht'
    (by rw [inv_mul_cancel_right]; exact typesPort_portTwist T lo tl loT hτ pv D₀ untyped P κ st I hu)
  set z := (rdTD T lo tl loT hτ pv D₀ untyped hcount P κ).sel ((rdTD T lo tl loT hτ pv D₀ untyped hcount P κ).after
    (portTwist T lo P κ (t.1, t.2.2) * g.right⁻¹) ((((decoWordAt P t.1 t.2.2).take t.2.1).map Prod.fst).map lo)) g t'
  have hz1 : z.1 = T.lo (tdCl T lo tl loT hτ pv D₀ untyped hcount P κ t g) (lo t'.1) := I.lo_tl t'.1 _
  have hs : RT.letterSort z.1 = RT.letterSort (T.lo l₀ a₀) := by rw [hz1, hsort]
  let iv : Fin (RT.readerCount (T.lo l₀ a₀)) := ⟨z.2.val, by
    have := z.2.isLt
    change z.2.val < RT.readerCount z.1 at this
    change z.2.val < RT.readerCount (T.lo l₀ a₀)
    exact lt_of_lt_of_eq this ((RT.readerCount_eq_slots _).trans
      ((congrArg RT.slots hs).trans (RT.readerCount_eq_slots _).symm))⟩
  refine ⟨⟨iv.val, lt_of_lt_of_le iv.isLt (hr _)⟩, rfl, a₀, ⟨iv.val, lt_of_lt_of_le iv.isLt (hr _)⟩, l₀, rfl,
    rfl, ⟨u, hu⟩, t', T.lo l₀ a₀, iv, is, ht', rfl, ?_, his, ?_⟩
  · simp [slotVal]
  · exact (sigma_fin_ext (r := RT.slots) (x := ⟨_, RT.readerSlot _ iv⟩) (y := ⟨_, RT.readerSlot _ z.2⟩) hs.symm
      (by simp only [RecordDatum.readerSlot_val]; rfl)).trans hglob

variable (outP : CExpr R₀.signature → H)
  (Adm : H → CExpr R₀.signature → (ℕ → RT.Perms ⋊[actHom hτ.act hτ.mul] H) →
    (ℕ → RT.Perms ⋊[actHom hτ.act hτ.mul] H) → Prop)
  (wv : H → CExpr R₀.signature → DecoSel R₀ (RT.Perms ⋊[actHom hτ.act hτ.mul] H) → SelWord RT)

include hr in
/-- **At the typed datum the return of a circle is carried at the kind of the letter of its cut**
(Lemmas 14.24, 14.36 and 14.37): when the oracle holds at the slot `s` the position of the returning
letter read at `tdCl` under
its member (`RetOracleL`), its port is typed and its variable has the kind of the dual of its letter, a reading whose
variable holds the oracle value at `s` carries the return. -/
theorem hretO_tdD [RT.PrincipalReaders]
    (I : TDInputs T lo tl loT hτ pv D₀ untyped P κ st) (x : NodeWG R₀.signature R₀) (s : ℕ)
    (e : AccTerm × (ℕ × ℕ × Bool) × ℕ)
    (hret : RetOracleL hr outP P (rdTD T lo tl loT hτ pv D₀ untyped hcount P κ) Adm wv
      (fun _ t g => (tdCl T lo tl loT hτ pv D₀ untyped hcount P κ t g : H)) x s e)
    (htyp : ∀ (ρ : H) (leaf fr : ℕ → RT.Perms ⋊[actHom hτ.act hτ.mul] H), Adm ρ x.1 leaf fr → ∀ u : DecoLetter,
      (decoWordAt P e.2.1.1 e.2.1.2.2)[e.2.1.2.1]? = some u →
      (CExpr.varKinds x.1)[e.2.2]? = some (some (lo (dualLetter u.1))) ∧
        (∃ l, (varLiftsL outP ρ x.1)[e.2.2]? = some l) ∧
        ∃ w, TypesPort T lo st (fun h => (pv h).right) P (e.2.1.1, e.2.1.2.2) w) :
    ∀ (ρ : H) (leaf fr : ℕ → RT.Perms ⋊[actHom hτ.act hτ.mul] H) (y : List (Fin d)), Adm ρ x.1 leaf fr →
      slotVal y e.2.2 = slotVal (oracleTurns hr (SelAlg.explicit RT)
        (nodeOL (rdTD T lo tl loT hτ pv D₀ untyped hcount P κ) outP wv ρ leaf fr x) x.1 0) s →
      VarCarriedL outP (SlotAtTD T lo hτ pv D₀ P st d) ρ x.1 y e.2.1 e.2.2 (e.1.eval leaf fr) := by
  intro ρ leaf fr y hA hy
  obtain ⟨u, hu, hsel⟩ := hret ρ leaf fr hA
  obtain ⟨hk, ⟨l, hl⟩, hty⟩ := htyp ρ leaf fr hA u hu
  obtain ⟨v, hv, hS⟩ := slotAtTD_of_sort T lo tl loT hτ pv D₀ untyped hcount P κ st hr I (l := l)
    (l₀ := T.σ (lo u.1) * tdCl T lo tl loT hτ pv D₀ untyped hcount P κ e.2.1 (e.1.eval leaf fr))
    (a₀ := lo (dualLetter u.1)) hu hty
    (letterSort_dual_lift T lo tl loT hτ pv D₀ untyped P κ st I u.1 _)
  have hsel' : (((rdTD T lo tl loT hτ pv D₀ untyped hcount P κ).sel
      (tdCl T lo tl loT hτ pv D₀ untyped hcount P κ e.2.1 (e.1.eval leaf fr) : H) (e.1.eval leaf fr) u).2 : ℕ) =
      slotVal (oracleTurns hr (SelAlg.explicit RT)
        (nodeOL (rdTD T lo tl loT hτ pv D₀ untyped hcount P κ) outP wv ρ leaf fr x) x.1 0) s := hsel
  refine ⟨some (lo (dualLetter u.1)), l, hk, hl, ?_⟩
  have hv' : slotVal y e.2.2 = (v : ℕ) := hy.trans (hsel'.symm.trans hv.symm)
  rw [hv']
  exact hS

end RetTD

end SymPlGH.Record.Direct
