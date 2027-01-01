module

public import SymPlGH.Even.Direct.Elim.ElimEntryOwnerAtoms
public import SymPlGH.Even.Direct.Lifted.LiftedEntryTyped

/-!
# The returns of the circles of a recipe at the lifts of their variables

Lemmas 14.34, 14.36 and 14.37, at the lifts of
Lemmas 13.25 and 14.24.

At a cut of a cap the circle returns to the reader of the cut under the member arriving on the dual letter of the cut
in the dual half of the cap. With the lift of that letter in the dual half (`passReturnsLL`), the carried positions
of a recipe are its carried positions but the returns and the returns (`mem_passCarried_returns`). The returns are
typed when the sides of the atoms are (`passReturnsLL_typed`): a return reads the dual half at the running lift of its
letter. The dual half is read from the right lift of the cap, so the letter of a return sits at the lift moved by the
permutation of the cut letter from the lift of the reader of the cut, and the typed letter of the dual letter there has
the sort of the typed letter of the cut (`annotLifts_passReturnsLL`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Record.EvenProg
open PlanarCounting.Statement (ExactFieldPresentation)

local notation "Recipe" => SymPlGH.Record.Direct.Expr

section ReturnsL

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  (NT : NodeTables R₀.signature) (ws : WordProgram) (ra : ℕ → ℕ) (cutsAt : ℕ → List (ℕ × ℕ × ℕ × ℕ))
  (segs : ℕ → List (ℕ × Bool × Bool × ℕ)) (cw cv : ℕ → List AccTerm)
  (mr : MemberReading R₀ RT) (P : DecoProgram) (outP : CExpr R₀.signature → H) (pl : H → ℕ × Bool → mr.Lift)

/-- **The returns of the circles of a recipe at a right lift, with the lifts of their letters**: at a cut of a cap, the
member arriving on the dual letter of the cut in the dual half, at the variable of the reader of the cut, at the lift
of that letter in the dual half read from the lift of the dual half; a composite its arms at the right lift, a tensor
product its first arm at the left lift of the output of the second. -/
def passReturnsLL : H → Recipe → ℕ → ℕ → List AccTerm → List ((AccTerm × (ℕ × ℕ × Bool) × ℕ) × mr.Lift)
  | _, .coupon _ _ _, _, _, _ => []
  | _, .identity _, _, _, _ => []
  | _, .cup _, _, _, _ => []
  | ρ, .cap w, _, offV, ms => (cutsAt w).zipIdx.map fun ci =>
      (((ms.take (segs (ra w)).length).getD ((segs (ra w)).length - 1 - ci.1.1) .one,
        (((segs (ra w)).getD ci.1.1 (0, false, false, 0)).1, 0, !((segs (ra w)).getD ci.1.1 (0, false, false, 0)).2.1),
        offV + ci.2),
        mr.after (pl ρ (ra w, true))
          (((segDecoWord P ((dualSegs (segs (ra w))).take ((segs (ra w)).length - 1 - ci.1.1))).map Prod.fst).map
            mr.lo))
  | ρ, .comp f g, offW, offV, ms =>
      passReturnsLL ρ f offW offV ms ++
        passReturnsLL ρ g (offW + wordCount (recipeC NT ws ra cutsAt f)) (offV + nVars (recipeC NT ws ra cutsAt f))
          (memOut NT ws ra cutsAt segs cw cv f offW offV ms)
  | ρ, .tensor f g, offW, offV, ms =>
      passReturnsLL (permLift (outP (recipeC NT ws ra cutsAt g)) ρ) f offW offV
          (armIn NT ws ra cutsAt segs f g offV ms) ++
        passReturnsLL ρ g (offW + wordCount (recipeC NT ws ra cutsAt f)) (offV + nVars (recipeC NT ws ra cutsAt f))
          (ms.drop (f.segSrc segs ra).length)

/-- **A carried position of a recipe is a carried position but the returns, or a return.** -/
theorem mem_passCarried_returns : ∀ (ρ : H) (r : Recipe) (offW offV : ℕ) (ms : List AccTerm),
    ∀ e ∈ passCarried NT ws ra cutsAt segs cw cv P r offW offV ms,
      e ∈ passCarriedR NT ws ra cutsAt segs cw cv P r offW offV ms ∨
        ∃ p ∈ passReturnsLL NT ws ra cutsAt segs cw cv mr P outP pl ρ r offW offV ms, p.1 = e
  | _, .coupon _ _ _, _, _, _, e, he => .inl he
  | _, .identity _, _, _, _, e, he => .inl he
  | _, .cup _, _, _, _, e, he => .inl he
  | ρ, .cap w, _, offV, ms, e, he => by
      simp only [passCarried, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at he
      obtain ⟨ci, hci, he | he⟩ := he
      · exact .inl (by simp only [passCarriedR, List.mem_map]; exact ⟨ci, hci, he.symm⟩)
      · exact .inr ⟨_, List.mem_map.mpr ⟨ci, hci, rfl⟩, he.symm⟩
  | ρ, .comp f g, offW, offV, ms, e, he => by
      simp only [passCarried, List.mem_append] at he
      rcases he with he | he
      · rcases mem_passCarried_returns ρ f offW offV ms e he with h | ⟨p, hp, h⟩
        · exact .inl (by simp only [passCarriedR, List.mem_append]; exact .inl h)
        · exact .inr ⟨p, by simp only [passReturnsLL, List.mem_append]; exact .inl hp, h⟩
      · rcases mem_passCarried_returns ρ g _ _ _ e he with h | ⟨p, hp, h⟩
        · exact .inl (by simp only [passCarriedR, List.mem_append]; exact .inr h)
        · exact .inr ⟨p, by simp only [passReturnsLL, List.mem_append]; exact .inr hp, h⟩
  | ρ, .tensor f g, offW, offV, ms, e, he => by
      simp only [passCarried, List.mem_append] at he
      rcases he with he | he
      · rcases mem_passCarried_returns _ f offW offV _ e he with h | ⟨p, hp, h⟩
        · exact .inl (by simp only [passCarriedR, List.mem_append]; exact .inl h)
        · exact .inr ⟨p, by simp only [passReturnsLL, List.mem_append]; exact .inl hp, h⟩
      · rcases mem_passCarried_returns ρ g _ _ _ e he with h | ⟨p, hp, h⟩
        · exact .inl (by simp only [passCarriedR, List.mem_append]; exact .inr h)
        · exact .inr ⟨p, by simp only [passReturnsLL, List.mem_append]; exact .inr hp, h⟩

end ReturnsL

section Dual

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  {T : LiftedLetters RT R₀.letters H} {lo : Letter → Fin R₀.letters}

/-- **The permutation of the dual of a decorated word is the inverse**, when the permutation of a dual letter is the
inverse. -/
theorem wordPerm_dualDeco (hmate : ∀ x, T.σ (lo (dualLetter x)) = (T.σ (lo x))⁻¹) :
    ∀ w : DecoWord, wordPerm T.σ (((w.reverse.map DecoLetter.dual).map Prod.fst).map lo) =
      (wordPerm T.σ ((w.map Prod.fst).map lo))⁻¹
  | [] => by simp
  | t :: w => by
      have hm : T.σ (lo (DecoLetter.dual t).1) = (T.σ (lo t.1))⁻¹ := hmate t.1
      simp only [List.reverse_cons, List.map_append, List.map_cons, List.map_nil, wordPerm_append,
        wordPerm_dualDeco hmate w, wordPerm_cons, hm]
      simp [mul_inv_rev]

/-- **The dual half of a segment list before the dual of the segment `i`** is the dual of the segments after `i`. -/
theorem take_dualSegs (l : List (ℕ × Bool × Bool × ℕ)) {i : ℕ} (hi : i < l.length) :
    (dualSegs l).take (l.length - 1 - i) = dualSegs (l.drop (i + 1)) := by
  rw [dualSegs, List.take_reverse, List.length_map, dualSegs, List.map_drop]
  congr 3
  omega

end Dual

section Typed

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H] [Fintype H]
  {T : LiftedLetters RT R₀.letters H} {X : CompressedExpansion R₀.signature} {ws : WordProgram}
  {tl : Letter → H → Letter} {loT : Letter → Fin RT.letters} {A : H → Matrix RT.Reg RT.Reg L.K}
  {act : H → RT.Perms → RT.Perms} {hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a}
  {τ : H → Equiv.Perm (Σ s, Fin (RT.slots s))} {hτ : SlotTwist T A act R₀.readerCount hreaders τ}
  {pv : ℕ → RT.Perms ⋊[actHom hτ.act hτ.mul] H} {D₀ : DecoReading R₀}
  {untyped : Fin RT.letters → Fin R₀.letters} {hcount : ∀ a, R₀.readerCount (untyped a) = RT.readerCount a}
  {P : DecoProgram} {κ : ℕ → H} {st : ℕ × ℕ → H × Fin R₀.letters}
  (NT : NodeTables R₀.signature) (ra : ℕ → ℕ) (cutsAt : ℕ → List (ℕ × ℕ × ℕ × ℕ))
  (segs : ℕ → List (ℕ × Bool × Bool × ℕ)) (cw cv : ℕ → List AccTerm) (pl : H → ℕ × Bool → H)
  (tabV : ℕ → ℕ → ℕ → List AccTerm → List AccTerm → Option (DecoSel R₀ AccTerm)) (rail : Letter → Bool)
  (carries : Fin R₀.signature.coupons → Bool)
  (TableOK : ℕ → ℕ → ℕ → List AccTerm → List AccTerm → Option (DecoSel R₀ AccTerm) → Prop)

local notation "𝓡" => rdTD T X.letterOf tl loT hτ pv D₀ untyped hcount P κ

/-- **The returns of a recipe at a right lift are typed when the sides of its atoms are** (Section 12): a
return reads the dual half of its cap at the running lift of its letter, with the twist of its member. -/
theorem passReturnsLL_typed (ev : AccTerm → RT.Perms ⋊[actHom hτ.act hτ.mul] H) :
    ∀ (ρ : H) (r : Recipe) (offW offV : ℕ) (ms : List AccTerm),
      WordsOK NT ws ra cutsAt segs P X carries r →
      AtomsOK NT ws ra cutsAt segs cw cv tabV rail TableOK r offW offV ms →
      ms.length = (r.segSrc segs ra).length →
      SidesTypedLL T X.letterOf tl loT hτ pv D₀ untyped hcount P κ st NT ws ra cutsAt segs cw cv (outPC T X ws) pl ev
        ρ r offW offV ms →
      ∀ p ∈ passReturnsLL NT ws ra cutsAt segs cw cv 𝓡 P (outPC T X ws) pl ρ r offW offV ms,
        EntryTyped T X.letterOf tl loT hτ pv D₀ untyped hcount P κ st ev p
  | _, .coupon _ _ _, _, _, _, _, _, _, _, p, hp => absurd hp List.not_mem_nil
  | _, .identity _, _, _, _, _, _, _, _, p, hp => absurd hp List.not_mem_nil
  | _, .cup _, _, _, _, _, _, _, _, p, hp => absurd hp List.not_mem_nil
  | ρ, .cap w, offW, offV, ms, hW, _, hl, hS, p, hp => by
      obtain ⟨ci, hci, rfl⟩ := List.mem_map.mp hp
      have hi := (hW.2 ci.1 (List.fst_mem_of_mem_zipIdx hci)).1
      have hn : ms.length = (segs (ra w)).length + (segs (ra w)).length := by
        simp [hl, Expr.segSrc, dualSegs]
      set n := (segs (ra w)).length with hndef
      have hj : n - 1 - ci.1.1 < (dualSegs (segs (ra w))).length := by simp [dualSegs]; omega
      have hm : n - 1 - ci.1.1 < (ms.take n).length := by rw [List.length_take]; omega
      have hT := typesPort_of_segsTyped T X.letterOf tl loT hτ pv D₀ untyped hcount P κ st ev _ _ _ hS.1
        (n - 1 - ci.1.1) hj hm
      have hd : (dualSegs (segs (ra w)))[n - 1 - ci.1.1] =
          (((segs (ra w))[ci.1.1]).1, !((segs (ra w))[ci.1.1]).2.1, !((segs (ra w))[ci.1.1]).2.2.1,
            ((segs (ra w))[ci.1.1]).2.2.2) := by
        have key : ∀ k (hk : k = ci.1.1) (h : k < (segs (ra w)).length),
            (segs (ra w))[k] = (segs (ra w))[ci.1.1] := by
          intro k hk h; subst hk; rfl
        simp only [dualSegs, List.getElem_reverse, List.getElem_map, List.length_map]
        rw [key _ (by omega)]
      refine ⟨_, rfl, ?_⟩
      simp only [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hm]
      rw [hd] at hT
      exact hT
  | ρ, .comp f g, offW, offV, ms, hW, hA, hl, hS, p, hp => by
      obtain ⟨hWf, hWg, ht⟩ := hW
      simp only [passReturnsLL, List.mem_append] at hp
      rcases hp with hp | hp
      · exact passReturnsLL_typed ev ρ f offW offV ms hWf hA.1 hl hS.1 p hp
      · exact passReturnsLL_typed ev ρ g _ _ _ hWg hA.2
          (by rw [length_memOut NT ws ra cutsAt segs cw cv tabV rail P X carries _ f offW offV ms hWf hA.1 hl,
            length_eq_of_key ht]) hS.2 p hp
  | ρ, .tensor f g, offW, offV, ms, hW, hA, hl, hS, p, hp => by
      simp only [Expr.segSrc, List.length_append] at hl
      simp only [passReturnsLL, List.mem_append] at hp
      rcases hp with hp | hp
      · exact passReturnsLL_typed ev _ f _ _ _ hW.1 hA.1 (by simp [armIn]; omega) hS.1 p hp
      · exact passReturnsLL_typed ev ρ g _ _ _ hW.2 hA.2 (by simp; omega) hS.2 p hp

variable (hws : ∀ a, (P.word a).map Prod.fst = ws.word a) (hrl : ∀ a, NT.readLetter a = X.letterOf a)
  (hpt : ∀ (ρ : H) (a : ℕ), pl ρ (a, true) = ρ)
  (hmate : ∀ x, T.σ (X.letterOf (dualLetter x)) = (T.σ (X.letterOf x))⁻¹)
  (hdual : ∀ (x : Letter) (c : H),
    RT.letterSort (T.lo (T.σ (X.letterOf x) * c) (X.letterOf (dualLetter x))) = RT.letterSort (T.lo c (X.letterOf x)))

include hws hrl hpt hmate hdual in
/-- **The returns of the cuts of a cap have the lifts of their variables** Lemmas 14.24 and 14.36: the
return of a cut reads the dual letter of the cut at the lift moved by the permutation of the cut letter from the lift
of the reader of the cut. -/
theorem annotLifts_capReturns (w offW offV : ℕ) (ms : List AccTerm) (ρ : H)
    (hW : WordsOK NT ws ra cutsAt segs P X carries (.cap w)) :
    AnnotLifts T X ws P (recipeC NT ws ra cutsAt (.cap w)) ρ offV
      (passReturnsLL NT ws ra cutsAt segs cw cv 𝓡 P (outPC T X ws) pl ρ (.cap w) offW offV ms) := by
  intro p hp t' ht'
  obtain ⟨ci, hci, rfl⟩ := List.mem_map.mp hp
  have hget : (cutsAt w)[ci.2]? = some ci.1 := List.mem_zipIdx_iff_getElem?.mp hci
  obtain ⟨hlt, -, hlet, hsuf, hone⟩ := hW.2 ci.1 (List.mem_of_getElem? hget)
  have hts : ((cutsAt w).map Prod.snd)[ci.2]? = some ci.1.2 := by rw [List.getElem?_map, hget]; rfl
  have hV := varLifts_cutCap_some (T := T) (X := X) (ws := ws) (readLetterAt NT ws) (ra w) ρ _ _ _ hts
  have hvn : ci.2 < nVars (recipeC NT ws ra cutsAt (.cap w)) := by
    have := (List.getElem?_eq_some_iff.mp hV).1
    rwa [length_varLifts, length_liftVarKinds] at this
  refine ⟨rfl, ci.2, hvn, rfl, fun a l hal => ?_⟩
  change (varLifts T X ws (cutCap (readLetterAt NT ws) (ra w) ((cutsAt w).map Prod.snd)) ρ)[ci.2]? = _ at hal
  rw [hV, Option.some.injEq, Prod.mk.injEq, Option.some.injEq] at hal
  obtain ⟨rfl, rfl⟩ := hal
  dsimp only at ht'
  set sg := (segs (ra w)).getD ci.1.1 (0, false, false, 0) with hsg
  have hsgw : decoWordAt P sg.1 sg.2.1 = P.word ci.1.2.2.1 := by
    rw [← hlet]
    simp [segDecoWord, hsg]
  have h1 : (decoWordAt P sg.1 sg.2.1).length = 1 := by rw [hsgw]; exact hone
  obtain ⟨t, ht⟩ := List.length_eq_one_iff.mp h1
  have hdt : t' = DecoLetter.dual t := by
    rw [decoWordAt_not (P := P), ht] at ht'
    simp only [List.reverse_singleton, List.map_cons, List.map_nil, List.cons.injEq, and_true] at ht'
    exact ht'.symm
  have hwl : ws.word ci.1.2.2.1 = [t.1] := by rw [← hws, ← hsgw, ht]; rfl
  have hrd : readLetterAt NT ws (ci.1.2.2.1, false) = X.letterOf t.1 := by
    simp [readLetterAt, portWordAt, hwl, hrl]
  have hp2 : (𝓡).after (pl ρ (ra w, true)) (((segDecoWord P ((dualSegs (segs (ra w))).take
        ((segs (ra w)).length - 1 - ci.1.1))).map Prod.fst).map X.letterOf) =
      T.σ (X.letterOf t.1) * leftLift T.σ (X.letterOf t.1 ::
        (portWordAt ws (ci.1.2.2.2, false)).map X.letterOf) ρ := by
    rw [after_rdTD T X.letterOf tl loT hτ pv D₀ untyped hcount P κ, hpt, take_dualSegs _ hlt,
      segDecoWord_dualSegs, wordPerm_dualDeco hmate, hsuf, hws]
    simp [leftLift, portWordAt, mul_inv_rev, mul_assoc]
    rfl
  rw [hrd]
  show RT.letterSort (T.lo _ _) = RT.letterSort (T.lo ((𝓡).after (pl ρ (ra w, true)) (((segDecoWord P
    ((dualSegs (segs (ra w))).take ((segs (ra w)).length - 1 - ci.1.1))).map Prod.fst).map X.letterOf)) _)
  rw [hp2, hdt]
  exact (hdual t.1 _).symm

include hws hrl hpt hmate hdual in
/-- **The returns of a recipe at a right lift have the lifts of their variables** (Lemma 14.36): by induction on the
recipe, from the returns of the cuts of its caps (`annotLifts_comp`, `annotLifts_tensor`). -/
theorem annotLifts_passReturnsLL : ∀ (ρ : H) (r : Recipe) (offW offV : ℕ) (ms : List AccTerm),
    WordsOK NT ws ra cutsAt segs P X carries r →
    AnnotLifts T X ws P (recipeC NT ws ra cutsAt r) ρ offV
      (passReturnsLL NT ws ra cutsAt segs cw cv 𝓡 P (outPC T X ws) pl ρ r offW offV ms)
  | _, .coupon _ _ _, _, _, _, _ => fun _ hp => absurd hp List.not_mem_nil
  | _, .identity _, _, _, _, _ => fun _ hp => absurd hp List.not_mem_nil
  | _, .cup _, _, _, _, _ => fun _ hp => absurd hp List.not_mem_nil
  | ρ, .cap w, offW, offV, ms, hW =>
      annotLifts_capReturns NT ra cutsAt segs cw cv pl carries hws hrl hpt hmate hdual w offW offV ms ρ hW
  | ρ, .comp f g, offW, offV, ms, hW =>
      annotLifts_comp (annotLifts_passReturnsLL ρ f offW offV ms hW.1) (annotLifts_passReturnsLL ρ g _ _ _ hW.2.1)
  | ρ, .tensor f g, _, _, _, hW =>
      annotLifts_tensor (annotLifts_passReturnsLL _ f _ _ _ hW.1) (annotLifts_passReturnsLL ρ g _ _ _ hW.2)

variable (hsl : ∀ l : List (ℕ × Bool × Bool × ℕ),
    segsLetters X.letterOf P (segPairs l) = ((segDecoWord P l).map Prod.fst).map X.letterOf)
  (hpl : ∀ (ρ : H) (a : ℕ), pl ρ (a, false) = leftLift T.σ ((ws.word a).map X.letterOf) ρ)
  (hsortR : ∀ (l₁ l₂ : H) (a b : Fin R₀.letters) (v : H), RT.letterSort (T.lo l₁ a) = RT.letterSort (T.lo l₂ b) →
    RT.letterSort (T.lo (l₁ * v) a) = RT.letterSort (T.lo (l₂ * v) b))
  (hone : ∀ (j : ℕ) (b : Bool) (u : H) (t' : DecoLetter), decoWordAt P j b = [t'] →
    TypesPort T X.letterOf st (fun h => (pv h).right) P (j, b) u →
      RT.letterSort (T.lo ((st t'.2.1).1 * u⁻¹) (st t'.2.1).2) = RT.letterSort (T.lo 1 (X.letterOf t'.1)))

include hws hrl hpl hpt hmate hdual hsl hsortR hone in
/-- **The carried positions of an owner are at the sorts of their variables** (Lemmas 13.27, 14.34, 14.36 and 14.37):
in an expression `c` reading the variables of the recipe at its lifts, with the members read at the leaves of the
occurrences of `c` and the frames at `ν`, when the sides of the atoms of the recipe are typed. The
positions but the returns are those at the lifts (`hR`), the returns read the dual halves of the caps. -/
theorem entSortAt_passCarried (ev : AccTerm → RT.Perms ⋊[actHom hτ.act hτ.mul] H) {c : CExpr R₀.signature}
    {ρ : H} {ν : ℕ → H} (r : Recipe) (offW : ℕ) (ms : List AccTerm)
    (hW : WordsOK NT ws ra cutsAt segs P X carries r)
    (hA : AtomsOK NT ws ra cutsAt segs cw cv tabV rail TableOK r offW 0 ms)
    (hl : ms.length = (r.segSrc segs ra).length)
    (hS : SidesTypedLL T X.letterOf tl loT hτ pv D₀ untyped hcount P κ st NT ws ra cutsAt segs cw cv (outPC T X ws) pl
      ev ρ r offW 0 ms)
    (hc : ∀ i < nVars (recipeC NT ws ra cutsAt r),
      (varLifts T X ws c ρ)[i]? = (varLifts T X ws (recipeC NT ws ra cutsAt r) ρ)[i]?)
    (hev : ∀ m : AccTerm, (ev m).right = m.eval (leafTwAt T X ws c ρ) ν)
    (hR : ∀ e ∈ passCarriedR NT ws ra cutsAt segs cw cv P r offW 0 ms,
      ∃ p ∈ passCarriedLL NT ws ra cutsAt segs cw cv 𝓡 P (outPC T X ws) pl ρ r offW 0 ms, p.1 = e) :
    ∀ e ∈ passCarried NT ws ra cutsAt segs cw cv P r offW 0 ms, EntSortAt T X ws st P ν c ρ e := by
  intro e he
  rcases mem_passCarried_returns NT ws ra cutsAt segs cw cv 𝓡 P (outPC T X ws) pl ρ r offW 0 ms e he with
    h | ⟨p, hp, rfl⟩
  · obtain ⟨p, hp, rfl⟩ := hR e h
    exact entSortAt_of_annotLifts hsortR hone hc
      (annotLifts_passCarriedLL NT ra cutsAt segs cw cv pl tabV rail carries TableOK hws hrl hpl hsl ρ r offW 0 ms
        hW hA hl)
      (passCarriedLL_typed T X.letterOf tl loT hτ pv D₀ untyped hcount P κ st NT ws ra cutsAt segs cw cv
        (outPC T X ws) pl tabV rail X carries TableOK ev ρ r offW 0 ms hW hA hl hS)
      (fun p _ => hev p.1.1) p hp
  · exact entSortAt_of_annotLifts hsortR hone hc
      (annotLifts_passReturnsLL NT ra cutsAt segs cw cv pl carries hws hrl hpt hmate hdual ρ r offW 0 ms hW)
      (passReturnsLL_typed NT ra cutsAt segs cw cv pl tabV rail carries TableOK ev ρ r offW 0 ms hW hA hl hS)
      (fun p _ => hev p.1.1) p hp

end Typed

end SymPlGH.Record.Direct
