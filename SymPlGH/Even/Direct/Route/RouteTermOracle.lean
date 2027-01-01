module

public import SymPlGH.Even.Direct.TermPar4Leaves
public import SymPlGH.Even.Direct.RouteWalk.RouteWalkPairs

/-!
# The oracle values of the read cups at four tuples are keyed jointly

Lemmas 14.36 and 14.37, at the typed datum, read in the labelled frame of Lemma 14.24.

At the root of a text, the typed oracle values of the read cups at four tuples, read at the lifts of their turn
coordinates which run along the letters of the value from the left lift of the output, and typed there, are keyed
jointly at the left lifts of their outputs (`wordNodesFit_cups4`, as `wordNodesFit_cupsKeyed`), when the members of the
oracle at the four tuples lie in `Γ` and commute.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Evaluation.Odd.Record
open SymPlGH.Evaluation.Odd.Record.EvenProg (NoDupRef)
open PlanarCounting.Statement (ExactFieldPresentation)

section Cups4

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H] [Fintype H]
  {T : LiftedLetters RT R₀.letters H} (lo : Letter → Fin R₀.letters) (tl : Letter → H → Letter)
  (loT : Letter → Fin RT.letters) {A : H → Matrix RT.Reg RT.Reg L.K} {act : H → RT.Perms → RT.Perms}
  {readers : Fin R₀.letters → ℕ} {hreaders : ∀ l a, RT.readerCount (T.lo l a) = readers a}
  {τ : H → Equiv.Perm (Σ s, Fin (RT.slots s))} (hτ : SlotTwist T A act readers hreaders τ)
  (st : ℕ × ℕ → H × Fin R₀.letters) (tw : ℕ → H) (P : DecoProgram)
  (Γ : Subgroup (RT.Perms ⋊[actHom hτ.act hτ.mul] H)) {q : ℕ} (hq : RT.slotWidth ≤ q)
  {op : Fin q → Fin q → Fin q → Fin q} (hop : TwistOperation (RT.sortFrame hq Finset.univ) op)
  (pv : Fin 4 → ℕ → RT.Perms ⋊[actHom hτ.act hτ.mul] H) (D₀ : Fin 4 → DecoReading R₀)
  (untyped : Fin RT.letters → Fin R₀.letters) (hcount : ∀ a, R₀.readerCount (untyped a) = RT.readerCount a)
  (κ : ℕ → H) (hun : ∀ x, RT.readerCount x = readers (untyped x))
  (hlo : ∀ x l, loT (tl x l) = T.lo l (lo x))
  (hdual : ∀ x l, tl (dualLetter x) (T.σ (lo x) * l) = dualLetter (tl x l))
  (hmate : ∀ x, T.σ (lo (dualLetter x)) = (T.σ (lo x))⁻¹) (hunlo : ∀ l a, untyped (T.lo l a) = a)
  (hpos : ∀ a, 0 < readers a) (hsd : ∀ y, RT.letterSort (loT (dualLetter y)) = RT.letterSort (loT y))
  (hκ : ∀ i u, TypesNode T lo st tw P i u → TypesNode T lo st tw P i (κ i))
  (hΓ : ∀ j h, pv j h ∈ Γ) (hpvr : ∀ j h, (pv j h).right = tw h)
  (hpv4 : ∀ h, Comm4 hτ hq hop fun j => pv j h) (hinj : Function.Injective (RT.sortFrame hq Finset.univ).label)
  (hS : T.ActsOnSorts readers hreaders act)

local notation "PT" => typedDecoProgram T lo tl P
set_option quotPrecheck false in
local notation "DT" j => tdReading (D₀ j) loT untyped hcount (fun h => (pv j h).left) P act κ
set_option quotPrecheck false in
local notation "AL4" j => liftSelTyped T readers hreaders untyped hun act PT (DT j) hunlo hS
  (refCons_typed T untyped lo tl P (DT j) hmate hdual (tdReading_lo_typed lo tl loT P untyped hcount κ (D₀ j)
    (fun h => (pv j h).left) hlo) hunlo)

variable (ws : WordProgram) (X : CompressedExpansion R₀.signature) (wp : CExpr R₀.signature → List ℕ)
  (hloX : X.letterOf = lo) (hreaders₀ : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a)

include hmate hdual hlo hunlo hloX in
/-- **At the root of a text the typed oracle values of the read cups at four tuples are keyed jointly at the left
lifts of their outputs** (Lemmas 14.24, 14.36 and 14.37; as `wordNodesFit_cupsKeyed`). -/
theorem wordNodesFit_cups4 (po : Fin 4 → ℕ → RT.Perms ⋊[actHom hτ.act hτ.mul] H) (two : ℕ → H)
    (hΓo : ∀ w h, po w h ∈ Γ) (hpvro : ∀ w h, (po w h).right = two h)
    (hpv4o : ∀ h, Comm4 hτ hq hop fun w => po w h)
    (htp : ∀ (p : ℕ × Bool) (u : H), TypesPort T lo st two P p u → TypesPort T lo st tw P p u)
    (turns : List (ℕ × DecoSel R₀ ℕ)) (isLeaf : ℕ → Bool) (c : CExpr R₀.signature)
    (htyped : TypedRefsL T lo st two P turns (slotLiftsC T X ws wp (EvenProg.outPC T X ws) 1 c) c)
    (hnl : WordNodesFit T X ws (RouteNodeLifts T X ws wp P turns (fun h => (po 0 h).left) isLeaf) 1 c 0) :
    WordNodesFit T X ws (fun ρ J off => ∀ q, J = .cup q →
      Par4 lo tl loT hτ st tw P Γ hq hop pv D₀ untyped hcount κ (permLift (EvenProg.outPC T X ws J) ρ)
        (fun w => pruneSel PT (tdOracleL T lo hreaders₀ P (tableOracle turns fun h => (po w h).left)
          (slotLiftsC T X ws wp (EvenProg.outPC T X ws) 1 c) off))) 1 c 0 := by
  have hpos := wordNodesFit_nodeSlotLifts T X ws wp (slotLiftsC T X ws wp (EvenProg.outPC T X ws) 1 c) (nWord c) c 1 0
    (fun k _ => by rw [Nat.zero_add]) (by omega)
  refine WordNodesFit.mono (fun ρ J off h => ?_) 1 c 0 (WordNodesFit.and 1 c 0 hpos hnl)
  intro q hq
  subst hq
  obtain ⟨⟨hl, hoff⟩, -, hrun⟩ := h
  simp only [hloX] at hrun
  change Par4 lo tl loT hτ st tw P Γ hq hop pv D₀ untyped hcount κ _ fun w => pruneSel PT
    (typedSelL T lo hreaders₀ P (((turns.lookup off).getD (.lit [])).map fun h => (po w h).left)
      ((slotLiftsC T X ws wp (EvenProg.outPC T X ws) 1 c).getD off []))
  rw [hl]
  refine par4_pruneSel lo tl loT hτ st tw P Γ hq hop pv D₀ untyped hcount κ ?_
  refine par4_typedSelL lo tl loT hτ st tw P Γ hq hop pv D₀ untyped hcount κ hlo hdual hmate hunlo hreaders₀ po two
    hΓo hpvro hpv4o htp _ _ _ ?_ (hrun rfl)
  cases hlk : turns.lookup off with
  | none => trivial
  | some σ =>
      have h := htyped off hoff σ hlk
      rw [hl] at h
      exact h

variable (trLabel : ℕ) (stripL : ℕ → Bool)

include hmate hdual hlo hunlo hloX in
/-- **At the root of a text the typed oracle values of the strips at four tuples are keyed jointly at the ends of
their outputs** (Lemmas 14.24, 14.36 and 14.37; as `wordNodesFit_stripsKeyed`):
the first runs at the left lift of the output, the second runs at the left lift of their letters before the right
lift. -/
theorem wordNodesFit_strips4 (po : Fin 4 → ℕ → RT.Perms ⋊[actHom hτ.act hτ.mul] H) (two : ℕ → H)
    (hΓo : ∀ w h, po w h ∈ Γ) (hpvro : ∀ w h, (po w h).right = two h)
    (hpv4o : ∀ h, Comm4 hτ hq hop fun w => po w h)
    (htp : ∀ (p : ℕ × Bool) (u : H), TypesPort T lo st two P p u → TypesPort T lo st tw P p u)
    (turns : List (ℕ × DecoSel R₀ ℕ)) (isLeaf : ℕ → Bool)
    (hleaf : ∀ l, isLeaf l = true → stripL l = false) (c : CExpr R₀.signature)
    (htyped : TypedRefsL T lo st two P turns (slotLiftsC T X ws wp (EvenProg.outPC T X ws) 1 c) c)
    (hnl : WordNodesFit T X ws (RouteNodeLifts T X ws wp P turns (fun h => (po 0 h).left) isLeaf) 1 c 0)
    (hperm : WordNodesFit T X ws (fun _ J off => isStripT stripL trLabel J = true →
      wordPerm T.σ (decoSelLetters lo P ((turns.lookup off).getD (.lit []))) = EvenProg.outPC T X ws J) 1 c 0) :
    WordNodesFit T X ws (fun ρ J off => isStripT stripL trLabel J = true →
      (∃ x z : Fin 4 → DecoSel RT RT.Perms, (∀ w, tdOracleL T lo hreaders₀ P (tableOracle turns fun h => (po w h).left)
          (slotLiftsC T X ws wp (EvenProg.outPC T X ws) 1 c) off = .cat (x w) (z w)) ∧
        Par4 lo tl loT hτ st tw P Γ hq hop pv D₀ untyped hcount κ (permLift (EvenProg.outPC T X ws J) ρ)
          (fun w => pruneSel PT (x w)) ∧
        Par4 lo tl loT hτ st tw P Γ hq hop pv D₀ untyped hcount κ
          (permLift (selPerm T untyped (DecoSel.den PT (DT 0) (z 0))) ρ) (fun w => pruneSel PT (z w))) ∨
      ∀ w x z, tdOracleL T lo hreaders₀ P (tableOracle turns fun h => (po w h).left)
          (slotLiftsC T X ws wp (EvenProg.outPC T X ws) 1 c) off ≠ .cat x z) 1 c 0 := by
  have hpos := wordNodesFit_nodeSlotLifts T X ws wp (slotLiftsC T X ws wp (EvenProg.outPC T X ws) 1 c) (nWord c) c 1 0
    (fun k _ => by rw [Nat.zero_add]) (by omega)
  refine WordNodesFit.mono (fun ρ J off h => ?_) 1 c 0
    (WordNodesFit.and 1 c 0 (WordNodesFit.and 1 c 0 hpos hnl) hperm)
  intro hst
  obtain ⟨⟨⟨hl, hoff⟩, -, hrun⟩, hP⟩ := h
  simp only [hloX] at hrun
  obtain ⟨lab, a, b, rfl⟩ : ∃ lab a b, J = .table lab a b := by
    cases J <;> simp [isStripT] at hst
    exact ⟨_, _, _, rfl⟩
  have hflag : leafFlagOf isLeaf (.table (S := R₀.signature) lab a b) = false := by
    obtain ⟨-, hsl⟩ := isStripT_table.mp hst
    show isLeaf lab = false
    cases hi : isLeaf lab
    · rfl
    · exact absurd (hleaf lab hi) (by rw [hsl]; decide)
  have hrun' := hrun hflag
  have hP' := hP hst
  change (∃ x z : Fin 4 → DecoSel RT RT.Perms, (∀ w, typedSelL T lo hreaders₀ P
      (((turns.lookup off).getD (.lit [])).map fun h => (po w h).left)
        ((slotLiftsC T X ws wp (EvenProg.outPC T X ws) 1 c).getD off []) = .cat (x w) (z w)) ∧ _ ∧ _) ∨
    ∀ w x z, typedSelL T lo hreaders₀ P (((turns.lookup off).getD (.lit [])).map fun h => (po w h).left)
        ((slotLiftsC T X ws wp (EvenProg.outPC T X ws) 1 c).getD off []) ≠ .cat x z
  rw [hl]
  have hT : TypedSelL T lo st two P ((turns.lookup off).getD (.lit []))
      (nodeSlotLifts T X ws wp ρ (.table lab a b)) := by
    cases hlk : turns.lookup off with
    | none => trivial
    | some σ =>
        have h := htyped off hoff σ hlk
        rw [hl] at h
        exact h
  generalize (turns.lookup off).getD (.lit []) = σ₀ at hT hrun' hP' ⊢
  generalize nodeSlotLifts T X ws wp ρ (.table lab a b) = ls at hT hrun' ⊢
  cases σ₀ with
  | cat x₀ z₀ =>
      left
      rw [decoSelLetters, List.length_append, runLifts_map_append] at hrun'
      have hx : ls.take (decoSelLetters lo P x₀).length =
          runLifts (leftLift T.σ (outLettersC X ws (.table lab a b)) ρ) ((decoSelLetters lo P x₀).map T.σ) := by
        have h' := congrArg (List.take (decoSelLetters lo P x₀).length) hrun'
        rwa [List.take_take, Nat.min_eq_left (by omega),
          List.take_left' (by rw [length_runLifts, List.length_map])] at h'
      have hz : (ls.drop (decoSelLetters lo P x₀).length).take (decoSelLetters lo P z₀).length =
          runLifts (wordPerm T.σ (decoSelLetters lo P x₀) * leftLift T.σ (outLettersC X ws (.table lab a b)) ρ)
            ((decoSelLetters lo P z₀).map T.σ) := by
        have h' := congrArg (List.drop (decoSelLetters lo P x₀).length) hrun'
        rwa [List.drop_take, Nat.add_sub_cancel_left,
          List.drop_left' (by rw [length_runLifts, List.length_map])] at h'
      refine ⟨fun w => typedSelL T lo hreaders₀ P (x₀.map fun h => (po w h).left) ls,
        fun w => typedSelL T lo hreaders₀ P (z₀.map fun h => (po w h).left) (ls.drop (decoSelLetters lo P x₀).length),
        fun w => ?_, ?_, ?_⟩
      · change DecoSel.cat _ (typedSelL T lo hreaders₀ P (z₀.map fun h => (po w h).left)
          (ls.drop (decoSelLetters lo P (x₀.map fun h => (po w h).left)).length)) = _
        rw [decoSelLetters_map]
      · exact par4_pruneSel lo tl loT hτ st tw P Γ hq hop pv D₀ untyped hcount κ
          (par4_typedSelL lo tl loT hτ st tw P Γ hq hop pv D₀ untyped hcount κ hlo hdual hmate hunlo hreaders₀ po two
            hΓo hpvro hpv4o htp x₀ ls _ hT.1 hx)
      · have hz' := par4_typedSelL lo tl loT hτ st tw P Γ hq hop pv D₀ untyped hcount κ hlo hdual hmate hunlo hreaders₀
          po two hΓo hpvro hpv4o htp z₀ _ _ hT.2 hz
        have hzZ := typedSelL_eq_typedSelZ T lo hreaders₀ P (z₀.map fun h => (po 0 h).left)
          (ls.drop (decoSelLetters lo P x₀).length)
          (wordPerm T.σ (decoSelLetters lo P x₀) * leftLift T.σ (outLettersC X ws (.table lab a b)) ρ)
          (by rwa [decoSelLetters_map])
        have hwz : selPerm T untyped (DecoSel.den PT (DT 0)
            (typedSelL T lo hreaders₀ P (z₀.map fun h => (po 0 h).left)
              (ls.drop (decoSelLetters lo P x₀).length))) = wordPerm T.σ (decoSelLetters lo P z₀) := by
          rw [hzZ, selPerm_den_typedSelZ lo tl loT hτ P (pv 0) (D₀ 0) untyped hcount κ hlo hdual hmate hunlo hreaders₀,
            decoSelLetters_map]
        rw [hwz]
        have hl₂ : wordPerm T.σ (decoSelLetters lo P x₀) * leftLift T.σ (outLettersC X ws (.table lab a b)) ρ =
            permLift (wordPerm T.σ (decoSelLetters lo P z₀)) ρ := by
          change wordPerm T.σ (decoSelLetters lo P (.cat x₀ z₀)) = EvenProg.outPC T X ws (.table lab a b) at hP'
          rw [decoSelLetters, wordPerm_append] at hP'
          change _ * ((EvenProg.outPC T X ws (.table lab a b))⁻¹ * ρ) = _
          rw [← hP']
          simp only [permLift]
          group
        rw [← hl₂]
        exact par4_pruneSel lo tl loT hτ st tw P Γ hq hop pv D₀ untyped hcount κ hz'
  | lit _ => exact Or.inr fun w x z h => by cases h
  | ref _ _ _ => exact Or.inr fun w x z h => by cases h
  | dupRef _ _ _ _ => exact Or.inr fun w x z h => by cases h

end Cups4

end SymPlGH.Record.Direct
