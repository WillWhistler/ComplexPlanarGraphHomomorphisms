module

public import SymPlGH.Even.Direct.Elim.ElimOwnerTyped
public import SymPlGH.Even.Direct.Elim.ElimOwnerInnerEnds
public import SymPlGH.Even.Direct.TD.TDOracleMerge

/-!
# The input lifts of the tables of an owner

Lemma 14.37 (the lift of a letter is the lift of the first letter of its word
moved by the letters before it), read at the typed datum (Lemmas 13.25 and 14.37).

The input lifts of the word nodes of the compiled recipe of an owner at the first word node of the atom of a coupon
are those of the compiled coupon at the right lift of the atom (`inLiftsC_coupon_atom`), and so with the read layers of
the node after them (`inLiftsC_withReads_atom`). The input lift of the table node of a table of list `1` is the lift of
the first end of the first letter of its input (`inLiftsC_table_atom`), and the lift of every further letter of the
input is that lift moved by the letters before it (`endLift_coupon_src`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Record.EvenProg
open PlanarCounting.Statement (ExactFieldPresentation)

local notation "Recipe" => SymPlGH.Record.Direct.Expr

section InLifts

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  {T : LiftedLetters RT R₀.letters H} {X : CompressedExpansion R₀.signature} {ws : WordProgram}
  {NT : NodeTables R₀.signature} {ra : ℕ → ℕ} {cutsAt : ℕ → List (ℕ × ℕ × ℕ × ℕ)}

omit [Group H] in
/-- The word nodes of a coupon lie among the word nodes of the compiled recipe from the first word node of its atom. -/
theorem atomWord_add_lt_nWord : ∀ (r : Recipe), r.addresses.Nodup → ∀ c ∈ recipeTriples r, ∀ k,
    k < nWord (couponExpr NT ws c.1 (ra c.2.1) (ra c.2.2)) →
      atomWord ws NT ra cutsAt r c.2.2 + k < nWord (recipeC NT ws ra cutsAt r)
  | .coupon l s t, _, c, hc, k, hk => by
      simp only [recipeTriples, List.mem_singleton] at hc
      subst hc
      simpa [atomWord, recipeC, translateRecipeCut] using hk
  | .identity _, _, c, hc, _, _ => by simp [recipeTriples] at hc
  | .cup _, _, c, hc, _, _ => by simp [recipeTriples] at hc
  | .cap _, _, c, hc, _, _ => by simp [recipeTriples] at hc
  | .comp f g, hnd, c, hc, k, hk => by
      have hrc : recipeC NT ws ra cutsAt (.comp f g) = .comp (recipeC NT ws ra cutsAt f) (recipeC NT ws ra cutsAt g) :=
        rfl
      rcases List.mem_append.mp hc with h | h
      · have hf := (recipeTriples_addresses f c h).2
        have ih := atomWord_add_lt_nWord f (List.nodup_append.mp hnd).1 c h k hk
        simp only [atomWord, hf, ↓reduceIte, hrc, nWord]
        omega
      · have hg := (recipeTriples_addresses g c h).2
        have hnf : c.2.2 ∉ f.addresses := fun h' => List.disjoint_of_nodup_append hnd h' hg
        have ih := atomWord_add_lt_nWord g (List.nodup_append.mp hnd).2.1 c h k hk
        simp only [atomWord, hnf, ↓reduceIte, hrc, nWord]
        omega
  | .tensor f g, hnd, c, hc, k, hk => by
      have hrc : recipeC NT ws ra cutsAt (.tensor f g) =
          .tensor (recipeC NT ws ra cutsAt f) (recipeC NT ws ra cutsAt g) := rfl
      rcases List.mem_append.mp hc with h | h
      · have hf := (recipeTriples_addresses f c h).2
        have ih := atomWord_add_lt_nWord f (List.nodup_append.mp hnd).1 c h k hk
        simp only [atomWord, hf, ↓reduceIte, hrc, nWord]
        omega
      · have hg := (recipeTriples_addresses g c h).2
        have hnf : c.2.2 ∉ f.addresses := fun h' => List.disjoint_of_nodup_append hnd h' hg
        have ih := atomWord_add_lt_nWord g (List.nodup_append.mp hnd).2.1 c h k hk
        simp only [atomWord, hnf, ↓reduceIte, hrc, nWord]
        omega

/-- **The input lifts of a compiled recipe at the atom of a coupon are those of the compiled coupon** at the right lift
of the atom. -/
theorem inLiftsC_coupon_atom : ∀ (r : Recipe), r.addresses.Nodup → ∀ c ∈ recipeTriples r, ∀ (ρ : H) (k : ℕ),
    k < nWord (couponExpr NT ws c.1 (ra c.2.1) (ra c.2.2)) →
      (inLiftsC (inPC T X ws) (outPC T X ws) ρ (recipeC NT ws ra cutsAt r)).getD
          (atomWord ws NT ra cutsAt r c.2.2 + k) [] =
        (inLiftsC (inPC T X ws) (outPC T X ws) (atomLift T X ws NT ra cutsAt r ρ c.2.2)
          (couponExpr NT ws c.1 (ra c.2.1) (ra c.2.2))).getD k []
  | .coupon l s t, _, c, hc, ρ, k, _ => by
      simp only [recipeTriples, List.mem_singleton] at hc
      subst hc
      simp [atomWord, atomLift, recipeC, translateRecipeCut]
  | .identity _, _, c, hc, _, _, _ => by simp [recipeTriples] at hc
  | .cup _, _, c, hc, _, _, _ => by simp [recipeTriples] at hc
  | .cap _, _, c, hc, _, _, _ => by simp [recipeTriples] at hc
  | .comp f g, hnd, c, hc, ρ, k, hk => by
      have hrc : recipeC NT ws ra cutsAt (.comp f g) = .comp (recipeC NT ws ra cutsAt f) (recipeC NT ws ra cutsAt g) :=
        rfl
      rcases List.mem_append.mp hc with h | h
      · have hf := (recipeTriples_addresses f c h).2
        have ih := inLiftsC_coupon_atom f (List.nodup_append.mp hnd).1 c h ρ k hk
        have hlt : atomWord ws NT ra cutsAt f c.2.2 + k <
            (inLiftsC (inPC T X ws) (outPC T X ws) ρ (recipeC NT ws ra cutsAt f)).length := by
          rw [length_inLiftsC]
          exact atomWord_add_lt_nWord f (List.nodup_append.mp hnd).1 c h k hk
        simp only [atomWord, atomLift, hf, ↓reduceIte, hrc, inLiftsC]
        rw [List.getD_append _ _ _ _ hlt, ih]
      · have hg := (recipeTriples_addresses g c h).2
        have hnf : c.2.2 ∉ f.addresses := fun h' => List.disjoint_of_nodup_append hnd h' hg
        have ih := inLiftsC_coupon_atom g (List.nodup_append.mp hnd).2.1 c h ρ k hk
        simp only [atomWord, atomLift, hnf, ↓reduceIte, hrc, inLiftsC]
        rw [show nWord (recipeC NT ws ra cutsAt f) + atomWord ws NT ra cutsAt g c.2.2 + k =
            (inLiftsC (inPC T X ws) (outPC T X ws) ρ (recipeC NT ws ra cutsAt f)).length +
              (atomWord ws NT ra cutsAt g c.2.2 + k) by rw [length_inLiftsC]; omega,
          getD_append_length_add, ih]
  | .tensor f g, hnd, c, hc, ρ, k, hk => by
      have hrc : recipeC NT ws ra cutsAt (.tensor f g) =
          .tensor (recipeC NT ws ra cutsAt f) (recipeC NT ws ra cutsAt g) := rfl
      rcases List.mem_append.mp hc with h | h
      · have hf := (recipeTriples_addresses f c h).2
        have ih := inLiftsC_coupon_atom f (List.nodup_append.mp hnd).1 c h
          (leftLift T.σ (outLettersC X ws (recipeC NT ws ra cutsAt g)) ρ) k hk
        have hlt : atomWord ws NT ra cutsAt f c.2.2 + k < (inLiftsC (inPC T X ws) (outPC T X ws)
            ((outPC T X ws (recipeC NT ws ra cutsAt g))⁻¹ * ρ) (recipeC NT ws ra cutsAt f)).length := by
          rw [length_inLiftsC]
          exact atomWord_add_lt_nWord f (List.nodup_append.mp hnd).1 c h k hk
        simp only [atomWord, atomLift, hf, ↓reduceIte, hrc, inLiftsC]
        rw [List.getD_append _ _ _ _ hlt]
        exact ih
      · have hg := (recipeTriples_addresses g c h).2
        have hnf : c.2.2 ∉ f.addresses := fun h' => List.disjoint_of_nodup_append hnd h' hg
        have ih := inLiftsC_coupon_atom g (List.nodup_append.mp hnd).2.1 c h ρ k hk
        simp only [atomWord, atomLift, hnf, ↓reduceIte, hrc, inLiftsC]
        rw [show nWord (recipeC NT ws ra cutsAt f) + atomWord ws NT ra cutsAt g c.2.2 + k =
            (inLiftsC (inPC T X ws) (outPC T X ws) ((outPC T X ws (recipeC NT ws ra cutsAt g))⁻¹ * ρ)
              (recipeC NT ws ra cutsAt f)).length + (atomWord ws NT ra cutsAt g c.2.2 + k) by
            rw [length_inLiftsC]; omega,
          getD_append_length_add, ih]

/-- **The table node of a table coupon is read at the left lift of its input**, after the word nodes of the readers of
its read inputs. -/
theorem inLiftsC_couponExpr_table {l : ℕ} (hl : NT.listOne l = true) (a b : ℕ) (ρ : H) :
    (inLiftsC (inPC T X ws) (outPC T X ws) ρ (couponExpr NT ws l a b)).getD (inWords NT ws l a b) [] =
      [permLift (inPC T X ws (.table l (a, false) (b, false))) ρ] := by
  have htab : (inLiftsC (inPC T X ws) (outPC T X ws) ρ (tableExpr NT ws l a b)).getD 0 [] =
      [permLift (inPC T X ws (.table l (a, false) (b, false))) ρ] := by
    unfold tableExpr
    cases freshReadOf NT ws l a b with
    | none => rfl
    | some r =>
        show (inLiftsC (inPC T X ws) (outPC T X ws) ρ (.table l (a, false) (b, false)) ++
          inLiftsC (inPC T X ws) (outPC T X ws) ρ r).getD 0 [] = _
        rfl
  cases hi : inReadOf NT ws l a b with
  | none => rw [couponExpr_of_noIn hl hi, inWords_of_none hi, htab]
  | some ri =>
      rw [couponExpr_of_in hl hi, show inWords NT ws l a b = wordCount ri by simp [inWords, hi]]
      have hlen : (inLiftsC (inPC T X ws) (outPC T X ws) ρ ri).length = wordCount ri := by
        rw [length_inLiftsC, nWord_eq_wordCount]
      have e := getD_append_length_add (inLiftsC (inPC T X ws) (outPC T X ws) ρ ri)
        (inLiftsC (inPC T X ws) (outPC T X ws) ρ (tableExpr NT ws l a b)) [] 0
      rw [Nat.add_zero, hlen] at e
      show (inLiftsC (inPC T X ws) (outPC T X ws) ρ ri ++
        inLiftsC (inPC T X ws) (outPC T X ws) ρ (tableExpr NT ws l a b)).getD (wordCount ri) [] = _
      rw [e, htab]

/-- **The table node of a table coupon of a compiled recipe is read at the lift of the first end of the first letter
of its input** in the recipe, at the right lift of its atom. -/
theorem inLiftsC_table_atom (r : Recipe) (hnd : r.addresses.Nodup) {c : ℕ × ℕ × ℕ} (hc : c ∈ recipeTriples r)
    (hl : NT.listOne c.1 = true) (ρ : H) (b : Bool) :
    (inLiftsC (inPC T X ws) (outPC T X ws) ρ (recipeC NT ws ra cutsAt r)).getD
        (atomWord ws NT ra cutsAt r c.2.2 + inWords NT ws c.1 (ra c.2.1) (ra c.2.2)) [] =
      [endLift T X ws NT ra cutsAt (.coupon c.1 c.2.1 c.2.2) (atomLift T X ws NT ra cutsAt r ρ c.2.2)
        ((c.2.1, 0), b)] := by
  have hst : c.2.1 ≠ c.2.2 := recipeTriples_src_ne_tgt r hnd c hc
  have hk : inWords NT ws c.1 (ra c.2.1) (ra c.2.2) < nWord (couponExpr NT ws c.1 (ra c.2.1) (ra c.2.2)) := by
    have := one_le_wordCount_tableExpr (NT := NT) (ws := ws) (l := c.1) (s := ra c.2.1) (t := ra c.2.2)
    rw [nWord_eq_wordCount, wordCount_couponExpr_listOne hl]
    omega
  rw [inLiftsC_coupon_atom r hnd c hc ρ _ hk, inLiftsC_couponExpr_table hl]
  simp only [endLift, hst, ↓reduceIte, placeLift, List.take_zero, wordPerm_nil, one_mul, permLift, inPC, leftLift]
  rfl

end InLifts

/-! ## The read layers -/

section Reads

variable {L : ExactFieldPresentation} {R₀ : RecordDatum L} {H : Type} [Group H]
  (inProgram outP : CExpr R₀.signature → H) (letter : ℕ × Bool → Fin R₀.letters) (endOf : ℕ → Bool) (e0 : ℕ)
  (addr : ℕ → ℕ) (row : List (ℕ × Bool))

/-- **The word nodes of a node before its read layers keep their input lifts.** -/
theorem getD_inLiftsC_withReads (ρ : H) : ∀ (pieces : List (StrandStart × (ℕ × ℕ × ℕ))) (c : CExpr R₀.signature)
    {k : ℕ}, k < nWord c →
      (inLiftsC inProgram outP ρ (withReads letter endOf e0 addr row pieces c)).getD k [] = (inLiftsC inProgram outP ρ c).getD k []
  | [], _, _, _ => rfl
  | st :: rest, c, k, hk => by
      have e : withReads letter endOf e0 addr row (st :: rest) c = withReads letter endOf e0 addr row rest
          (if readPort endOf st ∈ row then
            .comp c (readLayer e0 addr (readPort endOf st) (readPieceOf letter endOf st) row) else c) := rfl
      rw [e]
      split_ifs with hin
      · rw [getD_inLiftsC_withReads ρ rest _ (by simp only [nWord]; omega)]
        show (inLiftsC inProgram outP ρ c ++ _).getD k [] = _
        rw [List.getD_append _ _ _ _ (by rw [length_inLiftsC]; exact hk)]
      · exact getD_inLiftsC_withReads ρ rest c hk

end Reads

end SymPlGH.Record.Direct
