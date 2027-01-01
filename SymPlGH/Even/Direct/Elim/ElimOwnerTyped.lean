module

public import SymPlGH.Even.Direct.Elim.ElimOwnerTurns

/-!
# The typed owners

Lemmas 14.34 and 14.37, at the typed datum (Lemma 14.37: every key so generated is typed by the propagation rules).

The node of an owner is its compiled recipe followed by the read layers of its strand starts. The read layers come
after the recipe: its word nodes, its variables and its occurrences are the first ones of the node, read at the same
right lift (`getD_slotLiftsC_withReads`, `leafAt_recipe_of_withReads`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Record.EvenProg
open PlanarCounting.Statement (ExactFieldPresentation)

section Reads

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  (T : LiftedLetters RT R₀.letters H) (X : CompressedExpansion R₀.signature) (ws : WordProgram)
  (wp : CExpr R₀.signature → List ℕ) (letter : ℕ × Bool → Fin R₀.letters) (endOf : ℕ → Bool) (e0 : ℕ)
  (addr : ℕ → ℕ) (row : List (ℕ × Bool))

/-- **The word nodes of a node before its read layers keep their slot lifts.** -/
theorem getD_slotLiftsC_withReads (ρ : H) : ∀ (pieces : List (StrandStart × (ℕ × ℕ × ℕ))) (c : CExpr R₀.signature)
    {k : ℕ}, k < nWord c →
      (slotLiftsC T X ws wp (outPC T X ws) ρ (withReads letter endOf e0 addr row pieces c)).getD k [] =
        (slotLiftsC T X ws wp (outPC T X ws) ρ c).getD k []
  | [], _, _, _ => rfl
  | st :: rest, c, k, hk => by
      have e : withReads letter endOf e0 addr row (st :: rest) c = withReads letter endOf e0 addr row rest
          (if readPort endOf st ∈ row then
            .comp c (readLayer e0 addr (readPort endOf st) (readPieceOf letter endOf st) row) else c) := rfl
      rw [e]
      split_ifs with hin
      · rw [getD_slotLiftsC_withReads ρ rest _ (by simp only [nWord]; omega)]
        show (slotLiftsC T X ws wp (outPC T X ws) ρ c ++ _).getD k [] = _
        rw [List.getD_append _ _ _ _ (by rw [length_slotLiftsC]; exact hk)]
      · exact getD_slotLiftsC_withReads ρ rest c hk

omit [Group H] in
/-- The variables of a node before its read layers are the variables of its expression. -/
theorem varKinds_withReads_prefix : ∀ (pieces : List (StrandStart × (ℕ × ℕ × ℕ))) (c : CExpr R₀.signature),
    ∃ t, CExpr.varKinds (withReads letter endOf e0 addr row pieces c) = CExpr.varKinds c ++ t
  | [], c => ⟨[], by simp [withReads]⟩
  | st :: rest, c => by
      have e : withReads letter endOf e0 addr row (st :: rest) c = withReads letter endOf e0 addr row rest
          (if readPort endOf st ∈ row then
            .comp c (readLayer e0 addr (readPort endOf st) (readPieceOf letter endOf st) row) else c) := rfl
      rw [e]
      split_ifs with hin
      · obtain ⟨t, ht⟩ := varKinds_withReads_prefix rest
          (.comp c (readLayer e0 addr (readPort endOf st) (readPieceOf letter endOf st) row))
        exact ⟨CExpr.varKinds (readLayer e0 addr (readPort endOf st) (readPieceOf letter endOf st) row :
          CExpr R₀.signature) ++ t, by rw [ht]; simp [CExpr.varKinds]⟩
      · exact varKinds_withReads_prefix rest c

/-- The occurrences of a node before its read layers keep their right lifts. -/
theorem occLifts_withReads_prefix (ρ : H) : ∀ (pieces : List (StrandStart × (ℕ × ℕ × ℕ))) (c : CExpr R₀.signature),
    ∃ t, CExpr.occLifts (outPC T X ws) ρ (withReads letter endOf e0 addr row pieces c) =
      CExpr.occLifts (outPC T X ws) ρ c ++ t
  | [], c => ⟨[], by simp [withReads]⟩
  | st :: rest, c => by
      have e : withReads letter endOf e0 addr row (st :: rest) c = withReads letter endOf e0 addr row rest
          (if readPort endOf st ∈ row then
            .comp c (readLayer e0 addr (readPort endOf st) (readPieceOf letter endOf st) row) else c) := rfl
      rw [e]
      split_ifs with hin
      · obtain ⟨t, ht⟩ := occLifts_withReads_prefix ρ rest
          (.comp c (readLayer e0 addr (readPort endOf st) (readPieceOf letter endOf st) row))
        exact ⟨CExpr.occLifts (outPC T X ws) ρ (readLayer e0 addr (readPort endOf st) (readPieceOf letter endOf st)
          row : CExpr R₀.signature) ++ t, by rw [ht]; simp [CExpr.occLifts]⟩
      · exact occLifts_withReads_prefix ρ rest c

/-- **The leaves of a node read at the twists of their occurrences are those of its expression before its reads.** -/
theorem leafAt_recipe_of_withReads (pieces : List (StrandStart × (ℕ × ℕ × ℕ))) (c : CExpr R₀.signature) (ρ : H)
    (leaf : ℕ → H) (h : LeafAt T X ws (withReads letter endOf e0 addr row pieces c) ρ leaf) :
    ∀ j < (CExpr.varKinds c).length, leaf (0 + j) = varTwist T ((CExpr.occLifts (outPC T X ws) ρ c).getD j none) := by
  intro j hj
  obtain ⟨t, ht⟩ := varKinds_withReads_prefix letter endOf e0 addr row pieces c
  obtain ⟨t', ht'⟩ := occLifts_withReads_prefix T X ws letter endOf e0 addr row ρ pieces c
  have h' := h j (by rw [ht, List.length_append]; omega)
  rw [ht', List.getD_append _ _ _ _ (by rw [CExpr.length_occLifts]; exact hj)] at h'
  rw [Nat.zero_add]
  exact h'

end Reads

/-! ## The atoms of a recipe -/

section Atoms

local notation "Recipe" => SymPlGH.Record.Direct.Expr

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  (T : LiftedLetters RT R₀.letters H) (X : CompressedExpansion R₀.signature) (ws : WordProgram)
  (NT : NodeTables R₀.signature) (ra : ℕ → ℕ) (cutsAt : ℕ → List (ℕ × ℕ × ℕ × ℕ))

/-- **The first variable of the atom of an address of a recipe**: the variables of a composite or a tensor product are
those of its first arm, then those of its second. -/
def atomVar : Recipe → ℕ → ℕ
  | .comp f g, w => if w ∈ f.addresses then atomVar f w else nVars (recipeC NT ws ra cutsAt f) + atomVar g w
  | .tensor f g, w => if w ∈ f.addresses then atomVar f w else nVars (recipeC NT ws ra cutsAt f) + atomVar g w
  | _, _ => 0

/-- **The first word node of the atom of an address of a recipe**: the word nodes of a composite or a tensor product
are those of its first arm, then those of its second. -/
def atomWord : Recipe → ℕ → ℕ
  | .comp f g, w => if w ∈ f.addresses then atomWord f w else nWord (recipeC NT ws ra cutsAt f) + atomWord g w
  | .tensor f g, w => if w ∈ f.addresses then atomWord f w else nWord (recipeC NT ws ra cutsAt f) + atomWord g w
  | _, _ => 0

variable {T X ws NT ra cutsAt}

/-- **The variables of a coupon of a recipe are read in its coupon at the right lift of the coupon**, from the first
variable of the coupon on. -/
theorem varLifts_coupon_atom : ∀ (r : Recipe), r.addresses.Nodup → ∀ c ∈ recipeTriples r, ∀ (ρ : H) (j : ℕ),
    j < nVars (couponExpr NT ws c.1 (ra c.2.1) (ra c.2.2)) →
      (varLifts T X ws (recipeC NT ws ra cutsAt r) ρ)[atomVar ws NT ra cutsAt r c.2.2 + j]? =
        (varLifts T X ws (couponExpr NT ws c.1 (ra c.2.1) (ra c.2.2)) (atomLift T X ws NT ra cutsAt r ρ c.2.2))[j]?
  | .coupon l s t, _, c, hc, ρ, j, _ => by
      simp only [recipeTriples, List.mem_singleton] at hc
      subst hc
      simp [atomVar, atomLift, recipeC, translateRecipeCut]
  | .identity _, _, c, hc, _, _, _ => by simp [recipeTriples] at hc
  | .cup _, _, c, hc, _, _, _ => by simp [recipeTriples] at hc
  | .cap _, _, c, hc, _, _, _ => by simp [recipeTriples] at hc
  | .comp f g, hnd, c, hc, ρ, j, hj => by
      have hrc : recipeC NT ws ra cutsAt (.comp f g) = .comp (recipeC NT ws ra cutsAt f) (recipeC NT ws ra cutsAt g) :=
        rfl
      rcases List.mem_append.mp hc with h | h
      · have hf := (recipeTriples_addresses f c h).2
        have ih := varLifts_coupon_atom f (List.nodup_append.mp hnd).1 c h ρ j hj
        have hlt : atomVar ws NT ra cutsAt f c.2.2 + j < (varLifts T X ws (recipeC NT ws ra cutsAt f) ρ).length := by
          have hs : ((varLifts T X ws (couponExpr NT ws c.1 (ra c.2.1) (ra c.2.2))
              (atomLift T X ws NT ra cutsAt f ρ c.2.2))[j]?).isSome := by
            simpa [length_varLifts, length_liftVarKinds, nVars] using hj
          rw [← ih] at hs
          simpa using hs
        simp only [atomVar, atomLift, hf, ↓reduceIte, hrc, varLifts_comp]
        rw [List.getElem?_append_left hlt, ih]
      · have hg := (recipeTriples_addresses g c h).2
        have hnf : c.2.2 ∉ f.addresses := fun h' => List.disjoint_of_nodup_append hnd h' hg
        have ih := varLifts_coupon_atom g (List.nodup_append.mp hnd).2.1 c h ρ j hj
        simp only [atomVar, atomLift, hnf, ↓reduceIte, hrc, varLifts_comp]
        rw [List.getElem?_append_right (by rw [length_varLifts, length_liftVarKinds]; simp [nVars]; omega)]
        rw [show nVars (recipeC NT ws ra cutsAt f) + atomVar ws NT ra cutsAt g c.2.2 + j -
          (varLifts T X ws (recipeC NT ws ra cutsAt f) ρ).length = atomVar ws NT ra cutsAt g c.2.2 + j by
          rw [length_varLifts, length_liftVarKinds]; simp [nVars]; omega]
        exact ih
  | .tensor f g, hnd, c, hc, ρ, j, hj => by
      have hrc : recipeC NT ws ra cutsAt (.tensor f g) =
          .tensor (recipeC NT ws ra cutsAt f) (recipeC NT ws ra cutsAt g) := rfl
      rcases List.mem_append.mp hc with h | h
      · have hf := (recipeTriples_addresses f c h).2
        have ih := varLifts_coupon_atom f (List.nodup_append.mp hnd).1 c h
          (leftLift T.σ (outLettersC X ws (recipeC NT ws ra cutsAt g)) ρ) j hj
        have hlt : atomVar ws NT ra cutsAt f c.2.2 + j < (varLifts T X ws (recipeC NT ws ra cutsAt f)
            (leftLift T.σ (outLettersC X ws (recipeC NT ws ra cutsAt g)) ρ)).length := by
          have hs : ((varLifts T X ws (couponExpr NT ws c.1 (ra c.2.1) (ra c.2.2))
              (atomLift T X ws NT ra cutsAt f (leftLift T.σ (outLettersC X ws (recipeC NT ws ra cutsAt g)) ρ)
                c.2.2))[j]?).isSome := by
            simpa [length_varLifts, length_liftVarKinds, nVars] using hj
          rw [← ih] at hs
          simpa using hs
        simp only [atomVar, atomLift, hf, ↓reduceIte, hrc, varLifts_tensor]
        rw [List.getElem?_append_left hlt, ih]
      · have hg := (recipeTriples_addresses g c h).2
        have hnf : c.2.2 ∉ f.addresses := fun h' => List.disjoint_of_nodup_append hnd h' hg
        have ih := varLifts_coupon_atom g (List.nodup_append.mp hnd).2.1 c h ρ j hj
        simp only [atomVar, atomLift, hnf, ↓reduceIte, hrc, varLifts_tensor]
        rw [List.getElem?_append_right (by rw [length_varLifts, length_liftVarKinds]; simp [nVars]; omega)]
        rw [show nVars (recipeC NT ws ra cutsAt f) + atomVar ws NT ra cutsAt g c.2.2 + j -
          (varLifts T X ws (recipeC NT ws ra cutsAt f)
            (leftLift T.σ (outLettersC X ws (recipeC NT ws ra cutsAt g)) ρ)).length =
            atomVar ws NT ra cutsAt g c.2.2 + j by
          rw [length_varLifts, length_liftVarKinds]; simp [nVars]; omega]
        exact ih

end Atoms

/-! ## The readers of the outputs of the occurrences -/

section Readers

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  (T : LiftedLetters RT R₀.letters H) (X : CompressedExpansion R₀.signature) (ws : WordProgram)

/-- **The reader of the letter `g` of the output of a decoder of empty input, but its leg,** reads it at the left lift
of the rest of the output: the variable `1 + g`, after the variable of the occurrence. -/
theorem varLifts_decoderExpr_output (k : Fin R₀.signature.coupons) (hin : R₀.signature.input k = []) (r : ℕ)
    (hleg : R₀.signature.output k = (R₀.signature.output k).dropLast ++ (portWordAt ws (r, false)).map X.letterOf)
    (ρ : H) (g : ℕ) (hg : g < (R₀.signature.output k).dropLast.length) (hg' : g < (R₀.signature.output k).length) :
    (varLifts T X ws (decoderExpr k r) ρ)[1 + g]? =
      some (some (R₀.signature.output k)[g], leftLift T.σ ((R₀.signature.output k).drop g) ρ) := by
  have h0 : varLifts T X ws (.select (R₀.signature.input k)) ρ = [] := by
    rw [hin]
    simp [varLifts, CExpr.liftOffsets, selectOffsets]
  have hid : varLifts T X ws (.identity (r, false) : CExpr R₀.signature) ρ = [] := rfl
  unfold decoderExpr
  rw [varLifts_comp, varLifts_comp, h0, List.nil_append, varLifts_tensor, hid, List.append_nil]
  have h1 : varLifts T X ws (.occ k) ρ = [(none, 1 * ρ)] := rfl
  rw [h1, List.singleton_append, Nat.add_comm, List.getElem?_cons_succ,
    getElem?_varLifts_select T X ws _ _ g hg]
  have hd : (R₀.signature.output k).dropLast.drop g ++ outLettersC X ws (.identity (r, false) : CExpr R₀.signature) =
      (R₀.signature.output k).drop g := by
    conv_rhs => rw [hleg]
    rw [List.drop_append_of_le_length hg.le]
    rfl
  rw [← leftLift_append, hd, List.getElem_dropLast]

/-- **The reader of a cut of a cap reads the letter of the cut at the left lift of the letter and the rest of the
word half**: the variable of the cut is its place among the cuts. -/
theorem varLifts_cutCap (letter : ℕ × Bool → Fin R₀.letters) (A : ℕ) (ρ : H) :
    ∀ (ts : List (ℕ × ℕ × ℕ)) (i : ℕ) (hi : i < ts.length),
      (varLifts T X ws (cutCap letter A ts : CExpr R₀.signature) ρ)[i]? =
        some (some (letter (ts[i].2.1, false)),
          leftLift T.σ (letter (ts[i].2.1, false) :: (portWordAt ws (ts[i].2.2, false)).map X.letterOf) ρ)
  | [], _, hi => absurd hi (by simp)
  | t :: ts, i, hi => by
      have hl : varLifts T X ws (cutLayer (S := R₀.signature) (letter (t.2.1, false)) A t) ρ =
          [(some (letter (t.2.1, false)),
            leftLift T.σ (letter (t.2.1, false) :: (portWordAt ws (t.2.2, false)).map X.letterOf) ρ)] := by
        unfold cutLayer
        rw [varLifts_tensor, varLifts_readPiece]
        rfl
      show (varLifts T X ws (.comp (cutLayer (letter (t.2.1, false)) A t) (cutCap letter A ts)) ρ)[i]? = _
      rw [varLifts_comp, hl]
      cases i with
      | zero => rfl
      | succ i =>
          rw [List.singleton_append, List.getElem?_cons_succ]
          exact varLifts_cutCap letter A ρ ts i (by simpa using hi)

end Readers

end SymPlGH.Record.Direct
