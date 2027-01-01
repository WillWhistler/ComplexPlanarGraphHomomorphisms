module

public import SymPlGH.Even.Direct.Route.RouteNormP
public import SymPlGH.Even.Direct.Cut.CutWordNodes
public import SymPlGH.Even.Direct.Replay.ReplayOracleStrip
public import SymPlGH.Even.Direct.MidSegKeys
public import SymPlGH.Even.Direct.Route.RouteLiveData
public import SymPlGH.Even.Direct.CompactOracle

/-!
# The word nodes of each kind and the split of compact values

Lemmas 14.23 and 14.37 (the split at the letter midpoint of the read cups, the strips read as two
halves). A word node of kind `1` is a read cup, of kind `2` a read cap, of kind `3` a strip table other than the
transports (`cup_of_wordKinds`, `cap_of_wordKinds`, `strip_of_wordKinds`). A term is along one path when it is so with
its nodes shifted (`pathTerm_of_shiftRefs`). At a key without rails the merged value is the compact value placed after
the program (`mergedOracle_railFree_compact`), and a palindrome of a compact value over the standalone nodes is one over
the program with the standalone nodes after it (`cupNorm_compact_letterValue`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

section Kinds

variable {L : ExactFieldPresentation} {R₀ : RecordDatum L} (stripL : ℕ → Bool) (trLabel : ℕ)

/-- **The word node at an offset of an expression with the node at offset `0` of a word node**, through the offsets of
the parts. -/
theorem wordNodeAt_of_kind {k : ℕ} (hk : k ≠ 0) (J : CExpr R₀.signature → Prop)
    (hbase : ∀ c : CExpr R₀.signature, (wordKinds stripL trLabel c).getD 0 0 = k → (∀ a b, c ≠ .comp a b) →
      (∀ a b, c ≠ .tensor a b) → J c) :
    ∀ (c : CExpr R₀.signature) (off : ℕ), (wordKinds stripL trLabel c).getD off 0 = k →
      ∃ J₀, CutGraph.WordNodeAt c off J₀ ∧ J J₀
  | .table l s t, off, h => by
      cases off with
      | zero => exact ⟨_, ⟨rfl, rfl⟩, hbase _ h (fun _ _ e => by cases e) fun _ _ e => by cases e⟩
      | succ n => exact absurd (by simpa [wordKinds] using h.symm) hk
  | .identity q, off, h => by
      cases off with
      | zero => exact ⟨_, ⟨rfl, rfl⟩, hbase _ h (fun _ _ e => by cases e) fun _ _ e => by cases e⟩
      | succ n => exact absurd (by simpa [wordKinds] using h.symm) hk
  | .cup q, off, h => by
      cases off with
      | zero => exact ⟨_, ⟨rfl, rfl⟩, hbase _ h (fun _ _ e => by cases e) fun _ _ e => by cases e⟩
      | succ n => exact absurd (by simpa [wordKinds] using h.symm) hk
  | .cap q, off, h => by
      cases off with
      | zero => exact ⟨_, ⟨rfl, rfl⟩, hbase _ h (fun _ _ e => by cases e) fun _ _ e => by cases e⟩
      | succ n => exact absurd (by simpa [wordKinds] using h.symm) hk
  | .occ _, _, h => absurd (by simpa [wordKinds] using h.symm) hk
  | .read _, _, h => absurd (by simpa [wordKinds] using h.symm) hk
  | .select _, _, h => absurd (by simpa [wordKinds] using h.symm) hk
  | .comp a b, off, h => by
      by_cases ho : off < nWord a
      · have e : (wordKinds stripL trLabel (CExpr.comp a b)).getD off 0 = (wordKinds stripL trLabel a).getD off 0 :=
          List.getD_append _ _ _ _ (by rw [length_wordKinds]; exact ho)
        rw [e] at h
        obtain ⟨J₀, hJ, hJJ⟩ := wordNodeAt_of_kind hk J hbase a off h
        exact ⟨J₀, Or.inl hJ, hJJ⟩
      · have e : (wordKinds stripL trLabel (CExpr.comp a b)).getD off 0 =
            (wordKinds stripL trLabel b).getD (off - nWord a) 0 := by
          show (wordKinds stripL trLabel a ++ wordKinds stripL trLabel b).getD off 0 = _
          rw [List.getD_append_right _ _ _ _ (by rw [length_wordKinds]; omega), length_wordKinds]
        rw [e] at h
        obtain ⟨J₀, hJ, hJJ⟩ := wordNodeAt_of_kind hk J hbase b (off - nWord a) h
        have hle : wordCount a ≤ off := by rw [← nWord_eq_wordCount]; omega
        rw [nWord_eq_wordCount] at hJ
        exact ⟨J₀, Or.inr ⟨hle, hJ⟩, hJJ⟩
  | .tensor a b, off, h => by
      by_cases ho : off < nWord a
      · have e : (wordKinds stripL trLabel (CExpr.tensor a b)).getD off 0 =
            (wordKinds stripL trLabel a).getD off 0 :=
          List.getD_append _ _ _ _ (by rw [length_wordKinds]; exact ho)
        rw [e] at h
        obtain ⟨J₀, hJ, hJJ⟩ := wordNodeAt_of_kind hk J hbase a off h
        exact ⟨J₀, Or.inl hJ, hJJ⟩
      · have e : (wordKinds stripL trLabel (CExpr.tensor a b)).getD off 0 =
            (wordKinds stripL trLabel b).getD (off - nWord a) 0 := by
          show (wordKinds stripL trLabel a ++ wordKinds stripL trLabel b).getD off 0 = _
          rw [List.getD_append_right _ _ _ _ (by rw [length_wordKinds]; omega), length_wordKinds]
        rw [e] at h
        obtain ⟨J₀, hJ, hJJ⟩ := wordNodeAt_of_kind hk J hbase b (off - nWord a) h
        have hle : wordCount a ≤ off := by rw [← nWord_eq_wordCount]; omega
        rw [nWord_eq_wordCount] at hJ
        exact ⟨J₀, Or.inr ⟨hle, hJ⟩, hJJ⟩

/-- **A word node of kind `1` is a read cup.** -/
theorem cup_of_wordKinds (c : CExpr R₀.signature) (off : ℕ) (h : (wordKinds stripL trLabel c).getD off 0 = 1) :
    ∃ q, CutGraph.WordNodeAt c off (.cup q) := by
  obtain ⟨J₀, hJ, q, rfl⟩ := wordNodeAt_of_kind stripL trLabel (k := 1) one_ne_zero (fun J => ∃ q, J = .cup q)
    (fun c hc hc1 hc2 => by
      cases c with
      | cup q => exact ⟨q, rfl⟩
      | table l _ _ => by_cases hl : (stripL l && l != trLabel) = true <;> simp [wordKinds, hl] at hc
      | comp a b => exact absurd rfl (hc1 a b)
      | tensor a b => exact absurd rfl (hc2 a b)
      | _ => simp [wordKinds] at hc) c off h
  exact ⟨q, hJ⟩

/-- **A word node of kind `2` is a read cap.** -/
theorem cap_of_wordKinds (c : CExpr R₀.signature) (off : ℕ) (h : (wordKinds stripL trLabel c).getD off 0 = 2) :
    ∃ q, CutGraph.WordNodeAt c off (.cap q) := by
  obtain ⟨J₀, hJ, q, rfl⟩ := wordNodeAt_of_kind stripL trLabel (k := 2) two_ne_zero (fun J => ∃ q, J = .cap q)
    (fun c hc hc1 hc2 => by
      cases c with
      | cap q => exact ⟨q, rfl⟩
      | table l _ _ => by_cases hl : (stripL l && l != trLabel) = true <;> simp [wordKinds, hl] at hc
      | comp a b => exact absurd rfl (hc1 a b)
      | tensor a b => exact absurd rfl (hc2 a b)
      | _ => simp [wordKinds] at hc) c off h
  exact ⟨q, hJ⟩

/-- **A word node of kind `3` is a strip table other than the transports.** -/
theorem strip_of_wordKinds (c : CExpr R₀.signature) (off : ℕ) (h : (wordKinds stripL trLabel c).getD off 0 = 3) :
    ∃ l s t, CutGraph.WordNodeAt c off (.table l s t) ∧ stripL l = true ∧ l ≠ trLabel := by
  obtain ⟨J₀, hJ, l, s, t, rfl, hl⟩ := wordNodeAt_of_kind stripL trLabel (k := 3) (by norm_num)
    (fun J => ∃ l s t, J = .table l s t ∧ (stripL l && l != trLabel) = true)
    (fun c hc hc1 hc2 => by
      cases c with
      | table l s t =>
          by_cases hl : (stripL l && l != trLabel) = true
          · exact ⟨l, s, t, rfl, hl⟩
          · simp [wordKinds, hl] at hc
      | comp a b => exact absurd rfl (hc1 a b)
      | tensor a b => exact absurd rfl (hc2 a b)
      | _ => simp [wordKinds] at hc) c off h
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hl
  exact ⟨l, s, t, hJ, hl.1, hl.2⟩

end Kinds

section Terms

variable {L : ExactFieldPresentation} {R₀ : RecordDatum L} {G : Type}

/-- **A term with its nodes shifted is along one path only when the term is.** -/
theorem pathTerm_of_shiftRefs (n : ℕ) : ∀ σ : DecoSel R₀ G, PathTerm (σ.shiftRefs n) → PathTerm σ
  | .lit _, h => h
  | .ref _ _ _, _ => trivial
  | .cat a b, h => ⟨pathTerm_of_shiftRefs n a h.1, pathTerm_of_shiftRefs n b h.2⟩
  | .dupRef _ _ _ _, h => h.elim

variable [Group G]

/-- **At a key without rails the merged value is the compact value placed after the program.** -/
theorem mergedOracle_railFree_compact (S : SharedPositions R₀) (P₀ : DecoProgram) (dv : ℕ → G)
    (rail : Letter → Bool) (origins : ℕ → List (KeyPiece R₀)) (off : ℕ)
    (hrf : (origins off).any (pieceHasRail (compactProg S P₀) rail) = false) :
    mergedOracle (compactProg S P₀) dv rail (compactTurns S P₀.length) origins off =
      (((S.turns.lookup off).getD (.lit [])).shiftRefs P₀.length).map dv := by
  unfold mergedOracle mergeKey
  rw [hrf, lookup_compactTurns]
  cases S.turns.lookup off <;> rfl

/-- **A palindrome of a compact value over the standalone nodes is one over the program with the standalone nodes
after it** (Lemmas 14.34 and 14.37). -/
theorem cupNorm_compact_letterValue (S : SharedPositions R₀) (P₀ : DecoProgram) (dv : ℕ → G) (τ : DecoSel R₀ ℕ)
    (h : (expandM S.extra ((cupNorm S.extra.len τ).map dv)).map (letterValue dv) =
      (expandM S.extra (τ.map dv)).map (letterValue dv)) :
    (expandM (compactProg S P₀) (cupNorm (compactProg S P₀).len ((τ.shiftRefs P₀.length).map dv))).map
        (letterValue dv) =
      (expandM (compactProg S P₀) ((τ.shiftRefs P₀.length).map dv)).map (letterValue dv) := by
  rw [cupNorm_map, cupNorm_shiftRefs P₀.length (len_compactProg S P₀) τ, DecoSel.map_shiftRefs, DecoSel.map_shiftRefs]
  unfold compactProg
  rw [expandM_append_shiftRefs, expandM_append_shiftRefs]
  exact h

end Terms

end SymPlGH.Record.Direct
