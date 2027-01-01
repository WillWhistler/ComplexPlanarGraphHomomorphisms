module

public import SymPlGH.Even.Direct.StrandAgree
public import SymPlGH.Even.Direct.StrandCompatCuts

/-!
# Two readings agree along the strands off the cut pairs of the circles

Lemma 14.34 (a circle whose return position differs from its cut
has two orthogonal selections on one piece), Lemma 14.36 (the return condition of a circle).

The links off given pairs of caps (`strandStepsF`) are the links of the expression but the diagonal links of these
pairs, named by the turn slot of their first letter. Two readings compatible off the
pairs with the same occurrence values agree along these links (`agree_flowF`), as two compatible readings agree along
all links (`agree_flow`), and the agreement propagates along their paths (`agreeNode_eqvGenF`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation} {R : RecordDatum L}

/-- The pairs of slots on the diagonal of a read cap of `n` letters at the turn offset `tb`, off the pairs `free`. -/
def turnDiagPairsF (n : ℕ) (free : List ℕ) (tb : ℕ) : List (PosSrc × PosSrc) :=
  ((List.range n).filter fun i => decide (tb + i ∉ free)).map fun i => (.turn (tb + i), .turn (tb + (n + n - 1 - i)))

/-- A turn diagonal pair off the cuts is a turn diagonal pair. -/
theorem turnDiagPairsF_sub {n : ℕ} {free : List ℕ} {tb : ℕ} {p : PosSrc × PosSrc}
    (h : p ∈ turnDiagPairsF n free tb) : p ∈ turnDiagPairs n tb := by
  simp only [turnDiagPairsF, turnDiagPairs, List.mem_map, List.mem_filter, List.mem_range] at h ⊢
  obtain ⟨i, ⟨hi, -⟩, rfl⟩ := h
  exact ⟨i, hi, rfl⟩

section Links

variable (X : CompressedExpansion R.signature) (ws : WordProgram)
  (letterCup : ∀ a : Letter, OExpr R.signature [] [X.letterOf a, X.letterOf (dualLetter a)])
  (carries : Fin R.signature.coupons → Bool)
  (tabOrig : ℕ → ℕ × Bool → ℕ × Bool → List PosSrc)
  (tabSteps : ℕ → ℕ × Bool → ℕ × Bool → List (PosSrc × PosSrc)) (free : List ℕ)

/-- **The links of a compressed expression off the pairs `free`**: as `strandSteps`, without the diagonal links of the
pairs of the caps whose first slot is in `free`. -/
def strandStepsF : CExpr R.signature → ℕ → ℕ → List (PosSrc × PosSrc)
  | .occ _, _, _ => []
  | .read _, vb, _ => [(.var vb, .inp 0)]
  | .select ls, vb, _ => (List.range ls.length).map fun j => (.var (vb + j), .inp j)
  | .identity _, _, _ => []
  | .cup q, _, tb => turnDiagPairs (portWordAt ws q).length tb
  | .cap q, _, tb => if turnCoords X letterCup ws (.cap q) = [] then [] else
      (List.range ((portWordAt ws q).length + (portWordAt ws q).length)).map
        (fun i => (.turn (tb + i), .inp i)) ++ turnDiagPairsF (portWordAt ws q).length free tb
  | .table l s t, _, tb => (tabSteps l s t).map fun p => (PosSrc.shiftTurn tb p.1, PosSrc.shiftTurn tb p.2)
  | .comp f g, vb, tb => if occReadNode carries f g then [] else
      strandStepsF f vb tb ++ ((strandStepsF g (vb + nVars f) (tb + nTurns X ws letterCup f)).map (fun p =>
        (PosSrc.through (outOrigins X ws letterCup tabOrig f vb tb) p.1,
          PosSrc.through (outOrigins X ws letterCup tabOrig f vb tb) p.2))).filter
          fun p => p.1 ≠ .occOut ∧ p.2 ≠ .occOut
  | .tensor f g, vb, tb => strandStepsF f vb tb ++ (strandStepsF g (vb + nVars f) (tb + nTurns X ws letterCup f)).map
      fun p =>
      (PosSrc.shiftInp (inLen ws f) p.1, PosSrc.shiftInp (inLen ws f) p.2)

/-- **The links off the pairs are links.** -/
theorem mem_strandSteps_of_F : ∀ (c : CExpr R.signature) (vb tb : ℕ) (p : PosSrc × PosSrc),
    p ∈ strandStepsF X ws letterCup carries tabOrig tabSteps free c vb tb →
      p ∈ strandSteps X ws letterCup carries tabOrig tabSteps c vb tb
  | .occ _, _, _, _, h => h
  | .read _, _, _, _, h => h
  | .select _, _, _, _, h => h
  | .identity _, _, _, _, h => h
  | .cup _, _, _, _, h => h
  | .table _ _ _, _, _, _, h => h
  | .cap q, _, tb, p, h => by
      simp only [strandStepsF] at h
      simp only [strandSteps]
      split_ifs at h ⊢
      · exact h
      · rcases List.mem_append.mp h with h | h
        · exact List.mem_append_left _ h
        · exact List.mem_append_right _ (turnDiagPairsF_sub h)
  | .comp f g, vb, tb, p, h => by
      simp only [strandStepsF] at h
      simp only [strandSteps]
      split_ifs at h ⊢
      · exact h
      · rcases List.mem_append.mp h with h | h
        · exact List.mem_append_left _ (mem_strandSteps_of_F f vb tb p h)
        · refine List.mem_append_right _ ?_
          simp only [List.mem_filter, List.mem_map] at h ⊢
          obtain ⟨⟨q, hq, rfl⟩, hne⟩ := h
          exact ⟨⟨q, mem_strandSteps_of_F g _ _ q hq, rfl⟩, hne⟩
  | .tensor f g, vb, tb, p, h => by
      simp only [strandStepsF, List.mem_append, List.mem_map] at h
      simp only [strandSteps, List.mem_append, List.mem_map]
      rcases h with h | ⟨q, hq, rfl⟩
      · exact Or.inl (mem_strandSteps_of_F f vb tb p h)
      · exact Or.inr ⟨q, mem_strandSteps_of_F g _ _ q hq, rfl⟩

/-- **Off no pair the links are all links.** -/
theorem strandStepsF_nil : ∀ (c : CExpr R.signature) (vb tb : ℕ),
    strandStepsF X ws letterCup carries tabOrig tabSteps [] c vb tb =
      strandSteps X ws letterCup carries tabOrig tabSteps c vb tb
  | .occ _, _, _ => rfl
  | .read _, _, _ => rfl
  | .select _, _, _ => rfl
  | .identity _, _, _ => rfl
  | .cup _, _, _ => rfl
  | .table _ _ _, _, _ => rfl
  | .cap q, _, tb => by
      simp only [strandStepsF, strandSteps]
      split_ifs
      · rfl
      · congr 1
        simp [turnDiagPairsF, turnDiagPairs]
  | .comp f g, vb, tb => by
      simp only [strandStepsF, strandSteps]
      split_ifs
      · rfl
      · rw [strandStepsF_nil f, strandStepsF_nil g]
  | .tensor f g, vb, tb => by
      simp only [strandStepsF, strandSteps]
      rw [strandStepsF_nil f, strandStepsF_nil g]

/-- **Without turn slots the links off the pairs are all links.** -/
theorem strandStepsF_of_nTurns : ∀ (c : CExpr R.signature) (vb tb : ℕ), nTurns X ws letterCup c = 0 →
    strandStepsF X ws letterCup carries tabOrig tabSteps free c vb tb =
      strandSteps X ws letterCup carries tabOrig tabSteps c vb tb
  | .occ _, _, _, _ => rfl
  | .read _, _, _, _ => rfl
  | .select _, _, _, _ => rfl
  | .identity _, _, _, _ => rfl
  | .cup _, _, _, _ => rfl
  | .table _ _ _, _, _, _ => rfl
  | .cap q, _, _, h => by
      have h0 : turnCoords X letterCup ws (.cap q) = [] :=
        List.eq_nil_of_length_eq_zero (show (turnCoords X letterCup ws (.cap q)).length = 0 from h)
      simp only [strandStepsF, strandSteps, h0, ↓reduceIte]
  | .comp f g, vb, tb, h => by
      rw [nTurns_comp] at h
      simp only [strandStepsF, strandSteps]
      rw [strandStepsF_of_nTurns f vb tb (by omega), strandStepsF_of_nTurns g _ _ (by omega)]
  | .tensor f g, vb, tb, h => by
      rw [nTurns_tensor] at h
      simp only [strandStepsF, strandSteps]
      rw [strandStepsF_of_nTurns f vb tb (by omega), strandStepsF_of_nTurns g _ _ (by omega)]

end Links

section Agree

variable {d : ℕ} (code : R.Perms ↪ Fin d) (laws : R.Laws) (X : CompressedExpansion R.signature) (ws : WordProgram)
  (letterCup : ∀ a : Letter, OExpr R.signature [] [X.letterOf a, X.letterOf (dualLetter a)])
  (couponOut : Fin R.signature.coupons → R.Perms → SelWord R → SelWord R)
  (carries : Fin R.signature.coupons → Bool) (isStrip : ℕ → Bool)
  (tabOrig : ℕ → ℕ × Bool → ℕ × Bool → List PosSrc)
  (tabSteps : ℕ → ℕ × Bool → ℕ × Bool → List (PosSrc × PosSrc)) (free : List ℕ) (occVal : ℕ → Fin d)

variable {code laws X ws letterCup couponOut carries isStrip tabOrig tabSteps free occVal}

end Agree

/-! ## The strand graph off the pairs -/

section Graph

variable (X : CompressedExpansion R.signature) (ws : WordProgram)
  (letterCup : ∀ a : Letter, OExpr R.signature [] [X.letterOf a, X.letterOf (dualLetter a)])
  (carries : Fin R.signature.coupons → Bool)
  (tabOrig : ℕ → ℕ × Bool → ℕ × Bool → List PosSrc)
  (tabSteps : ℕ → ℕ × Bool → ℕ × Bool → List (PosSrc × PosSrc)) (free : List ℕ)

/-- **The links of the strand graph off the pairs `free`** of an expression at offsets `0`: the links of the expression
off the pairs between origins, and every output letter with its origin. -/
def StrandLinkF (c : CExpr R.signature) : PosSrc ⊕ ℕ → PosSrc ⊕ ℕ → Prop
  | .inl a, .inl b => (a, b) ∈ strandStepsF X ws letterCup carries tabOrig tabSteps free c 0 0
  | .inr k, .inl o => k < (outLettersC X ws c).length ∧ o ≠ .occOut ∧
      (outOrigins X ws letterCup tabOrig c 0 0).getD k .occOut = o
  | _, _ => False

/-- **Off no pair the strand graph is the strand graph.** -/
theorem strandLinkF_nil (c : CExpr R.signature) :
    StrandLinkF X ws letterCup carries tabOrig tabSteps [] c =
      StrandLink X ws letterCup carries tabOrig tabSteps c := by
  funext a b
  rcases a with a | k <;> rcases b with b | m <;> simp only [StrandLinkF, StrandLink, strandStepsF_nil]

end Graph

end SymPlGH.Record.Direct
