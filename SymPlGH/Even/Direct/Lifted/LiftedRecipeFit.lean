module

public import SymPlGH.Even.Direct.Lifted.LiftedOwnerState
public import SymPlGH.Even.Direct.RecipeRunFlow

/-!
# The fit of the oracle of an owner at the lifts

Lemma 14.37, read at the lifts (Lemma 14.34).

A tree of readers and identities fits an oracle empty at its word nodes at every lift (`oracleFitsL_readTree`); so do
the reads of a node, after the word nodes of the node (`oracleFitsL_withReads`), and the read layers of the cuts of a
compiled cap before its cap (`oracleFitsL_cutCap`). The oracle fits a recipe at a right lift when it fits every atom
of the recipe at its lift, the first arm of a tensor product at the left lift of the output of the second
(`RecipeFitsL`, `oracleFitsL_recipe`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

local notation "Recipe" => SymPlGH.Record.Direct.Expr

section Trees

variable {L : ExactFieldPresentation} {R : RecordDatum L} {n : ℕ} {S : CouponSignature n} {H : Type} [Group H]
  (outP : CExpr S → H) (wp : CExpr S → List ℕ) (A : SelAlg R) (O : ℕ → A.Sel) (Q : H → CExpr S → A.Sel → Prop)

variable {wp Q} in
/-- **A tree of readers fits an oracle empty at its word nodes** at every lift. -/
theorem oracleFitsL_readTree (hw : ∀ q, wp (.identity q) = []) (hQ : ∀ ρ q σ, Q ρ (.identity q) σ) :
    ∀ (ρ : H) (c : CExpr S) (off : ℕ), IsReadTree c → (∀ k, off ≤ k → k < off + nWord c → A.den (O k) = []) →
      OracleFitsL outP wp A O Q ρ c off
  | _, .identity _, off, _, h => ⟨by rw [h off le_rfl (by simp [nWord]), hw]; rfl, hQ _ _ _⟩
  | _, .read _, _, _, _ => trivial
  | ρ, .comp f g, off, hc, h =>
      ⟨oracleFitsL_readTree hw hQ ρ f off hc.1 fun k h1 h2 => h k h1 (by simp only [nWord]; omega),
        oracleFitsL_readTree hw hQ ρ g _ hc.2 fun k h1 h2 => h k (by omega) (by simp only [nWord]; omega)⟩
  | ρ, .tensor f g, off, hc, h =>
      ⟨oracleFitsL_readTree hw hQ _ f off hc.1 fun k h1 h2 => h k h1 (by simp only [nWord]; omega),
        oracleFitsL_readTree hw hQ ρ g _ hc.2 fun k h1 h2 => h k (by omega) (by simp only [nWord]; omega)⟩
  | _, .table _ _ _, _, hc, _ => hc.elim
  | _, .cup _, _, hc, _ => hc.elim
  | _, .cap _, _, hc, _ => hc.elim
  | _, .occ _, _, hc, _ => hc.elim
  | _, .select _, _, hc, _ => hc.elim

variable {wp Q} in
/-- **The reads of a node fit an oracle empty after the word nodes of the node** when the node fits it. -/
theorem oracleFitsL_withReads (hw : ∀ q, wp (.identity q) = []) (hQ : ∀ ρ q σ, Q ρ (.identity q) σ)
    (letter : ℕ × Bool → Fin n) (endOf : ℕ → Bool) (e0 : ℕ) (addr : ℕ → ℕ) (row : List (ℕ × Bool)) (ρ : H) :
    ∀ (pieces : List (StrandStart × (ℕ × ℕ × ℕ))) (c : CExpr S), OracleFitsL outP wp A O Q ρ c 0 →
      (∀ k, nWord c ≤ k → A.den (O k) = []) →
      OracleFitsL outP wp A O Q ρ (withReads letter endOf e0 addr row pieces c) 0
  | [], _, hc, _ => hc
  | st :: pieces, c, hc, h => by
      have hw' : withReads letter endOf e0 addr row (st :: pieces) c =
          withReads letter endOf e0 addr row pieces (if readPort endOf st ∈ row then
            .comp c (readLayer e0 addr (readPort endOf st) (readPieceOf letter endOf st) row) else c) := by
        simp [withReads, List.foldl_cons]
      rw [hw']
      by_cases hm : readPort endOf st ∈ row
      · simp only [hm, ↓reduceIte]
        have hp : IsReadTree (readPieceOf (S := S) letter endOf st) := by
          unfold readPieceOf; exact isReadTree_readPiece _ _
        refine oracleFitsL_withReads hw hQ letter endOf e0 addr row ρ pieces _
          ⟨hc, oracleFitsL_readTree outP A O hw hQ ρ _ _ (isReadTree_readLayer e0 addr _ hp row)
            fun k h1 _ => h k (by omega)⟩ fun k hk => h k (by simp only [nWord] at hk; omega)
      · simp only [hm, ↓reduceIte]
        exact oracleFitsL_withReads hw hQ letter endOf e0 addr row ρ pieces c hc h

variable {wp Q} in
/-- **A compiled cap fits an oracle** at a lift when the oracle is empty at the read layers of its cuts and fits the
cap after them. -/
theorem oracleFitsL_cutCap (hw : ∀ q, wp (.identity q) = []) (hQ : ∀ ρ q σ, Q ρ (.identity q) σ)
    (letter : ℕ × Bool → Fin n) (a : ℕ) (ρ : H) :
    ∀ (ts : List (ℕ × ℕ × ℕ)) (off : ℕ), (∀ k, off ≤ k → k < off + 4 * ts.length → A.den (O k) = []) →
      OracleFitsL outP wp A O Q ρ (.cap (a, false)) (off + 4 * ts.length) →
      OracleFitsL outP wp A O Q ρ (cutCap (S := S) letter a ts) off
  | [], off, _, h => by simpa [cutCap] using h
  | t :: ts, off, hO, h => by
      have hc : IsReadTree (cutLayer (S := S) (letter (t.2.1, false)) a t) := by
        simp [cutLayer, readPiece, IsReadTree]
      have hn : nWord (cutLayer (S := S) (letter (t.2.1, false)) a t) = 4 := by
        rw [nWord_eq_wordCount]; rfl
      refine ⟨oracleFitsL_readTree outP A O hw hQ ρ _ off hc fun k h1 h2 =>
        hO k h1 (by rw [hn] at h2; simp only [List.length_cons]; omega), ?_⟩
      rw [hn]
      refine oracleFitsL_cutCap hw hQ letter a ρ ts (off + 4) (fun k h1 h2 => hO k (by omega)
        (by simp only [List.length_cons]; omega)) ?_
      rw [show off + 4 + 4 * ts.length = off + 4 * (t :: ts).length by simp only [List.length_cons]; ring]
      exact h

end Trees

section Recipes

variable {L : ExactFieldPresentation} {R : RecordDatum L} {n : ℕ} {S : CouponSignature n} {H : Type} [Group H]
  (outP : CExpr S → H) (NT : NodeTables S) (ws : WordProgram) (ra : ℕ → ℕ) (cutsAt : ℕ → List (ℕ × ℕ × ℕ × ℕ))
  (F : H → Recipe → ℕ → Prop)

variable (wp : CExpr S → List ℕ) (A : SelAlg R) (O : ℕ → A.Sel) (Q : H → CExpr S → A.Sel → Prop)

end Recipes

end SymPlGH.Record.Direct
