module

public import SymPlGH.Paper.Section14RecordPlusEntryBridgePairs
public import SymPlGH.Paper.Section14RecordPlusEntryDecoAppend

/-!
# Expressions filled at holes (Lemma 14.37)

A public and a private compressed expression are **filled alike** (`Fill`) when they are built by the same composites
and tensor products (neither of them a special pair) from equal pieces, whose tables have labels in `L`, and from
pairs at holes satisfying `hole`. Where the public one has its ports in the program `ws`, the private program extends
`ws`, the private expansion is the public one with another table outside `L`, and every pair at a hole is good, the
two are a good pair (`pairGood_of_fill`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open Matrix SymPlGH.Evaluation.Odd.Record
open SymPlGH.Record.Direct (CExpr CompressedExpansion OExpr WordProgram)
open scoped BigOperators Kronecker

section Fill

variable {n : ℕ} {S : CouponSignature n}

/-- **Two expressions filled alike** from equal pieces with tables in `L` and pairs at holes. -/
inductive Fill (L : ℕ → Prop) (isSpecial : CExpr S → CExpr S → Prop) (hole : CExpr S → CExpr S → Prop) :
    CExpr S → CExpr S → Prop
  | hole {c c' : CExpr S} : hole c c' → Fill L isSpecial hole c c'
  | same {c : CExpr S} : c.TablesIn L → Fill L isSpecial hole c c
  | comp {f g f' g' : CExpr S} : Fill L isSpecial hole f f' → Fill L isSpecial hole g g' →
      ¬ isSpecial (.comp f g) (.comp f' g') → Fill L isSpecial hole (.comp f g) (.comp f' g')
  | tensor {f g f' g' : CExpr S} : Fill L isSpecial hole f f' → Fill L isSpecial hole g g' →
      ¬ isSpecial (.tensor f g) (.tensor f' g') → Fill L isSpecial hole (.tensor f g) (.tensor f' g')

variable {𝕜 : Type} [CommRing 𝕜] {Λ : Type} [Fintype Λ] [DecidableEq Λ]
  {H : Type} [Group H] {G : Type} [Fintype G] {d : ℕ}
variable (A : RegAlgebra Λ 𝕜) (dim : Fin n → ℕ) (σ : Fin n → H)
  (P : H → ∀ a, RefPassage Λ (Fin (dim a)) 𝕜)
  (mat : ∀ k, Matrix (WordIdx dim (S.output k)) (WordIdx dim (S.input k)) 𝕜)
  (Pi : H → G → Matrix (Λ × Λ) (Λ × Λ) 𝕜) (readers : Fin n → ℕ)
  (Θ : H → ∀ a, Fin (readers a) → Matrix (Λ × WordIdx dim [a]) (Λ × WordIdx dim [a]) 𝕜)
  (code : G ↪ Fin d) (hr : ∀ a, readers a ≤ d)
  (X : CompressedExpansion S) (ws more : WordProgram)
  (isSpecial : CExpr S → CExpr S → Prop)
  (special : CExpr S → CExpr S → List (Option ℕ) × List (Option (Fin d)))

/-- **Expressions filled alike from good holes are a good pair.** -/
theorem pairGood_of_fill (tbl : ℕ → (u v : SymPlGH.Record.Direct.Word) →
      Option (OExpr S (u.map X.letterOf) (v.map X.letterOf)))
    (L : ℕ → Prop) (ht : ∀ l, L l → tbl l = X.table l) (hole : CExpr S → CExpr S → Prop)
    (hhole : ∀ c c', hole c c' → c.PortsBelow ws.length →
      PairGood A dim σ P mat Pi readers Θ code hr X { X with table := tbl } ws (ws ++ more) isSpecial special c c')
    {c c' : CExpr S} (hf : Fill L isSpecial hole c c') (hpb : c.PortsBelow ws.length) :
    PairGood A dim σ P mat Pi readers Θ code hr X { X with table := tbl } ws (ws ++ more) isSpecial special c c' := by
  induction hf with
  | hole h => exact hhole _ _ h hpb
  | same hT =>
      refine PairGood.refl A dim σ P mat Pi readers Θ code hr X _ ws (ws ++ more) isSpecial special ?_
      rw [expandVars_append _ ws more _ hpb]
      exact expandVars_withTable tbl L ht _ hT
  | comp _ _ hs ihf ihg =>
      exact PairGood.comp A dim σ P mat Pi readers Θ code hr X _ ws (ws ++ more) isSpecial special
        (ihf hpb.1) (ihg hpb.2) hs
  | tensor _ _ hs ihf ihg =>
      exact PairGood.tensor A dim σ P mat Pi readers Θ code hr X _ ws (ws ++ more) isSpecial special
        (ihf hpb.1) (ihg hpb.2) hs

end Fill

end SymPlGH.Paper.Section14Record
