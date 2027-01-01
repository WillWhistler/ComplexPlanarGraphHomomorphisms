module

public import SymPlGH.Paper.Section14PlusCrossDualWordAt
public import SymPlGH.Paper.Section14PlusCrossDualWordChain
public import SymPlGH.Paper.Section14PlusCrossDualWordNil

/-! # Plain typed crossings and the bent law at all lifts -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record
open SymPlGH.Paper.StepsDiscs
open SymPlGH.Record.Direct SymPlGH SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {n : ℕ} {S : CouponSignature n} {H : Type} [Group H]
  {T : LiftedLetters R n H} {mat : ∀ k, Matrix (WordIdx T.dim (S.output k)) (WordIdx T.dim (S.input k)) L.K}
  (I : T.CouponImage mat)
  (conj : L.K →+* L.K)

/-- The typed head crosses the colour at the lift before the tail. -/
theorem plainBentAt_crossChainStep {Y : List (Fin n)} {c y : Fin n}
    (C : OExpr S ([] ++ ([y] ++ [c])) ([c] ++ [y])) (M : OExpr S ([] ++ (Y ++ [c])) ([c] ++ Y))
    (hc : T.σ c = 1) (hpC : PlainBentAt I conj C) (hpM : PlainBentAt I conj M) :
    PlainBentAt I conj (crossChainStep C M) := by
  intro κ h
  have hC : Expr.Untwisted T.σ C := h.2.1
  have hM : Expr.Untwisted T.σ M := h.1.2
  obtain ⟨CS, MS, hCS, hMS, hstep⟩ := exists_sigma_typedImage_crossChainStep I C M κ hc hC hM
  obtain ⟨pc, bc⟩ := plainBentAt_rep I conj hpC _ hC CS hCS
  obtain ⟨pm, bm⟩ := plainBentAt_rep I conj hpM _ hM MS hMS
  refine transfer_sigma (fun _ _ e => Expr.PlainPass R e ∧ BentShape R.letterDim conj R.signatureMat e)
    hstep.symm ?_
  exact ⟨⟨⟨trivial, pm⟩, pc, trivial⟩, (bentShape_iff _ _ _ _).mpr
    (bentLawW_crossChainStep _ _ _ CS MS bc bm)⟩

theorem plainBentAt_chain_of {Y Z : List (Fin n)} {c y : Fin n}
    (C : OExpr S [y, c] [c, y]) (M : OExpr S Z (c :: Y))
    (hZ : Z = Y ++ [c]) (hc : T.σ c = 1) (hpC : PlainBentAt I conj C) (hpM : PlainBentAt I conj M) :
    PlainBentAt I conj (Expr.comp (Expr.tensor (Expr.id [y]) M)
      (SymPlGH.Evaluation.Odd.Record.Expr.tensor (u := [y,c]) (v := [c,y])
        (u' := Y) (v' := Y) C (Expr.id Y))) := by
  subst Z
  exact plainBentAt_crossChainStep I conj (Y := Y) C M hc hpC hpM

end SymPlGH.Paper.Section14Record
