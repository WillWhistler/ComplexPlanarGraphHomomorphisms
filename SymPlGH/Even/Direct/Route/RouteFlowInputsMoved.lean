module

public import SymPlGH.Even.Direct.AnchoredCLMapAddr
public import SymPlGH.Evaluation.Odd.Record.LiftedFlowInputs

/-!
# The condition at the transports with the ports moved, and at the transports only

For Lemma 14.34: the compilation reads the words only at the ports of the expression, with the decorated input words of
the transports; read in the labelled frame of Lemma 14.24. The condition that the
carried positions at the input of every transport are given words (`FlowInputsL`) reads the words only at the offsets
of the transports (`trOffsets`, `flowInputsL_congr_tr`), and an expression whose ports are moved to ports of a second
word program carrying the same words, with the tables read through the moved ports and the permutations of the words
of its nodes unchanged, meets it exactly when the expression does (`flowInputsL_mapAddr`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

/-- **The offsets of the transports of an expression** (the tables of label `trLabel`) among its word nodes, from the
offset `off`. -/
def trOffsets {n : ℕ} {S : CouponSignature n} (trLabel : ℕ) : CExpr S → ℕ → List ℕ
  | .comp f g, off => trOffsets trLabel f off ++ trOffsets trLabel g (off + nWord f)
  | .tensor f g, off => trOffsets trLabel f off ++ trOffsets trLabel g (off + nWord f)
  | .table l _ _, off => if l = trLabel then [off] else []
  | _, _ => []

section Moved

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  (T : LiftedLetters RT R₀.letters H) (hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a)
  {d : ℕ} (code : RT.Perms ↪ Fin d) (act : H → RT.Perms → RT.Perms)
  {inProgram outP inP' outP' : CExpr R₀.signature → H}
  (X : CompressedExpansion R₀.signature)
  (letterCup : ∀ a : Letter, OExpr R₀.signature [] [X.letterOf a, X.letterOf (dualLetter a)])
  (couponOutL : H → Fin R₀.signature.coupons → RT.Perms → TSel R₀.readerCount → TSel R₀.readerCount)
  (carries : Fin R₀.signature.coupons → Bool)
  {tabF tabF' : ℕ → (ℕ × Bool) → (ℕ × Bool) → H → List (Fin d) → TSel R₀.readerCount → TSel R₀.readerCount}
  (trLabel : ℕ)

/-- **The condition at the transports reads the words only at the offsets of the transports.** -/
theorem flowInputsL_congr_tr {ws : WordProgram} (inp inp' : ℕ → TSel R₀.readerCount) :
    ∀ (ρ : H) (c : CExpr R₀.signature) (y t : List (Fin d)) (off : ℕ) (σ : TSel R₀.readerCount),
      (∀ k ∈ trOffsets trLabel c off, inp' k = inp k) →
      T.FlowInputsL hreaders code act inProgram outP X ws letterCup couponOutL carries tabF trLabel inp ρ c y t off σ →
      T.FlowInputsL hreaders code act inProgram outP X ws letterCup couponOutL carries tabF trLabel inp' ρ c y t off σ
  | ρ, .comp f g, y, t, off, σ, he, h => by
      unfold LiftedLetters.FlowInputsL at h ⊢
      split_ifs at h ⊢
      exact ⟨flowInputsL_congr_tr inp inp' ρ f _ _ off σ (fun k hk => he k (by simp [trOffsets, hk])) h.1,
        flowInputsL_congr_tr inp inp' ρ g _ _ (off + nWord f) _ (fun k hk => he k (by simp [trOffsets, hk])) h.2⟩
  | ρ, .tensor f g, y, t, off, σ, he, h =>
      ⟨flowInputsL_congr_tr inp inp' _ f _ _ off _ (fun k hk => he k (by simp [trOffsets, hk])) h.1,
        flowInputsL_congr_tr inp inp' ρ g _ _ (off + nWord f) _ (fun k hk => he k (by simp [trOffsets, hk])) h.2⟩
  | _, .table l s t', y, t, off, σ, he, h => fun hl => by
      rw [he off (by simp [trOffsets, hl])]
      exact h hl
  | _, .occ _, _, _, _, _, _, _ => trivial
  | _, .read _, _, _, _, _, _, _ => trivial
  | _, .identity _, _, _, _, _, _, _ => trivial
  | _, .cup _, _, _, _, _, _, _ => trivial
  | _, .cap _, _, _, _, _, _, _ => trivial
  | _, .select _, _, _, _, _, _, _ => trivial

variable {ws ws' : WordProgram} (f : ℕ × Bool → ℕ × Bool)

/-- **Moving the ports to ports carrying the same words keeps the condition at the transports**, the tables being
read through the moved ports and the permutations of the words of the nodes unchanged. -/
theorem flowInputsL_mapAddr (inp : ℕ → TSel R₀.readerCount)
    (htabF : ∀ l s t, (CExpr.table (S := R₀.signature) l s t).PortsMoved ws ws' f →
      tabF' l (f s) (f t) = tabF l s t)
    (hin : ∀ g : CExpr R₀.signature, g.PortsMoved ws ws' f → inP' (g.mapAddr f) = inProgram g)
    (hout : ∀ g : CExpr R₀.signature, g.PortsMoved ws ws' f → outP' (g.mapAddr f) = outP g) :
    ∀ (c : CExpr R₀.signature), c.PortsMoved ws ws' f →
      ∀ (ρ : H) (y t : List (Fin d)) (off : ℕ) (σ : TSel R₀.readerCount),
      T.FlowInputsL hreaders code act inP' outP' X ws' letterCup couponOutL carries tabF' trLabel inp ρ (c.mapAddr f)
          y t off σ ↔
        T.FlowInputsL hreaders code act inProgram outP X ws letterCup couponOutL carries tabF trLabel inp ρ c y t off σ
  | .occ _, _, _, _, _, _, _ => Iff.rfl
  | .read _, _, _, _, _, _, _ => Iff.rfl
  | .table _ _ _, _, _, _, _, _, _ => Iff.rfl
  | .identity _, _, _, _, _, _, _ => Iff.rfl
  | .cup _, _, _, _, _, _, _ => Iff.rfl
  | .cap _, _, _, _, _, _, _ => Iff.rfl
  | .select _, _, _, _, _, _, _ => Iff.rfl
  | .comp g h, hc, ρ, y, t, off, σ => by
      simp only [CExpr.mapAddr, LiftedLetters.FlowInputsL, occReadNode_mapAddr carries f, nVars_mapAddr,
        nTurns_mapAddr X letterCup g hc.1, nWord_mapAddr,
        flowCL_mapAddr T hreaders code act X letterCup couponOutL f htabF hin hout g hc.1,
        flowInputsL_mapAddr inp htabF hin hout g hc.1, flowInputsL_mapAddr inp htabF hin hout h hc.2]
  | .tensor g h, hc, ρ, y, t, off, σ => by
      simp only [CExpr.mapAddr, LiftedLetters.FlowInputsL, nVars_mapAddr, nTurns_mapAddr X letterCup g hc.1,
        nWord_mapAddr, hin g hc.1, hout h hc.2, inLen_mapAddr g hc.1, topCL_mapAddr code act hin hout h hc.2,
        flowInputsL_mapAddr inp htabF hin hout g hc.1, flowInputsL_mapAddr inp htabF hin hout h hc.2]

end Moved

end SymPlGH.Record.Direct
