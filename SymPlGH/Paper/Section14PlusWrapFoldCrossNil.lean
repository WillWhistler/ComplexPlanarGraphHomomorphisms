module

public import SymPlGH.Paper.Section14WrapCrossBandLabels

/-!
# The linear map at a crossing by the empty string

The value is obtained by precomposing the enclosed disc with the crossing gate.
Its linear map is the usual composite step, even when the gate has no inverse.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Evaluation.Odd.Record SymPlGH.Paper.StepsDiscs SymPlGH.Paper.Section14Composite
open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {M : MoritaLines R laws}
  {hsize : ∀ b, 0 < M.size b} {ML : MultLines M hsize} {n : ℕ} {H : Type} [Group H]
  {T : LiftedLetters R n H} {S : CouponSignature n}
  {mat : ∀ k, Matrix (WordIdx T.dim (S.output k)) (WordIdx T.dim (S.input k)) L.K}
  {A : H → Matrix R.Reg R.Reg L.K} {readers : Fin n → ℕ}
  {hreaders : ∀ l a, R.readerCount (T.lo l a) = readers a} {act : H → R.Perms → R.Perms}

variable (ML T mat A readers hreaders act) in
/-- The map of the gate at the labels read off the crossing. -/
def wrapCrossNilMap (ρ : H) {wP wP' Cw u w : List (Fin n)} (eP : Expr S wP wP') (cupE : Expr S [] Cw)
    (chiE : Expr S (wP' ++ []) ([] ++ u)) (Y : Expr S u w) (h₁ : (wP' ++ []) ++ [] = wP' ++ Cw)
    (μ : Expr.Labels R.Perms readers (wrapYE eP cupE (idsE []) (idsE []) chiE Y h₁)) : M.PRow →ₗ[L.K] M.PRow :=
  compPL (T.word (([] ++ u) ++ []) (leftLift T.σ (([] ++ u) ++ []) ρ))
    (ML.lmatM
      (T.typedVal laws mat A readers hreaders (leftLift T.σ (wP ++ []) ρ * 1) ρ
        (wrapYGate eP cupE (idsE []) chiE h₁)
        (assocLabels T readers act ρ (Expr.tensor eP cupE)
          (SymPlGH.Record.Direct.castSource h₁ (Expr.tensor chiE (idsE (S := S) [])))
          (SymPlGH.Record.Direct.castSource (List.append_assoc ([] : List (Fin n)) u []).symm
            (Expr.tensor (idsE []) (Expr.tensor Y (idsE [])) : Expr S ([] ++ (u ++ [])) ([] ++ (w ++ []))))
          (μ.1, μ.2.1, castCompLab h₁ _ _ μ.2.2)).2.1 1 1))

/-- The composite step at the lift used for the gate. -/
theorem stationRow_wrapCrossComp (hA : TwistLaws R A act) (ρ : H) {P V v : List (Fin n)}
    (G : Expr S P V) (W : Expr S V v) (ν : Expr.Labels R.Perms readers (Expr.comp G W))
    (hc : R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ (Expr.comp G W) ν)
    (tw : TSel readers) (hw : tw.letters = v) (c : Fin M.blocks) :
    stationRow ML T mat A readers hreaders ρ (Expr.comp G W) ν tw hw c =
      compPL (T.word V (leftLift T.σ V ρ))
        (ML.lmatM (T.typedVal laws mat A readers hreaders (leftLift T.σ P ρ * 1) ρ G ν.2.1 1 1))
        (stationRow ML T mat A readers hreaders ρ W ν.2.2 tw hw c) := by
    rw [compPL_apply]
    unfold stationRow
    rw [T.mrow_typedVal_comp (hreaders := hreaders) ML hA _ ρ G W ν hc 1 1 _ _ c]
    congr 1
    exact T.mrow_typedVal_lin_congr ML (mul_one _).symm ρ _ _ 1 1 _ _ c

set_option maxHeartbeats 3200000 in
/-- At the empty crossing, apply the gate to the row at the unchanged lift and station. -/
theorem stationRow_wrapCrossNil (hA : TwistLaws R A act) (hT : TwistsLetters A T laws) (ρ : H)
    {wP wP' Cw u w : List (Fin n)} (eP : Expr S wP wP') (cupE : Expr S [] Cw)
    (chiE : Expr S (wP' ++ []) ([] ++ u)) (Y : Expr S u w) (h₁ : (wP' ++ []) ++ [] = wP' ++ Cw)
    (μ : Expr.Labels R.Perms readers (wrapYE eP cupE (idsE []) (idsE []) chiE Y h₁))
    (hc : R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ
      (wrapYE eP cupE (idsE []) (idsE []) chiE Y h₁) μ)
    (tw : TSel readers) (hw : tw.letters = [] ++ (w ++ [])) (hw' : tw.letters = w) (c : Fin M.blocks) :
    stationRow ML T mat A readers hreaders ρ (wrapYE eP cupE (idsE []) (idsE []) chiE Y h₁) μ tw hw c =
      wrapCrossNilMap ML T mat A readers hreaders act ρ eP cupE chiE Y h₁ μ
        (stationRow ML T mat A readers hreaders ρ Y (wrapYInner μ) tw hw' c) := by
  have e1 := stationRow_castComp (ML := ML) (hreaders := hreaders) (act := act) (mat := mat) (A := A) ρ
    (Expr.tensor eP cupE) h₁ (Expr.tensor chiE (idsE (S := S) []))
    (SymPlGH.Record.Direct.castSource (List.append_assoc ([] : List (Fin n)) u []).symm
      (Expr.tensor (idsE []) (Expr.tensor Y (idsE [])) : Expr S ([] ++ (u ++ [])) ([] ++ (w ++ [])))) μ tw hw c
  have hc1 := e1.2.mp hc
  have e2 := stationRow_comp_assoc (ML := ML) (hreaders := hreaders) hA ρ _ _ _ _ hc1 tw hw c
  have hc2 := assocLabels_consistent ρ _ _ _ _ hc1
  refine (e1.1.trans e2).trans ?_
  rw [stationRow_wrapCrossComp hA ρ _ _ _ hc2 tw hw c]
  rw [stationRow_castSource_nil hA hT ρ _ Y _ hc2.2.1 tw hw hw' c]
  have hin : (castSourceLabInv (List.append_assoc ([] : List (Fin n)) u []).symm
      (Expr.tensor (idsE []) (Expr.tensor Y (idsE [])) : Expr S ([] ++ (u ++ [])) ([] ++ (w ++ [])))
      (castCompLab h₁ _ _ μ.2.2).2.2).2.2.2.1 = wrapYInner μ := by
    rw [castCompLab_snd]
    rfl
  rw [← hin]
  rfl


end SymPlGH.Paper.Section14Record
