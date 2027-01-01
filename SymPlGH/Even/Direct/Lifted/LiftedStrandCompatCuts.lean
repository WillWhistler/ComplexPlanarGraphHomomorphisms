module

public import SymPlGH.Even.Direct.Lifted.LiftedElimInv
public import SymPlGH.Even.Direct.StrandCompatCuts

/-!
# Compatibility at the lifts off the cut pairs of the circles

Lemmas 14.34 and 14.37 (a circle whose return position differs from its cut
has two orthogonal selections on one piece), read at the lifts. A reading
at a right lift is compatible off given pairs of caps (`LiftedLetters.StrandCompatibleCFL`) when it is compatible but
for the diagonal of these pairs, named by the turn slot of their first letter (`TurnDiagF`); a compatible reading is
compatible off any pairs, and off no pair compatibility is compatibility. An instrumented state is in order at the
lifts off the pairs (`ElimStateOKFL`) when the oracle reading of the carried positions `ER` is compatible off the pairs.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.NativeOwner
open SymPlGH.Record.Direct (CExpr CompressedExpansion WordProgram OExpr Letter Word dualLetter portWordAt TurnDiagF)

namespace LiftedLetters

section CompatF

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  (T : LiftedLetters RT R₀.letters H) (hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a)
  {d : ℕ} (code : RT.Perms ↪ Fin d) (act : H → RT.Perms → RT.Perms) (inProgram outP : CExpr R₀.signature → H)
  (X : CompressedExpansion R₀.signature) (ws : WordProgram)
  (letterCup : ∀ a : Letter, OExpr R₀.signature [] [X.letterOf a, X.letterOf (dualLetter a)])
  (couponOutL : H → Fin R₀.signature.coupons → RT.Perms → TSel R₀.readerCount → TSel R₀.readerCount)
  (carries : Fin R₀.signature.coupons → Bool)
  (tabC : ℕ → (ℕ × Bool) → (ℕ × Bool) → H → List (Fin d) → TSel R₀.readerCount → Prop)
  (tabF : ℕ → (ℕ × Bool) → (ℕ × Bool) → H → List (Fin d) → TSel R₀.readerCount → TSel R₀.readerCount)
  (free : List ℕ)

/-- **A reading at a right lift compatible off the pairs `free`** (Lemma 14.34) of an expression whose turn slots
start at `tb`: as `StrandCompatibleCL`, but the slots of a read cap are diagonal only at the pairs whose first slot is
off `free`. -/
def StrandCompatibleCFL : H → CExpr R₀.signature → ℕ → List (Fin d) → List (Fin d) → TSel R₀.readerCount → Prop
  | _, .occ _, _, _, _, _ => True
  | _, .read _, _, y, _, σ =>
      match y.head? with
      | some t => σ.pos 0 = t.val
      | none => False
  | _, .select ls, _, y, _, σ =>
      match readsSel (readers := R₀.readerCount) ls y with
      | some tw => RecordDatum.Agree ls σ.pos tw.pos
      | none => False
  | _, .identity _, _, _, _, _ => True
  | ρ, .table l s t', _, _, τ, σ => tabC l s t' ρ τ σ
  | _, .cup q, _, _, t, _ =>
      match readsSel (readers := R₀.readerCount)
          ((portWordAt ws q ++ WordNode.dualWord (portWordAt ws q)).map X.letterOf) t with
      | some tw => TurnDiag (portWordAt ws q).length tw.pos
      | none => False
  | _, .cap q, tb, _, t, σ =>
      if turnCoords X letterCup ws (.cap q) = [] then True
      else
        match readsSel (readers := R₀.readerCount)
            ((WordNode.dualWord (portWordAt ws q) ++ portWordAt ws q).map X.letterOf) t with
        | some tw => RecordDatum.Agree ((WordNode.dualWord (portWordAt ws q) ++ portWordAt ws q).map X.letterOf)
            σ.pos tw.pos ∧ TurnDiagF (portWordAt ws q).length tb free tw.pos
        | none => False
  | ρ, .comp f g, tb, y, t, σ =>
      if occReadNode carries f g || occReadLeg carries f g then True
      else StrandCompatibleCFL ρ f tb (y.take (nVars f)) (t.take (nTurns X ws letterCup f)) σ ∧
        StrandCompatibleCFL ρ g (tb + nTurns X ws letterCup f) (y.drop (nVars f)) (t.drop (nTurns X ws letterCup f))
          (T.flowCL hreaders code act inProgram outP X ws letterCup couponOutL tabF ρ f (y.take (nVars f))
            (t.take (nTurns X ws letterCup f)) σ)
  | ρ, .tensor f g, tb, y, t, σ =>
      StrandCompatibleCFL (permLift (outP g) ρ) f tb (y.take (nVars f)) (t.take (nTurns X ws letterCup f))
          (T.moveSel R₀.readerCount hreaders (topCL code act inProgram outP g (y.drop (nVars f)) ρ)
            (permLift (inProgram f) (permLift (outP g) ρ)) (σ.take (inLen ws f))) ∧
        StrandCompatibleCFL ρ g (tb + nTurns X ws letterCup f) (y.drop (nVars f)) (t.drop (nTurns X ws letterCup f))
          (σ.drop (inLen ws f))

/-- **A compatible reading at a lift is compatible off any pairs.** -/
theorem strandCompatibleCFL_of : ∀ (ρ : H) (c : CExpr R₀.signature) (tb : ℕ) (y t : List (Fin d))
    (σ : TSel R₀.readerCount),
    T.StrandCompatibleCL hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF ρ c y t σ →
      T.StrandCompatibleCFL hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF free ρ c tb y t σ
  | _, .occ _, _, _, _, _, h => h
  | _, .read _, _, _, _, _, h => h
  | _, .select _, _, _, _, _, h => h
  | _, .identity _, _, _, _, _, h => h
  | _, .table _ _ _, _, _, _, _, h => h
  | _, .cup _, _, _, _, _, h => h
  | _, .cap q, _, _, t, σ, h => by
      simp only [StrandCompatibleCL] at h
      simp only [StrandCompatibleCFL]
      split_ifs at h ⊢
      split at h
      · rename_i tw htw
        simp only [htw]
        exact ⟨h.1, fun k hk _ => h.2 k hk⟩
      · exact h.elim
  | ρ, .comp f g, tb, y, t, σ, h => by
      simp only [StrandCompatibleCL] at h
      simp only [StrandCompatibleCFL]
      split_ifs at h ⊢
      exact ⟨strandCompatibleCFL_of ρ f _ _ _ _ h.1, strandCompatibleCFL_of ρ g _ _ _ _ h.2⟩
  | ρ, .tensor f g, tb, y, t, σ, h => by
      simp only [StrandCompatibleCL] at h
      exact ⟨strandCompatibleCFL_of _ f _ _ _ _ h.1, strandCompatibleCFL_of ρ g _ _ _ _ h.2⟩

end CompatF

end LiftedLetters

end SymPlGH.Evaluation.Odd.Record

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation}

section InvariantFL

variable {R₀ RT : RecordDatum L} {H : Type} [Group H]
  (T : LiftedLetters RT R₀.letters H) (hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a)
  {d : ℕ} (code : RT.Perms ↪ Fin d) (hr : ∀ a, RT.readerCount a ≤ d) (act : H → RT.Perms → RT.Perms)
  (inProgram outP : CExpr R₀.signature → H)
  (X : CompressedExpansion R₀.signature) (ws : WordProgram)
  (letterCup : ∀ a : Letter, OExpr R₀.signature [] [X.letterOf a, X.letterOf (dualLetter a)])
  (couponOutL : H → Fin R₀.signature.coupons → RT.Perms → TSel R₀.readerCount → TSel R₀.readerCount)
  (carries : Fin R₀.signature.coupons → Bool)
  (tabC : ℕ → (ℕ × Bool) → (ℕ × Bool) → H → List (Fin d) → TSel R₀.readerCount → Prop)
  (tabF : ℕ → (ℕ × Bool) → (ℕ × Bool) → H → List (Fin d) → TSel R₀.readerCount → TSel R₀.readerCount)
  (P : DecoProgram) (mr : MemberReading R₀ RT)
  (Adm : H → CExpr R₀.signature → (ℕ → mr.M) → (ℕ → mr.M) → Prop)
  (wv : H → CExpr R₀.signature → DecoSel R₀ mr.M → SelWord RT)
  (pl : H → ℕ × Bool → mr.Lift) (segs : ℕ → List (ℕ × Bool)) (addr : ℕ → ℕ)
  (Rd : H → (ℕ → mr.M) → CExpr R₀.signature → List (Fin d) → Prop)
  (Cr : H → CExpr R₀.signature → List (Fin d) → (ℕ × ℕ × Bool) → ℕ → mr.M → Prop)

/-- **An instrumented state is in order at the lifts off the pairs `free`** at the carried positions `ER` (as
`ElimStateOKL`; Lemma 14.34): its runs, keys, carried variables, output permutation and fit are in
order, and at its right lift `ρ`, every admissible value and every reading at which the carried
positions `ER` hold, the oracle turn tuple is compatible off the pairs and the carried positions at the ports are those
of the decorated words of the runs. -/
def ElimStateOKFL (ρ : H) (free : List ℕ) (ER : List (AccTerm × (ℕ × ℕ × Bool) × ℕ)) (row : List (ℕ × Bool))
    (x : NodeWG R₀.signature R₀) : Prop :=
  List.Forall₂ (fun q ms => ms.length = (segs q.1).length) row x.2.1 ∧ KeysOK x ∧ (∀ e ∈ x.2.2.2, e.2.2 < nVars x.1) ∧
  outP x.1 = rowPermL outP addr row ∧
  (∀ (leaf fr : ℕ → mr.M), Adm ρ x.1 leaf fr →
    OracleFitsL outP (turnCoords X letterCup ws) (SelAlg.explicit RT) (nodeOL mr outP wv ρ leaf fr x)
      (TurnLettersL T inProgram outP X ws letterCup) ρ x.1 0) ∧
  ∀ (leaf fr : ℕ → mr.M) (y : List (Fin d)), Adm ρ x.1 leaf fr → Rd ρ leaf x.1 y →
    (∀ e ∈ ER, Cr ρ x.1 y e.2.1 e.2.2 (e.1.eval leaf fr)) →
      T.StrandCompatibleCFL hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF free ρ x.1 0 y
        (oracleTurns hr (SelAlg.explicit RT) (nodeOL mr outP wv ρ leaf fr x) x.1 0) [] ∧
      (T.flowCL hreaders code act inProgram outP X ws letterCup couponOutL tabF ρ x.1 y
          (oracleTurns hr (SelAlg.explicit RT) (nodeOL mr outP wv ρ leaf fr x) x.1 0) []).length =
        (rowDenL mr P outP addr pl segs ρ row x.2.1 (AccTerm.eval leaf fr)).length ∧
      R₀.posOf (T.flowCL hreaders code act inProgram outP X ws letterCup couponOutL tabF ρ x.1 y
          (oracleTurns hr (SelAlg.explicit RT) (nodeOL mr outP wv ρ leaf fr x) x.1 0) []) =
        RT.posOf (rowDenL mr P outP addr pl segs ρ row x.2.1 (AccTerm.eval leaf fr))

/-- **A state in order at the lifts is in order off any pairs** at all its carried positions. -/
theorem elimStateOKFL_of (free : List ℕ) {ρ : H} {row : List (ℕ × Bool)} {x : NodeWG R₀.signature R₀}
    (h : ElimStateOKL T hreaders code hr act inProgram outP X ws letterCup couponOutL carries tabC tabF P mr Adm wv pl segs
      addr Rd Cr ρ row x) :
    ElimStateOKFL T hreaders code hr act inProgram outP X ws letterCup couponOutL carries tabC tabF P mr Adm wv pl segs
      addr Rd Cr ρ free x.2.2.2 row x := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  refine ⟨h1, h2, h3, h4, h5, fun leaf fr y hA hR hC => ?_⟩
  obtain ⟨c1, c2, c3⟩ := h6 leaf fr y hA hR hC
  exact ⟨LiftedLetters.strandCompatibleCFL_of T hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF
    free ρ x.1 0 y _ [] c1, c2, c3⟩

end InvariantFL

end SymPlGH.Record.Direct
