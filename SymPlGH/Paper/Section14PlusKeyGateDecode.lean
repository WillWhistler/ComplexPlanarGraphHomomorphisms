module

public import SymPlGH.Paper.Section14PlusKeyGateAt

public import SymPlGH.Paper.Section14PlusWrapLettersDecR

/-! # The crossing map at a decoded letter and the actual threaded lift -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.StepsDiscs
open Matrix SymPlGH SymPlGH.Record.Direct SymPlGH.Evaluation.Odd.Record SymPlGH.Paper.Section14Record
open PlanarCounting.Statement (ExactFieldPresentation)
variable {L : ExactFieldPresentation} {R : RecordDatum L}
  {n : ℕ} {H : Type} [Group H] {T : LiftedLetters R n H} {S : CouponSignature n}

namespace GateValue
variable {C : GateData T S}


open RecordDatum
variable {M : MoritaLines R C.laws} {hsize : ∀ b, 0 < M.size b} (ML : MultLines M hsize)
variable {p v : List (Fin n)} {a d : Fin n}

def Rep.letterMap (G : Rep C p ([a] ++ (v ++ [d]))) (j : Fin (C.readers d)) (κ : H)
    (φ : R.Perms) (st : H × Fin M.blocks) : M.PRow →ₗ[L.K] M.PRow :=
  let W := bandCanonWord T.σ κ
  let s := bandLeftOf T C.readers C.hr φ a W st.1 ⟨d,j⟩
  wrapMap ML T C.mat C.A C.readers C.hr
    (ML.lmatM (T.typedVal C.laws C.mat C.A C.readers C.hr (leftLift T.σ p st.1 * 1) st.1 G.expr G.lab 1 1))
    st.1 (leftLift T.σ (W ++ [d]) st.1) φ s.1 d v s.2 j st.2
    (bandNextStation T C.readers C.hr st.1 ⟨d,j⟩ st.2)

theorem Rep.letterMap_eq (G : Rep C p ([a] ++ (v ++ [d]))) (i : Fin (C.readers a)) (j : Fin (C.readers d))
    (κ : H) (φ : R.Perms) (V : List (Fin n)) (ρ : H)
    (hk : κ = wordPerm T.σ V)
    (hl : (⟨a,i⟩ : Σ b : Fin n, Fin (C.readers b)) = bandLeftOf T C.readers C.hr φ a V ρ ⟨d,j⟩)
    (c : Fin M.blocks) :
    G.letterMap ML j κ φ (ρ,c) = G.stage ML i j V φ (ρ,c) := by
  subst κ
  have hW := wordPerm_canonWord T.σ V
  have hL : leftLift T.σ (bandCanonWord T.σ (wordPerm T.σ V) ++ [d]) ρ =
      leftLift T.σ (V ++ [d]) ρ := by simp only [leftLift, wordPerm_append, hW]
  unfold Rep.letterMap
  dsimp only
  rw [bandLeftOf_congr (T := T) φ a hW, ← hl, hL]
  rfl

theorem Rep.letterMap_eq_of_diag (G : Rep C p ([a] ++ (v ++ [d]))) (i : Fin (C.readers a))
    (j : Fin (C.readers d)) (κ : H) (φ : R.Perms) (V : List (Fin n)) (ρ : H)
    (hk : κ = wordPerm T.σ V)
    (h : (R.readerAct φ⁻¹ (T.lo (leftLift T.σ [a] (leftLift T.σ (V ++ [d]) ρ)) a)
      (finCongr (C.hr (leftLift T.σ [a] (leftLift T.σ (V ++ [d]) ρ)) a).symm i)).val = j.val)
    (c : Fin M.blocks) :
    G.letterMap ML j κ φ (ρ,c) = G.stage ML i j V φ (ρ,c) :=
  G.letterMap_eq ML i j κ φ V ρ hk (bandLeftOf_eq_of_diag φ a V ρ i ⟨d,j⟩ h) c


end GateValue
end SymPlGH.Paper.StepsDiscs
