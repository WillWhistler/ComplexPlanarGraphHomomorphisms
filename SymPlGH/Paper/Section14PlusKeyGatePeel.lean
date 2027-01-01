module

public import SymPlGH.Paper.Section14PlusKeyGateRow

public import SymPlGH.Paper.Section14PlusWrapChooseAct

/-! # Threading the right lift and matching station through a factored crossing gate -/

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
variable {α : Type} (next : α → H × Fin M.blocks → H × Fin M.blocks)
    (Ω : α → H × Fin M.blocks → M.PRow →ₗ[L.K] M.PRow)
variable {u v w p : List (Fin n)}

/-- The single-step map depends on the suffix output word only through its left lift. -/
def Rep.stage {a d : Fin n} (G : Rep C p ([a] ++ (v ++ [d]))) (i : Fin (C.readers a))
    (j : Fin (C.readers d)) (inner : List (Fin n)) (φ : R.Perms) (st : H × Fin M.blocks) :
    M.PRow →ₗ[L.K] M.PRow :=
  wrapMap ML T C.mat C.A C.readers C.hr
    (ML.lmatM (T.typedVal C.laws C.mat C.A C.readers C.hr (leftLift T.σ p st.1 * 1) st.1 G.expr G.lab 1 1))
    st.1 (leftLift T.σ (inner ++ [d]) st.1) φ a d v i j st.2
    (bandNextStation T C.readers C.hr st.1 ⟨d,j⟩ st.2)

/-- A certificate for the list already produced by the program. Only the two one-letter equations
and the split of the gate have to be checked at a cons. -/
inductive Peels (u w : List (Fin n)) (φ : R.Perms) :
    List (Fin n) → TSel C.readers → TSel C.readers → GateValue C → List α → Prop where
  | nil : Peels u w φ u [] [] (ids C u) []
  | cons {p v : List (Fin n)} {a d : Fin n} {i : Fin (C.readers a)} {j : Fin (C.readers d)}
      {tL tR : TSel C.readers} {x : α} {xs : List α} {g : GateValue C}
      (G : Rep C p ([a] ++ (v ++ [d])))
      (hn : ∀ st, next x st =
        (leftLift T.σ [d] st.1, bandNextStation T C.readers C.hr st.1 ⟨d,j⟩ st.2))
      (hm : ∀ st, Ω x st = G.stage ML i j (tL.letters ++ (w ++ TSel.letters tR.reverse)) φ st)
      (tail : Peels u w φ v tL tR g xs) :
      Peels u w φ p (⟨a,i⟩ :: tL) (⟨d,j⟩ :: tR) (G.toValue ≫ₗ ids C [a] ⊠ₗ g ⊠ₗ ids C [d]) (x :: xs)

variable {ML next Ω}
theorem Peels.boundary {φ : R.Perms} {tL tR : TSel C.readers} {g : GateValue C} {xs : List α}
    (h : Peels ML next Ω u w φ p tL tR g xs) :
    g.src = p ∧ g.tgt = tL.letters ++ (u ++ TSel.letters tR.reverse) := by
  induction h with
  | nil => simp [TSel.letters]
  | cons G _ _ _ ih =>
    rw [src_comp (by simp [Rep.toValue, ih.1]), tgt_comp (by simp [Rep.toValue, ih.1])]
    simp [Rep.toValue,ih.2,TSel.letters]


end GateValue
end SymPlGH.Paper.StepsDiscs
