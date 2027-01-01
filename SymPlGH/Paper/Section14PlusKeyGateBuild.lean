module

public import SymPlGH.Paper.Section14PlusKeyGateDecode
public import SymPlGH.Paper.Section14PlusKeyGateGrid

/-! # Building a crossing certificate by extending a suffix -/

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
variable {M : MoritaLines R C.laws} {hsize : ∀ b, 0 < M.size b} {ML : MultLines M hsize}
variable {α : Type} {next : α → H × Fin M.blocks → H × Fin M.blocks}
    {Ω : α → H × Fin M.blocks → M.PRow →ₗ[L.K] M.PRow}
variable {u v w p U : List (Fin n)} {φ : R.Perms} {tL tR : TSel C.readers}
    {xs : List α} {ρ : H}

theorem wrapGate_ids (C : GateData T S) (u : List (Fin n)) :
    wrapGate (ids C u) (ids C []) (ids C u) [] = ids C u := by
  rw [wrapGate, tensor_ids_nil, ids_comps]

theorem PeelsAt.wrap_nil {P η χ : GateValue C} (hP : P = ids C u) (hη : η = ids C []) (hχ : χ = ids C u) :
    PeelsAt ML next Ω u w φ ρ u [] [] (wrapGate P η χ []) [] := by
  rw [hP,hη,hχ,wrapGate_ids]
  exact PeelsAt.nil

theorem wrapGate_boundary {P η χ : GateValue C} {a d : Fin n} (hP : P.src = p)
    (hs : η.src = []) (ht : η.tgt = [a,d]) (hc : χ.Moves [a] P.tgt v) :
    (wrapGate P η χ [d]).src = p ∧ (wrapGate P η χ [d]).tgt = [a] ++ (v ++ [d]) := by
  have h : (P ⊠ₗ η).tgt = (χ ⊠ₗ ids C [d]).src := by simp [ht,hc.1]
  unfold wrapGate
  rw [src_comp h,tgt_comp h]
  simp [hP,hs,hc.2]

/-- Canonical one-letter representative. Its inputs are all bounded. -/
def wrapOne (P η χ : GateValue C) {a d : Fin n} (hP : P.src = p)
    (hs : η.src = []) (ht : η.tgt = [a,d]) (hc : χ.Moves [a] P.tgt v) :
    Rep C p ([a] ++ (v ++ [d])) :=
  (wrapGate P η χ [d]).present (wrapGate_boundary hP hs ht hc).1 (wrapGate_boundary hP hs ht hc).2

@[simp] theorem wrapOne_toValue (P η χ : GateValue C) {a d : Fin n} (hP : P.src = p)
    (hs : η.src = []) (ht : η.tgt = [a,d]) (hc : χ.Moves [a] P.tgt v) :
    (wrapOne P η χ hP hs ht hc).toValue = wrapGate P η χ [d] := present_toValue _ _ _

theorem PeelsAt.wrap_cons {a d : Fin n} {i : Fin (C.readers a)} {j : Fin (C.readers d)} {x : α}
    {P η χ b c f g : GateValue C} {Z D E : List (Fin n)}
    (hd : D = E ++ [d])
    (hb : b.tgt = [a,d]) (hc : c.tgt = Z ++ E) (hs : c.src = [])
    (hf : f.Moves [a] P.tgt v) (hg : g.src = v ++ Z)
    (hrc : η = b ≫ₗ ids C [a] ⊠ₗ c ⊠ₗ ids C [d]) (hχ : χ = rightSteps f g [a] Z)
    (G : Rep C p ([a] ++ (v ++ [d]))) (hG : G.toValue = wrapGate P b f [d])
    (hn : ∀ st, next x st =
      (leftLift T.σ [d] st.1, bandNextStation T C.readers C.hr st.1 ⟨d,j⟩ st.2))
    (hm : ∀ c', Ω x (ρ,c') = G.stage ML i j (tL.letters ++ (w ++ TSel.letters tR.reverse)) φ (ρ,c'))
    (tail : PeelsAt ML next Ω u w φ (leftLift T.σ [d] ρ) v tL tR (wrapGate (ids C v) c g E) xs) :
    PeelsAt ML next Ω u w φ ρ p (⟨a,i⟩ :: tL) (⟨d,j⟩ :: tR) (wrapGate P η χ D) (x :: xs) := by
  rw [hrc,hχ,hd,rightSteps,wrapGate_nest P b c f g rfl hb hc hs hf.1 hf.2 hg, ← hG]
  exact PeelsAt.cons G hn hm tail


end GateValue
end SymPlGH.Paper.StepsDiscs
