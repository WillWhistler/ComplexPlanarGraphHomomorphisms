module

public import SymPlGH.Paper.Section14PlusKeyGateInd

/-! # Read the left slot only at the actual lift of the station -/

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
variable {u v w p : List (Fin n)} {φ : R.Perms} {tL tR : TSel C.readers}
    {xs : List α} {g : GateValue C} {ρ : H}

/-- The lift of the letter is known. Its left reader need only be recovered at this lift. The
auxiliary list is used in the proof only. No program computes it. -/
def PeelsAt (u w : List (Fin n)) (φ : R.Perms) (ρ : H) (p : List (Fin n))
    (tL tR : TSel C.readers) (g : GateValue C) (xs : List α) : Prop :=
  ∃ ys : List (α × (H × Fin M.blocks → M.PRow →ₗ[L.K] M.PRow)),
    Peels ML (fun y => next y.1) Prod.snd u w φ p tL tR g ys ∧
    (∀ c, threadMaps next Ω xs (ρ,c) = threadMaps (fun y => next y.1) Prod.snd ys (ρ,c)) ∧
    (∀ c, threadNext next xs (ρ,c) =
      (bandInLift T C.readers tR ρ,bandInStation T C.readers C.hr tR ρ c))

variable {ML next Ω}
theorem PeelsAt.nil : PeelsAt ML next Ω u w φ ρ u [] [] (ids C u) [] :=
  ⟨[],.nil,fun _ => rfl,fun _ => rfl⟩

theorem PeelsAt.cons {a d : Fin n} {i : Fin (C.readers a)} {j : Fin (C.readers d)} {x : α}
    (G : Rep C p ([a] ++ (v ++ [d])))
    (hn : ∀ st, next x st =
      (leftLift T.σ [d] st.1, bandNextStation T C.readers C.hr st.1 ⟨d,j⟩ st.2))
    (hm : ∀ c, Ω x (ρ,c) = G.stage ML i j (tL.letters ++ (w ++ TSel.letters tR.reverse)) φ (ρ,c))
    (tail : PeelsAt ML next Ω u w φ (leftLift T.σ [d] ρ) v tL tR g xs) :
    PeelsAt ML next Ω u w φ ρ p (⟨a,i⟩ :: tL) (⟨d,j⟩ :: tR) (G.toValue ≫ₗ ids C [a] ⊠ₗ g ⊠ₗ ids C [d]) (x :: xs) := by
  obtain ⟨ys, hy, he, ht⟩ := tail
  let stage := G.stage ML i j (tL.letters ++ (w ++ TSel.letters tR.reverse)) φ
  refine ⟨(x,stage) :: ys, Peels.cons G hn (fun _ => rfl) hy, ?_, ?_⟩
  · intro c
    simp only [threadMaps, hn, hm, he, stage]
  · intro c
    rw [threadNext, hn, ht]
    rfl

theorem PeelsAt.boundary (h : PeelsAt ML next Ω u w φ ρ p tL tR g xs) :
    g.src = p ∧ g.tgt = tL.letters ++ (u ++ TSel.letters tR.reverse) := h.choose_spec.1.boundary

theorem PeelsAt.next_eq (h : PeelsAt ML next Ω u w φ ρ p tL tR g xs) (c : Fin M.blocks) :
    threadNext next xs (ρ,c) =
      (bandInLift T C.readers tR ρ,bandInStation T C.readers C.hr tR ρ c) := h.choose_spec.2.2 c

theorem PeelsAt.row {A : GateValue C} (X : Expr S u w) (ξ : Expr.Labels R.Perms C.readers X)
    (t : TSel C.readers) (ht : t.letters = w)
    (h : PeelsAt ML next Ω u w (Expr.top X ξ) ρ p tL tR A xs)
    (F : Rep C p (tL.letters ++ (u ++ TSel.letters tR.reverse))) (hF : F.toValue = A)
    (c : Fin M.blocks) (hX : Good C (leftLift T.σ (TSel.letters tR.reverse) ρ) X ξ)
    (hl : ∀ x ∈ T.selWord C.readers C.hr (bandFront tL t tR)
        (leftLift T.σ (tL.letters ++ (w ++ TSel.letters tR.reverse)) ρ), M.isLine x.1)
    (hch : BandChain T C.readers C.hr tR ρ c) :
    F.row ML ρ _ _ X ξ _ (letters_front tL tR t ht) c =
      linComp (threadMaps next Ω xs (ρ,c))
        (stationRow ML T C.mat C.A C.readers C.hr (bandInLift T C.readers tR ρ)
          X ξ t ht (bandInStation T C.readers C.hr tR ρ c)) := by
  obtain ⟨ys, hy, he, _⟩ := h
  rw [he]
  exact hy.row X ξ t ht F hF ρ c hX hl hch


end GateValue
end SymPlGH.Paper.StepsDiscs
