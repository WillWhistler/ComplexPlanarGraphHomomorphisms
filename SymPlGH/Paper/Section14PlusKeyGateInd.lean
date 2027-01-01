module

public import SymPlGH.Paper.Section14PlusKeyGatePeel

/-! # Induction over the crossing stations -/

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
variable {u w p : List (Fin n)} {tL tR : TSel C.readers} {xs : List α}

theorem letters_front (tL tR : TSel C.readers) (t : TSel C.readers) (ht : t.letters = w) :
    (bandFront tL t tR).letters = tL.letters ++ (w ++ TSel.letters tR.reverse) := by
  simp only [bandFront, TSel.letters, List.map_append] at ht ⊢
  rw [ht]

set_option maxHeartbeats 2000000 in
theorem Peels.row {A : GateValue C} (X : Expr S u w) (ξ : Expr.Labels R.Perms C.readers X)
    (t : TSel C.readers) (ht : t.letters = w)
    (h : Peels ML next Ω u w (Expr.top X ξ) p tL tR A xs)
    (F : Rep C p (tL.letters ++ (u ++ TSel.letters tR.reverse))) (hF : F.toValue = A)
    (ρ : H) (c : Fin M.blocks) (hX : Good C (leftLift T.σ (TSel.letters tR.reverse) ρ) X ξ)
    (hl : ∀ x ∈ T.selWord C.readers C.hr (bandFront tL t tR)
        (leftLift T.σ (tL.letters ++ (w ++ TSel.letters tR.reverse)) ρ), M.isLine x.1)
    (hch : BandChain T C.readers C.hr tR ρ c) :
    F.row ML ρ _ _ X ξ _ (letters_front tL tR t ht) c =
      linComp (threadMaps next Ω xs (ρ,c))
        (stationRow ML T C.mat C.A C.readers C.hr (bandInLift T C.readers tR ρ)
          X ξ t ht (bandInStation T C.readers C.hr tR ρ c)) := by
  induction h generalizing ρ c with
  | nil =>
    have he : bandFront ([] : TSel C.readers) t [] = t := by simp [bandFront]
    unfold Rep.row
    rw [stationRow_tw_congr ρ _ _ he _ (by simpa using ht)]
    exact Rep.row_nil ML ρ F X ξ hX hF t ht c
  | @cons p v a d i j l r x xx g G hn hm tail ih =>
    let B := g.present tail.boundary.1 tail.boundary.2
    let V := l.letters ++ (w ++ TSel.letters r.reverse)
    have ht' := letters_front l r t ht
    have hr : TSel.letters (⟨d,j⟩ :: r).reverse = TSel.letters r.reverse ++ [d] := by
      simp [TSel.letters]
    have hw : TSel.letters (⟨a,i⟩ :: l) ++ (w ++ TSel.letters (⟨d,j⟩ :: r).reverse) =
        [a] ++ (V ++ [d]) := by rw [hr]; simp [V,TSel.letters]
    have hf : bandFront (⟨a,i⟩ :: l) t (⟨d,j⟩ :: r) =
        [⟨a,i⟩] ++ (bandFront l t r ++ [⟨d,j⟩]) := by simp [bandFront]
    rw [hf, hw] at hl
    have hb : B.toValue = g := present_toValue _ _ _
    have hs := Rep.row_step ML ρ a d (b := l.letters) rfl hr F G B X ξ hX
      (by rw [hb]; exact hF) i j _ ht' (hf ▸ letters_front (⟨a,i⟩ :: l) (⟨d,j⟩ :: r) t ht) hl c _
      (leftOf_bandNextStation ρ ⟨d,j⟩ c hch.1)
    have hx : Good C (leftLift T.σ (TSel.letters r.reverse) (leftLift T.σ [d] ρ)) X ξ := by
      rw [← leftLift_append, ← hr]
      exact hX
    rw [ih B hb _ _ hx (fun y hy => hl y (selWord_inner_sub ρ a d i j _ ht' y hy)) hch.2] at hs
    rw [threadMaps, hm, hn]
    unfold Rep.row
    rw [stationRow_tw_congr ρ _ _ hf _ (by rw [← hf]; exact letters_front _ _ _ ht)]
    exact hs


end GateValue
end SymPlGH.Paper.StepsDiscs
