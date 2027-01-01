module

public import SymPlGH.Paper.Section14PlusKeyGateInter
public import SymPlGH.Paper.Section14PlusKeyGateGrid

/-!
# Lemma 14.51, factoring a bent crossing along a concatenation

For a nested cup, nested cap and a crossing of the reversed dual in two
stages, interchange alone splits the bent crossing into two bent crossings.
No cancellation of a cup with a cap is required.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.StepsDiscs
open SymPlGH SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation} {R : RecordDatum L}
  {n : ℕ} {H : Type} [Group H] {T : LiftedLetters R n H} {S : CouponSignature n}

namespace GateValue
variable {C : GateData T S}

/-- The three layers of a bent crossing in diagrammatic order. -/
def pinv (Y : List (Fin n)) (c c' : Fin n) (rc E rk : GateValue C) : GateValue C :=
  rc ⊠ₗ ids C [c] ⊠ₗ ids C Y ≫ₗ
  ids C Y ⊠ₗ E ⊠ₗ ids C Y ≫ₗ
  ids C Y ⊠ₗ ids C [c'] ⊠ₗ rk

/-- The source and target of the three layers. -/
theorem pinv_moves (Y Yd : List (Fin n)) (c c' : Fin n) (rc E rk : GateValue C)
    (sc : rc.src = []) (tc : rc.tgt = Y ++ Yd)
    (se : E.src = Yd ++ [c]) (te : E.tgt = [c'] ++ Yd)
    (sk : rk.src = Yd ++ Y) (tk : rk.tgt = []) :
    (pinv Y c c' rc E rk).Moves Y [c] [c'] := by
  simp (config := { maxDischargeDepth := 8 }) [Moves, pinv, sc,tc,se,te,sk,tk]

/-- Move a cup past a gate on the right, a cap past a gate on the left,
then the cup past the cap with the middle word held fixed. -/
theorem pinv_middle (U V J M W : List (Fin n)) (z x y t : GateValue C)
    (sz : z.src = []) (tz : z.tgt = J)
    (sx : x.src = U) (tx : x.tgt = M ++ V)
    (sy : y.src = J ++ M) (ty : y.tgt = W)
    (st : t.src = V) (tt : t.tgt = []) :
    z ⊠ₗ ids C U ≫ₗ ids C J ⊠ₗ x ≫ₗ y ⊠ₗ ids C V ≫ₗ ids C W ⊠ₗ t =
    x ≫ₗ ids C M ⊠ₗ t ≫ₗ z ⊠ₗ ids C M ≫ₗ y := by
  have h₁ : z ⊠ₗ ids C U ≫ₗ ids C J ⊠ₗ x = x ≫ₗ z ⊠ₗ ids C (M ++ V) := by
    simpa only [sz,tz,sx,tx,ids_nil_tensor] using (swapSteps z x).symm
  have h₂ : y ⊠ₗ ids C V ≫ₗ ids C W ⊠ₗ t = ids C (J ++ M) ⊠ₗ t ≫ₗ y := by
    simpa only [sy,ty,st,tt,tensor_ids_nil] using (swapSteps y t).symm
  have h₃ : z ⊠ₗ ids C (M ++ V) ≫ₗ ids C (J ++ M) ⊠ₗ t =
      ids C M ⊠ₗ t ≫ₗ z ⊠ₗ ids C M := by
    simpa only [tensor_src,tensor_tgt,ids_src,ids_tgt,sz,tz,st,tt,List.nil_append,
      tensor_assoc,ids_tensor_ids,tensor_ids_nil] using (swapSteps (z ⊠ₗ ids C M) t).symm
  rw [h₂, ← comp_assoc _ _ _ (by simp [tz,sx]) (by simp [tx,st,sy,tt]),
    h₁, comp_assoc _ _ _ (by simp [tx,sz]) (by simp [tz,st,sy,tt]),
    ← comp_assoc (z ⊠ₗ ids C (M ++ V)) _ _ (by simp [tz,st]) (by simp [tt,sy]),
    h₃, comp_assoc _ _ _ (by simp [tt,sz]) (by simp [tz,sy])]

set_option maxHeartbeats 1600000 in
/-- With the dual in reverse order, the bent crossing of the whole word
is the bent crossing of the first part followed by that of the second. -/
theorem pinv_append (A B Ad Bd : List (Fin n)) (c cm c' : Fin n)
    (rcA rcB EA EB rkA rkB : GateValue C)
    (_scA : rcA.src = []) (tcA : rcA.tgt = A ++ Ad)
    (scB : rcB.src = []) (tcB : rcB.tgt = B ++ Bd)
    (seA : EA.src = Ad ++ [c]) (teA : EA.tgt = [cm] ++ Ad)
    (seB : EB.src = Bd ++ [cm]) (teB : EB.tgt = [c'] ++ Bd)
    (skA : rkA.src = Ad ++ A) (tkA : rkA.tgt = [])
    (skB : rkB.src = Bd ++ B) (_tkB : rkB.tgt = []) :
    pinv (A ++ B) c c'
      (rcA ≫ₗ ids C A ⊠ₗ rcB ⊠ₗ ids C Ad)
      (ids C Bd ⊠ₗ EA ≫ₗ EB ⊠ₗ ids C Ad)
      (ids C Bd ⊠ₗ rkA ⊠ₗ ids C B ≫ₗ rkB) =
    pinv A c cm rcA EA rkA ⊠ₗ ids C B ≫ₗ ids C A ⊠ₗ pinv B cm c' rcB EB rkB := by
  have hm := pinv_middle ((Ad ++ [c]) ++ A) (Ad ++ A) (B ++ Bd) [cm] ((B ++ [c']) ++ Bd)
    rcB (EA ⊠ₗ ids C A) (ids C B ⊠ₗ EB) rkA scB tcB (by simp [seA]) (by simp [teA])
      (by simp [seB]) (by simp [teB]) skA tkA
  have he := congrArg (fun v : GateValue C =>
    rcA ⊠ₗ ids C [c] ⊠ₗ ids C (A ++ B) ≫ₗ ids C A ⊠ₗ v ⊠ₗ ids C B ≫ₗ
      ids C (A ++ B) ⊠ₗ ids C [c'] ⊠ₗ rkB) hm
  simp (disch := simp (config := { maxDischargeDepth := 32 }) [tcA,scB,tcB,seA,teA,seB,teB,skA,tkA,skB])
    only [pinv, ids_tensor_ids, steps_tensor_ids, ids_tensor_steps, comp_assoc] at he ⊢
  simp only [← ids_tensor_ids, tensor_assoc] at he ⊢
  exact he


end GateValue
end SymPlGH.Paper.StepsDiscs
