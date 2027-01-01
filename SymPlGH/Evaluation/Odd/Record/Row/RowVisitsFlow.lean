module

public import SymPlGH.Evaluation.Odd.Record.Even.EvenWalkSpecL
public import SymPlGH.Evaluation.Odd.Record.Row.RowNodes

/-!
# The flow conditions of the walk at the lifts at the nodes reached from the root

Lemmas 14.34 and 14.36, read in the labelled frame of Lemma 13.25.

The flow condition `FlowIL` of the walk at the lifts at the root passes to every node reached from the root
(`RowVisits`): at such a node it holds at a state and a selected word which, moved by the label of the state at the left
lift of the input of the node, is the input selection of the node (`rowVisits_flowIL`). The arms of a composite read
the input and the output of the first arm, the arms of a tensor product the parts of the input, as the walk does; only
the laws of the moves of the selected words and the permutations of the inputs of composites and tensor products are
used, the second arm of a composite reading the output of the first on the input moved by `1` as the walk reads it
(`hrel`). So a condition of the walk at the caps holds at the input of every cap reached from the root
(`rowVisits_cap_of_flowIL`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record.EvenProg

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct (CExpr)

section Flow

variable {L : ExactFieldPresentation} {R : RecordDatum L} {n : ℕ} {S : CouponSignature n} {H : Type} [Group H]
  {readers : Fin n → ℕ} {d : ℕ} {code : R.Perms ↪ Fin d} {act : H → R.Perms → R.Perms} {inProgram outP : CExpr S → H}
  {ws : SymPlGH.Record.Direct.WordProgram}
  {mv : R.Perms → H → List (Σ a : Fin n, Fin (readers a)) → List (Σ a : Fin n, Fin (readers a))}
  {Z : Type} {AL : Z → LiftSelAlg n readers R.Perms H mv}
  {HoutL : (z : Z) → CExpr S → List (Fin d) → ℕ → H → (AL z).Sel → (AL z).Sel}
  {carries : Fin S.coupons → Bool} {isIslandC : CExpr S → Bool} {z : Z}
  {C : CExpr S → List (Fin d) → ℕ → H → R.Perms → H → (AL z).Sel → Prop}
  {C' : CExpr S → List (Fin d) → ℕ → H → (AL z).Sel → Prop} {lift : Fin n → H}

/-- **The flow condition of the walk at the lifts holds at every node reached from the root** (Lemmas 14.36 and 13.25):
from the flow condition at the root at a state and a selected word moving to the input selection of the root, at every
node reached from the root there are a state and a selected word moving to the input selection of the node by the label
of the state at the left lift of its input, at which the flow condition holds. -/
theorem rowVisits_flowIL (hinC : ∀ f g, inProgram (.comp f g) = inProgram f) (hinT : ∀ f g, inProgram (.tensor f g) = inProgram g * inProgram f)
    (hact1 : ∀ t, act t 1 = 1)
    (take_move : ∀ k g l σ, (AL z).take k ((AL z).move g l σ) = (AL z).move g l ((AL z).take k σ))
    (drop_move : ∀ k g l σ, (AL z).drop k ((AL z).move g l σ) =
      (AL z).move g (wordPerm lift ((((AL z).den σ).take k).map Sigma.fst) * l) ((AL z).drop k σ))
    (move_move_lift : ∀ a b l l' σ, (AL z).move a l' ((AL z).move b l σ) = (AL z).move (a * act (l'⁻¹ * l) b) l' σ)
    (hact' : ∀ g, act 1 g = g)
    (hrel : ∀ (f g : CExpr S) (y : List (Fin d)) (off : ℕ) (ρ : H) (h : R.Perms) (t : H) (σ : (AL z).Sel),
      isIslandC (.comp f g) = false → occReadNode carries f g = false →
      FlowIL code act inProgram outP ws (AL z) (HoutL z) carries isIslandC C C' lift (.comp f g) y off ρ h t σ →
      (AL z).move 1 (permLift (inProgram g) ρ) (outOL code act inProgram outP ws (AL z) (HoutL z) f (y.take (nVars f)) off ρ
        ((AL z).move h (permLift (inProgram f) ρ) σ)) =
        outOL code act inProgram outP ws (AL z) (HoutL z) f (y.take (nVars f)) off ρ ((AL z).move h (permLift (inProgram f) ρ) σ))
    {v₀ : RowVisit S H Z (fun z => (AL z).Sel) d} {h₀ : R.Perms} {s₀ : H} {σ₀ : (AL z).Sel}
    (hmv₀ : (AL z).move h₀ (permLift (inProgram v₀.node) v₀.ρ) σ₀ = v₀.σ z)
    (hfl₀ : FlowIL code act inProgram outP ws (AL z) (HoutL z) carries isIslandC C C' lift v₀.node (v₀.y z) v₀.off v₀.ρ h₀
      s₀ σ₀)
    {v : RowVisit S H Z (fun z => (AL z).Sel) d}
    (hv : RowVisits code act inProgram outP ws AL HoutL carries isIslandC v₀ v) :
    ∃ (h : R.Perms) (s : H) (σ : (AL z).Sel), (AL z).move h (permLift (inProgram v.node) v.ρ) σ = v.σ z ∧
      FlowIL code act inProgram outP ws (AL z) (HoutL z) carries isIslandC C C' lift v.node (v.y z) v.off v.ρ h s σ := by
  induction hv with
  | root => exact ⟨h₀, s₀, σ₀, hmv₀, hfl₀⟩
  | @compL u f g _ hn hi ih =>
      obtain ⟨h, s, σ, hmv, hfl⟩ := ih
      rw [hn] at hmv hfl
      have hI : isIslandC (.comp f g) = false := (Bool.or_eq_false_iff.mp hi).1
      have hO : occReadNode carries f g = false := (Bool.or_eq_false_iff.mp hi).2
      simp only [FlowIL, hI, hO, Bool.false_eq_true, ↓reduceIte] at hfl
      refine ⟨h, s, σ, ?_, hfl.1⟩
      show (AL z).move h (permLift (inProgram f) u.ρ) σ = u.σ z
      rw [← hinC f g]
      exact hmv
  | @compR u f g _ hn hi ih =>
      obtain ⟨h, s, σ, hmv, hfl⟩ := ih
      rw [hn] at hmv hfl
      have hI : isIslandC (.comp f g) = false := (Bool.or_eq_false_iff.mp hi).1
      have hO : occReadNode carries f g = false := (Bool.or_eq_false_iff.mp hi).2
      have hr := hrel f g (u.y z) u.off u.ρ h s σ hI hO hfl
      simp only [FlowIL, hI, hO, Bool.false_eq_true, ↓reduceIte] at hfl
      refine ⟨1, 1, _, ?_, hfl.2⟩
      show (AL z).move 1 (permLift (inProgram g) u.ρ) _ = outOL code act inProgram outP ws (AL z) (HoutL z) f
        ((u.y z).take (nVars f)) u.off u.ρ ((AL z).move 1 (permLift (inProgram f) u.ρ) (u.σ z))
      rw [← hmv, hinC f g, move_move_lift, inv_mul_cancel, hact', one_mul]
      exact hr
  | @tensorL u f g _ hn ih =>
      obtain ⟨h, s, σ, hmv, hfl⟩ := ih
      rw [hn] at hmv hfl
      simp only [FlowIL] at hfl
      refine ⟨_, _, _, ?_, hfl.2.1⟩
      show (AL z).move _ (permLift (inProgram f) (permLift (outP g) u.ρ)) _ =
        (AL z).move (topCL code act inProgram outP g ((u.y z).drop (nVars f)) u.ρ *
          act (permTwist (inProgram g) (outP g) u.ρ) 1) (permLift (inProgram f) (permLift (outP g) u.ρ))
            ((AL z).take (inLen ws f) (u.σ z))
      rw [hact1, mul_one, ← hmv, take_move, move_move_lift, hinT f g, permLift_twist_tensor]
  | @tensorR u f g _ hn ih =>
      obtain ⟨h, s, σ, hmv, hfl⟩ := ih
      rw [hn] at hmv hfl
      simp only [FlowIL] at hfl
      refine ⟨h, s, _, ?_, hfl.2.2⟩
      show (AL z).move h (permLift (inProgram g) u.ρ) _ = (AL z).drop (inLen ws f) (u.σ z)
      rw [← hmv, drop_move, hfl.1, hinT f g, permLift_drop_tensor]

/-- **A condition of the walk at the caps holds at the input of every cap reached from the root**
(Lemma 14.37): where the
flow condition of the walk at the root holds, a condition `P` implied at a cap by `C`, on the selected word moved by
the label of the state at the left lift of the input of the cap, holds at the input selection of every cap reached from
the root (`rowVisits_flowIL`). -/
theorem rowVisits_cap_of_flowIL (hinC : ∀ f g, inProgram (.comp f g) = inProgram f)
    (hinT : ∀ f g, inProgram (.tensor f g) = inProgram g * inProgram f) (hact1 : ∀ t, act t 1 = 1)
    (take_move : ∀ k g l σ, (AL z).take k ((AL z).move g l σ) = (AL z).move g l ((AL z).take k σ))
    (drop_move : ∀ k g l σ, (AL z).drop k ((AL z).move g l σ) =
      (AL z).move g (wordPerm lift ((((AL z).den σ).take k).map Sigma.fst) * l) ((AL z).drop k σ))
    (move_move_lift : ∀ a b l l' σ, (AL z).move a l' ((AL z).move b l σ) = (AL z).move (a * act (l'⁻¹ * l) b) l' σ)
    (hact' : ∀ g, act 1 g = g)
    (hrel : ∀ (f g : CExpr S) (y : List (Fin d)) (off : ℕ) (ρ : H) (h : R.Perms) (t : H) (σ : (AL z).Sel),
      isIslandC (.comp f g) = false → occReadNode carries f g = false →
      FlowIL code act inProgram outP ws (AL z) (HoutL z) carries isIslandC C C' lift (.comp f g) y off ρ h t σ →
      (AL z).move 1 (permLift (inProgram g) ρ) (outOL code act inProgram outP ws (AL z) (HoutL z) f (y.take (nVars f)) off ρ
        ((AL z).move h (permLift (inProgram f) ρ) σ)) =
        outOL code act inProgram outP ws (AL z) (HoutL z) f (y.take (nVars f)) off ρ ((AL z).move h (permLift (inProgram f) ρ) σ))
    {v₀ : RowVisit S H Z (fun z => (AL z).Sel) d} {h₀ : R.Perms} {s₀ : H} {σ₀ : (AL z).Sel}
    (hmv₀ : (AL z).move h₀ (permLift (inProgram v₀.node) v₀.ρ) σ₀ = v₀.σ z)
    (hfl₀ : FlowIL code act inProgram outP ws (AL z) (HoutL z) carries isIslandC C C' lift v₀.node (v₀.y z) v₀.off v₀.ρ h₀
      s₀ σ₀)
    (P : (ℕ × Bool) → ℕ → H → (AL z).Sel → Prop)
    (hC : ∀ w y' off ρ h t σ, C (.cap w) y' off ρ h t σ → P w off ρ ((AL z).move h (permLift (inProgram (.cap w)) ρ) σ))
    {v : RowVisit S H Z (fun z => (AL z).Sel) d}
    (hv : RowVisits code act inProgram outP ws AL HoutL carries isIslandC v₀ v) {w : ℕ × Bool} (hn : v.node = .cap w) :
    P w v.off v.ρ (v.σ z) := by
  obtain ⟨h, s, σ, hmv, hfl⟩ := rowVisits_flowIL hinC hinT hact1 take_move drop_move move_move_lift hact' hrel hmv₀
    hfl₀ hv
  rw [hn] at hmv hfl
  rw [← hmv]
  exact hC w _ _ _ _ _ _ hfl

/-- **A node reached from the root reads the oracle inside the root**: its word nodes end within those of the root. -/
theorem rowVisits_off_add_nWord_le {v₀ v : RowVisit S H Z (fun z => (AL z).Sel) d}
    (hv : RowVisits code act inProgram outP ws AL HoutL carries isIslandC v₀ v) :
    v.off + nWord v.node ≤ v₀.off + nWord v₀.node := by
  induction hv with
  | root => exact le_rfl
  | @compL u f g _ hn _ ih =>
      rw [hn] at ih
      simp only [nWord] at ih
      show u.off + nWord f ≤ _
      omega
  | @compR u f g _ hn _ ih =>
      rw [hn] at ih
      simp only [nWord] at ih
      show u.off + nWord f + nWord g ≤ _
      omega
  | @tensorL u f g _ hn ih =>
      rw [hn] at ih
      simp only [nWord] at ih
      show u.off + nWord f ≤ _
      omega
  | @tensorR u f g _ hn ih =>
      rw [hn] at ih
      simp only [nWord] at ih
      show u.off + nWord f + nWord g ≤ _
      omega

/-- **A cap reached from the root reads the oracle below the word nodes of the root.** -/
theorem rowVisits_cap_off_lt {v₀ v : RowVisit S H Z (fun z => (AL z).Sel) d}
    (hv : RowVisits code act inProgram outP ws AL HoutL carries isIslandC v₀ v) {w : ℕ × Bool} (hn : v.node = .cap w) :
    v.off < v₀.off + nWord v₀.node := by
  have h := rowVisits_off_add_nWord_le hv
  rw [hn] at h
  simp only [nWord] at h
  omega

end Flow

end SymPlGH.Evaluation.Odd.Record.EvenProg
