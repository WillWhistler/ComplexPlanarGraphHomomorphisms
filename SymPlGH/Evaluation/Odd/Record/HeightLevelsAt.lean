module

public import SymPlGH.Evaluation.Odd.Record.FamLevels
public import SymPlGH.Evaluation.Odd.Record.HeightFamilyAt

/-!
# The coordinate bounds of the families of a node at the levels of its halves, at a member

Theorem 15.20 (every saved basis column is one ambient projected coordinate, which gives polynomial
height **directly** for all these matrix elements, including ones at intermediate intervals), Section 15,
and the proof of Lemma 15.24.

At a member `C` of the phase calculation over an abstract action, on a word of read pieces, the bounds of
`HeightFamilyAt` read at a level `σ` at least the length of the word (a node of a tree of intervals with empty leaves or
one-child joins may have a word shorter than its number of leaves): with the actions of the class three-cycles keys
of level `σ`, `𝔇 v` is padded to `σ + 3` factors (`PhaseComp.matBound_corner_mul_level`), and the family of a join is
bounded at the sum of the levels of its halves when those of its halves are bounded at their levels
(`PhaseComp.famBounded_join_level`): one join costs `O(σ²)` bits and `Kf σ₁³ + Kf σ₂³ + O(σ²) ≤ Kf (σ₁ + σ₂)³`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix Equiv
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Statement
open RecordDatum JoinAlg JoinCore
open scoped BigOperators

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

namespace PhaseComp

open VerificationData (classThreeCycles cycleList cycleList_spec)
open VerShared (matBound_chainOn)
open VerShared (opCoords classAverageOp permOp classPerms mem_classPerms one_mem_classPerms chainOn blockAverageOp
  candFam)
open _root_.SymPlGH.Evaluation.Odd.Record.Height (MatBound keyDen keyNum KeyBounded sDen sNum sDen_pos FamBounded
  famConst heightBase two_le_heightBase pow_heightBase_le sDen_le_heightBase card_le_heightBase dim_le_heightBase
  sNum_le_heightBase card_classPerms_le keyDen_le_heightBase keyNum_le_heightBase card_reg_wordIdx_le den_join_le
  num_join_le join_le_two_pow)

variable {V : VerShared R laws} {A : PhaseAction V} {C : PhaseComp A}

/-- **`𝔇 v` for a bounded `v` with the keys of a level `σ` at least the length of the word**, on a word of read
pieces: the products of the actions of the class three-cycles padded to `σ + 3` factors. -/
theorem matBound_corner_mul_level (hAL : C.ActionLaws) (U : List (Fin V.pieces)) (hU : C.LiveWord U) {Cl : Type}
    [Fintype Cl] [DecidableEq Cl] (cls : Fin U.length → Cl) (hcls : ∀ i j, cls i = cls j → U.get i = U.get j)
    (D : C.NMor [] U) (hD : D.ω = opCoords U (V.classAverageOp U cls)) {c₀ : Perm (Fin U.length)}
    (hc₀ : c₀ ∈ classThreeCycles cls) {D₀ B₀ T σ : ℕ} (hσ : U.length ≤ σ)
    (htest : ∀ g ∈ classThreeCycles cls, KeyBounded D₀ B₀ T σ (stateMat U (classCycleState C U cls hcls g)))
    {k : Type} {vD vB : ℕ} {v : Matrix (R.Reg × WordIdx R.letterDim (U.map V.base)) k L.K}
    (hv : MatBound (recPres L) vD vB v) :
    MatBound (recPres L)
      (keyDen L D₀ σ ^ (σ + 3) * sDen (recPres L) ^ (σ + 3) * vD * (V.classPerms U cls).card)
      ((V.classPerms U cls).card * (((Fintype.card (R.Reg × WordIdx R.letterDim (U.map V.base)) *
        ((recPres L).dimension * (recPres L).dimension * keyNum L B₀ T σ * sNum (recPres L)) + 1) *
        keyDen L D₀ σ * sDen (recPres L)) ^ (σ + 3) * vB))
      (stateMat U D * v) := by
  classical
  have hkD : 0 < keyDen L D₀ σ := (htest c₀ hc₀).pos
  have hG : 0 < (V.classPerms U cls).card := Finset.card_pos.mpr ⟨1, one_mem_classPerms U cls⟩
  rw [stateMat_corner_eq_sum hAL U hU cls hcls D hD hc₀, Matrix.smul_mul, Matrix.sum_mul]
  refine Height.MatBound.natInv_smul (Height.MatBound.sum _ _ (Nat.mul_pos (Nat.mul_pos (Nat.pow_pos hkD)
    (Nat.pow_pos (sDen_pos _))) hv.pos) fun τ hτ => ?_) _ hG
  obtain ⟨-, hlen, hmem, -⟩ := cycleList_spec cls hc₀ ((mem_classPerms U cls τ).mp hτ)
  have hl := Height.MatBound.listProd_mul (P := recPres L) (kD := keyDen L D₀ σ) (kB := keyNum L B₀ T σ)
    ((cycleList cls c₀ τ).map fun g => stateMat U (classCycleState C U cls hcls g)) v
    (fun W hW => by
      obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hW
      exact htest g (hmem g hg)) hv
  rw [List.length_map] at hl
  exact hl.pad (hlen.trans (by omega)) hkD (sDen_pos _)

/-- **The family of a join is bounded at the sum of the levels of its halves** (Section 15), on a word of read
pieces, when the families of the halves are the families of their nodes and bounded at their levels, the levels at
least `1` with sum at least the length of the word, and the actions of the class three-cycles are keys of the sum of
the levels. The family is any family of projected candidates. -/
theorem famBounded_join_level (hAL : C.ActionLaws) (A₁ B₁ : List (Fin V.pieces)) (hU : C.LiveWord (A₁ ++ B₁))
    {σ₁ σ₂ : ℕ} (hl₁ : 1 ≤ σ₁) (hl₂ : 1 ≤ σ₂) (hσ : (A₁ ++ B₁).length ≤ σ₁ + σ₂) {Cl : Type} [Fintype Cl]
    [DecidableEq Cl] (cls : Fin (A₁ ++ B₁).length → Cl)
    (hcls : ∀ i j, cls i = cls j → (A₁ ++ B₁).get i = (A₁ ++ B₁).get j)
    (D : C.NMor [] (A₁ ++ B₁)) (hD : D.ω = opCoords (A₁ ++ B₁) (V.classAverageOp (A₁ ++ B₁) cls))
    (y : C.NMor [] (A₁ ++ B₁)) (hy : y.ω = opCoords (A₁ ++ B₁) (blockAverageOp A₁ B₁ cls))
    (𝔇₁ : Matrix (R.Reg × WordIdx R.letterDim (A₁.map V.base)) (R.Reg × WordIdx R.letterDim (A₁.map V.base)) L.K)
    (𝔇₂ : Matrix (R.Reg × WordIdx R.letterDim (B₁.map V.base)) (R.Reg × WordIdx R.letterDim (B₁.map V.base)) L.K)
    (hjoin : ∀ X₁ X₂, R.RightLinVec laws X₁ → R.RightLinVec laws X₂ →
      stateMat (A₁ ++ B₁) y * chainOn A₁ B₁ X₁ X₂ = chainOn A₁ B₁ (𝔇₁ * X₁) (𝔇₂ * X₂))
    {n₁ n₂ : ℕ} (f₁ : Fin n₁ → Matrix (R.Reg × WordIdx R.letterDim (A₁.map V.base)) (R.Reg × Unit) L.K)
    (f₂ : Fin n₂ → Matrix (R.Reg × WordIdx R.letterDim (B₁.map V.base)) (R.Reg × Unit) L.K)
    (hf₁ : IsNodeFamily laws 𝔇₁ f₁) (hf₂ : IsNodeFamily laws 𝔇₂ f₂)
    {Kf D₀ B₀ T dmax : ℕ} (hdmax : ∀ a, R.letterDim a ≤ dmax) (hKf : famConst L R D₀ B₀ T dmax ≤ Kf)
    (hb₁ : FamBounded Kf σ₁ f₁) (hb₂ : FamBounded Kf σ₂ f₂)
    (htest : ∀ g ∈ classThreeCycles cls, ∀ S : C.NMor [] (A₁ ++ B₁),
      S.ω = opCoords (A₁ ++ B₁) (V.permOp (A₁ ++ B₁) g) → KeyBounded D₀ B₀ T (σ₁ + σ₂) (stateMat (A₁ ++ B₁) S))
    {k : ℕ} (g : Fin k → Matrix (R.Reg × WordIdx R.letterDim ((A₁ ++ B₁).map V.base)) (R.Reg × Unit) L.K)
    (hg : ∀ s, ∃ α, g s = stateMat (A₁ ++ B₁) D * candFam A₁ B₁ f₁ f₂ α) :
    FamBounded Kf (σ₁ + σ₂) g := by
  classical
  obtain ⟨D₁, B₁', hm₁, hD₁, hD₁le, hB₁le⟩ := hb₁
  obtain ⟨D₂, B₂, hm₂, hD₂, hD₂le, hB₂le⟩ := hb₂
  set M := heightBase L R D₀ B₀ T dmax with hMdef
  have hM2 : 2 ≤ M := two_le_heightBase
  have hMm : ∀ e, M ^ e ≤ 2 ^ (Nat.size M * e) := pow_heightBase_le
  have hKf' : 30 * Nat.size M ≤ Kf := hKf
  have hσ2 : 2 ≤ σ₁ + σ₂ := by omega
  have hc : ∀ α, MatBound (recPres L) (D₁ * D₂ * sDen (recPres L))
      (Fintype.card R.Reg * ((recPres L).dimension * (recPres L).dimension * B₁' * B₂ * sNum (recPres L)))
      (candFam A₁ B₁ f₁ f₂ α) := fun α => matBound_chainOn A₁ B₁ (hm₁ _) (hm₂ _)
  have hs : sDen (recPres L) ≤ M := sDen_le_heightBase
  have hconst : Fintype.card R.Reg * ((recPres L).dimension * (recPres L).dimension) * sNum (recPres L) ≤ M ^ 4 := by
    calc Fintype.card R.Reg * ((recPres L).dimension * (recPres L).dimension) * sNum (recPres L) ≤ M * (M * M) * M :=
          Nat.mul_le_mul (Nat.mul_le_mul card_le_heightBase (Nat.mul_le_mul dim_le_heightBase dim_le_heightBase))
            sNum_le_heightBase
      _ = M ^ 4 := by ring
  have hvB : Fintype.card R.Reg * ((recPres L).dimension * (recPres L).dimension * B₁' * B₂ * sNum (recPres L)) ≤
      M ^ 4 * (B₁' * B₂) := by
    calc Fintype.card R.Reg * ((recPres L).dimension * (recPres L).dimension * B₁' * B₂ * sNum (recPres L))
        = Fintype.card R.Reg * ((recPres L).dimension * (recPres L).dimension) * sNum (recPres L) * (B₁' * B₂) := by
          ring
      _ ≤ M ^ 4 * (B₁' * B₂) := Nat.mul_le_mul_right _ hconst
  have hvD : D₁ * D₂ * sDen (recPres L) ≤ M * (D₁ * D₂) := by
    rw [mul_comm M]; exact Nat.mul_le_mul_left _ hs
  have hpow : ∀ {a b : ℕ}, a ≤ b → M ^ a ≤ M ^ b := fun h => Nat.pow_le_pow_right (by omega) h
  by_cases h3 : ∃ c₀, c₀ ∈ classThreeCycles cls
  · obtain ⟨c₀, hc₀⟩ := h3
    have htest' : ∀ g ∈ classThreeCycles cls,
        KeyBounded D₀ B₀ T (σ₁ + σ₂) (stateMat (A₁ ++ B₁) (classCycleState C (A₁ ++ B₁) cls hcls g)) :=
      fun g hg => htest g hg _ (classCycleState_ω (A₁ ++ B₁) cls hcls hU hg)
    have hfam := fun α => matBound_corner_mul_level hAL (A₁ ++ B₁) hU cls hcls D hD hc₀ hσ htest' (hc α)
    have hD0 : 0 < keyDen L D₀ (σ₁ + σ₂) ^ (σ₁ + σ₂ + 3) * sDen (recPres L) ^ (σ₁ + σ₂ + 3) *
        (D₁ * D₂ * sDen (recPres L)) * (V.classPerms (A₁ ++ B₁) cls).card :=
      Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.pow_pos (htest' c₀ hc₀).pos) (Nat.pow_pos (sDen_pos _)))
        (Nat.mul_pos (Nat.mul_pos hD₁ hD₂) (sDen_pos _))) (Finset.card_pos.mpr ⟨1, one_mem_classPerms _ cls⟩)
    have hG : (V.classPerms (A₁ ++ B₁) cls).card ≤ M ^ ((σ₁ + σ₂) * (σ₁ + σ₂)) :=
      (card_classPerms_le (A₁ ++ B₁) cls hM2).trans (hpow (Nat.mul_le_mul hσ hσ))
    have hkD : keyDen L D₀ (σ₁ + σ₂) ≤ M ^ (2 * (σ₁ + σ₂)) := keyDen_le_heightBase _
    have hX : Fintype.card (R.Reg × WordIdx R.letterDim ((A₁ ++ B₁).map V.base)) *
        ((recPres L).dimension * (recPres L).dimension * keyNum L B₀ T (σ₁ + σ₂) * sNum (recPres L)) ≤
        M ^ (6 * (σ₁ + σ₂) + 4) := by
      have hcard := card_reg_wordIdx_le (L := L) (R := R) (D₀ := D₀) (B₀ := B₀) (T := T) hdmax
        ((A₁ ++ B₁).map V.base)
      rw [List.length_map] at hcard
      have hcard' := hcard.trans (hpow (Nat.succ_le_succ hσ))
      have hkB : keyNum L B₀ T (σ₁ + σ₂) ≤ M ^ (5 * (σ₁ + σ₂)) := keyNum_le_heightBase _
      calc Fintype.card (R.Reg × WordIdx R.letterDim ((A₁ ++ B₁).map V.base)) *
            ((recPres L).dimension * (recPres L).dimension * keyNum L B₀ T (σ₁ + σ₂) * sNum (recPres L))
          ≤ M ^ (σ₁ + σ₂ + 1) * (M * M * M ^ (5 * (σ₁ + σ₂)) * M) :=
            Nat.mul_le_mul hcard' (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul dim_le_heightBase
              dim_le_heightBase) hkB) sNum_le_heightBase)
        _ = M ^ (6 * (σ₁ + σ₂) + 4) := by ring
    refine ⟨_, _, fun s => by obtain ⟨α, hα⟩ := hg s; rw [hα]; exact hfam α, hD0, ?_, ?_⟩
    · calc _ ≤ M ^ (30 * (σ₁ + σ₂) ^ 2) * (D₁ * D₂) := den_join_le hM2 hkD hs hvD hG (by omega)
        _ ≤ 2 ^ (Kf * (σ₁ + σ₂) ^ 3) := join_le_two_pow hMm hKf' hl₁ hl₂ hD₁le hD₂le
    · calc _ ≤ M ^ (30 * (σ₁ + σ₂) ^ 2) * (B₁' * B₂) := num_join_le hM2 hX hkD hs hvB hG hσ2
        _ ≤ 2 ^ (Kf * (σ₁ + σ₂) ^ 3) := join_le_two_pow hMm hKf' hl₁ hl₂ hB₁le hB₂le
  · push Not at h3
    have hfam : ∀ α, stateMat (A₁ ++ B₁) D * candFam A₁ B₁ f₁ f₂ α = candFam A₁ B₁ f₁ f₂ α := fun α =>
      stateMat_mul_chainOn_of_no_cycles A₁ B₁ cls hcls h3 D hD y hy 𝔇₁ 𝔇₂ hjoin (hf₁.1 _) (hf₂.1 _)
    refine ⟨_, _, fun s => by obtain ⟨α, hα⟩ := hg s; rw [hα, hfam α]; exact hc α,
      Nat.mul_pos (Nat.mul_pos hD₁ hD₂) (sDen_pos _), ?_, ?_⟩
    · calc D₁ * D₂ * sDen (recPres L) ≤ M * (D₁ * D₂) := hvD
        _ ≤ M ^ (30 * (σ₁ + σ₂) ^ 2) * (D₁ * D₂) :=
          Nat.mul_le_mul_right _ ((pow_one M).symm.le.trans (hpow (by nlinarith)))
        _ ≤ 2 ^ (Kf * (σ₁ + σ₂) ^ 3) := join_le_two_pow hMm hKf' hl₁ hl₂ hD₁le hD₂le
    · calc Fintype.card R.Reg * ((recPres L).dimension * (recPres L).dimension * B₁' * B₂ * sNum (recPres L))
          ≤ M ^ 4 * (B₁' * B₂) := hvB
        _ ≤ M ^ (30 * (σ₁ + σ₂) ^ 2) * (B₁' * B₂) := Nat.mul_le_mul_right _ (hpow (by nlinarith))
        _ ≤ 2 ^ (Kf * (σ₁ + σ₂) ^ 3) := join_le_two_pow hMm hKf' hl₁ hl₂ hB₁le hB₂le

end PhaseComp

end SymPlGH.Evaluation.Odd.Record
