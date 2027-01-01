module

public import SymPlGH.Evaluation.Odd.Record.HeightFamily
public import SymPlGH.Evaluation.Odd.Record.FoldAssembly

/-!
# The coordinate bound of the families of a tree of intervals at the levels of its subtrees

Theorem 15.20 (every saved basis column is one ambient projected coordinate, which gives polynomial
height **directly** for all these matrix elements, including ones at intermediate intervals), Section 15,
and the proof of Lemma 15.24.

On a tree of intervals with empty leaves and joins with one child the word of a node may be shorter than its number of
leaves, and either half of a join may be empty. The bounds of `HeightFamily` are read at a level `σ` at least the
length of the word: with the actions of the class three-cycles keys of level `σ`, `𝔇 v` is padded to `σ + 3` factors
(`matBound_corner_mul_level`), and the family of a join is bounded at the sum of the levels of its halves when those of
its halves are bounded at their levels (`famBounded_join_level`). Along a valid tree whose keys at every join are keys
of the level of its number of leaves (`FoldTree.KeysAt`) and whose leaves carry bounded families with bounded labels
(`FoldTree.LeavesAt`), the family of the root is bounded at the number of leaves of the tree, and the entries of its
labels are those of the labels of the leaves (`foldTree_eval_bounded`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix Equiv
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Statement
open RecordDatum VerificationData JoinAlg JoinCore JoinProg
open VerShared (FoldTree matBound_chainOn)
open VerShared (blockAverageOp candFam chainOn classAverageOp classPerms clsL clsL_refines clsR clsR_refines
  mem_classPerms one_mem_classPerms opCoords permOp)
open scoped BigOperators

namespace Height

section Levels

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {V : VerificationData R laws}

/-- **`𝔇 v` for a bounded `v` with the keys of a level `σ` at least the length of the word**: the products of the
actions of the class three-cycles padded to `σ + 3` factors. -/
theorem matBound_corner_mul_level (hM : V.ActMul) (U : List (Fin V.pieces)) {C : Type} [Fintype C] [DecidableEq C]
    (cls : Fin U.length → C) (hcls : ∀ i j, cls i = cls j → U.get i = U.get j) (D : V.NMor [] U)
    (hD : D.ω = opCoords U (V.classAverageOp U cls)) {c₀ : Perm (Fin U.length)} (hc₀ : c₀ ∈ classThreeCycles cls)
    {D₀ B₀ T σ : ℕ} (hσ : U.length ≤ σ)
    (htest : ∀ g ∈ classThreeCycles cls, KeyBounded D₀ B₀ T σ (V.stateMat U (classCycleState V U cls hcls g)))
    {k : Type} {vD vB : ℕ} {v : Matrix (R.Reg × WordIdx R.letterDim (U.map V.base)) k L.K}
    (hv : MatBound (recPres L) vD vB v) :
    MatBound (recPres L)
      (keyDen L D₀ σ ^ (σ + 3) * sDen (recPres L) ^ (σ + 3) * vD * (V.classPerms U cls).card)
      ((V.classPerms U cls).card * (((Fintype.card (R.Reg × WordIdx R.letterDim (U.map V.base)) *
        ((recPres L).dimension * (recPres L).dimension * keyNum L B₀ T σ * sNum (recPres L)) + 1) *
        keyDen L D₀ σ * sDen (recPres L)) ^ (σ + 3) * vB))
      (V.stateMat U D * v) := by
  classical
  have hkD : 0 < keyDen L D₀ σ := (htest c₀ hc₀).pos
  have hG : 0 < (V.classPerms U cls).card := Finset.card_pos.mpr ⟨1, one_mem_classPerms U cls⟩
  rw [stateMat_corner_eq_sum hM U cls hcls D hD hc₀, Matrix.smul_mul, Matrix.sum_mul]
  refine MatBound.natInv_smul (MatBound.sum _ _ (Nat.mul_pos (Nat.mul_pos (Nat.pow_pos hkD)
    (Nat.pow_pos (sDen_pos _))) hv.pos) fun τ hτ => ?_) _ hG
  obtain ⟨-, hlen, hmem, -⟩ := cycleList_spec cls hc₀ ((mem_classPerms U cls τ).mp hτ)
  have hl := MatBound.listProd_mul (P := recPres L) (kD := keyDen L D₀ σ) (kB := keyNum L B₀ T σ)
    ((cycleList cls c₀ τ).map fun g => V.stateMat U (classCycleState V U cls hcls g)) v
    (fun W hW => by
      obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hW
      exact htest g (hmem g hg)) hv
  rw [List.length_map] at hl
  exact hl.pad (hlen.trans (by omega)) hkD (sDen_pos _)

/-- **The family of a join is bounded at the sum of the levels of its halves** (Section 15), when the families of
the halves are fixed by their corners and bounded at their levels, the levels at least `1` with sum at least the length
of the word, and the actions of the class three-cycles are keys of the sum of the levels. The family is any family of
projected candidates. -/
theorem famBounded_join_level (hM : V.ActMul) (A B : List (Fin V.pieces)) {σ₁ σ₂ : ℕ} (hl₁ : 1 ≤ σ₁)
    (hl₂ : 1 ≤ σ₂) (hσ : (A ++ B).length ≤ σ₁ + σ₂) {C : Type} [Fintype C] [DecidableEq C]
    (cls : Fin (A ++ B).length → C) (hcls : ∀ i j, cls i = cls j → (A ++ B).get i = (A ++ B).get j)
    (D : V.NMor [] (A ++ B)) (hD : D.ω = opCoords (A ++ B) (V.classAverageOp (A ++ B) cls))
    (y : V.NMor [] (A ++ B)) (hy : y.ω = opCoords (A ++ B) (blockAverageOp A B cls))
    (𝔇₁ : Matrix (R.Reg × WordIdx R.letterDim (A.map V.base)) (R.Reg × WordIdx R.letterDim (A.map V.base)) L.K)
    (𝔇₂ : Matrix (R.Reg × WordIdx R.letterDim (B.map V.base)) (R.Reg × WordIdx R.letterDim (B.map V.base)) L.K)
    (hjoin : ∀ X₁ X₂, R.RightLinVec laws X₁ → R.RightLinVec laws X₂ →
      V.stateMat (A ++ B) y * chainOn A B X₁ X₂ = chainOn A B (𝔇₁ * X₁) (𝔇₂ * X₂))
    {n₁ n₂ : ℕ} (f₁ : Fin n₁ → Matrix (R.Reg × WordIdx R.letterDim (A.map V.base)) (R.Reg × Unit) L.K)
    (f₂ : Fin n₂ → Matrix (R.Reg × WordIdx R.letterDim (B.map V.base)) (R.Reg × Unit) L.K)
    (hf₁ : IsNodeFamily laws 𝔇₁ f₁) (hf₂ : IsNodeFamily laws 𝔇₂ f₂)
    {Kf D₀ B₀ T dmax : ℕ} (hdmax : ∀ a, R.letterDim a ≤ dmax) (hKf : famConst L R D₀ B₀ T dmax ≤ Kf)
    (hb₁ : FamBounded Kf σ₁ f₁) (hb₂ : FamBounded Kf σ₂ f₂)
    (htest : ∀ g ∈ classThreeCycles cls, ∀ S : V.NMor [] (A ++ B),
      S.ω = opCoords (A ++ B) (V.permOp (A ++ B) g) → KeyBounded D₀ B₀ T (σ₁ + σ₂) (V.stateMat (A ++ B) S))
    {k : ℕ} (g : Fin k → Matrix (R.Reg × WordIdx R.letterDim ((A ++ B).map V.base)) (R.Reg × Unit) L.K)
    (hg : ∀ s, ∃ α, g s = V.stateMat (A ++ B) D * candFam A B f₁ f₂ α) :
    FamBounded Kf (σ₁ + σ₂) g := by
  classical
  obtain ⟨D₁, B₁, hm₁, hD₁, hD₁le, hB₁le⟩ := hb₁
  obtain ⟨D₂, B₂, hm₂, hD₂, hD₂le, hB₂le⟩ := hb₂
  set M := heightBase L R D₀ B₀ T dmax with hMdef
  have hM2 : 2 ≤ M := two_le_heightBase
  have hMm : ∀ e, M ^ e ≤ 2 ^ (Nat.size M * e) := pow_heightBase_le
  have hKf' : 30 * Nat.size M ≤ Kf := hKf
  have hσ2 : 2 ≤ σ₁ + σ₂ := by omega
  have hc : ∀ α, MatBound (recPres L) (D₁ * D₂ * sDen (recPres L))
      (Fintype.card R.Reg * ((recPres L).dimension * (recPres L).dimension * B₁ * B₂ * sNum (recPres L)))
      (candFam A B f₁ f₂ α) := fun α => matBound_chainOn A B (hm₁ _) (hm₂ _)
  have hs : sDen (recPres L) ≤ M := sDen_le_heightBase
  have hconst : Fintype.card R.Reg * ((recPres L).dimension * (recPres L).dimension) * sNum (recPres L) ≤ M ^ 4 := by
    calc Fintype.card R.Reg * ((recPres L).dimension * (recPres L).dimension) * sNum (recPres L) ≤ M * (M * M) * M :=
          Nat.mul_le_mul (Nat.mul_le_mul card_le_heightBase (Nat.mul_le_mul dim_le_heightBase dim_le_heightBase))
            sNum_le_heightBase
      _ = M ^ 4 := by ring
  have hvB : Fintype.card R.Reg * ((recPres L).dimension * (recPres L).dimension * B₁ * B₂ * sNum (recPres L)) ≤
      M ^ 4 * (B₁ * B₂) := by
    calc Fintype.card R.Reg * ((recPres L).dimension * (recPres L).dimension * B₁ * B₂ * sNum (recPres L))
        = Fintype.card R.Reg * ((recPres L).dimension * (recPres L).dimension) * sNum (recPres L) * (B₁ * B₂) := by ring
      _ ≤ M ^ 4 * (B₁ * B₂) := Nat.mul_le_mul_right _ hconst
  have hvD : D₁ * D₂ * sDen (recPres L) ≤ M * (D₁ * D₂) := by
    rw [mul_comm M]; exact Nat.mul_le_mul_left _ hs
  have hpow : ∀ {a b : ℕ}, a ≤ b → M ^ a ≤ M ^ b := fun h => Nat.pow_le_pow_right (by omega) h
  by_cases h3 : ∃ c₀, c₀ ∈ classThreeCycles cls
  · obtain ⟨c₀, hc₀⟩ := h3
    have htest' : ∀ g ∈ classThreeCycles cls,
        KeyBounded D₀ B₀ T (σ₁ + σ₂) (V.stateMat (A ++ B) (classCycleState V (A ++ B) cls hcls g)) :=
      fun g hg => htest g hg _ (classCycleState_ω (A ++ B) cls hcls (liveWord_of_corner hcls hD) hg)
    have hfam := fun α => matBound_corner_mul_level hM (A ++ B) cls hcls D hD hc₀ hσ htest' (hc α)
    have hD0 : 0 < keyDen L D₀ (σ₁ + σ₂) ^ (σ₁ + σ₂ + 3) * sDen (recPres L) ^ (σ₁ + σ₂ + 3) *
        (D₁ * D₂ * sDen (recPres L)) * (V.classPerms (A ++ B) cls).card :=
      Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.pow_pos (htest' c₀ hc₀).pos) (Nat.pow_pos (sDen_pos _)))
        (Nat.mul_pos (Nat.mul_pos hD₁ hD₂) (sDen_pos _))) (Finset.card_pos.mpr ⟨1, one_mem_classPerms _ cls⟩)
    have hG : (V.classPerms (A ++ B) cls).card ≤ M ^ ((σ₁ + σ₂) * (σ₁ + σ₂)) :=
      (card_classPerms_le (A ++ B) cls hM2).trans (hpow (Nat.mul_le_mul hσ hσ))
    have hkD : keyDen L D₀ (σ₁ + σ₂) ≤ M ^ (2 * (σ₁ + σ₂)) := keyDen_le_heightBase _
    have hX : Fintype.card (R.Reg × WordIdx R.letterDim ((A ++ B).map V.base)) *
        ((recPres L).dimension * (recPres L).dimension * keyNum L B₀ T (σ₁ + σ₂) * sNum (recPres L)) ≤
        M ^ (6 * (σ₁ + σ₂) + 4) := by
      have hcard := card_reg_wordIdx_le (L := L) (R := R) (D₀ := D₀) (B₀ := B₀) (T := T) hdmax
        ((A ++ B).map V.base)
      rw [List.length_map] at hcard
      have hcard' := hcard.trans (hpow (Nat.succ_le_succ hσ))
      have hkB : keyNum L B₀ T (σ₁ + σ₂) ≤ M ^ (5 * (σ₁ + σ₂)) := keyNum_le_heightBase _
      calc Fintype.card (R.Reg × WordIdx R.letterDim ((A ++ B).map V.base)) *
            ((recPres L).dimension * (recPres L).dimension * keyNum L B₀ T (σ₁ + σ₂) * sNum (recPres L))
          ≤ M ^ (σ₁ + σ₂ + 1) * (M * M * M ^ (5 * (σ₁ + σ₂)) * M) :=
            Nat.mul_le_mul hcard' (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul dim_le_heightBase
              dim_le_heightBase) hkB) sNum_le_heightBase)
        _ = M ^ (6 * (σ₁ + σ₂) + 4) := by ring
    refine ⟨_, _, fun s => by obtain ⟨α, hα⟩ := hg s; rw [hα]; exact hfam α, hD0, ?_, ?_⟩
    · calc _ ≤ M ^ (30 * (σ₁ + σ₂) ^ 2) * (D₁ * D₂) := den_join_le hM2 hkD hs hvD hG (by omega)
        _ ≤ 2 ^ (Kf * (σ₁ + σ₂) ^ 3) := join_le_two_pow hMm hKf' hl₁ hl₂ hD₁le hD₂le
    · calc _ ≤ M ^ (30 * (σ₁ + σ₂) ^ 2) * (B₁ * B₂) := num_join_le hM2 hX hkD hs hvB hG hσ2
        _ ≤ 2 ^ (Kf * (σ₁ + σ₂) ^ 3) := join_le_two_pow hMm hKf' hl₁ hl₂ hB₁le hB₂le
  · push Not at h3
    have hfam : ∀ α, V.stateMat (A ++ B) D * candFam A B f₁ f₂ α = candFam A B f₁ f₂ α := fun α =>
      stateMat_mul_chainOn_of_no_cycles A B cls hcls h3 D hD y hy 𝔇₁ 𝔇₂ hjoin (hf₁.1 _) (hf₂.1 _)
    refine ⟨_, _, fun s => by obtain ⟨α, hα⟩ := hg s; rw [hα, hfam α]; exact hc α,
      Nat.mul_pos (Nat.mul_pos hD₁ hD₂) (sDen_pos _), ?_, ?_⟩
    · calc D₁ * D₂ * sDen (recPres L) ≤ M * (D₁ * D₂) := hvD
        _ ≤ M ^ (30 * (σ₁ + σ₂) ^ 2) * (D₁ * D₂) :=
          Nat.mul_le_mul_right _ ((pow_one M).symm.le.trans (hpow (by nlinarith)))
        _ ≤ 2 ^ (Kf * (σ₁ + σ₂) ^ 3) := join_le_two_pow hMm hKf' hl₁ hl₂ hD₁le hD₂le
    · calc Fintype.card R.Reg * ((recPres L).dimension * (recPres L).dimension * B₁ * B₂ * sNum (recPres L))
          ≤ M ^ 4 * (B₁ * B₂) := hvB
        _ ≤ M ^ (30 * (σ₁ + σ₂) ^ 2) * (B₁ * B₂) := Nat.mul_le_mul_right _ (hpow (by nlinarith))
        _ ≤ 2 ^ (Kf * (σ₁ + σ₂) ^ 3) := join_le_two_pow hMm hKf' hl₁ hl₂ hB₁le hB₂le

end Levels

end Height

namespace VerShared

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {V : VerShared R laws}

namespace FoldTree

/-- **The number of leaves of a tree with keys.** -/
def leafCount {U : List (Fin V.pieces)} (τ : V.FoldTree U) : ℕ := by
  induction τ with
  | leaf => exact 1
  | node _ _ _ _ _ _ _ _ nl nr => exact nl + nr

/-- The leaves of a join are those of its two subtrees. -/
theorem leafCount_node {A B : List (Fin V.pieces)} (l : V.FoldTree A) (r : V.FoldTree B)
    (ops : List (Matrix (R.Reg × WordIdx R.letterDim ((A ++ B).map V.base))
      (R.Reg × WordIdx R.letterDim ((A ++ B).map V.base)) L.K))
    (vops : List (Matrix (R.Reg × WordIdx R.letterDim ((A ++ B).map V.base)) (R.Reg × Unit) L.K))
    (sch : List (List Term)) (vsch : List (List (VTerm L.K))) (tests : List ℕ) (gram : ℕ) :
    (node l r ops vops sch vsch tests gram).leafCount = l.leafCount + r.leafCount := rfl

/-- Every tree has at least one leaf. -/
theorem one_le_leafCount {U : List (Fin V.pieces)} (τ : V.FoldTree U) : 1 ≤ τ.leafCount := by
  induction τ with
  | leaf => exact le_rfl
  | node l r _ _ _ _ _ _ ihl _ =>
    rw [leafCount_node]
    omega

/-- **The keys of every join of a tree are keys of the level of its number of leaves.** -/
def KeysAt (D₀ B₀ T : ℕ) {U : List (Fin V.pieces)} (τ : V.FoldTree U) : Prop := by
  induction τ with
  | leaf => exact True
  | node l r ops _ _ _ _ _ hl hr =>
    exact (∀ X ∈ ops, Height.KeyBounded D₀ B₀ T (l.leafCount + r.leafCount) X) ∧ hl ∧ hr

/-- A join has its keys at the levels of its leaves exactly when its own keys lie at the level of its number of leaves
and both subtrees have theirs. -/
theorem keysAt_node {D₀ B₀ T : ℕ} {A B : List (Fin V.pieces)} (l : V.FoldTree A) (r : V.FoldTree B)
    (ops : List (Matrix (R.Reg × WordIdx R.letterDim ((A ++ B).map V.base))
      (R.Reg × WordIdx R.letterDim ((A ++ B).map V.base)) L.K))
    (vops : List (Matrix (R.Reg × WordIdx R.letterDim ((A ++ B).map V.base)) (R.Reg × Unit) L.K))
    (sch : List (List Term)) (vsch : List (List (VTerm L.K))) (tests : List ℕ) (gram : ℕ) :
    (node l r ops vops sch vsch tests gram).KeysAt D₀ B₀ T ↔
      (∀ X ∈ ops, Height.KeyBounded D₀ B₀ T (l.leafCount + r.leafCount) X) ∧ l.KeysAt D₀ B₀ T ∧ r.KeysAt D₀ B₀ T :=
  Iff.rfl

/-- **Every leaf of a tree has a property of its word and its values.** -/
def LeavesAt (S : List (Fin V.pieces) → NodeVal L.K → Prop) {U : List (Fin V.pieces)} (τ : V.FoldTree U) :
    Prop := by
  induction τ with
  | leaf U x _ _ => exact S U x
  | node _ _ _ _ _ _ _ _ hl hr => exact hl ∧ hr

/-- A join has the property at its leaves exactly when both subtrees have it. -/
theorem leavesAt_node (S : List (Fin V.pieces) → NodeVal L.K → Prop) {A B : List (Fin V.pieces)}
    (l : V.FoldTree A) (r : V.FoldTree B)
    (ops : List (Matrix (R.Reg × WordIdx R.letterDim ((A ++ B).map V.base))
      (R.Reg × WordIdx R.letterDim ((A ++ B).map V.base)) L.K))
    (vops : List (Matrix (R.Reg × WordIdx R.letterDim ((A ++ B).map V.base)) (R.Reg × Unit) L.K))
    (sch : List (List Term)) (vsch : List (List (VTerm L.K))) (tests : List ℕ) (gram : ℕ) :
    (node l r ops vops sch vsch tests gram).LeavesAt S ↔ l.LeavesAt S ∧ r.LeavesAt S :=
  Iff.rfl

end FoldTree

end VerShared

namespace VerificationData
open VerShared (FoldTree)

open VerShared (classAverageOp clsL clsL_refines clsR clsR_refines opCoords)
variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {V : VerificationData R laws}

/-- **The family of the root of a valid tree is bounded at its number of leaves** (Section 15): as
`foldTree_eval`, when the keys of every join are keys of the level of its number of leaves and every leaf has at most
one piece, a family bounded at level `1` and labels with entries at most `cr` at every member; the labels of the root
then have entries at most `cr`, and the word has at most as many letters as the tree has leaves. -/
theorem foldTree_eval_bounded (Fam : VerFamily V.toLetters) (hcp : Fam.ClassParity) (hlt : Fam.LiveTransports)
    (hM : ∀ i, (V.memberOf Fam i).ActMul) (hA : ∀ i, (V.memberOf Fam i).ActAdj)
    (hJ : ∀ (i : Fam.ι) (A : List (Fin V.pieces)) (C : Type) [DecidableEq C] (cls : Fin A.length → C)
      (D : (V.memberOf Fam i).NMor [] A),
      D.ω = opCoords (V := (V.memberOf Fam i).toShared) A ((V.memberOf Fam i).classAverageOp A cls) →
        ocomp laws (pieceProj laws V.reader (Fam.F i).comp A) (act laws V.pass A D.1) = act laws V.pass A D.1)
    {C : Type} [Fintype C] [DecidableEq C] {Kf D₀ B₀ T dmax cr : ℕ} (hdmax : ∀ a, R.letterDim a ≤ dmax)
    (hKf : Height.famConst L R D₀ B₀ T dmax ≤ Kf) (S : List (Fin V.pieces) → NodeVal L.K → Prop)
    (hleaf : ∀ (i : Fam.ι) (U : List (Fin V.pieces)) (x : NodeVal L.K), S U x → ∀ (cls : Fin U.length → C)
      (D : (V.memberOf Fam i).NMor [] U),
      D.ω = opCoords (V := (V.memberOf Fam i).toShared) U ((V.memberOf Fam i).classAverageOp U cls) →
        U.length ≤ 1 ∧ Height.FamBounded Kf 1 ((V.memberOf Fam i).labelFamily U D x.2.2) ∧
          ∀ ℓ ∈ x.2.2, ∀ p ∈ ℓ, p.1 ≤ cr ∧ p.2 ≤ cr)
    {i : Fam.ι} {U : List (Fin V.pieces)} {cls : Fin U.length → C} {τ : V.FoldTree U}
    (hv : FoldValid Fam i U cls τ) (hkeys : τ.KeysAt D₀ B₀ T) (hleaves : τ.LeavesAt S)
    (hcls : ∀ a b, cls a = cls b → U.get a = U.get b) (D : (V.memberOf Fam i).NMor [] U)
    (hD : D.ω = opCoords (V := (V.memberOf Fam i).toShared) U ((V.memberOf Fam i).classAverageOp U cls)) :
    ∃ labs : List (List (ℕ × ℕ)),
      τ.toJV.eval (recPres L) R.conj (Fintype.card R.Reg) =
        (semTab R ((V.memberOf Fam i).labelFamily U D labs) τ.ops,
          vTab R ((V.memberOf Fam i).labelFamily U D labs) τ.vops, labs) ∧
      (∀ ℓ ∈ labs, ℓ.length = U.length) ∧
      IsNodeFamily laws ((V.memberOf Fam i).stateMat U D) ((V.memberOf Fam i).labelFamily U D labs) ∧
      LinearIndependent L.K ((V.memberOf Fam i).labelFamily U D labs) ∧ U.length ≤ τ.leafCount ∧
      Height.FamBounded Kf τ.leafCount ((V.memberOf Fam i).labelFamily U D labs) ∧
      ∀ ℓ ∈ labs, ∀ p ∈ ℓ, p.1 ≤ cr ∧ p.2 ≤ cr := by
  induction hv with
  | leaf i U cls x ops vops hne hlen hval =>
    obtain ⟨h1, h2, h3, h4⟩ := hval D hD
    obtain ⟨hU, hfb, hent⟩ := hleaf i U x hleaves cls D hD
    refine ⟨x.2.2, ?_, hlen, h1, h4, hU, hfb, hent⟩
    rw [FoldTree.toJV_leaf, JVTree_eval_leaf]
    exact Prod.ext h2 (Prod.ext h3 rfl)
  | node i j cls l r ops vops sch vsch tests gram htr hl hr hne hs hvs hgram hW1 hW2 ihl ihr =>
    rename_i A B
    obtain ⟨hkN, hkl, hkr⟩ := (FoldTree.keysAt_node l r ops vops sch vsch _ _).mp hkeys
    obtain ⟨hll, hlr⟩ := (FoldTree.leavesAt_node S l r ops vops sch vsch _ _).mp hleaves
    have hAB : (V.memberOf Fam i).LiveWord (A ++ B) := liveWord_of_corner (V := V.memberOf Fam i) hcls hD
    obtain ⟨D₁, hD₁⟩ := cornerFacts (V.memberOf Fam i) A C (clsL A B cls) (clsL_refines A B cls hcls)
      (VerComp.LiveWord.left hAB)
    obtain ⟨D₂, hD₂⟩ := cornerFacts (V.memberOf Fam j) B C (clsR A B cls) (clsR_refines A B cls hcls)
      (hlt.right htr hAB)
    obtain ⟨ℓ₁, hl_eq, hlen₁, hf₁, -, hσ₁, hb₁, he₁⟩ := ihl hkl hll (clsL_refines A B cls hcls) D₁ hD₁
    obtain ⟨ℓ₂, hr_eq, hlen₂, hf₂, -, hσ₂, hb₂, he₂⟩ := ihr hkr hlr (clsR_refines A B cls hcls) D₂ hD₂
    have key := joinNode_evalN Fam hcp i j (hM i) (hA i) A B htr cls hcls D hD D₁ hD₁
      (hJ i A C (clsL A B cls) D₁ hD₁) D₂ hD₂ ℓ₁ ℓ₂ hlen₁ hlen₂ hf₁ hf₂ ops l.ops r.ops hl.ops_ne_nil
      hr.ops_ne_nil sch hs vops l.vops r.vops vsch hvs tests gram hgram hW1 hW2
    obtain ⟨hlen, hfam, hT, hVT, hli, hrep, hcat⟩ := key _ rfl
    obtain ⟨y, hy, hjoin⟩ := juxt_corner_join Fam hcp i j A B htr cls hcls D₁ hD₁ (hJ i A C (clsL A B cls) D₁ hD₁)
      D₂ hD₂ (VerComp.LiveWord.right hAB)
    have hσ : (A ++ B).length ≤ l.leafCount + r.leafCount := by
      rw [List.length_append]
      omega
    have hfb := Height.famBounded_join_level (V := V.memberOf Fam i) (hM i) A B (FoldTree.one_le_leafCount l)
      (FoldTree.one_le_leafCount r) hσ cls hcls D hD y hy _ _ hjoin _ _ hf₁ hf₂ hdmax hKf hb₁ hb₂
      (fun g hg S hS => by
        obtain ⟨q, hq⟩ := hW1 g hg S hS
        rw [hq]
        exact hkN _ (List.get_mem _ _)) _ hrep
    refine ⟨_, ?_, hlen, hfam, hli, hσ, hfb, ?_⟩
    · rw [FoldTree.toJV_node, JVTree_eval_node, hl_eq, hr_eq]
      rw [FoldTree.ops_node, FoldTree.vops_node]
      dsimp only [joinVal]
      refine Prod.ext ?_ (Prod.ext ?_ rfl)
      · convert hT using 2
      · convert hVT using 2
    · intro ℓ hℓ p hp
      obtain ⟨a, ha, b, hb, rfl⟩ := hcat ℓ hℓ
      rcases List.mem_append.mp hp with hp | hp
      · exact he₁ a ha p hp
      · exact he₂ b hb p hp

end VerificationData

end SymPlGH.Evaluation.Odd.Record
