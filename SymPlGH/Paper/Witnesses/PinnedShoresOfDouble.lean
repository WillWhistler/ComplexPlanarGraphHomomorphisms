module

public import SymPlGH.Paper.Witnesses.PinnedOrientation
public import SymPlGH.Paper.Witnesses.PinnedFacePin
public import SymPlGH.Paper.Witnesses.SupportSplitShores

/-!
# The value with shores from the pinned value of the bipartite double

Section 48: a bipartite component has two orientations before
pinning. For a proper shore `s`, the value of a block `B` with shores `s` is
recovered from the pinned value of its bipartite double: prescribe at the
source `v₀` of the face edge each colour `c` of the shore `s v₀`; the pinned
value of the double is then the value with shores `s` alone, since the pin
excludes the opposite orientation, and summing over `c` removes the pin
(`shorePinnedValue_eq_sum_addFacePin`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.Witnesses

open PlanarCounting.Statement SymPlGH.GHStatement
open scoped BigOperators

variable {l r : ℕ}

/-- Two conditionals with equivalent conditions and equal branches are equal,
whatever their decision procedures. -/
theorem ite_eq_of_iff {α : Type*} {p q : Prop} {hp : Decidable p} {hq : Decidable q} (h : p ↔ q)
    {a a' b b' : α} (ha : a = a') (hb : b = b') : @ite α p hp a b = @ite α q hq a' b' := by
  subst ha hb
  cases hp with
  | isTrue h₁ =>
    cases hq with
    | isTrue _ => rfl
    | isFalse h₂ => exact absurd (h.mp h₁) h₂
  | isFalse h₁ =>
    cases hq with
    | isTrue h₂ => exact absurd (h.mpr h₂) h₁
    | isFalse _ => rfl

/-- Summing over the colour of one vertex a sum restricted to that colour. -/
theorem sum_fix_vertex {V C K : Type} [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]
    [AddCommMonoid K] (side : C → Bool) (b : Bool) (v : V) (A : (V → C) → Prop) [DecidablePred A]
    (f : (V → C) → K) (hA : ∀ σ, A σ → side (σ v) = b) :
    (∑ c, if side c = b then ∑ σ : V → C, (if σ v = c ∧ A σ then f σ else 0) else 0) =
      ∑ σ : V → C, if A σ then f σ else 0 := by
  classical
  calc (∑ c, if side c = b then ∑ σ : V → C, (if σ v = c ∧ A σ then f σ else 0) else 0) =
        ∑ c, ∑ σ : V → C, (if side c = b ∧ σ v = c ∧ A σ then f σ else 0) := by
        refine Finset.sum_congr rfl fun c _ => ?_
        by_cases hc : side c = b
        · simp only [hc, true_and, ite_true]
        · simp only [hc, false_and, ite_false, Finset.sum_const_zero]
    _ = ∑ σ : V → C, ∑ c, (if side c = b ∧ σ v = c ∧ A σ then f σ else 0) := Finset.sum_comm
    _ = _ := by
        refine Finset.sum_congr rfl fun σ _ => ?_
        rw [Finset.sum_eq_single (σ v)]
        · by_cases h : A σ
          · simp [h, hA σ h]
          · simp [h]
        · intro c _ hc
          simp [Ne.symm hc]
        · intro h
          exact absurd (Finset.mem_univ _) h

/-- Prescribing the colour of a vertex and summing over the colours of its
shore leaves the value with shores unchanged. -/
theorem sum_shorePinnedValue_addFacePin {K : Type} [Field K] (B : Fin l → Fin r → K)
    (si : PinnedShoreInput l r) :
    (∑ c : Fin (l + r), if isLeftColour c = si.shore si.input.faceVertex then
        shorePinnedValue B ⟨si.input.addFacePin c, si.shore⟩ else 0) =
      shorePinnedValue B si := by
  classical
  let f : (Fin si.input.graph.vertices → Fin (l + r)) → K := fun σ =>
    ∏ e : Fin si.input.graph.edges.length, SymPlGH.TwoSorted.symmetricBlock B
      (σ ((codeGraph si.input.graph si.input.valid).src e))
      (σ ((codeGraph si.input.graph si.input.valid).dst e))
  let A : (Fin si.input.graph.vertices → Fin (l + r)) → Prop := fun σ =>
    (∀ p ∈ si.input.pins, σ p.1 = p.2) ∧ ∀ v, isLeftColour (σ v) = si.shore v
  have hterm : ∀ c : Fin (l + r), shorePinnedValue B ⟨si.input.addFacePin c, si.shore⟩ =
      ∑ σ, if σ si.input.faceVertex = c ∧ A σ then f σ else 0 := by
    intro c
    unfold shorePinnedValue
    refine Finset.sum_congr rfl fun σ _ => ?_
    refine ite_eq_of_iff ?_ rfl rfl
    change ((∀ p ∈ (si.input.faceVertex, c) :: si.input.pins, σ p.1 = p.2) ∧
      ∀ v, isLeftColour (σ v) = si.shore v) ↔ _
    rw [List.forall_mem_cons]
    exact ⟨fun h => ⟨h.1.1, h.1.2, h.2⟩, fun h => ⟨⟨h.1, h.2.1⟩, h.2.2⟩⟩
  have hall : shorePinnedValue B si = ∑ σ, if A σ then f σ else 0 := by
    unfold shorePinnedValue
    exact Finset.sum_congr rfl fun σ _ => ite_eq_of_iff Iff.rfl rfl rfl
  rw [hall, ← sum_fix_vertex isLeftColour (si.shore si.input.faceVertex) si.input.faceVertex A f
    fun σ h => h.2 _]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [hterm c]

/-- **The value with shores from the bipartite double.** For a proper shore,
the value of `B` with shores is the sum over the colours `c` of the shore of
the face vertex of the pinned value of the double with `c` prescribed at the
face vertex. -/
theorem shorePinnedValue_eq_sum_addFacePin (P : Presentation (l + r))
    (B : Fin l → Fin r → P.field.K)
    (hP : P.interaction.table = SymPlGH.TwoSorted.symmetricBlock B) (si : PinnedShoreInput l r)
    (hs : IsProperShore (codeGraph si.input.graph si.input.valid) si.shore) :
    shorePinnedValue B si =
      ∑ c : Fin (l + r), if isLeftColour c = si.shore si.input.faceVertex then
        pinnedValue P (si.input.addFacePin c) else 0 := by
  rw [← sum_shorePinnedValue_addFacePin B si]
  refine Finset.sum_congr rfl fun c _ => ?_
  split_ifs with hc
  · have hV : 0 < (si.input.addFacePin c).graph.vertices := Fin.pos si.input.faceVertex
    rw [pinnedValue_double_eq_add P B hP (si.input.addFacePin c) hV (s := si.shore) hs]
    have hzero : shorePinnedValue B ⟨si.input.addFacePin c, fun v => !si.shore v⟩ = 0 :=
      shorePinnedValue_eq_zero_of_pin B ⟨si.input.addFacePin c, fun v => !si.shore v⟩
        (p := (si.input.faceVertex, c)) (List.mem_cons_self ..) (by
          change isLeftColour c ≠ !si.shore si.input.faceVertex
          rw [hc]
          cases si.shore si.input.faceVertex <;> decide)
    rw [hzero, add_zero]
  · rfl

end SymPlGH.Paper.Witnesses
