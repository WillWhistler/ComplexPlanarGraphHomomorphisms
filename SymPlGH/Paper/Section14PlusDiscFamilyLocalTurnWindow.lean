module

public import SymPlGH.Paper.Section14PlusDiscFamilyWrapCupPos

/-! A turn inside a subexpression comes from its local turn list at the corresponding index. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record
open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Paper.Section14Composite

private def TurnWindow (outer inner : List ℕ) (A B o n : ℕ) : Prop :=
  o + B ≤ A ∧ ∀ m j, outer[m]? = some j → o ≤ j → j < o + B →
    ∃ i y, inner[i]? = some y ∧ j = o + y ∧ m = n + i

private theorem TurnWindow.left {xs zs : List ℕ} {A K o n : ℕ} (h : TurnWindow xs zs A K o n)
    (ys : List ℕ) (B : ℕ) :
    TurnWindow (xs.map (· + 1) ++ ys.map (· + (1 + A))) zs (1 + A + B) K (1 + o) n := by
  obtain ⟨hb, h⟩ := h
  refine ⟨by omega, ?_⟩
  intro m j hm hlo hhi
  by_cases hl : m < xs.length
  · rw [List.getElem?_append_left (by simpa using hl), List.getElem?_map] at hm
    obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.mp hm
    obtain ⟨i, y, hi, he, hn⟩ := h m v hv (by omega) (by omega)
    exact ⟨i, y, hi, by omega, hn⟩
  · rw [List.getElem?_append_right (by simpa using Nat.le_of_not_gt hl), List.getElem?_map] at hm
    obtain ⟨v, _, rfl⟩ := Option.map_eq_some_iff.mp hm
    omega

private theorem TurnWindow.right {ys zs : List ℕ} {B K o n : ℕ} (h : TurnWindow ys zs B K o n)
    (xs : List ℕ) (A : ℕ) (hlt : ∀ x ∈ xs, x < A) :
    TurnWindow (xs.map (· + 1) ++ ys.map (· + (1 + A))) zs (1 + A + B) K
      (1 + A + o) (xs.length + n) := by
  obtain ⟨hb, h⟩ := h
  refine ⟨by omega, ?_⟩
  intro m j hm hlo hhi
  by_cases hl : m < xs.length
  · rw [List.getElem?_append_left (by simpa using hl), List.getElem?_map] at hm
    obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.mp hm
    have := hlt v (List.mem_of_getElem? hv)
    omega
  · rw [List.getElem?_append_right (by simpa using Nat.le_of_not_gt hl), List.length_map, List.getElem?_map] at hm
    obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.mp hm
    obtain ⟨i, y, hi, he, hn⟩ := h _ v hv (by omega) (by omega)
    exact ⟨i, y, hi, by omega, by omega⟩

variable {n : ℕ} {S : CouponSignature n} {ws : WordProgram} {X : CompressedExpansion S}
  {wp : CExpr S → List ℕ} {c g : CExpr S} {p : List Step} {E : Σ u v, OExpr S u v} {ps : List ℕ}

set_option maxHeartbeats 2000000

private theorem compressedSub_window
    (hwb : ∀ t : CExpr S, IsWordNode t → ∀ {e : Σ u v, OExpr S u v} {qs : List ℕ},
      CExpr.expandVars X ws t = some (e, qs) → ∀ z ∈ wp t, z < Expr.arity e.2.2)
    (hp : compressedSub c p = some g) (he : CExpr.expandVars X ws c = some (E, ps)) :
    (CExpr.expandVars X ws g).isSome ∧
    TurnWindow (wordCoords ws X wp c) (wordCoords ws X wp g) (Expr.arity E.2.2) (arityC ws X g)
      (offAt E.2.2 p) (compressedTurnBase (fun t => (wordCoords ws X wp t).length) c p) := by
  induction p generalizing c E ps with
  | nil =>
    simp only [compressedSub, Option.some.injEq] at hp
    subst g
    simp only [offAt_nil, compressedTurnBase, arityC_eq ws he]
    exact ⟨by simp [he], by simp, fun m j h _ _ => ⟨m, j, h, (Nat.zero_add j).symm, (Nat.zero_add m).symm⟩⟩
  | cons s p ih =>
    cases s <;> cases c <;> simp only [compressedSub, reduceCtorEq] at hp
    · obtain ⟨u,v,w,e,f,a,b,h₁,h₂,rfl,-⟩ := expandVars_comp_inv he
      obtain ⟨hg, hw⟩ := ih hp h₁
      refine ⟨hg, ?_⟩
      simp only [wordCoords, offAt, compressedTurnBase, arityC_eq ws h₁, Expr.arity]
      exact hw.left _ _
    · obtain ⟨u,v,w,e,f,a,b,h₁,h₂,rfl,-⟩ := expandVars_comp_inv he
      obtain ⟨hg, hw⟩ := ih hp h₂
      refine ⟨hg, ?_⟩
      simp only [wordCoords, offAt, compressedTurnBase, arityC_eq ws h₁, Expr.arity]
      exact hw.right _ _ (wordCoords_lt ws hwb _ h₁)
    · obtain ⟨u,v,u',v',e,f,a,b,h₁,h₂,rfl,-⟩ := expandVars_tensor_inv he
      obtain ⟨hg, hw⟩ := ih hp h₁
      refine ⟨hg, ?_⟩
      simp only [wordCoords, offAt, compressedTurnBase, arityC_eq ws h₁, Expr.arity]
      exact hw.left _ _
    · obtain ⟨u,v,u',v',e,f,a,b,h₁,h₂,rfl,-⟩ := expandVars_tensor_inv he
      obtain ⟨hg, hw⟩ := ih hp h₂
      refine ⟨hg, ?_⟩
      simp only [wordCoords, offAt, compressedTurnBase, arityC_eq ws h₁, Expr.arity]
      exact hw.right _ _ (wordCoords_lt ws hwb _ h₁)

/-- A root turn in the arity interval of a compressed path has both its local index and local coordinate. -/
theorem compressedSub_wordCoord_inv
    (hwb : ∀ t : CExpr S, IsWordNode t → ∀ {e : Σ u v, OExpr S u v} {qs : List ℕ},
      CExpr.expandVars X ws t = some (e, qs) → ∀ z ∈ wp t, z < Expr.arity e.2.2)
    (hp : compressedSub c p = some g) (he : CExpr.expandVars X ws c = some (E, ps))
    {m j : ℕ} (hm : (wordCoords ws X wp c)[m]? = some j)
    (hlo : offAt E.2.2 p ≤ j) (hhi : j < offAt E.2.2 p + arityC ws X g) :
    (CExpr.expandVars X ws g).isSome ∧ ∃ i y, (wordCoords ws X wp g)[i]? = some y ∧
      j = offAt E.2.2 p + y ∧ m = compressedTurnBase (fun t => (wordCoords ws X wp t).length) c p + i := by
  obtain ⟨hg, -, h⟩ := compressedSub_window hwb hp he
  exact ⟨hg, h m j hm hlo hhi⟩

theorem compressedSub_offAt_left {f : CExpr S} (hp : compressedSub c p = some (.comp f g))
    (he : CExpr.expandVars X ws c = some (E, ps)) : offAt E.2.2 (p ++ [.compL]) = offAt E.2.2 p + 1 := by
  induction p generalizing c E ps with
  | nil =>
    simp only [compressedSub, Option.some.injEq] at hp
    subst c
    obtain ⟨u, v, w, e, e', qs, qs', h₁, h₂, rfl, -⟩ := expandVars_comp_inv he
    simp only [List.nil_append, offAt, offAt_nil]
  | cons s p ih =>
    cases s <;> cases c <;> simp only [compressedSub, reduceCtorEq] at hp
    · obtain ⟨u,v,w,e,e',a,b,h₁,h₂,rfl,-⟩ := expandVars_comp_inv he
      simp only [List.cons_append, offAt, ih hp h₁, Nat.add_assoc]
    · obtain ⟨u,v,w,e,e',a,b,h₁,h₂,rfl,-⟩ := expandVars_comp_inv he
      simp only [List.cons_append, offAt, ih hp h₂, Nat.add_assoc]
    · obtain ⟨u,v,u',v',e,e',a,b,h₁,h₂,rfl,-⟩ := expandVars_tensor_inv he
      simp only [List.cons_append, offAt, ih hp h₁, Nat.add_assoc]
    · obtain ⟨u,v,u',v',e,e',a,b,h₁,h₂,rfl,-⟩ := expandVars_tensor_inv he
      simp only [List.cons_append, offAt, ih hp h₂, Nat.add_assoc]

/-- The leaf and turn offsets describing a local attachment carry it into the root text. -/
theorem localTurn_at_root {L : PlanarCounting.Statement.ExactFieldPresentation} {R : RecordDatum L}
    {Y : CompressedExpansion R.signature} {cu : ∀ a : Letter, OExpr R.signature [] [Y.letterOf a, Y.letterOf (dualLetter a)]}
    {tab : ℕ → ℕ × Bool → ℕ × Bool → List (ℕ × ℕ)} {c w : CExpr R.signature}
    {m tb o : ℕ} {a : ℕ × ℕ} (hp : compressedSub c p = some w)
    (h : (a, m) ∈ turnLetters Y ws cu tab w (tb + compressedTurnBase (nTurns Y ws cu) c p)
      (compressedBase c p o)) : (a, m) ∈ turnLetters Y ws cu tab c tb o := by
  induction p generalizing c tb o with
  | nil =>
    simp only [compressedSub, Option.some.injEq] at hp
    subst w
    simpa only [compressedBase, compressedTurnBase, Nat.add_zero] using h
  | cons s p ih =>
    cases s <;> cases c <;> simp only [compressedSub, reduceCtorEq] at hp
    all_goals
      simp only [compressedBase, compressedTurnBase, ← Nat.add_assoc] at h
      simp only [turnLetters, List.mem_append]
      first | exact .inl (ih hp h) | exact .inr (ih hp h)


end SymPlGH.Paper.Section14Record
