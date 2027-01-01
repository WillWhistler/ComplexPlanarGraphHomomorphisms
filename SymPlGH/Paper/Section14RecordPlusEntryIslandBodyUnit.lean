module

public import SymPlGH.Paper.Section14RecordPlusEntryIslandTreeMatch

/-!
# The enlarged trees have the unit form (Lemma 14.37, Section 14.10)

Every enlarged tree of an island core (`islandBody`) is a composite ending in a tensor product or in an unmarked
table, so its expansion has the unit form at the kept positions of any sites of the length of its variables
(`unitForm_islandBody`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section14Record

open Matrix SymPlGH.Evaluation.Odd.Record
open SymPlGH.Record.Direct (CExpr CompressedExpansion OExpr WordProgram castSource)
open scoped BigOperators Kronecker

variable {n : ℕ} {S : CouponSignature n} {𝕜 : Type} [CommRing 𝕜] {Λ : Type} [Fintype Λ] [DecidableEq Λ]
  {H : Type} [Group H] {G : Type} [Fintype G] {d : ℕ}
variable {A : RegAlgebra Λ 𝕜} {dim : Fin n → ℕ} {σ : Fin n → H}
  {P : H → ∀ a, RefPassage Λ (Fin (dim a)) 𝕜}
  {mat : ∀ k, Matrix (WordIdx dim (S.output k)) (WordIdx dim (S.input k)) 𝕜}
  {Pi : H → G → Matrix (Λ × Λ) (Λ × Λ) 𝕜} {readers : Fin n → ℕ}
  {Θ : H → ∀ a, Fin (readers a) → Matrix (Λ × WordIdx dim [a]) (Λ × WordIdx dim [a]) 𝕜}
  {code : G ↪ Fin d} {hr : ∀ a, readers a ≤ d}

theorem keptPos_append_split : ∀ (src : List (Option ℕ)) (l₁ l₂ : List ℕ),
    keptPos src (l₁ ++ l₂) = keptPos (src.take l₁.length) l₁ ++ keptPos (src.drop l₁.length) l₂
  | [], l₁, l₂ => by cases l₁ <;> cases l₂ <;> rfl
  | s :: src, [], l₂ => by simp [keptPos]
  | s :: src, p :: l₁, l₂ => by
      have ih := keptPos_append_split src l₁ l₂
      cases s <;> simp [keptPos, List.zip_cons_cons, List.filterMap_cons] at ih ⊢ <;> exact ih

/-- **A composite of a map and a tensor product, the map unmarked, has the unit form at any kept positions.** -/
theorem unitForm_comp_tensor_kept (complete : ∀ t, ∑ g, Pi t g = 1) {u v v' w w' : List (Fin n)}
    (f : Expr S u (v ++ v')) (g : Expr S v w) (g' : Expr S v' w') {pa pb : List ℕ} (ba : ∀ p ∈ pa, p < Expr.arity g)
    (src : List (Option ℕ)) (y : List (Fin d)) :
    UnitForm A dim σ P mat Pi readers Θ code hr (Expr.comp f (Expr.tensor g g'))
      (keptPos src (List.map (fun x => x + 1) [] ++ List.map (fun x => x + (1 + Expr.arity f))
        (List.map (fun x => x + 1) pa ++ List.map (fun x => x + (1 + Expr.arity g)) pb))) (keptVals src y) := by
  simp only [List.map_nil, List.nil_append]
  rw [keptPos_map, keptPos_append_split, keptPos_map, keptPos_map]
  have := unitForm_comp (A := A) (σ := σ) (P := P) (mat := mat) (Pi := Pi) (Θ := Θ) (code := code) (hr := hr)
    complete f (Expr.tensor g g') (pf := []) (yf := []) (by simp) rfl
    (unitForm_tensor complete g g' (pf := keptPos (src.take (List.map (fun x => x + 1) pa).length) pa)
      (pg := keptPos (src.drop (List.map (fun x => x + 1) pa).length) pb) (keptVals src y)
      (fun p hp => ba p (keptPos_sub _ _ p hp)))
  simpa using this

variable (A dim σ P mat Pi readers Θ code hr) in
/-- **The enlarged trees have the unit form** at the kept positions of sites of the length of their variables. -/
theorem unitForm_islandBody (complete : ∀ t, ∑ g, Pi t g = 1) (readers_complete : ∀ l a, ∑ i, Θ l a i = 1)
    (I : IslandPorts S) (Xe : CompressedExpansion S) (ws' : WordProgram) :
    ∀ (g : GTree) (k : ℕ) (e : CExpr S), islandBody I g k = some e →
      ∀ {u v : List (Fin n)} (E : OExpr S u v) (ps : List ℕ), CExpr.expandVars Xe ws' e = some (⟨u, v, E⟩, ps) →
      ∀ (src : List (Option ℕ)) (y : List (Fin d)), src.length = ps.length → (∀ s ∈ src, ∀ i ∈ s, i < y.length) →
        UnitForm A dim σ P mat Pi readers Θ code hr E (keptPos src ps) (keptVals src y)
  | .unit, _, _, h, _, _, _, _, _, _, _, _, _ => by simp [islandBody] at h
  | .prod a b, k, e, h, u, v, E, ps, hE, src, y, hl, hb => by
      unfold islandBody at h
      cases ha : islandBody I a k with
      | none =>
          cases hb' : islandBody I b (k + a.islandWords) with
          | none => rw [ha, hb'] at h; simp at h
          | some eb =>
              rw [ha, hb'] at h
              cases h
              exact unitForm_islandBody complete readers_complete I Xe ws' b _ _ hb' E ps hE src y hl hb
      | some ea =>
          cases hb' : islandBody I b (k + a.islandWords) with
          | none =>
              rw [ha, hb'] at h
              cases h
              exact unitForm_islandBody complete readers_complete I Xe ws' a _ _ ha E ps hE src y hl hb
          | some eb =>
              rw [ha, hb'] at h
              cases h
              obtain ⟨u₀, v₀, w₀, e₁, e₂, p₁, p₂, he₁, he₂, hEq, rfl⟩ := expandVars_comp_inv hE
              obtain ⟨u₁, v₁, u₂, v₂, ea', eb', pa, pb, ha', hb'', hEq₂, rfl⟩ := expandVars_tensor_inv he₂
              cases hEq₂
              cases hEq
              have hp₁ : p₁ = [] := by
                simp only [CExpr.expandVars, Option.map_eq_some_iff, Prod.mk.injEq] at he₁
                obtain ⟨_, _, _, rfl⟩ := he₁; rfl
              subst hp₁
              exact unitForm_comp_tensor_kept complete e₁ ea' eb' (CExpr.expandVars_spec Xe ws' ea ha').2 src y
  | .strip Y c, k, e, h, u, v, E, ps, hE, src, y, hl, hb => by
      unfold islandBody at h
      obtain ⟨e', -, rfl⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨u₀, v₀, w₀, e₁, e₂, p₁, p₂, he₁, he₂, hEq, rfl⟩ := expandVars_comp_inv hE
      obtain ⟨u₁, v₁, u₂, v₂, ea', eb', pa, pb, ha', hb'', hEq₂, rfl⟩ := expandVars_tensor_inv he₂
      cases hEq₂
      cases hEq
      have hp₁ : p₁ = [] := by
        simp only [CExpr.expandVars, Option.map_eq_some_iff, Prod.mk.injEq] at he₁
        obtain ⟨_, _, _, rfl⟩ := he₁; rfl
      subst hp₁
      exact unitForm_comp_tensor_kept complete e₁ ea' eb' (CExpr.expandVars_spec Xe ws' _ ha').2 src y
  | .dec l Z, k, e, h, u, v, E, ps, hE, src, y, hl, hb => by
      unfold islandBody at h
      obtain ⟨dd, -, rfl⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨u₀, v₀, w₀, e₁, e₂, p₁, p₂, he₁, he₂, hEq, rfl⟩ := expandVars_comp_inv hE
      cases hEq
      have hp₂ : p₂ = [] := by
        simp only [CExpr.expandVars, Option.map_eq_some_iff, Prod.mk.injEq] at he₂
        obtain ⟨_, _, _, rfl⟩ := he₂; rfl
      subst hp₂
      have bf := (CExpr.expandVars_spec Xe ws' _ he₁).2
      simp only [List.map_nil, List.append_nil, List.length_map] at hl ⊢
      rw [keptPos_map]
      have hlv : (keptVals src y).length = (keptPos src p₁).length := length_keptVals hl hb
      have := unitForm_comp (A := A) (σ := σ) (P := P) (mat := mat) (Pi := Pi) (Θ := Θ) (code := code) (hr := hr)
        complete e₁ e₂ (pg := []) (yg := []) (fun p hp => bf p (keptPos_sub _ _ p hp)) hlv
        (unitForm_nil complete readers_complete e₂)
      simpa using this

end SymPlGH.Paper.Section14Record
