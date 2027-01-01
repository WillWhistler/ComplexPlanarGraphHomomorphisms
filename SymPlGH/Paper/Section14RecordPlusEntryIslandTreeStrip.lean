module

public import SymPlGH.Paper.Section14RecordPlusEntryIslandTreeMatch
public import SymPlGH.Paper.Section14RecordPlusEntryBridgeIslandRoot

/-!
# The strip node of the tree relation (Lemma 14.37, Section 14.10)

The crossing of the colour wire with the string `Y` after the cup `Y Yᵛ`, followed by a tree between the identities of
`Y` and `Yᵛ`, matches, as a tree, the enlarged strip on `Y` followed by the enlarged tree between the identities of the
same words, when the two trees match (`treeMatch_strip`): the crossing and the cup carry no local tensor, so the island
sites are those of the trees, and the halves are those of the strip step (`halfU_strip_step`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section14Record

open Matrix SymPlGH.Evaluation.Odd.Record
open SymPlGH.Record.Direct (CExpr CompressedExpansion OExpr WordProgram castSource portWordAt)
open scoped BigOperators Kronecker

variable {n : ℕ} {S : CouponSignature n} {𝕜 : Type} [CommRing 𝕜] {Λ : Type} [Fintype Λ] [DecidableEq Λ]
  {H : Type} [Group H] {G : Type} [Fintype G] {d : ℕ}
variable {A : RegAlgebra Λ 𝕜} {dim : Fin n → ℕ} {σ : Fin n → H}
  {P : H → ∀ a, RefPassage Λ (Fin (dim a)) 𝕜}
  {mat : ∀ k, Matrix (WordIdx dim (S.output k)) (WordIdx dim (S.input k)) 𝕜}
  {Pi : H → G → Matrix (Λ × Λ) (Λ × Λ) 𝕜} {readers : Fin n → ℕ}
  {Θ : H → ∀ a, Fin (readers a) → Matrix (Λ × WordIdx dim [a]) (Λ × WordIdx dim [a]) 𝕜}
  {code : G ↪ Fin d} {hr : ∀ a, readers a ≤ d}
  {X Xe : CompressedExpansion S} {ws ws' : WordProgram} {fc : Fin S.coupons → Bool} {c₁ : Fin d} {aV a : Fin n}
  {R : ∀ v : List (Fin n), WordIdx dim v → WordIdx dim ([aV] ++ (v ++ [a])) → 𝕜} {cp : Expr S [aV] [a]}

theorem expandVars_identity_eq {X : CompressedExpansion S} {ws : WordProgram} (p : ℕ × Bool) {w : List (Fin n)}
    (hw : (portWordAt ws p).map X.letterOf = w) :
    CExpr.expandVars X ws (.identity p) = some (⟨w, w, Expr.id w⟩, []) := by
  subst hw
  rfl

theorem expandVars_identity_inv {X : CompressedExpansion S} {ws : WordProgram} {p : ℕ × Bool} {u v : List (Fin n)}
    {e : OExpr S u v} {ps : List ℕ} (h : CExpr.expandVars X ws (.identity p) = some (⟨u, v, e⟩, ps)) :
    ∃ hu : u = (portWordAt ws p).map X.letterOf, ∃ hv : v = (portWordAt ws p).map X.letterOf,
      ps = [] ∧ HEq e (Expr.id (S := S) ((portWordAt ws p).map X.letterOf)) := by
  simp only [CExpr.expandVars, Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨hs, rfl⟩ := h
  cases hs
  exact ⟨rfl, rfl, rfl, HEq.rfl⟩

set_option maxHeartbeats 1000000 in
/-- **The strip node of the tree relation.** -/
theorem treeMatch_strip (complete : ∀ t, ∑ g, Pi t g = 1) (readers_complete : ∀ l a, ∑ i, Θ l a i = 1)
    (hσv : σ aV = 1) (hσa : σ a = 1) {cj e X₁ X₂ : CExpr S} (pY pYd qY qYd : ℕ × Bool) {Y Yv W₁ : List (Fin n)}
    (hY : (portWordAt ws pY).map X.letterOf = Y) (hYv : (portWordAt ws pYd).map X.letterOf = Yv)
    (hqY : (portWordAt ws' qY).map Xe.letterOf = Y) (hqYv : (portWordAt ws' qYd).map Xe.letterOf = Yv)
    (E₁ : OExpr S [a] W₁) (E₂ : OExpr S W₁ (Y ++ ([a] ++ Yv)))
    (hX₁ : CExpr.expandVars X ws X₁ = some (⟨[a], W₁, E₁⟩, []))
    (hX₂ : CExpr.expandVars X ws X₂ = some (⟨W₁, Y ++ ([a] ++ Yv), E₂⟩, []))
    (l : ℕ) (pl ql : ℕ × Bool) (Esl : OExpr S [aV, aV, a] (Y ++ ([aV, aV, a] ++ Yv)))
    (hsX : CExpr.expandVars Xe ws' (.table l pl ql) = some (⟨[aV, aV, a], Y ++ ([aV, aV, a] ++ Yv), Esl⟩, []))
    (hWX : wrapUnits (.comp X₁ (.comp X₂ (.tensor (.identity pY) (.tensor cj (.identity pYd))))) = wrapUnits cj)
    (D : WordIdx dim Y → WordIdx dim [aV] → WordIdx dim [aV] → WordIdx dim Y → 𝕜)
    (D' : WordIdx dim [a] → WordIdx dim Yv → WordIdx dim Yv → WordIdx dim [a] → 𝕜)
    (strip : WordIdx dim [aV] → WordIdx dim Y → WordIdx dim [aV] → WordIdx dim Yv → 𝕜)
    (hsl : ∀ m z, Expr.value dim mat Esl m z = ∑ yi, ∑ yi',
      D (triL Y [aV, aV, a] Yv m) (railLegV aV a (triM Y [aV, aV, a] Yv m)) (railLegV aV a z) yi *
        strip (railLegC aV a z) yi (railLegC aV a (triM Y [aV, aV, a] Yv m)) yi' *
        D' (railLegA aV a (triM Y [aV, aV, a] Yv m)) (triR Y [aV, aV, a] Yv m) yi' (railLegA aV a z))
    (hJ : ∀ (Uc : List (Fin n)) o X, R (Y ++ (Uc ++ Yv)) o X = ∑ xV, ∑ xA,
      D (triL Y Uc Yv o) xV (triL [aV] (Y ++ (Uc ++ Yv)) [a] X) (triL Y Uc Yv (triM [aV] (Y ++ (Uc ++ Yv)) [a] X)) *
        R Uc (triM Y Uc Yv o) (triMk [aV] Uc [a] xV (triM Y Uc Yv (triM [aV] (Y ++ (Uc ++ Yv)) [a] X)) xA) *
        D' xA (triR Y Uc Yv o) (triR Y Uc Yv (triM [aV] (Y ++ (Uc ++ Yv)) [a] X)) (triR [aV] (Y ++ (Uc ++ Yv)) [a] X))
    (hstrip : ∀ zC yi c'' yi', ∑ c', strip zC yi c' yi' * Expr.value dim mat cp c'' c' =
      ∑ c₀, Expr.value dim mat (Expr.comp E₁ E₂) (triMk Y [a] Yv yi c'' yi') c₀ * Expr.value dim mat cp c₀ zC)
    (hDl : ∀ (l : H) (i : Λ) o₁ o₂ q₁ q₂ (s' : Λ), ∑ m₁, ∑ m₂,
      (∑ s, (wordPassageAt σ P Y (leftLift σ Y l)).cinv (i, o₁) (m₁, s) * (wordPassageAt σ P [aV] l).cinv (s, o₂) (m₂, s')) *
        D m₁ m₂ q₁ q₂ =
      ∑ a', ∑ b', D o₁ o₂ a' b' * ∑ s, (wordPassageAt σ P [aV] (leftLift σ Y l)).cinv (i, a') (q₁, s) *
        (wordPassageAt σ P Y (leftLift σ Y l)).cinv (s, b') (q₂, s'))
    (hDr : ∀ (l : H) (t' : Λ) o₁ o₂ q₁ q₂ (j : Λ), ∑ m₁, ∑ m₂,
      (∑ t, (wordPassageAt σ P [a] (leftLift σ Yv l)).cinv (t', o₁) (m₁, t) *
        (wordPassageAt σ P Yv (leftLift σ Yv l)).cinv (t, o₂) (m₂, j)) * D' m₁ m₂ q₁ q₂ =
      ∑ a', ∑ b', D' o₁ o₂ a' b' * ∑ t, (wordPassageAt σ P Yv (leftLift σ Yv l)).cinv (t', a') (q₁, t) *
        (wordPassageAt σ P [a] l).cinv (t, b') (q₂, j))
    (hA : TreeMatch A dim σ P mat Pi readers Θ code hr X Xe ws ws' fc c₁ aV a R cp cj e) :
    TreeMatch A dim σ P mat Pi readers Θ code hr X Xe ws ws' fc c₁ aV a R cp
      (.comp X₁ (.comp X₂ (.tensor (.identity pY) (.tensor cj (.identity pYd)))))
      (.comp (.table l pl ql) (.tensor (.identity qY) (.tensor e (.identity qYd)))) := by
  intro u v E ps hE
  obtain ⟨u₀, v₀, w₀, e₁, e₂, p₁, p₂, he₁, he₂, hEq, rfl⟩ := expandVars_comp_inv hE
  rw [hX₁] at he₁
  simp only [Option.some.injEq, Prod.mk.injEq] at he₁
  obtain ⟨hs, rfl⟩ := he₁
  cases hs
  obtain ⟨u₁, v₁, w₁, e₃, e₄, p₃, p₄, he₃, he₄, hEq₁, rfl⟩ := expandVars_comp_inv he₂
  rw [hX₂] at he₃
  simp only [Option.some.injEq, Prod.mk.injEq] at he₃
  obtain ⟨hs, rfl⟩ := he₃
  cases hs
  obtain ⟨u₂, v₂, u₃, v₃, ei, er, pi, pr, hi, hrest, hEq₂, rfl⟩ := expandVars_tensor_inv he₄
  obtain ⟨u₄, v₄, u₅, v₅, Ec, ei', pc, pi', hc, hi', hEq₃, rfl⟩ := expandVars_tensor_inv hrest
  obtain ⟨hu₂, hv₂, rfl, hei⟩ := expandVars_identity_inv hi
  obtain ⟨hu₅, hv₅, rfl, hei'⟩ := expandVars_identity_inv hi'
  rw [hY] at hu₂ hv₂ hei
  rw [hYv] at hu₅ hv₅ hei'
  subst u₂ v₂ u₅ v₅
  cases hei
  cases hei'
  obtain ⟨hu₄, Ec', pc', hc', hlsc, hlfc, hbdc, hrdc, Hc⟩ := hA Ec pc hc
  subst u₄
  cases hEq₃
  cases hEq₂
  cases hEq₁
  cases hEq
  have hpi : CExpr.expandVars Xe ws' (.identity qY) = some (⟨Y, Y, Expr.id Y⟩, []) := expandVars_identity_eq qY hqY
  have hpi' : CExpr.expandVars Xe ws' (.identity qYd) = some (⟨Yv, Yv, Expr.id Yv⟩, []) :=
    expandVars_identity_eq qYd hqYv
  refine ⟨rfl, _, _, expandVars_comp_eq hsX (expandVars_tensor_eq hpi (expandVars_tensor_eq hc' hpi')), ?_⟩
  have hS : islandSites fc c₁ (.comp X₁ (.comp X₂ (.tensor (.identity pY) (.tensor cj (.identity pYd)))))
      (.comp (.table l pl ql) (.tensor (.identity qY) (.tensor e (.identity qYd)))) = islandSites fc c₁ cj e := by
    rw [islandSites_eq_U, islandSites_eq_U, hWX]
    simp [decoderUnits]
  rw [hS]
  have hRo : (readoutUnits fc 0 (wrapUnits (.comp X₁ (.comp X₂ (.tensor (.identity pY) (.tensor cj
      (.identity pYd))))))).length = (decoderUnits (CExpr.comp (.table l pl ql) (.tensor (.identity qY)
        (.tensor e (.identity qYd))))).length := by
    rw [hWX, hrdc]; simp [decoderUnits]
  generalize islandSites fc c₁ cj e = sC at hlsc hlfc hbdc Hc
  have bc := (CExpr.expandVars_spec X ws cj hc).2
  have bc' := (CExpr.expandVars_spec Xe ws' e hc').2
  simp only at bc bc'
  refine ⟨by simp [hlsc], by simp [hlfc], fun s hs i hi => by have := hbdc s hs i hi; simpa using this, hRo, ?_⟩
  intro y hy
  have hyc : y.length = pc.length := by simpa using hy
  have bW : ∀ p ∈ whiskerMarks pc Y Ec, p < Expr.arity (Expr.tensor (Expr.id (S := S) Y) (Expr.tensor Ec (Expr.id Yv))) := by
    intro p hp
    simp only [whiskerMarks, List.map_nil, List.nil_append, List.append_nil, List.mem_map] at hp
    obtain ⟨p', ⟨q, hq, rfl⟩, rfl⟩ := hp
    have := bc q hq
    simp only [Expr.arity]
    omega
  constructor
  · intro hno ρ
    refine halfU_comp_eq_zero_right complete E₁ _ (by simp) ?_
    simp only [List.length_nil, List.drop_zero]
    simp only [liftU]
    rw [atUnit_liftSum_comp A dim σ P mat Pi readers Θ code hr complete ρ E₂ _ y (by simp)]
    simp only [List.length_nil, List.drop_zero, List.take_zero]
    have h0 : liftU A dim σ P mat Pi readers Θ code hr ρ (Expr.tensor (Expr.id Y) (Expr.tensor Ec (Expr.id Yv)))
        (whiskerMarks pc Y Ec) y = 0 := by
      refine liftU_tensor_eq_zero complete (Expr.id Y) _ (by simp) (Or.inr ?_)
      simp only [List.length_nil, List.drop_zero]
      refine liftU_tensor_eq_zero complete Ec (Expr.id Yv) bc (Or.inl ?_)
      rw [← hyc, List.take_length]
      exact liftU_eq_zero_of_halfU ((Hc y hyc).1 hno _)
    simp only [liftU, whiskerMarks] at h0
    rw [h0, Matrix.zero_mul]
  · intro hyes ρ
    have hkp : keptPos sC.1 (List.map (fun x => x + 1) [] ++ List.map (fun x => x + (1 + Expr.arity Esl))
        (List.map (fun x => x + 1) [] ++ List.map (fun x => x + (1 + Expr.arity (Expr.id (S := S) Y)))
          (List.map (fun x => x + 1) pc' ++ List.map (fun x => x + (1 + Expr.arity Ec')) []))) =
        nilCompMarks (whiskerMarks (keptPos sC.1 pc') Y Ec') Esl := by
      simp only [nilCompMarks, whiskerMarks, List.map_nil, List.nil_append, List.append_nil, keptPos_map]
    rw [hkp]
    have hpub := liftSum_comp_assoc A dim σ P mat Pi readers Θ code hr complete (leftLift σ [a] ρ) E₁ E₂
      (Expr.tensor (Expr.id Y) (Expr.tensor Ec (Expr.id Yv))) (pf := []) (pg := []) (ph := whiskerMarks pc Y Ec) y
      (by simp) (by simp)
    have hlv : (keptVals sC.1 y).length = (keptPos sC.1 pc').length := length_keptVals hlsc (fun s hs i hi =>
      hyc ▸ hbdc s hs i hi)
    have bk : ∀ p ∈ keptPos sC.1 pc', p < Expr.arity Ec' := fun p hp => bc' p (keptPos_sub _ _ p hp)
    have hst := halfU_strip_step (A := A) (Pi := Pi) (Θ := Θ) (code := code) (hr := hr) complete readers_complete
      aV a hσv hσa Ec bc hyc Ec' bk hlv cp Esl (Expr.comp E₁ E₂) (R _) (R _) D D' strip hsl (hJ _) hstrip hDl hDr
      ((Hc y hyc).2 hyes) ρ
    refine hst.trans ?_
    congr 1
    simp only [halfU, liftU]
    congr 1
    simp only [nilCompMarks, whiskerMarks, List.map_nil, List.nil_append, List.append_nil] at hpub ⊢
    exact congrArg (atUnit A) hpub

end SymPlGH.Paper.Section14Record
