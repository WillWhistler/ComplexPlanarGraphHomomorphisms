module

public import SymPlGH.Paper.Section14RecordPlusEntryIslandTreeProd
public import SymPlGH.Evaluation.Odd.Record.MidIdxSplit

/-!
# The bracketing of a forest in the tree relation (Lemma 14.37, Section 14.10)

The expansion `D⁺` nests the further legs of an equality tensor on the left, the island core on the right. A forest of
three trees nested on the right matching an enlarged tree, the same forest nested on the left matches it as well
(`treeMatch_reassoc`): the two equality tensors are forced, the island sites move only the forced positions
(`islandSitesU_append`), the halves agree by the coassociativity of the equality tensor (`halfU_dup_assoc`), and the
strings agree up to the association of their concatenation (`railHalf_castWord`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section14Record

open Matrix SymPlGH.Evaluation.Odd.Record
open SymPlGH.Record.Direct (CExpr CompressedExpansion OExpr WordProgram castSource castTarget)
open scoped BigOperators Kronecker

variable {n : ℕ} {S : CouponSignature n} {𝕜 : Type} [CommRing 𝕜] {Λ : Type} [Fintype Λ] [DecidableEq Λ]
  {H : Type} [Group H] {G : Type} [Fintype G] {d : ℕ}

theorem cast_assoc_triMk {dim : Fin n → ℕ} (x y e : List (Fin n)) (h : (x ++ y) ++ e = x ++ (y ++ e))
    (ox : WordIdx dim x) (oy : WordIdx dim y) (oe : WordIdx dim e) :
    cast (congrArg (WordIdx dim) h) ((appendEquiv dim (x ++ y) e).symm ((appendEquiv dim x y).symm (ox, oy), oe)) =
      triMk x y e ox oy oe := by
  have k := appendEquiv_assoc_symm_apply dim x y e h ((appendEquiv dim x y).symm (ox, oy)) oe
  simp only [Equiv.apply_symm_apply] at k
  rw [triMk, ← k, Equiv.symm_apply_apply]

theorem sigma_castTarget {u v v' : List (Fin n)} (h : v = v') (E : OExpr S u v) :
    (⟨u, v, E⟩ : Σ u v, OExpr S u v) = ⟨u, v', castTarget h E⟩ := by
  subst h; rfl

theorem keptVals_app {d : ℕ} (s₁ s₂ : List (Option ℕ)) (y : List (Fin d)) :
    keptVals (s₁ ++ s₂) y = keptVals s₁ y ++ keptVals s₂ y := by
  unfold keptVals; rw [List.filterMap_append]

theorem keptVals_shift_pre {d : ℕ} (k : ℕ) (pre y : List (Fin d)) (hk : k = pre.length) (src : List (Option ℕ)) :
    keptVals (shiftSrc k src) (pre ++ y) = keptVals src y := by
  subst hk; exact keptVals_append_right

theorem keptPos_congr : ∀ (src src' : List (Option ℕ)), src.map Option.isSome = src'.map Option.isSome →
    ∀ ps : List ℕ, keptPos src ps = keptPos src' ps
  | [], [], _, _ => rfl
  | [], _ :: _, h, _ => by simp at h
  | _ :: _, [], h, _ => by simp at h
  | s :: src, s' :: src', h, ps => by
      simp only [List.map_cons, List.cons.injEq] at h
      cases ps with
      | nil => cases src <;> cases src' <;> rfl
      | cons p ps =>
          have ih := keptPos_congr src src' h.2 ps
          cases s <;> cases s' <;> simp_all [keptPos, List.zip_cons_cons, List.filterMap_cons]

section Cast

variable {A : RegAlgebra Λ 𝕜} {dim : Fin n → ℕ} {σ : Fin n → H}
  {P : H → ∀ a, RefPassage Λ (Fin (dim a)) 𝕜}
  {mat : ∀ k, Matrix (WordIdx dim (S.output k)) (WordIdx dim (S.input k)) 𝕜}
  {Pi : H → G → Matrix (Λ × Λ) (Λ × Λ) 𝕜} {readers : Fin n → ℕ}
  {Θ : H → ∀ a, Fin (readers a) → Matrix (Λ × WordIdx dim [a]) (Λ × WordIdx dim [a]) 𝕜}
  {code : G ↪ Fin d} {hr : ∀ a, readers a ≤ d}

theorem halfU_castTarget {u v v' : List (Fin n)} (h : v = v') (E : OExpr S u v) (ρ : H) (ps : List ℕ)
    (y : List (Fin d)) (i : Λ) (o : WordIdx dim v') (z : WordIdx dim u) (j : Λ) :
    halfU A dim σ P mat Pi readers Θ code hr ρ (castTarget h E) ps y (i, o) (z, j) =
      halfU A dim σ P mat Pi readers Θ code hr ρ E ps y (i, cast (congrArg (WordIdx dim) h.symm) o) (z, j) := by
  subst h; rfl

/-- **`railHalf` along an equality of strings.** -/
theorem railHalf_castWord (aV a : Fin n) (R : ∀ v : List (Fin n), WordIdx dim v → WordIdx dim ([aV] ++ (v ++ [a])) → 𝕜)
    (cpv : Matrix (WordIdx dim [a]) (WordIdx dim [aV]) 𝕜) (ρ : H) {v v' : List (Fin n)} (h : v = v')
    (Hf : Matrix (Λ × WordIdx dim v) (WordIdx dim [a] × Λ) 𝕜) (Hf' : Matrix (Λ × WordIdx dim v') (WordIdx dim [a] × Λ) 𝕜)
    (hH : ∀ s m c t, Hf' (s, m) (c, t) = Hf (s, cast (congrArg (WordIdx dim) h.symm) m) (c, t))
    (i : Λ) (o : WordIdx dim v') (z : WordIdx dim ([aV] ++ ([aV] ++ [a]))) (j : Λ) :
    railHalf σ P aV a (R v') cpv ρ Hf' (i, o) (z, j) =
      railHalf σ P aV a (R v) cpv ρ Hf (i, cast (congrArg (WordIdx dim) h.symm) o) (z, j) := by
  subst h
  simp only [cast_eq] at hH ⊢
  have : Hf' = Hf := by ext ⟨s, m⟩ ⟨c, t⟩; exact hH s m c t
  rw [this]

end Cast

section Assoc

variable (A : RegAlgebra Λ 𝕜) (dim : Fin n → ℕ) (σ : Fin n → H)
  (P : H → ∀ a, RefPassage Λ (Fin (dim a)) 𝕜)
  (mat : ∀ k, Matrix (WordIdx dim (S.output k)) (WordIdx dim (S.input k)) 𝕜)
  (Pi : H → G → Matrix (Λ × Λ) (Λ × Λ) 𝕜) (readers : Fin n → ℕ)
  (Θ : H → ∀ a, Fin (readers a) → Matrix (Λ × WordIdx dim [a]) (Λ × WordIdx dim [a]) 𝕜)
  (code : G ↪ Fin d) (hr : ∀ a, readers a ≤ d)
  (X : CompressedExpansion S) (ws : WordProgram) (fc : Fin S.coupons → Bool) (a : Fin n)

/-- **The variables of a tree are those of its local tensors**, and it reads the colour wire. -/
def VarsAcc (F : CExpr S) : Prop :=
  ∀ {u v : List (Fin n)} (E : OExpr S u v) (ps : List ℕ), CExpr.expandVars X ws F = some (⟨u, v, E⟩, ps) →
    u = [a] ∧ ((wrapUnits F).map WrapUnit.nVars).sum = ps.length

end Assoc

section Reassoc

variable {A : RegAlgebra Λ 𝕜} {dim : Fin n → ℕ} {σ : Fin n → H}
  {P : H → ∀ a, RefPassage Λ (Fin (dim a)) 𝕜}
  {mat : ∀ k, Matrix (WordIdx dim (S.output k)) (WordIdx dim (S.input k)) 𝕜}
  {Pi : H → G → Matrix (Λ × Λ) (Λ × Λ) 𝕜} {readers : Fin n → ℕ}
  {Θ : H → ∀ a, Fin (readers a) → Matrix (Λ × WordIdx dim [a]) (Λ × WordIdx dim [a]) 𝕜}
  {code : G ↪ Fin d} {hr : ∀ a, readers a ≤ d}
  {X Xe : CompressedExpansion S} {ws ws' : WordProgram} {fc : Fin S.coupons → Bool} {c₁ : Fin d} {aV a : Fin n}
  {R : ∀ v : List (Fin n), WordIdx dim v → WordIdx dim ([aV] ++ (v ++ [a])) → 𝕜} {cp : Expr S [aV] [a]}

set_option maxHeartbeats 4000000 in
/-- **A forest of three trees nested on the right matching an enlarged tree, nested on the left matches it.** -/
theorem treeMatch_reassoc (complete : ∀ t, ∑ g, Pi t g = 1) (readers_complete : ∀ l a, ∑ i, Θ l a i = 1)
    {FA FB FC e : CExpr S} (dupC : CExpr S) (Edup : OExpr S [a] [a, a]) (pd : ℕ)
    (hdupX : CExpr.expandVars X ws dupC = some (⟨[a], [a, a], Edup⟩, [pd]))
    (ud : WrapUnit S) (hdupU : wrapUnits dupC = [ud]) (hfd : fc ud.1 = true) (hnd : ud.nVars = 1)
    (hdupZ : ∀ (ρ : H) (t : Fin d), t ≠ c₁ → liftSum A dim σ P mat Pi readers Θ code hr ρ Edup [pd] [t] = 0)
    (hdupE : ∀ ρ : H, liftSum A dim σ P mat Pi readers Θ code hr ρ Edup [pd] [c₁] =
      liftSum A dim σ P mat Pi readers Θ code hr ρ Edup [] [])
    (hco : ∀ (x₁ x₂ x₃ : WordIdx dim [a]) (c : WordIdx dim [a]),
      ∑ c₁, Expr.value dim mat Edup ((appendEquiv dim [a] [a]).symm (x₁, x₂)) c₁ *
          Expr.value dim mat Edup ((appendEquiv dim [a] [a]).symm (c₁, x₃)) c =
        ∑ c₂, Expr.value dim mat Edup ((appendEquiv dim [a] [a]).symm (x₂, x₃)) c₂ *
          Expr.value dim mat Edup ((appendEquiv dim [a] [a]).symm (x₁, c₂)) c)
    (hAa : VarsAcc X ws a FA) (hBa : VarsAcc X ws a FB) (hCa : VarsAcc X ws a FC)
    (h : TreeMatch A dim σ P mat Pi readers Θ code hr X Xe ws ws' fc c₁ aV a R cp
      (.comp dupC (.tensor FA (.comp dupC (.tensor FB FC)))) e) :
    TreeMatch A dim σ P mat Pi readers Θ code hr X Xe ws ws' fc c₁ aV a R cp
      (.comp dupC (.tensor (.comp dupC (.tensor FA FB)) FC)) e := by
  intro u v E ps hE
  obtain ⟨u₀, v₀, w₀, e₁, e₂, p₁, p₂, he₁, he₂, hEq, rfl⟩ := expandVars_comp_inv hE
  rw [hdupX] at he₁
  simp only [Option.some.injEq, Prod.mk.injEq] at he₁
  obtain ⟨hs, rfl⟩ := he₁
  cases hs
  obtain ⟨u₁, v₁, u₂, v₂, eL, EC, pL, pC, hL, hC, hEq₂, rfl⟩ := expandVars_tensor_inv he₂
  obtain ⟨u₃, v₃, w₃, e₃, e₄, p₃, p₄, he₃, he₄, hEq₃, rfl⟩ := expandVars_comp_inv hL
  rw [hdupX] at he₃
  simp only [Option.some.injEq, Prod.mk.injEq] at he₃
  obtain ⟨hs, rfl⟩ := he₃
  cases hs
  obtain ⟨u₄, v₄, u₅, v₅, EA, EB, pA, pB, hA, hB, hEq₄, rfl⟩ := expandVars_tensor_inv he₄
  obtain ⟨hua, hsa⟩ := hAa EA pA hA
  obtain ⟨hub, hsb⟩ := hBa EB pB hB
  obtain ⟨huc, hsc⟩ := hCa EC pC hC
  subst hua hub huc
  cases hEq₄
  cases hEq₃
  cases hEq₂
  cases hEq
  have hRN := expandVars_comp_eq hdupX (expandVars_tensor_eq hA (expandVars_comp_eq hdupX (expandVars_tensor_eq hB hC)))
  obtain ⟨hu, E'R, psE, heR, hlsR, hlfR, hbdR, hrdR, HR⟩ := h _ _ hRN
  refine ⟨rfl, castTarget (List.append_assoc v₄ v₅ v₂).symm E'R, psE,
    heR.trans (by rw [sigma_castTarget (List.append_assoc v₄ v₅ v₂).symm]), ?_⟩
  -- the island sites
  have hR0 : (readoutUnits fc 0 [ud]).length = ([] : List (Fin S.coupons × ℕ)).length := by
    simp [readoutUnits, hfd]
  have hU1 : islandSitesU fc c₁ [ud] [] = ([], [some c₁]) := by
    have h0 : ud.2.1.count true = 0 ∧ ud.2.2.count true = 0 := by
      simp only [WrapUnit.nVars] at hnd; omega
    simp [islandSitesU, unitsForced, hfd, h0.1, h0.2]
  have hWL : wrapUnits (CExpr.comp dupC (.tensor (.comp dupC (.tensor FA FB)) FC)) =
      [ud] ++ (([ud] ++ (wrapUnits FA ++ wrapUnits FB)) ++ wrapUnits FC) := by simp [wrapUnits, hdupU]
  have hWR : wrapUnits (CExpr.comp dupC (.tensor FA (.comp dupC (.tensor FB FC)))) =
      [ud] ++ (wrapUnits FA ++ ([ud] ++ (wrapUnits FB ++ wrapUnits FC))) := by simp [wrapUnits, hdupU]
  set rA := (readoutUnits fc 0 (wrapUnits FA)).length with hrA
  set rB := (readoutUnits fc 0 (wrapUnits FB)).length with hrB
  set rC := (readoutUnits fc 0 (wrapUnits FC)).length with hrC
  have hRL : (readoutUnits fc 0 (wrapUnits (CExpr.comp dupC (.tensor (.comp dupC (.tensor FA FB)) FC)))).length =
      rA + rB + rC := by
    rw [hWL]
    simp only [readoutUnits_append, List.length_append, length_readoutUnits_off fc _ (wrapUnits FA),
      length_readoutUnits_off fc _ (wrapUnits FB), length_readoutUnits_off fc _ (wrapUnits FC)]
    simp [readoutUnits, hfd]
    omega
  have hRR : (readoutUnits fc 0 (wrapUnits (CExpr.comp dupC (.tensor FA (.comp dupC (.tensor FB FC)))))).length =
      rA + rB + rC := by
    rw [hWR]
    simp only [readoutUnits_append, List.length_append, length_readoutUnits_off fc _ (wrapUnits FA),
      length_readoutUnits_off fc _ (wrapUnits FB), length_readoutUnits_off fc _ (wrapUnits FC)]
    simp [readoutUnits, hfd]
    omega
  set D := decoderUnits e with hDdef
  have hlD : D.length = rA + rB + rC := by rw [← hrdR, hRR]
  set DA := D.take rA with hDA
  set DB := (D.drop rA).take rB with hDB
  set DC := (D.drop rA).drop rB with hDC
  have hlA : DA.length = rA := by simp [hDA]; omega
  have hlB : DB.length = rB := by simp [hDB]; omega
  have hDsp : D = DA ++ (DB ++ DC) := by simp [hDA, hDB, hDC]
  set sA := islandSitesU fc c₁ (wrapUnits FA) DA with hsA
  set sB := islandSitesU fc c₁ (wrapUnits FB) DB with hsB
  set sC := islandSitesU fc c₁ (wrapUnits FC) DC with hsC
  have hSL : islandSites fc c₁ (.comp dupC (.tensor (.comp dupC (.tensor FA FB)) FC)) e =
      catSites ([], [some c₁]) (catSites (catSites ([], [some c₁]) (catSites sA sB)) sC) := by
    rw [islandSites_eq_U, hWL, ← hDdef, show D = [] ++ (([] ++ (DA ++ DB)) ++ DC) by simp [hDsp]]
    rw [islandSitesU_append _ _ _ _ _ _ hR0, hU1, islandSitesU_append _ _ _ _ _ _ (by
      simp only [readoutUnits_append, List.length_append, length_readoutUnits_off fc _ (wrapUnits FA),
        length_readoutUnits_off fc _ (wrapUnits FB), List.length_nil]
      simp [readoutUnits, hfd, hlA, hlB, hrA, hrB]),
      islandSitesU_append _ _ _ _ _ _ hR0, hU1, islandSitesU_append _ _ _ _ _ _ hlA.symm]
  have hSR : islandSites fc c₁ (.comp dupC (.tensor FA (.comp dupC (.tensor FB FC)))) e =
      catSites ([], [some c₁]) (catSites sA (catSites ([], [some c₁]) (catSites sB sC))) := by
    rw [islandSites_eq_U, hWR, ← hDdef, show D = [] ++ (DA ++ ([] ++ (DB ++ DC))) by simp [hDsp]]
    rw [islandSitesU_append _ _ _ _ _ _ hR0, hU1, islandSitesU_append _ _ _ _ _ _ hlA.symm,
      islandSitesU_append _ _ _ _ _ _ hR0, hU1, islandSitesU_append _ _ _ _ _ _ hlB.symm]
  rw [hSR] at hlsR hlfR hbdR HR
  rw [hSL]
  have hfa : sA.2.length = pA.length := by rw [hsA]; simp only [islandSitesU]; rw [length_unitsForced_eq, hsa]
  have hfb : sB.2.length = pB.length := by rw [hsB]; simp only [islandSitesU]; rw [length_unitsForced_eq, hsb]
  have hfc : sC.2.length = pC.length := by rw [hsC]; simp only [islandSitesU]; rw [length_unitsForced_eq, hsc]
  have hba : ∀ s ∈ sA.1, ∀ i ∈ s, i < pA.length := fun s hs i hi => by
    have := islandSitesU_src_bound fc c₁ _ _ s hs i hi; rwa [hsa] at this
  have hbb : ∀ s ∈ sB.1, ∀ i ∈ s, i < pB.length := fun s hs i hi => by
    have := islandSitesU_src_bound fc c₁ _ _ s hs i hi; rwa [hsb] at this
  have hbc : ∀ s ∈ sC.1, ∀ i ∈ s, i < pC.length := fun s hs i hi => by
    have := islandSitesU_src_bound fc c₁ _ _ s hs i hi; rwa [hsc] at this
  clear_value sA sB sC
  obtain ⟨sa, fa⟩ := sA
  obtain ⟨sb, fb⟩ := sB
  obtain ⟨sc, fc'⟩ := sC
  simp only at hfa hfb hfc hba hbb hbc
  simp only [catSites] at hlsR hlfR hbdR HR ⊢
  refine ⟨by simp [shiftSrc] at hlsR ⊢; omega, by simp [hfa, hfb]; omega, ?_, by rw [hRL, hlD], ?_⟩
  · intro s hs i hi
    simp only [shiftSrc, List.nil_append, List.map_append, List.map_map, List.mem_append, List.mem_map,
      Function.comp] at hs
    rcases hs with (⟨s₀, hs₀, rfl⟩ | ⟨s₀, hs₀, rfl⟩) | ⟨s₀, hs₀, rfl⟩
    · obtain ⟨i₀, hi₀, rfl⟩ := Option.mem_map.mp hi
      obtain ⟨i₁, hi₁, rfl⟩ := Option.mem_map.mp hi₀
      have := hba s₀ hs₀ i₁ hi₁; simp; omega
    · obtain ⟨i₀, hi₀, rfl⟩ := Option.mem_map.mp hi
      obtain ⟨i₁, hi₁, rfl⟩ := Option.mem_map.mp hi₀
      obtain ⟨i₂, hi₂, rfl⟩ := Option.mem_map.mp hi₁
      have := hbb s₀ hs₀ i₂ hi₂; simp; omega
    · obtain ⟨i₀, hi₀, rfl⟩ := Option.mem_map.mp hi
      obtain ⟨i₁, hi₁, rfl⟩ := Option.mem_map.mp hi₀
      have := hbc s₀ hs₀ i₁ hi₁; simp; omega
  intro y hy
  rcases y with _ | ⟨t₁, y₁⟩
  · exact absurd hy (by simp <;> omega)
  obtain ⟨y₂, yC, rfl, hy₂⟩ : ∃ y₂ yC, y₁ = y₂ ++ yC ∧ y₂.length = 1 + pA.length + pB.length :=
    ⟨y₁.take (1 + pA.length + pB.length), y₁.drop (1 + pA.length + pB.length), (List.take_append_drop _ _).symm,
      by simp at hy ⊢ <;> omega⟩
  rcases y₂ with _ | ⟨t₂, y₃⟩
  · exact absurd hy₂ (by simp <;> omega)
  obtain ⟨yA, yB, rfl, hyA⟩ : ∃ yA yB, y₃ = yA ++ yB ∧ yA.length = pA.length :=
    ⟨y₃.take pA.length, y₃.drop pA.length, (List.take_append_drop _ _).symm, by simp at hy₂ ⊢ <;> omega⟩
  have hyB : yB.length = pB.length := by simp at hy₂; omega
  have hyC : yC.length = pC.length := by simp at hy hy₂; omega
  have hokL : ForcedOK ([some c₁] ++ ([some c₁] ++ (fa ++ fb) ++ fc')) (t₁ :: ((t₂ :: (yA ++ yB)) ++ yC)) ↔
      t₁ = c₁ ∧ t₂ = c₁ ∧ ForcedOK fa yA ∧ ForcedOK fb yB ∧ ForcedOK fc' yC := by
    rw [show t₁ :: ((t₂ :: (yA ++ yB)) ++ yC) = [t₁] ++ (([t₂] ++ (yA ++ yB)) ++ yC) from rfl,
      forcedOK_append_iff rfl, forcedOK_append_iff (by simp <;> omega), forcedOK_append_iff rfl,
      forcedOK_append_iff (by omega), forcedOK_single_iff, forcedOK_single_iff]
    tauto
  have hokR : ForcedOK ([some c₁] ++ (fa ++ ([some c₁] ++ (fb ++ fc')))) (t₁ :: (yA ++ (t₂ :: (yB ++ yC)))) ↔
      t₁ = c₁ ∧ t₂ = c₁ ∧ ForcedOK fa yA ∧ ForcedOK fb yB ∧ ForcedOK fc' yC := by
    rw [show t₁ :: (yA ++ (t₂ :: (yB ++ yC))) = [t₁] ++ (yA ++ ([t₂] ++ (yB ++ yC))) from rfl,
      forcedOK_append_iff rfl, forcedOK_append_iff (by omega), forcedOK_append_iff rfl,
      forcedOK_append_iff (by omega), forcedOK_single_iff, forcedOK_single_iff]
    tauto
  have hyR : (t₁ :: (yA ++ (t₂ :: (yB ++ yC)))).length =
      (List.map (fun x => x + 1) [pd] ++ List.map (fun x => x + (1 + Expr.arity Edup))
        (List.map (fun x => x + 1) pA ++ List.map (fun x => x + (1 + Expr.arity EA))
          (List.map (fun x => x + 1) [pd] ++ List.map (fun x => x + (1 + Expr.arity Edup))
            (List.map (fun x => x + 1) pB ++ List.map (fun x => x + (1 + Expr.arity EB)) pC)))).length := by
    simp; omega
  have bD1 : ∀ p ∈ ([pd] : List ℕ), p < Expr.arity Edup := by
    have := (CExpr.expandVars_spec X ws dupC hdupX).2; simpa using this
  have bA := (CExpr.expandVars_spec X ws FA hA).2
  have bB := (CExpr.expandVars_spec X ws FB hB).2
  simp only at bA bB
  have bAB : ∀ p ∈ List.map (fun x => x + 1) pA ++ List.map (fun x => x + (1 + Expr.arity EA)) pB,
      p < Expr.arity (Expr.tensor EA EB) := by
    intro p hp
    simp only [List.mem_append, List.mem_map] at hp
    simp only [Expr.arity]
    rcases hp with ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩
    · have := bA q hq; omega
    · have := bB q hq; omega
  have bBC : ∀ p ∈ List.map (fun x => x + 1) pB ++ List.map (fun x => x + (1 + Expr.arity EB)) pC,
      p < Expr.arity (Expr.tensor EB EC) := by
    have bC := (CExpr.expandVars_spec X ws FC hC).2
    simp only at bC
    intro p hp
    simp only [List.mem_append, List.mem_map] at hp
    simp only [Expr.arity]
    rcases hp with ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩
    · have := bB q hq; omega
    · have := bC q hq; omega
  have bL1 : ∀ p ∈ List.map (fun x => x + 1) [pd] ++ List.map (fun x => x + (1 + Expr.arity Edup))
      (List.map (fun x => x + 1) pA ++ List.map (fun x => x + (1 + Expr.arity EA)) pB),
      p < Expr.arity (Expr.comp Edup (Expr.tensor EA EB)) := by
    intro p hp
    simp only [List.mem_append, List.mem_map, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
      or_false] at hp
    simp only [Expr.arity]
    rcases hp with rfl | ⟨q, hq, rfl⟩
    · have := bD1 pd (by simp); omega
    · have := bAB q (by simpa using hq); simp only [Expr.arity] at this; omega
  have bL1' : ∀ p ∈ List.map (fun x => x + 1) [] ++ List.map (fun x => x + (1 + Expr.arity Edup))
      (List.map (fun x => x + 1) pA ++ List.map (fun x => x + (1 + Expr.arity EA)) pB),
      p < Expr.arity (Expr.comp Edup (Expr.tensor EA EB)) := fun p hp => bL1 p
        (List.mem_append_right _ (by simpa only [List.map_nil, List.nil_append] using hp))
  have hLs : ∀ ρ', halfU A dim σ P mat Pi readers Θ code hr ρ' (Expr.comp Edup ((Expr.comp Edup (Expr.tensor EA EB)).tensor EC))
      (List.map (fun x => x + 1) [pd] ++ List.map (fun x => x + (1 + Expr.arity Edup))
        (List.map (fun x => x + 1) (List.map (fun x => x + 1) [pd] ++ List.map (fun x => x + (1 + Expr.arity Edup))
          (List.map (fun x => x + 1) pA ++ List.map (fun x => x + (1 + Expr.arity EA)) pB)) ++
        List.map (fun x => x + (1 + (Expr.comp Edup (Expr.tensor EA EB)).arity)) pC))
      (c₁ :: ((c₁ :: (yA ++ yB)) ++ yC)) =
      halfU A dim σ P mat Pi readers Θ code hr ρ' (Expr.comp Edup ((Expr.comp Edup (Expr.tensor EA EB)).tensor EC))
        (nilCompMarks (compM (nilCompMarks (compM pA pB EA) Edup) pC (Expr.comp Edup (Expr.tensor EA EB))) Edup)
        (yA ++ yB ++ yC) := by
    intro ρ'
    have hle := LiftEq.comp (yf := [c₁]) (yf' := []) (pf' := []) complete bD1 (by simp) rfl rfl hdupE
      (LiftEq.tensor (yf := [c₁] ++ (yA ++ yB)) (yf' := [] ++ (yA ++ yB)) complete bL1 bL1'
        (by simp; omega) (by simp; omega)
        (LiftEq.comp (yf := [c₁]) (yf' := []) (pf' := []) complete bD1 (by simp) rfl rfl hdupE (LiftEq.refl _ _ _))
        (LiftEq.refl EC pC yC))
    simp only [halfU, liftU]
    rw [show c₁ :: ((c₁ :: (yA ++ yB)) ++ yC) = [c₁] ++ (([c₁] ++ (yA ++ yB)) ++ yC) from rfl, hle ρ']
    rfl
  have hRs : ∀ ρ', halfU A dim σ P mat Pi readers Θ code hr ρ' (Expr.comp Edup (EA.tensor (Expr.comp Edup (Expr.tensor EB EC))))
      (List.map (fun x => x + 1) [pd] ++ List.map (fun x => x + (1 + Expr.arity Edup))
        (List.map (fun x => x + 1) pA ++ List.map (fun x => x + (1 + Expr.arity EA))
          (List.map (fun x => x + 1) [pd] ++ List.map (fun x => x + (1 + Expr.arity Edup))
            (List.map (fun x => x + 1) pB ++ List.map (fun x => x + (1 + Expr.arity EB)) pC))))
      (c₁ :: (yA ++ (c₁ :: (yB ++ yC)))) =
      halfU A dim σ P mat Pi readers Θ code hr ρ' (Expr.comp Edup (EA.tensor (Expr.comp Edup (Expr.tensor EB EC))))
        (nilCompMarks (compM pA (nilCompMarks (compM pB pC EB) Edup) EA) Edup) (yA ++ (yB ++ yC)) := by
    intro ρ'
    have hle := LiftEq.comp (yf := [c₁]) (yf' := []) (pf' := []) complete bD1 (by simp) rfl rfl hdupE
      (LiftEq.tensor (yf := yA) (yf' := yA) complete bA bA hyA hyA (LiftEq.refl EA pA yA)
        (LiftEq.comp (yf := [c₁]) (yf' := []) (pf' := []) (g := Expr.tensor EB EC) (g' := Expr.tensor EB EC)
          (yg := yB ++ yC) (yg' := yB ++ yC)
          (pg := List.map (fun x => x + 1) pB ++ List.map (fun x => x + (1 + Expr.arity EB)) pC)
          (pg' := List.map (fun x => x + 1) pB ++ List.map (fun x => x + (1 + Expr.arity EB)) pC)
          complete bD1 (by simp) rfl rfl hdupE (LiftEq.refl _ _ _)))
    simp only [halfU, liftU]
    rw [show c₁ :: (yA ++ (c₁ :: (yB ++ yC))) = [c₁] ++ (yA ++ ([c₁] ++ (yB ++ yC))) from rfl, hle ρ']
    rfl
  have hco' := fun ρ' i oA oB oC c j => halfU_dup_assoc (A := A) (σ := σ) (P := P) (mat := mat) (Pi := Pi)
    (Θ := Θ) (code := code) (hr := hr) (pC := pC) (yC := yC) complete readers_complete a Edup EA EB EC bA bB hyA hyB hco
    ρ' i oA oB oC c j
  have hdec : ∀ o : WordIdx dim ((v₄ ++ v₅) ++ v₂), o = (appendEquiv dim (v₄ ++ v₅) v₂).symm
      ((appendEquiv dim v₄ v₅).symm ((appendEquiv dim v₄ v₅ (appendEquiv dim (v₄ ++ v₅) v₂ o).1).1,
        (appendEquiv dim v₄ v₅ (appendEquiv dim (v₄ ++ v₅) v₂ o).1).2), (appendEquiv dim (v₄ ++ v₅) v₂ o).2) := by
    intro o; simp
  have hLR : ∀ ρ' (s : Λ) (m : WordIdx dim ((v₄ ++ v₅) ++ v₂)) (c : WordIdx dim [a]) (t : Λ),
      halfU A dim σ P mat Pi readers Θ code hr ρ' (Expr.comp Edup ((Expr.comp Edup (Expr.tensor EA EB)).tensor EC))
        (List.map (fun x => x + 1) [pd] ++ List.map (fun x => x + (1 + Expr.arity Edup))
          (List.map (fun x => x + 1) (List.map (fun x => x + 1) [pd] ++ List.map (fun x => x + (1 + Expr.arity Edup))
            (List.map (fun x => x + 1) pA ++ List.map (fun x => x + (1 + Expr.arity EA)) pB)) ++
          List.map (fun x => x + (1 + (Expr.comp Edup (Expr.tensor EA EB)).arity)) pC))
        (c₁ :: ((c₁ :: (yA ++ yB)) ++ yC)) (s, m) (c, t) =
      halfU A dim σ P mat Pi readers Θ code hr ρ' (Expr.comp Edup (EA.tensor (Expr.comp Edup (Expr.tensor EB EC))))
        (List.map (fun x => x + 1) [pd] ++ List.map (fun x => x + (1 + Expr.arity Edup))
          (List.map (fun x => x + 1) pA ++ List.map (fun x => x + (1 + Expr.arity EA))
            (List.map (fun x => x + 1) [pd] ++ List.map (fun x => x + (1 + Expr.arity Edup))
              (List.map (fun x => x + 1) pB ++ List.map (fun x => x + (1 + Expr.arity EB)) pC))))
        (c₁ :: (yA ++ (c₁ :: (yB ++ yC)))) (s, cast (congrArg (WordIdx dim) (List.append_assoc v₄ v₅ v₂)) m) (c, t) := by
    intro ρ' s m c t
    rw [hLs ρ', hRs ρ', hdec m, cast_assoc_triMk v₄ v₅ v₂ (List.append_assoc v₄ v₅ v₂)]
    exact hco' ρ' s _ _ _ c t
  have hsAb : ∀ s ∈ sa, ∀ i ∈ s, i < yA.length := fun s hs i hi => hyA ▸ hba s hs i hi
  have hsBb : ∀ s ∈ sb, ∀ i ∈ s, i < yB.length := fun s hs i hi => hyB ▸ hbb s hs i hi
  have hkvAB : keptVals (sa ++ shiftSrc fa.length sb) (yA ++ yB) = keptVals sa yA ++ keptVals sb yB := by
    rw [keptVals_app, keptVals_append_left hsAb, keptVals_shift_pre _ _ _ (by omega)]
  have hkvBC : keptVals (sb ++ shiftSrc fb.length sc) (yB ++ yC) = keptVals sb yB ++ keptVals sc yC := by
    rw [keptVals_app, keptVals_append_left hsBb, keptVals_shift_pre _ _ _ (by omega)]
  have hb1 : ∀ s ∈ ([] : List (Option ℕ)) ++ shiftSrc [some c₁].length (sa ++ shiftSrc fa.length sb), ∀ i ∈ s,
      i < ([c₁] ++ (yA ++ yB)).length := by
    intro s hs i hi
    simp only [List.nil_append, shiftSrc, List.map_append, List.map_map, List.mem_append, List.mem_map,
      Function.comp] at hs
    rcases hs with ⟨s₀, hs₀, rfl⟩ | ⟨s₀, hs₀, rfl⟩
    · obtain ⟨i₀, hi₀, rfl⟩ := Option.mem_map.mp hi
      have := hsAb s₀ hs₀ i₀ hi₀; simp; omega
    · obtain ⟨i₀, hi₀, rfl⟩ := Option.mem_map.mp hi
      obtain ⟨i₁, hi₁, rfl⟩ := Option.mem_map.mp hi₀
      have := hsBb s₀ hs₀ i₁ hi₁; simp; omega
  constructor
  · intro hno ρ
    rw [hokL] at hno
    by_cases h₁ : t₁ = c₁
    · subst t₁
      by_cases h₂ : t₂ = c₁
      · subst t₂
        have hnoR : ¬ ForcedOK ([some c₁] ++ (fa ++ ([some c₁] ++ (fb ++ fc'))))
            (c₁ :: (yA ++ (c₁ :: (yB ++ yC)))) := by
          rw [hokR]; exact fun hh => hno hh
        have hz := (HR _ hyR).1 hnoR
        ext ⟨i, o⟩ ⟨c, j⟩
        rw [Matrix.zero_apply, hLR ρ i o c j, hz ρ]
        rfl
      · refine halfU_comp_eq_zero_right complete Edup _ bD1 ?_
        simp only [List.length_singleton, List.drop_succ_cons, List.drop_zero]
        refine liftU_tensor_eq_zero complete _ EC bL1 (Or.inl ?_)
        rw [List.take_left' (by simp; omega)]
        simp only [liftU]
        rw [atUnit_liftSum_comp A dim σ P mat Pi readers Θ code hr complete _ Edup _ _ bD1]
        simp only [List.length_singleton, List.take_succ_cons, List.take_zero, hdupZ _ t₂ h₂]
        ext p q; simp [atUnit, Matrix.mul_apply]
    · refine halfU_comp_eq_zero_left complete Edup _ bD1 ?_
      simp only [List.length_singleton, List.take_succ_cons, List.take_zero]
      refine halfU_eq_zero_of_liftU ?_
      simp only [liftU, hdupZ ρ t₁ h₁]
      ext p q; simp [atUnit]
  · intro hyes ρ
    obtain ⟨h₁, h₂, ha, hb, hc⟩ := hokL.mp hyes
    subst t₁ t₂
    have hyesR := hokR.mpr ⟨rfl, rfl, ha, hb, hc⟩
    have heq := (HR _ hyR).2 hyesR ρ
    have hkp : keptPos ([] ++ shiftSrc [some c₁].length (([] ++ shiftSrc [some c₁].length (sa ++ shiftSrc fa.length sb)) ++
        shiftSrc ([some c₁] ++ (fa ++ fb)).length sc)) psE =
        keptPos ([] ++ shiftSrc [some c₁].length (sa ++ shiftSrc fa.length ([] ++ shiftSrc [some c₁].length
          (sb ++ shiftSrc fb.length sc)))) psE :=
      keptPos_congr _ _ (by simp [shiftSrc, List.map_map, Function.comp_def, Option.isSome_map]) psE
    have hkvL : keptVals ([] ++ shiftSrc [some c₁].length (([] ++ shiftSrc [some c₁].length
        (sa ++ shiftSrc fa.length sb)) ++ shiftSrc ([some c₁] ++ (fa ++ fb)).length sc))
        (c₁ :: ((c₁ :: (yA ++ yB)) ++ yC)) = keptVals sa yA ++ keptVals sb yB ++ keptVals sc yC := by
      rw [List.nil_append, show c₁ :: ((c₁ :: (yA ++ yB)) ++ yC) = [c₁] ++ (([c₁] ++ (yA ++ yB)) ++ yC) from rfl,
        keptVals_shift_pre [some c₁].length [c₁] _ rfl, keptVals_app, keptVals_append_left hb1, List.nil_append,
        keptVals_shift_pre [some c₁].length [c₁] _ rfl, hkvAB,
        keptVals_shift_pre ([some c₁] ++ (fa ++ fb)).length ([c₁] ++ (yA ++ yB)) _ (by simp; omega)]
    have hkvR : keptVals ([] ++ shiftSrc [some c₁].length (sa ++ shiftSrc fa.length ([] ++ shiftSrc [some c₁].length
        (sb ++ shiftSrc fb.length sc)))) (c₁ :: (yA ++ (c₁ :: (yB ++ yC)))) =
        keptVals sa yA ++ keptVals sb yB ++ keptVals sc yC := by
      rw [List.nil_append, show c₁ :: (yA ++ (c₁ :: (yB ++ yC))) = [c₁] ++ (yA ++ ([c₁] ++ (yB ++ yC))) from rfl,
        keptVals_shift_pre [some c₁].length [c₁] _ rfl, keptVals_app, keptVals_append_left hsAb,
        keptVals_shift_pre fa.length yA _ (by omega),
        List.nil_append, keptVals_shift_pre [some c₁].length [c₁] _ rfl, hkvBC, List.append_assoc]
    rw [hkp, hkvL, ← hkvR]
    ext ⟨i, o⟩ ⟨z, j⟩
    rw [halfU_castTarget, congrFun (congrFun heq _) _]
    exact (railHalf_castWord aV a R (Expr.value dim mat cp) ρ (List.append_assoc v₄ v₅ v₂).symm _ _
        (fun s m c t => hLR _ s m c t) i o z j).symm

end Reassoc

end SymPlGH.Paper.Section14Record
