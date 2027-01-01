module

public import SymPlGH.Even.Direct.RouteCore.RouteCorePlaces
public import SymPlGH.Evaluation.Odd.Record.Row.RowLeafLabels

/-!
# The visits of the island cores read by the walk

Lemma 14.36: the island cores visited by the walk (`visitedCores`) are exactly the island
cores reached by the walk of the nodes from the root (`RowVisitsAt`).

A token of the root carrying a site is the root token of a node reached by the walk, whose right lift is the first
component of the site (`exists_rowVisitsAt_of_site`): the sites of the tokens of the arms of a composite off the island
cores and the occurrences read at its output, and of the arms of a tensor product, are those of the arms at the lifts
the walk enters them with, and every other token of a node but its root carries no site. So a visited core is the
second arm, with its first token and the right lift, of an island composite reached by the walk
(`exists_rowVisitsAt_of_mem_visitedCores`), the converse of `rowVisit_mem_visitedCores`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record.EvenProg

open SymPlGH
open SymPlGH.Record.Direct (CExpr)

section VisitOfSite

variable {L : PlanarCounting.Statement.ExactFieldPresentation} {R : RecordDatum L} {n : ℕ} {S : CouponSignature n}
  {H : Type} [Group H] {readers : Fin n → ℕ} {d : ℕ} {code : R.Perms ↪ Fin d} {act : H → R.Perms → R.Perms}
  {inProgram outP : CExpr S → H} {ws : SymPlGH.Record.Direct.WordProgram}
  {mv : R.Perms → H → List (Σ a : Fin n, Fin (readers a)) → List (Σ a : Fin n, Fin (readers a))}
  {Z : Type} {AL : Z → LiftSelAlg n readers R.Perms H mv}
  {HoutL : (z : Z) → CExpr S → List (Fin d) → ℕ → H → (AL z).Sel → (AL z).Sel}
  {carries : Fin S.coupons → Bool} {island : CExpr S → Bool}

/-- The leaf case of `exists_rowVisitsAt_of_site`: only the root token of a leaf carries a site. -/
theorem exists_rowVisitsAt_of_site_leaf {v₀ : RowVisit S H Z (fun z => (AL z).Sel) d} {c : CExpr S} (hc : IsLeafC c)
    (v : RowVisit S H Z (fun z => (AL z).Sel) d) (q : ℕ) (hn : v.node = c)
    (hv : RowVisitsAt code act inProgram outP ws AL HoutL carries island v₀ v q)
    (s : H) (p : ℕ) (st : H × H) (h : (tokenSitesOf inProgram outP carries island c v.ρ s)[p]? = some (some st)) :
    ∃ (v' : RowVisit S H Z (fun z => (AL z).Sel) d) (q' : ℕ),
      RowVisitsAt code act inProgram outP ws AL HoutL carries island v₀ v' q' ∧ rootAt q' v'.node = q + p ∧
        v'.ρ = st.1 := by
  rw [tokenSitesOf_of_isLeafC inProgram outP carries island hc] at h
  have hpos := tokens_length_pos c
  by_cases h₁ : p < c.tokens.length - 1
  · rw [List.getElem?_append_left (by rw [List.length_replicate]; exact h₁), List.getElem?_replicate] at h
    simp [h₁] at h
  · rw [List.getElem?_append_right (by rw [List.length_replicate]; omega), List.length_replicate] at h
    by_cases h₂ : p - (c.tokens.length - 1) = 0
    · rw [h₂] at h
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h
      subst h
      refine ⟨v, q, hv, ?_, rfl⟩
      rw [hn]
      simp only [rootAt]
      omega
    · rw [List.getElem?_eq_none (by simp; omega)] at h
      exact absurd h (by simp)

/-- **A token of a reached node carrying a site is the root token of a reached node** (Lemma 14.36): at the right
lift of the site, numbering the tokens of the root from `0`. -/
theorem exists_rowVisitsAt_of_site {v₀ : RowVisit S H Z (fun z => (AL z).Sel) d} :
    ∀ (c : CExpr S) (v : RowVisit S H Z (fun z => (AL z).Sel) d) (q : ℕ), v.node = c →
      RowVisitsAt code act inProgram outP ws AL HoutL carries island v₀ v q →
      ∀ (s : H) (p : ℕ) (st : H × H), (tokenSitesOf inProgram outP carries island c v.ρ s)[p]? = some (some st) →
        ∃ (v' : RowVisit S H Z (fun z => (AL z).Sel) d) (q' : ℕ),
          RowVisitsAt code act inProgram outP ws AL HoutL carries island v₀ v' q' ∧ rootAt q' v'.node = q + p ∧
            v'.ρ = st.1 := by
  intro c
  induction c with
  | comp f g ihf ihg =>
      intro v q hn hv s p st h
      have hsf := length_tokenSitesOf inProgram outP carries island f v.ρ s
      have hsg := length_tokenSitesOf inProgram outP carries island g v.ρ 1
      have hroot : rootAt q v.node = q + (f.tokens.length + g.tokens.length) := by
        rw [hn]
        simp only [rootAt, tokens_length_comp]
        omega
      rw [tokenSitesOf.eq_1] at h
      split_ifs at h with hi
      · by_cases h₁ : p < f.tokens.length + g.tokens.length
        · rw [List.getElem?_append_left (by rw [List.length_replicate]; exact h₁), List.getElem?_replicate] at h
          simp [h₁] at h
        · rw [List.getElem?_append_right (by rw [List.length_replicate]; omega), List.length_replicate] at h
          by_cases h₂ : p - (f.tokens.length + g.tokens.length) = 0
          · rw [h₂] at h
            simp only [List.getElem?_cons_zero, Option.some.injEq] at h
            subst h
            exact ⟨v, q, hv, by rw [hroot]; omega, rfl⟩
          · rw [List.getElem?_eq_none (by simp; omega)] at h
            exact absurd h (by simp)
      · have hi' : (island (.comp f g) || occReadNode carries f g) = false := by simpa using hi
        by_cases h₁ : p < f.tokens.length
        · rw [List.getElem?_append_left (by rw [List.length_append]; omega),
            List.getElem?_append_left (by omega)] at h
          exact ihf (v.compL AL f) q rfl (RowVisitsAt.compL hv hn hi') s p st h
        · by_cases h₂ : p < f.tokens.length + g.tokens.length
          · rw [List.getElem?_append_left (by rw [List.length_append]; omega),
              List.getElem?_append_right (by omega), hsf] at h
            obtain ⟨v', q', hv', hr, hρ⟩ := ihg (v.compR code act inProgram outP ws AL HoutL f g) (q + f.tokens.length) rfl
              (RowVisitsAt.compR hv hn hi') 1 _ st h
            exact ⟨v', q', hv', by rw [hr]; omega, hρ⟩
          · rw [List.getElem?_append_right (by rw [List.length_append]; omega), List.length_append, hsf, hsg] at h
            by_cases h₃ : p - (f.tokens.length + g.tokens.length) = 0
            · rw [h₃] at h
              simp only [List.getElem?_cons_zero, Option.some.injEq] at h
              subst h
              exact ⟨v, q, hv, by rw [hroot]; omega, rfl⟩
            · rw [List.getElem?_eq_none (by simp; omega)] at h
              exact absurd h (by simp)
  | tensor f g ihf ihg =>
      intro v q hn hv s p st h
      have hsf := length_tokenSitesOf inProgram outP carries island f (permLift (outP g) v.ρ)
        (permTwist (inProgram g) (outP g) v.ρ * s)
      have hsg := length_tokenSitesOf inProgram outP carries island g v.ρ s
      have hroot : rootAt q v.node = q + (f.tokens.length + g.tokens.length) := by
        rw [hn]
        simp only [rootAt, tokens_length_tensor]
        omega
      rw [tokenSitesOf.eq_2] at h
      by_cases h₁ : p < f.tokens.length
      · rw [List.getElem?_append_left (by rw [List.length_append]; omega),
          List.getElem?_append_left (by omega)] at h
        exact ihf (v.tensorL code act inProgram outP ws AL f g) q rfl (RowVisitsAt.tensorL hv hn) _ p st h
      · by_cases h₂ : p < f.tokens.length + g.tokens.length
        · rw [List.getElem?_append_left (by rw [List.length_append]; omega),
            List.getElem?_append_right (by omega), hsf] at h
          obtain ⟨v', q', hv', hr, hρ⟩ := ihg (v.tensorR ws AL f g) (q + f.tokens.length) rfl
            (RowVisitsAt.tensorR hv hn) s _ st h
          exact ⟨v', q', hv', by rw [hr]; omega, hρ⟩
        · rw [List.getElem?_append_right (by rw [List.length_append]; omega), List.length_append, hsf, hsg] at h
          by_cases h₃ : p - (f.tokens.length + g.tokens.length) = 0
          · rw [h₃] at h
            simp only [List.getElem?_cons_zero, Option.some.injEq] at h
            subst h
            exact ⟨v, q, hv, by rw [hroot]; omega, rfl⟩
          · rw [List.getElem?_eq_none (by simp; omega)] at h
            exact absurd h (by simp)
  | _ =>
      intro v q hn hv s p st h
      exact exists_rowVisitsAt_of_site_leaf (by trivial) v q hn hv s p st h

/-- **A visited island core is read by the walk** (Lemma 14.36): the converse of `rowVisit_mem_visitedCores`; a core
visited by the walk from the site `(ρ₀, σ₀)` of the root is the second arm of an island composite `cl; U` reached by
the walk of the nodes from the root, with the root token of the composite, the first token of `U` and the right lift
of the node. -/
theorem exists_rowVisitsAt_of_mem_visitedCores (v₀ : RowVisit S H Z (fun z => (AL z).Sel) d) {c : CExpr S}
    {ρ₀ σ₀ : H} (hc : v₀.node = c) (hρ : v₀.ρ = ρ₀) {y : ℕ × CExpr S × ℕ × H}
    (hy : y ∈ visitedCores inProgram outP carries island c ρ₀ σ₀) :
    ∃ (v : RowVisit S H Z (fun z => (AL z).Sel) d) (q : ℕ) (cl U : CExpr S),
      RowVisitsAt code act inProgram outP ws AL HoutL carries island v₀ v q ∧ v.node = .comp cl U ∧
        island (.comp cl U) = true ∧ y = (rootAt q v.node, U, q + cl.tokens.length, v.ρ) := by
  subst hc hρ
  obtain ⟨p, hp, he⟩ := List.mem_filterMap.mp hy
  rw [List.mem_range] at hp
  generalize hst : (tokenSitesOf inProgram outP carries island v₀.node v₀.ρ σ₀).getD p none = st at he
  generalize hs : (nodesAt v₀.node 0).getD p none = sq at he
  rcases sq with _ | ⟨s, q⟩
  · simp [visitedCoreAt] at he
  · have hs' : (nodesAt v₀.node 0)[p]? = some (some (s, q)) := by
      rw [List.getD_eq_getElem?_getD] at hs
      rw [List.getElem?_eq_getElem (by rw [length_nodesAt]; exact hp)] at hs ⊢
      simp only [Option.getD_some] at hs
      rw [hs]
    cases s with
    | comp cl U =>
        rcases st with _ | ⟨ρ, σ⟩
        · simp [visitedCoreAt] at he
        · simp only [visitedCoreAt] at he
          split_ifs at he with hi
          cases he
          have hst' : (tokenSitesOf inProgram outP carries island v₀.node v₀.ρ σ₀)[p]? = some (some (ρ, σ)) := by
            rw [List.getD_eq_getElem?_getD] at hst
            rw [List.getElem?_eq_getElem (by rw [length_tokenSitesOf]; exact hp)] at hst ⊢
            simp only [Option.getD_some] at hst
            rw [hst]
          obtain ⟨v, q', hv, hr, hρ'⟩ := exists_rowVisitsAt_of_site (code := code) (act := act) (ws := ws)
            (HoutL := HoutL) v₀.node v₀ 0 rfl RowVisitsAt.root σ₀ p (ρ, σ) hst'
          obtain ⟨vb, hsub⟩ := hv.subAt
          have he' := nodesAt_entry hsub
          rw [hr, Nat.zero_add, hs'] at he'
          simp only [Option.some.injEq, Prod.mk.injEq] at he'
          obtain ⟨hnode, hq⟩ := he'
          subst hq
          refine ⟨v, q, cl, U, hv, hnode.symm, hi, ?_⟩
          rw [hr, Nat.zero_add, hρ']
    | _ => rcases st with _ | ⟨ρ, σ⟩ <;> simp [visitedCoreAt] at he

/-- **The codes of a reached node have the length of its variables** when those of the root have. -/
theorem RowVisitsAt.length_y {v₀ v : RowVisit S H Z (fun z => (AL z).Sel) d} {q : ℕ}
    (hv : RowVisitsAt code act inProgram outP ws AL HoutL carries island v₀ v q)
    (hy₀ : ∀ z, (v₀.y z).length = nVars v₀.node) (z : Z) : (v.y z).length = nVars v.node := by
  obtain ⟨vb, hle, hy⟩ := RowVisits.y_eq hv.row_visits (fun z => (hy₀ z).le)
  rw [hy z, List.length_take, List.length_drop, hy₀ z]
  omega

end VisitOfSite

/-! ## The kinds of the visits reached in the walk of a core -/

section Kinds

variable {L : PlanarCounting.Statement.ExactFieldPresentation} {R₀ : RecordDatum L} {R : RecordDatum L}
  {laws : R.Laws} {M : MoritaLines R laws} {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ}
  {H : Type} [Group H] {readers : Fin R₀.letters → ℕ} {d : ℕ}
  {mv : R.Perms → H → List (Σ a : Fin R₀.letters, Fin (readers a)) → List (Σ a : Fin R₀.letters, Fin (readers a))}
  {N q : ℕ} (Wk : CoreWalk R R₀.signature H d mv (Fin N → Fin q)) (Ev : CoreEval Wk M hsize Λ val)
  (leafL : ℕ → Bool) (nC : ℕ) (carries : Fin R₀.signature.coupons → Bool)

/-- A node of the local kind is a composite. -/
theorem exists_comp_of_coreKind_local {localL stripL : ℕ → Bool} {s : CExpr R₀.signature}
    (h : coreKind localL stripL leafL s = .local) : ∃ f g, s = .comp f g := by
  cases s with
  | comp f g => exact ⟨f, g, rfl⟩
  | table l a b =>
      simp only [coreKind] at h
      split_ifs at h
  | tensor f g =>
      revert h
      unfold coreKind
      split <;> simp_all
  | _ => simp [coreKind] at h

/-- **The kinds of the visits reached in the walk of a core** (Lemma 14.36): where the kinds of the tokens of the
text are the codes of the kinds of the subterms rooted there, a reached visit of kind code `0` is a leaf, and one of
kind code `1` is a local composite whose root token is read off the block of its first arm. -/
theorem coreReached_kinds {localL stripL : ℕ → Bool} {c : CExpr R₀.signature} (kindAt : ℕ → ℕ)
    (hkd : ∀ s q v, SubAt c 0 0 s q v → kindAt (rootAt q s) = coreNodeKindCode (coreKind localL stripL leafL s))
    (hW : 1 ≤ coreWidth M.blocks (coreDirN Ev.P) nC) {p₀ : CoreVisit.Of Wk × ℕ × ℕ}
    (h₀ : ∃ vv, SubAt c 0 0 p₀.1.row.node p₀.2.1 vv) :
    ∀ p, CoreReachedAt Wk Ev leafL nC carries p₀ p →
      (kindAt (rootAt p.2.1 p.1.row.node) = 0 → coreKind localL stripL leafL p.1.row.node = .leaf) ∧
      (kindAt (rootAt p.2.1 p.1.row.node) = 1 → ∃ f₁ g₁, p.1.row.node = .comp f₁ g₁ ∧
        coreKind localL stripL leafL (.comp f₁ g₁) = .local ∧
        tokOfBlock carries (isLeafC leafL) (fun p : CoreVisit.Of Wk × ℕ × ℕ => p.1.row.node)
          (fun p : CoreVisit.Of Wk × ℕ × ℕ => p.2.1) (fun p : CoreVisit.Of Wk × ℕ × ℕ => p.2.2) (CoreVisit.atCL Wk)
          (CoreVisit.atCR Wk Ev leafL nC carries) (CoreVisit.atTL Wk) (CoreVisit.atTR Wk Ev leafL nC carries)
          (coreWidth M.blocks (coreDirN Ev.P) nC) p₀ (coreArmBlock Wk Ev leafL nC carries p.2.2 f₁) =
            rootAt p.2.1 p.1.row.node) := by
  intro p hp
  obtain ⟨vv, hs⟩ := walkVisits_subAt carries (isLeafC leafL) (fun p : CoreVisit.Of Wk × ℕ × ℕ => p.1.row.node)
    (fun p : CoreVisit.Of Wk × ℕ × ℕ => p.2.1) (CoreVisit.atCL Wk) (CoreVisit.atCR Wk Ev leafL nC carries)
    (CoreVisit.atTL Wk) (CoreVisit.atTR Wk Ev leafL nC carries) (fun _ _ _ => ⟨rfl, rfl⟩) (fun _ _ _ => ⟨rfl, rfl⟩)
    (fun _ _ _ => ⟨rfl, rfl⟩) (fun _ _ _ => ⟨rfl, rfl⟩) h₀ hp
  have hk := hkd _ _ _ hs
  refine ⟨fun h0 => ?_, fun h1 => ?_⟩
  · rw [h0] at hk
    revert hk
    cases coreKind localL stripL leafL p.1.row.node <;> simp [coreNodeKindCode]
  · have hl : coreKind localL stripL leafL p.1.row.node = .local := by
      rw [h1] at hk
      revert hk
      cases coreKind localL stripL leafL p.1.row.node <;> simp [coreNodeKindCode]
    obtain ⟨f₁, g₁, hfg⟩ := exists_comp_of_coreKind_local leafL hl
    rw [hfg] at hl
    refine ⟨f₁, g₁, hfg, hl, ?_⟩
    rw [hfg]
    exact tokOfBlock_arm carries (isLeafC leafL) (fun p : CoreVisit.Of Wk × ℕ × ℕ => p.1.row.node)
      (fun p : CoreVisit.Of Wk × ℕ × ℕ => p.2.1) (fun p : CoreVisit.Of Wk × ℕ × ℕ => p.2.2) (CoreVisit.atCL Wk)
      (CoreVisit.atCR Wk Ev leafL nC carries) (CoreVisit.atTL Wk) (CoreVisit.atTR Wk Ev leafL nC carries)
      (coreWidth M.blocks (coreDirN Ev.P) nC)
      ⟨fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl⟩ hW (fun _ _ _ => rfl)
      (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl) hp hfg
      (notBlock_of_kind localL stripL leafL carries (Or.inl hl))

end Kinds

end SymPlGH.Evaluation.Odd.Record.EvenProg
