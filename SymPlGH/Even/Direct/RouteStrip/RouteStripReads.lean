module

public import SymPlGH.Evaluation.Odd.Record.Core.CoreStripReads
public import SymPlGH.Even.Direct.RouteCore.RouteCoreShapes
public import SymPlGH.Evaluation.Odd.Record.Core.CoreReadRoute
public import SymPlGH.Evaluation.Odd.Record.EnvWordOffsets
public import SymPlGH.Evaluation.Odd.Record.Core.CoreSupportSegment
public import SymPlGH.Evaluation.Odd.Record.Core.CoreValueCoder

/-!
# The readings of the far and the dual letters of the word subdivisions, at the route

See Lemma 14.36 (at a word subdivision: the diagonal of a word subdivision, where the readings of the far and the
dual letters agree), Lemma 14.37 (the postfix tokens and their records) and Lemma 14.32, with Lemma 12.4.

The word subdivisions of an expression are told apart by the offsets of their first tokens: a word subdivision starts
with the token of its strip coupon, a word node, so two word subdivisions at different first tokens have different
offsets (`strip_start_of_off`); and two word subdivisions with the same first token have the same root, since the
record at the root of the shorter one would lie inside the second arm of the longer one, whose records start after the
first token (`recsOf_start_ge`, `strip_root_of_start`). A token with a site is the root of a subterm
(`tokenSitesOf_some`), so the readings of the word subdivisions of the visited cores sit at the roots of word
subdivisions (`stripDesc_root`) of pairwise distinct offsets (`stripDescs_offInj`).

The visits reached in the walk of a core are visits of the walk of the core at their root tokens (`coreReached_site`),
at the offset of the word tokens before their first tokens (`coreReached_off`). So at every word subdivision of the
walk of a core and every letter of its word, the descriptors at the places `posS` of its offset, its letter and its
sides read the far and the dual variable of the letter, with the codes of their shape and their labels
(`coreStripPlaces_route`). The label of the reading of a variable is the code of the value of the variable at the point
(`stripVarQ`, `stripVarQ_run`), a variable of the node being the variable of the tuple at the offset of the node moved
by its position (`yseg_getD`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record.EvenProg

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct (CExpr CToken)

section Order

variable {L : ExactFieldPresentation} {R : RecordDatum L} {d : ℕ} (code : R.Perms ↪ Fin d)
  (ws : SymPlGH.Record.Direct.WordProgram) (y : List (Fin d))

/-- **The records of a subterm start at its first token or after it.** -/
theorem recsOf_start_ge : ∀ (s : CExpr R.signature) (q v : ℕ), ∀ r ∈ recsOf code ws y s q v, q ≤ r.1
  | .select ls, q, _, r, hr => by
      simp only [recsOf, List.mem_map] at hr
      obtain ⟨i, -, rfl⟩ := hr
      exact le_rfl
  | .comp f g, q, v, r, hr => by
      simp only [recsOf, List.mem_append, List.mem_singleton] at hr
      rcases hr with (h | h) | rfl
      · exact recsOf_start_ge f q v r h
      · exact le_trans (Nat.le_add_right _ _) (recsOf_start_ge g _ _ r h)
      · exact le_rfl
  | .tensor f g, q, v, r, hr => by
      simp only [recsOf, List.mem_append, List.mem_singleton] at hr
      rcases hr with (h | h) | rfl
      · exact recsOf_start_ge f q v r h
      · exact le_trans (Nat.le_add_right _ _) (recsOf_start_ge g _ _ r h)
      · exact le_rfl
  | .occ _, q, v, r, hr => by simp only [recsOf, List.mem_singleton] at hr; subst hr; exact le_rfl
  | .read _, q, v, r, hr => by simp only [recsOf, List.mem_singleton] at hr; subst hr; exact le_rfl
  | .table _ _ _, q, v, r, hr => by simp only [recsOf, List.mem_singleton] at hr; subst hr; exact le_rfl
  | .identity _, q, v, r, hr => by simp only [recsOf, List.mem_singleton] at hr; subst hr; exact le_rfl
  | .cup _, q, v, r, hr => by simp only [recsOf, List.mem_singleton] at hr; subst hr; exact le_rfl
  | .cap _, q, v, r, hr => by simp only [recsOf, List.mem_singleton] at hr; subst hr; exact le_rfl

variable (c : CExpr R.signature) {stripL : ℕ → Bool}

include code ws y in
/-- A word subdivision at a first token is not shorter than another one there. -/
theorem strip_not_lt {f₁ g₁ s₂ : CExpr R.signature} {q v₁ v₂ : ℕ} (h₁ : SubAt c 0 0 (.comp f₁ g₁) q v₁)
    (h₂ : SubAt c 0 0 s₂ q v₂) (hs₂ : isStripC stripL s₂ = true)
    (hlt : (CExpr.comp f₁ g₁).tokens.length < s₂.tokens.length) : False := by
  cases s₂ with
  | comp f₂ g₂ =>
      obtain ⟨l, a, b, w₁, C, w₂, rfl, rfl, -⟩ := isStripC_shape hs₂
      set G := CExpr.tensor (.identity w₁) (.tensor C (.identity w₂))
      have hG : SubAt c 0 0 G (q + 1) (v₂ + nVars (CExpr.table l a b : CExpr R.signature)) := by
        have := SubAt.compR h₂
        simpa [CExpr.tokens] using this
      obtain ⟨pre, post, hc, hpre⟩ := recs_decomp code ws y c hG
      have hr := recAt_root code ws y c h₁
      have hl₁ := tokens_length_comp f₁ g₁
      have hl₂ := tokens_length_comp (CExpr.table l a b : CExpr R.signature) G
      have hf₁ := tokens_length_pos f₁
      have hg₁ := tokens_length_pos g₁
      have htab : (CExpr.table l a b : CExpr R.signature).tokens.length = 1 := rfl
      have hlenG := length_recsOf code ws y G (q + 1) (v₂ + nVars (CExpr.table l a b : CExpr R.signature))
      have hidx : rootAt q (CExpr.comp f₁ g₁) - (q + 1) < (recsOf code ws y G (q + 1)
          (v₂ + nVars (CExpr.table l a b : CExpr R.signature))).length := by
        rw [hlenG]
        simp only [rootAt]
        omega
      have hge : q + 1 ≤ rootAt q (CExpr.comp f₁ g₁) := by
        simp only [rootAt]
        omega
      have hmem : recAt (recsOf code ws y c 0 0) (rootAt q (.comp f₁ g₁)) ∈
          recsOf code ws y G (q + 1) (v₂ + nVars (CExpr.table l a b : CExpr R.signature)) := by
        unfold recAt
        rw [hc, List.getD_eq_getElem?_getD, List.append_assoc, List.getElem?_append_right (by omega),
          List.getElem?_append_left (by rw [hpre]; exact hidx), hpre, List.getElem?_eq_getElem hidx,
          Option.getD_some]
        exact List.getElem_mem hidx
      have h1 := recsOf_start_ge code ws y G _ _ _ hmem
      rw [hr] at h1
      simp [recOf] at h1
  | _ => simp [isStripC] at hs₂

include code ws y in
/-- **Two word subdivisions with the same first token have the same root.** -/
theorem strip_root_of_start {s₁ s₂ : CExpr R.signature} {q v₁ v₂ : ℕ} (h₁ : SubAt c 0 0 s₁ q v₁)
    (h₂ : SubAt c 0 0 s₂ q v₂) (hs₁ : isStripC stripL s₁ = true) (hs₂ : isStripC stripL s₂ = true) :
    rootAt q s₁ = rootAt q s₂ := by
  obtain ⟨l₁, a₁, b₁, w₁, C₁, w₁', e₁⟩ : ∃ l a b w C w', s₁ = .comp (.table l a b)
      (.tensor (.identity w) (.tensor C (.identity w'))) := by
    cases s₁ with
    | comp f g =>
        obtain ⟨l, a, b, w, C, w', rfl, rfl, -⟩ := isStripC_shape hs₁
        exact ⟨l, a, b, w, C, w', rfl⟩
    | _ => simp [isStripC] at hs₁
  obtain ⟨l₂, a₂, b₂, w₂, C₂, w₂', e₂⟩ : ∃ l a b w C w', s₂ = .comp (.table l a b)
      (.tensor (.identity w) (.tensor C (.identity w'))) := by
    cases s₂ with
    | comp f g =>
        obtain ⟨l, a, b, w, C, w', rfl, rfl, -⟩ := isStripC_shape hs₂
        exact ⟨l, a, b, w, C, w', rfl⟩
    | _ => simp [isStripC] at hs₂
  rcases Nat.lt_trichotomy s₁.tokens.length s₂.tokens.length with h | h | h
  · subst e₁
    exact (strip_not_lt code ws y c h₁ h₂ hs₂ h).elim
  · simp only [rootAt, h]
  · subst e₂
    exact (strip_not_lt code ws y c h₂ h₁ hs₁ h).elim

/-- **Two word subdivisions whose first tokens have the same number of word tokens before them have the same first
token**: the first token of a word subdivision is a word token. -/
theorem strip_start_of_off {s₁ s₂ : CExpr R.signature} {q₁ q₂ v₁ v₂ : ℕ} (h₁ : SubAt c 0 0 s₁ q₁ v₁)
    (h₂ : SubAt c 0 0 s₂ q₂ v₂) (hs₁ : isStripC stripL s₁ = true) (hs₂ : isStripC stripL s₂ = true)
    (hoff : ((c.tokens.take q₁).map wordInd).sum = ((c.tokens.take q₂).map wordInd).sum) : q₁ = q₂ := by
  have key : ∀ {s s' : CExpr R.signature} {q q' v v' : ℕ}, SubAt c 0 0 s q v → SubAt c 0 0 s' q' v' →
      isStripC stripL s = true → q < q' →
        ((c.tokens.take q).map wordInd).sum < ((c.tokens.take q').map wordInd).sum := by
    intro s s' q q' v v' h h' hs hlt
    obtain ⟨pre, post, hc, hpre⟩ := toks_decomp c h
    obtain ⟨f, g, rfl⟩ : ∃ f g, s = .comp f g := by
      cases s with
      | comp f g => exact ⟨f, g, rfl⟩
      | _ => simp [isStripC] at hs
    obtain ⟨l, a, b, w, C, w', rfl, rfl, -⟩ := isStripC_shape hs
    have hq : c.tokens[q]? = some (2, l, a, b) := by
      rw [hc, List.append_assoc, List.getElem?_append_right (by omega), hpre, Nat.sub_self]
      simp [CExpr.tokens]
    have hstep : ((c.tokens.take (q + 1)).map wordInd).sum = ((c.tokens.take q).map wordInd).sum + 1 := by
      rw [List.take_add_one, hq]
      simp [wordInd]
    have hmono : ((c.tokens.take (q + 1)).map wordInd).sum ≤ ((c.tokens.take q').map wordInd).sum := by
      have e : c.tokens.take q' = c.tokens.take (q + 1) ++ (c.tokens.take q').drop (q + 1) := by
        conv_lhs => rw [← List.take_append_drop (q + 1) (c.tokens.take q')]
        rw [List.take_take, Nat.min_eq_left (by omega)]
      rw [e, List.map_append, List.sum_append]
      exact Nat.le_add_right _ _
    omega
  rcases Nat.lt_trichotomy q₁ q₂ with h | h | h
  · exact absurd hoff (Nat.ne_of_lt (key h₁ h₂ hs₁ h))
  · exact h
  · exact absurd hoff.symm (Nat.ne_of_lt (key h₂ h₁ hs₂ h))

end Order

/-! ## The sites of the tokens are at the roots of subterms -/

section SiteRoots

variable {n : ℕ} {S : CouponSignature n} {H : Type} [Group H] (inProgram outP : CExpr S → H)
  (carries : Fin S.coupons → Bool) (island : CExpr S → Bool)

/-- **A token with a site is the root token of a subterm.** -/
theorem tokenSitesOf_some : ∀ (c : CExpr S) (ρ s : H) (q₀ v₀ i : ℕ) (st : H × H),
    (tokenSitesOf inProgram outP carries island c ρ s).getD i none = some st →
      ∃ s' q' v', SubAt c q₀ v₀ s' q' v' ∧ rootAt q' s' = q₀ + i
  | .comp f g, ρ, s, q₀, v₀, i, st, h => by
      have hl := tokens_length_comp f g
      have hlf := length_tokenSitesOf inProgram outP carries island f ρ s
      have hlg := length_tokenSitesOf inProgram outP carries island g ρ 1
      have hlt : i < f.tokens.length + g.tokens.length + 1 := by
        have hL := length_tokenSitesOf inProgram outP carries island (.comp f g) ρ s
        by_contra hc
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by rw [hL, hl]; omega)] at h
        simp at h
      by_cases hi : i = f.tokens.length + g.tokens.length
      · exact ⟨_, _, _, SubAt.refl, by simp only [rootAt]; omega⟩
      · unfold tokenSitesOf at h
        split_ifs at h
        · rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simp; omega)] at h
          simp at h
        · rw [List.getD_eq_getElem?_getD, List.append_assoc] at h
          by_cases hf : i < f.tokens.length
          · rw [List.getElem?_append_left (by omega), ← List.getD_eq_getElem?_getD] at h
            obtain ⟨s', q', v', hs', hr⟩ := tokenSitesOf_some f ρ s q₀ v₀ i st h
            exact ⟨s', q', v', subAt_trans (SubAt.compL SubAt.refl) hs', hr⟩
          · rw [List.getElem?_append_right (by omega), List.getElem?_append_left (by omega), hlf,
              ← List.getD_eq_getElem?_getD] at h
            obtain ⟨s', q', v', hs', hr⟩ := tokenSitesOf_some g ρ 1 (q₀ + f.tokens.length) (v₀ + nVars f)
              (i - f.tokens.length) st h
            exact ⟨s', q', v', subAt_trans (SubAt.compR SubAt.refl) hs', by omega⟩
  | .tensor f g, ρ, s, q₀, v₀, i, st, h => by
      have hl := tokens_length_tensor f g
      have hlf := length_tokenSitesOf inProgram outP carries island f (permLift (outP g) ρ)
        (permTwist (inProgram g) (outP g) ρ * s)
      have hlt : i < f.tokens.length + g.tokens.length + 1 := by
        have hL := length_tokenSitesOf inProgram outP carries island (.tensor f g) ρ s
        by_contra hc
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by rw [hL, hl]; omega)] at h
        simp at h
      by_cases hi : i = f.tokens.length + g.tokens.length
      · exact ⟨_, _, _, SubAt.refl, by simp only [rootAt]; omega⟩
      · unfold tokenSitesOf at h
        rw [List.getD_eq_getElem?_getD, List.append_assoc] at h
        by_cases hf : i < f.tokens.length
        · rw [List.getElem?_append_left (by omega), ← List.getD_eq_getElem?_getD] at h
          obtain ⟨s', q', v', hs', hr⟩ := tokenSitesOf_some f _ _ q₀ v₀ i st h
          exact ⟨s', q', v', subAt_trans (SubAt.tens_l SubAt.refl) hs', hr⟩
        · have hlg := length_tokenSitesOf inProgram outP carries island g ρ s
          rw [List.getElem?_append_right (by omega), List.getElem?_append_left (by omega), hlf,
            ← List.getD_eq_getElem?_getD] at h
          obtain ⟨s', q', v', hs', hr⟩ := tokenSitesOf_some g ρ s (q₀ + f.tokens.length) (v₀ + nVars f)
            (i - f.tokens.length) st h
          exact ⟨s', q', v', subAt_trans (SubAt.tens_r SubAt.refl) hs', by omega⟩
  | .occ k, ρ, s, q₀, v₀, i, st, h => leaf_case h
  | .read a, ρ, s, q₀, v₀, i, st, h => leaf_case h
  | .table l a b, ρ, s, q₀, v₀, i, st, h => leaf_case h
  | .identity w, ρ, s, q₀, v₀, i, st, h => leaf_case h
  | .cup w, ρ, s, q₀, v₀, i, st, h => leaf_case h
  | .cap w, ρ, s, q₀, v₀, i, st, h => leaf_case h
  | .select ls, ρ, s, q₀, v₀, i, st, h => leaf_case h
where
  leaf_case {c : CExpr S} {ρ s : H} {q₀ v₀ i : ℕ} {st : H × H}
      (h : (List.replicate (c.tokens.length - 1) none ++ [some (ρ, s)]).getD i none = some st) :
      ∃ s' q' v', SubAt c q₀ v₀ s' q' v' ∧ rootAt q' s' = q₀ + i := by
    have hp := tokens_length_pos c
    by_cases hi : i < c.tokens.length - 1
    · rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simp; omega)] at h
      simp at h
    · have hi' : i = c.tokens.length - 1 := by
        rw [List.getD_eq_getElem?_getD] at h
        by_contra hne
        rw [List.getElem?_eq_none (by simp; omega)] at h
        simp at h
      exact ⟨c, q₀, v₀, SubAt.refl, by simp only [rootAt]; omega⟩

end SiteRoots

/-! ## The word subdivisions of the walks of the cores at the route -/

section Route

variable {L : ExactFieldPresentation} {RT : RecordDatum L} {laws : RT.Laws} {M : MoritaLines RT laws}
  {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ} {Tb : EvenTables M hsize Λ val}
  {LB : LedgerOps Λ} {Gl : List ℕ} {R₀ : RecordDatum L} {H : Type} [Group H] [Fintype H] [DecidableEq H] {d : ℕ}
  {T : LiftedLetters RT R₀.letters H} {act : H → RT.Perms → RT.Perms}
  {X : SymPlGH.Record.Direct.CompressedExpansion R₀.signature}
  {letterP : Program (ℕ × Bool) ℕ SymPlGH.Record.Direct.CompileProg.PB SymPlGH.Record.Direct.CompileProg.NB}
  {letter_run : ∀ x, letterP.run x = (X.letterOf x).val} {code : RT.Perms ↪ Fin d} {d₀ : ℕ}
  {code₀ : R₀.Perms ↪ Fin d₀} {c : CExpr R₀.signature} {P₀ : SymPlGH.Record.Direct.DecoProgram}
  {y : List (Fin d)} {b : TDBase Tb Gl} {e : WEnvL Tb Gl R₀ H d}

/-- **The offset of the word nodes before the first token of the subterm rooted at a token**, on the environment. -/
def routeOffAt (e : WEnvL Tb Gl R₀ H d) (t : ℕ) : ℕ :=
  (envOffProgram Tb LB Gl R₀ H d).run (e, (startELP Tb LB Gl R₀ H d).run (e, t))

/-- At the root of a subterm the offset is the number of word tokens before its first token. -/
theorem routeOffAt_root (he : (envLP Tb LB Gl T X letterP letter_run code act code₀).run (((c, P₀), y), b) = e)
    {s : CExpr R₀.signature} {q v : ℕ} (hs : SubAt c 0 0 s q v) :
    routeOffAt (LB := LB) e (rootAt q s) = ((c.tokens.take q).map wordInd).sum := by
  subst he
  unfold routeOffAt
  rw [startELP_run, envOffP_run, envLP_run]
  dsimp only
  rw [recAt_root code₀ (SymPlGH.Record.Direct.eraseDecorated P₀) [] c hs]
  rfl

/-- **A kind code `2` at the root of a subterm is a word subdivision.** -/
theorem isStripC_of_kind {localL stripL leafL : ℕ → Bool} {s : CExpr R₀.signature}
    (h : coreNodeKindCode (coreKind localL stripL leafL s) = 2) : isStripC stripL s = true := by
  have hk : coreKind localL stripL leafL s = .strip := by
    cases hc : coreKind localL stripL leafL s <;> simp_all [coreNodeKindCode]
  cases s with
  | comp f g =>
      obtain ⟨l, a, b, w₁, C, w₂, rfl, rfl⟩ :=
        coreKind_strip_shape (localL := localL) (stripL := stripL) (leafL := leafL) hk
      simp only [coreKind] at hk
      split_ifs at hk with h1 h2
      exact h2
  | tensor f g =>
      exfalso
      cases g with
      | identity w' => cases f <;> simp [coreKind] at hk
      | tensor g₁ g₂ => cases f <;> cases g₂ <;> simp [coreKind] at hk
      | _ => cases f <;> simp [coreKind] at hk
  | table l a b => simp only [coreKind] at hk; split_ifs at hk
  | _ => simp [coreKind] at hk

section Reached

variable {R' : RecordDatum L} {laws' : R'.Laws} {M' : MoritaLines R' laws'} {hsize' : ∀ b, 0 < M'.size b}
  {Λ' : Type} [CommGroup Λ'] {val' : Λ' →* L.Kˣ} {readers : Fin R₀.letters → ℕ} {d' : ℕ}
  {mv : R'.Perms → H → List (Σ a : Fin R₀.letters, Fin (readers a)) → List (Σ a : Fin R₀.letters, Fin (readers a))}
  {N qz : ℕ} (Wk : CoreWalk R' R₀.signature H d' mv (Fin N → Fin qz)) (Ev : CoreEval Wk M' hsize' Λ' val')
  (leafL : ℕ → Bool)
  (nC : ℕ) (carries : Fin R₀.signature.coupons → Bool)

omit [Fintype H] [DecidableEq H] in
/-- The arms of the reached visits move the lift, the twist and the first token as the sites of the tokens. -/
theorem coreReached_siteArms :
    SiteArms Wk.inProgram Wk.outP (fun p : CoreVisit.Of Wk × ℕ × ℕ => p.1.row.node) (fun p => p.1.row.ρ)
      (fun p => p.1.s) (fun p => p.2.1) (CoreVisit.atCL Wk) (CoreVisit.atCR Wk Ev leafL nC carries)
      (CoreVisit.atTL Wk) (CoreVisit.atTR Wk Ev leafL nC carries) :=
  ⟨fun _ _ _ => ⟨rfl, rfl, rfl, rfl⟩, fun _ _ _ => ⟨rfl, rfl, rfl, rfl⟩, fun _ _ _ => ⟨rfl, rfl, rfl, rfl⟩,
    fun _ _ _ => ⟨rfl, rfl, rfl, rfl⟩⟩

omit [Fintype H] [DecidableEq H] in
/-- **A reached visit is a visit of the walk of its core at its root token**, the core read from the twist `1`. -/
theorem coreReached_site {p₀ p : CoreVisit.Of Wk × ℕ × ℕ} (hv : CoreReachedAt Wk Ev leafL nC carries p₀ p)
    (h1 : p₀.1.s = 1) :
    (rootAt p.2.1 p.1.row.node, (p.1.row.ρ, p.1.s)) ∈
      coreVisitSites Wk.inProgram Wk.outP carries (isLeafC leafL) p₀.1.row.node p₀.2.1 p₀.1.row.ρ := by
  have ha := coreReached_siteArms Wk Ev leafL nC carries
  have hroot := walkVisits_site_root Wk.inProgram Wk.outP carries (isLeafC leafL) _ _ _ _ _ _ _ _ ha hv
  obtain ⟨hb1, hb2, -⟩ := walkVisits_sites Wk.inProgram Wk.outP carries (isLeafC leafL) _ _ _ _ _ _ _ _ ha hv
  have hpos := tokens_length_pos p.1.row.node
  rw [h1] at hroot
  unfold coreVisitSites
  refine List.mem_filterMap.mpr ⟨rootAt p.2.1 p.1.row.node - p₀.2.1, List.mem_range.mpr ?_, ?_⟩
  · simp only [rootAt]
    omega
  · rw [hroot]
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq, and_true]
    simp only [rootAt]
    omega

/-- **The offset of a reached visit is the number of word tokens before its first token.** -/
theorem coreReached_off (he : (envLP Tb LB Gl T X letterP letter_run code act code₀).run (((c, P₀), y), b) = e)
    {p₀ p : CoreVisit.Of Wk × ℕ × ℕ} (hv : CoreReachedAt Wk Ev leafL nC carries p₀ p)
    (h₀ : ∃ vv, SubAt c 0 0 p₀.1.row.node p₀.2.1 vv)
    (hoff₀ : p₀.1.row.off = (envOffProgram Tb LB Gl R₀ H d).run (e, p₀.2.1)) :
    (∃ vv, SubAt c 0 0 p.1.row.node p.2.1 vv) ∧ p.1.row.off = (envOffProgram Tb LB Gl R₀ H d).run (e, p.2.1) := by
  have htoks : e.1.1.1 = c.tokens := by rw [← he, envLP_run]
  induction hv with
  | root => exact ⟨h₀, hoff₀⟩
  | @compL p f g _ hn _ ih =>
      obtain ⟨⟨vv, hs⟩, hoff⟩ := ih
      rw [hn] at hs
      exact ⟨⟨vv, SubAt.compL hs⟩, hoff⟩
  | @compR p f g _ hn _ ih =>
      obtain ⟨⟨vv, hs⟩, hoff⟩ := ih
      rw [hn] at hs
      refine ⟨⟨_, SubAt.compR hs⟩, ?_⟩
      show p.1.row.off + nWord f = (envOffProgram Tb LB Gl R₀ H d).run (e, p.2.1 + f.tokens.length)
      rw [envOffP_sub Tb LB Gl R₀ H d e htoks (SubAt.compL hs), hoff]
  | @tensorL p f g _ hn ih =>
      obtain ⟨⟨vv, hs⟩, hoff⟩ := ih
      rw [hn] at hs
      exact ⟨⟨vv, SubAt.tens_l hs⟩, hoff⟩
  | @tensorR p f g _ hn ih =>
      obtain ⟨⟨vv, hs⟩, hoff⟩ := ih
      rw [hn] at hs
      refine ⟨⟨_, SubAt.tens_r hs⟩, ?_⟩
      show p.1.row.off + nWord f = (envOffProgram Tb LB Gl R₀ H d).run (e, p.2.1 + f.tokens.length)
      rw [envOffP_sub Tb LB Gl R₀ H d e htoks (SubAt.tens_l hs), hoff]

end Reached

section Places

variable {R' : RecordDatum L} {laws' : R'.Laws} {M' : MoritaLines R' laws'} {hsize' : ∀ b, 0 < M'.size b}
  {Λ' : Type} [CommGroup Λ'] {val' : Λ' →* L.Kˣ} {readers : Fin R₀.letters → ℕ} {d' : ℕ}
  {mv : R'.Perms → H → List (Σ a : Fin R₀.letters, Fin (readers a)) → List (Σ a : Fin R₀.letters, Fin (readers a))}
  {N qz : ℕ} {Wk : CoreWalk R' R₀.signature H d' mv (Fin N → Fin qz)} {Ev : CoreEval Wk M' hsize' Λ' val'} {nC : ℕ}
  {carries : Fin R₀.signature.coupons → Bool}
  {locLP stripLP leafLP : Program ℕ Bool SymPlGH.Record.Direct.CompileProg.NB SymPlGH.Record.Direct.CompileProg.BB}
  {localL stripL leafL : ℕ → Bool}
  {Context : Type} {bits : BitEncoding Context} {qq r : ℕ} {arity : Context → ℕ} {Ξ Θ : Type} [DecidableEq Ξ]
  {eΞ : BitEncoding Ξ} {eΘ : BitEncoding Θ}

end Places

end Route

/-! ## The labels of the readings of the variables -/

section StripLab

variable {Context : Type} (bits : BitEncoding Context) (q : ℕ) {n : ℕ} (readers : Fin n → ℕ) (d : ℕ)
  {Kmax Omax : ℕ} (r : ℕ) (hr0 : 0 < r)
  (tupP : Program (Context × List (Fin q)) (List (Fin d))
    (prodBitEncoding bits (listBitEncoding (finBitEncoding q))) (listBitEncoding (finBitEncoding d)))
  (d0 : Fin d)

end StripLab

end SymPlGH.Evaluation.Odd.Record.EvenProg
