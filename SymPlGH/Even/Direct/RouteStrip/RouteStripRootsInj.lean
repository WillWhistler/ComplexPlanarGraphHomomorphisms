module

public import SymPlGH.Even.Direct.RouteCore.RouteCoreShapes

/-!
# The word subdivisions are told apart by the word offsets of their first tokens

See Lemma 14.37 (the postfix tokens and the offsets of the word nodes) and Lemma 14.36 (the word table at the left
outer identity, read off the key of the word subdivision).

Two subterms of an expression whose tokens start at one place lie on one left spine (`leftSub_chain`), so two word
subdivisions starting at one place are equal (`strip_eq_of_start`). A token of a composite is the root token of a
composite subterm (`tokAt_comp_root`), and a token of the kind `2` of the kind program is a composite token
(`kindTest_two`, `sliceAt_last`), so it is the root token of a word subdivision. The first token of a subdivision is
its table token, a word token, so the offsets of the word nodes before the first tokens tell the word subdivisions
apart (`wordOff_lt`). Hence on the environment of the walk at the lifts the tokens of the kind `2` have distinct
offsets: `routeKind_strip_root_inj`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record.EvenProg

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct (CExpr CToken eraseDecorated DecoProgram)
open SymPlGH.Record.Direct.CompileProg (NB BB)

/-! ## The subterms starting at one place -/

section Spine

variable {n : ℕ} {S : CouponSignature n}

/-- **A subterm on the left spine of an expression**: the expression, or a subterm on the left spine of the first
factor of a composite or of a tensor product. -/
inductive LeftSub : CExpr S → CExpr S → Prop
  | refl (s : CExpr S) : LeftSub s s
  | compL {s f : CExpr S} (g : CExpr S) : LeftSub s f → LeftSub s (.comp f g)
  | tens_l {s f : CExpr S} (g : CExpr S) : LeftSub s f → LeftSub s (.tensor f g)

/-- **The tokens of a subterm lie among the tokens of the expression.** -/
theorem subAt_bounds {c s : CExpr S} {q v q₁ v₁ : ℕ} (h : SubAt c q v s q₁ v₁) :
    q ≤ q₁ ∧ q₁ + s.tokens.length ≤ q + c.tokens.length := by
  induction h with
  | refl => exact ⟨le_rfl, le_rfl⟩
  | compL _ ih => rw [tokens_length_comp] at ih; omega
  | compR _ ih => rw [tokens_length_comp] at ih; omega
  | tens_l _ ih => rw [tokens_length_tensor] at ih; omega
  | tens_r _ ih => rw [tokens_length_tensor] at ih; omega

/-- **A subterm is the expression or a subterm of a factor of it.** -/
theorem subAt_inv {c s : CExpr S} {q v q₁ v₁ : ℕ} (h : SubAt c q v s q₁ v₁) :
    (s = c ∧ q₁ = q ∧ v₁ = v) ∨
      (∃ f g, c = .comp f g ∧ (SubAt f q v s q₁ v₁ ∨ SubAt g (q + f.tokens.length) (v + nVars f) s q₁ v₁)) ∨
      (∃ f g, c = .tensor f g ∧ (SubAt f q v s q₁ v₁ ∨ SubAt g (q + f.tokens.length) (v + nVars f) s q₁ v₁)) := by
  induction h with
  | refl => exact Or.inl ⟨rfl, rfl, rfl⟩
  | @compL f g q' v' _ ih =>
      rcases ih with ⟨rfl, rfl, rfl⟩ | ⟨f₀, g₀, rfl, h | h⟩ | ⟨f₀, g₀, rfl, h | h⟩
      · exact Or.inr (Or.inl ⟨f, g, rfl, Or.inl .refl⟩)
      · exact Or.inr (Or.inl ⟨f₀, g₀, rfl, Or.inl h.compL⟩)
      · exact Or.inr (Or.inl ⟨f₀, g₀, rfl, Or.inr h.compL⟩)
      · exact Or.inr (Or.inr ⟨f₀, g₀, rfl, Or.inl h.compL⟩)
      · exact Or.inr (Or.inr ⟨f₀, g₀, rfl, Or.inr h.compL⟩)
  | @compR f g q' v' _ ih =>
      rcases ih with ⟨rfl, rfl, rfl⟩ | ⟨f₀, g₀, rfl, h | h⟩ | ⟨f₀, g₀, rfl, h | h⟩
      · exact Or.inr (Or.inl ⟨f, g, rfl, Or.inr .refl⟩)
      · exact Or.inr (Or.inl ⟨f₀, g₀, rfl, Or.inl h.compR⟩)
      · exact Or.inr (Or.inl ⟨f₀, g₀, rfl, Or.inr h.compR⟩)
      · exact Or.inr (Or.inr ⟨f₀, g₀, rfl, Or.inl h.compR⟩)
      · exact Or.inr (Or.inr ⟨f₀, g₀, rfl, Or.inr h.compR⟩)
  | @tens_l f g q' v' _ ih =>
      rcases ih with ⟨rfl, rfl, rfl⟩ | ⟨f₀, g₀, rfl, h | h⟩ | ⟨f₀, g₀, rfl, h | h⟩
      · exact Or.inr (Or.inr ⟨f, g, rfl, Or.inl .refl⟩)
      · exact Or.inr (Or.inl ⟨f₀, g₀, rfl, Or.inl h.tens_l⟩)
      · exact Or.inr (Or.inl ⟨f₀, g₀, rfl, Or.inr h.tens_l⟩)
      · exact Or.inr (Or.inr ⟨f₀, g₀, rfl, Or.inl h.tens_l⟩)
      · exact Or.inr (Or.inr ⟨f₀, g₀, rfl, Or.inr h.tens_l⟩)
  | @tens_r f g q' v' _ ih =>
      rcases ih with ⟨rfl, rfl, rfl⟩ | ⟨f₀, g₀, rfl, h | h⟩ | ⟨f₀, g₀, rfl, h | h⟩
      · exact Or.inr (Or.inr ⟨f, g, rfl, Or.inr .refl⟩)
      · exact Or.inr (Or.inl ⟨f₀, g₀, rfl, Or.inl h.tens_r⟩)
      · exact Or.inr (Or.inl ⟨f₀, g₀, rfl, Or.inr h.tens_r⟩)
      · exact Or.inr (Or.inr ⟨f₀, g₀, rfl, Or.inl h.tens_r⟩)
      · exact Or.inr (Or.inr ⟨f₀, g₀, rfl, Or.inr h.tens_r⟩)

/-- **A subterm starting at the first token of an expression lies on its left spine.** -/
theorem leftSub_of_start : ∀ {c s : CExpr S} {q v v₁ : ℕ}, SubAt c q v s q v₁ → LeftSub s c := by
  intro c
  induction c
  case comp f g ihf _ =>
    intro s q v v₁ h
    rcases subAt_inv h with ⟨rfl, -, -⟩ | ⟨f', g', he, h' | h'⟩ | ⟨f', g', he, -⟩
    · exact .refl _
    · cases he
      exact .compL g (ihf h')
    · cases he
      have hb := (subAt_bounds h').1
      have := tokens_length_pos f
      omega
    · cases he
  case tensor f g ihf _ =>
    intro s q v v₁ h
    rcases subAt_inv h with ⟨rfl, -, -⟩ | ⟨f', g', he, -⟩ | ⟨f', g', he, h' | h'⟩
    · exact .refl _
    · cases he
    · cases he
      exact .tens_l g (ihf h')
    · cases he
      have hb := (subAt_bounds h').1
      have := tokens_length_pos f
      omega
  all_goals
    intro s q v v₁ h
    rcases subAt_inv h with ⟨rfl, -, -⟩ | ⟨f', g', he, -⟩ | ⟨f', g', he, -⟩
    · exact .refl _
    · cases he
    · cases he

/-- **Two subterms starting at one place lie on one left spine.** -/
theorem leftSub_chain : ∀ {c s s' : CExpr S} {q v q₁ v₁ v₂ : ℕ}, SubAt c q v s q₁ v₁ → SubAt c q v s' q₁ v₂ →
    LeftSub s s' ∨ LeftSub s' s := by
  intro c
  induction c
  case comp f g ihf ihg =>
    intro s s' q v q₁ v₁ v₂ h h'
    rcases subAt_inv h with ⟨rfl, rfl, -⟩ | ⟨f₁, g₁, he, h₁ | h₁⟩ | ⟨f₁, g₁, he, -⟩
    · exact Or.inr (leftSub_of_start h')
    · cases he
      rcases subAt_inv h' with ⟨rfl, rfl, -⟩ | ⟨f₂, g₂, he', h₂ | h₂⟩ | ⟨f₂, g₂, he', -⟩
      · exact Or.inl (leftSub_of_start h)
      · cases he'
        exact ihf h₁ h₂
      · cases he'
        have b₁ := (subAt_bounds h₁).2
        have b₂ := (subAt_bounds h₂).1
        have := tokens_length_pos s
        omega
      · cases he'
    · cases he
      rcases subAt_inv h' with ⟨rfl, rfl, -⟩ | ⟨f₂, g₂, he', h₂ | h₂⟩ | ⟨f₂, g₂, he', -⟩
      · exact Or.inl (leftSub_of_start h)
      · cases he'
        have b₁ := (subAt_bounds h₁).1
        have b₂ := (subAt_bounds h₂).2
        have := tokens_length_pos s'
        omega
      · cases he'
        exact ihg h₁ h₂
      · cases he'
    · cases he
  case tensor f g ihf ihg =>
    intro s s' q v q₁ v₁ v₂ h h'
    rcases subAt_inv h with ⟨rfl, rfl, -⟩ | ⟨f₁, g₁, he, -⟩ | ⟨f₁, g₁, he, h₁ | h₁⟩
    · exact Or.inr (leftSub_of_start h')
    · cases he
    · cases he
      rcases subAt_inv h' with ⟨rfl, rfl, -⟩ | ⟨f₂, g₂, he', -⟩ | ⟨f₂, g₂, he', h₂ | h₂⟩
      · exact Or.inl (leftSub_of_start h)
      · cases he'
      · cases he'
        exact ihf h₁ h₂
      · cases he'
        have b₁ := (subAt_bounds h₁).2
        have b₂ := (subAt_bounds h₂).1
        have := tokens_length_pos s
        omega
    · cases he
      rcases subAt_inv h' with ⟨rfl, rfl, -⟩ | ⟨f₂, g₂, he', -⟩ | ⟨f₂, g₂, he', h₂ | h₂⟩
      · exact Or.inl (leftSub_of_start h)
      · cases he'
      · cases he'
        have b₁ := (subAt_bounds h₁).1
        have b₂ := (subAt_bounds h₂).2
        have := tokens_length_pos s'
        omega
      · cases he'
        exact ihg h₁ h₂
  all_goals
    intro s s' q v q₁ v₁ v₂ h h'
    rcases subAt_inv h with ⟨rfl, -, -⟩ | ⟨f', g', he, -⟩ | ⟨f', g', he, -⟩
    · rcases subAt_inv h' with ⟨rfl, -, -⟩ | ⟨f'', g'', he', -⟩ | ⟨f'', g'', he', -⟩
      · exact Or.inl (.refl _)
      · cases he'
      · cases he'
    · cases he
    · cases he

/-- A left subexpression of a table is the table. -/
theorem leftSub_table {s : CExpr S} {l : ℕ} {a b : ℕ × Bool} (h : LeftSub s (.table l a b)) : s = .table l a b := by
  cases h
  rfl

/-- **Two word subdivisions starting at one place are equal**, or any two composites of a table with a factor. -/
theorem strip_eq_of_start {c : CExpr S} {q v q₁ v₁ v₂ l l' : ℕ} {a b a' b' : ℕ × Bool} {G G' : CExpr S}
    (h : SubAt c q v (.comp (.table l a b) G) q₁ v₁) (h' : SubAt c q v (.comp (.table l' a' b') G') q₁ v₂) :
    CExpr.comp (.table l a b) G = .comp (.table l' a' b') G' := by
  rcases leftSub_chain h h' with h₂ | h₂
  · cases h₂ with
    | refl => rfl
    | compL _ h₃ => cases leftSub_table h₃
  · cases h₂ with
    | refl => rfl
    | compL _ h₃ => cases leftSub_table h₃

end Spine

/-! ## The composite tokens -/

section Tokens

variable {n : ℕ} {S : CouponSignature n}

/-- The token at an index in range is the entry. -/
theorem tokAt_of_lt {toks : List CToken} {t : ℕ} (h : t < toks.length) : tokAt toks t = toks[t] := by
  simp [tokAt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]

/-- **A composite token is the root token of a composite subterm.** -/
theorem tokAt_comp_root : ∀ {c : CExpr S} {q v t : ℕ}, t < c.tokens.length → (tokAt c.tokens t).1 = 8 →
    ∃ f g q' v', SubAt c q v (.comp f g) q' v' ∧ rootAt q' (.comp f g) = q + t := by
  intro c
  induction c
  case comp f g ihf ihg =>
    intro q v t ht h8
    have ht' := ht
    rw [tokens_length_comp] at ht'
    rw [tokAt_of_lt ht] at h8
    by_cases h1 : t < f.tokens.length
    · have e : (CExpr.comp f g).tokens[t] = f.tokens[t] := by
        simp only [CExpr.tokens]
        rw [List.getElem_append_left (by simp; omega), List.getElem_append_left h1]
      rw [e, ← tokAt_of_lt h1] at h8
      obtain ⟨f', g', q', v', hs, hr⟩ := ihf (q := q) (v := v) h1 h8
      exact ⟨f', g', q', v', subAt_trans (SubAt.compL SubAt.refl) hs, hr⟩
    · by_cases h2 : t < f.tokens.length + g.tokens.length
      · have h2' : t - f.tokens.length < g.tokens.length := by omega
        have e : (CExpr.comp f g).tokens[t] = g.tokens[t - f.tokens.length] := by
          simp only [CExpr.tokens]
          rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (by omega)]
        rw [e, ← tokAt_of_lt h2'] at h8
        obtain ⟨f', g', q', v', hs, hr⟩ := ihg (q := q + f.tokens.length) (v := v + nVars f) h2' h8
        exact ⟨f', g', q', v', subAt_trans (SubAt.compR SubAt.refl) hs, by rw [hr]; omega⟩
      · refine ⟨f, g, q, v, .refl, ?_⟩
        simp only [rootAt, tokens_length_comp]
        omega
  case tensor f g ihf ihg =>
    intro q v t ht h8
    have ht' := ht
    rw [tokens_length_tensor] at ht'
    rw [tokAt_of_lt ht] at h8
    by_cases h1 : t < f.tokens.length
    · have e : (CExpr.tensor f g).tokens[t] = f.tokens[t] := by
        simp only [CExpr.tokens]
        rw [List.getElem_append_left (by simp; omega), List.getElem_append_left h1]
      rw [e, ← tokAt_of_lt h1] at h8
      obtain ⟨f', g', q', v', hs, hr⟩ := ihf (q := q) (v := v) h1 h8
      exact ⟨f', g', q', v', subAt_trans (SubAt.tens_l SubAt.refl) hs, hr⟩
    · by_cases h2 : t < f.tokens.length + g.tokens.length
      · have h2' : t - f.tokens.length < g.tokens.length := by omega
        have e : (CExpr.tensor f g).tokens[t] = g.tokens[t - f.tokens.length] := by
          simp only [CExpr.tokens]
          rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (by omega)]
        rw [e, ← tokAt_of_lt h2'] at h8
        obtain ⟨f', g', q', v', hs, hr⟩ := ihg (q := q + f.tokens.length) (v := v + nVars f) h2' h8
        exact ⟨f', g', q', v', subAt_trans (SubAt.tens_r SubAt.refl) hs, by rw [hr]; omega⟩
      · exfalso
        have e : (CExpr.tensor f g).tokens[t] = SymPlGH.Record.Direct.tensTok := by
          simp only [CExpr.tokens]
          rw [List.getElem_append_right (by simp; omega)]
          simp
        rw [e] at h8
        simp at h8
  case select ls =>
    intro q v t ht h8
    exfalso
    rw [tokAt_of_lt ht] at h8
    cases t with
    | zero => simp [CExpr.tokens] at h8
    | succ k => simp [CExpr.tokens] at h8
  all_goals
    intro q v t ht h8
    exfalso
    rw [tokAt_of_lt ht] at h8
    simp only [CExpr.tokens, List.length_singleton, Nat.lt_one_iff] at ht
    subst ht
    simp [CExpr.tokens] at h8

/-- **A token of the kind `2` of the kind test is a composite token.** -/
theorem kindTest_two {L : ExactFieldPresentation} {R : RecordDatum L} {localL stripL leafL : ℕ → Bool}
    {ts : List CToken} {recs : List (ARec R.Perms)} (h : kindTest localL stripL leafL ts recs = 2) :
    (tokAt ts (ts.length - 1)).1 = 8 := by
  unfold kindTest at h
  dsimp only at h
  split_ifs at h <;> first | assumption | omega

/-- **The slice at a token ends at the token** when it is not empty. -/
theorem sliceAt_last {L : ExactFieldPresentation} {R : RecordDatum L} {toks : List CToken}
    {recs : List (ARec R.Perms)} {t : ℕ} (ht : t < toks.length)
    (h : (tokAt (sliceAt toks recs t) ((sliceAt toks recs t).length - 1)).1 = 8) : (tokAt toks t).1 = 8 := by
  unfold sliceAt at h
  by_cases hst : (recAt recs t).1 ≤ t
  · have hl : ((toks.drop (recAt recs t).1).take (t + 1 - (recAt recs t).1)).length = t + 1 - (recAt recs t).1 := by
      simp only [List.length_take, List.length_drop]
      omega
    rw [hl] at h
    have e : ((toks.drop (recAt recs t).1).take (t + 1 - (recAt recs t).1))[t + 1 - (recAt recs t).1 - 1]? =
        toks[t]? := by
      rw [List.getElem?_take_of_lt (by omega), List.getElem?_drop]
      congr 1
      omega
    simp only [tokAt, List.getD_eq_getElem?_getD] at h ⊢
    rw [e] at h
    exact h
  · have h0 : t + 1 - (recAt recs t).1 = 0 := by omega
    rw [h0] at h
    simp [tokAt] at h

/-- **A word token before a later place raises the offset of the word nodes.** -/
theorem wordOff_lt {toks : List CToken} {q q' : ℕ} (hq : q < q') (hlt : q < toks.length)
    (ht : wordInd (tokAt toks q) = 1) :
    ((toks.take q).map wordInd).sum < ((toks.take q').map wordInd).sum := by
  obtain ⟨k, rfl⟩ : ∃ k, q' = q + 1 + k := ⟨q' - (q + 1), by omega⟩
  rw [List.take_add, List.take_add_one, List.getElem?_eq_getElem hlt, tokAt_of_lt hlt] at *
  simp only [List.map_append, List.sum_append, Option.toList, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil] at *
  omega

end Tokens

/-! ## The tokens of the kind `2` on the environment of the walk -/

section RouteKind

variable {L : ExactFieldPresentation} {RT : RecordDatum L} {laws : RT.Laws} {M : MoritaLines RT laws}
  {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ} {Tb : EvenTables M hsize Λ val}
  {LB : LedgerOps Λ} {Gl : List ℕ} {R₀ : RecordDatum L} {H : Type} [Fintype H] [DecidableEq H] {d : ℕ}
  {d₀ : ℕ} {code₀ : R₀.Perms ↪ Fin d₀} {locLP stripLP leafLP : Program ℕ Bool NB BB}

/-- **The first token of a composite of a table is the table token.** -/
theorem tokAt_strip_start {c : CExpr R₀.signature} {l : ℕ} {a b : ℕ × Bool} {G : CExpr R₀.signature} {q v : ℕ}
    (hs : SubAt c 0 0 (.comp (.table l a b) G) q v) : q < c.tokens.length ∧ tokAt c.tokens q = (2, l, a, b) := by
  obtain ⟨pre, post, e, hl⟩ := toks_decomp c hs
  have e' : c.tokens = pre ++ ((2, l, a, b) :: (G.tokens ++ [SymPlGH.Record.Direct.compTok] ++ post)) := by
    rw [e]
    simp [CExpr.tokens]
  refine ⟨by rw [e']; simp; omega, ?_⟩
  rw [e']
  simp [tokAt, List.getD_eq_getElem?_getD, ← hl]

/-- **The tokens of the kind `2` have distinct offsets** on the environment of the walk at the lifts of an expression
(Section 12): a token of the kind `2` at the offset, read at the first token of its subterm, of the root
token of a word subdivision is that root token. -/
theorem routeKind_strip_root_inj {localL stripL leafL : ℕ → Bool} (hlocL : ∀ l, locLP.run l = localL l)
    (hstripL : ∀ l, stripLP.run l = stripL l) (hleafL : ∀ l, leafLP.run l = leafL l) (e : WEnvL Tb Gl R₀ H d)
    {c : CExpr R₀.signature} {P₀ : DecoProgram} (htoks : e.1.1.1 = c.tokens)
    (hrecs : e.1.1.2 = recsOf code₀ (eraseDecorated P₀) [] c 0 0) (offAt : ℕ → ℕ)
    (hoff : ∀ t, offAt t = ((e.1.1.1.take (recAt e.1.1.2 t).1).map wordInd).sum) {l : ℕ} {a b : ℕ × Bool}
    {G : CExpr R₀.signature} {q v : ℕ} (hs : SubAt c 0 0 (.comp (.table l a b) G) q v) :
    ∀ t' < e.1.1.1.length, (routeKindP Tb LB Gl R₀ H d code₀ locLP stripLP leafLP).run (e, t') = 2 →
      offAt t' = offAt (rootAt q (.comp (.table l a b) G)) → t' = rootAt q (.comp (.table l a b) G) := by
  intro t' ht' hk ho
  have hk' := hk
  rw [routeKindP_run, kindTokProgram_run code₀ locLP stripLP leafLP hlocL hstripL hleafL] at hk'
  have h8 := sliceAt_last ht' (kindTest_two hk')
  rw [htoks] at ht' h8
  obtain ⟨f, g, q', v', hs', hr⟩ := tokAt_comp_root (q := 0) (v := 0) ht' h8
  rw [Nat.zero_add] at hr
  subst hr
  have hst : ∀ {s : CExpr R₀.signature} {q₀ v₀ : ℕ}, SubAt c 0 0 s q₀ v₀ → (recAt e.1.1.2 (rootAt q₀ s)).1 = q₀ := by
    intro s q₀ v₀ h
    rw [hrecs, recAt_root code₀ (eraseDecorated P₀) [] c h]
    rfl
  have hk2 : coreNodeKindCode (coreKind localL stripL leafL (.comp f g)) = 2 := by
    rw [← hk, routeKindP_run]
    dsimp only
    rw [htoks, hrecs, sliceAt_root code₀ (eraseDecorated P₀) [] c hs']
    exact (kindTokProgram_tokens code₀ locLP stripLP leafLP hlocL hstripL hleafL _).symm
  obtain ⟨l', a', b', rfl⟩ : ∃ l' a' b', f = .table l' a' b' := by
    cases f
    case table l' a' b' => exact ⟨l', a', b', rfl⟩
    all_goals
      exfalso
      simp only [coreKind] at hk2
      split_ifs at hk2 <;> simp [coreNodeKindCode] at hk2
  rw [hoff, hoff, hst hs', hst hs, htoks] at ho
  obtain ⟨hq, hqt⟩ := tokAt_strip_start hs
  obtain ⟨hq', hqt'⟩ := tokAt_strip_start hs'
  have hw : ∀ (l₀ : ℕ) (a₀ b₀ : ℕ × Bool), wordInd ((2, l₀, a₀, b₀) : CToken) = 1 := by
    intro l₀ a₀ b₀
    simp [wordInd]
  have hqq : q' = q := by
    rcases Nat.lt_trichotomy q' q with h | h | h
    · have := wordOff_lt h hq' (by rw [hqt']; exact hw _ _ _)
      omega
    · exact h
    · have := wordOff_lt h hq (by rw [hqt]; exact hw _ _ _)
      omega
  subst hqq
  rw [strip_eq_of_start hs' hs]

end RouteKind

end SymPlGH.Evaluation.Odd.Record.EvenProg
