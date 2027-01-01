module

public import SymPlGH.Paper.Section14PlusDiscNodeSimS
public import SymPlGH.Paper.Section14PlusDiscFamilyGroupTrailing

/-!
# A trailing part of the expansion kept inside the disc (Section 14.10, Lemma 14.47)

Where the expansion of a node is `f ; g` with `g` a tensor product of identities and cups without local tensors (a cup
placed in a front, a regrouping of a front), the disc of the node is the disc of `f` with the cups pushed into it: the
written-out part is the same for both. The simulation of `f` by the part, up to the places `σa`, gives the simulation of
`f ; g` up to `σ` when the source letters of `g` are read at the places `σa` of the target of the part and its target
letters at the places `σ` (`NodeSimS.absorb`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  {T : LiftedLetters RT R₀.letters H} {d : ℕ} {code : RT.Perms ↪ Fin d} {act : H → RT.Perms → RT.Perms}
  {inProgram outP : CExpr R₀.signature → H} {X : CompressedExpansion R₀.signature} {ws : WordProgram}
  {passes : ℕ → ℕ × Bool → ℕ × Bool → ℕ → Prop} {l l' : H} {c c' : CExpr R₀.signature}
  {lm : ℕ × ℕ → ℕ × ℕ} {U : ℕ × ℕ → Prop}
  {f g f' : CExpr R₀.signature} {o o' vb vb' i : ℕ} {y y' : List (Fin d)} {σ σa : ℕ → ℕ}

set_option quotPrecheck false
set_option hygiene false

local notation "𝐒" => NodeSimS T code act inProgram outP X ws passes lm U c c' y y'

/-- **A trailing part without local tensors kept inside the part**: from the simulation of `f` up to `σa`, the
simulation of `f ; g` up to `σ`, where the source letters of `g` are read at the places `σa` and its target letters at
the places `σ` of the target of the part. -/
theorem NodeSimS.absorb (hf : 𝐒 σa f f' o o' vb vb' l l')
    (ht : PosAt c (.comp f g) o i vb)
    (hact : ∀ t, act t 1 = 1) (hact1 : ∀ a, act 1 a = a)
    (hout : outP f = outP g)
    (hfree : OccFree g = true)
    (hp : compPairs ws g (o + leafCount f) = [])
    (hno : ∀ e ∈ leavesFrom g (o + leafCount f), (∀ a s t, e.2 ≠ .table a s t) ∧
      (∀ a, e.2 ≠ .read a) ∧ (∀ a, e.2 ≠ .select [a]))
    (hgs : ∀ (k : ℕ) (x : (ℕ × ℕ) × Bool), (runSrc ws g (o + leafCount f))[k]? = some x → U x.1 →
      ∃ z, ((runTgt ws f' o')[σa k]?).map Prod.fst = some z ∧
        WireMove T code act inProgram outP X ws passes 1 c' y' z (lm x.1) 1)
    (hgt : ∀ (k : ℕ) (x : (ℕ × ℕ) × Bool), (runTgt ws g (o + leafCount f))[k]? = some x → U x.1 →
      ∃ z, ((runTgt ws f' o')[σ k]?).map Prod.fst = some z ∧
        WireMove T code act inProgram outP X ws passes 1 c' y' (lm x.1) z 1) :
    𝐒 σ (.comp f g) f' o o' vb vb' l l' where
  src j x hx hu := hf.src j x hx hu
  tgt k x hx hu := hgt k x hx hu
  top := by
    rw [topCL_comp_free_right code act inProgram outP hact1 hact f g hfree hout]
    simp only [nVars, CExpr.varKinds, List.length_append, List.take_take, min_eq_left (Nat.le_add_right _ _)]
    exact hf.top
  bands j A B k a b hi ha hb hua hub := by
    cases j with
    | zero =>
      simp only [compPairs, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hi
      obtain ⟨rfl, rfl⟩ := hi
      rw [List.getElem?_map] at ha hb
      obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.mp ha
      obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.mp hb
      obtain ⟨a', ha', hxa⟩ := hf.tgt k x hx hua
      obtain ⟨b', hb', hbz⟩ := hgs k z hz hub
      have he : a' = b' := Option.some.inj (ha'.symm.trans hb')
      rw [compMoves, List.getD_cons_zero, movesPerm_srcMoves_occFree T code act inProgram outP X ws
        hact g hfree]
      subst he
      exact hxa.trans_one_right hbz
    | succ j =>
      rw [compPairs, List.getElem?_cons_succ, hp, List.append_nil] at hi
      have hj := (List.getElem?_eq_some_iff.mp hi).1
      have hlen := length_compMoves T code act inProgram outP X ws l f vb y o
      rw [compMoves, List.getD_cons_succ, List.getD_append _ _ _ _ (by omega)]
      exact hf.bands j A B k a b hi ha hb hua hub
  leaves st x z hs hn hlo hhi hx hz := by
    by_cases h : x.1 < o + leafCount f
    · exact hf.leaves st x z hs hn hlo h hx hz
    · rw [leafCount] at hhi
      exact False.elim (noLeafStepAt (R₀ := R₀) ht.compR hno hs hn (by omega) (by omega))


/-- **A part of the expansion without composites, local tensors, tables or readers** (identities and cups) simulated
by an occurrence-free part: only the letters at the two boundaries are to be matched. -/
theorem NodeSimS.ofFlat {t t' : CExpr R₀.signature} (ht : PosAt c t o i vb)
    (hact : ∀ t, act t 1 = 1) (hfree : OccFree t = true) (hfree' : OccFree t' = true)
    (hp : compPairs ws t o = [])
    (hno : ∀ e ∈ leavesFrom t o, (∀ a s u, e.2 ≠ .table a s u) ∧ (∀ a, e.2 ≠ .read a) ∧ (∀ a, e.2 ≠ .select [a]))
    (hsrc : ∀ (j : ℕ) (x : (ℕ × ℕ) × Bool), (runSrc ws t o)[j]? = some x → U x.1 →
      ∃ z, ((runSrc ws t' o')[j]?).map Prod.fst = some z ∧
        WireMove T code act inProgram outP X ws passes 1 c' y' z (lm x.1) 1)
    (htgt : ∀ (k : ℕ) (x : (ℕ × ℕ) × Bool), (runTgt ws t o)[k]? = some x → U x.1 →
      ∃ z, ((runTgt ws t' o')[σ k]?).map Prod.fst = some z ∧
        WireMove T code act inProgram outP X ws passes 1 c' y' (lm x.1) z 1) :
    𝐒 σ t t' o o' vb vb' l l' where
  src j x hx hu := by
    obtain ⟨z, hz, hw⟩ := hsrc j x hx hu
    refine ⟨z, hz, hw, ?_⟩
    rw [movesPerm_srcMoves_occFree T code act inProgram outP X ws hact t hfree,
      movesPerm_srcMoves_occFree T code act inProgram outP X ws hact t' hfree']
  tgt := htgt
  top := by
    rw [topCL_occFree code act inProgram outP hact t hfree, topCL_occFree code act inProgram outP hact t' hfree']
  bands j A B k a b hi := by rw [hp] at hi; simp at hi
  leaves st x z hs hn hlo hhi _ _ := False.elim (noLeafStepAt (R₀ := R₀) ht hno hs hn hlo hhi)


/-- **A tensor product of parts without composites, local tensors, tables or readers** (identities and cups) matched
arm by arm with occurrence-free parts: only the boundary letters of the arms matter, at any lifts. -/
theorem NodeSimS.tensorFlat {f₁ f₂ g₁ g₂ : CExpr R₀.signature} {σ₁ σ₂ : ℕ → ℕ} {l₁ l₁' l₂ l₂' : H}
    (ht : PosAt c (.tensor f₁ f₂) o i vb)
    (hact : ∀ t, act t 1 = 1) (hfree : OccFree (.tensor f₁ f₂) = true) (hfree' : OccFree (.tensor g₁ g₂) = true)
    (hp : compPairs ws (.tensor f₁ f₂) o = [])
    (hno : ∀ e ∈ leavesFrom (.tensor f₁ f₂) o, (∀ a s u, e.2 ≠ .table a s u) ∧ (∀ a, e.2 ≠ .read a) ∧
      (∀ a, e.2 ≠ .select [a]))
    (h₁ : 𝐒 σ₁ f₁ g₁ o o' vb vb' l₁ l₁')
    (h₂ : 𝐒 σ₂ f₂ g₂ (o + leafCount f₁) (o' + leafCount g₁) (vb + nVars f₁) (vb' + nVars g₁) l₂ l₂')
    (hlen : inLen ws f₁ = inLen ws g₁) :
    𝐒 (tensorσ (runTgt ws f₁ o).length (runTgt ws g₁ o').length σ₁ σ₂) (.tensor f₁ f₂) (.tensor g₁ g₂)
      o o' vb vb' l l' := by
  refine NodeSimS.ofFlat ht hact hfree hfree' hp hno (fun j x hx hu => ?_) (fun k x hx hu => ?_)
  · rw [runSrc] at hx ⊢
    by_cases h : j < inLen ws f₁
    · rw [List.getElem?_append_left (by rwa [length_runSrc])] at hx
      obtain ⟨z, hz, hw, -⟩ := h₁.src j x hx hu
      exact ⟨z, by rw [List.getElem?_append_left (by rw [length_runSrc]; omega)]; exact hz, hw⟩
    · rw [List.getElem?_append_right (by rw [length_runSrc]; omega), length_runSrc] at hx
      obtain ⟨z, hz, hw, -⟩ := h₂.src _ x hx hu
      refine ⟨z, ?_, hw⟩
      rw [List.getElem?_append_right (by rw [length_runSrc]; omega), length_runSrc, ← hlen]
      exact hz
  · rw [runTgt] at hx ⊢
    unfold tensorσ
    by_cases h : k < (runTgt ws f₁ o).length
    · rw [List.getElem?_append_left h] at hx
      simp only [h, ↓reduceIte]
      obtain ⟨z, hz, hw⟩ := h₁.tgt k x hx hu
      refine ⟨z, ?_, hw⟩
      have hlt : σ₁ k < (runTgt ws g₁ o').length := by
        rcases hq : (runTgt ws g₁ o')[σ₁ k]? with _ | q
        · rw [hq] at hz; simp at hz
        · exact (List.getElem?_eq_some_iff.mp hq).1
      rw [List.getElem?_append_left hlt]
      exact hz
    · rw [List.getElem?_append_right (by omega)] at hx
      simp only [h, ↓reduceIte]
      rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]
      exact (h₂.tgt _ x hx hu)


theorem compMoves_occFree (hact : ∀ t, act t 1 = 1) :
    ∀ (g : CExpr R₀.signature), OccFree g = true → ∀ (ρ : H) (vb : ℕ) (y : List (Fin d)),
      ∀ m ∈ compMoves T code act inProgram outP X ws ρ g vb y, ∀ k, movesPerm (m k) = 1
  | .comp f g, h, ρ, vb, y, m, hm, k => by
      simp only [OccFree, Bool.and_eq_true] at h
      simp only [compMoves, List.mem_cons, List.mem_append] at hm
      rcases hm with rfl | hm | hm
      · exact movesPerm_srcMoves_occFree T code act inProgram outP X ws hact g h.2 _ _ _ _
      · exact compMoves_occFree hact f h.1 _ _ _ m hm k
      · exact compMoves_occFree hact g h.2 _ _ _ m hm k
  | .tensor f g, h, ρ, vb, y, m, hm, k => by
      simp only [OccFree, Bool.and_eq_true] at h
      simp only [compMoves, List.mem_append] at hm
      rcases hm with hm | hm
      · exact compMoves_occFree hact f h.1 _ _ _ m hm k
      · exact compMoves_occFree hact g h.2 _ _ _ m hm k
  | .occ _, h, _, _, _, _, _, _ => by simp [OccFree] at h
  | .read _, _, _, _, _, m, hm, _ => by simp [compMoves] at hm
  | .select _, _, _, _, _, m, hm, _ => by simp [compMoves] at hm
  | .identity _, _, _, _, _, m, hm, _ => by simp [compMoves] at hm
  | .cup _, _, _, _, _, m, hm, _ => by simp [compMoves] at hm
  | .cap _, _, _, _, _, m, hm, _ => by simp [compMoves] at hm
  | .table _ _ _, _, _, _, _, m, hm, _ => by simp [compMoves] at hm

theorem movesPerm_compMoves_getD (hact : ∀ t, act t 1 = 1) {g : CExpr R₀.signature} (hg : OccFree g = true)
    (ρ : H) (vb : ℕ) (y : List (Fin d)) (i k : ℕ) :
    movesPerm (((compMoves T code act inProgram outP X ws ρ g vb y).getD i fun _ => []) k) = 1 := by
  by_cases h : i < (compMoves T code act inProgram outP X ws ρ g vb y).length
  · rw [List.getD_eq_getElem _ _ h]
    exact compMoves_occFree hact g hg ρ vb y _ (List.getElem_mem h) k
  · rw [List.getD_eq_default _ _ (by omega)]; rfl

/-- **A tensor product of occurrence-free parts matched arm by arm with occurrence-free parts**, at any lifts: all moves
are `1`. -/
theorem NodeSimS.tensorOcc {f₁ f₂ g₁ g₂ : CExpr R₀.signature} {σ₁ σ₂ : ℕ → ℕ} {l₁ l₁' l₂ l₂' : H}
    (hact : ∀ t, act t 1 = 1) (hf₁ : OccFree f₁ = true) (hf₂ : OccFree f₂ = true)
    (hg₁ : OccFree g₁ = true) (hg₂ : OccFree g₂ = true)
    (h₁ : 𝐒 σ₁ f₁ g₁ o o' vb vb' l₁ l₁')
    (h₂ : 𝐒 σ₂ f₂ g₂ (o + leafCount f₁) (o' + leafCount g₁) (vb + nVars f₁) (vb' + nVars g₁) l₂ l₂')
    (hlen : inLen ws f₁ = inLen ws g₁) :
    𝐒 (tensorσ (runTgt ws f₁ o).length (runTgt ws g₁ o').length σ₁ σ₂) (.tensor f₁ f₂) (.tensor g₁ g₂)
      o o' vb vb' l l' where
  src j x hx hu := by
    have hfree : OccFree (CExpr.tensor f₁ f₂) = true := by simp [OccFree, hf₁, hf₂]
    have hfree' : OccFree (CExpr.tensor g₁ g₂) = true := by simp [OccFree, hg₁, hg₂]
    rw [movesPerm_srcMoves_occFree T code act inProgram outP X ws hact _ hfree,
      movesPerm_srcMoves_occFree T code act inProgram outP X ws hact _ hfree']
    rw [runSrc] at hx ⊢
    by_cases h : j < inLen ws f₁
    · rw [List.getElem?_append_left (by rwa [length_runSrc])] at hx
      obtain ⟨z, hz, hw, -⟩ := h₁.src j x hx hu
      exact ⟨z, by rw [List.getElem?_append_left (by rw [length_runSrc]; omega)]; exact hz, hw, rfl⟩
    · rw [List.getElem?_append_right (by rw [length_runSrc]; omega), length_runSrc] at hx
      obtain ⟨z, hz, hw, -⟩ := h₂.src _ x hx hu
      refine ⟨z, ?_, hw, rfl⟩
      rw [List.getElem?_append_right (by rw [length_runSrc]; omega), length_runSrc, ← hlen]
      exact hz
  tgt k x hx hu := by
    rw [runTgt] at hx ⊢
    unfold tensorσ
    by_cases h : k < (runTgt ws f₁ o).length
    · rw [List.getElem?_append_left h] at hx
      simp only [h, ↓reduceIte]
      obtain ⟨z, hz, hw⟩ := h₁.tgt k x hx hu
      refine ⟨z, ?_, hw⟩
      have hlt : σ₁ k < (runTgt ws g₁ o').length := by
        rcases hq : (runTgt ws g₁ o')[σ₁ k]? with _ | q
        · rw [hq] at hz; simp at hz
        · exact (List.getElem?_eq_some_iff.mp hq).1
      rw [List.getElem?_append_left hlt]
      exact hz
    · rw [List.getElem?_append_right (by omega)] at hx
      simp only [h, ↓reduceIte]
      rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]
      exact (h₂.tgt _ x hx hu)
  top := by
    rw [topCL_occFree code act inProgram outP hact _ (by simp [OccFree, hf₁, hf₂]),
      topCL_occFree code act inProgram outP hact _ (by simp [OccFree, hg₁, hg₂])]
  bands i A B k a b hi ha hb hua hub := by
    rw [movesPerm_compMoves_getD hact (by simp [OccFree, hf₁, hf₂])]
    simp only [compPairs] at hi
    by_cases h : i < (compPairs ws f₁ o).length
    · rw [List.getElem?_append_left h] at hi
      have := h₁.bands i A B k a b hi ha hb hua hub
      rwa [movesPerm_compMoves_getD hact hf₁] at this
    · rw [List.getElem?_append_right (by omega)] at hi
      have := h₂.bands _ A B k a b hi ha hb hua hub
      rwa [movesPerm_compMoves_getD hact hf₂] at this
  leaves st x z hs hn hlo hhi hx hz := by
    by_cases h : x.1 < o + leafCount f₁
    · exact h₁.leaves st x z hs hn hlo h hx hz
    · exact h₂.leaves st x z hs hn (by omega) (by simp only [leafCount] at hhi; omega) hx hz

end SymPlGH.Paper.Section14Record
