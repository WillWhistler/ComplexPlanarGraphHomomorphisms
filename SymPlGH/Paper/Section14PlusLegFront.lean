module

public import SymPlGH.Paper.Section14PlusDiscFrontVars

/-!
# The coordinates of the fronts as chains of index maps (proof of Lemma 14.36)

The coordinates of the front of a disc of the pruned family (`frontVarsOf`) are those of the outermost front, read
through the index maps of the constructions on the way to the disc: a construction (C1) and a construction (C2) shift
the indices by the letters before the inner disc, a pairing (C3) inserts the coordinates of its readers after the
letters of `L` (`legPairFn`), a wire bent into the front changes nothing. The discs of the pruned family come with the
chains of these maps (`legChainOf`, `legBodyChainOf`), and the coordinate at the index `m` of the front of a disc is the
value at `m` of its chain applied to the outermost coordinates (`legEval`, `frontVarsOf_legChainOf`). So only the
indices wanted need be followed, never the fronts themselves, which may be exponentially long.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Paper.Section14Composite SymPlGH.Evaluation.Odd.Record

variable {W A : Type} (wl : List W → ℕ) (leaf : Disc W A → Bool) (capV : List Step → Disc W A → List ℕ)

/-- The coordinates of the front of the paired disc of a pairing, as a function of the index: the coordinates `F` of
the front `L R`, with the coordinates `cs` inserted after the `k` letters of `L`. -/
def legPairFn (k : ℕ) (F : ℕ → ℕ) (cs : List ℕ) (m : ℕ) : ℕ :=
  if m < k then F m else if m < k + cs.length then cs.getD (m - k) 0 else F (m - cs.length)

/-- **An index map of a construction**: a shift by the letters before the inner disc, or the insertion of the
coordinates of the readers of the pairing at a position, after `k` letters. -/
abbrev LegDesc (W A : Type) := ℕ ⊕ (ℕ × List Step × Disc W A)

/-- The coordinates of the inner front from those of the outer front. -/
def legApply (F : ℕ → ℕ) : LegDesc W A → ℕ → ℕ
  | .inl a => fun m => F (m + a)
  | .inr (k, q, δ) => legPairFn k F (capV q δ)

/-- **The coordinates through a chain of index maps**, from the outermost. -/
def legEval (ds : List (LegDesc W A)) (F : ℕ → ℕ) : ℕ → ℕ := ds.foldl (legApply capV) F

theorem legEval_snoc (ds : List (LegDesc W A)) (d : LegDesc W A) (F : ℕ → ℕ) :
    legEval capV (ds ++ [d]) F = legApply capV (legEval capV ds F) d := by
  simp [legEval, List.foldl_append]

mutual
/-- **The discs of the pruned family at their positions, with the chains of index maps to their fronts**, the chain
`ds` leading to the disc `Δ` at `p`. -/
def legChainOf (p : List Step) (ds : List (LegDesc W A)) : Disc W A → List (List Step × List (LegDesc W A))
  | .local _ none b => (p, ds) :: legBodyChainOf p ds b
  | .local _ (some _) b => (p, ds) :: legBodyChainOf (p ++ [Step.compR]) ds b
  | .wrap q X chi d => (p, ds) :: legChainOf (p ++ wrapSteps) (ds ++ [.inl (wl X)]) d
  | .bend _ => [(p, ds)]
  | .pairing d L Y R a => (p, ds) ::
      (if leaf (.pairing d L Y R a) then
        (legChainOf (p ++ [Step.compL]) (ds ++ [.inr (wl L, p, .pairing d L Y R a)]) d).tail
      else legChainOf (p ++ [Step.compL]) (ds ++ [.inr (wl L, p, .pairing d L Y R a)]) d)
  | .bendFront _ d _ => (p, ds) :: legChainOf (p ++ bendFrontSteps) ds d

/-- The discs of the pruned families of the discs of a construction (C1) with their chains. -/
def legBodyChainOf (p : List Step) (ds : List (LegDesc W A)) : Body W A → List (List Step × List (LegDesc W A))
  | .nil => []
  | .disc d r => legChainOf (p ++ [Step.tens_l]) ds d ++ legBodyChainOf (p ++ [Step.tens_r]) (ds ++ [.inl (dFrontLen wl d)]) r
  | .leg w r => legBodyChainOf (p ++ [Step.tens_r]) (ds ++ [.inl (wl w)]) r
end

/-- A list of coordinates agrees with a function at its indices. -/
def LegAgree (fr : List ℕ) (F : ℕ → ℕ) : Prop := ∀ m < fr.length, fr.getD m 0 = F m

theorem legAgree_take {fr : List ℕ} {F : ℕ → ℕ} (h : LegAgree fr F) (n : ℕ) : LegAgree (fr.take n) F := by
  intro m hm
  rw [List.length_take] at hm
  rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_take, ← List.getD_eq_getElem _ 0 (by omega)]
  exact h m (by omega)

theorem legAgree_drop {fr : List ℕ} {F : ℕ → ℕ} (h : LegAgree fr F) (k : ℕ) : LegAgree (fr.drop k) (fun m => F (m + k)) := by
  intro m hm
  rw [List.length_drop] at hm
  rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_drop, ← List.getD_eq_getElem _ 0 (by omega),
    Nat.add_comm k m]
  exact h (m + k) (by omega)

theorem legAgree_pairFront {fr : List ℕ} {F : ℕ → ℕ} (h : LegAgree fr F) {k : ℕ} (hk : k ≤ fr.length) (cs : List ℕ) :
    LegAgree (pairFront k fr cs) (legPairFn k F cs) := by
  intro m hm
  simp only [pairFront, List.length_append, List.length_take, List.length_drop] at hm
  unfold pairFront legPairFn
  by_cases h1 : m < k
  · rw [if_pos h1, List.getD_eq_getElem _ _ (by simp; omega), List.getElem_append_left (by simp; omega),
      List.getElem_take, ← List.getD_eq_getElem _ 0 (by omega)]
    exact h m (by omega)
  · rw [if_neg h1]
    by_cases h2 : m < k + cs.length
    · rw [if_pos h2, List.getD_eq_getElem _ _ (by simp; omega), List.getElem_append_right (by simp; omega),
        List.getElem_append_left (by simp; omega), List.getD_eq_getElem _ _ (by omega)]
      congr 1
      simp; omega
    · rw [if_neg h2, List.getD_eq_getElem _ _ (by simp; omega), List.getElem_append_right (by simp; omega),
        List.getElem_append_right (by simp; omega), List.getElem_drop, ← List.getD_eq_getElem _ 0 (by simp; omega)]
      have := h (m - cs.length) (by omega)
      rw [← this]
      congr 1
      simp; omega

/-- The relation of a coordinate list to a chain. -/
def LegChainRel (F₀ : ℕ → ℕ) (e : List Step × List ℕ) (e' : List Step × List (LegDesc W A)) : Prop :=
  e.1 = e'.1 ∧ LegAgree e.2 (legEval capV e'.2 F₀)

mutual
/-- **The coordinates of the fronts are the values of the chains**: when the given coordinates agree with the chain
`ds` applied to `F₀`, are at least as many as the letters of the front, and the coordinates of the readers of the
pairings fit, every disc of the pruned family has the coordinates of its chain. -/
theorem frontVarsOf_legChainOf (F₀ : ℕ → ℕ) : ∀ (p : List Step) (fr : List ℕ) (ds : List (LegDesc W A)) (Δ : Disc W A),
    CapFits wl capV p Δ → dFrontLen wl Δ ≤ fr.length → LegAgree fr (legEval capV ds F₀) →
    List.Forall₂ (LegChainRel capV F₀) (frontVarsOf wl leaf capV p fr Δ) (legChainOf wl leaf p ds Δ)
  | p, fr, ds, .local q none b, hc, hl, ha => by
      refine List.Forall₂.cons ⟨rfl, legAgree_take ha _⟩ ?_
      exact bodyFrontVarsOf_legChainOf F₀ p _ ds b hc (by simp [dFrontLen] at hl ⊢; omega) (legAgree_take ha _)
  | p, fr, ds, .local q (some l) b, hc, hl, ha => by
      refine List.Forall₂.cons ⟨rfl, legAgree_take ha _⟩ ?_
      exact bodyFrontVarsOf_legChainOf F₀ _ _ ds b hc (by simp [dFrontLen] at hl ⊢; omega) (legAgree_take ha _)
  | p, fr, ds, .wrap q X chi d, hc, hl, ha => by
      refine List.Forall₂.cons ⟨rfl, legAgree_take ha _⟩ ?_
      refine frontVarsOf_legChainOf F₀ _ _ _ d hc ?_ ?_
      · simp only [dFrontLen] at hl ⊢
        simp only [List.length_drop, List.length_take]; omega
      · rw [legEval_snoc]
        exact legAgree_drop (legAgree_take ha _) _
  | p, fr, ds, .bend X, hc, hl, ha => List.Forall₂.cons ⟨rfl, legAgree_take ha _⟩ List.Forall₂.nil
  | p, fr, ds, .pairing d L Y R a, hc, hl, ha => by
      refine List.Forall₂.cons ⟨rfl, legAgree_take ha _⟩ ?_
      have hk : wl L ≤ (fr.take (dFrontLen wl (.pairing d L Y R a))).length := by
        simp only [dFrontLen] at hl ⊢
        simp only [List.length_take]; omega
      have hd : dFrontLen wl d ≤
          (pairFront (wl L) (fr.take (dFrontLen wl (.pairing d L Y R a))) (capV p (.pairing d L Y R a))).length := by
        simp only [dFrontLen] at hl ⊢
        simp only [pairFront, List.length_append, List.length_take, List.length_drop]
        have := hc.1; omega
      have ih := frontVarsOf_legChainOf F₀ _ _ (ds ++ [.inr (wl L, p, .pairing d L Y R a)]) d hc.2 hd (by
        rw [legEval_snoc]
        exact legAgree_pairFront (legAgree_take ha _) hk _)
      split_ifs
      · exact forall₂_tail ih
      · exact ih
  | p, fr, ds, .bendFront q d X, hc, hl, ha => by
      refine List.Forall₂.cons ⟨rfl, legAgree_take ha _⟩ ?_
      refine frontVarsOf_legChainOf F₀ _ _ ds d hc ?_ (legAgree_take ha _)
      simp only [dFrontLen] at hl ⊢
      simp only [List.length_take]; omega

theorem bodyFrontVarsOf_legChainOf (F₀ : ℕ → ℕ) : ∀ (p : List Step) (fr : List ℕ) (ds : List (LegDesc W A))
    (b : Body W A), BodyCapFits wl capV p b → bFrontLen wl b ≤ fr.length → LegAgree fr (legEval capV ds F₀) →
    List.Forall₂ (LegChainRel capV F₀) (bodyFrontVarsOf wl leaf capV p fr b) (legBodyChainOf wl leaf p ds b)
  | p, fr, ds, .nil, _, _, _ => List.Forall₂.nil
  | p, fr, ds, .disc d r, hc, hl, ha => by
      simp only [bFrontLen] at hl
      refine List.rel_append (frontVarsOf_legChainOf F₀ _ fr ds d hc.1 (by omega) ha) ?_
      refine bodyFrontVarsOf_legChainOf F₀ _ _ _ r hc.2 (by rw [List.length_drop]; omega) ?_
      rw [legEval_snoc]
      exact legAgree_drop ha _
  | p, fr, ds, .leg w r, hc, hl, ha => by
      simp only [bFrontLen] at hl
      refine bodyFrontVarsOf_legChainOf F₀ _ _ _ r hc (by rw [List.length_drop]; omega) ?_
      rw [legEval_snoc]
      exact legAgree_drop ha _
end

/-! ## Following one index through a chain -/

/-- **An index map as data**: a shift, or the insertion of `n` coordinates of readers after `k` letters, at the
level `c` (the length of the position of its pairing). -/
abbrev LegPDesc := ℕ ⊕ (ℕ × ℕ × ℕ)

/-- **The origin of an index**: an index of the outermost front, or the reader `i` of the pairing at the level `c`. -/
abbrev LegOrigin := ℕ ⊕ (ℕ × ℕ)

/-- One index map read backwards on an origin. -/
def legOriginStep (d : LegPDesc) (o : LegOrigin) : LegOrigin :=
  match o with
  | .inr r => .inr r
  | .inl m =>
    match d with
    | .inl a => .inl (m + a)
    | .inr (k, n, c) => if m < k then .inl m else if m < k + n then .inr (c, m - k) else .inl (m - n)

/-- **The origin of the index `m` of the innermost front**, through a chain read from the innermost map. -/
def legOriginOf (ds : List LegPDesc) (m : ℕ) : LegOrigin := ds.foldr legOriginStep (.inl m)

/-- The coordinate of an origin: the outermost coordinates at an index, the coordinate `cv c i` of the reader `i` of
the pairing at the level `c`. -/
def legResolve (F : ℕ → ℕ) (cv : ℕ → ℕ → ℕ) : LegOrigin → ℕ
  | .inl m => F m
  | .inr (c, i) => cv c i

/-- An index map as data for an index map: the same shift, or the same number of letters, the number of the readers of
the pairing, and its readers at the level of its position. -/
def LegDescRel (cv : ℕ → ℕ → ℕ) : LegPDesc → LegDesc W A → Prop
  | .inl a, .inl b => a = b
  | .inr (k, n, c), .inr (k', q, δ) => k = k' ∧ n = (capV q δ).length ∧ ∀ i < n, cv c i = (capV q δ).getD i 0
  | _, _ => False

/-- **The value of a chain at an index is the coordinate of its origin.** -/
theorem legEval_eq_originOf (cv : ℕ → ℕ → ℕ) :
    ∀ (pds : List LegPDesc) (ds : List (LegDesc W A)), List.Forall₂ (LegDescRel capV cv) pds ds →
      ∀ (F : ℕ → ℕ) (m : ℕ), legEval capV ds F m = legResolve F cv (legOriginOf pds m)
  | [], [], _, F, m => rfl
  | pd :: pds, d :: ds, .cons hd hr, F, m => by
      have ih := legEval_eq_originOf cv pds ds hr (legApply capV F d) m
      change legEval capV ds (legApply capV F d) m = legResolve F cv (legOriginStep pd (legOriginOf pds m))
      rw [ih]
      generalize legOriginOf pds m = o
      rcases o with j | ⟨c, i⟩
      · rcases pd with a | ⟨k, n, c⟩ <;> rcases d with b | ⟨k', q, δ⟩ <;> simp only [LegDescRel] at hd
        · subst hd
          rfl
        · obtain ⟨rfl, rfl, hcv⟩ := hd
          simp only [legOriginStep, legResolve, legApply, legPairFn]
          split_ifs with h1 h2 <;> simp only [legResolve]
          exact (hcv _ (by omega)).symm
      · rcases pd with a | ⟨k, n, c'⟩ <;> rcases d with b | ⟨k', q, δ⟩ <;> simp only [LegDescRel] at hd <;>
          simp only [legOriginStep, legResolve] <;> exact absurd hd (by simp)

/-! ## Looking up a position -/

theorem legLookup_forall₂ {α β : Type} {Q : α → β → Prop} {l : List (List Step × α)} {l' : List (List Step × β)}
    (h : List.Forall₂ (fun e e' => e.1 = e'.1 ∧ Q e.2 e'.2) l l') {p : List Step} {a : α} (ha : l.lookup p = some a) :
    ∃ b, l'.lookup p = some b ∧ Q a b := by
  induction h with
  | nil => simp at ha
  | @cons e e' l l' he _ ih =>
      obtain ⟨e1, e2⟩ := e
      obtain ⟨e1', e2'⟩ := e'
      obtain ⟨rfl, hq⟩ := he
      by_cases hp : p = e1
      · subst hp
        simp only [List.lookup_cons, beq_self_eq_true, Option.some.injEq] at ha ⊢
        subst ha
        exact ⟨e2', rfl, hq⟩
      · have hb : (p == e1) = false := by simpa using hp
        simp only [List.lookup_cons, hb] at ha ⊢
        exact ih ha

/-- **The coordinates of the front of a disc of the pruned family are the values of its chain**, at a disc with an
empty front whose coordinates of the readers of the pairings fit: at the position `p` of the pruned family the
coordinates `frontVarsAt` agree with the chain of `p` applied to zero. -/
theorem frontVarsAt_legChain (Δ : Disc W A) (hc : CapFits List.length capV [] Δ) (hf : dFrontLen List.length Δ = 0)
    {p : List Step} {fv : List ℕ} (hp : (frontVarsOf List.length leaf capV [] [] Δ).lookup p = some fv) :
    ∃ ds, (legChainOf List.length leaf [] [] Δ).lookup p = some ds ∧ LegAgree fv (legEval capV ds fun _ => 0) := by
  have h := frontVarsOf_legChainOf List.length leaf capV (fun _ => 0) [] [] [] Δ hc (by simp [hf])
    (fun m hm => by simp at hm)
  exact legLookup_forall₂ (Q := fun fv ds => LegAgree fv (legEval capV ds fun _ => 0)) (h.imp fun _ _ h => ⟨h.1, h.2⟩) hp

end SymPlGH.Paper.Section14Record
