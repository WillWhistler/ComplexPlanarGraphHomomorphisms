module

public import SymPlGH.Paper.Section14RecordPlusEntryPrivWalkLiveSteps
public import SymPlGH.Paper.Section14RecordPlusRunsChainSpanNbrs
public import SymPlGH.Paper.Section14RecordPlusEntryPrivWalkCores

/-!
# The position of a subterm of an expression (Section 14.10, Lemma 14.47; Lemma 14.37)

A subterm of an expression sits at a position (`PosAt`): the number of its first leaf, of its first composite and of
its first variable. The leaves, the pairs of the composites and the letters of the readers of the subterm are those of
the expression there (`leavesFrom_posAt`, `compPairs_posAt`, `varLetters_posAt`), so a band of the subterm is listed
among the band neighbours of its letters in the expression (`bandNbrs_posAt`).

A letter at the source of no cap lies in the source of at most one composite, at one place (`srcPlace_unique`): the
band from the target of the first arm to a letter of the source of the second arm is unique.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

section Pos

variable {n : ℕ} {S : CouponSignature n} (ws : WordProgram)

/-- **A subterm of an expression at a position**: the numbers of its first leaf, its first composite and its first
variable. -/
inductive PosAt (c : CExpr S) : CExpr S → ℕ → ℕ → ℕ → Prop
  | refl : PosAt c c 0 0 0
  | compL {f g : CExpr S} {o i vb : ℕ} : PosAt c (.comp f g) o i vb → PosAt c f o (i + 1) vb
  | compR {f g : CExpr S} {o i vb : ℕ} : PosAt c (.comp f g) o i vb →
      PosAt c g (o + leafCount f) (i + 1 + nComp f) (vb + nVars f)
  | tens_l {f g : CExpr S} {o i vb : ℕ} : PosAt c (.tensor f g) o i vb → PosAt c f o i vb
  | tens_r {f g : CExpr S} {o i vb : ℕ} : PosAt c (.tensor f g) o i vb →
      PosAt c g (o + leafCount f) (i + nComp f) (vb + nVars f)

variable {ws}

theorem leavesFrom_posAt {c d : CExpr S} {o i vb : ℕ} (h : PosAt c d o i vb) :
    ∀ e ∈ leavesFrom d o, e ∈ leavesFrom c 0 := by
  induction h with
  | refl => exact fun e he => he
  | compL _ ih => exact fun e he => ih e (by simp [leavesFrom, he])
  | compR _ ih => exact fun e he => ih e (by simp [leavesFrom, he])
  | tens_l _ ih => exact fun e he => ih e (by simp [leavesFrom, he])
  | tens_r _ ih => exact fun e he => ih e (by simp [leavesFrom, he])

theorem compPairs_posAt {c d : CExpr S} {o i vb : ℕ} (h : PosAt c d o i vb) :
    ∀ (j : ℕ) (p : List (ℕ × ℕ) × List (ℕ × ℕ)), (compPairs ws d o)[j]? = some p →
      (compPairs ws c 0)[i + j]? = some p := by
  induction h with
  | refl => exact fun j p hp => by simpa using hp
  | @compL f g o i vb _ ih =>
      intro j p hp
      have := ih (j + 1) p (by
        simp only [compPairs, List.getElem?_cons_succ]
        rw [List.getElem?_append_left (by
          have := (List.getElem?_eq_some_iff.mp hp).1; exact this)]
        exact hp)
      rwa [show i + (j + 1) = i + 1 + j by omega] at this
  | @compR f g o i vb _ ih =>
      intro j p hp
      have hl := length_compPairs ws f o
      have := ih (j + nComp f + 1) p (by
        simp only [compPairs, List.getElem?_cons_succ]
        rw [List.getElem?_append_right (by omega), show j + nComp f - (compPairs ws f o).length = j by omega]
        exact hp)
      rwa [show i + (j + nComp f + 1) = i + 1 + nComp f + j by omega] at this
  | @tens_l f g o i vb _ ih =>
      intro j p hp
      exact ih j p (by
        simp only [compPairs]
        rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp hp).1]
        exact hp)
  | @tens_r f g o i vb _ ih =>
      intro j p hp
      have hl := length_compPairs ws f o
      have := ih (j + nComp f) p (by
        simp only [compPairs]
        rw [List.getElem?_append_right (by omega), show j + nComp f - (compPairs ws f o).length = j by omega]
        exact hp)
      rwa [show i + (j + nComp f) = i + nComp f + j by omega] at this

theorem varLetters_posAt {c d : CExpr S} {o i vb : ℕ} (h : PosAt c d o i vb) :
    ∀ e ∈ varLetters d vb o, e ∈ varLetters c 0 0 := by
  induction h with
  | refl => exact fun e he => he
  | compL _ ih => exact fun e he => ih e (by simp [varLetters, he])
  | compR _ ih => exact fun e he => ih e (by simp [varLetters, he])
  | tens_l _ ih => exact fun e he => ih e (by simp [varLetters, he])
  | tens_r _ ih => exact fun e he => ih e (by simp [varLetters, he])

/-- **A band of a subterm is listed among the band neighbours of its letter at the source of the second arm.** -/
theorem bandNbrs_posAt {c d : CExpr S} {o i vb : ℕ} (h : PosAt c d o i vb) {j k : ℕ}
    {p : List (ℕ × ℕ) × List (ℕ × ℕ)} (hp : (compPairs ws d o)[j]? = some p) {x y : ℕ × ℕ}
    (hy : p.1[k]? = some y) (hx : p.2[k]? = some x) :
    (y, i + j, k, false) ∈ bandNbrs ws c 0 0 x := by
  have := (bandNbrs_complete ws c 0 0 (i + j) p.1 p.2 (compPairs_posAt h j p hp) k y x hy hx).2
  simpa using this

end Pos

/-! ## The source place of a letter -/

section Unique

open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation} {R₀ : RecordDatum L} (ws : WordProgram)

theorem fst_mem_runSrc_range {d : CExpr R₀.signature} {o : ℕ} {x : ℕ × ℕ} (h : x ∈ (runSrc ws d o).map Prod.fst) :
    o ≤ x.1 ∧ x.1 < o + leafCount d := by
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp h
  exact runSrc_range ws d o p hp

/-- **A letter at the source of a subterm is at the source of none of its composites.** -/
theorem not_mem_src_compPairs : ∀ (d : CExpr R₀.signature) (o : ℕ) {x : ℕ × ℕ},
    x ∈ (runSrc ws d o).map Prod.fst → ∀ p ∈ compPairs ws d o, x ∉ p.2
  | .comp f g, o, x, hx, p, hp, hxp => by
      simp only [runSrc] at hx
      have hxf := fst_mem_runSrc_range ws hx
      simp only [compPairs, List.mem_cons, List.mem_append] at hp
      rcases hp with rfl | hp | hp
      · have := fst_mem_runSrc_range ws hxp; omega
      · exact not_mem_src_compPairs f o hx p hp hxp
      · have := compPairs_range (ws := ws) g _ p hp x (List.mem_append_right _ hxp); omega
  | .tensor f g, o, x, hx, p, hp, hxp => by
      simp only [runSrc, List.map_append, List.mem_append] at hx
      simp only [compPairs, List.mem_append] at hp
      rcases hx with hx | hx <;> rcases hp with hp | hp
      · exact not_mem_src_compPairs f o hx p hp hxp
      · have h1 := fst_mem_runSrc_range ws hx
        have := compPairs_range (ws := ws) g _ p hp x (List.mem_append_right _ hxp); omega
      · have h1 := fst_mem_runSrc_range ws hx
        have := compPairs_range (ws := ws) f _ p hp x (List.mem_append_right _ hxp); omega
      · exact not_mem_src_compPairs g _ hx p hp hxp
  | .occ _, _, _, _, p, hp, _ | .read _, _, _, _, p, hp, _ | .select _, _, _, _, p, hp, _
  | .table _ _ _, _, _, _, p, hp, _ | .identity _, _, _, _, p, hp, _ | .cup _, _, _, _, p, hp, _
  | .cap _, _, _, _, p, hp, _ => by simp [compPairs] at hp

theorem lettersAt_nodup (o m : ℕ) (b : Bool) : ((lettersAt o m b).map Prod.fst).Nodup := by
  unfold lettersAt
  rw [List.map_map]
  refine List.Nodup.map (fun a b h => by simpa using h) List.nodup_range

/-- **A letter off the caps lies at most once in the source of a subterm.** -/
theorem src_place_unique : ∀ (d : CExpr R₀.signature) (o : ℕ) {x : ℕ × ℕ},
    (∀ e ∈ leavesFrom d o, e.1 = x.1 → ∀ w, e.2 ≠ .cap w) → ∀ {k k' : ℕ},
      ((runSrc ws d o).map Prod.fst)[k]? = some x → ((runSrc ws d o).map Prod.fst)[k']? = some x → k = k'
  | .comp f g, o, x, hc, k, k', h1, h2 => by
      simp only [runSrc] at h1 h2
      exact src_place_unique f o (fun e he => hc e (by simp [leavesFrom, he])) h1 h2
  | .tensor f g, o, x, hc, k, k', h1, h2 => by
      simp only [runSrc, List.map_append] at h1 h2
      have hcf : ∀ e ∈ leavesFrom f o, e.1 = x.1 → ∀ w, e.2 ≠ .cap w := fun e he => hc e (by simp [leavesFrom, he])
      have hcg : ∀ e ∈ leavesFrom g (o + leafCount f), e.1 = x.1 → ∀ w, e.2 ≠ .cap w :=
        fun e he => hc e (by simp [leavesFrom, he])
      rcases Nat.lt_or_ge k ((runSrc ws f o).map Prod.fst).length with hk | hk <;>
        rcases Nat.lt_or_ge k' ((runSrc ws f o).map Prod.fst).length with hk' | hk'
      · rw [List.getElem?_append_left hk] at h1
        rw [List.getElem?_append_left hk'] at h2
        exact src_place_unique f o hcf h1 h2
      · rw [List.getElem?_append_left hk] at h1
        rw [List.getElem?_append_right hk'] at h2
        have a1 := fst_mem_runSrc_range ws (List.mem_of_getElem? h1)
        have a2 := fst_mem_runSrc_range ws (List.mem_of_getElem? h2)
        omega
      · rw [List.getElem?_append_right hk] at h1
        rw [List.getElem?_append_left hk'] at h2
        have a1 := fst_mem_runSrc_range ws (List.mem_of_getElem? h1)
        have a2 := fst_mem_runSrc_range ws (List.mem_of_getElem? h2)
        omega
      · rw [List.getElem?_append_right hk] at h1
        rw [List.getElem?_append_right hk'] at h2
        have := src_place_unique g _ hcg h1 h2
        omega
  | .cap w, o, x, hc, k, k', h1, h2 => by
      exact absurd rfl (hc (o, .cap w) (by simp [leavesFrom]) (by
        have := fst_mem_runSrc_range ws (List.mem_of_getElem? h1); simp [leafCount] at this; omega) w)
  | .occ _, o, x, _, k, k', h1, h2 | .read _, o, x, _, k, k', h1, h2 | .select _, o, x, _, k, k', h1, h2
  | .table _ _ _, o, x, _, k, k', h1, h2 | .identity _, o, x, _, k, k', h1, h2 => by
      simp only [runSrc] at h1 h2
      obtain ⟨hk, e1⟩ := List.getElem?_eq_some_iff.mp h1
      obtain ⟨hk', e2⟩ := List.getElem?_eq_some_iff.mp h2
      exact (List.Nodup.getElem_inj_iff (lettersAt_nodup _ _ _)).mp (e1.trans e2.symm)
  | .cup _, _, _, _, _, _, h1, _ => by simp [runSrc] at h1

/-- **A letter off the caps lies in the source of at most one composite, at one place.** -/
theorem srcPlace_unique : ∀ (d : CExpr R₀.signature) (o : ℕ) {x : ℕ × ℕ},
    (∀ e ∈ leavesFrom d o, e.1 = x.1 → ∀ w, e.2 ≠ .cap w) →
    ∀ {i i' k k' : ℕ} {p p' : List (ℕ × ℕ) × List (ℕ × ℕ)},
      (compPairs ws d o)[i]? = some p → (compPairs ws d o)[i']? = some p' → p.2[k]? = some x → p'.2[k']? = some x →
        i = i' ∧ k = k'
  | .comp f g, o, x, hc, i, i', k, k', p, p', h1, h2, h3, h4 => by
      have hcf : ∀ e ∈ leavesFrom f o, e.1 = x.1 → ∀ w, e.2 ≠ .cap w := fun e he => hc e (by simp [leavesFrom, he])
      have hcg : ∀ e ∈ leavesFrom g (o + leafCount f), e.1 = x.1 → ∀ w, e.2 ≠ .cap w :=
        fun e he => hc e (by simp [leavesFrom, he])
      have hl := length_compPairs ws f o
      -- where an occurrence lies
      have where_ : ∀ {j : ℕ} {q : List (ℕ × ℕ) × List (ℕ × ℕ)} {m : ℕ}, (compPairs ws (.comp f g) o)[j]? = some q →
          q.2[m]? = some x →
          (j = 0 ∧ ((runSrc ws g (o + leafCount f)).map Prod.fst)[m]? = some x) ∨
          (∃ j', j = j' + 1 ∧ (compPairs ws f o)[j']? = some q) ∨
          (∃ j', j = j' + 1 + nComp f ∧ (compPairs ws g (o + leafCount f))[j']? = some q) := by
        intro j q m hj hm
        rcases j with _ | j
        · simp only [compPairs, List.getElem?_cons_zero, Option.some.injEq] at hj
          subst hj
          exact Or.inl ⟨rfl, hm⟩
        · simp only [compPairs, List.getElem?_cons_succ] at hj
          rcases Nat.lt_or_ge j (compPairs ws f o).length with hjl | hjl
          · rw [List.getElem?_append_left hjl] at hj
            exact Or.inr (Or.inl ⟨j, rfl, hj⟩)
          · rw [List.getElem?_append_right hjl] at hj
            exact Or.inr (Or.inr ⟨j - (compPairs ws f o).length, by omega, hj⟩)
      have rf : ∀ {j : ℕ} {q : List (ℕ × ℕ) × List (ℕ × ℕ)} {m : ℕ}, (compPairs ws f o)[j]? = some q →
          q.2[m]? = some x → o ≤ x.1 ∧ x.1 < o + leafCount f := fun hj hm =>
        compPairs_range (ws := ws) f o _ (List.mem_of_getElem? hj) x (List.mem_append_right _ (List.mem_of_getElem? hm))
      have rg : ∀ {j : ℕ} {q : List (ℕ × ℕ) × List (ℕ × ℕ)} {m : ℕ}, (compPairs ws g (o + leafCount f))[j]? = some q →
          q.2[m]? = some x → o + leafCount f ≤ x.1 :=
        fun hj hm => (compPairs_range (ws := ws) g _ _ (List.mem_of_getElem? hj) x
          (List.mem_append_right _ (List.mem_of_getElem? hm))).1
      rcases where_ h1 h3 with ⟨rfl, a⟩ | ⟨j, rfl, a⟩ | ⟨j, rfl, a⟩ <;>
        rcases where_ h2 h4 with ⟨rfl, b⟩ | ⟨j', rfl, b⟩ | ⟨j', rfl, b⟩
      · exact ⟨rfl, src_place_unique ws g _ hcg a b⟩
      · have := fst_mem_runSrc_range ws (List.mem_of_getElem? a); have := rf b h4; omega
      · exact absurd h4 fun h => not_mem_src_compPairs ws g _ (List.mem_of_getElem? a) _ (List.mem_of_getElem? b)
          (List.mem_of_getElem? h)
      · have := fst_mem_runSrc_range ws (List.mem_of_getElem? b); have := rf a h3; omega
      · obtain ⟨e1, e2⟩ := srcPlace_unique f o hcf a b h3 h4; exact ⟨by omega, e2⟩
      · have := rf a h3; have := rg b h4; omega
      · exact absurd h3 fun h => not_mem_src_compPairs ws g _ (List.mem_of_getElem? b) _ (List.mem_of_getElem? a)
          (List.mem_of_getElem? h)
      · have := rf b h4; have := rg a h3; omega
      · obtain ⟨e1, e2⟩ := srcPlace_unique g _ hcg a b h3 h4; exact ⟨by omega, e2⟩
  | .tensor f g, o, x, hc, i, i', k, k', p, p', h1, h2, h3, h4 => by
      have hcf : ∀ e ∈ leavesFrom f o, e.1 = x.1 → ∀ w, e.2 ≠ .cap w := fun e he => hc e (by simp [leavesFrom, he])
      have hcg : ∀ e ∈ leavesFrom g (o + leafCount f), e.1 = x.1 → ∀ w, e.2 ≠ .cap w :=
        fun e he => hc e (by simp [leavesFrom, he])
      have hl := length_compPairs ws f o
      simp only [compPairs] at h1 h2
      have rf : ∀ {j : ℕ} {q : List (ℕ × ℕ) × List (ℕ × ℕ)} {m : ℕ}, (compPairs ws f o)[j]? = some q →
          q.2[m]? = some x → x.1 < o + leafCount f := fun hj hm =>
        (compPairs_range (ws := ws) f o _ (List.mem_of_getElem? hj) x (List.mem_append_right _ (List.mem_of_getElem? hm))).2
      have rg : ∀ {j : ℕ} {q : List (ℕ × ℕ) × List (ℕ × ℕ)} {m : ℕ}, (compPairs ws g (o + leafCount f))[j]? = some q →
          q.2[m]? = some x → o + leafCount f ≤ x.1 :=
        fun hj hm => (compPairs_range (ws := ws) g _ _ (List.mem_of_getElem? hj) x
          (List.mem_append_right _ (List.mem_of_getElem? hm))).1
      rcases Nat.lt_or_ge i (compPairs ws f o).length with hi | hi <;>
        rcases Nat.lt_or_ge i' (compPairs ws f o).length with hi' | hi'
      · rw [List.getElem?_append_left hi] at h1
        rw [List.getElem?_append_left hi'] at h2
        exact srcPlace_unique f o hcf h1 h2 h3 h4
      · rw [List.getElem?_append_left hi] at h1
        rw [List.getElem?_append_right hi'] at h2
        have := rf h1 h3; have := rg h2 h4; omega
      · rw [List.getElem?_append_right hi] at h1
        rw [List.getElem?_append_left hi'] at h2
        have := rf h2 h4; have := rg h1 h3; omega
      · rw [List.getElem?_append_right hi] at h1
        rw [List.getElem?_append_right hi'] at h2
        obtain ⟨e1, e2⟩ := srcPlace_unique g _ hcg h1 h2 h3 h4
        exact ⟨by omega, e2⟩
  | .occ _, _, _, _, _, _, _, _, _, _, h1, _, _, _ | .read _, _, _, _, _, _, _, _, _, _, h1, _, _, _
  | .select _, _, _, _, _, _, _, _, _, _, h1, _, _, _ | .table _ _ _, _, _, _, _, _, _, _, _, _, h1, _, _, _
  | .identity _, _, _, _, _, _, _, _, _, _, h1, _, _, _ | .cup _, _, _, _, _, _, _, _, _, _, h1, _, _, _
  | .cap _, _, _, _, _, _, _, _, _, _, h1, _, _, _ => by simp [compPairs] at h1

end Unique

/-! ## The variables of the letters of the readers -/

section Vars

variable {n : ℕ} {S : CouponSignature n}

theorem varLetters_range : ∀ (c : CExpr S) (vb o : ℕ) {x : ℕ × ℕ} {v : ℕ}, (x, v) ∈ varLetters c vb o →
    o ≤ x.1 ∧ x.1 < o + leafCount c
  | .comp f g, vb, o, x, v, h => by
      simp only [varLetters, List.mem_append] at h
      rcases h with h | h
      · have := varLetters_range f _ _ h; simp only [leafCount]; omega
      · have := varLetters_range g _ _ h; simp only [leafCount]; omega
  | .tensor f g, vb, o, x, v, h => by
      simp only [varLetters, List.mem_append] at h
      rcases h with h | h
      · have := varLetters_range f _ _ h; simp only [leafCount]; omega
      · have := varLetters_range g _ _ h; simp only [leafCount]; omega
  | .read _, vb, o, x, v, h => by
      simp only [varLetters, List.mem_singleton, Prod.mk.injEq] at h
      obtain ⟨rfl, -⟩ := h
      simp [leafCount]
  | .select ls, vb, o, x, v, h => by
      simp only [varLetters, List.mem_map, List.mem_range, Prod.mk.injEq] at h
      obtain ⟨j, -, rfl, -⟩ := h
      simp [leafCount]
  | .occ _, _, _, _, _, h | .table _ _ _, _, _, _, _, h | .identity _, _, _, _, _, h | .cup _, _, _, _, _, h
  | .cap _, _, _, _, _, h => by simp [varLetters] at h

/-- **A letter of a reader carries one variable.** -/
theorem varLetters_unique : ∀ (c : CExpr S) (vb o : ℕ) {x : ℕ × ℕ} {v v' : ℕ}, (x, v) ∈ varLetters c vb o →
    (x, v') ∈ varLetters c vb o → v = v'
  | .comp f g, vb, o, x, v, v', h, h' | .tensor f g, vb, o, x, v, v', h, h' => by
      simp only [varLetters, List.mem_append] at h h'
      rcases h with h | h <;> rcases h' with h' | h'
      · exact varLetters_unique f _ _ h h'
      · have := varLetters_range f _ _ h; have := varLetters_range g _ _ h'; omega
      · have := varLetters_range g _ _ h; have := varLetters_range f _ _ h'; omega
      · exact varLetters_unique g _ _ h h'
  | .read _, vb, o, x, v, v', h, h' => by
      simp only [varLetters, List.mem_singleton, Prod.mk.injEq] at h h'
      rw [h.2, h'.2]
  | .select ls, vb, o, x, v, v', h, h' => by
      simp only [varLetters, List.mem_map, List.mem_range, Prod.mk.injEq] at h h'
      obtain ⟨j, -, rfl, rfl⟩ := h
      obtain ⟨j', -, hx, rfl⟩ := h'
      simp only [Prod.mk.injEq] at hx
      omega
  | .occ _, _, _, _, _, _, h, _ | .table _ _ _, _, _, _, _, _, h, _ | .identity _, _, _, _, _, _, h, _
  | .cup _, _, _, _, _, _, h, _ | .cap _, _, _, _, _, _, h, _ => by simp [varLetters] at h

end Vars

/-! ## Positions inside positions, and the leaves inside the island cores -/

section Trans

variable {n : ℕ} {S : CouponSignature n}

theorem PosAt.trans {c d : CExpr S} {o i vb : ℕ} (hd : PosAt c d o i vb) {e : CExpr S} {o' i' vb' : ℕ}
    (he : PosAt d e o' i' vb') : PosAt c e (o + o') (i + i') (vb + vb') := by
  induction he with
  | refl => simpa using hd
  | @compL f g o₁ i₁ vb₁ _ ih => rw [show i + (i₁ + 1) = i + i₁ + 1 by omega]; exact .compL ih
  | @compR f g o₁ i₁ vb₁ _ ih =>
      rw [show o + (o₁ + leafCount f) = o + o₁ + leafCount f by omega,
        show i + (i₁ + 1 + nComp f) = i + i₁ + 1 + nComp f by omega,
        show vb + (vb₁ + nVars f) = vb + vb₁ + nVars f by omega]
      exact .compR ih
  | tens_l _ ih => exact .tens_l ih
  | @tens_r f g o₁ i₁ vb₁ _ ih =>
      rw [show o + (o₁ + leafCount f) = o + o₁ + leafCount f by omega,
        show i + (i₁ + nComp f) = i + i₁ + nComp f by omega,
        show vb + (vb₁ + nVars f) = vb + vb₁ + nVars f by omega]
      exact .tens_r ih

/-- **A leaf off the outer leaves lies in an island core at a position**: when the leaves outside the island cores
have the property `Lf`, a leaf without it is a leaf of an island core with the property `Core`, at a position. -/
theorem leaf_in_core {island : CExpr S → Bool} {Lf Core : CExpr S → Prop} :
    ∀ (c : CExpr S), LeavesOut island Lf Core c → ∀ (o : ℕ) {e : ℕ × CExpr S}, e ∈ leavesFrom c o → ¬ Lf e.2 →
      ∃ J o' i' vb', PosAt c J o' i' vb' ∧ island J = true ∧ Core J ∧ e ∈ leavesFrom J (o + o')
  | .comp f g, h, o, e, he, hn => by
      rcases h with ⟨hi, hc⟩ | ⟨hf, hg⟩
      · exact ⟨_, 0, 0, 0, .refl, hi, hc, by simpa using he⟩
      · simp only [leavesFrom, List.mem_append] at he
        rcases he with he | he
        · obtain ⟨J, o', i', vb', hp, hi, hc, hJ⟩ := leaf_in_core f hf o he hn
          refine ⟨J, 0 + o', 1 + i', 0 + vb', PosAt.trans (.compL .refl) hp, hi, hc, by simpa using hJ⟩
        · obtain ⟨J, o', i', vb', hp, hi, hc, hJ⟩ := leaf_in_core g hg _ he hn
          refine ⟨J, leafCount f + o', 1 + nComp f + i', nVars f + vb',
            by simpa using PosAt.trans (.compR .refl) hp, hi, hc, ?_⟩
          rwa [show o + (leafCount f + o') = o + leafCount f + o' by omega]
  | .tensor f g, h, o, e, he, hn => by
      obtain ⟨hf, hg⟩ := h
      simp only [leavesFrom, List.mem_append] at he
      rcases he with he | he
      · obtain ⟨J, o', i', vb', hp, hi, hc, hJ⟩ := leaf_in_core f hf o he hn
        exact ⟨J, 0 + o', 0 + i', 0 + vb', PosAt.trans (.tens_l .refl) hp, hi, hc, by simpa using hJ⟩
      · obtain ⟨J, o', i', vb', hp, hi, hc, hJ⟩ := leaf_in_core g hg _ he hn
        refine ⟨J, leafCount f + o', nComp f + i', nVars f + vb', by simpa using PosAt.trans (.tens_r .refl) hp, hi, hc,
          ?_⟩
        rwa [show o + (leafCount f + o') = o + leafCount f + o' by omega]
  | .occ _, h, o, e, he, hn | .read _, h, o, e, he, hn | .select _, h, o, e, he, hn | .table _ _ _, h, o, e, he, hn
  | .identity _, h, o, e, he, hn | .cup _, h, o, e, he, hn | .cap _, h, o, e, he, hn => by
      simp only [leavesFrom, List.mem_singleton] at he
      subst he
      exact absurd h hn

end Trans

end SymPlGH.Paper.Section14Record
