module

public import SymPlGH.Paper.Section14RecordPlusRunsEntranceNodes

/-!
# The runs of a rotated content

The cup of a string of ports (`PlusCatalogue.cupPorts`) and its cap (`PlusCatalogue.capPorts`) join the letter at
the position `k` of their target (of their source) to the letter at the mirror position `2L - 1 - k`, `L` the number
of letters of the string. Each of their letters has a class (`cupCls`, `capCls`): joined letters have the same class,
the letters at mirror positions have the class `min k (2L - 1 - k)`, and every letter lies on the run of the position
of its class.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram)

/-! ## Letters at positions -/

theorem lettersAt_getElem? (o m : ℕ) (b : Bool) (k : ℕ) :
    (lettersAt o m b)[k]? = if k < m then some ((o, k), b) else none := by
  unfold lettersAt
  split_ifs with h
  · simp [h]
  · simp [h]

theorem lettersAt_rev_getElem? (o m : ℕ) (b : Bool) (k : ℕ) :
    (lettersAt o m b).reverse[k]? = if k < m then some ((o, m - 1 - k), b) else none := by
  have hl : (lettersAt o m b).length = m := by simp [lettersAt]
  split_ifs with h
  · rw [List.getElem?_eq_getElem (by rw [List.length_reverse, hl]; exact h), List.getElem_reverse]
    simp only [lettersAt, List.getElem_map, List.getElem_range, List.length_map, List.length_range]
  · exact List.getElem?_eq_none (by rw [List.length_reverse, hl]; omega)

theorem ite_t {α : Type} {c : Prop} [Decidable c] (h : c) (a b : α) : (if c then a else b) = a := by simp [h]

theorem ite_f {α : Type} {c : Prop} [Decidable c] (h : ¬ c) (a b : α) : (if c then a else b) = b := by simp [h]

/-- The letters `(o, i)` for `i < m`. -/
def lts (o m : ℕ) : List (ℕ × ℕ) := (List.range m).map fun i => (o, i)

theorem lettersAt_fst_lts (o m : ℕ) (b : Bool) : (lettersAt o m b).map Prod.fst = lts o m := by
  simp [lettersAt, lts, List.map_map, Function.comp_def]

theorem length_lts (o m : ℕ) : (lts o m).length = m := by simp [lts]

theorem lts_rev_getElem? (o m k : ℕ) : (lts o m).reverse[k]? = if k < m then some (o, m - 1 - k) else none := by
  split_ifs with h
  · rw [List.getElem?_eq_getElem (by rw [List.length_reverse, length_lts]; exact h), List.getElem_reverse]
    simp [lts]
  · exact List.getElem?_eq_none (by rw [List.length_reverse, length_lts]; omega)

theorem lts_getElem? (o m k : ℕ) : (lts o m)[k]? = if k < m then some (o, k) else none := by
  unfold lts
  split_ifs with h
  · simp [h]
  · simp [h]

/-! ## The cup of a string of ports -/

/-- The number of letters of a port. -/
def PlusCatalogue.plen (p : ℕ × Bool) : ℕ := (portWordAt (Cat.plusProgram ws) p).length

/-- The number of letters of a string of ports. -/
def PlusCatalogue.pLen (ps : List (ℕ × Bool)) : ℕ := (ps.map (Cat.plen ws)).sum

theorem plen_dual (p : ℕ × Bool) : Cat.plen ws (p.1, !p.2) = Cat.plen ws p := by
  unfold PlusCatalogue.plen portWordAt
  cases p.2 <;> simp [length_dualWord]

theorem pLen_cons (p : ℕ × Bool) (ps : List (ℕ × Bool)) : Cat.pLen ws (p :: ps) = Cat.plen ws p + Cat.pLen ws ps := by
  simp [PlusCatalogue.pLen]

theorem runSrc_cupPorts : ∀ (ps : List (ℕ × Bool)) (o : ℕ), runSrc (Cat.plusProgram ws) (Cat.cupPorts ws ps) o = []
  | [], o => by simp [PlusCatalogue.cupPorts, runSrc, lettersAt, portWordAt, Cat.word_emptyAddr ws]
  | [_], _ => rfl
  | _ :: _ :: _, _ => rfl

theorem tgtL_cupPorts_one (p : ℕ × Bool) (o : ℕ) :
    tgtL (Cat.plusProgram ws) (Cat.cupPorts ws [p]) o = lts o (Cat.plen ws p) ++ (lts o (Cat.plen ws p)).reverse := by
  simp only [PlusCatalogue.cupPorts, tgtL, runTgt, List.map_append, List.map_reverse, lettersAt_fst_lts]; rfl

theorem tgtL_cupPorts_cons (p q : ℕ × Bool) (ps : List (ℕ × Bool)) (o : ℕ) :
    tgtL (Cat.plusProgram ws) (Cat.cupPorts ws (p :: q :: ps)) o = lts (o + 1) (Cat.plen ws p) ++
      (tgtL (Cat.plusProgram ws) (Cat.cupPorts ws (q :: ps)) (o + 2) ++
        lts (o + 2 + leafCount (Cat.cupPorts ws (q :: ps))) (Cat.plen ws p)) := by
  simp only [PlusCatalogue.cupPorts, tgtL, runTgt, List.map_append, lettersAt_fst_lts, leafCount]
  rw [show (portWordAt (Cat.plusProgram ws) (p.1, !p.2)).length = Cat.plen ws p from plen_dual Cat ws p]
  rfl

theorem length_tgtL_cupPorts : ∀ (ps : List (ℕ × Bool)) (o : ℕ),
    (tgtL (Cat.plusProgram ws) (Cat.cupPorts ws ps) o).length = 2 * Cat.pLen ws ps
  | [], o => by simp [PlusCatalogue.cupPorts, PlusCatalogue.pLen, tgtL, runTgt, lettersAt, portWordAt,
      Cat.word_emptyAddr ws]
  | [p], o => by rw [tgtL_cupPorts_one]; simp [length_lts, PlusCatalogue.pLen]; omega
  | p :: q :: ps, o => by
      rw [tgtL_cupPorts_cons, List.length_append, List.length_append, length_lts, length_lts,
        length_tgtL_cupPorts (q :: ps), pLen_cons Cat ws p (q :: ps)]
      omega

/-- **The class of a letter of the cup of a string of ports**: the position of its run in the first half of the
target. -/
def PlusCatalogue.cupCls : List (ℕ × Bool) → ℕ → ℕ × ℕ → ℕ
  | [], _, _ => 0
  | [_], _, u => u.2
  | p :: q :: ps, o, u =>
      if u.1 ≤ o + 1 then u.2
      else if u.1 < o + 2 + leafCount (Cat.cupPorts ws (q :: ps)) then Cat.plen ws p + PlusCatalogue.cupCls (q :: ps) (o + 2) u
      else Cat.plen ws p - 1 - u.2

theorem tgtL_cupPorts_range (ps : List (ℕ × Bool)) (o : ℕ) {u : ℕ × ℕ}
    (hu : u ∈ tgtL (Cat.plusProgram ws) (Cat.cupPorts ws ps) o) :
    o ≤ u.1 ∧ u.1 < o + leafCount (Cat.cupPorts ws ps) := by
  simp only [tgtL, List.mem_map] at hu
  obtain ⟨x, hx, rfl⟩ := hu
  exact letterAt_range (runTgt_letter _ _ x hx)

/-- **The letters at mirror positions of the target of a cup have the class of the first.** -/
theorem cupCls_tgt : ∀ (ps : List (ℕ × Bool)) (o k : ℕ) (u : ℕ × ℕ),
    (tgtL (Cat.plusProgram ws) (Cat.cupPorts ws ps) o)[k]? = some u →
      Cat.cupCls ws ps o u = min k (2 * Cat.pLen ws ps - 1 - k)
  | [], o, k, u, h => by
      have := List.getElem?_eq_some_iff.mp h
      obtain ⟨hk, -⟩ := this
      rw [length_tgtL_cupPorts] at hk; simp [PlusCatalogue.pLen] at hk
  | [p], o, k, u, h => by
      rw [tgtL_cupPorts_one] at h
      simp only [PlusCatalogue.cupCls, PlusCatalogue.pLen, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil, add_zero]
      by_cases hk : k < Cat.plen ws p
      · rw [List.getElem?_append_left (by rw [length_lts]; exact hk), lts_getElem?] at h
        simp only [hk, ↓reduceIte, Option.some.injEq] at h
        subst h; dsimp only; omega
      · rw [List.getElem?_append_right (by rw [length_lts]; omega), lts_rev_getElem?, length_lts] at h
        split_ifs at h with h2
        simp only [Option.some.injEq] at h; subst h; dsimp only; omega
  | p :: q :: ps, o, k, u, h => by
      rw [tgtL_cupPorts_cons] at h
      have hT := length_tgtL_cupPorts Cat ws (q :: ps) (o + 2)
      have hpl := pLen_cons Cat ws p (q :: ps)
      have hlc := one_le_leafCount (S := P.R.signature) (Cat.cupPorts ws (q :: ps))
      rw [hpl]
      simp only [PlusCatalogue.cupCls]
      by_cases hk : k < Cat.plen ws p
      · rw [List.getElem?_append_left (by rw [length_lts]; exact hk), lts_getElem?] at h
        simp only [hk, ↓reduceIte, Option.some.injEq] at h
        subst h; simp only [le_refl, ↓reduceIte]; omega
      rw [List.getElem?_append_right (by rw [length_lts]; omega), length_lts] at h
      by_cases hk2 : k - Cat.plen ws p < 2 * Cat.pLen ws (q :: ps)
      · rw [List.getElem?_append_left (by rw [hT]; exact hk2)] at h
        have hr := tgtL_cupPorts_range Cat ws (q :: ps) (o + 2) (List.mem_of_getElem? h)
        have ih := cupCls_tgt (q :: ps) (o + 2) _ u h
        rw [ite_f (by omega), ite_t (by omega), ih]
        omega
      · rw [List.getElem?_append_right (by rw [hT]; omega), hT, lts_getElem?] at h
        split_ifs at h with h3
        simp only [Option.some.injEq] at h; subst h
        dsimp only
        rw [ite_f (by omega), ite_f (by omega)]
        omega

theorem runTgt_getElem?_fst {c : CExpr P.R.signature} {o k : ℕ} {u : ℕ × ℕ} {a : Bool}
    (h : (runTgt (Cat.plusProgram ws) c o)[k]? = some (u, a)) : (tgtL (Cat.plusProgram ws) c o)[k]? = some u := by
  simp [tgtL, h]

theorem runSrc_getElem?_fst {c : CExpr P.R.signature} {o k : ℕ} {u : ℕ × ℕ} {a : Bool}
    (h : (runSrc (Cat.plusProgram ws) c o)[k]? = some (u, a)) :
    (srcLs (Cat.plusProgram ws) c o)[k]? = some u := by
  simp [srcLs, h]

/-- **Joined letters of a cup have the same class.** -/
theorem cupCls_join : ∀ (ps : List (ℕ × Bool)) (o : ℕ) (u v : ℕ × ℕ),
    JoinsAt (Cat.plusProgram ws) (Cat.cupPorts ws ps) o u v → Cat.cupCls ws ps o u = Cat.cupCls ws ps o v
  | [], _, _, _, ⟨_, h⟩ => h.elim
  | [_], _, _, _, ⟨_, h⟩ => h.elim
  | p :: q :: ps, o, u, v, ⟨φ, h⟩ => by
      have hlc := one_le_leafCount (S := P.R.signature) (Cat.cupPorts ws (q :: ps))
      simp only [PlusCatalogue.cupPorts, RunJoins, leafCount] at h
      simp only [PlusCatalogue.cupCls]
      rcases h with h | h | ⟨k, a, b, hu, hv, -⟩
      · exact h.elim
      · rcases h with h | h | h
        · exact h.elim
        · have hr := joinsAt_range _ _ ⟨φ, h⟩
          have ih := cupCls_join (q :: ps) (o + 1 + 1) u v ⟨φ, h⟩
          rw [ite_f (by omega), ite_t (by omega), ite_f (by omega), ite_t (by omega), ih]
        · exact h.elim
      · have hu' := runTgt_getElem?_fst Cat ws hu
        have hv' := runSrc_getElem?_fst Cat ws hv
        simp only [tgtL, runTgt, List.map_append, List.map_reverse, lettersAt_fst_lts] at hu'
        simp only [srcLs, runSrc, List.map_append, lettersAt_fst_lts, runSrc_cupPorts,
          List.nil_append] at hv'
        rw [show (portWordAt (Cat.plusProgram ws) (p.1, !p.2)).length = Cat.plen ws p from plen_dual Cat ws p] at hv'
        change (lts o (Cat.plen ws p) ++ (lts o (Cat.plen ws p)).reverse)[k]? = some u at hu'
        change (lts (o + 1) (Cat.plen ws p) ++ lts (o + 1 + 1 + leafCount (Cat.cupPorts ws (q :: ps)))
          (Cat.plen ws p))[k]? = some v at hv'
        by_cases hk : k < Cat.plen ws p
        · rw [List.getElem?_append_left (by rw [length_lts]; exact hk), lts_getElem?, ite_t hk] at hu' hv'
          simp only [Option.some.injEq] at hu' hv'
          subst hu' hv'
          simp
        · rw [List.getElem?_append_right (by rw [length_lts]; omega), length_lts, lts_rev_getElem?] at hu'
          rw [List.getElem?_append_right (by rw [length_lts]; omega), length_lts, lts_getElem?] at hv'
          split_ifs at hu' hv' with h1
          simp only [Option.some.injEq] at hu' hv'
          subst hu' hv'
          dsimp only
          rw [ite_t (by omega), ite_f (by omega), ite_f (by omega)]

theorem letterAt_cup {w : ℕ × Bool} {o : ℕ} {y : ℕ × ℕ}
    (h : LetterAt (Cat.plusProgram ws) (CExpr.cup (S := P.R.signature) w) o y) :
    y ∈ lts o (portWordAt (Cat.plusProgram ws) w).length := by
  obtain ⟨e, he, -, hy⟩ := h
  simp only [leavesFrom, List.mem_singleton] at he
  subst he
  simp only [runSrc, List.map_nil, List.not_mem_nil, runTgt, List.map_append, List.map_reverse,
    lettersAt_fst_lts, List.mem_append, List.mem_reverse, or_self, false_or] at hy
  exact hy

theorem letterAt_identity {w : ℕ × Bool} {o : ℕ} {y : ℕ × ℕ}
    (h : LetterAt (Cat.plusProgram ws) (CExpr.identity (S := P.R.signature) w) o y) :
    y ∈ lts o (portWordAt (Cat.plusProgram ws) w).length := by
  obtain ⟨e, he, -, hy⟩ := h
  simp only [leavesFrom, List.mem_singleton] at he
  subst he
  simp only [runSrc, runTgt, lettersAt_fst_lts, or_self] at hy
  exact hy

theorem mem_lts {o m : ℕ} {y : ℕ × ℕ} (h : y ∈ lts o m) : y.1 = o ∧ y.2 < m := by
  simp only [lts, List.mem_map, List.mem_range] at h
  obtain ⟨i, hi, rfl⟩ := h
  exact ⟨rfl, hi⟩

theorem linkedAt_zipL' {f g : CExpr P.R.signature} {o k : ℕ} {x y : ℕ × ℕ}
    (hx : (tgtL (Cat.plusProgram ws) f o)[k]? = some x)
    (hy : (srcLs (Cat.plusProgram ws) g (o + leafCount f))[k]? = some y) :
    LinkedAt (Cat.plusProgram ws) (.comp f g) o x y := by
  simp only [tgtL, srcLs, List.getElem?_map, Option.map_eq_some_iff] at hx hy
  obtain ⟨⟨x', a⟩, hx, rfl⟩ := hx
  obtain ⟨⟨y', b⟩, hy, rfl⟩ := hy
  exact linkedAt_zip hx hy

/-- **The letters at mirror positions of the target of a cup lie on one run.** -/
theorem cupPorts_link : ∀ (ps : List (ℕ × Bool)) (o k : ℕ) (u v : ℕ × ℕ),
    (tgtL (Cat.plusProgram ws) (Cat.cupPorts ws ps) o)[k]? = some u →
    (tgtL (Cat.plusProgram ws) (Cat.cupPorts ws ps) o)[2 * Cat.pLen ws ps - 1 - k]? = some v →
    LinkedAt (Cat.plusProgram ws) (Cat.cupPorts ws ps) o u v
  | [], o, k, u, v, h, _ => by
      obtain ⟨hk, -⟩ := List.getElem?_eq_some_iff.mp h
      rw [length_tgtL_cupPorts] at hk; simp [PlusCatalogue.pLen] at hk
  | [p], o, k, u, v, hu, hv => by
      have e1 := cupCls_tgt Cat ws [p] o k u hu
      have hk := (List.getElem?_eq_some_iff.mp hu).1
      rw [length_tgtL_cupPorts] at hk
      have e2 := cupCls_tgt Cat ws [p] o _ v hv
      rw [tgtL_cupPorts_one] at hu hv
      have m1 := mem_lts (List.mem_append.mp (List.mem_of_getElem? hu) |>.elim id fun h => List.mem_reverse.mp h)
      have m2 := mem_lts (List.mem_append.mp (List.mem_of_getElem? hv) |>.elim id fun h => List.mem_reverse.mp h)
      simp only [PlusCatalogue.cupCls] at e1 e2
      have : u = v := Prod.ext (by omega) (by omega)
      subst this
      exact Relation.EqvGen.refl _
  | p :: q :: ps, o, k, u, v, hu, hv => by
      set l := Cat.plen ws p
      set lc := leafCount (Cat.cupPorts ws (q :: ps))
      have hl : l = Cat.plen ws p := rfl
      have hT := length_tgtL_cupPorts Cat ws (q :: ps) (o + 2)
      have hpl := pLen_cons Cat ws p (q :: ps)
      have hk := (List.getElem?_eq_some_iff.mp hu).1
      rw [length_tgtL_cupPorts, hpl] at hk
      rw [hpl] at hv
      rw [tgtL_cupPorts_cons] at hu hv
      have hsrc : srcLs (Cat.plusProgram ws) (.tensor (.identity p) (.tensor (Cat.cupPorts ws (q :: ps))
          (.identity (p.1, !p.2)))) (o + leafCount (CExpr.cup (S := P.R.signature) p)) =
          lts (o + 1) l ++ lts (o + 1 + 1 + lc) l := by
        simp only [srcLs, runSrc, List.map_append, lettersAt_fst_lts, runSrc_cupPorts, List.nil_append, leafCount]
        rw [show (portWordAt (Cat.plusProgram ws) (p.1, !p.2)).length = l from plen_dual Cat ws p]; rfl
      have hcup : tgtL (Cat.plusProgram ws) (CExpr.cup (S := P.R.signature) p) o = lts o l ++ (lts o l).reverse := by
        simp only [tgtL, runTgt, List.map_append, List.map_reverse, lettersAt_fst_lts]; rfl
      have side : ∀ i < l, LinkedAt (Cat.plusProgram ws) (Cat.cupPorts ws (p :: q :: ps)) o (o + 1, i)
          (o + 2 + lc, l - 1 - i) := by
        intro i hi
        have j1 : LinkedAt (Cat.plusProgram ws) (Cat.cupPorts ws (p :: q :: ps)) o (o, i) (o + 1, i) := by
          refine linkedAt_zipL' Cat ws (k := i) ?_ ?_
          · rw [hcup, List.getElem?_append_left (by rw [length_lts]; exact hi), lts_getElem?, ite_t hi]
          · rw [hsrc, List.getElem?_append_left (by rw [length_lts]; exact hi), lts_getElem?, ite_t hi]
        have j2 : LinkedAt (Cat.plusProgram ws) (Cat.cupPorts ws (p :: q :: ps)) o (o, i) (o + 2 + lc, l - 1 - i) := by
          refine linkedAt_zipL' Cat ws (k := 2 * l - 1 - i) ?_ ?_
          · rw [hcup, List.getElem?_append_right (by rw [length_lts]; omega), length_lts, lts_rev_getElem?,
              ite_t (by omega)]
            congr 2; omega
          · rw [hsrc, List.getElem?_append_right (by rw [length_lts]; omega), length_lts, lts_getElem?,
              ite_t (by omega)]
            congr 2; omega
        exact j1.symm'.trans' j2
      by_cases hk1 : k < l
      · rw [List.getElem?_append_left (by rw [length_lts]; exact hk1), lts_getElem?, ite_t hk1] at hu
        rw [List.getElem?_append_right (by rw [length_lts]; omega), length_lts,
          List.getElem?_append_right (by rw [hT]; omega), hT, lts_getElem?, ite_t (by omega)] at hv
        cases hu; cases hv
        convert side k hk1 using 2 <;> omega
      by_cases hk2 : k < l + 2 * Cat.pLen ws (q :: ps)
      · rw [List.getElem?_append_right (by rw [length_lts]; omega), length_lts,
          List.getElem?_append_left (by rw [hT]; omega)] at hu hv
        have ih := cupPorts_link (q :: ps) (o + 1 + 1) (k - l) u v hu (by convert hv using 2; omega)
        exact LinkedAt.comp_right (LinkedAt.tensor_right (LinkedAt.tensor_left ih))
      · rw [List.getElem?_append_right (by rw [length_lts]; omega), length_lts,
          List.getElem?_append_right (by rw [hT]; omega), hT, lts_getElem?, ite_t (by omega)] at hu
        rw [List.getElem?_append_left (by rw [length_lts]; omega), lts_getElem?, ite_t (by omega)] at hv
        cases hu; cases hv
        have := side (l - 1 - (k - l - 2 * Cat.pLen ws (q :: ps))) (by omega)
        convert this.symm' using 2 <;> omega

/-- **Every letter of a cup lies on the run of a letter of its target.** -/
theorem cupPorts_cover : ∀ (ps : List (ℕ × Bool)) (o : ℕ) (u : ℕ × ℕ),
    LetterAt (Cat.plusProgram ws) (Cat.cupPorts ws ps) o u →
    ∃ (k : ℕ) (u' : ℕ × ℕ), (tgtL (Cat.plusProgram ws) (Cat.cupPorts ws ps) o)[k]? = some u' ∧
      LinkedAt (Cat.plusProgram ws) (Cat.cupPorts ws ps) o u u'
  | [], o, u, h => by
      have := mem_lts (letterAt_identity Cat ws h)
      simp [portWordAt, Cat.word_emptyAddr ws] at this
  | [p], o, u, h => by
      obtain ⟨h1, h2⟩ := mem_lts (letterAt_cup Cat ws h)
      change u.2 < Cat.plen ws p at h2
      refine ⟨u.2, u, ?_, Relation.EqvGen.refl _⟩
      rw [tgtL_cupPorts_one, List.getElem?_append_left (by rw [length_lts]; exact h2), lts_getElem?, ite_t h2,
        ← h1]
  | p :: q :: ps, o, u, h => by
      set l := Cat.plen ws p
      set lc := leafCount (Cat.cupPorts ws (q :: ps))
      have hl : l = Cat.plen ws p := rfl
      have hT := length_tgtL_cupPorts Cat ws (q :: ps) (o + 2)
      have hsrc : srcLs (Cat.plusProgram ws) (.tensor (.identity p) (.tensor (Cat.cupPorts ws (q :: ps))
          (.identity (p.1, !p.2)))) (o + leafCount (CExpr.cup (S := P.R.signature) p)) =
          lts (o + 1) l ++ lts (o + 1 + 1 + lc) l := by
        simp only [srcLs, runSrc, List.map_append, lettersAt_fst_lts, runSrc_cupPorts, List.nil_append, leafCount]
        rw [show (portWordAt (Cat.plusProgram ws) (p.1, !p.2)).length = l from plen_dual Cat ws p]; rfl
      have hcup : tgtL (Cat.plusProgram ws) (CExpr.cup (S := P.R.signature) p) o = lts o l ++ (lts o l).reverse := by
        simp only [tgtL, runTgt, List.map_append, List.map_reverse, lettersAt_fst_lts]; rfl
      have hA : ∀ i < l, (tgtL (Cat.plusProgram ws) (Cat.cupPorts ws (p :: q :: ps)) o)[i]? = some (o + 1, i) := by
        intro i hi
        rw [tgtL_cupPorts_cons, List.getElem?_append_left (by rw [length_lts]; exact hi), lts_getElem?, ite_t hi]
      simp only [PlusCatalogue.cupPorts] at h
      rcases letterAt_comp.mp h with h | h
      · obtain ⟨h1, h2⟩ := mem_lts (letterAt_cup Cat ws h)
        change u.2 < Cat.plen ws p at h2
        refine ⟨u.2, (o + 1, u.2), hA u.2 h2, ?_⟩
        refine linkedAt_zipL' Cat ws (k := u.2) ?_ ?_
        · rw [hcup, List.getElem?_append_left (by rw [length_lts]; exact h2), lts_getElem?, ite_t h2, ← h1]
        · rw [hsrc, List.getElem?_append_left (by rw [length_lts]; exact h2), lts_getElem?, ite_t h2]
      rcases letterAt_tensor.mp h with h | h
      · obtain ⟨h1, h2⟩ := mem_lts (letterAt_identity Cat ws h)
        change u.2 < Cat.plen ws p at h2
        refine ⟨u.2, u, ?_, Relation.EqvGen.refl _⟩
        rw [hA u.2 h2]; congr 1; exact Prod.ext h1.symm rfl
      rcases letterAt_tensor.mp h with h | h
      · obtain ⟨k, u', hk, hl'⟩ := cupPorts_cover (q :: ps) _ u h
        refine ⟨l + k, u', ?_, LinkedAt.comp_right (LinkedAt.tensor_right (LinkedAt.tensor_left hl'))⟩
        have hk' := (List.getElem?_eq_some_iff.mp hk).1
        rw [length_tgtL_cupPorts] at hk'
        rw [tgtL_cupPorts_cons, List.getElem?_append_right (by rw [length_lts]; omega), length_lts,
          List.getElem?_append_left (by rw [hT]; omega)]
        convert hk using 2
        all_goals (try simp only [leafCount])
        all_goals omega
      · obtain ⟨h1, h2⟩ := mem_lts (letterAt_identity Cat ws h)
        rw [show (portWordAt (Cat.plusProgram ws) (p.1, !p.2)).length = l from plen_dual Cat ws p] at h2
        refine ⟨l + 2 * Cat.pLen ws (q :: ps) + u.2, u, ?_, Relation.EqvGen.refl _⟩
        rw [tgtL_cupPorts_cons, List.getElem?_append_right (by rw [length_lts]; omega), length_lts,
          List.getElem?_append_right (by rw [hT]; omega), hT, lts_getElem?, ite_t (by omega)]
        simp only [Option.some.injEq]
        ext
        · rw [h1]; simp only [leafCount]
        · simp only; omega

/-! ## Identities on a string of ports -/

theorem idxOf_eq_of_getElem? {l : List (ℕ × ℕ)} (hnd : l.Nodup) {k : ℕ} {u : ℕ × ℕ} (h : l[k]? = some u) :
    l.idxOf u = k := by
  obtain ⟨hk, rfl⟩ := List.getElem?_eq_some_iff.mp h
  exact List.Nodup.idxOf_getElem hnd k hk

theorem length_tgtL_idPorts' (ps : List (ℕ × Bool)) (o : ℕ) :
    (tgtL (Cat.plusProgram ws) (Cat.idPorts ws ps) o).length = Cat.pLen ws ps :=
  length_tgtL_idPorts Cat ws ps o

theorem pLen_dualPorts (ps : List (ℕ × Bool)) : Cat.pLen ws (dualPorts ps) = Cat.pLen ws ps := by
  unfold PlusCatalogue.pLen dualPorts
  rw [List.map_map, List.map_reverse, List.sum_reverse]
  congr 1
  exact List.map_congr_left fun p _ => plen_dual Cat ws p

theorem srcLs_idPorts (ps : List (ℕ × Bool)) (o : ℕ) :
    srcLs (Cat.plusProgram ws) (Cat.idPorts ws ps) o = tgtL (Cat.plusProgram ws) (Cat.idPorts ws ps) o :=
  (passPiece_idPorts Cat ws ps o).same

/-! ## The cap of a string of ports -/

theorem srcLs_capPorts_one (p : ℕ × Bool) (o : ℕ) :
    srcLs (Cat.plusProgram ws) (Cat.capPorts ws [p]) o = (lts o (Cat.plen ws p)).reverse ++ lts o (Cat.plen ws p) := by
  simp only [PlusCatalogue.capPorts, srcLs, runSrc, List.map_append, List.map_reverse, lettersAt_fst_lts]; rfl

theorem srcLs_capPorts_cons (p q : ℕ × Bool) (ps : List (ℕ × Bool)) (o : ℕ) :
    srcLs (Cat.plusProgram ws) (Cat.capPorts ws (p :: q :: ps)) o =
      tgtL (Cat.plusProgram ws) (Cat.idPorts ws (dualPorts (q :: ps))) o ++
        ((lts (o + leafCount (Cat.idPorts ws (dualPorts (q :: ps)))) (Cat.plen ws p)).reverse ++
          lts (o + leafCount (Cat.idPorts ws (dualPorts (q :: ps)))) (Cat.plen ws p) ++
          tgtL (Cat.plusProgram ws) (Cat.idPorts ws (q :: ps))
            (o + leafCount (Cat.idPorts ws (dualPorts (q :: ps))) + 1)) := by
  simp only [PlusCatalogue.capPorts, srcLs, runSrc, List.map_append, List.map_reverse, lettersAt_fst_lts, leafCount]
  rw [← srcLs, ← srcLs, srcLs_idPorts, srcLs_idPorts]
  rfl

theorem length_srcLs_capPorts : ∀ (ps : List (ℕ × Bool)) (o : ℕ),
    (srcLs (Cat.plusProgram ws) (Cat.capPorts ws ps) o).length = 2 * Cat.pLen ws ps
  | [], o => by simp [PlusCatalogue.capPorts, PlusCatalogue.pLen, srcLs, runSrc, lettersAt, portWordAt,
      Cat.word_emptyAddr ws]
  | [p], o => by rw [srcLs_capPorts_one]; simp [length_lts, PlusCatalogue.pLen]; omega
  | p :: q :: ps, o => by
      rw [srcLs_capPorts_cons]
      simp only [List.length_append, List.length_reverse, length_lts, length_tgtL_idPorts', pLen_dualPorts,
        pLen_cons Cat ws p (q :: ps)]
      omega

theorem runTgt_capPorts : ∀ (ps : List (ℕ × Bool)) (o : ℕ), runTgt (Cat.plusProgram ws) (Cat.capPorts ws ps) o = []
  | [], o => by simp [PlusCatalogue.capPorts, runTgt, lettersAt, portWordAt, Cat.word_emptyAddr ws]
  | [_], _ => rfl
  | _ :: q :: ps, _ => runTgt_capPorts (q :: ps) _

/-- **The class of a letter of the cap of a string of ports**: the position of its run in the first half of the
source. -/
def PlusCatalogue.capCls : List (ℕ × Bool) → ℕ → ℕ × ℕ → ℕ
  | [], _, _ => 0
  | [p], _, u => Cat.plen ws p - 1 - u.2
  | p :: q :: ps, o, u =>
      if u.1 < o + leafCount (Cat.idPorts ws (dualPorts (q :: ps))) then
        (tgtL (Cat.plusProgram ws) (Cat.idPorts ws (dualPorts (q :: ps))) o).idxOf u
      else if u.1 = o + leafCount (Cat.idPorts ws (dualPorts (q :: ps))) then
        Cat.pLen ws (q :: ps) + Cat.plen ws p - 1 - u.2
      else if u.1 < o + leafCount (Cat.idPorts ws (dualPorts (q :: ps))) + 1 + leafCount (Cat.idPorts ws (q :: ps)) then
        Cat.pLen ws (q :: ps) - 1 -
          (tgtL (Cat.plusProgram ws) (Cat.idPorts ws (q :: ps)) (o + leafCount (Cat.idPorts ws (dualPorts (q :: ps))) + 1)).idxOf u
      else PlusCatalogue.capCls (q :: ps)
        (o + (leafCount (Cat.idPorts ws (dualPorts (q :: ps))) + (1 + leafCount (Cat.idPorts ws (q :: ps))))) u

theorem tgtL_idPorts_range (ps : List (ℕ × Bool)) (o : ℕ) {u : ℕ × ℕ}
    (hu : u ∈ tgtL (Cat.plusProgram ws) (Cat.idPorts ws ps) o) :
    o ≤ u.1 ∧ u.1 < o + leafCount (Cat.idPorts ws ps) := by
  simp only [tgtL, List.mem_map] at hu
  obtain ⟨x, hx, rfl⟩ := hu
  exact letterAt_range (runTgt_letter _ _ x hx)

/-- **The letters at mirror positions of the source of a cap have the class of the first.** -/
theorem capCls_src : ∀ (ps : List (ℕ × Bool)) (o k : ℕ) (u : ℕ × ℕ),
    (srcLs (Cat.plusProgram ws) (Cat.capPorts ws ps) o)[k]? = some u →
      Cat.capCls ws ps o u = min k (2 * Cat.pLen ws ps - 1 - k)
  | [], o, k, u, h => by
      obtain ⟨hk, -⟩ := List.getElem?_eq_some_iff.mp h
      rw [length_srcLs_capPorts] at hk; simp [PlusCatalogue.pLen] at hk
  | [p], o, k, u, h => by
      rw [srcLs_capPorts_one] at h
      simp only [PlusCatalogue.capCls, PlusCatalogue.pLen, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil, add_zero]
      by_cases hk : k < Cat.plen ws p
      · rw [List.getElem?_append_left (by rw [List.length_reverse, length_lts]; exact hk), lts_rev_getElem?,
          ite_t hk] at h
        simp only [Option.some.injEq] at h; subst h; dsimp only; omega
      · rw [List.getElem?_append_right (by rw [List.length_reverse, length_lts]; omega), List.length_reverse,
          length_lts, lts_getElem?] at h
        split_ifs at h with h2
        simp only [Option.some.injEq] at h; subst h; dsimp only; omega
  | p :: q :: ps, o, k, u, h => by
      set A := tgtL (Cat.plusProgram ws) (Cat.idPorts ws (dualPorts (q :: ps))) o
      set la := leafCount (Cat.idPorts ws (dualPorts (q :: ps)))
      set B := tgtL (Cat.plusProgram ws) (Cat.idPorts ws (q :: ps)) (o + la + 1)
      set lb := leafCount (Cat.idPorts ws (q :: ps))
      set l := Cat.plen ws p
      set L := Cat.pLen ws (q :: ps)
      have hl : l = Cat.plen ws p := rfl
      have hA : A.length = L := by
        simp only [A, length_tgtL_idPorts', pLen_dualPorts]; rfl
      have hB : B.length = L := length_tgtL_idPorts' Cat ws _ _
      have hpl := pLen_cons Cat ws p (q :: ps)
      rw [srcLs_capPorts_cons] at h
      rw [hpl]
      simp only [PlusCatalogue.capCls]
      by_cases hk1 : k < L
      · rw [List.getElem?_append_left (by rw [hA]; exact hk1)] at h
        have hr := tgtL_idPorts_range Cat ws _ o (List.mem_of_getElem? h)
        rw [ite_t hr.2, idxOf_eq_of_getElem? (passPiece_idPorts Cat ws _ o).nodup h]
        omega
      rw [List.getElem?_append_right (by rw [hA]; omega), hA] at h
      by_cases hk2 : k - L < l
      · rw [List.getElem?_append_left (by simp [length_lts]; omega), List.getElem?_append_left
          (by rw [List.length_reverse, length_lts]; exact hk2), lts_rev_getElem?, ite_t hk2] at h
        simp only [Option.some.injEq] at h; subst h; dsimp only
        rw [ite_f (by omega), ite_t rfl]
        omega
      by_cases hk3 : k - L - l < l
      · rw [List.getElem?_append_left (by simp [length_lts]; omega), List.getElem?_append_right
          (by rw [List.length_reverse, length_lts]; omega), List.length_reverse, length_lts, lts_getElem?,
          ite_t hk3] at h
        simp only [Option.some.injEq] at h; subst h; dsimp only
        rw [ite_f (by omega), ite_t rfl]
        omega
      · rw [List.getElem?_append_right (by simp [length_lts]; omega)] at h
        simp only [List.length_append, List.length_reverse, length_lts] at h
        have hr := tgtL_idPorts_range Cat ws _ _ (List.mem_of_getElem? h)
        have hk4 := (List.getElem?_eq_some_iff.mp h).1
        rw [hB] at hk4
        rw [ite_f (by omega), ite_f (by omega), ite_t (by omega),
          idxOf_eq_of_getElem? (passPiece_idPorts Cat ws _ _).nodup h]
        omega

/-- **Joined letters of a cap have the same class.** -/
theorem capCls_join : ∀ (ps : List (ℕ × Bool)) (o : ℕ) (u v : ℕ × ℕ),
    JoinsAt (Cat.plusProgram ws) (Cat.capPorts ws ps) o u v → Cat.capCls ws ps o u = Cat.capCls ws ps o v
  | [], _, _, _, ⟨_, h⟩ => h.elim
  | [_], _, _, _, ⟨_, h⟩ => h.elim
  | p :: q :: ps, o, u, v, ⟨φ, h⟩ => by
      set A := tgtL (Cat.plusProgram ws) (Cat.idPorts ws (dualPorts (q :: ps))) o
      set la := leafCount (Cat.idPorts ws (dualPorts (q :: ps)))
      set B := tgtL (Cat.plusProgram ws) (Cat.idPorts ws (q :: ps)) (o + la + 1)
      set lb := leafCount (Cat.idPorts ws (q :: ps))
      set L := Cat.pLen ws (q :: ps)
      have hA : A.length = L := by
        simp only [A, length_tgtL_idPorts', pLen_dualPorts]; rfl
      have hB : B.length = L := length_tgtL_idPorts' Cat ws _ _
      have hinn := length_srcLs_capPorts Cat ws (q :: ps) (o + (la + (1 + lb)))
      simp only [PlusCatalogue.capPorts, RunJoins, leafCount] at h
      rcases h with h | h | ⟨k, a, b, hu, hv, -⟩
      · rcases h with h | h
        · exact absurd ⟨φ, h⟩ ((passPiece_idPorts Cat ws _ o).noJoin u v)
        · rcases h with h | h
          · exact h.elim
          · exact absurd ⟨φ, h⟩ ((passPiece_idPorts Cat ws _ _).noJoin u v)
      · have hr := joinsAt_range _ _ ⟨φ, h⟩
        simp only [PlusCatalogue.capCls]
        rw [ite_f (by omega), ite_f (by omega), ite_f (by omega), ite_f (by omega), ite_f (by omega),
          ite_f (by omega), capCls_join (q :: ps) _ u v ⟨φ, h⟩]
      · have hu' := runTgt_getElem?_fst Cat ws hu
        have hv' := runSrc_getElem?_fst Cat ws hv
        have hcl := capCls_src Cat ws (q :: ps) _ k v hv'
        have hvr := letterAt_range (runSrc_letter _ _ _ (List.mem_of_getElem? hv))
        have hR : Cat.capCls ws (p :: q :: ps) o v = Cat.capCls ws (q :: ps) (o + (la + (1 + lb))) v := by
          simp only [PlusCatalogue.capCls]
          dsimp only at hvr
          rw [ite_f (by omega), ite_f (by omega), ite_f (by omega)]
        simp only [tgtL, runTgt, List.map_append, List.map_nil, List.nil_append] at hu'
        change (A ++ tgtL (Cat.plusProgram ws) (Cat.idPorts ws (q :: ps)) (o + la + 1))[k]? = some u at hu'
        rw [hR, hcl]
        simp only [PlusCatalogue.capCls]
        by_cases hk : k < L
        · rw [List.getElem?_append_left (by rw [hA]; exact hk)] at hu'
          have hr := tgtL_idPorts_range Cat ws _ o (List.mem_of_getElem? hu')
          rw [ite_t hr.2, idxOf_eq_of_getElem? (passPiece_idPorts Cat ws _ o).nodup hu']
          omega
        · rw [List.getElem?_append_right (by rw [hA]; omega), hA] at hu'
          have hr := tgtL_idPorts_range Cat ws _ _ (List.mem_of_getElem? hu')
          have hk4 := (List.getElem?_eq_some_iff.mp hu').1
          change k - L < B.length at hk4
          rw [hB] at hk4
          rw [ite_f (by omega), ite_f (by omega), ite_t (by omega),
            idxOf_eq_of_getElem? (passPiece_idPorts Cat ws _ _).nodup hu']
          omega

theorem tgtL_capFirst (p q : ℕ × Bool) (ps : List (ℕ × Bool)) (o : ℕ) :
    tgtL (Cat.plusProgram ws) (.tensor (Cat.idPorts ws (dualPorts (q :: ps)))
      (.tensor (CExpr.cap p) (Cat.idPorts ws (q :: ps)))) o =
      tgtL (Cat.plusProgram ws) (Cat.idPorts ws (dualPorts (q :: ps))) o ++
        tgtL (Cat.plusProgram ws) (Cat.idPorts ws (q :: ps))
          (o + leafCount (Cat.idPorts ws (dualPorts (q :: ps))) + 1) := by
  simp only [tgtL, runTgt, List.map_append, List.map_nil, List.nil_append, leafCount]

/-- The letter at a position of the joint between the two layers of a cap of `p :: q :: ps` lies on the run of the
letter of the source of the inner cap at that position. -/
theorem capPorts_joint (p q : ℕ × Bool) (ps : List (ℕ × Bool)) (o k : ℕ) (x y : ℕ × ℕ)
    (hx : (tgtL (Cat.plusProgram ws) (Cat.idPorts ws (dualPorts (q :: ps))) o ++
        tgtL (Cat.plusProgram ws) (Cat.idPorts ws (q :: ps))
          (o + leafCount (Cat.idPorts ws (dualPorts (q :: ps))) + 1))[k]? = some x)
    (hy : (srcLs (Cat.plusProgram ws) (Cat.capPorts ws (q :: ps))
      (o + (leafCount (Cat.idPorts ws (dualPorts (q :: ps))) + (1 + leafCount (Cat.idPorts ws (q :: ps))))))[k]?
        = some y) :
    LinkedAt (Cat.plusProgram ws) (Cat.capPorts ws (p :: q :: ps)) o x y := by
  refine linkedAt_zipL' Cat ws (k := k) ?_ ?_
  · rw [tgtL_capFirst]; exact hx
  · exact hy

/-- **The letters at mirror positions of the source of a cap lie on one run.** -/
theorem capPorts_link : ∀ (ps : List (ℕ × Bool)) (o k : ℕ) (u v : ℕ × ℕ),
    (srcLs (Cat.plusProgram ws) (Cat.capPorts ws ps) o)[k]? = some u →
    (srcLs (Cat.plusProgram ws) (Cat.capPorts ws ps) o)[2 * Cat.pLen ws ps - 1 - k]? = some v →
    LinkedAt (Cat.plusProgram ws) (Cat.capPorts ws ps) o u v
  | [], o, k, u, v, h, _ => by
      obtain ⟨hk, -⟩ := List.getElem?_eq_some_iff.mp h
      rw [length_srcLs_capPorts] at hk; simp [PlusCatalogue.pLen] at hk
  | [p], o, k, u, v, hu, hv => by
      have e1 := capCls_src Cat ws [p] o k u hu
      have e2 := capCls_src Cat ws [p] o _ v hv
      have hk := (List.getElem?_eq_some_iff.mp hu).1
      rw [length_srcLs_capPorts] at hk
      rw [srcLs_capPorts_one] at hu hv
      have m1 := mem_lts (List.mem_append.mp (List.mem_of_getElem? hu) |>.elim (fun h => List.mem_reverse.mp h) id)
      have m2 := mem_lts (List.mem_append.mp (List.mem_of_getElem? hv) |>.elim (fun h => List.mem_reverse.mp h) id)
      simp only [PlusCatalogue.capCls, PlusCatalogue.pLen, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil, add_zero] at e1 e2 hk
      have hu2 := (List.getElem?_eq_some_iff.mp hu)
      have : u = v := Prod.ext (by omega) (by
        rcases m1 with ⟨-, a1⟩; rcases m2 with ⟨-, a2⟩; omega)
      subst this
      exact Relation.EqvGen.refl _
  | p :: q :: ps, o, k, u, v, hu, hv => by
      set A := tgtL (Cat.plusProgram ws) (Cat.idPorts ws (dualPorts (q :: ps))) o
      set la := leafCount (Cat.idPorts ws (dualPorts (q :: ps)))
      set B := tgtL (Cat.plusProgram ws) (Cat.idPorts ws (q :: ps)) (o + la + 1)
      set lb := leafCount (Cat.idPorts ws (q :: ps))
      set l := Cat.plen ws p
      set L := Cat.pLen ws (q :: ps)
      set I := srcLs (Cat.plusProgram ws) (Cat.capPorts ws (q :: ps)) (o + (la + (1 + lb)))
      have hl : l = Cat.plen ws p := rfl
      have hA : A.length = L := by
        simp only [A, length_tgtL_idPorts', pLen_dualPorts]; rfl
      have hB : B.length = L := length_tgtL_idPorts' Cat ws _ _
      have hI : I.length = 2 * L := length_srcLs_capPorts Cat ws _ _
      have hpl := pLen_cons Cat ws p (q :: ps)
      have hk := (List.getElem?_eq_some_iff.mp hu).1
      rw [length_srcLs_capPorts, hpl] at hk
      rw [hpl] at hv
      rw [srcLs_capPorts_cons] at hu hv
      have hAB : (A ++ B).length = 2 * L := by rw [List.length_append, hA, hB]; omega
      -- the joint letters
      have jA : ∀ i < L, ∃ x y, A[i]? = some x ∧ I[i]? = some y ∧
          LinkedAt (Cat.plusProgram ws) (Cat.capPorts ws (p :: q :: ps)) o x y := by
        intro i hi
        obtain ⟨x, hx⟩ : ∃ x, A[i]? = some x := ⟨_, List.getElem?_eq_getElem (by rw [hA]; exact hi)⟩
        obtain ⟨y, hy⟩ : ∃ y, I[i]? = some y := ⟨_, List.getElem?_eq_getElem (by rw [hI]; omega)⟩
        exact ⟨x, y, hx, hy, capPorts_joint Cat ws p q ps o i x y
          (by rw [List.getElem?_append_left (by rw [hA]; exact hi)]; exact hx) hy⟩
      have jB : ∀ i < L, ∃ x y, B[i]? = some x ∧ I[L + i]? = some y ∧
          LinkedAt (Cat.plusProgram ws) (Cat.capPorts ws (p :: q :: ps)) o x y := by
        intro i hi
        obtain ⟨x, hx⟩ : ∃ x, B[i]? = some x := ⟨_, List.getElem?_eq_getElem (by rw [hB]; exact hi)⟩
        obtain ⟨y, hy⟩ : ∃ y, I[L + i]? = some y := ⟨_, List.getElem?_eq_getElem (by rw [hI]; omega)⟩
        refine ⟨x, y, hx, hy, capPorts_joint Cat ws p q ps o (L + i) x y ?_ hy⟩
        rw [List.getElem?_append_right (by rw [hA]; omega), hA]
        convert hx using 2; omega
      have inner : ∀ i < L, ∀ x y, I[i]? = some x → I[2 * L - 1 - i]? = some y →
          LinkedAt (Cat.plusProgram ws) (Cat.capPorts ws (p :: q :: ps)) o x y := by
        intro i hi x y hx hy
        exact LinkedAt.comp_right (capPorts_link (q :: ps) _ i x y hx hy)
      have side : ∀ i < L, ∀ x y, A[i]? = some x → B[L - 1 - i]? = some y →
          LinkedAt (Cat.plusProgram ws) (Cat.capPorts ws (p :: q :: ps)) o x y := by
        intro i hi x y hx hy
        obtain ⟨x', y', hx', hy', l1⟩ := jA i hi
        obtain ⟨x'', y'', hx'', hy'', l2⟩ := jB (L - 1 - i) (by omega)
        rw [hx] at hx'; cases hx'
        rw [hy] at hx''; cases hx''
        have l3 := inner i hi y' y'' hy' (by convert hy'' using 2; omega)
        exact l1.trans' (l3.trans' l2.symm')
      by_cases hk1 : k < L
      · rw [List.getElem?_append_left (by rw [hA]; exact hk1)] at hu
        rw [List.getElem?_append_right (by rw [hA]; omega), hA, List.getElem?_append_right
          (by simp [length_lts]; omega)] at hv
        simp only [List.length_append, List.length_reverse, length_lts] at hv
        exact side k hk1 u v hu (by convert hv using 2; omega)
      rw [List.getElem?_append_right (by rw [hA]; omega), hA] at hu
      by_cases hk2 : k - L < 2 * l
      · rw [List.getElem?_append_left (by simp [length_lts]; omega)] at hu
        rw [List.getElem?_append_right (by rw [hA]; omega), hA,
          List.getElem?_append_left (by simp [length_lts]; omega)] at hv
        have e1 : ∀ j < 2 * l, ∀ w, ((lts (o + la) l).reverse ++ lts (o + la) l)[j]? = some w →
            w = (o + la, if j < l then l - 1 - j else j - l) := by
          intro j hj w hw
          by_cases h' : j < l
          · rw [List.getElem?_append_left (by rw [List.length_reverse, length_lts]; exact h'), lts_rev_getElem?,
              ite_t h'] at hw
            cases hw; rw [ite_t h']
          · rw [List.getElem?_append_right (by rw [List.length_reverse, length_lts]; omega), List.length_reverse,
              length_lts, lts_getElem?, ite_t (by omega)] at hw
            cases hw; rw [ite_f h']
        have hu' := e1 _ hk2 u hu
        have hv' := e1 _ (by omega) v hv
        have : u = v := by
          rw [hu', hv']
          congr 1
          split_ifs <;> omega
        subst this
        exact Relation.EqvGen.refl _
      · rw [List.getElem?_append_right (by simp [length_lts]; omega)] at hu
        simp only [List.length_append, List.length_reverse, length_lts] at hu
        rw [List.getElem?_append_left (by rw [hA]; omega)] at hv
        have := side (2 * (l + L) - 1 - k) (by omega) v u hv (by convert hu using 2; omega)
        exact this.symm'

theorem letterAt_cap' {w : ℕ × Bool} {o : ℕ} {y : ℕ × ℕ}
    (h : LetterAt (Cat.plusProgram ws) (CExpr.cap (S := P.R.signature) w) o y) :
    y ∈ lts o (portWordAt (Cat.plusProgram ws) w).length := by
  have := letterAt_cap h
  simp only [srcLs, runSrc, List.map_append, List.map_reverse, lettersAt_fst_lts, List.mem_append,
    List.mem_reverse, or_self] at this
  exact this

/-- **Every letter of a cap lies on the run of a letter of its source.** -/
theorem capPorts_cover : ∀ (ps : List (ℕ × Bool)) (o : ℕ) (u : ℕ × ℕ),
    LetterAt (Cat.plusProgram ws) (Cat.capPorts ws ps) o u →
    ∃ (k : ℕ) (u' : ℕ × ℕ), (srcLs (Cat.plusProgram ws) (Cat.capPorts ws ps) o)[k]? = some u' ∧
      LinkedAt (Cat.plusProgram ws) (Cat.capPorts ws ps) o u u'
  | [], o, u, h => by
      have := mem_lts (letterAt_identity Cat ws h)
      simp [portWordAt, Cat.word_emptyAddr ws] at this
  | [p], o, u, h => by
      obtain ⟨h1, h2⟩ := mem_lts (letterAt_cap' Cat ws h)
      change u.2 < Cat.plen ws p at h2
      refine ⟨Cat.plen ws p + u.2, u, ?_, Relation.EqvGen.refl _⟩
      rw [srcLs_capPorts_one, List.getElem?_append_right (by rw [List.length_reverse, length_lts]; omega),
        List.length_reverse, length_lts, lts_getElem?, ite_t (by omega), ← h1]
      congr 2; omega
  | p :: q :: ps, o, u, h => by
      set A := tgtL (Cat.plusProgram ws) (Cat.idPorts ws (dualPorts (q :: ps))) o
      set la := leafCount (Cat.idPorts ws (dualPorts (q :: ps)))
      set B := tgtL (Cat.plusProgram ws) (Cat.idPorts ws (q :: ps)) (o + la + 1)
      set lb := leafCount (Cat.idPorts ws (q :: ps))
      set l := Cat.plen ws p
      set L := Cat.pLen ws (q :: ps)
      set I := srcLs (Cat.plusProgram ws) (Cat.capPorts ws (q :: ps)) (o + (la + (1 + lb)))
      have hA : A.length = L := by
        simp only [A, length_tgtL_idPorts', pLen_dualPorts]; rfl
      have hB : B.length = L := length_tgtL_idPorts' Cat ws _ _
      have hI : I.length = 2 * L := length_srcLs_capPorts Cat ws _ _
      have hS := srcLs_capPorts_cons Cat ws p q ps o
      have posA : ∀ (i : ℕ) (x : ℕ × ℕ), A[i]? = some x →
          (srcLs (Cat.plusProgram ws) (Cat.capPorts ws (p :: q :: ps)) o)[i]? = some x := by
        intro i x hx
        rw [hS, List.getElem?_append_left (List.getElem?_eq_some_iff.mp hx).1]; exact hx
      have posB : ∀ (i : ℕ) (x : ℕ × ℕ), B[i]? = some x →
          (srcLs (Cat.plusProgram ws) (Cat.capPorts ws (p :: q :: ps)) o)[L + 2 * l + i]? = some x := by
        intro i x hx
        rw [hS, List.getElem?_append_right (by rw [hA]; omega), hA, List.getElem?_append_right
          (by simp [length_lts]; omega)]
        simp only [List.length_append, List.length_reverse, length_lts]
        convert hx using 2; omega
      simp only [PlusCatalogue.capPorts] at h
      rcases letterAt_comp.mp h with h | h
      · rcases letterAt_tensor.mp h with h | h
        · have hm := (passPiece_idPorts Cat ws _ o).letters u h
          obtain ⟨i, hi, hx⟩ := List.getElem_of_mem hm
          exact ⟨i, u, posA i u (by rw [← hx]; exact List.getElem?_eq_getElem hi), Relation.EqvGen.refl _⟩
        rcases letterAt_tensor.mp h with h | h
        · obtain ⟨h1, h2⟩ := mem_lts (letterAt_cap' Cat ws h)
          change u.2 < l at h2
          refine ⟨L + l + u.2, u, ?_, Relation.EqvGen.refl _⟩
          rw [hS, List.getElem?_append_right (by rw [hA]; omega), hA, List.getElem?_append_left
            (by simp [length_lts]; omega), List.getElem?_append_right (by rw [List.length_reverse, length_lts]; omega),
            List.length_reverse, length_lts, lts_getElem?, ite_t (by omega)]
          congr 1; exact Prod.ext (by rw [h1]) (by simp only; omega)
        · have hm := (passPiece_idPorts Cat ws _ _).letters u h
          obtain ⟨i, hi, hx⟩ := List.getElem_of_mem hm
          exact ⟨L + 2 * l + i, u, posB i u (by rw [← hx]; exact List.getElem?_eq_getElem hi),
            Relation.EqvGen.refl _⟩
      · obtain ⟨k, w, hw, hl⟩ := capPorts_cover (q :: ps) _ u h
        have hl' : LinkedAt (Cat.plusProgram ws) (Cat.capPorts ws (p :: q :: ps)) o u w := LinkedAt.comp_right hl
        have hk := (List.getElem?_eq_some_iff.mp hw).1
        change k < I.length at hk
        rw [hI] at hk
        by_cases hk1 : k < L
        · obtain ⟨x, hx⟩ : ∃ x, A[k]? = some x := ⟨_, List.getElem?_eq_getElem (by rw [hA]; exact hk1)⟩
          have j := capPorts_joint Cat ws p q ps o k x w
            (by rw [List.getElem?_append_left (by rw [hA]; exact hk1)]; exact hx) hw
          exact ⟨k, x, posA k x hx, hl'.trans' j.symm'⟩
        · obtain ⟨x, hx⟩ : ∃ x, B[k - L]? = some x := ⟨_, List.getElem?_eq_getElem (by rw [hB]; omega)⟩
          have j := capPorts_joint Cat ws p q ps o k x w
            (by rw [List.getElem?_append_right (by rw [hA]; omega), hA]; exact hx) hw
          exact ⟨L + 2 * l + (k - L), x, posB _ x hx, hl'.trans' j.symm'⟩

end SymPlGH.Paper.Section14Record
