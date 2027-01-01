module

public import SymPlGH.Paper.Section14RecordProgramOpsFoldP

/-!
# The states of the machine of a fold stay small (proof of Lemma 14.23)

Along the steps of the machine of a fold (`FoldAlg.tokStep`) on the tokens of a tree: every token left and every
number of an open node is a token of the tree or `1`; the tokens left, the open nodes, the values of their legs and
the value just finished together never outnumber the tokens; and the values and the threaded state satisfy the
bounds that the rules keep, indexed by the number of rules applied (`FoldGood`, `Inv`, `inv_step`). So the bits of
the states are bounded by a polynomial in the tokens and the bounds of the rules (`size_le`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured

namespace FoldAlg

variable {V S : Type} {eV : BitEncoding V} {eS : BitEncoding S} (A : FoldAlg V S eV eS)

/-- **Bounds kept by the rules of a fold**, indexed by the number of rules applied: a rule applied to values and a
state within the bounds at `n` gives a value and a state within the bounds at `n + 1`. -/
structure FoldGood (M : ℕ) (QV : ℕ → V → Prop) (QS : ℕ → S → Prop) (μ : V → ℕ) (c : ℕ) : Prop where
  monoV : ∀ n v, QV n v → QV (n + 1) v
  monoS : ∀ n s, QS n s → QS (n + 1) s
  v₀ : ∀ n, QV n A.v₀
  eq : ∀ n vs s, (∀ v ∈ vs, QV n v) → QS n s → QV (n + 1) (A.eqP.run (vs, s)).1 ∧ QS (n + 1) (A.eqP.run (vs, s)).2
  cross : ∀ n f v s, f.1 ≤ M → f.2.1 ≤ M → QV n v → QS n s →
    QV (n + 1) (A.crossProgram.run (f, v, s)).1 ∧ QS (n + 1) (A.crossProgram.run (f, v, s)).2
  readout : ∀ n f s, f.1 ≤ M → f.2.1 ≤ M → f.2.2.1 ≤ M → f.2.2.2 ≤ M → QS n s →
    QV (n + 1) (A.readoutP.run (f, s)).1 ∧ QS (n + 1) (A.readoutP.run (f, s)).2
  corner : ∀ n x s, x ≤ M → QS n s → QV (n + 1) (A.cornerP.run (x, s)).1 ∧ QS (n + 1) (A.cornerP.run (x, s)).2
  μv₀ : μ A.v₀ ≤ c
  μeq : ∀ n vs s, (∀ v ∈ vs, QV n v) → QS n s → μ (A.eqP.run (vs, s)).1 ≤ (vs.map μ).sum + c
  μcross : ∀ n f v s, QV n v → QS n s → μ (A.crossProgram.run (f, v, s)).1 ≤ μ v + c
  μreadout : ∀ f s, μ (A.readoutP.run (f, s)).1 ≤ c
  μcorner : ∀ x s, μ (A.cornerP.run (x, s)).1 ≤ c

/-- The tokens, open nodes, values of legs and value just finished of a state. -/
def foldWeight (x : FSt V S) : ℕ :=
  x.1.length + (x.2.1.map fun f => f.2.2.2.length + 1).sum + (if x.2.2.1.isSome then 1 else 0)

/-- The measure of the values of the legs done and of the value just finished. -/
def totalμ (μ : V → ℕ) (x : FSt V S) : ℕ :=
  (x.2.1.map fun f => (f.2.2.2.map μ).sum).sum + (x.2.2.1.map μ).getD 0

/-- **The invariant of the states**: numbers at most `M`, foldWeight at most `Lc`, values and state within the bounds at
`n`. -/
def Inv (QV : ℕ → V → Prop) (QS : ℕ → S → Prop) (μ : V → ℕ) (c M Lc n : ℕ) (x : FSt V S) : Prop :=
  (∀ y ∈ x.1, y ≤ M) ∧
  (∀ f ∈ x.2.1, f.1 ≤ M ∧ (∀ y ∈ f.2.1, y ≤ M) ∧ f.2.1.length ≤ 3 ∧ f.2.2.1 ≤ M ∧ ∀ v ∈ f.2.2.2, QV n v) ∧
  (∀ v ∈ x.2.2.1, QV n v) ∧ QS n x.2.2.2 ∧ foldWeight x ≤ Lc ∧ totalμ μ x ≤ 2 * c * n

variable {A} {QV : ℕ → V → Prop} {QS : ℕ → S → Prop} {μ : V → ℕ} {c : ℕ}

theorem Inv.mono {M Lc n : ℕ} (G : A.FoldGood M QV QS μ c) {x : FSt V S} (h : Inv QV QS μ c M Lc n x) :
    Inv QV QS μ c M Lc (n + 1) x := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  refine ⟨h1, fun f hf => ?_, fun v hv => G.monoV _ _ (h3 v hv), G.monoS _ _ h4, h5, ?_⟩
  swap; · have : 2 * c * n ≤ 2 * c * (n + 1) := Nat.mul_le_mul_left _ (by omega)
          omega
  obtain ⟨a, b, c, d, e⟩ := h2 f hf
  exact ⟨a, b, c, d, fun v hv => G.monoV _ _ (e v hv)⟩

theorem getD_le_of {l : List ℕ} {M : ℕ} (h : ∀ y ∈ l, y ≤ M) (j : ℕ) : l.getD j 0 ≤ M := by
  rw [List.getD_eq_getElem?_getD]
  rcases e : l[j]? with _ | y
  · simp
  · exact h y (List.mem_of_getElem? e)

theorem mem_drop_le {l : List ℕ} {M : ℕ} (h : ∀ y ∈ l, y ≤ M) (k : ℕ) : ∀ y ∈ l.drop k, y ≤ M :=
  fun y hy => h y (List.mem_of_mem_drop hy)

theorem sum_map_le_of_mem {α : Type} (f : α → ℕ) {l : List α} {a : α} (h : a ∈ l) : f a ≤ (l.map f).sum :=
  List.le_sum_of_mem (List.mem_map_of_mem h)

/-- **The invariant is kept by a step**, with one more rule applied. -/
theorem inv_step {M Lc n : ℕ} (G : A.FoldGood M QV QS μ c) (hM : 1 ≤ M) {x : FSt V S}
    (h : Inv QV QS μ c M Lc n x) : Inv QV QS μ c M Lc (n + 1) (A.tokStep x) := by
  have hmono := Inv.mono G h
  obtain ⟨r, stk, p, st⟩ := x
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  have hc : 2 * c * (n + 1) = 2 * c * n + 2 * c := by ring
  unfold tokStep
  by_cases hp : p.isSome
  · obtain ⟨v, rfl⟩ := Option.isSome_iff_exists.1 hp
    rcases stk with _ | ⟨f, stk⟩
    · simpa using hmono
    · have hf := h2 f (List.mem_cons_self ..)
      simp only [Option.isSome_some, if_true, List.isEmpty_cons, Bool.false_eq_true, if_false, List.headD_cons,
        List.tail_cons, Option.getD_some]
      refine ⟨h1, fun g hg => ?_, by simp, G.monoS _ _ h4, ?_, ?_⟩
      · rcases List.mem_cons.1 hg with rfl | hg
        · refine ⟨hf.1, hf.2.1, hf.2.2.1, (Nat.sub_le _ _).trans hf.2.2.2.1, fun w hw => ?_⟩
          rcases List.mem_append.1 hw with hw | hw
          · exact G.monoV _ _ (hf.2.2.2.2 w hw)
          · rw [List.mem_singleton] at hw; subst hw; exact G.monoV _ _ (h3 _ rfl)
        · obtain ⟨a, b, c, d, e⟩ := h2 g (List.mem_cons_of_mem _ hg)
          exact ⟨a, b, c, d, fun w hw => G.monoV _ _ (e w hw)⟩
      · simp only [foldWeight, List.map_cons, List.sum_cons, List.length_append, List.length_singleton,
          Option.isSome_some, Option.isSome_none, if_true, Bool.false_eq_true, if_false] at h5 ⊢
        omega
      · simp only [totalμ, List.map_cons, List.sum_cons, List.map_append, List.sum_append, List.map_singleton,
          List.sum_singleton, Option.map_some, Option.map_none, Option.getD_some, Option.getD_none, List.map_nil,
          List.sum_nil] at h6 ⊢
        omega
  · have hpn : p = none := Option.not_isSome_iff_eq_none.1 hp
    subst hpn
    simp only [Option.isSome_none, Bool.false_eq_true, if_false]
    split_ifs with hcl
    · -- close the last open node
      rcases stk with _ | ⟨f, stk⟩
      · simp at hcl
      · have hf := h2 f (List.mem_cons_self ..)
        simp only [List.headD_cons, List.tail_cons]
        have hfin : QV (n + 1) (A.finish f st).1 ∧ QS (n + 1) (A.finish f st).2 := by
          unfold finish
          split_ifs
          · exact G.eq _ _ _ hf.2.2.2.2 h4
          · refine G.cross _ _ _ _ (getD_le_of hf.2.1 0) (getD_le_of hf.2.1 1) ?_ h4
            cases hd : f.2.2.2 with
            | nil => exact G.v₀ n
            | cons w ws => exact hf.2.2.2.2 w (by rw [hd]; exact List.mem_cons_self ..)
        have hμ : μ (A.finish f st).1 ≤ (f.2.2.2.map μ).sum + 2 * c := by
          unfold finish
          split_ifs
          · have := G.μeq n f.2.2.2 st hf.2.2.2.2 h4; omega
          · have hq : QV n (f.2.2.2.headD A.v₀) := by
              cases hd : f.2.2.2 with
              | nil => exact G.v₀ n
              | cons w ws => exact hf.2.2.2.2 w (by rw [hd]; exact List.mem_cons_self ..)
            refine (G.μcross n _ _ _ hq h4).trans ?_
            cases hd : f.2.2.2 with
            | nil => have := G.μv₀; simp; omega
            | cons w ws => simp only [List.headD_cons, List.map_cons, List.sum_cons]; omega
        refine ⟨h1, fun g hg => ?_, fun w hw => by simp at hw; subst hw; exact hfin.1, hfin.2, ?_, ?_⟩
        · obtain ⟨a, b, c, d, e⟩ := h2 g (List.mem_cons_of_mem _ hg)
          exact ⟨a, b, c, d, fun w hw => G.monoV _ _ (e w hw)⟩
        · simp only [foldWeight, List.map_cons, List.sum_cons, Option.isSome_some, Option.isSome_none, if_true,
            Bool.false_eq_true, if_false] at h5 ⊢
          omega
        · simp only [totalμ, List.map_cons, List.sum_cons, Option.map_some, Option.map_none, Option.getD_some,
            Option.getD_none] at h6 ⊢
          omega
    · -- the first token of the next node
      unfold header
      simp only
      have hne : ∀ t, r.headD 4 = t → t ≠ 4 → 1 ≤ r.length := by
        intro t ht h4'; cases r with
        | nil => simp at ht; omega
        | cons _ _ => simp
      have hw : ∀ k, 1 ≤ k → 1 ≤ r.length → (r.drop k).length + 1 ≤ r.length := by
        intro k hk hl; rw [List.length_drop]; omega
      split_ifs with t0 t1 t2 t3
      · have hl := hne 0 t0 (by omega)
        refine ⟨mem_drop_le h1 2, fun g hg => ?_, by simp, G.monoS _ _ h4, ?_, ?_⟩
        · rcases List.mem_cons.1 hg with rfl | hg
          · exact ⟨by omega, by simp, by simp, getD_le_of h1 1, by simp⟩
          · exact hmono.2.1 g hg
        · have := hw 2 (by omega) hl
          simp only [foldWeight, List.map_cons, List.sum_cons, List.length_nil, Option.isSome_none, Bool.false_eq_true,
            if_false] at h5 ⊢
          omega
        · simp only [totalμ, List.map_cons, List.sum_cons, List.map_nil, List.sum_nil, Option.map_none,
            Option.getD_none] at h6 ⊢
          omega
      · have hl := hne 1 t1 (by omega)
        refine ⟨mem_drop_le h1 4, fun g hg => ?_, by simp, G.monoS _ _ h4, ?_, ?_⟩
        · rcases List.mem_cons.1 hg with rfl | hg
          · refine ⟨hM, fun y hy => ?_, by simp, hM, by simp⟩
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
            rcases hy with rfl | rfl | rfl <;> exact getD_le_of h1 _
          · exact hmono.2.1 g hg
        · have := hw 4 (by omega) hl
          simp only [foldWeight, List.map_cons, List.sum_cons, List.length_nil, Option.isSome_none, Bool.false_eq_true,
            if_false] at h5 ⊢
          omega
        · simp only [totalμ, List.map_cons, List.sum_cons, List.map_nil, List.sum_nil, Option.map_none,
            Option.getD_none] at h6 ⊢
          omega
      · have hl := hne 2 t2 (by omega)
        have hro := G.readout n (r.getD 1 0, r.getD 2 0, r.getD 3 0, r.getD 4 0) st (getD_le_of h1 1)
          (getD_le_of h1 2) (getD_le_of h1 3) (getD_le_of h1 4) h4
        have hμ := G.μreadout (r.getD 1 0, r.getD 2 0, r.getD 3 0, r.getD 4 0) st
        refine ⟨mem_drop_le h1 5, hmono.2.1, fun w hw => by simp at hw; subst hw; exact hro.1, hro.2, ?_, ?_⟩
        · have := hw 5 (by omega) hl
          simp only [foldWeight, Option.isSome_some, Option.isSome_none, if_true, Bool.false_eq_true, if_false] at h5 ⊢
          omega
        · simp only [totalμ, Option.map_some, Option.map_none, Option.getD_some, Option.getD_none] at h6 ⊢
          omega
      · have hl := hne 3 t3 (by omega)
        have hco := G.corner n (r.getD 1 0) st (getD_le_of h1 1) h4
        have hμ := G.μcorner (r.getD 1 0) st
        refine ⟨mem_drop_le h1 2, hmono.2.1, fun w hw => by simp at hw; subst hw; exact hco.1, hco.2, ?_, ?_⟩
        · have := hw 2 (by omega) hl
          simp only [foldWeight, Option.isSome_some, Option.isSome_none, if_true, Bool.false_eq_true, if_false] at h5 ⊢
          omega
        · simp only [totalμ, Option.map_some, Option.map_none, Option.getD_some, Option.getD_none] at h6 ⊢
          omega
      · exact hmono

/-- The invariant holds along the steps. -/
theorem inv_iterate {M Lc : ℕ} (G : A.FoldGood M QV QS μ c) (hM : 1 ≤ M) {x : FSt V S} (h : Inv QV QS μ c M Lc 0 x) :
    ∀ k, Inv QV QS μ c M Lc k (A.tokStep^[k] x)
  | 0 => h
  | k + 1 => by
      rw [Function.iterate_succ_apply']
      exact inv_step G hM (inv_iterate G hM h k)

/-! ## Bits of the states -/

/-- **The bound of the bits of a state** from the bound `M` of its numbers, its foldWeight `Lc` and the bound `B` of the
bits of its values and state. -/
def foldStateBound (M Lc B : ℕ) : ℕ :=
  2 * (2 * (Lc * (Nat.size M + 1) + 1)) + 1 +
    (2 * (2 * (Lc * (16 * (Nat.size M + 1) + 2 * (Lc * (B + 1) + 1) + 8 + 1) + 1)) + 1 + (2 * (B + 1) + 1 + B))

theorem natSize_le' {x M : ℕ} (h : x ≤ M) : NB.size x ≤ Nat.size M := by
  rw [natBitEncoding_size_eq_natSize]; exact Nat.size_le_size h

theorem lnb_size_le {l : List ℕ} {M : ℕ} (h : ∀ y ∈ l, y ≤ M) :
    LNB.size l ≤ 2 * (l.length * (Nat.size M + 1) + 1) :=
  listBitEncoding_size_le natBitEncoding l _ fun y hy => natSize_le' (h y hy)

theorem length_le_sum_succ : ∀ stk : List (FoldFrame V), stk.length ≤ (stk.map fun f => f.2.2.2.length + 1).sum
  | [] => le_refl _
  | f :: stk => by
      have := length_le_sum_succ stk
      simp only [List.length_cons, List.map_cons, List.sum_cons]; omega

/-- **The bits of a state of the invariant**, with the values and state of at most `B` bits. -/
theorem size_le {M Lc n B : ℕ} {x : FSt V S} (h : Inv QV QS μ c M Lc n x)
    (hV' : ∀ v, QV n v → μ v ≤ 2 * c * n → eV.size v ≤ B)
    (hS : ∀ s, QS n s → eS.size s ≤ B) : (fstBits eV eS).size x ≤ foldStateBound M Lc B := by
  obtain ⟨r, stk, p, st⟩ := x
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  dsimp only at h1 h2 h3 h4 h5 h6
  have hV : ∀ v, (v ∈ p ∨ ∃ f ∈ stk, v ∈ f.2.2.2) → QV n v → eV.size v ≤ B := by
    intro v hv hq
    refine hV' v hq (le_trans ?_ h6)
    unfold totalμ
    rcases hv with hv | ⟨f, hf, hv⟩
    · simp at hv; subst hv; simp
    · have := (sum_map_le_of_mem μ hv).trans (sum_map_le_of_mem (fun f : FoldFrame V => (f.2.2.2.map μ).sum) hf)
      simp only at this ⊢
      omega
  simp only [foldWeight] at h5
  have hr : r.length ≤ Lc := by omega
  have hsl : stk.length ≤ Lc := by
    have := length_le_sum_succ stk
    omega
  have hdone : ∀ f ∈ stk, f.2.2.2.length ≤ Lc := by
    intro f hf
    have : f.2.2.2.length + 1 ≤ (stk.map fun f => f.2.2.2.length + 1).sum :=
      List.le_sum_of_mem (List.mem_map_of_mem hf)
    omega
  have hR := lnb_size_le h1
  have hF : ∀ f ∈ stk, (foldFrameBits eV).size f ≤ 16 * (Nat.size M + 1) + 2 * (Lc * (B + 1) + 1) + 8 := by
    intro f hf
    obtain ⟨a, b, c, d, e⟩ := h2 f hf
    have ha := natSize_le' a
    have hb := lnb_size_le b
    have hd := natSize_le' d
    have he := listBitEncoding_size_le eV f.2.2.2 B fun v hv => hV v (Or.inr ⟨f, hf, hv⟩) (e v hv)
    have hl := hdone f hf
    simp only [foldFrameBits, prodBitEncoding_size]
    have : f.2.1.length * (Nat.size M + 1) ≤ 3 * (Nat.size M + 1) := Nat.mul_le_mul_right _ c
    have : f.2.2.2.length * (B + 1) ≤ Lc * (B + 1) := Nat.mul_le_mul_right _ hl
    omega
  have hStk := listBitEncoding_size_le (foldFrameBits eV) stk _ hF
  have hP : (optionBitEncoding eV).size p ≤ B + 1 := by
    cases p with
    | none => simp
    | some v => simp only [optionBitEncoding_size_some]; have := hV v (Or.inl rfl) (h3 v rfl); omega
  have hSt := hS st h4
  simp only [fstBits, prodBitEncoding_size, foldStateBound]
  have : r.length * (Nat.size M + 1) ≤ Lc * (Nat.size M + 1) := Nat.mul_le_mul_right _ hr
  have : stk.length * (16 * (Nat.size M + 1) + 2 * (Lc * (B + 1) + 1) + 8 + 1) ≤
      Lc * (16 * (Nat.size M + 1) + 2 * (Lc * (B + 1) + 1) + 8 + 1) := Nat.mul_le_mul_right _ hsl
  omega

end FoldAlg

end SymPlGH.Paper.Section14Record
