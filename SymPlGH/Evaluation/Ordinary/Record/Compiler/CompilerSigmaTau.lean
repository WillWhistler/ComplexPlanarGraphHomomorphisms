module

public import SymPlGH.Evaluation.Ordinary.Record.Compiler.CompilerWalkFacts
public import SymPlGH.Evaluation.Ordinary.Record.Compiler.CompilerOrient
public import Mathlib.Dynamics.PeriodicPts.Lemmas

/-!
# The two matchings of the odd legs of a walk

Lemma 17.9 (pair consecutive odd legs at each vertex; the
odd lines form paths and circles).

On a valid walk whose off-tree legs come in pairs (`LegsPaired`): the edge mate `tauN` is a
fixed-point-free involution of the positions (`tauN_tauN`, `tauN_ne`), the pairing inside a
vertex (`sigmaPart`) is an involution of the positions where it is defined (`sigmaPart_symm`),
so the field legs are even in number (`even_fieldLegs`) and their consecutive pairing makes
`sigmaN` a fixed-point-free involution (`sigmaN_sigmaN`, `sigmaN_ne`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open SymPlGH.Geometry

variable {steps : List WalkStep}

/-- The off-tree legs come in pairs: every leg has exactly one other leg on its edge. -/
def LegsPaired (steps : List WalkStep) : Prop :=
  ∀ k < steps.length, tagAt steps k = 2 → ∃ k' < steps.length, k' ≠ k ∧ tagAt steps k' = 2 ∧
    edgeAt steps k' = edgeAt steps k ∧
    ∀ j < steps.length, tagAt steps j = 2 → edgeAt steps j = edgeAt steps k → j = k ∨ j = k'

section Tau

variable (hv : ValidWalk steps) (hl : LegsPaired steps)
include hv hl

/-- The matching `τ` is a fixed-point-free involution of the steps. -/
theorem tauN_spec {k : ℕ} (hk : k < steps.length) :
    tauN steps k < steps.length ∧ tauN steps k ≠ k ∧ tauN steps (tauN steps k) = k := by
  rcases tag_cases hv hk with h | h | h
  · obtain ⟨p, hup, hdp, hp, htag, hvert⟩ := upOf_childAt hv hk h
    have ht : tauN steps k = p := by simp [tauN, h, hup]
    rw [ht]
    refine ⟨hp, by omega, ?_⟩
    simp only [tauN, htag, one_ne_zero, ↓reduceIte, hvert]
    exact downInto_childAt hk h
  · obtain ⟨hup, hd0, hdk, hdc⟩ := upOf_eq_of_up hv hk h
    have ht : tauN steps k = downInto steps (vertexAt steps k) := by simp [tauN, h]
    rw [ht]
    refine ⟨by omega, by omega, ?_⟩
    simp only [tauN, hd0, ↓reduceIte, hdc, hup]
  · obtain ⟨k', hk', hne, ht2, he, huniq⟩ := hl k hk h
    have h1 : tauN steps k = k' := by
      have hn1 : tagAt steps k ≠ 0 := by omega
      have hn2 : tagAt steps k ≠ 1 := by omega
      simp only [tauN, hn1, hn2, ↓reduceIte]
      apply findIdx_range_eq _ hk' (by simp [hne, ht2, he])
      intro j hj
      simp only [decide_eq_false_iff_not, not_and]
      intro hjk hjt hje
      rcases huniq j (by omega) hjt hje with h' | h'
      · exact hjk h'
      · omega
    have h2 : tauN steps k' = k := by
      have hn1 : tagAt steps k' ≠ 0 := by omega
      have hn2 : tagAt steps k' ≠ 1 := by omega
      simp only [tauN, hn1, hn2, ↓reduceIte]
      apply findIdx_range_eq _ hk (by simp [Ne.symm hne, h, he])
      intro j hj
      simp only [decide_eq_false_iff_not, not_and]
      intro hjk hjt hje
      rcases huniq j (by omega) hjt (hje.trans he) with h' | h'
      · omega
      · exact hjk h'
    rw [h1]
    exact ⟨hk', hne, h2⟩

end Tau

section Sigma

variable (hv : ValidWalk steps)
include hv

/-- The up step of a vertex other than the root that appears in the walk. -/
theorem upOf_spec {k : ℕ} (hk : k < steps.length) (h0 : vertexAt steps k ≠ 0) :
    upOf steps (vertexAt steps k) < steps.length ∧
      tagAt steps (upOf steps (vertexAt steps k)) = 1 ∧
      vertexAt steps (upOf steps (vertexAt steps k)) = vertexAt steps k := by
  obtain ⟨d, hdk, hd0, hdc⟩ := down_of_vertexAt hv hk h0
  obtain ⟨p, hup, -, hp, htag, hvert⟩ := upOf_childAt hv (show d < steps.length by omega) hd0
  rw [hdc] at hup hvert
  rw [hup]
  exact ⟨hp, htag, hvert⟩

omit hv in
/-- The `σ` partner of an up step is the first leg of its vertex, if it has one. -/
theorem sigmaPart_up {k : ℕ} (h : tagAt steps k = 1) :
    sigmaPart steps k = if 1 ≤ legCount steps (vertexAt steps k) then
      some (legPos steps (vertexAt steps k) 0) else none := by
  simp [sigmaPart, h]

omit hv in
/-- The `σ` partner of a step that is not up. -/
theorem sigmaPart_leg {k : ℕ} (h : tagAt steps k ≠ 1) :
    sigmaPart steps k =
      if vertexAt steps k = 0 then
        (if legIndex steps k % 2 = 0 then
          (if legIndex steps k + 1 < legCount steps (vertexAt steps k) then
            some (legPos steps (vertexAt steps k) (legIndex steps k + 1)) else none)
         else some (legPos steps (vertexAt steps k) (legIndex steps k - 1)))
      else
        (if legIndex steps k = 0 then some (upOf steps (vertexAt steps k))
         else if legIndex steps k % 2 = 1 then
           (if legIndex steps k + 1 < legCount steps (vertexAt steps k) then
             some (legPos steps (vertexAt steps k) (legIndex steps k + 1)) else none)
         else some (legPos steps (vertexAt steps k) (legIndex steps k - 1))) := by
  simp only [sigmaPart, h, ↓reduceIte]

omit hv in
/-- The pairing at the leg of index `b` of `u`. -/
theorem sigmaPart_legPos {u b : ℕ} (hb : b < legCount steps u) :
    sigmaPart steps (legPos steps u b) =
      if u = 0 then
        (if b % 2 = 0 then
          (if b + 1 < legCount steps u then some (legPos steps u (b + 1)) else none)
         else some (legPos steps u (b - 1)))
      else
        (if b = 0 then some (upOf steps u)
         else if b % 2 = 1 then
           (if b + 1 < legCount steps u then some (legPos steps u (b + 1)) else none)
         else some (legPos steps u (b - 1))) := by
  obtain ⟨-, hvj, hlj, hij⟩ := legPos_spec (steps := steps) hb
  have hjt : tagAt steps (legPos steps u b) ≠ 1 := by simpa [isLegAt] using hlj
  rw [sigmaPart_leg hjt, hvj, hij]

omit hv in
/-- Distinct legs of a vertex have distinct positions. -/
theorem legPos_ne {u a b : ℕ} (ha : a < legCount steps u) (hb : b < legCount steps u)
    (hab : a ≠ b) : legPos steps u a ≠ legPos steps u b := by
  intro e
  have h1 := (legPos_spec (steps := steps) ha).2.2.2
  have h2 := (legPos_spec (steps := steps) hb).2.2.2
  rw [e] at h1
  exact hab (h1.symm.trans h2)

/-- **The pairing inside a vertex is an involution where it is defined.** -/
theorem sigmaPart_spec {k j : ℕ} (hk : k < steps.length) (hj : sigmaPart steps k = some j) :
    j < steps.length ∧ j ≠ k ∧ sigmaPart steps j = some k := by
  by_cases ht : tagAt steps k = 1
  · rw [sigmaPart_up ht] at hj
    split_ifs at hj with hK
    simp only [Option.some.injEq] at hj
    subst hj
    have hK' : 0 < legCount steps (vertexAt steps k) := by omega
    obtain ⟨hjm, -, hlj, -⟩ := legPos_spec (steps := steps) hK'
    have hjt : tagAt steps (legPos steps (vertexAt steps k) 0) ≠ 1 := by simpa [isLegAt] using hlj
    refine ⟨hjm, fun e => by rw [e] at hjt; exact hjt ht, ?_⟩
    rw [sigmaPart_legPos hK']
    simp only [vertexAt_up_ne_zero hv hk ht, ↓reduceIte, (upOf_eq_of_up hv hk ht).1]
  · have hlk : isLegAt steps k = true := by simpa [isLegAt] using ht
    have hiK := legIndex_lt_legCount hk hlk
    have hpos := legPos_legIndex hk hlk
    have h0' : vertexAt steps k ≠ 0 → upOf steps (vertexAt steps k) < steps.length ∧
        tagAt steps (upOf steps (vertexAt steps k)) = 1 ∧
        vertexAt steps (upOf steps (vertexAt steps k)) = vertexAt steps k :=
      fun h0 => upOf_spec hv hk h0
    rw [← hpos] at hj ⊢
    revert hj h0' hiK hpos
    generalize vertexAt steps k = u
    generalize legIndex steps k = i
    intro hj hiK hpos h0'
    rw [sigmaPart_legPos hiK] at hj
    by_cases hu0 : u = 0
    · subst hu0
      simp only [↓reduceIte] at hj
      split_ifs at hj with he hlt
      · simp only [Option.some.injEq] at hj
        subst hj
        refine ⟨(legPos_spec hlt).1, legPos_ne hlt hiK (by omega), ?_⟩
        rw [sigmaPart_legPos hlt]
        simp [show ¬ (i + 1) % 2 = 0 by omega]
      · simp only [Option.some.injEq] at hj
        subst hj
        have hl' : i - 1 < legCount steps 0 := by omega
        refine ⟨(legPos_spec hl').1, legPos_ne hl' hiK (by omega), ?_⟩
        rw [sigmaPart_legPos hl']
        simp [show (i - 1) % 2 = 0 by omega, show i - 1 + 1 = i by omega, hiK]
    · simp only [hu0, ↓reduceIte] at hj
      obtain ⟨hpm, hpt, hpv⟩ := h0' hu0
      split_ifs at hj with hi0 hodd hlt
      · simp only [Option.some.injEq] at hj
        subst hj
        refine ⟨hpm, fun e => ?_, ?_⟩
        · have := (legPos_spec (steps := steps) hiK).2.2.1
          rw [← e] at this
          simp [isLegAt, hpt] at this
        · rw [sigmaPart_up hpt, hpv, hi0]
          simp [show 1 ≤ legCount steps u by omega]
      · simp only [Option.some.injEq] at hj
        subst hj
        refine ⟨(legPos_spec hlt).1, legPos_ne hlt hiK (by omega), ?_⟩
        rw [sigmaPart_legPos hlt]
        simp [hu0, show ¬ (i + 1) % 2 = 1 by omega]
      · simp only [Option.some.injEq] at hj
        subst hj
        have hl' : i - 1 < legCount steps u := by omega
        refine ⟨(legPos_spec hl').1, legPos_ne hl' hiK (by omega), ?_⟩
        rw [sigmaPart_legPos hl']
        simp [hu0, show i - 1 ≠ 0 by omega, show (i - 1) % 2 = 1 by omega,
          show i - 1 + 1 = i by omega, hiK]

end Sigma

/-- A fixed-point-free involution of a finite set has an even number of elements. -/
theorem even_card_of_involution (f : ℕ → ℕ) :
    ∀ (n : ℕ) (s : Finset ℕ), s.card = n → (∀ x ∈ s, f x ∈ s) → (∀ x ∈ s, f (f x) = x) →
      (∀ x ∈ s, f x ≠ x) → Even s.card := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro s hn hmaps hinv hne
    rcases s.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
    · simp
    · have hfa := hmaps a ha
      have hfa' : f a ≠ a := hne a ha
      set s' := (s.erase a).erase (f a) with hs'
      have hcard : s'.card + 2 = s.card := by
        rw [hs', Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hfa', hfa⟩),
          Finset.card_erase_of_mem ha]
        have := Finset.card_pos.mpr ⟨a, ha⟩
        have : 2 ≤ s.card := by
          have h2 : ({a, f a} : Finset ℕ) ⊆ s := by
            intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl <;> assumption
          have := Finset.card_le_card h2
          rw [Finset.card_pair (Ne.symm hfa')] at this
          exact this
        omega
      have hmem : ∀ x ∈ s', x ∈ s ∧ x ≠ a ∧ x ≠ f a := by
        intro x hx
        simp only [hs', Finset.mem_erase] at hx
        exact ⟨hx.2.2, hx.2.1, hx.1⟩
      have he := ih s'.card (by omega) s' rfl
        (fun x hx => by
          obtain ⟨hxs, hxa, hxfa⟩ := hmem x hx
          simp only [hs', Finset.mem_erase]
          refine ⟨fun e => hxa ?_, fun e => hxfa ?_, hmaps x hxs⟩
          · rw [← hinv x hxs, e, hinv a ha]
          · rw [← hinv x hxs, e])
        (fun x hx => hinv x (hmem x hx).1) (fun x hx => hne x (hmem x hx).1)
      rw [← hcard]
      exact he.add (by decide)

section Field

variable (hv : ValidWalk steps) (hl : LegsPaired steps)
include hv hl

/-- A valid walk has an even number of steps. -/
theorem even_length : Even steps.length := by
  have := even_card_of_involution (tauN steps) _ (Finset.range steps.length) rfl
    (fun x hx => Finset.mem_range.mpr (tauN_spec hv hl (Finset.mem_range.mp hx)).1)
    (fun x hx => (tauN_spec hv hl (Finset.mem_range.mp hx)).2.2)
    (fun x hx => (tauN_spec hv hl (Finset.mem_range.mp hx)).2.1)
  simpa using this

/-- **The field legs are even in number.** -/
theorem even_fieldLegs : Even (fieldLegs steps).length := by
  classical
  let dom := (Finset.range steps.length).filter fun k => sigmaPart steps k ≠ none
  have hdom : Even dom.card := by
    refine even_card_of_involution (fun k => (sigmaPart steps k).getD k) _ dom rfl ?_ ?_ ?_
    · intro x hx
      simp only [dom, Finset.mem_filter, Finset.mem_range] at hx
      obtain ⟨j, hj⟩ := Option.ne_none_iff_exists'.mp hx.2
      obtain ⟨hjm, -, hjx⟩ := sigmaPart_spec hv hx.1 hj
      simp [dom, hj, hjm, hjx]
    · intro x hx
      simp only [dom, Finset.mem_filter, Finset.mem_range] at hx
      obtain ⟨j, hj⟩ := Option.ne_none_iff_exists'.mp hx.2
      obtain ⟨-, -, hjx⟩ := sigmaPart_spec hv hx.1 hj
      simp [hj, hjx]
    · intro x hx
      simp only [dom, Finset.mem_filter, Finset.mem_range] at hx
      obtain ⟨j, hj⟩ := Option.ne_none_iff_exists'.mp hx.2
      obtain ⟨-, hjne, -⟩ := sigmaPart_spec hv hx.1 hj
      simp [hj, hjne]
  have hsplit := filter_range_split (fun _ => True) (fun k => sigmaPart steps k ≠ none) steps.length
  have hc : dom.card = ((List.range steps.length).filter fun k => True ∧ sigmaPart steps k ≠ none).length := by
    simp only [dom, true_and]
    rw [← List.toFinset_card_of_nodup ((List.nodup_range).filter _)]
    congr 1; ext x; simp
  have hf : (fieldLegs steps).length =
      ((List.range steps.length).filter fun k => True ∧ ¬ sigmaPart steps k ≠ none).length := by
    unfold fieldLegs; congr 1; apply List.filter_congr; intro x _; simp
  have hall : ((List.range steps.length).filter fun _ => True).length = steps.length := by
    simp
  rw [hall] at hsplit
  rw [hf]
  have heven := even_length hv hl
  have : ((List.range steps.length).filter fun k => True ∧ ¬ sigmaPart steps k ≠ none).length =
      steps.length - dom.card := by rw [hc]; omega
  rw [this]
  have hle : dom.card ≤ steps.length := by rw [hc]; omega
  exact (Nat.even_sub hle).mpr ⟨fun _ => hdom, fun _ => heven⟩

end Field

section SigmaN

variable (hv : ValidWalk steps) (hl : LegsPaired steps)
include hv hl

omit hv hl in
/-- The field legs are the steps without a `σ` partner. -/
theorem mem_fieldLegs {k : ℕ} : k ∈ fieldLegs steps ↔ k < steps.length ∧ sigmaPart steps k = none := by
  simp [fieldLegs]

omit hv hl in
/-- The field legs are distinct. -/
theorem fieldLegs_nodup : (fieldLegs steps).Nodup := (List.nodup_range).filter _

/-- **The completed pairing is a fixed-point-free involution.** -/
theorem sigmaN_spec {k : ℕ} (hk : k < steps.length) :
    sigmaN steps k < steps.length ∧ sigmaN steps k ≠ k ∧ sigmaN steps (sigmaN steps k) = k := by
  cases hs : sigmaPart steps k with
  | some j =>
    obtain ⟨hjm, hjne, hjk⟩ := sigmaPart_spec hv hk hs
    have h1 : sigmaN steps k = j := by simp [sigmaN, hs]
    rw [h1]
    exact ⟨hjm, hjne, by simp [sigmaN, hjk]⟩
  | none =>
    have hmem : k ∈ fieldLegs steps := mem_fieldLegs.mpr ⟨hk, hs⟩
    set l := fieldLegs steps with hlDef
    have hnd : l.Nodup := fieldLegs_nodup
    have heven : Even l.length := even_fieldLegs hv hl
    set i := l.idxOf k with hi
    have hil : i < l.length := List.idxOf_lt_length_of_mem hmem
    have hli : l[i] = k := List.getElem_idxOf hil
    have hpart : ∀ (a : ℕ) (ha : a < l.length), sigmaPart steps l[a] = none ∧ l[a] < steps.length :=
      fun a ha => by
        have := mem_fieldLegs.mp (List.getElem_mem (l := l) ha)
        exact ⟨this.2, this.1⟩
    have hidx : ∀ (a : ℕ) (ha : a < l.length), l.idxOf l[a] = a := fun a ha => hnd.idxOf_getElem a ha
    by_cases he : i % 2 = 0
    · have hi1 : i + 1 < l.length := by
        obtain ⟨r, hr⟩ := heven
        omega
      have h1 : sigmaN steps k = l[i + 1] := by
        simp only [sigmaN, hs, ← hlDef, ← hi, he, ↓reduceIte, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem hi1, Option.getD_some]
      rw [h1]
      refine ⟨(hpart _ hi1).2, fun e => ?_, ?_⟩
      · rw [← hli] at e
        have := hnd.getElem_inj_iff.mp e
        omega
      · simp only [sigmaN, (hpart _ hi1).1, ← hlDef, hidx _ hi1, show ¬ (i + 1) % 2 = 0 by omega,
          ↓reduceIte, Nat.add_sub_cancel, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hil,
          Option.getD_some, hli]
    · have hi1 : i - 1 < l.length := by omega
      have h1 : sigmaN steps k = l[i - 1] := by
        simp only [sigmaN, hs, ← hlDef, ← hi, he, ↓reduceIte, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem hi1, Option.getD_some]
      rw [h1]
      refine ⟨(hpart _ hi1).2, fun e => ?_, ?_⟩
      · rw [← hli] at e
        have := hnd.getElem_inj_iff.mp e
        omega
      · simp only [sigmaN, (hpart _ hi1).1, ← hlDef, hidx _ hi1, show (i - 1) % 2 = 0 by omega,
          ↓reduceIte, show i - 1 + 1 = i by omega, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem hil, Option.getD_some, hli]

end SigmaN

section Orient

open Equiv

/-- An involution of `0, …, m − 1` as a permutation. -/
def involPerm (m : ℕ) (f : ℕ → ℕ) (hf : ∀ k < m, f k < m ∧ f (f k) = k) : Perm (Fin m) where
  toFun x := ⟨f x, (hf x x.isLt).1⟩
  invFun x := ⟨f x, (hf x x.isLt).1⟩
  left_inv x := Fin.ext (hf x x.isLt).2
  right_inv x := Fin.ext (hf x x.isLt).2

/-- Folding `min` from `a` over a list gives a lower bound for `a` and for every element. -/
theorem foldl_min_le (a : ℕ) : ∀ (L : List ℕ), L.foldl min a ≤ a ∧ ∀ x ∈ L, L.foldl min a ≤ x
  | [] => ⟨le_refl _, by simp⟩
  | y :: L => by
    obtain ⟨h1, h2⟩ := foldl_min_le (min a y) L
    refine ⟨h1.trans (min_le_left _ _), fun x hx => ?_⟩
    rcases List.mem_cons.mp hx with rfl | hx
    · exact h1.trans (min_le_right _ _)
    · exact h2 x hx

/-- A common lower bound of `a` and the list bounds the fold of `min`. -/
theorem le_foldl_min (b a : ℕ) (ha : b ≤ a) : ∀ (L : List ℕ), (∀ x ∈ L, b ≤ x) → b ≤ L.foldl min a
  | [], _ => ha
  | y :: L, h => le_foldl_min b (min a y) (le_min ha (h y (by simp))) L
      (fun x hx => h x (List.mem_cons_of_mem _ hx))

/-- The least element of an orbit computed by iterating at most `m` times. -/
theorem foldl_min_orbit {m : ℕ} (ρ : Perm (Fin m)) (r : ℕ → ℕ)
    (hr : ∀ (x : Fin m), r x = ρ x) (x : Fin m) :
    ((List.range m).map fun t => r^[t] x.val).foldl min x.val = (orbitMin ρ x).val := by
  have hiter : ∀ t, r^[t] x = (ρ ^ t) x := by
    intro t
    induction t with
    | zero => rfl
    | succ t ih =>
      rw [Function.iterate_succ_apply', ih, hr, pow_succ', Perm.mul_apply]
  have hcyc : ∀ y : Fin m, ρ.SameCycle x y → y.val ∈ (List.range m).map fun t => r^[t] x := by
    intro y hy
    obtain ⟨n, hn⟩ := hy.exists_nat_pow_eq
    have hper : Function.IsPeriodicPt ρ (orderOf ρ) x := by
      unfold Function.IsPeriodicPt Function.IsFixedPt
      rw [← Perm.coe_pow, pow_orderOf_eq_one]; rfl
    have hpos := Function.minimalPeriod_pos_of_mem_periodicPts ⟨orderOf ρ, orderOf_pos ρ, hper⟩
    have hle := Function.minimalPeriod_le_card (f := ρ) (x := x)
    simp only [Fintype.card_fin] at hle
    refine List.mem_map.mpr ⟨n % Function.minimalPeriod ρ x, List.mem_range.mpr
      (lt_of_lt_of_le (Nat.mod_lt _ hpos) hle), ?_⟩
    rw [hiter, ← hn]
    congr 1
    rw [← Perm.iterate_eq_pow, ← Perm.iterate_eq_pow, Function.iterate_mod_minimalPeriod_eq]
  have hmem : ∀ v ∈ (List.range m).map (fun t => r^[t] x), (orbitMin ρ x).val ≤ v := by
    intro v hv
    obtain ⟨t, -, rfl⟩ := List.mem_map.mp hv
    rw [hiter]
    exact orbitMin_le ρ ⟨(t : ℤ), by rw [zpow_natCast]⟩
  apply le_antisymm
  · exact (foldl_min_le _ _).2 _ (hcyc _ (sameCycle_orbitMin ρ x))
  · exact le_foldl_min _ _ (orbitMin_le ρ (Perm.SameCycle.refl _ _)) _ hmem

variable (hv : ValidWalk steps) (hl : LegsPaired steps)
include hv hl

/-- The completed pairing as a permutation. -/
def sigmaPerm : Perm (Fin steps.length) :=
  involPerm steps.length (sigmaN steps) fun _ hk =>
    ⟨(sigmaN_spec hv hl hk).1, (sigmaN_spec hv hl hk).2.2⟩

/-- The edge mate as a permutation. -/
def tauPerm : Perm (Fin steps.length) :=
  involPerm steps.length (tauN steps) fun _ hk =>
    ⟨(tauN_spec hv hl hk).1, (tauN_spec hv hl hk).2.2⟩

/-- A step is outgoing iff it is oriented forward by the two matchings. -/
theorem outN_eq_orient {k : ℕ} (hk : k < steps.length) :
    outN steps k = orient (sigmaPerm hv hl) (tauPerm hv hl) ⟨k, hk⟩ := by
  have hr : ∀ x : Fin steps.length, rhoN steps x = (tauPerm hv hl * sigmaPerm hv hl) x := fun x => rfl
  have h1 := foldl_min_orbit (tauPerm hv hl * sigmaPerm hv hl) (rhoN steps) hr ⟨k, hk⟩
  have h2 := foldl_min_orbit (tauPerm hv hl * sigmaPerm hv hl) (rhoN steps) hr
    ⟨tauN steps k, (tauN_spec hv hl hk).1⟩
  unfold outN orbitMinN orient
  rw [h1, h2]
  rfl

/-- **The orientation is reversed along an edge.** -/
theorem outN_tauN {k : ℕ} (hk : k < steps.length) :
    outN steps (tauN steps k) = !outN steps k := by
  rw [outN_eq_orient hv hl (tauN_spec hv hl hk).1, outN_eq_orient hv hl hk]
  have := orient_tau (σ := sigmaPerm hv hl) (τ := tauPerm hv hl)
    (fun x => Fin.ext (sigmaN_spec hv hl x.isLt).2.2) (fun x => Fin.ext (tauN_spec hv hl x.isLt).2.2)
    (fun x e => (sigmaN_spec hv hl x.isLt).2.1 (congrArg Fin.val e))
    (fun x e => (tauN_spec hv hl x.isLt).2.1 (congrArg Fin.val e)) ⟨k, hk⟩
  exact this

/-- **The orientation is reversed through a vertex.** -/
theorem outN_sigmaN {k : ℕ} (hk : k < steps.length) :
    outN steps (sigmaN steps k) = !outN steps k := by
  rw [outN_eq_orient hv hl (sigmaN_spec hv hl hk).1, outN_eq_orient hv hl hk]
  have := orient_sigma (σ := sigmaPerm hv hl) (τ := tauPerm hv hl)
    (fun x => Fin.ext (sigmaN_spec hv hl x.isLt).2.2) (fun x => Fin.ext (tauN_spec hv hl x.isLt).2.2)
    (fun x e => (sigmaN_spec hv hl x.isLt).2.1 (congrArg Fin.val e))
    (fun x e => (tauN_spec hv hl x.isLt).2.1 (congrArg Fin.val e)) ⟨k, hk⟩
  exact this

end Orient

end SymPlGH.Evaluation.Ordinary.TypedRecord
