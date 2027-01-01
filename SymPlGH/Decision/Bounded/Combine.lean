module

public import SymPlGH.Decision.Bounded.Stab

/-!
# A bound on the stable interval (Lemma 43.8)

Lemma 43.8, with the sequence `m_{a+1} = g(m_a)` from `m₀ ≥ 6` in place of the lemma's `m_0 = 6`,
`m_{a+1} = 2(g(m_a) + m_a)`. The sum of ranks of the `Q`'s can strictly increase in at most `r` intervals;
until the stability condition first holds, each interval without a strict symmetry increase uses a rank
increase, so the first `j` strict symmetry increases, if present, fit this tree, and one of the first
`r + b + 1` intervals is stable.

`exists_stable_interval`: along `m_a = mseq g m₀ a` (with `m₀ ≥ 6`), some `a ≤ r + b` has both stabilities:
the spans `J_{ij}` of Theorem 43.9 agree at `m_a` and `g(m_a)`, and `stSpaces m_{a+1} ≤ stSpaces m_a`; here `r` is the
total dimension of the endomorphism spaces `End(R̄_i R_j)` and `b = Bounds.treeHeight K (j ↦ m_{r+j+1})` (the height of
the tree of leading monomials, its `j`-th vector counted from zero) for a number `K` of variables holding the real
coordinates of the tuples of unitaries of jointly faithful ordinary readings (`JointRead`).
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Bounded

open CategoryTheory MonoidalCategory MvPolynomial
open SymPlGH.CompactOpening SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Words
open SymPlGH.Decision.Spaces.Sharp SymPlGH.Decision.Spaces.Pair SymPlGH.Decision.Compile.Bal
open SymPlGH.Decision.Spaces.Fibres SymPlGH.Decision.Compile

/-! ### Counting lemmas -/

/-- A monotone function increases strictly at most `f N - f 0` times below `N`. -/
theorem length_filter_strict_le (f : ℕ → ℕ) (hf : Monotone f) :
    ∀ N, ((List.range N).filter fun a => decide (f a < f (a + 1))).length ≤ f N - f 0
  | 0 => by simp
  | N + 1 => by
    have ih := length_filter_strict_le f hf N
    have hN : f N ≥ f 0 := hf (Nat.zero_le N)
    rw [List.range_succ, List.filter_append, List.length_append]
    have hmono : f N ≤ f (N + 1) := hf (Nat.le_succ N)
    by_cases h : f N < f (N + 1)
    · have e : ([N].filter fun a => decide (f a < f (a + 1))).length = 1 := by simp [h]
      rw [e]; omega
    · have e : ([N].filter fun a => decide (f a < f (a + 1))).length = 0 := by simp [h]
      rw [e]; omega

/-- The `j`-th element of a filtered range has exactly `j` filtered predecessors. -/
theorem length_filter_range_getElem (p : ℕ → Bool) :
    ∀ (N j : ℕ) (hj : j < ((List.range N).filter p).length),
      ((List.range ((List.range N).filter p)[j]).filter p).length = j
  | 0, j, hj => by simp at hj
  | N + 1, j, hj => by
    have hsplit : (List.range (N + 1)).filter p = (List.range N).filter p ++ [N].filter p := by
      rw [List.range_succ, List.filter_append]
    by_cases hjN : j < ((List.range N).filter p).length
    · have e : ((List.range (N + 1)).filter p)[j] = ((List.range N).filter p)[j] := by
        simp only [hsplit, List.getElem_append_left hjN]
      rw [e]
      exact length_filter_range_getElem p N j hjN
    · have hlen : ((List.range (N + 1)).filter p).length = ((List.range N).filter p).length +
          ([N].filter p).length := by rw [hsplit, List.length_append]
      have hpN : p N = true := by
        by_contra hpN
        simp [hpN] at hlen
        omega
      have hj' : j = ((List.range N).filter p).length := by
        simp [hpN] at hlen; omega
      have e : ((List.range (N + 1)).filter p)[j] = N := by
        simp only [hsplit]
        rw [List.getElem_append_right (by omega)]
        simp [hpN]
      rw [e, hj']

/-- If every `a < N` failing `p` satisfies `q`, and every initial range up to `N` has at most `R`
    members satisfying `q`, then the `j`-th member of `range N` satisfying `p` is at most `j + R`. -/
theorem getElem_filter_range_le (p q : ℕ → Bool) (N j : ℕ) (hj : j < ((List.range N).filter p).length)
    (hpq : ∀ a < N, p a = false → q a = true) {R : ℕ}
    (hq : ∀ M ≤ N, ((List.range M).filter q).length ≤ R) :
    ((List.range N).filter p)[j] ≤ j + R := by
  set a := ((List.range N).filter p)[j]
  have haN : a < N := List.mem_range.1 (List.mem_of_mem_filter (List.getElem_mem hj))
  have h1 := length_filter_range_getElem p N j hj
  have hsplit := List.length_eq_countP_add_countP p (l := List.range a)
  rw [List.countP_eq_length_filter, h1, List.length_range] at hsplit
  have h2 : List.countP (fun x => decide ¬p x = true) (List.range a) ≤ List.countP q (List.range a) :=
    List.countP_mono_left fun x hx hpx => hpq x ((List.mem_range.1 hx).trans haN) (by simpa using hpx)
  rw [List.countP_eq_length_filter (p := q)] at h2
  have h3 := hq a haN.le
  omega

/-! ### The bound -/

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]
variable {κ : Type} {R : κ → C} {D : Bool → C} {d : MonoidalDagger C}

/-- **One of the first `r + b + 1` intervals is stable for both the spans `J` and the symmetry**
(Lemma 43.8). -/
theorem exists_stable_interval [Fintype κ] (fin : ∀ X Y : C, FiniteDimensional ℂ (X ⟶ Y))
    (dR : Option κ → C) (dw : Word Bool → Word Bool) (pairW : ∀ V, ExactPairing (real D (dw V)) (real D V))
    (hdw : ∀ V, wlen (dw V) = wlen V)
    {Z : CentralLetters D d} {r : 𝟙_ C ⟶ D false ⊗ D true} {s : 𝟙_ C ⟶ D true ⊗ D false} {p : ℕ}
    (Jr : JointRead Z r s p) (hF : FixedTensorsStatement) {K : ℕ}
    (ι : (Σ i, Fin (Jr.n i) × Fin (Jr.n i) × Bool) ↪ Fin K) (g : ℕ → ℕ) (hg : ∀ m, m ≤ g m) {m₀ : ℕ}
    (hm₀ : 6 ≤ m₀) :
    ∃ a ≤ (∑ t : Option κ × Option κ, Module.finrank ℂ (dR t.1 ⊗ rem R t.2 ⟶ dR t.1 ⊗ rem R t.2)) +
        SymPlGH.Decision.Bounds.treeHeight K (fun j => mseq g m₀
          ((∑ t : Option κ × Option κ, Module.finrank ℂ (dR t.1 ⊗ rem R t.2 ⟶ dR t.1 ⊗ rem R t.2)) + (j + 1))),
      (∀ t : Option κ × Option κ, throughSpan (real D) (fun w => wlen w ≤ g (mseq g m₀ a)) (dR t.1 ⊗ rem R t.2) =
          throughSpan (real D) (fun w => wlen w ≤ mseq g m₀ a) (dR t.1 ⊗ rem R t.2)) ∧
        ∀ U V, (stSpaces (d := d) fin r s (mseq g m₀ (a + 1))).S U V ≤
          (stSpaces (d := d) fin r s (mseq g m₀ a)).S U V := by
  classical
  set ms := mseq g m₀ with hms
  set rQ := ∑ t : Option κ × Option κ, Module.finrank ℂ (dR t.1 ⊗ rem R t.2 ⟶ dR t.1 ⊗ rem R t.2)
  set b := SymPlGH.Decision.Bounds.treeHeight K (fun j => ms (rQ + (j + 1)))
  have hmono : Monotone ms := mseq_mono g hg m₀
  let X : Option κ × Option κ → C := fun t => dR t.1 ⊗ rem R t.2
  have : ∀ t, FiniteDimensional ℂ (X t ⟶ X t) := fun t => fin _ _
  let J : ∀ t, ℕ → Submodule ℂ (X t ⟶ X t) := fun t m => throughSpan (real D) (fun w => wlen w ≤ m) (X t)
  have hJmono : ∀ t, Monotone (J t) := fun t m m' hm =>
    throughSpan_mono (real D) (fun w hw => hw.trans hm) (X t)
  let Qs : ℕ → Bool := fun a => decide (∃ t, J t (g (ms a)) ≠ J t (ms a))
  let Ss : ℕ → Bool := fun a => decide (¬ ∀ U V, (stSpaces (d := d) fin r s (ms (a + 1))).S U V ≤
    (stSpaces (d := d) fin r s (ms a)).S U V)
  by_contra hno
  push Not at hno
  have hcover : ∀ a ≤ rQ + b, Qs a = false → Ss a = true := by
    intro a ha hq
    have hq' : ∀ t, J t (g (ms a)) = J t (ms a) := by simpa [Qs] using hq
    obtain ⟨U, V, h⟩ := hno a ha hq'
    simp only [Ss, decide_eq_true_eq]
    exact fun hall => h (hall U V)
  -- at most `rQ` rank increases
  let Dm : ℕ → ℕ := fun a => ∑ t, Module.finrank ℂ (J t (ms a))
  have hDm : Monotone Dm := fun a a' h => Finset.sum_le_sum fun t _ =>
    Submodule.finrank_mono (hJmono t (hmono h))
  have hDmle : ∀ a, Dm a ≤ rQ := fun a => Finset.sum_le_sum fun t _ => Submodule.finrank_le _
  have hQstrict : ∀ a, Qs a = true → Dm a < Dm (a + 1) := by
    intro a ha
    have ha' : ∃ t, J t (g (ms a)) ≠ J t (ms a) := of_decide_eq_true ha
    obtain ⟨t, ht⟩ := ha'
    have hlt : J t (ms a) < J t (ms (a + 1)) :=
      lt_of_le_of_ne (hJmono t (hg _)) (Ne.symm ht)
    exact Finset.sum_lt_sum (fun t' _ => Submodule.finrank_mono (hJmono t' (hmono (Nat.le_succ a))))
      ⟨t, Finset.mem_univ _, Submodule.finrank_lt_finrank_of_lt hlt⟩
  have hQcount : ∀ M, ((List.range M).filter Qs).length ≤ rQ := by
    intro M
    have h1 := length_filter_strict_le Dm hDm M
    have h2 : List.countP Qs (List.range M) ≤ List.countP (fun a => decide (Dm a < Dm (a + 1))) (List.range M) :=
      List.countP_mono_left fun a _ ha => by simpa using hQstrict a ha
    rw [List.countP_eq_length_filter, List.countP_eq_length_filter] at h2
    have := hDmle M
    omega
  -- fewer than `b` symmetry increases
  set N := rQ + b + 1
  let SI := (List.range N).filter Ss
  let S' : ℕ → Set (Fin K → ℝ) := fun a =>
    {x | ∃ u : ∀ i, Matrix (Fin (Jr.n i)) (Fin (Jr.n i)) ℂ, (∀ i, u i ∈ Matrix.unitaryGroup (Fin (Jr.n i)) ℂ) ∧
      FixAt fin Jr (ms a) u ∧ x = jcoords Jr ι u}
  have hS' : Antitone S' := fun a a' h x ⟨u, hu, hfx, hx⟩ => ⟨u, hu, fixAt_anti fin Jr (hmono h) hfx, hx⟩
  have hSI : SI.length < b := by
    refine length_lt_treeHeight_of_witnesses S' hS' (fun j => ms (rQ + j)) SI
      ((List.pairwise_lt_range).filter _) fun j hj => ?_
    set a := SI[j]
    have haN : a < N := List.mem_range.1 (List.mem_of_mem_filter (List.getElem_mem hj))
    have hSa : Ss a = true := List.of_mem_filter (List.getElem_mem hj)
    have hstrict : ¬ ∀ U V, (stSpaces (d := d) fin r s (ms (a + 1))).S U V ≤
        (stSpaces (d := d) fin r s (ms a)).S U V := by simpa [Ss] using hSa
    have hm6 : 6 ≤ ms a := hm₀.trans (hmono (Nat.zero_le a))
    obtain ⟨P, hdeg, hvan, u, hu, hfx, hPu⟩ := exists_witness fin Jr ι hF dw pairW hdw hm6 hstrict
    have hidx : a ≤ j + rQ := getElem_filter_range_le Ss Qs N j hj
      (fun a' ha' hs => by
        by_contra hq
        have := hcover a' (by omega) (by simpa using hq)
        rw [this] at hs; exact Bool.noConfusion hs)
      (fun M _ => hQcount M)
    refine ⟨P, hdeg.trans (hmono (by omega)), ?_, jcoords Jr ι u, ⟨u, hu, hfx, rfl⟩, hPu⟩
    rintro x ⟨u', hu', hfx', rfl⟩
    exact hvan u' hu' hfx'
  -- every index below `N` is a rank or a symmetry increase
  have htotal := List.length_eq_countP_add_countP Ss (l := List.range N)
  rw [List.length_range, List.countP_eq_length_filter] at htotal
  have hnot : List.countP (fun a => decide ¬Ss a = true) (List.range N) ≤ List.countP Qs (List.range N) :=
    List.countP_mono_left fun a ha hs => by
      by_contra hq
      have := hcover a (by have := List.mem_range.1 ha; omega) (by simpa using hq)
      simp [this] at hs
  rw [List.countP_eq_length_filter (p := Qs)] at hnot
  have hQN := hQcount N
  have hSIdef : SI.length = ((List.range N).filter Ss).length := rfl
  have hNdef : N = rQ + b + 1 := rfl
  omega

end SymPlGH.Decision.Bounded
