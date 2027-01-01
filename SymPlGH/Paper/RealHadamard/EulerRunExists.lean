module

public import SymPlGH.Paper.RealHadamard.PrefixSumsCode

/-!
# A run of the Euler reduction can be found greedily

On a plane multigraph with a proper shore assignment and all degrees even, the current graph
of every initial segment of the reduction has the same three properties, so as long as a
vertex is present some step is legal (Euler's formula, `exists_degree_lt_four`). Every step
removes a vertex or two edge occurrences, so a run has at most `|V| + |E|` steps.

The legality of a coded step is decided from the codes (`codeLegal`), and the greedy run
appends, `|V| + |E|` times, the first legal step of a fixed list of candidate steps
(`greedyRun`). On a plane bipartite graph code with all degrees even, the greedy run is the
code of a legal run that removes every vertex (`greedyRun_spec`).
-/

@[expose] public section

namespace SymPlGH.Paper.RealHadamard

open PlanarCounting.Statement SymPlGH.Paper.Example

section Invariants

variable {V' E' : Type} {G' : MultiGraph V' E'}

/-- Planarity, the proper shore assignment and even degrees pass to the current graph of a
segment. -/
theorem EulerSegment.invariants [Fintype V'] [DecidableEq V'] [Fintype E'] {V E : Type}
    {G : MultiGraph V E} {ι : V' → V} {r c : ℕ} (h : EulerSegment G' G ι r c) :
    ∀ [Fintype V] [DecidableEq V] [Fintype E] (side : V → Bool), G.IsPlane → G.ProperSide side →
      (∀ v, Even (degree G v)) →
        G'.IsPlane ∧ G'.ProperSide (fun x => side (ι x)) ∧ ∀ v, Even (degree G' v) := by
  induction h with
  | refl =>
    intro _ _ _ side hp hs he
    exact ⟨hp, hs, fun v => by convert he v⟩
  | parallel G e f hef hsame _ ih =>
    intro _ _ _ side hp hs he
    classical
    exact ih side (isPlane_deleteTwo hp e f) (fun x => hs x.1) (fun w => by
      have h := he w
      rw [degree_deleteTwo G hef hsame w] at h
      exact (Nat.even_add.mp h).mpr (even_two_mul _))
  | isolated G z hz _ ih =>
    intro _ _ _ side hp hs he
    classical
    exact ih (fun x => side x.1) (isPlane_deleteVertex hp z hz) (fun e => hs e) (fun w => by
      rw [degree_deleteVertex]
      exact he w.1)
  | degreeTwo G z u v e₁ e₂ h₁ h₂ hinc hu hv huv _ ih =>
    intro _ _ _ side hp hs he
    classical
    refine ih (fun x => side x.1) (isPlane_mergeAt hp h₁ h₂ hinc hu hv huv)
      (properSide_mergeAt hs h₁ h₂ hinc hu huv) (fun w => ?_)
    have hw := degree_mergeAt G h₁ h₂ hinc hu hv huv w
    by_cases hwu : w.1 = u
    · rw [ite_eq_left hwu, ite_eq_left hwu] at hw
      have : Even (degree (mergeAt G hinc hu huv) w + 2) := by
        rw [hw]; exact (he w.1).add (he v)
      exact (Nat.even_add.mp this).mpr even_two
    · rw [ite_eq_right hwu, ite_eq_right hwu, add_zero, add_zero] at hw
      rw [hw]
      exact he w.1

/-- On a nonempty plane graph with a proper shore assignment and even degrees, one of the
three rules applies. -/
theorem exists_rule [Fintype V'] [DecidableEq V'] [Fintype E'] [DecidableEq E'] [Nonempty V']
    (hp : G'.IsPlane) {side : V' → Bool} (hs : G'.ProperSide side)
    (he : ∀ v, Even (degree G' v)) :
    (∃ e f, e ≠ f ∧ Joins G' f (G'.src e) (G'.dst e)) ∨
      (∃ z, ∀ e, G'.src e ≠ z ∧ G'.dst e ≠ z) ∨
      ∃ (z u v : V') (e₁ e₂ : E'), Joins G' e₁ z u ∧ Joins G' e₂ z v ∧
        (∀ e, (G'.src e = z ∨ G'.dst e = z) → e = e₁ ∨ e = e₂) ∧ u ≠ z ∧ v ≠ z ∧ u ≠ v := by
  by_cases hpar : ∃ e f, e ≠ f ∧ Joins G' f (G'.src e) (G'.dst e)
  · exact Or.inl hpar
  by_cases hiso : ∃ z, degree G' z = 0
  · obtain ⟨z, hz⟩ := hiso
    exact Or.inr (Or.inl ⟨z, (degree_eq_zero_iff G' z).mp hz⟩)
  push Not at hpar hiso
  have hdeg : ∀ v, 2 ≤ degree G' v := by
    intro v
    obtain ⟨k, hk⟩ := he v
    have := hiso v
    omega
  obtain ⟨z, hz⟩ := exists_degree_lt_four hp hs (fun e f hef => hpar e f hef) hdeg
  have hz2 : degree G' z = 2 := by
    obtain ⟨k, hk⟩ := he z
    have := hdeg z
    omega
  obtain ⟨u, v, e₁, e₂, h₁, h₂, hinc, hu, hv, huv⟩ :=
    exists_degreeTwo_data hs (fun e f hef => hpar e f hef) hz2
  exact Or.inr (Or.inr ⟨z, u, v, e₁, e₂, h₁, h₂, hinc, hu, hv, huv⟩)

end Invariants

section Transfer

variable {V E : Type} [DecidableEq V] [DecidableEq E] {G : MultiGraph V E} {S : FlatState V E}
  {V' E' : Type} {G' : MultiGraph V' E'} {ι : V' → V} {κ : E' → E}

omit [DecidableEq V] [DecidableEq E] in
theorem Represents.flat_joins (hR : Represents G S G' ι κ) {e : E'} {x y : V'}
    (h : Joins G' e x y) : S.Joins G (κ e) (ι x) (ι y) := by
  unfold FlatState.Joins
  rw [← hR.src_eq, ← hR.dst_eq]
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨by rw [h1], by rw [h2]⟩
  · exact Or.inr ⟨by rw [h1], by rw [h2]⟩

omit [DecidableEq V] [DecidableEq E] in
theorem Represents.legal_parallel (hR : Represents G S G' ι κ) {e f : E'} (hef : e ≠ f)
    (hsame : Joins G' f (G'.src e) (G'.dst e)) : S.Legal G (.parallel (κ e) (κ f)) := by
  refine ⟨hR.emem e, hR.emem f, fun h => hef (hR.einj h), ?_⟩
  have := hR.flat_joins hsame
  rwa [hR.src_eq, hR.dst_eq] at this

omit [DecidableEq V] [DecidableEq E] in
theorem Represents.legal_isolated (hR : Represents G S G' ι κ) {z : V'}
    (hz : ∀ e, G'.src e ≠ z ∧ G'.dst e ≠ z) : S.Legal G (.isolated (ι z)) := by
  refine ⟨hR.vmem z, fun e he => ?_⟩
  obtain ⟨e', rfl⟩ := hR.esurj e he
  rw [← hR.src_eq, ← hR.dst_eq]
  exact ⟨fun h => (hz e').1 (hR.vinj h), fun h => (hz e').2 (hR.vinj h)⟩

omit [DecidableEq V] [DecidableEq E] in
theorem Represents.legal_degreeTwo (hR : Represents G S G' ι κ) {z u v : V'} {e₁ e₂ : E'}
    (h₁ : Joins G' e₁ z u) (h₂ : Joins G' e₂ z v)
    (hinc : ∀ e, (G'.src e = z ∨ G'.dst e = z) → e = e₁ ∨ e = e₂)
    (hu : u ≠ z) (hv : v ≠ z) (huv : u ≠ v) :
    S.Legal G (.degreeTwo (ι z) (ι u) (ι v) (κ e₁) (κ e₂)) := by
  refine ⟨hR.vmem z, hR.vmem u, hR.vmem v, hR.emem e₁, hR.emem e₂, hR.flat_joins h₁,
    hR.flat_joins h₂, fun e he hze => ?_, fun h => hu (hR.vinj h), fun h => hv (hR.vinj h),
    fun h => huv (hR.vinj h)⟩
  obtain ⟨e', rfl⟩ := hR.esurj e he
  rw [← hR.src_eq, ← hR.dst_eq] at hze
  have := hinc e' (by
    rcases hze with h | h
    · exact Or.inl (hR.vinj h)
    · exact Or.inr (hR.vinj h))
  rcases this with h | h
  · exact Or.inl (by rw [h])
  · exact Or.inr (by rw [h])

/-- **While a vertex is present, some step is legal**, on a plane graph with a proper shore
assignment and even degrees. -/
theorem FlatState.LegalRun.exists_legal [Fintype V] [Fintype E] (hp : G.IsPlane)
    {side : V → Bool} (hs : G.ProperSide side) (he : ∀ v, Even (degree G v))
    {ss : List (EulerStep V E)} (hss : FlatState.LegalRun G FlatState.initial ss)
    (hne : (FlatState.initial.run ss : FlatState V E).alive.Nonempty) :
    ∃ t, (FlatState.initial.run ss : FlatState V E).Legal G t := by
  obtain ⟨V', E', G', ι, κ, hseg, hR⟩ := hss.exists_segment
  classical
  have : Fintype V' := Fintype.ofInjective ι hR.vinj
  have : Fintype E' := Fintype.ofInjective κ hR.einj
  obtain ⟨hp', hs', he'⟩ := hseg.invariants side hp hs he
  obtain ⟨y, hy⟩ := hne
  obtain ⟨x, -⟩ := hR.vsurj y hy
  have : Nonempty V' := ⟨x⟩
  rcases exists_rule hp' hs' he' with ⟨e, f, hef, hsame⟩ | ⟨z, hz⟩ |
      ⟨z, u, v, e₁, e₂, h₁, h₂, hinc, hu, hv, huv⟩
  · exact ⟨_, hR.legal_parallel hef hsame⟩
  · exact ⟨_, hR.legal_isolated hz⟩
  · exact ⟨_, hR.legal_degreeTwo h₁ h₂ hinc hu hv huv⟩

end Transfer

section Measure

variable {V E : Type} [Fintype E] [DecidableEq V] [DecidableEq E] {G : MultiGraph V E}

/-- The number of present vertices and remaining edge occurrences. -/
def FlatState.measure (S : FlatState V E) : ℕ :=
  S.alive.card + (Finset.univ.filter fun e => e ∉ S.gone).card

theorem FlatState.Legal.measure_lt {S : FlatState V E} {t : EulerStep V E} (h : S.Legal G t) :
    (S.next t).measure < S.measure := by
  have hrem : ∀ e f : E, (Finset.univ.filter fun x => x ∉ insert e (insert f S.gone)) ⊆
      Finset.univ.filter fun x => x ∉ S.gone := by
    intro e f x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      not_or] at hx ⊢
    exact hx.2.2
  cases t with
  | parallel e f =>
    obtain ⟨he, -, -, -⟩ := h
    have hsub : (Finset.univ.filter fun x => x ∉ insert e (insert f S.gone)) ⊂
        Finset.univ.filter fun x => x ∉ S.gone := by
      refine (Finset.ssubset_iff_of_subset (hrem e f)).mpr ⟨e, ?_, ?_⟩
      · simpa using he
      · simp
    simp only [FlatState.measure, FlatState.next]
    exact Nat.add_lt_add_left (Finset.card_lt_card hsub) _
  | isolated z =>
    obtain ⟨hz, -⟩ := h
    simp only [FlatState.measure, FlatState.next]
    exact Nat.add_lt_add_right (Finset.card_erase_lt_of_mem hz) _
  | degreeTwo z u v e₁ e₂ =>
    obtain ⟨hz, -⟩ := h
    simp only [FlatState.measure, FlatState.next]
    exact Nat.add_lt_add_of_lt_of_le
      (lt_of_le_of_lt Finset.card_erase_le (Finset.card_erase_lt_of_mem hz))
      (Finset.card_le_card (hrem e₁ e₂))

/-- A legal run has at most as many steps as the measure of its start. -/
theorem FlatState.LegalRun.length_add_measure_le :
    ∀ {S : FlatState V E} {ss : List (EulerStep V E)}, FlatState.LegalRun G S ss →
      ss.length + (S.run ss).measure ≤ S.measure
  | _, [], _ => by simp [FlatState.run]
  | S, t :: ss, h => by
    have := FlatState.LegalRun.length_add_measure_le h.2
    have hlt := h.1.measure_lt
    simp only [List.length_cons, FlatState.run]
    omega

end Measure

section Codes

variable {n m : ℕ}

/-- The vertices removed by one coded step. -/
def stepRemoved (s : StepCode) : List ℕ :=
  if s.1 = 1 then [s.2.1] else if s.1 = 2 then [s.2.1, s.2.2.2.1] else []

/-- The vertices removed by the coded steps. -/
def codeRemoved (codes : List StepCode) : List ℕ := codes.flatMap stepRemoved

theorem FlatState.mem_run_alive (ss : List (EulerStep (Fin n) (Fin m))) :
    ∀ (S : FlatState (Fin n) (Fin m)) (x : Fin n),
      x ∈ (S.run ss).alive ↔ x ∈ S.alive ∧ x.val ∉ codeRemoved (ss.map EulerStep.code) := by
  induction ss with
  | nil => intro S x; simp [FlatState.run, codeRemoved]
  | cons s ss ih =>
    intro S x
    rw [FlatState.run, ih]
    simp only [List.map_cons, codeRemoved, List.flatMap_cons, List.mem_append, not_or] at *
    cases s with
    | parallel e f =>
      simp [FlatState.next, stepRemoved, EulerStep.code]
    | isolated z =>
      simp only [FlatState.next, Finset.mem_erase, stepRemoved, EulerStep.code, ite_true,
        List.mem_singleton, Fin.val_inj]
      tauto
    | degreeTwo z u v e₁ e₂ =>
      simp only [FlatState.next, Finset.mem_erase, stepRemoved, EulerStep.code,
        show ((2 : ℕ) = 1) = False from by decide, ite_false, ite_true, List.mem_cons,
        List.not_mem_nil, or_false, Fin.val_inj]
      tauto

/-- The current source of the edge occurrence `e`, from codes. -/
def codeSrc (edges : List (ℕ × ℕ)) (codes : List StepCode) (e : ℕ) : ℕ :=
  codeRep codes (edges.getD e (0, 0)).1

/-- The current target of the edge occurrence `e`, from codes. -/
def codeDst (edges : List (ℕ × ℕ)) (codes : List StepCode) (e : ℕ) : ℕ :=
  codeRep codes (edges.getD e (0, 0)).2

/-- The edge occurrence `e` joins `x` and `y` in the current graph, from codes. -/
def CodeJoins (edges : List (ℕ × ℕ)) (codes : List StepCode) (e x y : ℕ) : Prop :=
  (codeSrc edges codes e = x ∧ codeDst edges codes e = y) ∨
    (codeSrc edges codes e = y ∧ codeDst edges codes e = x)

/-- The vertex `x` is present after the coded steps. -/
def CodeAlive (n : ℕ) (codes : List StepCode) (x : ℕ) : Prop := x < n ∧ x ∉ codeRemoved codes

/-- The edge occurrence `e` remains after the coded steps. -/
def CodeRemains (m : ℕ) (codes : List StepCode) (e : ℕ) : Prop := e < m ∧ e ∉ codeGone codes

/-- Legality of the coded step `(t, z, u, v, e, f)` after the coded steps `codes`, decided
from codes. Unused entries must be zero. -/
def CodeLegalParts (n : ℕ) (edges : List (ℕ × ℕ)) (codes : List StepCode)
    (t z u v e f : ℕ) : Prop :=
  (t = 0 ∧ z = 0 ∧ u = 0 ∧ v = 0 ∧ CodeRemains edges.length codes e ∧
      CodeRemains edges.length codes f ∧ e ≠ f ∧
      CodeJoins edges codes f (codeSrc edges codes e) (codeDst edges codes e)) ∨
    (t = 1 ∧ u = 0 ∧ v = 0 ∧ e = 0 ∧ f = 0 ∧ CodeAlive n codes z ∧
      ∀ e' < edges.length, CodeRemains edges.length codes e' →
        codeSrc edges codes e' ≠ z ∧ codeDst edges codes e' ≠ z) ∨
    (t = 2 ∧ CodeAlive n codes z ∧ CodeAlive n codes u ∧ CodeAlive n codes v ∧
      CodeRemains edges.length codes e ∧ CodeRemains edges.length codes f ∧
      CodeJoins edges codes e z u ∧ CodeJoins edges codes f z v ∧
      (∀ e' < edges.length, CodeRemains edges.length codes e' →
        (codeSrc edges codes e' = z ∨ codeDst edges codes e' = z) → e' = e ∨ e' = f) ∧
      u ≠ z ∧ v ≠ z ∧ u ≠ v)

/-- Legality of a coded step after the coded steps `codes`. -/
def CodeLegal (n : ℕ) (edges : List (ℕ × ℕ)) (codes : List StepCode) (s : StepCode) : Prop :=
  CodeLegalParts n edges codes s.1 s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2.1 s.2.2.2.2.2

open Classical in
/-- Legality of coded steps is decided by the structured program `legalProgram`; as a
proposition it is given the classical decision procedure. -/
noncomputable instance (n : ℕ) (edges : List (ℕ × ℕ)) (codes : List StepCode) (s : StepCode) :
    Decidable (CodeLegal n edges codes s) :=
  Classical.propDecidable _

end Codes

section Bridge

variable {g : GraphCode} {hg : g.Valid}

theorem codeSrc_eq (ss : List (EulerStep (Fin g.vertices) (Fin g.edges.length)))
    (e : Fin g.edges.length) :
    codeSrc g.edges (ss.map EulerStep.code) e.val =
      ((FlatState.initial.run ss : FlatState _ _).src (g.toGraph hg) e).val := by
  rw [codeSrc, FlatState.src, FlatState.run_rep, List.getD_eq_getElem _ _ e.2]
  rfl

theorem codeDst_eq (ss : List (EulerStep (Fin g.vertices) (Fin g.edges.length)))
    (e : Fin g.edges.length) :
    codeDst g.edges (ss.map EulerStep.code) e.val =
      ((FlatState.initial.run ss : FlatState _ _).dst (g.toGraph hg) e).val := by
  rw [codeDst, FlatState.dst, FlatState.run_rep, List.getD_eq_getElem _ _ e.2]
  rfl

theorem codeRemains_iff (ss : List (EulerStep (Fin g.vertices) (Fin g.edges.length)))
    (e : Fin g.edges.length) :
    CodeRemains g.edges.length (ss.map EulerStep.code) e.val ↔
      e ∉ (FlatState.initial.run ss : FlatState _ _).gone := by
  rw [CodeRemains, FlatState.mem_run_gone]
  simp [FlatState.initial, e.2]

theorem codeAlive_iff (ss : List (EulerStep (Fin g.vertices) (Fin g.edges.length)))
    (x : Fin g.vertices) :
    CodeAlive g.vertices (ss.map EulerStep.code) x.val ↔
      x ∈ (FlatState.initial.run ss : FlatState _ _).alive := by
  rw [CodeAlive, FlatState.mem_run_alive]
  simp [FlatState.initial, x.2]

theorem codeJoins_iff (ss : List (EulerStep (Fin g.vertices) (Fin g.edges.length)))
    (e : Fin g.edges.length) (x y : Fin g.vertices) :
    CodeJoins g.edges (ss.map EulerStep.code) e.val x.val y.val ↔
      (FlatState.initial.run ss : FlatState _ _).Joins (g.toGraph hg) e x y := by
  rw [CodeJoins, codeSrc_eq (hg := hg), codeDst_eq (hg := hg), FlatState.Joins]
  simp only [Fin.val_inj]

/-- Every edge occurrence below the length is a `Fin` value. -/
theorem forall_lt_iff {m : ℕ} (P : ℕ → Prop) : (∀ e < m, P e) ↔ ∀ e : Fin m, P e.val :=
  ⟨fun h e => h e.val e.2, fun h e he => h ⟨e, he⟩⟩

/-- **Coded legality is legality.** -/
theorem codeLegal_code_iff (ss : List (EulerStep (Fin g.vertices) (Fin g.edges.length)))
    (t : EulerStep (Fin g.vertices) (Fin g.edges.length)) :
    CodeLegal g.vertices g.edges (ss.map EulerStep.code) t.code ↔
      (FlatState.initial.run ss : FlatState _ _).Legal (g.toGraph hg) t := by
  cases t <;>
    simp [EulerStep.code, CodeLegal, CodeLegalParts, FlatState.Legal, codeAlive_iff,
      codeRemains_iff, codeSrc_eq (hg := hg), codeDst_eq (hg := hg), codeJoins_iff (hg := hg),
      forall_lt_iff, Fin.val_inj]

/-- A legal coded step is the code of a step. -/
theorem exists_code_of_codeLegal (codes : List StepCode) (s : StepCode)
    (h : CodeLegal g.vertices g.edges codes s) :
    ∃ t : EulerStep (Fin g.vertices) (Fin g.edges.length), t.code = s := by
  obtain ⟨t, z, u, v, e, f⟩ := s
  simp only [CodeLegal, CodeLegalParts] at h
  rcases h with ⟨rfl, rfl, rfl, rfl, he, hf, -⟩ | ⟨rfl, rfl, rfl, rfl, rfl, hz, -⟩ |
      ⟨rfl, hz, hu, hv, he, hf, -⟩
  · exact ⟨.parallel ⟨e, he.1⟩ ⟨f, hf.1⟩, rfl⟩
  · exact ⟨.isolated ⟨z, hz.1⟩, rfl⟩
  · exact ⟨.degreeTwo ⟨z, hz.1⟩ ⟨u, hu.1⟩ ⟨v, hv.1⟩ ⟨e, he.1⟩ ⟨f, hf.1⟩, rfl⟩

end Bridge

section Greedy

/-- All pairs of two lists, the first entry varying slowest. -/
def pairsOf {α β : Type} (l : List α) (r : List β) : List (α × β) :=
  l.flatMap fun x => r.map fun y => (x, y)

theorem mem_pairsOf {α β : Type} {l : List α} {r : List β} {p : α × β} :
    p ∈ pairsOf l r ↔ p.1 ∈ l ∧ p.2 ∈ r := by
  obtain ⟨x, y⟩ := p
  simp [pairsOf]

/-- The code of a parallel pair. -/
def parallelCode (p : ℕ × ℕ) : StepCode := (0, 0, 0, 0, p.1, p.2)

/-- The code of an isolated vertex. -/
def isolatedCode (z : ℕ) : StepCode := (1, z, 0, 0, 0, 0)

/-- The code of a degree-two step. -/
def degreeTwoCode (p : ((ℕ × ℕ) × ℕ) × (ℕ × ℕ)) : StepCode :=
  (2, p.1.1.1, p.1.1.2, p.1.2, p.2.1, p.2.2)

/-- The candidate steps on `n` vertices and `m` edge occurrences: every parallel pair, every
isolated vertex and every degree-two step. -/
def candidates (n m : ℕ) : List StepCode :=
  (pairsOf (List.range m) (List.range m)).map parallelCode ++
    (List.range n).map isolatedCode ++
    (pairsOf (pairsOf (pairsOf (List.range n) (List.range n)) (List.range n))
      (pairsOf (List.range m) (List.range m))).map degreeTwoCode

theorem code_mem_candidates {n m : ℕ} (t : EulerStep (Fin n) (Fin m)) :
    t.code ∈ candidates n m := by
  cases t with
  | parallel e f =>
    refine List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr
      ⟨(e.val, f.val), mem_pairsOf.mpr ⟨by simp, by simp⟩, rfl⟩))
  | isolated z =>
    exact List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr
      ⟨z.val, by simp, rfl⟩))
  | degreeTwo z u v e f =>
    refine List.mem_append_right _ (List.mem_map.mpr
      ⟨(((z.val, u.val), v.val), (e.val, f.val)), ?_, rfl⟩)
    simp [mem_pairsOf]

/-- One round of the greedy run: append the first legal candidate, if any. -/
noncomputable def greedyRound (n : ℕ) (edges : List (ℕ × ℕ)) (codes : List StepCode) :
    List StepCode :=
  match (candidates n edges.length).find? (fun s => decide (CodeLegal n edges codes s)) with
  | some s => codes ++ [s]
  | none => codes

/-- The greedy run: `n + m` rounds from no steps. -/
noncomputable def greedyRun (n : ℕ) (edges : List (ℕ × ℕ)) : List StepCode :=
  (greedyRound n edges)^[n + edges.length] []

theorem FlatState.run_append {V E : Type} [DecidableEq V] [DecidableEq E]
    (S : FlatState V E) (ss : List (EulerStep V E)) (t : EulerStep V E) :
    S.run (ss ++ [t]) = (S.run ss).next t := by
  induction ss generalizing S with
  | nil => rfl
  | cons s ss ih => exact ih (S.next s)

theorem FlatState.LegalRun.last {V E : Type} [DecidableEq V] [DecidableEq E]
    {G : MultiGraph V E} :
    ∀ {S : FlatState V E} {ss : List (EulerStep V E)} {t : EulerStep V E},
      FlatState.LegalRun G S (ss ++ [t]) → (S.run ss).Legal G t
  | _, [], _, h => h.1
  | S, s :: ss, t, h => FlatState.LegalRun.last (S := S.next s) (ss := ss) (t := t) h.2

theorem FlatState.LegalRun.append {V E : Type} [DecidableEq V] [DecidableEq E]
    {G : MultiGraph V E} :
    ∀ {S : FlatState V E} {ss : List (EulerStep V E)} {t : EulerStep V E},
      FlatState.LegalRun G S ss → (S.run ss).Legal G t → FlatState.LegalRun G S (ss ++ [t])
  | _, [], _, _, ht => ⟨ht, trivial⟩
  | _, _ :: _, _, h, ht => ⟨h.1, FlatState.LegalRun.append h.2 ht⟩

variable {g : GraphCode} {hg : g.Valid}

/-- One greedy round keeps a legal run legal; it appends a step unless no step is legal. -/
theorem greedyRound_spec (ss : List (EulerStep (Fin g.vertices) (Fin g.edges.length)))
    (hss : FlatState.LegalRun (g.toGraph hg) FlatState.initial ss) :
    (∃ t, greedyRound g.vertices g.edges (ss.map EulerStep.code) = (ss ++ [t]).map EulerStep.code ∧
        FlatState.LegalRun (g.toGraph hg) FlatState.initial (ss ++ [t])) ∨
      (greedyRound g.vertices g.edges (ss.map EulerStep.code) = ss.map EulerStep.code ∧
        ∀ t, ¬ (FlatState.initial.run ss : FlatState _ _).Legal (g.toGraph hg) t) := by
  unfold greedyRound
  split
  · rename_i s hs
    have hl := List.find?_some hs
    simp only [decide_eq_true_eq] at hl
    obtain ⟨t, rfl⟩ := exists_code_of_codeLegal _ _ hl
    refine Or.inl ⟨t, by simp, hss.append ((codeLegal_code_iff (hg := hg) ss t).mp hl)⟩
  · rename_i hn
    refine Or.inr ⟨rfl, fun t ht => ?_⟩
    have := List.find?_eq_none.mp hn t.code (code_mem_candidates t)
    simp only [decide_eq_true_eq] at this
    exact this ((codeLegal_code_iff (hg := hg) ss t).mpr ht)

/-- After `j` greedy rounds: the code of a legal run, which has `j` steps or admits no legal
step. -/
theorem greedyRound_iterate (j : ℕ) :
    ∃ ss : List (EulerStep (Fin g.vertices) (Fin g.edges.length)),
      (greedyRound g.vertices g.edges)^[j] [] = ss.map EulerStep.code ∧
        FlatState.LegalRun (g.toGraph hg) FlatState.initial ss ∧
        (ss.length = j ∨ ∀ t, ¬ (FlatState.initial.run ss : FlatState _ _).Legal
            (g.toGraph hg) t) := by
  induction j with
  | zero => exact ⟨[], rfl, trivial, Or.inl rfl⟩
  | succ j ih =>
    obtain ⟨ss, hcode, hss, hlen⟩ := ih
    rw [Function.iterate_succ_apply', hcode]
    rcases greedyRound_spec (hg := hg) ss hss with ⟨t, ht, hlt⟩ | ⟨hfix, hno⟩
    · refine ⟨ss ++ [t], ht, hlt, ?_⟩
      rcases hlen with h | h
      · exact Or.inl (by simp [h])
      · exact absurd (FlatState.LegalRun.last hlt) (h t)
    · exact ⟨ss, hfix, hss, Or.inr hno⟩

theorem FlatState.measure_initial :
    (FlatState.initial : FlatState (Fin g.vertices) (Fin g.edges.length)).measure =
      g.vertices + g.edges.length := by
  simp [FlatState.measure, FlatState.initial]

/-- **The greedy run is a run.** On a graph code, the greedy run is the code of a legal list
of steps; on a plane graph with a proper shore assignment and all degrees even, it removes
every vertex, so it is a run of the Euler reduction. -/
theorem greedyRun_spec :
    ∃ ss : List (EulerStep (Fin g.vertices) (Fin g.edges.length)),
      greedyRun g.vertices g.edges = ss.map EulerStep.code ∧
        FlatState.LegalRun (g.toGraph hg) FlatState.initial ss ∧
        ∀ side : Fin g.vertices → Bool, (g.toGraph hg).IsPlane → (g.toGraph hg).ProperSide side →
          (∀ v, Even (degree (g.toGraph hg) v)) →
            (FlatState.initial.run ss : FlatState _ _).alive = ∅ := by
  obtain ⟨ss, hcode, hss, hlen⟩ := greedyRound_iterate (hg := hg) (g.vertices + g.edges.length)
  refine ⟨ss, hcode, hss, fun side hp hs he => ?_⟩
  rcases hlen with h | h
  · have hm := hss.length_add_measure_le
    rw [h, FlatState.measure_initial] at hm
    have h0 : (FlatState.initial.run ss : FlatState _ _).measure = 0 := by omega
    unfold FlatState.measure at h0
    exact Finset.card_eq_zero.mp (by omega)
  · by_contra hne
    obtain ⟨t, ht⟩ := hss.exists_legal hp hs he (Finset.nonempty_of_ne_empty hne)
    exact h t ht

/-- The greedy run of a plane bipartite graph code with all degrees even is a run of the Euler
reduction. -/
theorem greedyRun_eulerReduction {side : Fin g.vertices → Bool} (hp : (g.toGraph hg).IsPlane)
    (hs : (g.toGraph hg).ProperSide side) (he : ∀ v, Even (degree (g.toGraph hg) v)) :
    ∃ ss : List (EulerStep (Fin g.vertices) (Fin g.edges.length)),
      greedyRun g.vertices g.edges = ss.map EulerStep.code ∧
        FlatState.LegalRun (g.toGraph hg) FlatState.initial ss ∧
        EulerReduction (g.toGraph hg) (FlatState.merges ss) (FlatState.isolates ss) := by
  obtain ⟨ss, hcode, hss, halive⟩ := greedyRun_spec (hg := hg)
  exact ⟨ss, hcode, hss, hss.euler_reduction (halive side hp hs he)⟩

end Greedy

end SymPlGH.Paper.RealHadamard
