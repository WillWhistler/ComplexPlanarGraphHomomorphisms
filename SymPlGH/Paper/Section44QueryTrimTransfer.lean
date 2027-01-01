module

public import SymPlGH.Paper.Section44QueryTrim

/-!
# Theorem 44.4: the sentence of a shape with the queries that it reads

Table 41.format and Section 41.4, (VB1): a shape within the bounds lists the pairs of words that validity and the
sentence read, each once, and the completion adds their universal diagram lists.

* `Shape.compileVT_withQueries_iff`: the sentences of a shape at two query lists hold together when the listed values
  agree at the keys that the sentence reads (`readKeys`) and at the keys of the requests (`tableSpaces`).
* `Shape.trimQ`: the shape with the queries kept at given keys, each once.
* `Shape.compileVT_trimQ_iff`: for a shape with normalized query keys, the completed shape with the queries kept at
  keys containing those that the sentence reads has a true sentence exactly when the completed shape has.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace SymPlGH.Decision.Compile.Bal

open CategoryTheory MonoidalCategory SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Words
open SymPlGH.Decision.Compile SymPlGH.Decision.Run SymPlGH.Decision.RealTest

/-! ### The tests of the listed checks with any listed memberships -/

namespace Shape

variable (s : Shape) (Ms : ℕ → SM)

/-- The pair tests with the listed memberships `lm`. -/
def pairsG (lm : ℕ → List ℕ → ℕ → List ℕ → SM → RFormula) : List RFormula :=
  s.bmaps.flatMap fun b => s.bmaps.flatMap fun b' =>
    if s.bok b ∧ s.bok b' ∧ b.2.1 = b'.1 then
      [lm b.1 (Prog.nrm s b.2.2.1 ++ Prog.nrm s b'.2.2.1 ++ [1]) b'.2.1 [0]
        (s.spair Ms (s.rl (s.odec b.1)) (s.sl (s.canonS b.2.2.1)) (s.sl (s.canonS b'.2.2.1))
          (s.rl (s.odec b.2.1)) (s.rl (s.odec b'.2.1)) (Ms b.2.2.2) (Ms b'.2.2.2))]
    else []

/-- The adjoint tests with the listed memberships `lm`. -/
def adjsG (lm : ℕ → List ℕ → ℕ → List ℕ → SM → RFormula) : List RFormula :=
  s.bmaps.flatMap fun b => if s.bok b then
    [lm b.2.1 [0] b.1 b.2.2.1
      (s.sstar Ms (s.rl (s.odec b.1)) (s.sl (s.canonS b.2.2.1)) (s.rl (s.odec b.2.1)) (Ms b.2.2.2))]
    else []

/-- One remainder test with the listed memberships `lm`. -/
def remOneG (lm : ℕ → List ℕ → ℕ → List ℕ → SM → RFormula)
    (b : ℕ × ℕ × List ℕ × ℕ) (l : ℕ) (x x' : ℕ × List ℕ × ℕ) : RFormula :=
  lm x.1 (Prog.nrm s x.2.1 ++ Prog.nrm s b.2.2.1 ++ [1]) x'.1 (Prog.nrm s x'.2.1 ++ [0] ++ [1])
    (s.sbTest s.mvar (s.rl (s.odec b.1)) (s.sl (s.canonS b.2.2.1)) (s.rl (s.odec b.2.1))
      [s.nsym + l + 1] (s.rl (s.odec x.1)) (s.sl (s.canonS x.2.1)) (s.rl (s.odec x'.1))
      (s.sl (s.canonS x'.2.1)) (Prog.splN' s b.2.2.1 (s.nsym + l))
      (Prog.splN' s [0] (s.nsym + l)) (s.mvar b.2.2.2) (s.mvar x.2.2) (s.mvar x'.2.2))

/-- The remainder tests with the listed memberships `lm`. -/
def remG (lm : ℕ → List ℕ → ℕ → List ℕ → SM → RFormula) : List RFormula :=
  s.bmaps.flatMap fun b => if s.bok b then (List.range s.nrem).flatMap fun l =>
    (s.eblk b.1 l).flatMap fun x => (s.eblk b.2.1 l).map fun x' => s.remOneG lm b l x x'
    else []

/-- One range test with the listed memberships `lm`. -/
def rangeOneG (lm : ℕ → List ℕ → ℕ → List ℕ → SM → RFormula)
    (k m : ℕ) (x x' : ℕ × List ℕ × ℕ) : RFormula :=
  lm x.1 x.2.1 x'.1 x'.2.1
    (s.scomp (s.rl (s.odec x.1) ++ s.sl (s.canonS x.2.1)) [s.rcodeN k, s.nsym + m + 1]
      (s.rl (s.odec x'.1) ++ s.sl (s.canonS x'.2.1)) (Ms x'.2.2)
      (s.sadj [s.rcodeN k, s.nsym + m + 1] (s.rl (s.odec x.1) ++ s.sl (s.canonS x.2.1)) (Ms x.2.2)))

/-- The range tests with the listed memberships `lm`. -/
def rangeG (lm : ℕ → List ℕ → ℕ → List ℕ → SM → RFormula) : List RFormula :=
  (List.range (s.nrem + 1)).flatMap fun k => (List.range s.nrem).flatMap fun m =>
    (s.eblk k m).flatMap fun x => (s.eblk k m).map fun x' => s.rangeOneG Ms lm k m x x'

/-- One prefix test with the listed memberships `lm`. -/
def pfxOneG (lm : ℕ → List ℕ → ℕ → List ℕ → SM → RFormula)
    (k : ℕ) (b : ℕ × ℕ × List ℕ × ℕ) (x x' : ℕ × List ℕ × ℕ) : RFormula :=
  lm x.1 (Prog.nrm s x.2.1 ++ Prog.nrm s b.2.2.1 ++ [1]) x'.1 (Prog.nrm s x'.2.1 ++ [0] ++ [1])
    (s.spre Ms [s.rcodeN k] (s.rl (s.odec b.1)) (s.rl (s.odec b.2.1)) (s.sl (s.canonS b.2.2.1)) [0]
      (s.rl (s.odec x.1)) (s.sl (s.canonS x.2.1)) (s.rl (s.odec x'.1)) (s.sl (s.canonS x'.2.1))
      (Ms x.2.2) (Ms x'.2.2)
      (s.sbHat Ms (s.rl (s.odec b.1)) (s.sl (s.canonS b.2.2.1)) (s.rl (s.odec b.2.1)) (Ms b.2.2.2)))

/-- The prefix tests with the listed memberships `lm`. -/
def pfxG (lm : ℕ → List ℕ → ℕ → List ℕ → SM → RFormula) : List RFormula :=
  (List.range (s.nrem + 1)).flatMap fun k => s.bmaps.flatMap fun b =>
    if s.bok b ∧ b.1 ≠ 0 ∧ b.2.1 ≠ 0 then
      (s.eblk k (b.1 - 1)).flatMap fun x => (s.eblk k (b.2.1 - 1)).map fun x' => s.pfxOneG Ms lm k b x x'
    else []

/-- The passage tests with the listed memberships `lm`. -/
def passG (lm : ℕ → List ℕ → ℕ → List ℕ → SM → RFormula) : List RFormula :=
  (List.range s.nrem).flatMap fun l => s.allSym.map fun g =>
    lm (l + 1) g.1 (l + 1) g.2.1
      (s.sqmap s.mvar [s.nsym + l + 1] (s.sl (s.canonS g.1)) (s.sl (s.canonS g.2.1))
        (Prog.splN' s g.1 (s.nsym + l)) (Prog.splN' s g.2.1 (s.nsym + l)) (s.mvar g.2.2))

/-- One context test with the listed memberships `lm`. -/
def ctxOneG (lm : ℕ → List ℕ → ℕ → List ℕ → SM → RFormula)
    (k : ℕ) (g : List ℕ × List ℕ × ℕ) (p p' : Prog.TB) : RFormula :=
  lm p.1 p.2.1 p'.1 p'.2.1
    (s.scomp (s.rl (s.odec p.1) ++ s.sl (s.canonS p.2.1)) ((s.rl (s.odec k) ++ [0]) ++ s.gl' (s.canonG g.1))
      (s.rl (s.odec p'.1) ++ s.sl (s.canonS p'.2.1))
      (s.scomp ((s.rl (s.odec k) ++ [0]) ++ s.gl' (s.canonG g.1)) ((s.rl (s.odec k) ++ [0]) ++ s.gl' (s.canonG g.2.1))
        (s.rl (s.odec p'.1) ++ s.sl (s.canonS p'.2.1)) p'.2.2
        (s.swl s.mvar (s.rl (s.odec k) ++ [0]) (s.gl' (s.canonG g.1)) (s.gl' (s.canonG g.2.1)) (s.mvar g.2.2)))
      (s.sadj ((s.rl (s.odec k) ++ [0]) ++ s.gl' (s.canonG g.1)) (s.rl (s.odec p.1) ++ s.sl (s.canonS p.2.1)) p.2.2))

/-- The context tests with the listed memberships `lm`. -/
def ctxG (lm : ℕ → List ℕ → ℕ → List ℕ → SM → RFormula) : List RFormula :=
  s.catGens.flatMap fun g => (List.range (s.nrem + 1)).flatMap fun k =>
    cond (s.startB k) ((Prog.sencTT s g.1 [(k, [0], [])]).flatMap fun p =>
      (Prog.sencTT s g.2.1 [(k, [0], [])]).map fun p' => s.ctxOneG lm k g p p') []

/-- One test of a membership with the listed memberships `lm`. -/
def memOneG (lm : ℕ → List ℕ → ℕ → List ℕ → SM → RFormula) (l₁ l₂ : List ℕ) (S : SM) (p p' : Prog.TB) :
    RFormula :=
  lm p.1 p.2.1 p'.1 p'.2.1
    (s.scomp (s.rl (s.odec p.1) ++ s.sl (s.canonS p.2.1)) ((s.rl (s.odec 0) ++ [0]) ++ s.gl' (s.canonG l₁))
      (s.rl (s.odec p'.1) ++ s.sl (s.canonS p'.2.1))
      (s.scomp ((s.rl (s.odec 0) ++ [0]) ++ s.gl' (s.canonG l₁)) ((s.rl (s.odec 0) ++ [0]) ++ s.gl' (s.canonG l₂))
        (s.rl (s.odec p'.1) ++ s.sl (s.canonS p'.2.1)) p'.2.2
        (s.swl s.mvar (s.rl (s.odec 0) ++ [0]) (s.gl' (s.canonG l₁)) (s.gl' (s.canonG l₂)) S))
      (s.sadj ((s.rl (s.odec 0) ++ [0]) ++ s.gl' (s.canonG l₁)) (s.rl (s.odec p.1) ++ s.sl (s.canonS p.2.1)) p.2.2))

/-- The tests of a membership with the listed memberships `lm`. -/
def memG (lm : ℕ → List ℕ → ℕ → List ℕ → SM → RFormula) (m : Graded.TM) : List RFormula :=
  match mres (sOps s.mvar) s.rows s.cols m.2.2 with
  | some S => (Prog.sencTT s m.1 [(0, [0], [])]).flatMap fun p =>
      (Prog.sencTT s m.2.1 [(0, [0], [])]).map fun p' => s.memOneG lm m.1 m.2.1 S.2.2 p p'
  | none => [.ff]

/-- The tests of the requests of a grading part with the listed memberships `lm`. -/
def tableG (lm : ℕ → List ℕ → ℕ → List ℕ → SM → RFormula) (g : Graded.GPart) : List RFormula :=
  g.mems.flatMap fun p => s.memG lm (Graded.unpackRequest p)

/-- **The spaces of the requests** of a grading part. -/
def tableSpaces (g : Graded.GPart) : List Space :=
  g.mems.flatMap fun p => (Prog.sencTT s (Graded.unpackRequest p).1 [(0, [0], [])]).flatMap fun q =>
    (Prog.sencTT s (Graded.unpackRequest p).2.1 [(0, [0], [])]).map fun q' => ((q.1, q.2.1), (q'.1, q'.2.1))

end Shape

/-- Two lists of formulas hold together, at every assignment. -/
def AllIff (A B : List RFormula) : Prop := ∀ y : ℕ → ℝ, (∀ φ ∈ A, φ.Holds y) ↔ ∀ φ ∈ B, φ.Holds y

/-- Formulas that hold together, at every assignment. -/
def FIff (φ ψ : RFormula) : Prop := ∀ y : ℕ → ℝ, φ.Holds y ↔ ψ.Holds y

theorem AllIff.append {A B A' B' : List RFormula} (h : AllIff A B) (h' : AllIff A' B') : AllIff (A ++ A') (B ++ B') :=
  fun y => by simp only [List.mem_append, or_imp, forall_and]; exact and_congr (h y) (h' y)

theorem AllIff.refl' (A : List RFormula) : AllIff A A := fun _ => Iff.rfl

theorem AllIff.of_forall₂ {A B : List RFormula} (h : List.Forall₂ FIff A B) : AllIff A B := by
  intro y
  induction h with
  | nil => simp
  | cons hab _ ih => simp only [List.mem_cons, forall_eq_or_imp]; exact and_congr (hab y) ih

theorem AllIff.flatMap_of_mem {α : Type} {A B : List α} (h : ∀ a, a ∈ A ↔ a ∈ B) (f : α → List RFormula) :
    AllIff (A.flatMap f) (B.flatMap f) := fun y =>
  ⟨fun H φ hφ => by
    obtain ⟨a, ha, hφ⟩ := List.mem_flatMap.1 hφ
    exact H φ (List.mem_flatMap.2 ⟨a, (h a).2 ha, hφ⟩),
   fun H φ hφ => by
    obtain ⟨a, ha, hφ⟩ := List.mem_flatMap.1 hφ
    exact H φ (List.mem_flatMap.2 ⟨a, (h a).1 ha, hφ⟩)⟩

theorem AllIff.flatMap {α : Type} {l : List α} {f g : α → List RFormula} (h : ∀ a ∈ l, AllIff (f a) (g a)) :
    AllIff (l.flatMap f) (l.flatMap g) := fun y =>
  ⟨fun H φ hφ => by
    obtain ⟨a, ha, hφ⟩ := List.mem_flatMap.1 hφ
    exact (h a ha y).1 (fun ψ hψ => H ψ (List.mem_flatMap.2 ⟨a, ha, hψ⟩)) φ hφ,
   fun H φ hφ => by
    obtain ⟨a, ha, hφ⟩ := List.mem_flatMap.1 hφ
    exact (h a ha y).2 (fun ψ hψ => H ψ (List.mem_flatMap.2 ⟨a, ha, hψ⟩)) φ hφ⟩

theorem forall₂_flatMap' {α β : Type} {R : β → β → Prop} {l : List α} {f g : α → List β}
    (h : ∀ a ∈ l, List.Forall₂ R (f a) (g a)) : List.Forall₂ R (l.flatMap f) (l.flatMap g) := by
  induction l with
  | nil => exact .nil
  | cons a l ih =>
    simp only [List.flatMap_cons]
    exact List.rel_append (h a List.mem_cons_self) (ih fun b hb => h b (List.mem_cons_of_mem _ hb))

theorem forall₂_map' {α β : Type} {R : β → β → Prop} {l : List α} {f g : α → β}
    (h : ∀ a ∈ l, R (f a) (g a)) : List.Forall₂ R (l.map f) (l.map g) := by
  induction l with
  | nil => exact .nil
  | cons a l ih => exact .cons (h a List.mem_cons_self) (ih fun b hb => h b (List.mem_cons_of_mem _ hb))

namespace Shape

variable (s : Shape) (Ms : ℕ → SM)

/-- Listed memberships that hold together at the spaces `W`. -/
def LmIff (W : List Space) (lm₁ lm₂ : ℕ → List ℕ → ℕ → List ℕ → SM → RFormula) : Prop :=
  ∀ ki u kj v, ((ki, u), (kj, v)) ∈ W → ∀ S, FIff (lm₁ ki u kj v S) (lm₂ ki u kj v S)

variable {s Ms} {lm₁ lm₂ : ℕ → List ℕ → ℕ → List ℕ → SM → RFormula}

theorem forall₂_pairsG (h : LmIff s.pairSpaces lm₁ lm₂) : List.Forall₂ FIff (s.pairsG Ms lm₁) (s.pairsG Ms lm₂) := by
  unfold pairsG
  refine forall₂_flatMap' fun b hb => forall₂_flatMap' fun b' hb' => ?_
  split_ifs with hc
  · refine .cons (h _ _ _ _ ?_ _) .nil
    unfold pairSpaces
    exact List.mem_flatMap.2 ⟨b, hb, List.mem_flatMap.2 ⟨b', hb', by rw [ite_of hc]; exact List.mem_singleton_self _⟩⟩
  · exact .nil

theorem forall₂_adjsG (h : LmIff s.adjSpaces lm₁ lm₂) : List.Forall₂ FIff (s.adjsG Ms lm₁) (s.adjsG Ms lm₂) := by
  unfold adjsG
  refine forall₂_flatMap' fun b hb => ?_
  split_ifs with hc
  · refine .cons (h _ _ _ _ ?_ _) .nil
    unfold adjSpaces
    exact List.mem_flatMap.2 ⟨b, hb, by rw [ite_of hc]; exact List.mem_singleton_self _⟩
  · exact .nil

theorem forall₂_remG (h : LmIff s.remSpaces lm₁ lm₂) : List.Forall₂ FIff (s.remG lm₁) (s.remG lm₂) := by
  unfold remG remOneG
  refine forall₂_flatMap' fun b hb => ?_
  split_ifs with hc
  · refine forall₂_flatMap' fun l hl => forall₂_flatMap' fun x hx => forall₂_map' fun x' hx' => h _ _ _ _ ?_ _
    unfold remSpaces
    exact List.mem_flatMap.2 ⟨b, hb, by
      rw [ite_of hc]
      exact List.mem_flatMap.2 ⟨l, hl, List.mem_flatMap.2 ⟨x, hx, List.mem_map.2 ⟨x', hx', rfl⟩⟩⟩⟩
  · exact .nil

theorem forall₂_rangeG (h : LmIff s.rangeSpaces lm₁ lm₂) : List.Forall₂ FIff (s.rangeG Ms lm₁) (s.rangeG Ms lm₂) := by
  unfold rangeG rangeOneG
  refine forall₂_flatMap' fun k hk => forall₂_flatMap' fun m hm => forall₂_flatMap' fun x hx =>
    forall₂_map' fun x' hx' => h _ _ _ _ ?_ _
  unfold rangeSpaces
  exact List.mem_flatMap.2 ⟨k, hk, List.mem_flatMap.2 ⟨m, hm, List.mem_flatMap.2 ⟨x, hx,
    List.mem_map.2 ⟨x', hx', rfl⟩⟩⟩⟩

theorem forall₂_pfxG (h : LmIff s.pfxSpaces lm₁ lm₂) : List.Forall₂ FIff (s.pfxG Ms lm₁) (s.pfxG Ms lm₂) := by
  unfold pfxG pfxOneG
  refine forall₂_flatMap' fun k hk => forall₂_flatMap' fun b hb => ?_
  split_ifs with hc
  · refine forall₂_flatMap' fun x hx => forall₂_map' fun x' hx' => h _ _ _ _ ?_ _
    unfold pfxSpaces
    exact List.mem_flatMap.2 ⟨k, hk, List.mem_flatMap.2 ⟨b, hb, by
      rw [ite_of hc]
      exact List.mem_flatMap.2 ⟨x, hx, List.mem_map.2 ⟨x', hx', rfl⟩⟩⟩⟩
  · exact .nil

theorem forall₂_passG (h : LmIff s.passSpaces lm₁ lm₂) : List.Forall₂ FIff (s.passG lm₁) (s.passG lm₂) := by
  unfold passG
  refine forall₂_flatMap' fun l hl => forall₂_map' fun g hg => h _ _ _ _ ?_ _
  unfold passSpaces
  exact List.mem_flatMap.2 ⟨l, hl, List.mem_map.2 ⟨g, hg, rfl⟩⟩

theorem forall₂_ctxG (h : LmIff s.ctxSpaces lm₁ lm₂) : List.Forall₂ FIff (s.ctxG lm₁) (s.ctxG lm₂) := by
  unfold ctxG ctxOneG
  refine forall₂_flatMap' fun g hg => forall₂_flatMap' fun k hk => ?_
  cases hb : s.startB k
  · exact .nil
  · refine forall₂_flatMap' fun p hp => forall₂_map' fun p' hp' => h _ _ _ _ ?_ _
    unfold ctxSpaces
    refine List.mem_flatMap.2 ⟨g, hg, List.mem_flatMap.2 ⟨k, hk, ?_⟩⟩
    rw [hb]
    exact List.mem_flatMap.2 ⟨p, hp, List.mem_map.2 ⟨p', hp', rfl⟩⟩

theorem forall₂_tableG {g : Graded.GPart} (h : LmIff (s.tableSpaces g) lm₁ lm₂) :
    List.Forall₂ FIff (s.tableG lm₁ g) (s.tableG lm₂ g) := by
  unfold tableG memG memOneG
  refine forall₂_flatMap' fun p hp => ?_
  split
  · refine forall₂_flatMap' fun q hq => forall₂_map' fun q' hq' => h _ _ _ _ ?_ _
    unfold tableSpaces
    exact List.mem_flatMap.2 ⟨p, hp, List.mem_flatMap.2 ⟨q, hq, List.mem_map.2 ⟨q', hq', rfl⟩⟩⟩
  · exact .cons (fun _ => Iff.rfl) .nil

end Shape

/-! ### The sentence at another query list -/

section Transfer

set_option smartUnfolding false

namespace Shape

variable (s : Shape) (Ms : ℕ → SM)

/-- The listed values on data of a shape with the query list `q`, read from `q`. -/
theorem mem_slvalsT_withQueries (q : List (List ℕ × List ℕ × List (List ℕ))) (u v : List ℕ) (x : SM) :
    x ∈ (s.withQueries q).slvalsT Ms u v ↔ ∃ e ∈ q, Prog.nrm s e.1 = Prog.nrm s u ∧
      Prog.nrm s e.2.1 = Prog.nrm s v ∧
      x ∈ e.2.2.filterMap fun t => satT (Prog.nrm s u) (Prog.nrm s v) (s.stvTok Ms t) := by
  change x ∈ q.flatMap (fun e => if Prog.nrm s e.1 = Prog.nrm s u ∧ Prog.nrm s e.2.1 = Prog.nrm s v then
    e.2.2.filterMap (fun t => satT (Prog.nrm s u) (Prog.nrm s v) (s.stvTok Ms t)) else []) ↔ _
  simp only [List.mem_flatMap]
  constructor
  · rintro ⟨e, he, hx⟩
    split_ifs at hx with h
    · exact ⟨e, he, h.1, h.2, hx⟩
    · exact absurd hx List.not_mem_nil
  · rintro ⟨e, he, h1, h2, hx⟩
    exact ⟨e, he, by rw [ite_of ⟨h1, h2⟩]; exact hx⟩

/-- **The terms of `H` on data at another query list**, when the listed values agree at the keys of the
space (`spaceKeys`). -/
theorem mem_shtermsT_withQueries {q₁ q₂ : List (List ℕ × List ℕ × List (List ℕ))} (ki kj : ℕ) (u v : List ℕ)
    (h : ∀ k ∈ s.spaceKeys ((ki, u), (kj, v)), ∀ x,
      x ∈ (s.withQueries q₁).slvalsT Ms k.1 k.2 ↔ x ∈ (s.withQueries q₂).slvalsT Ms k.1 k.2) (x : SM) :
    x ∈ (s.withQueries q₁).shtermsT Ms ki kj u v ↔ x ∈ (s.withQueries q₂).shtermsT Ms ki kj u v := by
  have hoc : ∀ k, ocN s k = s.ocode (s.odec k) := fun k => (Prog.ocode_odec' s k).symm
  have e : ∀ q : List (List ℕ × List ℕ × List (List ℕ)), (s.withQueries q).shtermsT Ms ki kj u v =
      (s.bmaps.flatMap fun b =>
        if b.1 = s.ocode (s.odec ki) ∧ b.2.1 = s.ocode (s.odec kj) then
          ((s.withQueries q).slvalsT Ms u (Prog.nrm s b.2.2.1 ++ Prog.nrm s v ++ [1])).map fun Sg =>
            s.sterm Ms (s.rl (s.odec ki)) (s.sl (s.canonS u)) (s.sl (s.canonS b.2.2.1)) (s.sl (s.canonS v))
              (s.rl (s.odec kj)) (Ms b.2.2.2) Sg
        else []) ++
      (if s.ocode (s.odec ki) = s.ocode (s.odec kj) then
        ((s.withQueries q).slvalsT Ms u ([0] ++ Prog.nrm s v ++ [1])).map fun Sg =>
          s.sterm Ms (s.rl (s.odec ki)) (s.sl (s.canonS u)) [0] (s.sl (s.canonS v)) (s.rl (s.odec kj))
            (s.sru Ms (s.rl (s.odec ki))) Sg
      else []) := fun _ => rfl
  rw [e q₁, e q₂]
  simp only [List.mem_append]
  refine or_congr ?_ ?_
  · simp only [List.mem_flatMap]
    refine exists_congr fun b => and_congr_right fun hbm => ?_
    by_cases hc : b.1 = s.ocode (s.odec ki) ∧ b.2.1 = s.ocode (s.odec kj)
    · have hk : (u, Prog.nrm s b.2.2.1 ++ Prog.nrm s v ++ [1]) ∈ s.spaceKeys ((ki, u), (kj, v)) := by
        unfold spaceKeys
        refine List.mem_append_left _ (List.mem_map.2 ⟨b, List.mem_filter.2 ⟨hbm, ?_⟩, rfl⟩)
        simp only [hoc, hc.1, hc.2, decide_true, Bool.and_self]
      rw [ite_of hc, ite_of hc]
      simp only [List.mem_map, h _ hk]
    · rw [ite_of_not hc, ite_of_not hc]
  · by_cases hc : s.ocode (s.odec ki) = s.ocode (s.odec kj)
    · have hk : (u, [0] ++ Prog.nrm s v ++ [1]) ∈ s.spaceKeys ((ki, u), (kj, v)) := by
        unfold spaceKeys
        refine List.mem_append_right _ ?_
        rw [ite_of (by simp only [hoc]; exact hc)]
        exact List.mem_singleton_self _
      rw [ite_of hc, ite_of hc]
      simp only [List.mem_map, h _ hk]
    · rw [ite_of_not hc, ite_of_not hc]

/-- **A listed membership on data at another query list**, when the listed values agree at the keys of the
space. -/
theorem lmemT_withQueries_iff {q₁ q₂ : List (List ℕ × List ℕ × List (List ℕ))} (ki : ℕ) (u : List ℕ) (kj : ℕ)
    (v : List ℕ) (S : SM)
    (h : ∀ k ∈ s.spaceKeys ((ki, u), (kj, v)), ∀ x,
      x ∈ (s.withQueries q₁).slvalsT Ms k.1 k.2 ↔ x ∈ (s.withQueries q₂).slvalsT Ms k.1 k.2) (y : ℕ → ℝ) :
    ((s.withQueries q₁).lmemT Ms ki u kj v S).Holds y ↔ ((s.withQueries q₂).lmemT Ms ki u kj v S).Holds y :=
  memF_congr _ _ S (s.mem_shtermsT_withQueries Ms ki kj u v h) y

end Shape

namespace Shape

variable (s : Shape)

set_option maxHeartbeats 4000000 in
/-- **The listed checks at a query list**: the checks that do not read the queries, and the tests of the listed
memberships of the shape with this query list. -/
theorem checksF_withQueries (q : List (List ℕ × List ℕ × List (List ℕ))) :
    (s.withQueries q).checksF (s.withQueries q).mvar =
      s.slotsF s.mvar ++ s.unitF s.mvar ++ s.isoF s.mvar ++ s.pairsG s.mvar ((s.withQueries q).lmemT s.mvar) ++
        s.adjsG s.mvar ((s.withQueries q).lmemT s.mvar) ++ s.remG ((s.withQueries q).lmemT s.mvar) ++
        s.rangeG s.mvar ((s.withQueries q).lmemT s.mvar) ++ s.pfxG s.mvar ((s.withQueries q).lmemT s.mvar) ++
        s.slideF s.mvar ++ s.passG ((s.withQueries q).lmemT s.mvar) ++ s.catSlideF s.mvar ++
        s.ctxG ((s.withQueries q).lmemT s.mvar) ++ s.extraF s.mvar := by
  unfold checksF
  rw [← pairsT_eq, ← adjsT_eq, ← remT_eq, ← rangeT_eq, ← pfxT_eq, ← passT_eq, ← ctxT_eq]
  iterate 12 refine congrArg₂ (· ++ ·) ?_ rfl
  rfl

set_option maxHeartbeats 4000000 in
/-- The tests of the requests at a query list. -/
theorem tableF_withQueries (q : List (List ℕ × List ℕ × List (List ℕ))) (g : Graded.GPart) :
    (s.withQueries q).tableF (s.withQueries q).mvar g = s.tableG ((s.withQueries q).lmemT s.mvar) g := by
  unfold tableF
  simp only [← Shape.memT_eq]
  rfl

/-- The linear tests at a query list read the terms of the tested space at this query list. -/
theorem replicaF_withQueries (q : List (List ℕ × List ℕ × List (List ℕ))) (x : TestSpec) :
    (s.withQueries q).replicaF x = ((s.withQueries q).shtermsT s.mvar x.1.1.1 x.1.2.1 x.1.1.2 x.1.2.2).flatMap
      fun h => x.2.2.2.map fun r => eqF 1 1 (sc (getE (s.decodeS x h) r.1.1 r.1.2))
        (sc (getE (s.decodeS x h) r.2.1 r.2.2)) :=
  rfl

set_option maxHeartbeats 4000000 in
/-- **The sentence at another query list**: the sentences of a shape at two query lists hold together when the listed
values agree at the keys that the sentence reads (`readKeys`) and at the keys of the requests. -/
theorem compileVT_withQueries_iff (ts : List TestSpec) (g : Graded.GPart)
    {q₁ q₂ : List (List ℕ × List ℕ × List (List ℕ))}
    (h : ∀ k ∈ s.readKeys ts ++ (s.tableSpaces g).flatMap s.spaceKeys, ∀ x,
      x ∈ (s.withQueries q₁).slvalsT s.mvar k.1 k.2 ↔ x ∈ (s.withQueries q₂).slvalsT s.mvar k.1 k.2)
    (y : ℕ → ℝ) :
    ((s.withQueries q₁).compileVT ts g).Holds y ↔ ((s.withQueries q₂).compileVT ts g).Holds y := by
  have hk : ∀ w ∈ s.readSpaces ts, ∀ k ∈ s.spaceKeys w, ∀ x, x ∈ (s.withQueries q₁).slvalsT s.mvar k.1 k.2 ↔
      x ∈ (s.withQueries q₂).slvalsT s.mvar k.1 k.2 := fun w hw k hk =>
      h k (List.mem_append_left _ (List.mem_flatMap.2 ⟨w, hw, hk⟩))
  have hC : ∀ W : List Space, (∀ w ∈ W, w ∈ s.checkSpaces) →
      LmIff W ((s.withQueries q₁).lmemT s.mvar) ((s.withQueries q₂).lmemT s.mvar) :=
    fun W hW ki u kj v hw S y => s.lmemT_withQueries_iff s.mvar ki u kj v S
      (hk _ (List.mem_append_left _ (hW _ hw))) y
  have key : AllIff ((s.withQueries q₁).litF ++ (s.withQueries q₁).checksF (s.withQueries q₁).mvar ++
      (s.withQueries q₁).actF (s.withQueries q₁).mvar ++ (s.withQueries q₁).symF (s.withQueries q₁).mvar ++
      ts.flatMap (s.withQueries q₁).replicaF ++ (s.withQueries q₁).tableF (s.withQueries q₁).mvar g)
      ((s.withQueries q₂).litF ++ (s.withQueries q₂).checksF (s.withQueries q₂).mvar ++
      (s.withQueries q₂).actF (s.withQueries q₂).mvar ++ (s.withQueries q₂).symF (s.withQueries q₂).mvar ++
      ts.flatMap (s.withQueries q₂).replicaF ++ (s.withQueries q₂).tableF (s.withQueries q₂).mvar g) := by
    rw [checksF_withQueries, checksF_withQueries]
    refine AllIff.append (AllIff.append (AllIff.append (AllIff.append (AllIff.append (AllIff.refl' _) ?_)
      (AllIff.refl' _)) (AllIff.refl' _)) ?_) ?_
    · refine AllIff.append (AllIff.append (AllIff.append (AllIff.append (AllIff.append (AllIff.append
        (AllIff.append (AllIff.append (AllIff.append (AllIff.append (AllIff.append (AllIff.append
          (AllIff.refl' _) (AllIff.refl' _)) (AllIff.refl' _))
          (AllIff.of_forall₂ (forall₂_pairsG (hC _ fun w hw => ?_))))
          (AllIff.of_forall₂ (forall₂_adjsG (hC _ fun w hw => ?_))))
          (AllIff.of_forall₂ (forall₂_remG (hC _ fun w hw => ?_))))
          (AllIff.of_forall₂ (forall₂_rangeG (hC _ fun w hw => ?_))))
          (AllIff.of_forall₂ (forall₂_pfxG (hC _ fun w hw => ?_)))) (AllIff.refl' _))
          (AllIff.of_forall₂ (forall₂_passG (hC _ fun w hw => ?_)))) (AllIff.refl' _))
          (AllIff.of_forall₂ (forall₂_ctxG (hC _ fun w hw => ?_)))) (AllIff.refl' _) <;>
        simp only [checkSpaces, List.mem_append, hw, true_or, or_true]
    · refine AllIff.flatMap fun x hx => ?_
      rw [replicaF_withQueries, replicaF_withQueries]
      exact AllIff.flatMap_of_mem (s.mem_shtermsT_withQueries s.mvar _ _ _ _
        (hk x.1 (List.mem_append_right _ (List.mem_map.2 ⟨x, hx, rfl⟩)))) _
    · rw [tableF_withQueries, tableF_withQueries]
      exact AllIff.of_forall₂ (forall₂_tableG fun ki u kj v hw S y => s.lmemT_withQueries_iff s.mvar ki u kj v S
        (fun k hk => h k (List.mem_append_right _ (List.mem_flatMap.2 ⟨_, hw, hk⟩))) y)
  unfold compileVT
  rw [holds_exN, holds_exN]
  change (∃ L : List ℝ, L.length = 2 * s.nU ∧ _) ↔ ∃ L : List ℝ, L.length = 2 * s.nU ∧ _
  refine exists_congr fun L => and_congr_right fun _ => ?_
  rw [holds_andF, holds_andF]
  exact key _

end Shape

end Transfer

/-! ### The shape with the queries that the sentence reads -/

namespace Shape

variable (s : Shape)

/-- The query keys of a shape: source and target tokens. -/
def qKeys : List (List ℕ × List ℕ) := s.queries.map fun e => (e.1, e.2.1)

/-- **The shape with the queries kept at the keys `K`**: each query of the shape whose key is in `K`, once, with an
empty diagram list. -/
def trimQ (K : List (List ℕ × List ℕ)) : Shape :=
  s.withQueries ((s.qKeys.filter fun k => decide (k ∈ K)).dedup.map fun k => (k.1, k.2, []))

/-- Normalizing twice is normalizing once. -/
theorem nrm_nrm (u : List ℕ) : Prog.nrm s (Prog.nrm s u) = Prog.nrm s u := by
  rw [Prog.nrm_eq s (Prog.nrm s u), Prog.canonS_nrm, ← Prog.nrm_eq]

/-- The tokens of a product of normalized words are normalized. -/
theorem nrm_cat (e u : List ℕ) :
    Prog.nrm s (Prog.nrm s e ++ Prog.nrm s u ++ [1]) = Prog.nrm s e ++ Prog.nrm s u ++ [1] := by
  rw [Prog.nrm_eq s (Prog.nrm s e ++ Prog.nrm s u ++ [1]), Prog.canonS_cat, Prog.nrm_eq s e, Prog.nrm_eq s u]
  rfl

/-- The targets of the keys of a space are normalized. -/
theorem nrm_of_mem_spaceKeys {w : Space} {k : List ℕ × List ℕ} (hk : k ∈ s.spaceKeys w) :
    Prog.nrm s k.2 = k.2 := by
  unfold spaceKeys at hk
  rcases List.mem_append.1 hk with hk | hk
  · obtain ⟨b, -, rfl⟩ := List.mem_map.1 hk
    exact s.nrm_cat _ _
  · split_ifs at hk
    · rw [List.mem_singleton.1 hk]
      exact s.nrm_cat [0] _
    · exact absurd hk List.not_mem_nil

end Shape

section Trim

set_option smartUnfolding false

namespace Shape

variable (s : Shape)

/-- Changing the queries keeps the universal diagram lists. -/
theorem univQ_withQueries' (q : List (List ℕ × List ℕ × List (List ℕ))) : (s.withQueries q).univQ = s.univQ :=
  rfl

/-- The listed values of a completed shape with normalized queries at a key: the values of the universal list of
the normalized key, when the key is listed. -/
theorem mem_slvalsT_fill {q : List (List ℕ × List ℕ)} (hn : ∀ k ∈ q, Prog.nrm s k.1 = k.1 ∧ Prog.nrm s k.2 = k.2)
    (u v : List ℕ) (x : SM) :
    x ∈ (s.withQueries (q.map fun k => (k.1, k.2, s.univQ k.1 k.2))).slvalsT s.mvar u v ↔
      (Prog.nrm s u, Prog.nrm s v) ∈ q ∧ x ∈ (s.univQ (Prog.nrm s u) (Prog.nrm s v)).filterMap
        fun t => satT (Prog.nrm s u) (Prog.nrm s v) (s.stvTok s.mvar t) := by
  rw [mem_slvalsT_withQueries]
  constructor
  · rintro ⟨e, he, h1, h2, hx⟩
    obtain ⟨k, hk, rfl⟩ := List.mem_map.1 he
    have hk1 : k.1 = Prog.nrm s u := (hn k hk).1.symm.trans h1
    have hk2 : k.2 = Prog.nrm s v := (hn k hk).2.symm.trans h2
    refine ⟨?_, ?_⟩
    · rw [← hk1, ← hk2]; exact hk
    · simpa only [hk1, hk2] using hx
  · rintro ⟨hk, hx⟩
    exact ⟨_, List.mem_map.2 ⟨_, hk, rfl⟩, s.nrm_nrm u, s.nrm_nrm v, hx⟩

/-- **The sentence of the shape with the queries kept at the keys `K`**: for a shape whose queries have normalized
keys, when `K` contains the normalized keys that the sentence reads, the
completed shape with the kept queries has a true sentence exactly when the completed shape has. -/
theorem compileVT_trimQ_iff (ts : List TestSpec) (g : Graded.GPart)
    (hn : ∀ e ∈ s.queries, Prog.nrm s e.1 = e.1 ∧ Prog.nrm s e.2.1 = e.2.1) {K : List (List ℕ × List ℕ)}
    (hK : ∀ k ∈ s.readKeys ts ++ (s.tableSpaces g).flatMap s.spaceKeys, (Prog.nrm s k.1, k.2) ∈ K)
    (y : ℕ → ℝ) :
    ((s.trimQ K).fillUniv.compileVT ts g).Holds y ↔ (s.fillUniv.compileVT ts g).Holds y := by
  have hn₁ : ∀ k ∈ s.qKeys, Prog.nrm s k.1 = k.1 ∧ Prog.nrm s k.2 = k.2 := by
    intro k hk
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 hk
    exact hn e he
  have hn₂ : ∀ k ∈ (s.qKeys.filter fun k => decide (k ∈ K)).dedup, Prog.nrm s k.1 = k.1 ∧ Prog.nrm s k.2 = k.2 :=
    fun k hk => hn₁ k (List.mem_filter.1 (List.mem_dedup.1 hk)).1
  have e₁ : (s.trimQ K).fillUniv = s.withQueries (((s.qKeys.filter fun k => decide (k ∈ K)).dedup).map
      fun k => (k.1, k.2, s.univQ k.1 k.2)) := by
    unfold trimQ fillUniv
    rw [queries_withQueries, List.map_map]
    rfl
  have e₂ : s.fillUniv = s.withQueries (s.qKeys.map fun k => (k.1, k.2, s.univQ k.1 k.2)) := by
    unfold fillUniv qKeys
    rw [List.map_map]
    rfl
  rw [e₁, e₂]
  refine s.compileVT_withQueries_iff ts g (fun k hk x => ?_) y
  rw [s.mem_slvalsT_fill hn₂, s.mem_slvalsT_fill hn₁]
  refine and_congr_left fun _ => ?_
  have hk2 : Prog.nrm s k.2 = k.2 := by
    rcases List.mem_append.1 hk with hk' | hk'
    · obtain ⟨w, -, hkw⟩ := List.mem_flatMap.1 hk'
      exact s.nrm_of_mem_spaceKeys hkw
    · obtain ⟨w, -, hkw⟩ := List.mem_flatMap.1 hk'
      exact s.nrm_of_mem_spaceKeys hkw
  rw [List.mem_dedup, List.mem_filter, decide_eq_true_eq, hk2]
  exact ⟨fun h => h.1, fun h => ⟨h, hK k hk⟩⟩

end Shape

end Trim

end SymPlGH.Decision.Compile.Bal
