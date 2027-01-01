module

public import SymPlGH.Paper.RealHadamard.PrefixSums

/-!
# Runs of the Euler reduction in the names of the original graph

A run of the Euler reduction is recorded as a list of steps naming original vertices and
edge occurrences: delete the parallel pair `e`, `f`; sum the isolated vertex `z`; sum the
vertex `z` of degree two with edges `e₁` to `u` and `e₂` to `v`, identifying `v` with `u`.
Replaying the steps keeps a flat state: the vertices still present, the edge occurrences
deleted so far, and the map sending every original vertex to the representative of its
cluster. The current graph has the present vertices and the remaining edge occurrences,
with endpoints read through the representative map.

A list of steps that are legal one after the other is an initial segment of the reduction
(`EulerSegment`), whose current graph is the flat current graph
(`FlatState.LegalRun.exists_segment`). A legal list that removes every vertex is a run
(`FlatState.LegalRun.euler_reduction`). With the prefix sums of `PrefixSums`, the conditional
sums become formulas on the flat current graph (`FlatState.LegalRun.sum_extending`,
`FlatState.LegalRun.sum_prefix`).
-/

@[expose] public section

namespace SymPlGH.Paper.RealHadamard

open PlanarCounting.Statement SymPlGH.Paper.Example

variable {V E : Type}

/-- One step of the Euler reduction, in the names of the original graph. -/
inductive EulerStep (V E : Type) where
  /-- Delete the two parallel edge occurrences `e`, `f`. -/
  | parallel (e f : E)
  /-- Sum the isolated vertex `z`. -/
  | isolated (z : V)
  /-- Sum the vertex `z` of degree two, with edges `e₁` to `u` and `e₂` to `v`, and identify
  `v` with `u`. -/
  | degreeTwo (z u v : V) (e₁ e₂ : E)

/-- The number of degree-two eliminations of a step. -/
def EulerStep.merges : EulerStep V E → ℕ
  | .degreeTwo .. => 1
  | _ => 0

/-- The number of isolated vertices summed by a step. -/
def EulerStep.isolates : EulerStep V E → ℕ
  | .isolated _ => 1
  | _ => 0

/-- The state of a replay: the vertices present, the edge occurrences deleted, and the
representative of the cluster of every original vertex. -/
structure FlatState (V E : Type) where
  alive : Finset V
  gone : Finset E
  rep : V → V

namespace FlatState

/-- The state before any step. -/
def initial [Fintype V] : FlatState V E := ⟨Finset.univ, ∅, id⟩

/-- The current source of an edge occurrence. -/
def src (G : MultiGraph V E) (S : FlatState V E) (e : E) : V := S.rep (G.src e)

/-- The current target of an edge occurrence. -/
def dst (G : MultiGraph V E) (S : FlatState V E) (e : E) : V := S.rep (G.dst e)

/-- In the current graph, the edge occurrence `e` joins `x` and `y`. -/
def Joins (G : MultiGraph V E) (S : FlatState V E) (e : E) (x y : V) : Prop :=
  (S.src G e = x ∧ S.dst G e = y) ∨ (S.src G e = y ∧ S.dst G e = x)

variable [DecidableEq V] [DecidableEq E]

/-- The state after one step. -/
def next (S : FlatState V E) : EulerStep V E → FlatState V E
  | .parallel e f => ⟨S.alive, insert e (insert f S.gone), S.rep⟩
  | .isolated z => ⟨S.alive.erase z, S.gone, S.rep⟩
  | .degreeTwo z u v e₁ e₂ =>
      ⟨(S.alive.erase z).erase v, insert e₁ (insert e₂ S.gone),
        fun x => if S.rep x = v then u else S.rep x⟩

/-- A step is legal in the current graph: the rules of `EulerReduction`. -/
def Legal (G : MultiGraph V E) (S : FlatState V E) : EulerStep V E → Prop
  | .parallel e f => e ∉ S.gone ∧ f ∉ S.gone ∧ e ≠ f ∧ S.Joins G f (S.src G e) (S.dst G e)
  | .isolated z => z ∈ S.alive ∧ ∀ e, e ∉ S.gone → S.src G e ≠ z ∧ S.dst G e ≠ z
  | .degreeTwo z u v e₁ e₂ =>
      z ∈ S.alive ∧ u ∈ S.alive ∧ v ∈ S.alive ∧ e₁ ∉ S.gone ∧ e₂ ∉ S.gone ∧
        S.Joins G e₁ z u ∧ S.Joins G e₂ z v ∧
        (∀ e, e ∉ S.gone → (S.src G e = z ∨ S.dst G e = z) → e = e₁ ∨ e = e₂) ∧
        u ≠ z ∧ v ≠ z ∧ u ≠ v

/-- The state after a list of steps. -/
def run (S : FlatState V E) : List (EulerStep V E) → FlatState V E
  | [] => S
  | s :: ss => (S.next s).run ss

/-- Every step of the list is legal in the state reached before it. -/
def LegalRun (G : MultiGraph V E) : FlatState V E → List (EulerStep V E) → Prop
  | _, [] => True
  | S, s :: ss => S.Legal G s ∧ LegalRun G (S.next s) ss

end FlatState

/-- The current graph `G'` of a segment, with representatives `ι` and edge occurrences named
by `κ`, is the current graph of the flat state `S`: `ι` is a bijection onto the present
vertices, `κ` onto the remaining edge occurrences, and endpoints correspond. -/
structure Represents (G : MultiGraph V E) (S : FlatState V E) {V' E' : Type}
    (G' : MultiGraph V' E') (ι : V' → V) (κ : E' → E) : Prop where
  vinj : Function.Injective ι
  vmem : ∀ x, ι x ∈ S.alive
  vsurj : ∀ y ∈ S.alive, ∃ x, ι x = y
  einj : Function.Injective κ
  emem : ∀ e, κ e ∉ S.gone
  esurj : ∀ e, e ∉ S.gone → ∃ e', κ e' = e
  src_eq : ∀ e, ι (G'.src e) = S.src G (κ e)
  dst_eq : ∀ e, ι (G'.dst e) = S.dst G (κ e)

/-- Two segments compose. -/
theorem EulerSegment.trans {V' E' V'' E'' : Type} {G' : MultiGraph V' E'}
    {G'' : MultiGraph V'' E''} {G : MultiGraph V E} {ι : V' → V} {r c : ℕ}
    (h : EulerSegment G' G ι r c) {ι' : V'' → V'} {r' c' : ℕ}
    (h' : EulerSegment G'' G' ι' r' c') :
    EulerSegment G'' G (fun x => ι (ι' x)) (r + r') (c + c') := by
  induction h with
  | refl =>
    rw [zero_add, zero_add]
    exact h'
  | parallel G e f hef hsame _ ih => exact .parallel G e f hef hsame ih
  | isolated G z hz _ ih =>
    rw [add_right_comm]
    exact .isolated G z hz ih
  | degreeTwo G z u v e₁ e₂ h₁ h₂ hinc hu hv huv _ ih =>
    rw [add_right_comm]
    exact .degreeTwo G z u v e₁ e₂ h₁ h₂ hinc hu hv huv ih

section Steps

variable [DecidableEq V] [DecidableEq E] {G : MultiGraph V E} {S : FlatState V E}
  {V' E' : Type} {G' : MultiGraph V' E'} {ι : V' → V} {κ : E' → E}

omit [DecidableEq V] [DecidableEq E] in
theorem Represents.joins (hR : Represents G S G' ι κ) {e' : E'} {x y : V'}
    (h : S.Joins G (κ e') (ι x) (ι y)) : Joins G' e' x y := by
  unfold FlatState.Joins at h
  rw [← hR.src_eq, ← hR.dst_eq] at h
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨hR.vinj h1, hR.vinj h2⟩
  · exact Or.inr ⟨hR.vinj h1, hR.vinj h2⟩

omit [DecidableEq V] in
theorem Represents.edges_insert (hR : Represents G S G' ι κ) {e f : E} {e' f' : E'}
    (he : κ e' = e) (hf : κ f' = f) :
    Function.Injective (fun x : {x : E' // x ≠ e' ∧ x ≠ f'} => κ x.1) ∧
      (∀ x : {x : E' // x ≠ e' ∧ x ≠ f'}, κ x.1 ∉ insert e (insert f S.gone)) ∧
      (∀ y, y ∉ insert e (insert f S.gone) → ∃ x : {x : E' // x ≠ e' ∧ x ≠ f'}, κ x.1 = y) := by
  refine ⟨fun x y h => Subtype.ext (hR.einj h), fun x => ?_, fun y hy => ?_⟩
  · simp only [Finset.mem_insert, not_or]
    exact ⟨fun h => x.2.1 (hR.einj (h.trans he.symm)),
      fun h => x.2.2 (hR.einj (h.trans hf.symm)), hR.emem x.1⟩
  · simp only [Finset.mem_insert, not_or] at hy
    obtain ⟨x, hx⟩ := hR.esurj y hy.2.2
    refine ⟨⟨x, fun h => hy.1 ?_, fun h => hy.2.1 ?_⟩, hx⟩
    · rw [← hx, h, he]
    · rw [← hx, h, hf]

/-- Deleting a legal parallel pair. -/
theorem Represents.parallel (hR : Represents G S G' ι κ) {e f : E}
    (hL : S.Legal G (.parallel e f)) :
    ∃ (e' f' : E') (_ : e' ≠ f') (_ : Joins G' f' (G'.src e') (G'.dst e')),
      Represents G (S.next (.parallel e f)) (deleteTwo G' e' f') ι (fun x => κ x.1) := by
  obtain ⟨he, hf, hef, hj⟩ := hL
  obtain ⟨e', rfl⟩ := hR.esurj e he
  obtain ⟨f', rfl⟩ := hR.esurj f hf
  have hef' : e' ≠ f' := fun h => hef (congrArg κ h)
  refine ⟨e', f', hef', hR.joins (by rw [hR.src_eq, hR.dst_eq]; exact hj), ?_⟩
  obtain ⟨i, m, s⟩ := hR.edges_insert (rfl : κ e' = κ e') (rfl : κ f' = κ f')
  exact ⟨hR.vinj, hR.vmem, hR.vsurj, i, m, s, fun x => hR.src_eq x.1, fun x => hR.dst_eq x.1⟩

/-- Summing a legal isolated vertex. -/
theorem Represents.isolated (hR : Represents G S G' ι κ) {z : V}
    (hL : S.Legal G (.isolated z)) :
    ∃ (z' : V') (hz : ∀ e, G'.src e ≠ z' ∧ G'.dst e ≠ z'),
      Represents G (S.next (.isolated z)) (deleteVertex G' z' hz) (fun x => ι x.1) κ := by
  obtain ⟨hzA, hz⟩ := hL
  obtain ⟨z', rfl⟩ := hR.vsurj z hzA
  have hz' : ∀ e, G'.src e ≠ z' ∧ G'.dst e ≠ z' := by
    intro e
    have := hz (κ e) (hR.emem e)
    rw [← hR.src_eq, ← hR.dst_eq] at this
    exact ⟨fun h => this.1 (by rw [h]), fun h => this.2 (by rw [h])⟩
  refine ⟨z', hz', ⟨fun x y h => Subtype.ext (hR.vinj h), fun x => ?_, fun y hy => ?_,
    hR.einj, hR.emem, hR.esurj, fun e => hR.src_eq e, fun e => hR.dst_eq e⟩⟩
  · exact Finset.mem_erase.mpr ⟨fun h => x.2 (hR.vinj h), hR.vmem x.1⟩
  · obtain ⟨hy1, hy2⟩ := Finset.mem_erase.mp hy
    obtain ⟨x, rfl⟩ := hR.vsurj y hy2
    exact ⟨⟨x, fun h => hy1 (by rw [h])⟩, rfl⟩

/-- Summing a legal vertex of degree two. -/
theorem Represents.degreeTwo (hR : Represents G S G' ι κ) {z u v : V} {e₁ e₂ : E}
    (hL : S.Legal G (.degreeTwo z u v e₁ e₂)) :
    ∃ (z' u' v' : V') (e₁' e₂' : E') (_ : Joins G' e₁' z' u') (_ : Joins G' e₂' z' v')
      (hinc : ∀ e, (G'.src e = z' ∨ G'.dst e = z') → e = e₁' ∨ e = e₂')
      (hu : u' ≠ z') (_ : v' ≠ z') (huv : u' ≠ v'),
      Represents G (S.next (.degreeTwo z u v e₁ e₂)) (mergeAt G' hinc hu huv)
        (fun x => ι x.1) (fun x => κ x.1) := by
  obtain ⟨hzA, huA, hvA, he₁, he₂, hj₁, hj₂, hinc, hu, hv, huv⟩ := hL
  obtain ⟨z', rfl⟩ := hR.vsurj z hzA
  obtain ⟨u', rfl⟩ := hR.vsurj u huA
  obtain ⟨v', rfl⟩ := hR.vsurj v hvA
  obtain ⟨e₁', rfl⟩ := hR.esurj e₁ he₁
  obtain ⟨e₂', rfl⟩ := hR.esurj e₂ he₂
  have hinc' : ∀ e, (G'.src e = z' ∨ G'.dst e = z') → e = e₁' ∨ e = e₂' := by
    intro e he
    have h := hinc (κ e) (hR.emem e) (by
      rw [← hR.src_eq, ← hR.dst_eq]
      rcases he with h | h
      · exact Or.inl (by rw [h])
      · exact Or.inr (by rw [h]))
    rcases h with h | h
    · exact Or.inl (hR.einj h)
    · exact Or.inr (hR.einj h)
  have hu' : u' ≠ z' := fun h => hu (by rw [h])
  have hv' : v' ≠ z' := fun h => hv (by rw [h])
  have huv' : u' ≠ v' := fun h => huv (by rw [h])
  refine ⟨z', u', v', e₁', e₂', hR.joins hj₁, hR.joins hj₂, hinc', hu', hv', huv', ?_⟩
  obtain ⟨i, m, s⟩ := hR.edges_insert (rfl : κ e₁' = κ e₁') (rfl : κ e₂' = κ e₂')
  have hmerge : ∀ (y : V') (hy : y ≠ z'),
      ι (mergeVertex hu' huv' y hy).1 = if ι y = ι v' then ι u' else ι y := by
    intro y hy
    unfold mergeVertex
    by_cases h : y = v'
    · subst h; simp
    · simp only [h, dite_false, ite_eq_right (fun h' => h (hR.vinj h'))]
  refine ⟨fun x y h => Subtype.ext (hR.vinj h), fun x => ?_, fun y hy => ?_, i, m, s,
    fun x => ?_, fun x => ?_⟩
  · exact Finset.mem_erase.mpr ⟨fun h => x.2.2 (hR.vinj h), Finset.mem_erase.mpr
      ⟨fun h => x.2.1 (hR.vinj h), hR.vmem x.1⟩⟩
  · obtain ⟨hy1, hy2⟩ := Finset.mem_erase.mp hy
    obtain ⟨hy3, hy4⟩ := Finset.mem_erase.mp hy2
    obtain ⟨x, rfl⟩ := hR.vsurj y hy4
    exact ⟨⟨x, fun h => hy3 (by rw [h]), fun h => hy1 (by rw [h])⟩, rfl⟩
  · rw [show (mergeAt G' hinc' hu' huv').src x =
        mergeVertex hu' huv' (G'.src x.1) (src_ne_of_mergeAt hinc' x) from rfl, hmerge,
      hR.src_eq]
    rfl
  · rw [show (mergeAt G' hinc' hu' huv').dst x =
        mergeVertex hu' huv' (G'.dst x.1) (dst_ne_of_mergeAt hinc' x) from rfl, hmerge,
      hR.dst_eq]
    rfl

/-- One legal step extends a segment, keeping the correspondence with the flat state. -/
theorem Represents.step (hR : Represents G S G' ι κ) {s : EulerStep V E} (hL : S.Legal G s)
    {r c : ℕ} (hseg : EulerSegment G' G ι r c) :
    ∃ (V'' E'' : Type) (G'' : MultiGraph V'' E'') (ι'' : V'' → V) (κ'' : E'' → E),
      EulerSegment G'' G ι'' (r + s.merges) (c + s.isolates) ∧
        Represents G (S.next s) G'' ι'' κ'' := by
  cases s with
  | parallel e f =>
    obtain ⟨e', f', hef, hsame, hR'⟩ := hR.parallel hL
    exact ⟨_, _, _, _, _, hseg.trans (.parallel G' e' f' hef hsame .refl), hR'⟩
  | isolated z =>
    obtain ⟨z', hz, hR'⟩ := hR.isolated hL
    exact ⟨_, _, _, _, _, hseg.trans (.isolated G' z' hz .refl), hR'⟩
  | degreeTwo z u v e₁ e₂ =>
    obtain ⟨z', u', v', e₁', e₂', h₁, h₂, hinc, hu, hv, huv, hR'⟩ := hR.degreeTwo hL
    exact ⟨_, _, _, _, _,
      hseg.trans (.degreeTwo G' z' u' v' e₁' e₂' h₁ h₂ hinc hu hv huv .refl), hR'⟩

end Steps

namespace FlatState

variable [DecidableEq V] [DecidableEq E] {G : MultiGraph V E}

/-- The number of degree-two eliminations of a list of steps. -/
def merges (ss : List (EulerStep V E)) : ℕ := (ss.map EulerStep.merges).sum

/-- The number of isolated vertices summed by a list of steps. -/
def isolates (ss : List (EulerStep V E)) : ℕ := (ss.map EulerStep.isolates).sum

theorem LegalRun.exists_segment_of {ss : List (EulerStep V E)} :
    ∀ {S : FlatState V E} {V' E' : Type} {G' : MultiGraph V' E'} {ι : V' → V} {κ : E' → E}
      {r c : ℕ}, EulerSegment G' G ι r c → Represents G S G' ι κ → LegalRun G S ss →
      ∃ (V'' E'' : Type) (G'' : MultiGraph V'' E'') (ι'' : V'' → V) (κ'' : E'' → E),
        EulerSegment G'' G ι'' (r + merges ss) (c + isolates ss) ∧
          Represents G (S.run ss) G'' ι'' κ'' := by
  induction ss with
  | nil =>
    intro S V' E' G' ι κ r c hseg hR _
    exact ⟨_, _, G', ι, κ, by simpa [merges, isolates] using hseg, hR⟩
  | cons s ss ih =>
    intro S V' E' G' ι κ r c hseg hR hL
    obtain ⟨V₁, E₁, G₁, ι₁, κ₁, hseg₁, hR₁⟩ := hR.step hL.1 hseg
    obtain ⟨V₂, E₂, G₂, ι₂, κ₂, hseg₂, hR₂⟩ := ih hseg₁ hR₁ hL.2
    refine ⟨V₂, E₂, G₂, ι₂, κ₂, ?_, hR₂⟩
    have hm : r + s.merges + merges ss = r + merges (s :: ss) := by
      simp [merges, add_assoc]
    have hi : c + s.isolates + isolates ss = c + isolates (s :: ss) := by
      simp [isolates, add_assoc]
    rw [← hm, ← hi]
    exact hseg₂

omit [DecidableEq V] [DecidableEq E] in
theorem represents_initial [Fintype V] : Represents G (initial : FlatState V E) G id id :=
  ⟨Function.injective_id, fun _ => Finset.mem_univ _, fun y _ => ⟨y, rfl⟩,
    Function.injective_id, fun _ => Finset.notMem_empty _, fun e _ => ⟨e, rfl⟩,
    fun _ => rfl, fun _ => rfl⟩

/-- **A legal list of steps is an initial segment of the Euler reduction** whose current
graph is the flat current graph of the replay. -/
theorem LegalRun.exists_segment [Fintype V] {ss : List (EulerStep V E)}
    (h : LegalRun G initial ss) :
    ∃ (V' E' : Type) (G' : MultiGraph V' E') (ι : V' → V) (κ : E' → E),
      EulerSegment G' G ι (merges ss) (isolates ss) ∧ Represents G (initial.run ss) G' ι κ := by
  have := LegalRun.exists_segment_of (EulerSegment.refl (G' := G)) represents_initial h
  simpa using this

/-- A legal list of steps that removes every vertex is a run of the Euler reduction. -/
theorem LegalRun.euler_reduction [Fintype V] {ss : List (EulerStep V E)}
    (h : LegalRun G initial ss) (hempty : (initial.run ss : FlatState V E).alive = ∅) :
    EulerReduction G (merges ss) (isolates ss) := by
  obtain ⟨V', E', G', ι, κ, hseg, hR⟩ := h.exists_segment
  have hV : IsEmpty V' := ⟨fun x => by simpa [hempty] using hR.vmem x⟩
  simpa using hseg.append (EulerReduction.empty G' hV)

end FlatState

section Sums

variable [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] {G : MultiGraph V E}
  {q : ℕ} {H : Matrix (Fin q) (Fin q) ℤ}

/-- The product over the remaining edge occurrences of the flat current graph. -/
def flatProduct (G : MultiGraph V E) (H : Matrix (Fin q) (Fin q) ℤ) (side : V → Bool)
    (S : FlatState V E) (a : V → Fin q) : ℤ :=
  ∏ e ∈ Finset.univ.filter (fun e => e ∉ S.gone), sidedFactor H side a (S.src G e) (S.dst G e)

omit [Fintype V] [DecidableEq V] in
theorem Represents.prod_eq {S : FlatState V E} {V' E' : Type} [Fintype E']
    {G' : MultiGraph V' E'} {ι : V' → V} {κ : E' → E} (hR : Represents G S G' ι κ)
    (side : V → Bool) (a : V → Fin q) :
    ∏ e, sidedFactor H (fun x => side (ι x)) (fun x => a (ι x)) (G'.src e) (G'.dst e) =
      flatProduct G H side S a := by
  have himage : Finset.univ.image κ = Finset.univ.filter (fun e => e ∉ S.gone) := by
    ext e
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter]
    exact ⟨fun ⟨e', he'⟩ => he' ▸ hR.emem e', fun he => hR.esurj e he⟩
  rw [flatProduct, ← himage, Finset.prod_image (fun x _ y _ h => hR.einj h)]
  refine Finset.prod_congr rfl fun e _ => ?_
  change sidedFactor H side a (ι (G'.src e)) (ι (G'.dst e)) = _
  rw [hR.src_eq, hR.dst_eq]

/-- **The conditional sum at a menu boundary, flat form.** After a legal list of steps, for
any colouring `a'`, the sum over the colourings agreeing with `a'` at the present vertices is
`q^(r+c)` times the product over the remaining edge occurrences, with endpoints read through
the representatives. -/
theorem FlatState.LegalRun.sum_extending (hH : IsRealHadamard H) {ss : List (EulerStep V E)}
    (h : FlatState.LegalRun G FlatState.initial ss) {side : V → Bool} (hside : G.ProperSide side)
    (a' : V → Fin q) :
    ∑ a ∈ Finset.univ.filter
        (fun a : V → Fin q => ∀ y ∈ (FlatState.initial.run ss : FlatState V E).alive, a y = a' y),
        ∏ e, sidedFactor H side a (G.src e) (G.dst e) =
      (q : ℤ) ^ (FlatState.merges ss + FlatState.isolates ss) *
        flatProduct G H side (FlatState.initial.run ss) a' := by
  obtain ⟨V', E', G', ι, κ, hseg, hR⟩ := h.exists_segment
  classical
  have : Fintype V' := Fintype.ofInjective ι hR.vinj
  have : Fintype E' := Fintype.ofInjective κ hR.einj
  have hs := hseg.sum_extending hH hside (fun x => a' (ι x))
  rw [hR.prod_eq] at hs
  rw [← hs]
  refine Finset.sum_congr (Finset.filter_congr fun a _ => ?_) fun _ _ => rfl
  constructor
  · intro ha
    funext x
    exact ha (ι x) (hR.vmem x)
  · intro ha y hy
    obtain ⟨x, rfl⟩ := hR.vsurj y hy
    exact congrFun ha x

/-- **Prefix sums within a menu, flat form.** After a legal list of steps, let `R` be a set of
present vertices whose colours are read, with values `β`. The sum over the colourings agreeing
with `β` on `R` is `q^(r+c)` times the sum of the flat products over the colourings that
agree with `β` off the unread present vertices. -/
theorem FlatState.LegalRun.sum_prefix (hH : IsRealHadamard H) {ss : List (EulerStep V E)}
    (h : FlatState.LegalRun G FlatState.initial ss) {side : V → Bool} (hside : G.ProperSide side)
    (R : Finset V) (hR : R ⊆ (FlatState.initial.run ss : FlatState V E).alive) (β : V → Fin q) :
    ∑ a ∈ Finset.univ.filter (fun a : V → Fin q => ∀ y ∈ R, a y = β y),
        ∏ e, sidedFactor H side a (G.src e) (G.dst e) =
      (q : ℤ) ^ (FlatState.merges ss + FlatState.isolates ss) *
        ∑ a' ∈ Finset.univ.filter (fun a' : V → Fin q =>
            ∀ y, y ∉ (FlatState.initial.run ss : FlatState V E).alive \ R → a' y = β y),
          flatProduct G H side (FlatState.initial.run ss) a' := by
  set A := (FlatState.initial.run ss : FlatState V E).alive with hA
  rw [Finset.mul_sum]
  let g : (V → Fin q) → (V → Fin q) := fun a y => if y ∈ A \ R then a y else β y
  rw [← Finset.sum_fiberwise_of_maps_to
    (t := Finset.univ.filter (fun a' : V → Fin q => ∀ y, y ∉ A \ R → a' y = β y)) (g := g)
    (by
      intro a _
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, g]
      intro y hy
      rw [ite_eq_right hy])]
  refine Finset.sum_congr rfl fun a' ha' => ?_
  rw [← h.sum_extending hH hside a', Finset.filter_filter]
  refine Finset.sum_congr (Finset.filter_congr fun a _ => ?_) fun _ _ => rfl
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha'
  constructor
  · rintro ⟨haR, rfl⟩ y hy
    simp only [g]
    split_ifs with h'
    · rfl
    · have hyR : y ∈ R := by
        by_contra hyR
        exact h' (Finset.mem_sdiff.mpr ⟨hy, hyR⟩)
      exact haR y hyR
  · intro ha
    refine ⟨fun y hy => (ha y (hR hy)).trans (ha' y fun h' => (Finset.mem_sdiff.mp h').2 hy),
      funext fun y => ?_⟩
    simp only [g]
    split_ifs with h'
    · exact ha y (Finset.mem_sdiff.mp h').1
    · exact (ha' y h').symm

end Sums

end SymPlGH.Paper.RealHadamard
