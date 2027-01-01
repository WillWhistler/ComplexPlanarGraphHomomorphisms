module

public import SymPlGH.Problem.Ising.IsingSpinSiteExpansion
public import SymPlGH.Problem.Degree.DegreeWeighted
public import SymPlGH.Problem.Two.TwoSorted

/-!
# The fixed-presentation Ising identity

Lemma 4.3, in both modes. This is an identity at every datum: it has no
nonhardness premise.

Let the colours carry a core label `a`, a word `s ∈ 𝔽₂^e` and a phase `θ`, and let

  `B x y = λ θ_x θ_y H(a_x, a_y) ∏_ν κ_ν^{s_ν(x) ⊕ s_ν(y)}`.

Suppose that at every degree `l` the moments of the phases satisfy the common
character law `∑_{x ∈ (a,s)} θ_x^l = (∑_{x ∈ (a,0)} θ_x^l) (-1)^{b(l)·s}`
(Theorem 23.3), with zero allowed. Then on every finite multigraph, with loops,
parallel edges and isolated vertices,

  `Z_B(G) = Z_{B₀}(G) ∏_ν I(G, {v : b(deg v)_ν = 1}; κ_ν)`

where `B₀` is the restriction to the zero word and `I` is the Ising sum with
sign insertions (`siteInsertedIsingSum`). The core `H` need not be symmetric
and no Hadamard or torsion condition is used.

`gridSum_factor` is the identity on vertex-dependent colour types. The
ordinary form is `homSum_gridForm_factor` and `value_gridForm_factor`; the
sorted form, with independent data on the two shores, is
`sortedSum_gridForm_factor` and `bareValue_gridForm_factor`.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Structure.Grid

open PlanarCounting.Statement SymPlGH.GHStatement
open scoped BigOperators

section Algebra

variable {K : Type} [Field K]

/-- The two-state character `(-1)^c`. -/
def spin (c : Fin 2) : K := if c = 0 then 1 else -1

/-- The grid factor `T(s,u) = ∏_ν κ_ν^{s_ν ⊕ u_ν}`. -/
def gridFactor {e : ℕ} (κ : Fin e → K) (s u : Fin e → Fin 2) : K :=
  ∏ ν, if s ν = u ν then 1 else κ ν

/-- The sign character `(-1)^{b·s}` of the grid `𝔽₂^e`. -/
def signCharacter {e : ℕ} (b : Fin e → Bool) (s : Fin e → Fin 2) : K :=
  ∏ ν, spin (s ν) ^ (if b ν then 1 else 0)

/-- The grid factor on the diagonal is one. -/
@[simp] theorem gridFactor_self {e : ℕ} (κ : Fin e → K) (s : Fin e → Fin 2) :
    gridFactor κ s s = 1 := by
  simp [gridFactor]

/-- Every sign character is 1 at zero. -/
@[simp] theorem signCharacter_zero {e : ℕ} (b : Fin e → Bool) :
    signCharacter (K := K) b 0 = 1 := by
  simp [signCharacter, spin]

/-- Summing a product over the fibres of a vertexwise classification. -/
theorem sum_pi_fibres {V : Type} [Fintype V] [DecidableEq V] {C : V → Type}
    [∀ v, Fintype (C v)] {Y : Type} [Fintype Y] [DecidableEq Y]
    (cls : ∀ v, C v → Y) (f : (V → Y) → K) (g : ∀ v, C v → K) :
    ∑ σ : (∀ v, C v), f (fun v => cls v (σ v)) * ∏ v, g v (σ v) =
      ∑ κ : V → Y, f κ * ∏ v, ∑ c ∈ Finset.univ.filter (fun c => cls v c = κ v), g v c := by
  classical
  simp_rw [Finset.prod_univ_sum, Finset.mul_sum]
  rw [← Finset.sum_fiberwise Finset.univ (fun σ : (∀ v, C v) => fun v => cls v (σ v))]
  refine Finset.sum_congr rfl fun κ _ => ?_
  have hpi : Fintype.piFinset (fun v => Finset.univ.filter (fun c => cls v c = κ v)) =
      Finset.univ.filter (fun σ : (∀ v, C v) => (fun v => cls v (σ v)) = κ) := by
    ext σ
    simp [Fintype.mem_piFinset, funext_iff]
  rw [hpi]
  refine Finset.sum_congr rfl fun σ hσ => ?_
  rw [(Finset.mem_filter.mp hσ).2]

/-- Independent grid layers: the sum over words of the grid factors and the
sign insertions is a product of site-inserted Ising sums. -/
theorem sum_grid_layers {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
    [DecidableEq E] (G : MultiGraph V E) {e : ℕ} (κ : Fin e → K)
    (sites : V → Fin e → Bool) :
    ∑ s : V → Fin e → Fin 2,
        (∏ ε, gridFactor κ (s (G.src ε)) (s (G.dst ε))) *
          ∏ v, signCharacter (sites v) (s v) =
      ∏ ν, siteInsertedIsingSum G (fun _ => κ ν) (fun v => sites v ν) := by
  classical
  have hterm (s : V → Fin e → Fin 2) :
      (∏ ε, gridFactor κ (s (G.src ε)) (s (G.dst ε))) *
          ∏ v, signCharacter (sites v) (s v) =
        ∏ ν, ((∏ v, (spin (s v ν) : K) ^ (if sites v ν then 1 else 0)) *
          ∏ ε, if s (G.src ε) ν = s (G.dst ε) ν then 1 else κ ν) := by
    simp only [gridFactor, signCharacter]
    rw [Finset.prod_comm (s := Finset.univ) (t := Finset.univ)
      (f := fun (ε : E) (ν : Fin e) =>
        if s (G.src ε) ν = s (G.dst ε) ν then (1 : K) else κ ν)]
    rw [Finset.prod_comm (s := Finset.univ) (t := Finset.univ)
      (f := fun (v : V) (ν : Fin e) => (spin (s v ν) : K) ^ (if sites v ν then 1 else 0))]
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun ν _ => mul_comm _ _
  simp_rw [hterm]
  calc
    (∑ s : V → Fin e → Fin 2, ∏ ν,
        ((∏ v, (spin (s v ν) : K) ^ (if sites v ν then 1 else 0)) *
          ∏ ε, if s (G.src ε) ν = s (G.dst ε) ν then 1 else κ ν)) =
        ∑ t : Fin e → V → Fin 2, ∏ ν,
          ((∏ v, (spin (t ν v) : K) ^ (if sites v ν then 1 else 0)) *
            ∏ ε, if t ν (G.src ε) = t ν (G.dst ε) then 1 else κ ν) := by
      apply Fintype.sum_equiv (Equiv.piComm (fun (_ : V) (_ : Fin e) => Fin 2))
      intro s
      rfl
    _ = ∏ ν, ∑ t : V → Fin 2,
          ((∏ v, (spin (t v) : K) ^ (if sites v ν then 1 else 0)) *
            ∏ ε, if t (G.src ε) = t (G.dst ε) then 1 else κ ν) := by
      rw [Fintype.prod_sum]
    _ = _ := by
      refine Finset.prod_congr rfl fun ν _ => ?_
      rfl

/-- **(Lemma 4.3), the Ising factorization, on vertex-dependent colour types.** Each vertex `v` has
colours `C v` with a core label, a word and a phase. If at every vertex the
phase moments obey a character law with moment `moment v a l` and character
`character v l`, the graph sum is the core sum with those moments times one
Ising sum per grid coordinate. The vertex weight `θ^{deg v}` collects both
ends of every edge, so a loop contributes twice and an isolated vertex its
degree-zero moment. -/
theorem gridSum_factor {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
    [DecidableEq E] (G : MultiGraph V E) {C : V → Type} [∀ v, Fintype (C v)]
    {m e : ℕ} (label : ∀ v, C v → Fin m) (word : ∀ v, C v → Fin e → Fin 2)
    (phase : ∀ v, C v → K) (scale : K) (core : Fin m → Fin m → K) (κ : Fin e → K)
    (moment : V → Fin m → ℕ → K) (character : V → ℕ → Fin e → Bool)
    (law : ∀ v a l s,
      ∑ c ∈ Finset.univ.filter (fun c => label v c = a ∧ word v c = s), phase v c ^ l =
        moment v a l * signCharacter (character v l) s) :
    ∑ σ : (∀ v, C v), ∏ ε, scale * phase _ (σ (G.src ε)) * phase _ (σ (G.dst ε)) *
        core (label _ (σ (G.src ε))) (label _ (σ (G.dst ε))) *
        gridFactor κ (word _ (σ (G.src ε))) (word _ (σ (G.dst ε))) =
      (∑ a : V → Fin m, (∏ ε, scale * core (a (G.src ε)) (a (G.dst ε))) *
          ∏ v, moment v (a v) (G.degree v)) *
        ∏ ν, siteInsertedIsingSum G (fun _ => κ ν)
          (fun v => character v (G.degree v) ν) := by
  classical
  let cls : ∀ v, C v → Fin m × (Fin e → Fin 2) := fun v c => (label v c, word v c)
  let f : (V → Fin m × (Fin e → Fin 2)) → K := fun k =>
    ∏ ε, scale * core (k (G.src ε)).1 (k (G.dst ε)).1 *
      gridFactor κ (k (G.src ε)).2 (k (G.dst ε)).2
  have hsplit (σ : ∀ v, C v) :
      (∏ ε, scale * phase _ (σ (G.src ε)) * phase _ (σ (G.dst ε)) *
        core (label _ (σ (G.src ε))) (label _ (σ (G.dst ε))) *
        gridFactor κ (word _ (σ (G.src ε))) (word _ (σ (G.dst ε)))) =
        f (fun v => cls v (σ v)) * ∏ v, phase v (σ v) ^ G.degree v := by
    rw [MultiGraph.prod_pow_degree G (fun v => phase v (σ v)), ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun ε _ => ?_
    simp only [cls]
    ring
  simp_rw [hsplit]
  rw [sum_pi_fibres cls f (fun v c => phase v c ^ G.degree v)]
  have hfibre (v : V) (k : Fin m × (Fin e → Fin 2)) :
      ∑ c ∈ Finset.univ.filter (fun c => cls v c = k), phase v c ^ G.degree v =
        moment v k.1 (G.degree v) * signCharacter (character v (G.degree v)) k.2 := by
    rw [← law v k.1 (G.degree v) k.2]
    congr 1
  simp_rw [hfibre]
  rw [Fintype.sum_equiv (Equiv.arrowProdEquivProdArrow V (fun _ => Fin m)
      (fun _ => Fin e → Fin 2)) _
    (fun p => ((∏ ε, scale * core (p.1 (G.src ε)) (p.1 (G.dst ε))) *
        ∏ v, moment v (p.1 v) (G.degree v)) *
      ((∏ ε, gridFactor κ (p.2 (G.src ε)) (p.2 (G.dst ε))) *
        ∏ v, signCharacter (character v (G.degree v)) (p.2 v)))]
  · rw [Fintype.sum_prod_type]
    dsimp only
    rw [← Finset.sum_mul_sum, sum_grid_layers]
  · intro k
    simp only [f, Equiv.arrowProdEquivProdArrow_apply, Finset.prod_mul_distrib]
    ring

/-- The same identity with no grid coordinates: the core sum with the
moments of the given colours. -/
theorem coreSum_eq {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
    [DecidableEq E] (G : MultiGraph V E) {C : V → Type} [∀ v, Fintype (C v)]
    {m : ℕ} (label : ∀ v, C v → Fin m) (phase : ∀ v, C v → K) (scale : K)
    (core : Fin m → Fin m → K) (moment : V → Fin m → ℕ → K)
    (law : ∀ v a l,
      ∑ c ∈ Finset.univ.filter (fun c => label v c = a), phase v c ^ l = moment v a l) :
    ∑ σ : (∀ v, C v), ∏ ε, scale * phase _ (σ (G.src ε)) * phase _ (σ (G.dst ε)) *
        core (label _ (σ (G.src ε))) (label _ (σ (G.dst ε))) =
      ∑ a : V → Fin m, (∏ ε, scale * core (a (G.src ε)) (a (G.dst ε))) *
          ∏ v, moment v (a v) (G.degree v) := by
  classical
  have h := gridSum_factor (K := K) G label (fun _ _ => (0 : Fin 0 → Fin 2)) phase scale core
    Fin.elim0 moment (fun _ _ => Fin.elim0) (fun v a l s => by
      rw [Subsingleton.elim s 0]
      simp only [signCharacter_zero, mul_one, and_true]
      exact law v a l)
  simpa [gridFactor] using h

end Algebra

section Ordinary

variable {K : Type} [Field K]

/-- The graph sum `Z_B(G)` with an arbitrary finite colour type. -/
def homSum {V E X : Type} [Fintype V] [DecidableEq V] [Fintype E] [Fintype X]
    (G : MultiGraph V E) (B : X → X → K) : K :=
  ∑ σ : V → X, ∏ ε, B (σ (G.src ε)) (σ (G.dst ε))

/-- The data of Theorem 22.8 at a symmetric or ordinary edge: core labels, words,
phases, scalar, core and Ising parameters, with the entry formula. Neither
symmetry of the core nor any torsion is part of the data. -/
structure GridForm {X : Type} (B : X → X → K) where
  classes : ℕ
  bits : ℕ
  label : X → Fin classes
  word : X → Fin bits → Fin 2
  scale : K
  phase : X → K
  core : Fin classes → Fin classes → K
  coupling : Fin bits → K
  entry : ∀ x y, B x y = scale * phase x * phase y * core (label x) (label y) *
    gridFactor coupling (word x) (word y)

namespace GridForm

variable {X : Type} [Fintype X] {B : X → X → K}

open Classical in
/-- The moment of the phases at degree `l` on the class `(a,s)`. -/
def moment (D : GridForm B) (a : Fin D.classes) (s : Fin D.bits → Fin 2) (l : ℕ) : K :=
  ∑ x ∈ Finset.univ.filter (fun x => D.label x = a ∧ D.word x = s), D.phase x ^ l

/-- Theorem 23.3: at every degree one sign character of the grid, independent of
the core label, relates every moment to the moment on the zero word. Both
sides may vanish. -/
def MomentLaw (D : GridForm B) (character : ℕ → Fin D.bits → Bool) : Prop :=
  ∀ l a s, D.moment a s l = D.moment a 0 l * signCharacter (character l) s

end GridForm

open Classical in
/-- **(for Corollary 4.6), ordinary mode, fixed presentation.** Under the moment law
(2), on every finite multigraph the graph sum is the sum of the restriction to
the zero word times one Ising sum with sign insertions per grid coordinate. -/
theorem homSum_gridForm_factor {X : Type} [Fintype X] {B : X → X → K}
    (D : GridForm B) {character : ℕ → Fin D.bits → Bool} (law : D.MomentLaw character)
    {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : MultiGraph V E) :
    homSum G B =
      homSum G (fun x y : {x // D.word x = 0} => B x y) *
        ∏ ν, siteInsertedIsingSum G (fun _ => D.coupling ν)
          (fun v => character (G.degree v) ν) := by
  classical
  have hB : homSum G B = ∑ σ : V → X, ∏ ε, D.scale * D.phase (σ (G.src ε)) *
      D.phase (σ (G.dst ε)) * D.core (D.label (σ (G.src ε))) (D.label (σ (G.dst ε))) *
      gridFactor D.coupling (D.word (σ (G.src ε))) (D.word (σ (G.dst ε))) := by
    unfold homSum
    simp_rw [D.entry]
  have h0 : homSum G (fun x y : {x // D.word x = 0} => B x y) =
      ∑ σ : V → {x // D.word x = 0}, ∏ ε, D.scale * D.phase (σ (G.src ε)).1 *
        D.phase (σ (G.dst ε)).1 *
        D.core (D.label (σ (G.src ε)).1) (D.label (σ (G.dst ε)).1) := by
    unfold homSum
    refine Finset.sum_congr rfl fun σ _ => Finset.prod_congr rfl fun ε _ => ?_
    dsimp only
    rw [D.entry, (σ (G.src ε)).2, (σ (G.dst ε)).2, gridFactor_self, mul_one]
  rw [hB, h0]
  rw [gridSum_factor (C := fun _ => X) G (fun _ => D.label) (fun _ => D.word)
    (fun _ => D.phase) D.scale D.core D.coupling (fun _ a l => D.moment a 0 l)
    (fun _ => character) (fun _ a l s => law l a s)]
  rw [coreSum_eq (C := fun _ => {x // D.word x = 0}) G (fun _ x => D.label x.1)
    (fun _ x => D.phase x.1) D.scale D.core (fun _ a l => D.moment a 0 l)]
  intro _ a l
  unfold GridForm.moment
  rw [Finset.sum_filter, Finset.sum_filter]
  rw [← Finset.sum_subtype (Finset.univ.filter fun x => D.word x = 0) (by simp)
    (fun x => if D.label x = a then D.phase x ^ l else 0)]
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hx : D.word x = 0 <;> by_cases ha : D.label x = a <;> simp [hx, ha]

end Ordinary

section Sorted

variable {K : Type} [Field K]

open SymPlGH.TwoSorted in
/-- The two-shore graph sum of the sorted problem `T(B)` with arbitrary finite
colour types on the shores. `bareValue P input = sortedSum input P.block`. -/
def sortedSum {X Y : Type} [Fintype X] [Fintype Y] (input : SymPlGH.TwoSorted.PlaneInput)
    (B : X → Y → K) : K :=
  ∑ σL : Fin input.val.leftVertices → X, ∑ σR : Fin input.val.rightVertices → Y,
    ∏ ε : Fin input.val.edges.length,
      B (σL ⟨(input.val.edges.get ε).1, ((Classical.choose input.property) ε).1⟩)
        (σR ⟨(input.val.edges.get ε).2, ((Classical.choose input.property) ε).2⟩)

/-- The typed cross-shore multigraph of a sorted input. -/
abbrev sortedGraph (input : SymPlGH.TwoSorted.PlaneInput) :
    MultiGraph (Fin input.val.leftVertices ⊕ Fin input.val.rightVertices)
      (Fin input.val.edges.length) :=
  input.val.toGraph (Classical.choose input.property)

/-- Colours of a vertex of a two-shore graph. -/
abbrev ShoreColours {L R : ℕ} (X Y : Type) : Fin L ⊕ Fin R → Type :=
  Sum.elim (fun _ => X) (fun _ => Y)

/-- The colour set at every shore vertex is finite. -/
instance ShoreColours.fintype {L R : ℕ} {X Y : Type} [Fintype X] [Fintype Y] :
    ∀ v, Fintype (ShoreColours (L := L) (R := R) X Y v)
  | .inl _ => inferInstanceAs (Fintype X)
  | .inr _ => inferInstanceAs (Fintype Y)

/-- Glue a function on each shore into a dependent function. -/
def shoreRec {L R : ℕ} {X Y : Type} {T : Type} (f : X → T) (g : Y → T) :
    ∀ v, ShoreColours (L := L) (R := R) X Y v → T
  | .inl _ => f
  | .inr _ => g

/-- A sum over separate left and right colourings equals the sum over shore colourings of all
    vertices. -/
theorem sortedSum_eq_pi {X Y : Type} [Fintype X] [Fintype Y]
    (input : SymPlGH.TwoSorted.PlaneInput) (F : (∀ v, ShoreColours X Y v) → K) :
    (∑ σL : Fin input.val.leftVertices → X, ∑ σR : Fin input.val.rightVertices → Y,
        F ((Equiv.sumPiEquivProdPi (ShoreColours (L := input.val.leftVertices)
          (R := input.val.rightVertices) X Y)).symm (σL, σR))) =
      ∑ σ : (∀ v, ShoreColours (L := input.val.leftVertices)
        (R := input.val.rightVertices) X Y v), F σ := by
  classical
  rw [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv (Equiv.sumPiEquivProdPi (ShoreColours X Y)).symm _ _ fun _ => rfl

/-- The data of Section 22 at a sorted edge, as used in Theorems 22.8 and 23.3: independent
labels, words and phases on the two shores. -/
structure SortedGridForm {X Y : Type} (B : X → Y → K) where
  classes : ℕ
  bits : ℕ
  leftLabel : X → Fin classes
  rightLabel : Y → Fin classes
  leftWord : X → Fin bits → Fin 2
  rightWord : Y → Fin bits → Fin 2
  scale : K
  leftPhase : X → K
  rightPhase : Y → K
  core : Fin classes → Fin classes → K
  coupling : Fin bits → K
  entry : ∀ x y, B x y = scale * leftPhase x * rightPhase y *
    core (leftLabel x) (rightLabel y) * gridFactor coupling (leftWord x) (rightWord y)

namespace SortedGridForm

variable {X Y : Type} [Fintype X] [Fintype Y] {B : X → Y → K}

open Classical in
/-- Left moments on the class `(a,s)` at degree `l`. -/
def leftMoment (D : SortedGridForm B) (a : Fin D.classes) (s : Fin D.bits → Fin 2)
    (l : ℕ) : K :=
  ∑ x ∈ Finset.univ.filter (fun x => D.leftLabel x = a ∧ D.leftWord x = s), D.leftPhase x ^ l

open Classical in
/-- Right moments on the class `(b,u)` at degree `l`. -/
def rightMoment (D : SortedGridForm B) (b : Fin D.classes) (u : Fin D.bits → Fin 2)
    (l : ℕ) : K :=
  ∑ y ∈ Finset.univ.filter (fun y => D.rightLabel y = b ∧ D.rightWord y = u),
    D.rightPhase y ^ l

/-- The character law on both shores (both sets of moments). -/
def MomentLaw (D : SortedGridForm B) (left right : ℕ → Fin D.bits → Bool) : Prop :=
  (∀ l a s, D.leftMoment a s l = D.leftMoment a 0 l * signCharacter (left l) s) ∧
    ∀ l b u, D.rightMoment b u l = D.rightMoment b 0 l * signCharacter (right l) u

end SortedGridForm

/-- Insertion sites of a sorted input: the left character on left vertices,
the right character on right vertices, read at the degree. -/
def sortedSites (input : SymPlGH.TwoSorted.PlaneInput) {e : ℕ}
    (left right : ℕ → Fin e → Bool) (ν : Fin e) :
    Fin input.val.leftVertices ⊕ Fin input.val.rightVertices → Bool := fun v =>
  Sum.elim (fun _ => left) (fun _ => right) v ((sortedGraph input).degree v) ν

private theorem filter_subtype_sum {X : Type} [Fintype X] {m e : ℕ}
    (label : X → Fin m) (word : X → Fin e → Fin 2) (f : X → K) (a : Fin m)
    [inst : Fintype {x // word x = 0}] :
    ∑ x ∈ Finset.univ.filter (fun x : {x // word x = 0} => label x.1 = a), f x.1 =
      ∑ x ∈ Finset.univ.filter (fun x => label x = a ∧ word x = 0), f x := by
  classical
  rw [Finset.sum_filter, Finset.sum_filter]
  rw [← Finset.sum_subtype (Finset.univ.filter fun x => word x = 0) (by simp)
    (fun x => if label x = a then f x else 0)]
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hx : word x = 0 <;> by_cases ha : label x = a <;> simp [hx, ha]

open Classical in
/-- **(for Corollary 4.6), the Ising factorization in sorted mode, fixed presentation.** With independent labels
and phases on the two shores and both moment laws, the two-shore sum is the
sum of the restriction to the two zero sheets times one Ising sum per grid
coordinate, with the character of the appropriate shore at every vertex. -/
theorem sortedSum_gridForm_factor {X Y : Type} [Fintype X] [Fintype Y] {B : X → Y → K}
    (D : SortedGridForm B) {left right : ℕ → Fin D.bits → Bool}
    (law : D.MomentLaw left right) (input : SymPlGH.TwoSorted.PlaneInput) :
    sortedSum input B =
      sortedSum input (fun (x : {x // D.leftWord x = 0}) (y : {y // D.rightWord y = 0}) =>
          B x y) *
        ∏ ν, siteInsertedIsingSum (sortedGraph input) (fun _ => D.coupling ν)
          (sortedSites input left right ν) := by
  classical
  let G := sortedGraph input
  let moment : Fin input.val.leftVertices ⊕ Fin input.val.rightVertices →
      Fin D.classes → ℕ → K :=
    Sum.elim (fun _ a l => D.leftMoment a 0 l) (fun _ b l => D.rightMoment b 0 l)
  have hB : sortedSum input B = ∑ σ : (∀ v, ShoreColours X Y v),
      ∏ ε, D.scale * shoreRec D.leftPhase D.rightPhase _ (σ (G.src ε)) *
        shoreRec D.leftPhase D.rightPhase _ (σ (G.dst ε)) *
        D.core (shoreRec D.leftLabel D.rightLabel _ (σ (G.src ε)))
          (shoreRec D.leftLabel D.rightLabel _ (σ (G.dst ε))) *
        gridFactor D.coupling (shoreRec D.leftWord D.rightWord _ (σ (G.src ε)))
          (shoreRec D.leftWord D.rightWord _ (σ (G.dst ε))) := by
    rw [← sortedSum_eq_pi]
    unfold sortedSum
    refine Finset.sum_congr rfl fun σL _ => Finset.sum_congr rfl fun σR _ =>
      Finset.prod_congr rfl fun ε _ => D.entry _ _
  have h0 : sortedSum input
      (fun (x : {x // D.leftWord x = 0}) (y : {y // D.rightWord y = 0}) => B x y) =
      ∑ σ : (∀ v, ShoreColours {x // D.leftWord x = 0} {y // D.rightWord y = 0} v),
        ∏ ε, D.scale *
          shoreRec (fun x => D.leftPhase x.1) (fun y => D.rightPhase y.1) _ (σ (G.src ε)) *
          shoreRec (fun x => D.leftPhase x.1) (fun y => D.rightPhase y.1) _ (σ (G.dst ε)) *
          D.core (shoreRec (fun x => D.leftLabel x.1) (fun y => D.rightLabel y.1) _
              (σ (G.src ε)))
            (shoreRec (fun x => D.leftLabel x.1) (fun y => D.rightLabel y.1) _
              (σ (G.dst ε))) := by
    rw [← sortedSum_eq_pi]
    unfold sortedSum
    refine Finset.sum_congr rfl fun σL _ => Finset.sum_congr rfl fun σR _ =>
      Finset.prod_congr rfl fun ε _ => ?_
    have hl : ∀ x : {x // D.leftWord x = 0}, D.leftWord x.1 = 0 := fun x => x.2
    have hr : ∀ y : {y // D.rightWord y = 0}, D.rightWord y.1 = 0 := fun y => y.2
    dsimp only
    rw [D.entry]
    simp only [hl, hr, gridFactor_self, mul_one]
    rfl
  rw [hB, h0]
  rw [gridSum_factor G (shoreRec D.leftLabel D.rightLabel) (shoreRec D.leftWord D.rightWord)
    (shoreRec D.leftPhase D.rightPhase) D.scale D.core D.coupling moment
    (fun v => Sum.elim (fun _ => left) (fun _ => right) v)]
  · rw [coreSum_eq G
      (shoreRec (fun x : {x // D.leftWord x = 0} => D.leftLabel x.1)
        (fun y : {y // D.rightWord y = 0} => D.rightLabel y.1))
      (shoreRec (fun x : {x // D.leftWord x = 0} => D.leftPhase x.1)
        (fun y : {y // D.rightWord y = 0} => D.rightPhase y.1)) D.scale D.core moment]
    · rfl
    · rintro (i | i) a l
      · exact filter_subtype_sum D.leftLabel D.leftWord (fun x => D.leftPhase x ^ l) a (inst := ShoreColours.fintype (Sum.inl i))
      · exact filter_subtype_sum D.rightLabel D.rightWord (fun y => D.rightPhase y ^ l) a (inst := ShoreColours.fintype (Sum.inr i))
  · rintro (i | i) a l u
    · exact law.1 l a u
    · exact law.2 l a u


/-- The unmarked two-sorted value is the two-shore sum of its block. -/
theorem bareValue_eq_sortedSum {l r : ℕ} (P : SymPlGH.TwoSorted.Presentation l r)
    (input : SymPlGH.TwoSorted.PlaneInput) :
    SymPlGH.TwoSorted.bareValue P input = sortedSum input P.block := rfl

end Sorted

end SymPlGH.Structure.Grid
