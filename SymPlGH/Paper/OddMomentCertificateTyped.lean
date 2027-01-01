module

public import SymPlGH.Paper.OddMomentCertificateSetting
public import SymPlGH.Paper.OddMomentSharp.A.PowOrder
public import SymPlGH.FiniteType.Fans
public import SymPlGH.Problem.Ordered.OrderedBoundaryLoop
public import SymPlGH.Problem.Ordered.OrderedGraphPrimitives
public import SymPlGH.Paper.GadgetsExactDegrees
public import SymPlGH.Paper.Statement.LibGraph

@[expose] public section

attribute [local simp] Function.swap

/-!
# The given tensors of Section 43.1 are typed tensors

The value on twin classes of a gadget of the synchronised power, in the choice with unit diagonal
(Lemma 6.1), is the sum over the indices of the inner vertices of the product of the moments of the
power at the inner vertices, at their degrees, and of the entries of its Hadamard factor `pw(H_u)` on
the edges (`classP`). A leg is even, odd or reversed if the degree of its terminal is `0`, `1` or `-1`
modulo the period (Section 17.5, `legRes`).

`givT_typed`: each tensor of the list `givT` of Section 43.1 is, up to a nonzero number, the value on
twin classes of a plane gadget of the power whose terminals are typed by its legs, and so is its reading
on colour wires through `emb` and its conjugate. The gadgets: a bare terminal (the vector `1`); an edge;
the equality path of an edge and a conjugate edge (an odd and a reversed leg); the even equality, two
such paths in opposite directions; loops, which change no value on twin classes since the diagonal is
one, and bring the degrees to the residues of the legs; and closing a terminal, which turns a leg into
a moment. They are built from the ordered boundary operations of the library on the matrix of the power
at its colours, the tuples of rows (`MY`), whose value at colours is the value on twin classes times the
phases of the terminals (`bgv_MY`).
-/

noncomputable section

set_option autoImplicit false

namespace SymPlGH.Paper.OddMomentCertificate

open SymPlGH.Decision.Compile.Bal.OrdPal.PowPal
open SymPlGH.Decision.Compile.Bal.OrdPal (nCls hN momN alphaN clsN rep repF Tor filt)
open SymPlGH.Decision.Compile.Bal SymPlGH.Decision.Run SymPlGH.Decision.Branch SymPlGH.Assembly
  SymPlGH.Decision.RealTest
open SymPlGH.Decision.Diagram SymPlGH.Decision.Compile
open PlanarHom SymPlGH
open scoped BigOperators

/-! ### The value on twin classes -/

open scoped Classical in
/-- **The value on twin classes of a gadget of the power** (Lemma 6.1, in the choice with unit
diagonal). -/
def classP (c : SheetCode) (y : ℕ → ℝ) {n : ℕ} {V E : Type} [Fintype V] [Fintype E]
    (G : MultiGraph (Fin n ⊕ V) E) (α : Fin n → OrdPal.ordColAt OrdPal.PeriodFn.least c) : ℂ :=
  ∑ β : V → OrdPal.ordColAt OrdPal.PeriodFn.least c, (∏ v, pmom c y (G.degree (.inr v)) (β v)) *
    ∏ e, pwH c y (Sum.elim α β (G.src e)) (Sum.elim α β (G.dst e))

/-- The residue modulo the period `ℓ` of the degree of a terminal of a leg: `0` for an even leg, `1`
for an odd one and `ℓ - 1` for a reversed one. -/
def legRes (ℓ : ℕ) : Srt → ℕ
  | .A => 0
  | .X => 1
  | .Y => ℓ - 1

/-! ### The value at colours regrouped by classes -/

section Regroup

open scoped Classical

variable {Y A : Type} [Fintype Y] [Fintype A] [DecidableEq A]

theorem sum_regroup_cls {V : Type} [Fintype V] [DecidableEq V] (cls : Y → A) (w : V → Y → ℂ)
    (F : (V → A) → ℂ) :
    ∑ σ : V → Y, (∏ v, w v (σ v)) * F (cls ∘ σ) =
      ∑ β : V → A, (∏ v, ∑ y ∈ Finset.univ.filter (fun y => cls y = β v), w v y) * F β := by
  rw [← Finset.sum_fiberwise Finset.univ (fun σ : V → Y => cls ∘ σ)]
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [Finset.prod_univ_sum, Finset.sum_mul]
  have hfib : (Finset.univ.filter fun σ : V → Y => cls ∘ σ = β) =
      Fintype.piFinset fun v => Finset.univ.filter (fun y => cls y = β v) := by
    ext σ
    simp [Fintype.mem_piFinset, funext_iff]
  rw [hfib]
  refine Finset.sum_congr rfl fun σ hσ => ?_
  have : cls ∘ σ = β := by
    funext v
    exact (Finset.mem_filter.mp (Fintype.mem_piFinset.mp hσ v)).2
  rw [this]

/-- **The twin factorisation** (Section 6) for a matrix `θ_y θ_y' W(a(y), a(y'))`: its value at
colours is the product of the phases of the terminals to the powers of their degrees, times the sum
over the classes of the inner vertices of the moments `Σ_{a(y) = b} θ_y^d` and the entries of `W`. -/
theorem bgv_regroup {n : ℕ} {V E : Type} [Fintype V] [Fintype E] (cls : Y → A) (θ : Y → ℂ)
    (W : A → A → ℂ) (G : MultiGraph (Fin n ⊕ V) E) (pins : Fin n → Y) :
    boundaryGraphValue G (fun _ => Matrix.of fun y y' => θ y * θ y' * W (cls y) (cls y')) (fun _ => 1) pins =
      (∏ i, θ (pins i) ^ G.degree (.inl i)) *
        ∑ β : V → A, (∏ v, ∑ y ∈ Finset.univ.filter (fun y => cls y = β v), θ y ^ G.degree (.inr v)) *
          ∏ e, W (Sum.elim (cls ∘ pins) β (G.src e)) (Sum.elim (cls ∘ pins) β (G.dst e)) := by
  classical
  unfold boundaryGraphValue
  simp only [Finset.prod_const_one, one_mul, Matrix.of_apply]
  have hσ : ∀ σ : V → Y, ∏ e, θ (Sum.elim pins σ (G.src e)) * θ (Sum.elim pins σ (G.dst e)) *
      W (cls (Sum.elim pins σ (G.src e))) (cls (Sum.elim pins σ (G.dst e))) =
      (∏ i, θ (pins i) ^ G.degree (.inl i)) * ((∏ v, θ (σ v) ^ G.degree (.inr v)) *
        ∏ e, W (Sum.elim (cls ∘ pins) (cls ∘ σ) (G.src e)) (Sum.elim (cls ∘ pins) (cls ∘ σ) (G.dst e))) := by
    intro σ
    have hdeg := MultiGraph.prod_pow_degree G (fun u => θ (Sum.elim pins σ u))
    rw [Fintype.prod_sum_type] at hdeg
    simp only [Sum.elim_inl, Sum.elim_inr] at hdeg
    have hc : ∀ u, cls (Sum.elim pins σ u) = Sum.elim (cls ∘ pins) (cls ∘ σ) u := by
      rintro (i | v) <;> rfl
    simp only [hc]
    rw [Finset.prod_mul_distrib, ← hdeg]
    ring
  simp only [hσ]
  rw [← Finset.mul_sum]
  congr 1
  exact sum_regroup_cls cls (fun v y => θ y ^ G.degree (.inr v))
    (fun β => ∏ e, W (Sum.elim (cls ∘ pins) β (G.src e)) (Sum.elim (cls ∘ pins) β (G.dst e)))

end Regroup

/-! ### Ordered boundary operations with degrees -/

section Ops

open SymPlGH.FiniteType

variable {C K : Type} [Fintype C] [Field K] (M : Matrix C C K)

theorem finAddFlip_val {m k : ℕ} (i : Fin (m + k)) :
    ((finAddFlip i : Fin (k + m)) : ℕ) = if (i : ℕ) < m then i + k else i - m := by
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · rw [finAddFlip_apply_castAdd]
    simp only [Fin.val_natAdd, Fin.val_castAdd, j.isLt, ↓reduceIte]
    omega
  · rw [finAddFlip_apply_natAdd]
    simp only [Fin.val_castAdd, Fin.val_natAdd]
    rw [if_neg (by omega)]
    omega

theorem finAddFlip_symm_val {m k : ℕ} (j : Fin (k + m)) :
    ((finAddFlip.symm j : Fin (m + k)) : ℕ) = if (j : ℕ) < k then j + m else j - k := by
  refine Fin.addCases (fun x => ?_) (fun x => ?_) j
  · have e : (finAddFlip.symm (Fin.castAdd m x) : Fin (m + k)) = Fin.natAdd m x := by
      rw [Equiv.symm_apply_eq, finAddFlip_apply_natAdd]
    rw [e]
    simp only [Fin.val_natAdd, Fin.val_castAdd, x.isLt, ↓reduceIte]
    omega
  · have e : (finAddFlip.symm (Fin.natAdd k x) : Fin (m + k)) = Fin.castAdd k x := by
      rw [Equiv.symm_apply_eq, finAddFlip_apply_castAdd]
    rw [e]
    simp only [Fin.val_castAdd, Fin.val_natAdd]
    rw [if_neg (by omega)]
    omega

theorem cons_val' {α : Type} {n : ℕ} (x : α) (p : Fin n → α) (i : Fin (n + 1)) :
    (Fin.cons (α := fun _ => α) x p i : α) = if h : (i : ℕ) = 0 then x else p ⟨i - 1, by omega⟩ := by
  refine Fin.cases ?_ (fun k => ?_) i
  · simp
  · have hk : ((Fin.succ k : Fin (n + 1)) : ℕ) ≠ 0 := by simp
    simp only [hk, dite_false, Fin.cons_succ]
    congr 1

/-- **A path between the first and the last mark** through a new inner vertex, with `a` edges at the
first mark and `b` at the last. -/
theorem degTensors_path2 (a b : ℕ) {n : ℕ} {d : Fin (n + 2) → ℕ} {f : (Fin (n + 2) → C) → K}
    (hf : f ∈ degTensors M (n + 2) d) :
    (fun p : Fin (n + 2) → C => f p * ∑ w, M w (p 0) ^ a * M (p (Fin.last (n + 1))) w ^ b) ∈
      degTensors M (n + 2) (fun i => d i + (if (i : ℕ) = 0 then a else 0) + (if (i : ℕ) = n + 1 then b else 0)) := by
  have h1 := degTensors_prepend hf
  have h2 := degTensors_edge01_pow h1 a
  have h3 := degTensors_cast h2 (by omega : n + 1 + 2 = (n + 2) + 1)
  have h4 := degTensors_rotateBlocks (a := n + 2) (b := 1) h3
  have h5 := degTensors_cast h4 (by omega : 1 + (n + 2) = n + 1 + 2)
  have h6 := degTensors_edge01_pow h5 b
  have h7 := degTensors_cast h6 (by omega : n + 1 + 2 = 1 + (n + 2))
  have h8 := degTensors_rotateBlocks (a := 1) (b := n + 2) h7
  have h9 := degTensors_cast h8 (by omega : n + 2 + 1 = n + 1 + 2)
  have h10 := degTensors_hide h9
  refine degTensors_congr h10 ?_ ?_
  · funext i
    obtain ⟨i, hi⟩ := i
    simp only [Function.comp_apply, Fin.ext_iff, Fin.val_cast, Fin.val_succ, finAddFlip_symm_val, Fin.val_zero,
      Fin.val_one, cons_val', Fin.val_last]
    have hd : ∀ (e : ℕ) (h : e < n + 2), e = i → d ⟨e, h⟩ = d ⟨i, hi⟩ := by rintro e h rfl; rfl
    split_ifs <;> simp (disch := omega) only [hd, if_pos, if_neg, add_zero, zero_add] <;> (try split_ifs) <;> first | omega | contradiction
  · funext p
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    have key : ∀ (j : Fin (n + 1 + 2)) (i : Fin (n + 2)), (j : ℕ) = i + 1 →
        (Fin.cons (α := fun _ => C) c p : Fin (n + 1 + 2) → C) j = p i := fun j i h => by
      rw [cons_val']; rw [dif_neg (by omega)]; congr 1; ext; simp only; omega
    have key0 : ∀ j : Fin (n + 1 + 2), (j : ℕ) = 0 → (Fin.cons (α := fun _ => C) c p : Fin (n + 1 + 2) → C) j = c :=
      fun j h => by rw [cons_val', dif_pos h]
    simp only [Function.comp_apply]
    rw [mul_assoc]
    congr 1
    all_goals first
    | (congr 1; funext i; apply key
       simp only [Fin.val_cast, Fin.val_succ, finAddFlip_val] <;> (try split_ifs) <;> omega)
    | congr 2 <;>
        first
        | (apply key0; simp only [Fin.val_cast, finAddFlip_val, Fin.val_zero, Fin.val_one] <;> (try split_ifs) <;> omega)
        | (apply key (i := 0); simp only [Fin.val_cast, finAddFlip_val, Fin.val_one, Fin.val_zero] <;>
            (try split_ifs) <;> omega)
        | (apply key (i := Fin.last (n + 1)); simp only [Fin.val_cast, finAddFlip_val, Fin.val_zero, Fin.val_last] <;>
            (try split_ifs) <;> omega)

/-- **A new bare last mark.** -/
theorem degTensors_append {n : ℕ} {d : Fin (n + 1) → ℕ} {f : (Fin (n + 1) → C) → K}
    (hf : f ∈ degTensors M (n + 1) d) :
    (fun p : Fin (n + 2) → C => f (fun i => p (Fin.castSucc i))) ∈
      degTensors M (n + 2) (fun i => if h : (i : ℕ) < n + 1 then d ⟨i, h⟩ else 0) := by
  have h1 := degTensors_prepend hf
  have h2 := degTensors_cast h1 (by omega : n + 2 = 1 + (n + 1))
  have h3 := degTensors_rotateBlocks (a := 1) (b := n + 1) h2
  refine degTensors_congr h3 ?_ ?_
  · funext i
    obtain ⟨i, hi⟩ := i
    simp only [Function.comp_apply, Fin.val_cast, finAddFlip_symm_val, cons_val']
    split_ifs <;> first | omega | contradiction | rfl | (congr 1; ext; simp only; omega)
  · funext p
    congr 1
    funext i
    simp only [Function.comp_apply]
    congr 1
    ext
    simp only [Fin.val_cast, finAddFlip_val, Fin.val_succ, Fin.val_castSucc]
    split_ifs <;> omega

/-- **A loop at a mark.** -/
theorem degTensors_loop {n : ℕ} {d : Fin n → ℕ} {f : (Fin n → C) → K} (hf : f ∈ degTensors M n d)
    (j : Fin n) :
    (fun x => f x * M (x j) (x j)) ∈ degTensors M n (fun i => d i + if i = j then 2 else 0) := by
  classical
  obtain ⟨V, E, _, _, G, ⟨D⟩, hdeg, rfl⟩ := hf
  obtain ⟨D'⟩ := OrderedBoundaryDrawing.exists_addBoundaryLoop D j
  refine ⟨V, E ⊕ Unit, inferInstance, inferInstance, G.withEdge (.inl j) (.inl j), ⟨D'⟩, fun i => ?_, ?_⟩
  · rw [degree_withEdge, hdeg i]
    by_cases h : i = j
    · subst h; simp
    · have h' : ¬ (Sum.inl j : Fin n ⊕ V) = .inl i := fun e => h (Sum.inl_injective e).symm
      simp [h, h']
  · funext x
    have e := boundaryGraphValue_addLoop G (fun _ => M) M j (fun _ => 1) x
    have hA : (Sum.elim (fun _ : E => M) (fun _ : Unit => M)) = fun _ => M := by
      funext e; rcases e with _ | _ <;> rfl
    rw [hA] at e
    exact e.symm

omit [Fintype C] in
theorem bare_degree (u : Fin 1 ⊕ Empty) :
    (SymPlGH.Paper.toLibGraph SymPlGH.Paper.bareTerminal).degree u = 0 := by
  classical
  simp [MultiGraph.degree]

/-- **The bare terminal**: the number `1` on one mark of degree zero. -/
theorem degTensors_bare : (fun _ => (1 : K)) ∈ degTensors M 1 (fun _ => 0) := by
  obtain ⟨D⟩ := SymPlGH.Paper.bareTerminal_drawing
  refine ⟨Empty, Empty, inferInstance, inferInstance, SymPlGH.Paper.toLibGraph
    SymPlGH.Paper.bareTerminal, ⟨SymPlGH.Paper.TerminalDrawing.toOrdered D⟩,
    fun i => bare_degree _, ?_⟩
  funext x
  simp [boundaryGraphValue]

/-- **The edge** between two marks of degree one. -/
theorem degTensors_edge : (fun x : Fin 2 → C => M (x 0) (x 1)) ∈ degTensors M 2 (fun _ => 1) := by
  classical
  refine ⟨Empty, Unit, inferInstance, inferInstance, boundaryEdgeGraph, ⟨boundaryEdgeOrderedDrawing⟩,
    fun i => ?_, (funext (boundaryGraphValue_boundaryEdge M)).symm⟩
  fin_cases i <;> simp [MultiGraph.degree, boundaryEdgeGraph]

end Ops

/-! ### The power at its colours -/

section Colours

/-- The twin class of a row read from the code. -/
def clsR (c : SheetCode) [NeZero (nCls c)] (x : ℕ) : Fin (nCls c) :=
  if h : clsN c x < nCls c then ⟨clsN c x, h⟩ else ⟨0, Nat.pos_of_ne_zero (NeZero.ne _)⟩

/-- **The class of a colour of the power**, a tuple of rows: the tuple of their classes. -/
def clsY (c : SheetCode) [NeZero (nCls c)] {q : ℕ} (y : Fin (OrdPal.ordDegAt OrdPal.PeriodFn.least c) → Fin q) : OrdPal.ordColAt OrdPal.PeriodFn.least c :=
  fun t => clsR c (y t)

/-- **The phase of a colour of the power** in the choice with unit diagonal:
`∏_t (s_{a(y_t)} α_{y_t})^{λ_t}`. -/
def thY (c : SheetCode) [NeZero (nCls c)] (yv : ℕ → ℝ) {q : ℕ} (y : Fin (OrdPal.ordDegAt OrdPal.PeriodFn.least c) → Fin q) : ℂ :=
  ∏ t : Fin (OrdPal.ordDegAt OrdPal.PeriodFn.least c), (sqd c yv (clsY c y t) * NumC.val yv (alphaN c (y t))) ^ OrdPal.ordExpAt OrdPal.PeriodFn.least c t

/-- **The power at its colours**: `θ_y θ_y' pw(H_u)(a(y), a(y'))`. -/
def MY (c : SheetCode) [NeZero (nCls c)] (yv : ℕ → ℝ) (q : ℕ) :
    Matrix (Fin (OrdPal.ordDegAt OrdPal.PeriodFn.least c) → Fin q) (Fin (OrdPal.ordDegAt OrdPal.PeriodFn.least c) → Fin q) ℂ :=
  Matrix.of fun y y' => thY c yv y * thY c yv y' * pwH c yv (clsY c y) (clsY c y')

variable {q : ℕ} {D : Fin q → Fin q → ℂ} (Lu : OrdinaryLift D) {c : SheetCode} {L : List ℝ}
  (hL : List.Forall₂ Describes c.vars L) (hr : c.rows = q) (hc : c.cols = q)
  (he : ∀ x y : Fin q, NumC.Good (envOf L) (c.entry x y) ∧ D x y = NumC.val (envOf L) (c.entry x y))
  [NeZero (nCls c)]

include Lu hL hr hc he in
theorem clsR_eq_clsOf (x : Fin q) :
    clsR c x = SymPlGH.Decision.Compile.Bal.OrdPal.clsOf Lu.toPeriodicLift hr hc hL he x := by
  unfold clsR
  rw [dif_pos (SymPlGH.Decision.Compile.Bal.OrdPal.clsN_spec Lu.toPeriodicLift hL hr hc he x).1]
  rfl

include Lu hL hr hc he in
/-- **The moments of the power are the sums of the powers of the phases over a class.** -/
theorem fibre_pmom (k : ℕ) (b : OrdPal.ordColAt OrdPal.PeriodFn.least c) :
    ∑ y ∈ Finset.univ.filter (fun y : Fin (OrdPal.ordDegAt OrdPal.PeriodFn.least c) → Fin q => clsY c y = b), thY c (envOf L) y ^ k =
      pmom c (envOf L) k b := by
  classical
  rw [Finset.sum_filter]
  have h1 : ∀ y : Fin (OrdPal.ordDegAt OrdPal.PeriodFn.least c) → Fin q, (if clsY c y = b then thY c (envOf L) y ^ k else 0) =
      ∏ t : Fin (OrdPal.ordDegAt OrdPal.PeriodFn.least c), (if clsR c (y t) = b t then
        (sqd c (envOf L) (b t) * NumC.val (envOf L) (alphaN c (y t))) ^ (OrdPal.ordExpAt OrdPal.PeriodFn.least c t * k) else 0) := by
    intro y
    by_cases h : clsY c y = b
    · rw [if_pos h, thY, ← Finset.prod_pow]
      refine Finset.prod_congr rfl fun t _ => ?_
      have ht : clsR c (y t) = b t := congrFun h t
      rw [if_pos ht, ← pow_mul]
      show (sqd c (envOf L) (clsR c (y t)) * _) ^ _ = _
      rw [ht]
    · rw [if_neg h]
      obtain ⟨t, ht⟩ : ∃ t, clsR c (y t) ≠ b t := by
        by_contra hno; push Not at hno; exact h (funext hno)
      exact (Finset.prod_eq_zero (Finset.mem_univ t) (if_neg ht)).symm
  simp only [h1]
  have hsw := Finset.prod_univ_sum (fun _ : Fin (OrdPal.ordDegAt OrdPal.PeriodFn.least c) => (Finset.univ : Finset (Fin q)))
    (fun t x => if clsR c x = b t then
        (sqd c (envOf L) (b t) * NumC.val (envOf L) (alphaN c x)) ^ (OrdPal.ordExpAt OrdPal.PeriodFn.least c t * k) else 0)
  rw [Fintype.piFinset_univ] at hsw
  rw [← hsw]
  unfold pmom umom
  refine Finset.prod_congr rfl fun t _ => ?_
  rw [← SymPlGH.Decision.Compile.Bal.OrdPal.fiber_momN Lu.toPeriodicLift hL hr hc he, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [clsR_eq_clsOf Lu hL hr hc he]
  split_ifs
  · simp only [mul_pow, ← pow_mul]
  · rw [mul_zero]

include Lu hL hr hc he in
theorem fibre_sum (k : ℕ) (g : OrdPal.ordColAt OrdPal.PeriodFn.least c → ℂ) :
    ∑ y : Fin (OrdPal.ordDegAt OrdPal.PeriodFn.least c) → Fin q, thY c (envOf L) y ^ k * g (clsY c y) = ∑ b, pmom c (envOf L) k b * g b := by
  classical
  rw [← Finset.sum_fiberwise Finset.univ (fun y => clsY c y)]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← fibre_pmom Lu hL hr hc he k b, Finset.sum_mul]
  refine Finset.sum_congr rfl fun y hy => ?_
  rw [(Finset.mem_filter.1 hy).2]

include Lu hL hr hc he in
theorem thY_pow (y : Fin (OrdPal.ordDegAt OrdPal.PeriodFn.least c) → Fin q) : thY c (envOf L) y ^ OrdPal.ordLAt OrdPal.PeriodFn.least c = 1 := by
  unfold thY
  rw [← Finset.prod_pow]
  refine Finset.prod_eq_one fun t _ => ?_
  rw [← pow_mul, mul_comm (OrdPal.ordExpAt OrdPal.PeriodFn.least c t), pow_mul, mul_pow, sqd_pow_ordL Lu hL hr he,
    OrdPal.alpha_pow_ordLAt OrdPal.PeriodFn.least Lu.toPeriodicLift hL hr hc he Lu.class_eq.symm Lu.phase_eq.symm, one_mul, one_pow]

include Lu hL hr hc he in
theorem thY_ne (y : Fin (OrdPal.ordDegAt OrdPal.PeriodFn.least c) → Fin q) : thY c (envOf L) y ≠ 0 := by
  intro h
  have h1 := thY_pow Lu hL hr hc he y
  rw [h, zero_pow (by have := (OrdPal.ordLAt_even_one_lt OrdPal.PeriodFn.least c).2; omega)] at h1
  exact zero_ne_one h1

include Lu hL hr hc he in
theorem clsY_surj (b : OrdPal.ordColAt OrdPal.PeriodFn.least c) : ∃ y : Fin (OrdPal.ordDegAt OrdPal.PeriodFn.least c) → Fin q, clsY c y = b := by
  refine ⟨fun t => repF hr (b t).isLt, funext fun t => ?_⟩
  show clsR c (rep c (b t)) = b t
  unfold clsR
  have h := SymPlGH.Decision.Compile.Bal.OrdPal.clsN_rep Lu.toPeriodicLift hL hr hc he (b t).isLt
  rw [dif_pos (by rw [h]; exact (b t).isLt)]
  exact Fin.ext h

include Lu hL hr hc he in
/-- **The value of a gadget of the power at colours** is the product of the phases of the terminals to
the powers of their degrees times its value on twin classes (Lemma 6.1). -/
theorem bgv_MY {n : ℕ} {V E : Type} [Fintype V] [Fintype E] (G : MultiGraph (Fin n ⊕ V) E)
    (pins : Fin n → Fin (OrdPal.ordDegAt OrdPal.PeriodFn.least c) → Fin q) :
    boundaryGraphValue G (fun _ => MY c (envOf L) q) (fun _ => 1) pins =
      (∏ i, thY c (envOf L) (pins i) ^ G.degree (.inl i)) * classP c (envOf L) G (clsY c ∘ pins) := by
  classical
  have h := bgv_regroup (clsY c) (thY c (envOf L)) (fun a b => pwH c (envOf L) a b) G pins
  unfold MY
  rw [h]
  congr 1
  unfold classP
  refine Finset.sum_congr rfl fun β _ => ?_
  congr 1
  exact Finset.prod_congr rfl fun v _ => fibre_pmom Lu hL hr hc he _ _

include Lu hL hr hc he in
/-- The moment of the power at the period is the number of twins of a class of the power. -/
theorem pmom_ordL (b : OrdPal.ordColAt OrdPal.PeriodFn.least c) : pmom c (envOf L) (OrdPal.ordLAt OrdPal.PeriodFn.least c) b = (Lu.rowSize : ℂ) ^ OrdPal.ordDegAt OrdPal.PeriodFn.least c := by
  classical
  unfold pmom umom
  rw [← Fin.prod_const]
  refine Finset.prod_congr rfl fun t _ => ?_
  rw [mul_comm (OrdPal.ordExpAt OrdPal.PeriodFn.least c t), pow_mul, sqd_pow_ordL Lu hL hr he, one_pow, one_mul,
    ← SymPlGH.Decision.Compile.Bal.OrdPal.fiber_momN Lu.toPeriodicLift hL hr hc he]
  have h1 : ∀ z : Fin q, (NumC.val (envOf L) (alphaN c z) ^ OrdPal.ordExpAt OrdPal.PeriodFn.least c t) ^ OrdPal.ordLAt OrdPal.PeriodFn.least c = 1 := fun z => by
    rw [← pow_mul, mul_comm, pow_mul,
      OrdPal.alpha_pow_ordLAt OrdPal.PeriodFn.least Lu.toPeriodicLift hL hr hc he Lu.class_eq.symm Lu.phase_eq.symm, one_pow]
  simp only [h1]
  rw [Finset.sum_boole]
  set e := SymPlGH.Decision.Compile.Bal.OrdPal.codeClassEquiv Lu hL hr hc he
  have hf : (Finset.univ.filter fun z : Fin q =>
      SymPlGH.Decision.Compile.Bal.OrdPal.clsOf Lu.toPeriodicLift hr hc hL he z = b t) =
      Finset.univ.filter fun z => Lu.rowClass z = e (b t) := by
    ext z
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [← SymPlGH.Decision.Compile.Bal.OrdPal.codeClassEquiv_clsN Lu hL hr hc he z]
    exact e.injective.eq_iff.symm
  rw [hf, ← Fintype.card_subtype, Lu.row_card]

theorem huC_diag (c : SheetCode) (yv : ℕ → ℝ) (C : Fin (nCls c)) (hs : sqd c yv C ≠ 0) : huC c yv C C = 1 := by
  unfold huC
  rw [← sq, sqd_sq, div_self]
  rw [← sqd_sq]; exact pow_ne_zero 2 hs

include Lu hL hr he in
theorem pwH_diag (a : OrdPal.ordColAt OrdPal.PeriodFn.least c) : pwH c (envOf L) a a = 1 := by
  simp only [pwH, Matrix.of_apply]
  exact Finset.prod_eq_one fun t _ => by rw [huC_diag c _ _ (sqd_ne_zero Lu hL hr he _), one_pow]

include Lu hL hr he in
theorem pwH_pow (a b : OrdPal.ordColAt OrdPal.PeriodFn.least c) : pwH c (envOf L) a b ^ OrdPal.ordLAt OrdPal.PeriodFn.least c = 1 := by
  simp only [pwH, Matrix.of_apply]
  rw [← Finset.prod_pow]
  exact Finset.prod_eq_one fun t _ => by rw [← pow_mul, mul_comm, pow_mul, huC_pow_ordL Lu hL hr he, one_pow]

include Lu hL hr he in
theorem pwH_pow_pred (a b : OrdPal.ordColAt OrdPal.PeriodFn.least c) : pwH c (envOf L) a b ^ (OrdPal.ordLAt OrdPal.PeriodFn.least c - 1) = star (pwH c (envOf L) a b) := by
  have hl : 0 < OrdPal.ordLAt OrdPal.PeriodFn.least c := by have := (OrdPal.ordLAt_even_one_lt OrdPal.PeriodFn.least c).2; omega
  have hu := pwH_unit Lu hL hr he a b
  have hp := pwH_pow Lu hL hr he a b
  calc pwH c (envOf L) a b ^ (OrdPal.ordLAt OrdPal.PeriodFn.least c - 1) = pwH c (envOf L) a b ^ (OrdPal.ordLAt OrdPal.PeriodFn.least c - 1) *
        (pwH c (envOf L) a b * star (pwH c (envOf L) a b)) := by rw [hu, mul_one]
    _ = pwH c (envOf L) a b ^ OrdPal.ordLAt OrdPal.PeriodFn.least c * star (pwH c (envOf L) a b) := by
        rw [← mul_assoc, ← pow_succ, Nat.sub_add_cancel hl]
    _ = _ := by rw [hp, one_mul]

variable (hdiag : ∀ a, Lu.core a a = 1)

include Lu hL hr hc he hdiag in
theorem pwH_path (a a' : OrdPal.ordColAt OrdPal.PeriodFn.least c) :
    ∑ b, pwH c (envOf L) a b * pwH c (envOf L) b a' ^ (OrdPal.ordLAt OrdPal.PeriodFn.least c - 1) =
      if a = a' then (Fintype.card (OrdPal.ordColAt OrdPal.PeriodFn.least c) : ℂ) else 0 := by
  have h := pwH_cols Lu hL hr hc he hdiag a a'
  have hs := pwH_symm Lu hr he
  have e1 : ∀ b, pwH c (envOf L) a b * pwH c (envOf L) b a' ^ (OrdPal.ordLAt OrdPal.PeriodFn.least c - 1) =
      star (star (pwH c (envOf L) b a) * pwH c (envOf L) b a') := fun b => by
    rw [pwH_pow_pred Lu hL hr he, star_mul, star_star, mul_comm,
      show pwH c (envOf L) a b = pwH c (envOf L) b a from by
        have := congrFun (congrFun hs b) a; rw [Matrix.transpose_apply] at this; exact this]
  simp only [e1]
  rw [← star_sum, h]
  split_ifs <;> simp

end Colours

/-! ### Typed values realised by plane gadgets -/

/-- **A value on twin classes realised at colours**: a plane gadget of the power with `n` terminals of
degrees `d` whose value at colours is the product of the phases of the terminals to the powers of
their degrees times `z` at their classes. -/
def TypedAt (c : SheetCode) [NeZero (nCls c)] (yv : ℕ → ℝ) (q n : ℕ) (d : Fin n → ℕ)
    (z : (Fin n → OrdPal.ordColAt OrdPal.PeriodFn.least c) → ℂ) : Prop :=
  ∃ f ∈ SymPlGH.FiniteType.degTensors (MY c yv q) n d,
    ∀ p : Fin n → Fin (OrdPal.ordDegAt OrdPal.PeriodFn.least c) → Fin q, f p = (∏ i, thY c yv (p i) ^ d i) * z (clsY c ∘ p)

section TypedOps

open SymPlGH.FiniteType

variable {q : ℕ} {D : Fin q → Fin q → ℂ} (Lu : OrdinaryLift D) {c : SheetCode} {L : List ℝ}
  (hL : List.Forall₂ Describes c.vars L) (hr : c.rows = q) (hc : c.cols = q)
  (he : ∀ x y : Fin q, NumC.Good (envOf L) (c.entry x y) ∧ D x y = NumC.val (envOf L) (c.entry x y))
  [NeZero (nCls c)]

theorem TypedAt.congr {n : ℕ} {d d' : Fin n → ℕ} {z z' : (Fin n → OrdPal.ordColAt OrdPal.PeriodFn.least c) → ℂ}
    (h : TypedAt c (envOf L) q n d z) (hd : d = d') (hz : ∀ α, z α = z' α) : TypedAt c (envOf L) q n d' z' := by
  subst hd
  obtain ⟨f, hf, hv⟩ := h
  exact ⟨f, hf, fun p => by rw [hv, hz]⟩

theorem TypedAt.bare : TypedAt c (envOf L) q 1 (fun _ => 0) (fun _ => 1) :=
  ⟨_, degTensors_bare _, fun p => by simp⟩

theorem TypedAt.edge : TypedAt c (envOf L) q 2 (fun _ => 1) (fun α => pwH c (envOf L) (α 0) (α 1)) :=
  ⟨_, degTensors_edge _, fun p => by simp [MY, Fin.prod_univ_two]⟩

theorem TypedAt.append {n : ℕ} {d : Fin (n + 1) → ℕ} {z : (Fin (n + 1) → OrdPal.ordColAt OrdPal.PeriodFn.least c) → ℂ}
    (h : TypedAt c (envOf L) q (n + 1) d z) :
    TypedAt c (envOf L) q (n + 2) (fun i => if h : (i : ℕ) < n + 1 then d ⟨i, h⟩ else 0)
      (fun α => z (fun i => α (Fin.castSucc i))) := by
  obtain ⟨f, hf, hv⟩ := h
  refine ⟨_, degTensors_append _ hf, fun p => ?_⟩
  show f _ = _
  rw [hv]
  conv_rhs => rw [Fin.prod_univ_castSucc]
  simp only [Fin.val_castSucc, Fin.is_lt, dite_true, Fin.val_last, lt_self_iff_false, dite_false, pow_zero,
    mul_one]
  rfl

include Lu hL hr hc he in
theorem TypedAt.loop {n : ℕ} {d : Fin n → ℕ} {z : (Fin n → OrdPal.ordColAt OrdPal.PeriodFn.least c) → ℂ}
    (h : TypedAt c (envOf L) q n d z) (j : Fin n) :
    TypedAt c (envOf L) q n (fun i => d i + if i = j then 2 else 0) z := by
  classical
  obtain ⟨f, hf, hv⟩ := h
  refine ⟨_, degTensors_loop _ hf j, fun p => ?_⟩
  simp only [hv, MY, Matrix.of_apply, pwH_diag Lu hL hr he, mul_one, pow_add]
  rw [Finset.prod_mul_distrib]
  have : ∏ i, thY c (envOf L) (p i) ^ (if i = j then 2 else 0) = thY c (envOf L) (p j) ^ 2 := by
    rw [Finset.prod_eq_single j (fun i _ hi => by rw [if_neg hi, pow_zero]) (by simp)]
    simp
  rw [this]
  ring

include Lu hL hr hc he in
theorem TypedAt.hide {n : ℕ} {d : Fin (n + 2) → ℕ} {z : (Fin (n + 2) → OrdPal.ordColAt OrdPal.PeriodFn.least c) → ℂ}
    (h : TypedAt c (envOf L) q (n + 2) d z) :
    TypedAt c (envOf L) q (n + 1) (fun i => d i.succ)
      (fun α => ∑ b, pmom c (envOf L) (d 0) b * z (Fin.cons b α)) := by
  obtain ⟨f, hf, hv⟩ := h
  refine ⟨_, degTensors_hide hf, fun p => ?_⟩
  show ∑ x, f (Fin.cons x p) = _
  simp only [hv]
  have hc' : ∀ x, clsY c ∘ (Fin.cons x p : Fin (n + 2) → Fin (OrdPal.ordDegAt OrdPal.PeriodFn.least c) → Fin q) =
      Fin.cons (clsY c x) (clsY c ∘ p) := fun x => by
    funext i; refine Fin.cases rfl (fun k => rfl) i
  have hp : ∀ x, ∏ i, thY c (envOf L) ((Fin.cons x p : Fin (n + 2) → Fin (OrdPal.ordDegAt OrdPal.PeriodFn.least c) → Fin q) i) ^ d i =
      thY c (envOf L) x ^ d 0 * ∏ i, thY c (envOf L) (p i) ^ d i.succ := fun x => by
    rw [Fin.prod_univ_succ]; rfl
  simp only [hc', hp]
  have e := fibre_sum Lu hL hr hc he (d 0) (fun b => z (Fin.cons b (clsY c ∘ p)))
  calc ∑ x, thY c (envOf L) x ^ d 0 * (∏ i, thY c (envOf L) (p i) ^ d i.succ) * z (Fin.cons (clsY c x) (clsY c ∘ p))
      = (∏ i, thY c (envOf L) (p i) ^ d i.succ) *
          ∑ x, thY c (envOf L) x ^ d 0 * z (Fin.cons (clsY c x) (clsY c ∘ p)) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ => by ring
    _ = _ := by rw [e]

theorem TypedAt.rotate {a b : ℕ} {d : Fin (a + b) → ℕ} {z : (Fin (a + b) → OrdPal.ordColAt OrdPal.PeriodFn.least c) → ℂ}
    (h : TypedAt c (envOf L) q (a + b) d z) :
    TypedAt c (envOf L) q (b + a) (d ∘ finAddFlip.symm) (fun α => z (α ∘ finAddFlip)) := by
  obtain ⟨f, hf, hv⟩ := h
  refine ⟨_, degTensors_rotateBlocks hf, fun p => ?_⟩
  show f _ = _
  rw [hv]
  congr 1
  rw [← Equiv.prod_comp finAddFlip (fun j => thY c (envOf L) (p j) ^ (d ∘ finAddFlip.symm) j)]
  simp

theorem ite_val_prod0 {n : ℕ} (θ : Fin (n + 2) → ℂ) (k : ℕ) :
    ∏ i, θ i ^ (if (i : ℕ) = 0 then k else 0) = θ 0 ^ k := by
  rw [Finset.prod_eq_single 0 (fun i _ hi => by
    rw [if_neg (show ¬ (i : ℕ) = 0 from fun h => hi (Fin.ext (by simpa using h))), pow_zero]) (by simp)]
  simp

theorem ite_val_prodL {n : ℕ} (θ : Fin (n + 2) → ℂ) (k : ℕ) :
    ∏ i, θ i ^ (if (i : ℕ) = n + 1 then k else 0) = θ (Fin.last (n + 1)) ^ k := by
  rw [Finset.prod_eq_single (Fin.last (n + 1))
    (fun i _ hi => by rw [if_neg (fun h => hi (Fin.ext (by simpa using h))), pow_zero]) (by simp)]
  simp

theorem ite_val_prod {n : ℕ} (θ : Fin n → ℂ) (j : Fin n) (k : ℕ) :
    ∏ i, θ i ^ (if (i : ℕ) = j then k else 0) = θ j ^ k := by
  rw [Finset.prod_eq_single j (fun i _ hi => by rw [if_neg (fun h => hi (Fin.ext h)), pow_zero]) (by simp)]
  simp

variable (hdiag : ∀ a, Lu.core a a = 1)

include Lu hL hr hc he hdiag in
theorem sum_pathX (y X : Fin (OrdPal.ordDegAt OrdPal.PeriodFn.least c) → Fin q) :
    ∑ w, MY c (envOf L) q w X ^ (OrdPal.ordLAt OrdPal.PeriodFn.least c - 1) * MY c (envOf L) q y w ^ 1 =
      (Lu.rowSize : ℂ) ^ OrdPal.ordDegAt OrdPal.PeriodFn.least c * Fintype.card (OrdPal.ordColAt OrdPal.PeriodFn.least c) * thY c (envOf L) y * thY c (envOf L) X ^ (OrdPal.ordLAt OrdPal.PeriodFn.least c - 1) *
        (if clsY c y = clsY c X then 1 else 0) := by
  have hl : 0 < OrdPal.ordLAt OrdPal.PeriodFn.least c := by have := (OrdPal.ordLAt_even_one_lt OrdPal.PeriodFn.least c).2; omega
  have e1 : ∀ w, MY c (envOf L) q w X ^ (OrdPal.ordLAt OrdPal.PeriodFn.least c - 1) * MY c (envOf L) q y w ^ 1 =
      thY c (envOf L) y * thY c (envOf L) X ^ (OrdPal.ordLAt OrdPal.PeriodFn.least c - 1) * (thY c (envOf L) w ^ OrdPal.ordLAt OrdPal.PeriodFn.least c *
        (pwH c (envOf L) (clsY c y) (clsY c w) * pwH c (envOf L) (clsY c w) (clsY c X) ^ (OrdPal.ordLAt OrdPal.PeriodFn.least c - 1))) := by
    intro w
    simp only [MY, Matrix.of_apply, pow_one, mul_pow]
    have e : thY c (envOf L) w ^ OrdPal.ordLAt OrdPal.PeriodFn.least c = thY c (envOf L) w ^ (OrdPal.ordLAt OrdPal.PeriodFn.least c - 1) * thY c (envOf L) w := by
      rw [← pow_succ, Nat.sub_add_cancel hl]
    rw [e]
    ring
  simp only [e1]
  rw [← Finset.mul_sum, fibre_sum Lu hL hr hc he (OrdPal.ordLAt OrdPal.PeriodFn.least c)
    (fun b => pwH c (envOf L) (clsY c y) b * pwH c (envOf L) b (clsY c X) ^ (OrdPal.ordLAt OrdPal.PeriodFn.least c - 1))]
  simp only [pmom_ordL Lu hL hr hc he]
  rw [← Finset.mul_sum, pwH_path Lu hL hr hc he hdiag]
  split_ifs <;> ring

include Lu hL hr hc he hdiag in
theorem sum_pathY (y X : Fin (OrdPal.ordDegAt OrdPal.PeriodFn.least c) → Fin q) :
    ∑ w, MY c (envOf L) q w X ^ 1 * MY c (envOf L) q y w ^ (OrdPal.ordLAt OrdPal.PeriodFn.least c - 1) =
      (Lu.rowSize : ℂ) ^ OrdPal.ordDegAt OrdPal.PeriodFn.least c * Fintype.card (OrdPal.ordColAt OrdPal.PeriodFn.least c) * thY c (envOf L) X * thY c (envOf L) y ^ (OrdPal.ordLAt OrdPal.PeriodFn.least c - 1) *
        (if clsY c y = clsY c X then 1 else 0) := by
  have hs : ∀ u v, MY c (envOf L) q u v = MY c (envOf L) q v u := fun u v => by
    simp only [MY, Matrix.of_apply]
    rw [show pwH c (envOf L) (clsY c u) (clsY c v) = pwH c (envOf L) (clsY c v) (clsY c u) from by
      have := congrFun (congrFun (pwH_symm Lu hr he) (clsY c v)) (clsY c u)
      rw [Matrix.transpose_apply] at this; exact this]
    ring
  have e := sum_pathX Lu hL hr hc he hdiag X y
  have e2 : ∀ w, MY c (envOf L) q w X ^ 1 * MY c (envOf L) q y w ^ (OrdPal.ordLAt OrdPal.PeriodFn.least c - 1) =
      MY c (envOf L) q w y ^ (OrdPal.ordLAt OrdPal.PeriodFn.least c - 1) * MY c (envOf L) q X w ^ 1 := fun w => by
    rw [hs w X, hs y w, mul_comm]
  simp only [e2, e]
  by_cases h : clsY c y = clsY c X
  · rw [if_pos h, if_pos h.symm]
  · rw [if_neg h, if_neg (Ne.symm h)]

include Lu hL hr hc he hdiag in
/-- **An equality path from the first to the last terminal**, an edge at the last and a conjugate
edge at the first. -/
theorem TypedAt.pathX {n : ℕ} {d : Fin (n + 2) → ℕ} {z : (Fin (n + 2) → OrdPal.ordColAt OrdPal.PeriodFn.least c) → ℂ}
    (h : TypedAt c (envOf L) q (n + 2) d z) :
    TypedAt c (envOf L) q (n + 2)
      (fun i => d i + (if (i : ℕ) = 0 then OrdPal.ordLAt OrdPal.PeriodFn.least c - 1 else 0) + (if (i : ℕ) = n + 1 then 1 else 0))
      (fun α => (Lu.rowSize : ℂ) ^ OrdPal.ordDegAt OrdPal.PeriodFn.least c * Fintype.card (OrdPal.ordColAt OrdPal.PeriodFn.least c) *
        (if α (Fin.last (n + 1)) = α 0 then 1 else 0) * z α) := by
  obtain ⟨f, hf, hv⟩ := h
  refine ⟨_, degTensors_path2 _ (OrdPal.ordLAt OrdPal.PeriodFn.least c - 1) 1 hf, fun p => ?_⟩
  simp only [hv, sum_pathX Lu hL hr hc he hdiag, pow_add, Finset.prod_mul_distrib]
  rw [ite_val_prod0 (fun i => thY c (envOf L) (p i)), ite_val_prodL (fun i => thY c (envOf L) (p i))]
  simp only [Function.comp_apply]
  ring

include Lu hL hr hc he hdiag in
/-- **An equality path from the first to the last terminal**, an edge at the first and a conjugate
edge at the last. -/
theorem TypedAt.pathY {n : ℕ} {d : Fin (n + 2) → ℕ} {z : (Fin (n + 2) → OrdPal.ordColAt OrdPal.PeriodFn.least c) → ℂ}
    (h : TypedAt c (envOf L) q (n + 2) d z) :
    TypedAt c (envOf L) q (n + 2)
      (fun i => d i + (if (i : ℕ) = 0 then 1 else 0) + (if (i : ℕ) = n + 1 then OrdPal.ordLAt OrdPal.PeriodFn.least c - 1 else 0))
      (fun α => (Lu.rowSize : ℂ) ^ OrdPal.ordDegAt OrdPal.PeriodFn.least c * Fintype.card (OrdPal.ordColAt OrdPal.PeriodFn.least c) *
        (if α (Fin.last (n + 1)) = α 0 then 1 else 0) * z α) := by
  obtain ⟨f, hf, hv⟩ := h
  refine ⟨_, degTensors_path2 _ 1 (OrdPal.ordLAt OrdPal.PeriodFn.least c - 1) hf, fun p => ?_⟩
  simp only [hv, sum_pathY Lu hL hr hc he hdiag, pow_add, Finset.prod_mul_distrib]
  rw [ite_val_prod0 (fun i => thY c (envOf L) (p i)), ite_val_prodL (fun i => thY c (envOf L) (p i))]
  simp only [Function.comp_apply]
  ring

include Lu hL hr hc he in
/-- **A typed value is the value on twin classes of a plane gadget** of the power with the same degrees. -/
theorem TypedAt.realise {n : ℕ} {d : Fin n → ℕ} {z : (Fin n → OrdPal.ordColAt OrdPal.PeriodFn.least c) → ℂ}
    (h : TypedAt c (envOf L) q n d z) :
    ∃ (V E : Type) (_ : Fintype V) (_ : Fintype E) (G : MultiGraph (Fin n ⊕ V) E),
      Nonempty (OrderedBoundaryDrawing G) ∧ (∀ i, G.degree (.inl i) = d i) ∧
        ∀ α, z α = classP c (envOf L) G α := by
  obtain ⟨f, ⟨V, E, _, _, G, hD, hdeg, rfl⟩, hv⟩ := h
  refine ⟨V, E, inferInstance, inferInstance, G, hD, hdeg, fun α => ?_⟩
  choose pin hpin using fun i => clsY_surj Lu hL hr hc he (α i)
  have hα : clsY c ∘ pin = α := funext hpin
  have h1 := hv pin
  rw [bgv_MY Lu hL hr hc he, hα] at h1
  simp only [hdeg] at h1
  have hne : ∏ i, thY c (envOf L) (pin i) ^ d i ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ (thY_ne Lu hL hr hc he _)
  exact (mul_left_cancel₀ hne h1).symm

end TypedOps

/-! ### The gadgets of the given tensors -/

section Gadgets

variable {q : ℕ} {D : Fin q → Fin q → ℂ} (Lu : OrdinaryLift D) {c : SheetCode} {L : List ℝ}
  (hL : List.Forall₂ Describes c.vars L) (hr : c.rows = q) (hc : c.cols = q)
  (he : ∀ x y : Fin q, NumC.Good (envOf L) (c.entry x y) ∧ D x y = NumC.val (envOf L) (c.entry x y))
  [NeZero (nCls c)] (hdiag : ∀ a, Lu.core a a = 1)

/-- The number `t m'` of an equality path. -/
abbrev rhoP (Lu : OrdinaryLift D) (c : SheetCode) : ℂ := (Lu.rowSize : ℂ) ^ OrdPal.ordDegAt OrdPal.PeriodFn.least c * Fintype.card (OrdPal.ordColAt OrdPal.PeriodFn.least c)

include Lu hL hr hc he in
theorem TypedAt.loopsAt {n : ℕ} {d : Fin n → ℕ} {z : (Fin n → OrdPal.ordColAt OrdPal.PeriodFn.least c) → ℂ}
    (h : TypedAt c (envOf L) q n d z) (j : Fin n) :
    ∀ k : ℕ, TypedAt c (envOf L) q n (fun i => d i + if i = j then 2 * k else 0) z
  | 0 => h.congr (by funext i; simp) (fun _ => rfl)
  | k + 1 => by
    have := (TypedAt.loopsAt h j k).loop Lu hL hr hc he j
    refine this.congr ?_ (fun _ => rfl)
    funext i
    split_ifs <;> omega

include Lu hL hr hc he hdiag in
/-- **The equality of a reversed and an odd leg**: an edge at the second terminal and a conjugate
edge at the first. -/
theorem gad_YX : TypedAt c (envOf L) q 2 (fun i => if (i : ℕ) = 0 then OrdPal.ordLAt OrdPal.PeriodFn.least c - 1 else 1)
    (fun α => rhoP Lu c * (if α 1 = α 0 then 1 else 0)) := by
  have h := ((TypedAt.bare (c := c) (L := L) (q := q)).append).pathX Lu hL hr hc he hdiag
  refine h.congr ?_ ?_
  · funext i; fin_cases i <;> simp
  · intro α; simp [rhoP]

include Lu hL hr hc he hdiag in
/-- **The equality of two even legs**: two equality paths in opposite directions. -/
theorem gad_AA : TypedAt c (envOf L) q 2 (fun _ => OrdPal.ordLAt OrdPal.PeriodFn.least c)
    (fun α => rhoP Lu c ^ 2 * (if α 1 = α 0 then 1 else 0)) := by
  have hl : 0 < OrdPal.ordLAt OrdPal.PeriodFn.least c := by have := (OrdPal.ordLAt_even_one_lt OrdPal.PeriodFn.least c).2; omega
  have h := (gad_YX Lu hL hr hc he hdiag).pathY Lu hL hr hc he hdiag
  refine h.congr ?_ ?_
  · funext i; fin_cases i <;> simp <;> omega
  · intro α; simp only [Fin.last]; split_ifs <;> simp_all [rhoP] <;> ring

include Lu hL hr hc he hdiag in
/-- **The equality of two reversed legs**: the equality path with loops at its odd end. -/
theorem gad_YY : TypedAt c (envOf L) q 2 (fun _ => OrdPal.ordLAt OrdPal.PeriodFn.least c - 1)
    (fun α => rhoP Lu c * (if α 1 = α 0 then 1 else 0)) := by
  have hl := (OrdPal.ordLAt_even_one_lt OrdPal.PeriodFn.least c)
  have h := (gad_YX Lu hL hr hc he hdiag).loopsAt Lu hL hr hc he 1 (OrdPal.ordLAt OrdPal.PeriodFn.least c / 2 - 1)
  refine h.congr ?_ (fun _ => rfl)
  funext i; fin_cases i <;> simp; omega

include Lu hL hr hc he hdiag in
/-- **The copying tensor of an even leg**: two even equalities at the first terminal. -/
theorem gad_AAA : TypedAt c (envOf L) q 3 (fun i => if (i : ℕ) = 0 then 2 * OrdPal.ordLAt OrdPal.PeriodFn.least c else OrdPal.ordLAt OrdPal.PeriodFn.least c)
    (fun α => rhoP Lu c ^ 4 * (if α 1 = α 0 then 1 else 0) * (if α 2 = α 0 then 1 else 0)) := by
  have hl : 0 < OrdPal.ordLAt OrdPal.PeriodFn.least c := by have := (OrdPal.ordLAt_even_one_lt OrdPal.PeriodFn.least c).2; omega
  have h := (((gad_AA Lu hL hr hc he hdiag).append).pathX Lu hL hr hc he hdiag).pathY Lu hL hr hc he hdiag
  refine h.congr ?_ ?_
  · funext i; fin_cases i <;> simp <;> omega
  · intro α; simp only [Fin.last]; split_ifs <;> simp_all [rhoP] <;> ring

include Lu hL hr hc he hdiag in
/-- **The equality of a reversed, an odd and an even leg.** -/
theorem gad_YXA : TypedAt c (envOf L) q 3
    (fun i => if (i : ℕ) = 0 then 2 * OrdPal.ordLAt OrdPal.PeriodFn.least c - 1 else if (i : ℕ) = 1 then 1 else OrdPal.ordLAt OrdPal.PeriodFn.least c)
    (fun α => rhoP Lu c ^ 3 * (if α 1 = α 0 then 1 else 0) * (if α 2 = α 0 then 1 else 0)) := by
  have hl : 0 < OrdPal.ordLAt OrdPal.PeriodFn.least c := by have := (OrdPal.ordLAt_even_one_lt OrdPal.PeriodFn.least c).2; omega
  have h := (((gad_YX Lu hL hr hc he hdiag).append).pathX Lu hL hr hc he hdiag).pathY Lu hL hr hc he hdiag
  refine h.congr ?_ ?_
  · funext i; fin_cases i <;> simp <;> omega
  · intro α; simp only [Fin.last]; split_ifs <;> simp_all [rhoP] <;> ring

include Lu hL hr hc he hdiag in
/-- **The equality of a reversed, an even and an odd leg.** -/
theorem gad_YAX : TypedAt c (envOf L) q 3
    (fun i => if (i : ℕ) = 0 then 2 * OrdPal.ordLAt OrdPal.PeriodFn.least c - 1 else if (i : ℕ) = 1 then OrdPal.ordLAt OrdPal.PeriodFn.least c else 1)
    (fun α => rhoP Lu c ^ 3 * (if α 1 = α 0 then 1 else 0) * (if α 2 = α 0 then 1 else 0)) := by
  have hl : 0 < OrdPal.ordLAt OrdPal.PeriodFn.least c := by have := (OrdPal.ordLAt_even_one_lt OrdPal.PeriodFn.least c).2; omega
  have h := ((gad_AA Lu hL hr hc he hdiag).append).pathX Lu hL hr hc he hdiag
  refine h.congr ?_ ?_
  · funext i; fin_cases i <;> simp <;> omega
  · intro α; simp only [Fin.last]; split_ifs <;> simp_all [rhoP] <;> ring

theorem sum_delta (k : ℕ) (g : OrdPal.ordColAt OrdPal.PeriodFn.least c → ℂ) (a : OrdPal.ordColAt OrdPal.PeriodFn.least c) :
    ∑ b, g b * (if a = b then 1 else 0) = g a := by
  rw [Finset.sum_eq_single a (fun b _ hb => by rw [if_neg (Ne.symm hb), mul_zero]) (by simp)]
  simp

include Lu hL hr hc he hdiag in
/-- **A moment at an odd degree on an odd leg**: the equality path with loops at its reversed end,
which is then closed. -/
theorem gad_momX {n0 : ℕ} (hn : n0 < OrdPal.ordLAt OrdPal.PeriodFn.least c) (hodd : n0 % 2 = 1) :
    TypedAt c (envOf L) q 1 (fun _ => 1) (fun α => rhoP Lu c * pmom c (envOf L) n0 (α 0)) := by
  have hl : 0 < OrdPal.ordLAt OrdPal.PeriodFn.least c := by have := (OrdPal.ordLAt_even_one_lt OrdPal.PeriodFn.least c).2; omega
  have h := ((gad_YX Lu hL hr hc he hdiag).loopsAt Lu hL hr hc he 0 ((n0 + 1) / 2)).hide Lu hL hr hc he
  refine h.congr ?_ ?_
  · funext i; fin_cases i; simp
  · intro α
    have hd : OrdPal.ordLAt OrdPal.PeriodFn.least c - 1 + 2 * ((n0 + 1) / 2) = n0 + OrdPal.ordLAt OrdPal.PeriodFn.least c * 1 := by omega
    simp only [Fin.isValue, Fin.val_zero, ↓reduceIte, Fin.cons_one, Fin.cons_zero, hd]
    have e : ∀ b, pmom c (envOf L) (n0 + OrdPal.ordLAt OrdPal.PeriodFn.least c * 1) b * (rhoP Lu c * if α 0 = b then 1 else 0) =
        (rhoP Lu c * pmom c (envOf L) n0 b) * (if α 0 = b then 1 else 0) := fun b => by
      rw [pmom_mod Lu hL hr hc he, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hn]; ring
    simp only [e]
    exact sum_delta 0 (fun b => rhoP Lu c * pmom c (envOf L) n0 b) (α 0)

include Lu hL hr hc he hdiag in
/-- **A moment at an even degree on an even leg**: the even equality with loops at one end, which is
then closed. -/
theorem gad_momA {n0 : ℕ} (hn : n0 < OrdPal.ordLAt OrdPal.PeriodFn.least c) (hev : n0 % 2 = 0) :
    TypedAt c (envOf L) q 1 (fun _ => OrdPal.ordLAt OrdPal.PeriodFn.least c) (fun α => rhoP Lu c ^ 2 * pmom c (envOf L) n0 (α 0)) := by
  have hl : 0 < OrdPal.ordLAt OrdPal.PeriodFn.least c := by have := (OrdPal.ordLAt_even_one_lt OrdPal.PeriodFn.least c).2; omega
  have h := ((gad_AA Lu hL hr hc he hdiag).loopsAt Lu hL hr hc he 0 (n0 / 2)).hide Lu hL hr hc he
  refine h.congr ?_ ?_
  · funext i; fin_cases i; simp
  · intro α
    have hd : OrdPal.ordLAt OrdPal.PeriodFn.least c + 2 * (n0 / 2) = n0 + OrdPal.ordLAt OrdPal.PeriodFn.least c * 1 := by omega
    simp only [Fin.isValue, ↓reduceIte, Fin.cons_one, Fin.cons_zero, hd]
    have e : ∀ b, pmom c (envOf L) (n0 + OrdPal.ordLAt OrdPal.PeriodFn.least c * 1) b * (rhoP Lu c ^ 2 * if α 0 = b then 1 else 0) =
        (rhoP Lu c ^ 2 * pmom c (envOf L) n0 b) * (if α 0 = b then 1 else 0) := fun b => by
      rw [pmom_mod Lu hL hr hc he, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hn]; ring
    simp only [e]
    exact sum_delta 0 (fun b => rhoP Lu c ^ 2 * pmom c (envOf L) n0 b) (α 0)

end Gadgets

/-! ### Section 43.1: the given tensors are typed tensors -/

theorem eqT_three {Col : Type} [Fintype Col] [DecidableEq Col] (a b d : Col) :
    (eqT [a, b, d] : ℂ) = if a = b ∧ b = d then 1 else 0 := by
  simp only [eqT, spiderEff, spiderOn, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
    one_mul]
  by_cases h : a = b ∧ b = d
  · obtain ⟨rfl, rfl⟩ := h; simp
  · rw [if_neg h]
    refine Finset.sum_eq_zero fun x _ => ?_
    by_cases ha : a = x
    · subst ha
      by_cases hb : b = a
      · subst hb
        have : ¬ d = b := fun e => h ⟨rfl, e.symm⟩
        simp [this]
      · simp [hb]
    · simp [ha]

section Final

variable {q : ℕ} {D : Fin q → Fin q → ℂ} (Lu : OrdinaryLift D) {c : SheetCode} {L : List ℝ}
  (hL : List.Forall₂ Describes c.vars L) (hr : c.rows = q) (hc : c.cols = q)
  (he : ∀ x y : Fin q, NumC.Good (envOf L) (c.entry x y) ∧ D x y = NumC.val (envOf L) (c.entry x y))
  [NeZero (nCls c)]

/-- The conclusion of `givT_typed` for one typed tensor `(ss, σ)`. -/
def TypedTensor (c : SheetCode) [NeZero (nCls c)] (y : ℕ → ℝ) (ss : List Srt) (σ : List (OrdPal.ordColAt OrdPal.PeriodFn.least c) → ℂ) : Prop :=
  ∃ (V E : Type) (_ : Fintype V) (_ : Fintype E) (G : MultiGraph (Fin ss.length ⊕ V) E),
    Nonempty (OrderedBoundaryDrawing G) ∧ (∀ i, G.degree (.inl i) % OrdPal.ordLAt OrdPal.PeriodFn.least c = legRes (OrdPal.ordLAt OrdPal.PeriodFn.least c) (ss.get i)) ∧
    ∃ κ : ℂ, κ ≠ 0 ∧
      (∀ (l : List (OrdPal.ordColAt OrdPal.PeriodFn.least c)) (h : l.length = ss.length), σ l = κ * classP c y G (fun i => l.get (Fin.cast h.symm i))) ∧
      ∀ z, read (psiT c y) ss σ z = κ * read (psiT c y) ss
        (fun l => if h : l.length = ss.length then classP c y G (fun i => l.get (Fin.cast h.symm i)) else 0) z

include Lu hL hr hc he in
theorem typedTensor_of {ss : List Srt} {σ : List (OrdPal.ordColAt OrdPal.PeriodFn.least c) → ℂ} {d : Fin ss.length → ℕ}
    {z : (Fin ss.length → OrdPal.ordColAt OrdPal.PeriodFn.least c) → ℂ} (h : TypedAt c (envOf L) q ss.length d z)
    (hres : ∀ i, d i % OrdPal.ordLAt OrdPal.PeriodFn.least c = legRes (OrdPal.ordLAt OrdPal.PeriodFn.least c) (ss.get i)) (κ : ℂ) (hκ : κ ≠ 0)
    (hσ : ∀ α, σ (List.ofFn α) = κ * z α) : TypedTensor c (envOf L) ss σ := by
  obtain ⟨V, E, _, _, G, hDr, hdeg, hz⟩ := h.realise Lu hL hr hc he
  have ha : ∀ (l : List (OrdPal.ordColAt OrdPal.PeriodFn.least c)) (h : l.length = ss.length),
      σ l = κ * classP c (envOf L) G (fun i => l.get (Fin.cast h.symm i)) := fun l h => by
    have e : l = List.ofFn (fun i : Fin ss.length => l.get (Fin.cast h.symm i)) := by
      conv_lhs => rw [← List.ofFn_get l]
      exact List.ofFn_congr h l.get
    have hh := hσ (fun i : Fin ss.length => l.get (Fin.cast h.symm i))
    rw [← e] at hh
    rw [hh, hz]
  refine ⟨V, E, inferInstance, inferInstance, G, hDr, fun i => by rw [hdeg]; exact hres i, κ, hκ, ha, fun w => ?_⟩
  unfold read
  rcases hrd : rd (psiT c (envOf L)) ss w with _ | r
  · simp
  · have hl := (rd_length (psiT c (envOf L)) ss w r hrd).1
    simp only [dif_pos hl, ha r.1 hl]
    ring

theorem rhoP_ne (Lu : OrdinaryLift D) (c : SheetCode) [NeZero (nCls c)] : rhoP Lu c ≠ 0 := by
  unfold rhoP
  refine mul_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.2 Lu.rowSize_pos.ne')) (Nat.cast_ne_zero.2 Fintype.card_ne_zero)

theorem delta_pair {P Q R : Prop} [Decidable P] [Decidable Q] [Decidable R] (h : P ↔ Q ∧ R) {k : ℂ}
    (hk : k ≠ 0) : (if P then (1 : ℂ) else 0) = k⁻¹ * (k * (if Q then 1 else 0) * (if R then 1 else 0)) := by
  by_cases hQ : Q <;> by_cases hR : R <;> simp [h, hQ, hR, hk]

theorem div_eq_aux (x p k : ℂ) (hp : p ≠ 0) (hk : k ≠ 0) : x / p = (p * k)⁻¹ * (k * x) := by
  field_simp

theorem all3_iff {X : Type} (β : Fin 3 → X) : (β 1 = β 0 ∧ β 2 = β 0) ↔ ∀ i j, β i = β j := by
  constructor
  · rintro ⟨h1, h2⟩ i j
    have h : ∀ i, β i = β 0 := fun i => by fin_cases i <;> simp [h1, h2]
    rw [h i, h j]
  · intro h; exact ⟨h 1 0, h 2 0⟩

theorem eq3_iff {X : Type} (α : Fin 3 → X) : (α 0 = α 1 ∧ α 1 = α 2) ↔ ∀ i j, α i = α j := by
  rw [← all3_iff]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨h1.symm, (h1.trans h2).symm⟩
  · rintro ⟨h1, h2⟩; exact ⟨h1.symm, h1.trans h2.symm⟩

theorem allcomp_iff {X : Type} {m m' : ℕ} (e : Fin m ≃ Fin m') (α : Fin m' → X) :
    (∀ i j, α (e i) = α (e j)) ↔ ∀ i j, α i = α j := by
  constructor
  · intro h i j
    have := h (e.symm i) (e.symm j)
    simpa using this
  · intro h i j; exact h _ _

theorem flip12_0 : (finAddFlip (0 : Fin (1 + 2)) : Fin (2 + 1)) = 2 := by decide
theorem flip12_1 : (finAddFlip (1 : Fin (1 + 2)) : Fin (2 + 1)) = 0 := by decide
theorem flip12_2 : (finAddFlip (2 : Fin (1 + 2)) : Fin (2 + 1)) = 1 := by decide
theorem flip21_0 : (finAddFlip (0 : Fin (2 + 1)) : Fin (1 + 2)) = 1 := by decide
theorem flip21_1 : (finAddFlip (1 : Fin (2 + 1)) : Fin (1 + 2)) = 2 := by decide
theorem flip21_2 : (finAddFlip (2 : Fin (2 + 1)) : Fin (1 + 2)) = 0 := by decide

end Final

/-- **The given tensors of Section 43.1 are typed tensors** (Section 17.5, Section 43.1): each tensor
`(ss, σ)` of the list `givT` is, up to a nonzero number `κ`, the value on twin classes of a plane gadget of
the synchronised power whose terminals have the degrees of its legs modulo the period (`0` for an even,
`1` for an odd and `-1` for a reversed leg), and so is its reading on colour wires through `emb` and its
conjugate. This includes the equality of two reversed legs: loops bring the degree to the residue `-1`,
and with unit diagonal they change no value on twin classes. -/
theorem givT_typed {q : ℕ} (P : SymPlGH.GHStatement.Presentation q) (c : SheetCode) (L : List ℝ)
    (hd : Denotes c (.ordinary P)) (hS : (EdgeProblem.ordinary P).IsSheet) (hD : Described c (.ordinary P) L)
    [NeZero (nCls c)] :
    ∀ e ∈ givT c (envOf L), TypedTensor c (envOf L) e.1 e.2 := by
  obtain ⟨Lu, hU⟩ := SymPlGH.Paper.OddMomentSharp.exists_lift_powPeriod hd hS
  obtain ⟨-, hr, hc, -⟩ := id hd
  change c.rows = q at hr
  change c.cols = q at hc
  have hL := hD.1
  have he : ∀ x y : Fin q, NumC.Good (envOf L) (c.entry x y) ∧
      P.field.complexEmbedding (P.interaction.table x y) = NumC.val (envOf L) (c.entry x y) := fun x y => hD.2 x y
  obtain ⟨-, -, hdiag, -, -⟩ := hU
  have hl1 := (OrdPal.ordLAt_even_one_lt OrdPal.PeriodFn.least c).2
  have hρ := rhoP_ne Lu c
  have m0 : OrdPal.ordLAt OrdPal.PeriodFn.least c % OrdPal.ordLAt OrdPal.PeriodFn.least c = 0 := Nat.mod_self _
  have m2 : 2 * OrdPal.ordLAt OrdPal.PeriodFn.least c % OrdPal.ordLAt OrdPal.PeriodFn.least c = 0 := Nat.mul_mod_left _ _
  have m1 : 1 % OrdPal.ordLAt OrdPal.PeriodFn.least c = 1 := Nat.mod_eq_of_lt hl1
  have mY : (OrdPal.ordLAt OrdPal.PeriodFn.least c - 1) % OrdPal.ordLAt OrdPal.PeriodFn.least c = OrdPal.ordLAt OrdPal.PeriodFn.least c - 1 := Nat.mod_eq_of_lt (by omega)
  have mY2 : (2 * OrdPal.ordLAt OrdPal.PeriodFn.least c - 1) % OrdPal.ordLAt OrdPal.PeriodFn.least c = OrdPal.ordLAt OrdPal.PeriodFn.least c - 1 := by
    rw [show 2 * OrdPal.ordLAt OrdPal.PeriodFn.least c - 1 = (OrdPal.ordLAt OrdPal.PeriodFn.least c - 1) + OrdPal.ordLAt OrdPal.PeriodFn.least c * 1 by omega, Nat.add_mul_mod_self_left, mY]
  have h3 : ∀ (a b d : OrdPal.ordColAt OrdPal.PeriodFn.least c) (k : ℂ), k ≠ 0 →
      (eqT [a, b, d] : ℂ) = k⁻¹ * (k * (if b = a then 1 else 0) * (if d = a then 1 else 0)) := by
    intro a b d k hk
    rw [eqT_three]
    by_cases h1 : b = a
    · subst h1
      by_cases h2 : d = b
      · subst h2; simp [hk]
      · simp [h2, Ne.symm h2]
    · simp [h1, Ne.symm h1]
  have resYXA : ∀ j : Fin 3, (fun i : Fin 3 => if (i : ℕ) = 0 then 2 * OrdPal.ordLAt OrdPal.PeriodFn.least c - 1 else if (i : ℕ) = 1 then 1
      else OrdPal.ordLAt OrdPal.PeriodFn.least c) j % OrdPal.ordLAt OrdPal.PeriodFn.least c = legRes (OrdPal.ordLAt OrdPal.PeriodFn.least c) (([.Y, .X, .A] : List Srt).get j) := fun j => by
    fin_cases j <;> simp [legRes, m0, m1, mY2]
  have resYAX : ∀ j : Fin 3, (fun i : Fin 3 => if (i : ℕ) = 0 then 2 * OrdPal.ordLAt OrdPal.PeriodFn.least c - 1 else if (i : ℕ) = 1 then OrdPal.ordLAt OrdPal.PeriodFn.least c
      else 1) j % OrdPal.ordLAt OrdPal.PeriodFn.least c = legRes (OrdPal.ordLAt OrdPal.PeriodFn.least c) (([.Y, .A, .X] : List Srt).get j) := fun j => by
    fin_cases j <;> simp [legRes, m0, m1, mY2]
  intro e he'
  simp only [givT, List.mem_append, List.mem_cons, List.mem_map, List.not_mem_nil, or_false] at he'
  rcases he' with ((rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) | ⟨n, hn, rfl⟩)
  · exact typedTensor_of Lu hL hr hc he (ss := [.A]) TypedAt.bare (fun i => by fin_cases i; simp [legRes])
      1 one_ne_zero fun α => by simp [eqT_one]
  · exact typedTensor_of Lu hL hr hc he (ss := [.A, .A, .A]) (gad_AAA Lu hL hr hc he hdiag)
      (fun i => by fin_cases i <;> simp [legRes, m0, m2]) _ (inv_ne_zero (pow_ne_zero 4 hρ))
      fun α => by simp only [List.ofFn_succ, List.ofFn_zero]; rw [h3 _ _ _ _ (pow_ne_zero 4 hρ)]; simp [mul_assoc]
  · exact typedTensor_of Lu hL hr hc he (ss := [.A]) TypedAt.bare (fun i => by fin_cases i; simp [legRes])
      1 one_ne_zero fun α => by simp [eqT_one]
  · exact typedTensor_of Lu hL hr hc he (ss := [.A, .A, .A]) (gad_AAA Lu hL hr hc he hdiag)
      (fun i => by fin_cases i <;> simp [legRes, m0, m2]) _ (inv_ne_zero (pow_ne_zero 4 hρ))
      fun α => by simp only [List.ofFn_succ, List.ofFn_zero]; rw [h3 _ _ _ _ (pow_ne_zero 4 hρ)]; simp [mul_assoc]
  · -- [X, Y, A]
    exact typedTensor_of Lu hL hr hc he (ss := [.X, .Y, .A])
      (TypedAt.rotate (a := 2) (b := 1) (gad_YAX Lu hL hr hc he hdiag))
      (fun i => by
        rw [show ([.X, .Y, .A] : List Srt).get i = ([.Y, .A, .X] : List Srt).get ((@finAddFlip 2 1).symm i) by
          fin_cases i <;> decide]
        exact resYAX ((@finAddFlip 2 1).symm i)) _ (inv_ne_zero (pow_ne_zero 3 hρ))
      fun α => by
        simp only [List.ofFn_succ, List.ofFn_zero]
        rw [eqT_three]
        exact delta_pair ((eq3_iff α).trans ((allcomp_iff (@finAddFlip 2 1) α).symm.trans
          (all3_iff (α ∘ @finAddFlip 2 1)).symm)) (pow_ne_zero 3 hρ)
  · -- [X, A, Y]
    exact typedTensor_of Lu hL hr hc he (ss := [.X, .A, .Y])
      (TypedAt.rotate (a := 1) (b := 2) (gad_YXA Lu hL hr hc he hdiag))
      (fun i => by
        rw [show ([.X, .A, .Y] : List Srt).get i = ([.Y, .X, .A] : List Srt).get ((@finAddFlip 1 2).symm i) by
          fin_cases i <;> decide]
        exact resYXA ((@finAddFlip 1 2).symm i)) _ (inv_ne_zero (pow_ne_zero 3 hρ))
      fun α => by
        simp only [List.ofFn_succ, List.ofFn_zero]
        rw [eqT_three]
        exact delta_pair ((eq3_iff α).trans ((allcomp_iff (@finAddFlip 1 2) α).symm.trans
          (all3_iff (α ∘ @finAddFlip 1 2)).symm)) (pow_ne_zero 3 hρ)
  · -- [Y, X, A]
    exact typedTensor_of Lu hL hr hc he (ss := [.Y, .X, .A]) (gad_YXA Lu hL hr hc he hdiag)
      resYXA _ (inv_ne_zero (pow_ne_zero 3 hρ))
      fun α => by
        simp only [List.ofFn_succ, List.ofFn_zero]
        rw [eqT_three]
        exact delta_pair ((eq3_iff α).trans (all3_iff α).symm) (pow_ne_zero 3 hρ)
  · -- [Y, A, X]
    exact typedTensor_of Lu hL hr hc he (ss := [.Y, .A, .X]) (gad_YAX Lu hL hr hc he hdiag)
      resYAX _ (inv_ne_zero (pow_ne_zero 3 hρ))
      fun α => by
        simp only [List.ofFn_succ, List.ofFn_zero]
        rw [eqT_three]
        exact delta_pair ((eq3_iff α).trans (all3_iff α).symm) (pow_ne_zero 3 hρ)
  · -- [A, X, Y]
    exact typedTensor_of Lu hL hr hc he (ss := [.A, .X, .Y])
      (TypedAt.rotate (a := 1) (b := 2) (gad_YAX Lu hL hr hc he hdiag))
      (fun i => by
        rw [show ([.A, .X, .Y] : List Srt).get i = ([.Y, .A, .X] : List Srt).get ((@finAddFlip 1 2).symm i) by
          fin_cases i <;> decide]
        exact resYAX ((@finAddFlip 1 2).symm i)) _ (inv_ne_zero (pow_ne_zero 3 hρ))
      fun α => by
        simp only [List.ofFn_succ, List.ofFn_zero]
        rw [eqT_three]
        exact delta_pair ((eq3_iff α).trans ((allcomp_iff (@finAddFlip 1 2) α).symm.trans
          (all3_iff (α ∘ @finAddFlip 1 2)).symm)) (pow_ne_zero 3 hρ)
  · -- [A, Y, X]
    exact typedTensor_of Lu hL hr hc he (ss := [.A, .Y, .X])
      (TypedAt.rotate (a := 2) (b := 1) (gad_YXA Lu hL hr hc he hdiag))
      (fun i => by
        rw [show ([.A, .Y, .X] : List Srt).get i = ([.Y, .X, .A] : List Srt).get ((@finAddFlip 2 1).symm i) by
          fin_cases i <;> decide]
        exact resYXA ((@finAddFlip 2 1).symm i)) _ (inv_ne_zero (pow_ne_zero 3 hρ))
      fun α => by
        simp only [List.ofFn_succ, List.ofFn_zero]
        rw [eqT_three]
        exact delta_pair ((eq3_iff α).trans ((allcomp_iff (@finAddFlip 2 1) α).symm.trans
          (all3_iff (α ∘ @finAddFlip 2 1)).symm)) (pow_ne_zero 3 hρ)
  · -- [Y, Y]
    exact typedTensor_of Lu hL hr hc he (ss := [.Y, .Y]) (gad_YY Lu hL hr hc he hdiag)
      (fun i => by fin_cases i <;> simp [legRes, mY]) _ (inv_ne_zero hρ)
      fun α => by
        simp only [List.ofFn_succ, List.ofFn_zero]
        rw [eqT_pair]
        split_ifs with h1 h2 h2
        · rw [mul_one, inv_mul_cancel₀ hρ]
        · exact absurd h1.symm h2
        · exact absurd h2.symm h1
        · simp
  · -- [X, X]
    exact typedTensor_of Lu hL hr hc he (ss := [.X, .X]) TypedAt.edge
      (fun i => by fin_cases i <;> simp [legRes, m1]) _ (inv_ne_zero (sqm_ne_zero c))
      fun α => by simp [List.ofFn_succ, pairW, edgeT]
  · -- [A, A]
    exact typedTensor_of Lu hL hr hc he (ss := [.A, .A]) (gad_AA Lu hL hr hc he hdiag)
      (fun i => by fin_cases i <;> simp [legRes, m0]) _ (inv_ne_zero (pow_ne_zero 2 hρ))
      fun α => by
        simp only [List.ofFn_succ, List.ofFn_zero]
        rw [eqT_pair]
        split_ifs with h1 h2 h2
        · rw [mul_one, inv_mul_cancel₀ (pow_ne_zero 2 hρ)]
        · exact absurd h1.symm h2
        · exact absurd h2.symm h1
        · simp
  · -- the moments
    simp only [nzDeg, List.mem_filter, List.mem_range, decide_eq_true_eq] at hn
    obtain ⟨hlt, hnz⟩ := hn
    have hpn := pnorm_ne_zero c (envOf L) hnz
    by_cases hp : n % 2 = 0
    · exact typedTensor_of Lu hL hr hc he (ss := [if n % 2 = 0 then .A else .X]) (gad_momA Lu hL hr hc he hdiag hlt hp)
        (fun i => by fin_cases i; simp [legRes, hp, m0]) ((pnorm c (envOf L) n : ℂ) * rhoP Lu c ^ 2)⁻¹
        (inv_ne_zero (mul_ne_zero hpn (pow_ne_zero 2 hρ)))
        fun α => by
          simp only [List.ofFn_succ, List.ofFn_zero, spiderEff_one, nmom]
          exact div_eq_aux _ _ _ hpn (pow_ne_zero 2 hρ)
    · have ho : n % 2 = 1 := by omega
      exact typedTensor_of Lu hL hr hc he (ss := [if n % 2 = 0 then .A else .X]) (gad_momX Lu hL hr hc he hdiag hlt ho)
        (fun i => by fin_cases i; simp [legRes, hp, m1]) ((pnorm c (envOf L) n : ℂ) * rhoP Lu c)⁻¹
        (inv_ne_zero (mul_ne_zero hpn hρ))
        fun α => by
          simp only [List.ofFn_succ, List.ofFn_zero, spiderEff_one, nmom]
          exact div_eq_aux _ _ _ hpn hρ

end SymPlGH.Paper.OddMomentCertificate
