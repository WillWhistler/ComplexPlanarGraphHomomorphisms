module

public import SymPlGH.Paper.Section14RecordPlusEntryAddedReaders
public import SymPlGH.Paper.Section14RecordPlusEntryPlainMaps

/-!
# The public and the private expression compared node by node (Lemma 14.37)

Two marked expressions with the same words **match** (`LiftEq`) when their partial sums agree at every right lift, and a
marked expression **vanishes** (`LiftZero`) when its partial sum is zero at every right lift. Matching and vanishing
pass through composites and tensor products whose own labels are not marked (`LiftEq.comp`, `LiftEq.tensor`,
`LiftZero.comp_left`, …). A coupon whose labels other than `g₀` give zero terms matches, at the mark `g₀`, any unmarked
expression with its matrix as value (`liftEq_forced`), and vanishes at every other mark (`liftZero_forced`). Unmarked
expressions with the same value match (`liftEq_nil`). At a node read at the unit, a match of the readings at the unit
is enough for the tensor rule (`tensorNodeAt_congr`).

The comparison of the closed expressions is then read on the sites. The positions of the private expression are
**kept** (`src j = some i`, at the value of the public position `i`) or **added** (`src j = none`); some public
positions are **dropped** with a forced value (`forced i = some c`); the added positions are given a value by a
propagation `prop` of the public tuple, which may fail. Suppose that the public expression vanishes where a forced
value is missing, that elsewhere it matches the private expression marked at its kept positions alone, and that the
private expression vanishes off the propagated values on the added positions (and everywhere if the propagation
fails). Then a conversion of the tuples rejecting a tuple exactly where a forced value is missing or the propagation
fails, and otherwise giving the public values at the kept positions and the propagated values at the added ones, has
the alternatives of the conversion (`privateAlternatives_of_sites`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open Matrix SymPlGH.Evaluation.Odd.Record
open SymPlGH.Record.Direct (CExpr CompressedExpansion OExpr)
open SymPlGH.Evaluation.Summation (marginal)
open scoped BigOperators Kronecker

section Match

variable {n : ℕ} {S : CouponSignature n} {𝕜 : Type} [CommRing 𝕜] {Λ : Type} [Fintype Λ] [DecidableEq Λ]
  {H : Type} [Group H] {G : Type} [Fintype G] {d : ℕ}
variable (A : RegAlgebra Λ 𝕜) (dim : Fin n → ℕ) (σ : Fin n → H)
  (P : H → ∀ a, RefPassage Λ (Fin (dim a)) 𝕜)
  (mat : ∀ k, Matrix (WordIdx dim (S.output k)) (WordIdx dim (S.input k)) 𝕜)
  (Pi : H → G → Matrix (Λ × Λ) (Λ × Λ) 𝕜) (readers : Fin n → ℕ)
  (Θ : H → ∀ a, Fin (readers a) → Matrix (Λ × WordIdx dim [a]) (Λ × WordIdx dim [a]) 𝕜)
  (code : G ↪ Fin d) (hr : ∀ a, readers a ≤ d)

/-- **Two marked expressions match**: their partial sums agree at every right lift. -/
def LiftEq {u v : List (Fin n)} (e : Expr S u v) (ps : List ℕ) (y : List (Fin d)) (e' : Expr S u v) (ps' : List ℕ)
    (y' : List (Fin d)) : Prop :=
  ∀ ρ : H, liftSum A dim σ P mat Pi readers Θ code hr ρ e ps y = liftSum A dim σ P mat Pi readers Θ code hr ρ e' ps' y'

/-- **A marked expression vanishes**: its partial sum is zero at every right lift. -/
def LiftZero {u v : List (Fin n)} (e : Expr S u v) (ps : List ℕ) (y : List (Fin d)) : Prop :=
  ∀ ρ : H, liftSum A dim σ P mat Pi readers Θ code hr ρ e ps y = 0

variable {A dim σ P mat Pi readers Θ code hr}

theorem LiftEq.refl {u v : List (Fin n)} (e : Expr S u v) (ps : List ℕ) (y : List (Fin d)) :
    LiftEq A dim σ P mat Pi readers Θ code hr e ps y e ps y := fun _ => rfl

theorem LiftEq.symm {u v : List (Fin n)} {e e' : Expr S u v} {ps ps' : List ℕ} {y y' : List (Fin d)}
    (h : LiftEq A dim σ P mat Pi readers Θ code hr e ps y e' ps' y') :
    LiftEq A dim σ P mat Pi readers Θ code hr e' ps' y' e ps y := fun ρ => (h ρ).symm

theorem LiftEq.trans {u v : List (Fin n)} {e e' e'' : Expr S u v} {ps ps' ps'' : List ℕ}
    {y y' y'' : List (Fin d)} (h : LiftEq A dim σ P mat Pi readers Θ code hr e ps y e' ps' y')
    (h' : LiftEq A dim σ P mat Pi readers Θ code hr e' ps' y' e'' ps'' y'') :
    LiftEq A dim σ P mat Pi readers Θ code hr e ps y e'' ps'' y'' := fun ρ => (h ρ).trans (h' ρ)

theorem LiftZero.of_liftEq {u v : List (Fin n)} {e e' : Expr S u v} {ps ps' : List ℕ} {y y' : List (Fin d)}
    (h : LiftEq A dim σ P mat Pi readers Θ code hr e ps y e' ps' y')
    (h' : LiftZero A dim σ P mat Pi readers Θ code hr e' ps' y') :
    LiftZero A dim σ P mat Pi readers Θ code hr e ps y := fun ρ => (h ρ).trans (h' ρ)

/-- Marks equal up to permutation match. -/
theorem liftEq_perm {u v : List (Fin n)} (e : Expr S u v) {ps ps' : List ℕ} {y y' : List (Fin d)}
    (hy : y.length = ps.length) (hy' : y'.length = ps'.length) (hp : (ps.zip y).Perm (ps'.zip y')) :
    LiftEq A dim σ P mat Pi readers Θ code hr e ps y e ps' y' :=
  fun ρ => liftSum_perm A dim σ P mat Pi readers Θ code hr ρ e hy hy' hp

/-- **Unmarked expressions with the same value match.** -/
theorem liftEq_nil (complete : ∀ t, ∑ g, Pi t g = 1) (readers_complete : ∀ l a, ∑ i, Θ l a i = 1)
    {u v : List (Fin n)} (e e' : Expr S u v) (hv : Expr.value dim mat e = Expr.value dim mat e') :
    LiftEq A dim σ P mat Pi readers Θ code hr e [] [] e' [] [] := by
  intro ρ
  rw [liftSum_nil A dim σ P mat Pi readers Θ code hr complete readers_complete,
    liftSum_nil A dim σ P mat Pi readers Θ code hr complete readers_complete, hv]

/-- **An unmarked reader matches the identity on its letter** (a reader whose slot is summed). -/
theorem liftEq_read_id (complete : ∀ t, ∑ g, Pi t g = 1) (readers_complete : ∀ l a, ∑ i, Θ l a i = 1) (a : Fin n) :
    LiftEq A dim σ P mat Pi readers Θ code hr (Expr.read (S := S) a) [] [] (Expr.id [a]) [] [] :=
  liftEq_nil complete readers_complete _ _ rfl

/-- **Matches compose** at a composite whose own label is not marked. -/
theorem LiftEq.comp (complete : ∀ t, ∑ g, Pi t g = 1) {u v w : List (Fin n)} {f f' : Expr S u v}
    {g g' : Expr S v w} {pf pg pf' pg' : List ℕ} {yf yg yf' yg' : List (Fin d)}
    (bf : ∀ p ∈ pf, p < Expr.arity f) (bf' : ∀ p ∈ pf', p < Expr.arity f')
    (lf : yf.length = pf.length) (lf' : yf'.length = pf'.length)
    (hf : LiftEq A dim σ P mat Pi readers Θ code hr f pf yf f' pf' yf')
    (hg : LiftEq A dim σ P mat Pi readers Θ code hr g pg yg g' pg' yg') :
    LiftEq A dim σ P mat Pi readers Θ code hr (Expr.comp f g) (pf.map (· + 1) ++ pg.map (· + (1 + Expr.arity f)))
      (yf ++ yg) (Expr.comp f' g') (pf'.map (· + 1) ++ pg'.map (· + (1 + Expr.arity f'))) (yf' ++ yg') := by
  intro ρ
  rw [liftSum_comp A dim σ P mat Pi readers Θ code hr complete ρ f g _ bf,
    liftSum_comp A dim σ P mat Pi readers Θ code hr complete ρ f' g' _ bf']
  rw [← lf, ← lf', List.take_left, List.drop_left, List.take_left, List.drop_left, hf ρ, hg ρ]

/-- **Matches tensor** at a tensor product whose own label is not marked. -/
theorem LiftEq.tensor (complete : ∀ t, ∑ g, Pi t g = 1) {u v u' v' : List (Fin n)} {f f' : Expr S u v}
    {g g' : Expr S u' v'} {pf pg pf' pg' : List ℕ} {yf yg yf' yg' : List (Fin d)}
    (bf : ∀ p ∈ pf, p < Expr.arity f) (bf' : ∀ p ∈ pf', p < Expr.arity f')
    (lf : yf.length = pf.length) (lf' : yf'.length = pf'.length)
    (hf : LiftEq A dim σ P mat Pi readers Θ code hr f pf yf f' pf' yf')
    (hg : LiftEq A dim σ P mat Pi readers Θ code hr g pg yg g' pg' yg') :
    LiftEq A dim σ P mat Pi readers Θ code hr (Expr.tensor f g) (pf.map (· + 1) ++ pg.map (· + (1 + Expr.arity f)))
      (yf ++ yg) (Expr.tensor f' g') (pf'.map (· + 1) ++ pg'.map (· + (1 + Expr.arity f'))) (yf' ++ yg') := by
  intro ρ
  rw [liftSum_tensor A dim σ P mat Pi readers Θ code hr complete ρ f g _ bf,
    liftSum_tensor A dim σ P mat Pi readers Θ code hr complete ρ f' g' _ bf']
  rw [← lf, ← lf', List.take_left, List.drop_left, List.take_left, List.drop_left, hf _, hg ρ]

omit [Fintype G] in
theorem compNode_zero_left' {Y V W : Type} [Fintype V] (X : Matrix (Λ × V) ((Λ × Λ) × Y) 𝕜) :
    compNode A (0 : Matrix (Λ × W) ((Λ × Λ) × V) 𝕜) X = 0 := by
  ext p q
  simp [compNode]

omit [Fintype G] in
theorem compNode_zero_right' {Y V W : Type} [Fintype V] (Z : Matrix (Λ × W) ((Λ × Λ) × V) 𝕜) :
    compNode A Z (0 : Matrix (Λ × V) ((Λ × Λ) × Y) 𝕜) = 0 := by
  ext p q
  simp [compNode]

omit [Fintype G] in
theorem tensorNodeAt_zero_left {Y V Y' V' : Type} [Fintype Y] [DecidableEq Y] [Fintype V] [DecidableEq V]
    [Fintype Y'] [DecidableEq Y'] [Fintype V'] [DecidableEq V'] (PF PB : RefPassage Λ Y 𝕜)
    (X : Matrix (Λ × V') ((Λ × Λ) × Y') 𝕜) :
    tensorNodeAt A PF PB (0 : Matrix (Λ × V) ((Λ × Λ) × Y) 𝕜) X = 0 := by
  ext p q
  simp [tensorNodeAt, tensorConjAt, leftExtend, atUnit, Matrix.mul_apply]

omit [Fintype G] in
theorem tensorNodeAt_zero_right {Y V Y' V' : Type} [Fintype Y] [DecidableEq Y] [Fintype V] [DecidableEq V]
    [Fintype Y'] [DecidableEq Y'] [Fintype V'] [DecidableEq V'] (PF PB : RefPassage Λ Y 𝕜)
    (Z : Matrix (Λ × V) ((Λ × Λ) × Y) 𝕜) :
    tensorNodeAt A PF PB Z (0 : Matrix (Λ × V') ((Λ × Λ) × Y') 𝕜) = 0 := by
  ext p q
  simp [tensorNodeAt, tensorConjAt, leftExtend, atUnit, Matrix.mul_apply]

/-- A composite vanishes where its first arm vanishes. -/
theorem LiftZero.comp_left (complete : ∀ t, ∑ g, Pi t g = 1) {u v w : List (Fin n)} {f : Expr S u v}
    (g : Expr S v w) {pf : List ℕ} (pg : List ℕ) {yf : List (Fin d)} (yg : List (Fin d))
    (bf : ∀ p ∈ pf, p < Expr.arity f) (lf : yf.length = pf.length)
    (hf : LiftZero A dim σ P mat Pi readers Θ code hr f pf yf) :
    LiftZero A dim σ P mat Pi readers Θ code hr (Expr.comp f g) (pf.map (· + 1) ++ pg.map (· + (1 + Expr.arity f)))
      (yf ++ yg) := by
  intro ρ
  rw [liftSum_comp A dim σ P mat Pi readers Θ code hr complete ρ f g _ bf, ← lf, List.take_left, hf ρ,
    compNode_zero_right']

/-- A composite vanishes where its second arm vanishes. -/
theorem LiftZero.comp_right (complete : ∀ t, ∑ g, Pi t g = 1) {u v w : List (Fin n)} (f : Expr S u v)
    {g : Expr S v w} {pf pg : List ℕ} {yf yg : List (Fin d)}
    (bf : ∀ p ∈ pf, p < Expr.arity f) (lf : yf.length = pf.length)
    (hg : LiftZero A dim σ P mat Pi readers Θ code hr g pg yg) :
    LiftZero A dim σ P mat Pi readers Θ code hr (Expr.comp f g) (pf.map (· + 1) ++ pg.map (· + (1 + Expr.arity f)))
      (yf ++ yg) := by
  intro ρ
  rw [liftSum_comp A dim σ P mat Pi readers Θ code hr complete ρ f g _ bf, ← lf, List.drop_left, hg ρ,
    compNode_zero_left']

/-- A tensor product vanishes where its left arm vanishes. -/
theorem LiftZero.tensor_left (complete : ∀ t, ∑ g, Pi t g = 1) {u v u' v' : List (Fin n)} {f : Expr S u v}
    (g : Expr S u' v') {pf : List ℕ} (pg : List ℕ) {yf : List (Fin d)} (yg : List (Fin d))
    (bf : ∀ p ∈ pf, p < Expr.arity f) (lf : yf.length = pf.length)
    (hf : LiftZero A dim σ P mat Pi readers Θ code hr f pf yf) :
    LiftZero A dim σ P mat Pi readers Θ code hr (Expr.tensor f g)
      (pf.map (· + 1) ++ pg.map (· + (1 + Expr.arity f))) (yf ++ yg) := by
  intro ρ
  rw [liftSum_tensor A dim σ P mat Pi readers Θ code hr complete ρ f g _ bf, ← lf, List.take_left, hf _,
    tensorNodeAt_zero_left]
  simp

/-- A tensor product vanishes where its right arm vanishes. -/
theorem LiftZero.tensor_right (complete : ∀ t, ∑ g, Pi t g = 1) {u v u' v' : List (Fin n)} (f : Expr S u v)
    {g : Expr S u' v'} {pf pg : List ℕ} {yf yg : List (Fin d)}
    (bf : ∀ p ∈ pf, p < Expr.arity f) (lf : yf.length = pf.length)
    (hg : LiftZero A dim σ P mat Pi readers Θ code hr g pg yg) :
    LiftZero A dim σ P mat Pi readers Θ code hr (Expr.tensor f g)
      (pf.map (· + 1) ++ pg.map (· + (1 + Expr.arity f))) (yf ++ yg) := by
  intro ρ
  rw [liftSum_tensor A dim σ P mat Pi readers Θ code hr complete ρ f g _ bf, ← lf, List.drop_left, hg ρ,
    tensorNodeAt_zero_right]
  simp

/-- **A forced label matches the plain expression of its matrix**: a coupon whose labels other than `g₀` give zero
terms at every lift, marked at `g₀`, matches any unmarked expression with its matrix as value. -/
theorem liftEq_forced (complete : ∀ t, ∑ g, Pi t g = 1) (readers_complete : ∀ l a, ∑ i, Θ l a i = 1)
    (k : Fin S.coupons) (g₀ : G)
    (hzero : ∀ ρ g, g ≠ g₀ → Expr.liftTerm A dim σ P mat Pi readers Θ ρ (Expr.coupon (S := S) k) g = 0)
    (e' : Expr S (S.input k) (S.output k)) (hv : Expr.value dim mat e' = mat k) :
    LiftEq A dim σ P mat Pi readers Θ code hr (Expr.coupon k) [0] [code g₀] e' [] [] := by
  intro ρ
  rw [(liftSum_coupon_forced A dim σ P mat Pi readers Θ code hr complete ρ k g₀ (hzero ρ)).1,
    liftSum_nil A dim σ P mat Pi readers Θ code hr complete readers_complete, hv]

/-- **A forced label vanishes at every other mark.** -/
theorem liftZero_forced (k : Fin S.coupons) (g₀ : G)
    (hzero : ∀ ρ g, g ≠ g₀ → Expr.liftTerm A dim σ P mat Pi readers Θ ρ (Expr.coupon (S := S) k) g = 0)
    (t : Fin d) (ht : t ≠ code g₀) : LiftZero A dim σ P mat Pi readers Θ code hr (Expr.coupon (S := S) k) [0] [t] := by
  intro ρ
  by_cases hm : t ∈ Set.range code
  · obtain ⟨g, rfl⟩ := hm
    rw [liftSum_coupon]
    exact hzero ρ g fun h => ht (h ▸ rfl)
  · exact liftSum_coupon_of_not_mem A dim σ P mat Pi readers Θ code hr ρ k t hm

end Match

section AgreeMap

variable {n : ℕ} {S : CouponSignature n} {G : Type} {readers : Fin n → ℕ} {d : ℕ} (code : G ↪ Fin d)
  (hr : ∀ a, readers a ≤ d)

/-- Marks on a list of indices. -/
theorem agrees_map_iff {u v : List (Fin n)} (e : Expr S u v) (ℓ : Expr.Labels G readers e) {ι : Type}
    (L : List ι) (f : ι → ℕ) (g : ι → Fin d) :
    Agrees code hr e ℓ (L.map f) (L.map g) ↔ ∀ j ∈ L, (Expr.encode code hr e ℓ)[f j]? = some (g j) := by
  unfold Agrees
  induction L with
  | nil => simp
  | cons j L ih => simp [List.forall₂_cons, ih]

end AgreeMap

/-! ## The comparison on the sites of the closed expressions -/

section Sites

variable {n : ℕ} {S : CouponSignature n} {𝕜 : Type} [CommRing 𝕜] {Λ : Type} [Fintype Λ] [DecidableEq Λ]
  {H : Type} [Group H] {G : Type} [Fintype G] {d : ℕ}
variable (A : RegAlgebra Λ 𝕜) (dim : Fin n → ℕ) (σ : Fin n → H)
  (P : H → ∀ a, RefPassage Λ (Fin (dim a)) 𝕜)
  (mat : ∀ k, Matrix (WordIdx dim (S.output k)) (WordIdx dim (S.input k)) 𝕜)
  (Pi : H → G → Matrix (Λ × Λ) (Λ × Λ) 𝕜) (readers : Fin n → ℕ)
  (Θ : H → ∀ a, Fin (readers a) → Matrix (Λ × WordIdx dim [a]) (Λ × WordIdx dim [a]) 𝕜)
  (code : G ↪ Fin d) (hr : ∀ a, readers a ≤ d)

/-- **The private expression marked at the positions `kp` alone is the sum of its partial sums at the full tuples
agreeing there.** -/
theorem liftSum_kept_eq_sum (ρ : H) {u v : List (Fin n)} (e : Expr S u v) (ps : List ℕ)
    (hps : ∀ p ∈ ps, p < Expr.arity e) (kp : Fin ps.length → Bool) (val : Fin ps.length → Fin d) :
    liftSum A dim σ P mat Pi readers Θ code hr ρ e (((List.finRange ps.length).filter kp).map fun j => ps[j.val])
        (((List.finRange ps.length).filter kp).map val) =
      ∑ t ∈ Finset.univ.filter (fun t : Fin ps.length → Fin d => ∀ j, kp j = true → t j = val j),
        liftSum A dim σ P mat Pi readers Θ code hr ρ e ps (List.ofFn t) := by
  classical
  unfold liftSum
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ℓ _ => ?_
  have hb : ∀ j : Fin ps.length, ps[j.val] < (Expr.encode code hr e ℓ).length := by
    intro j
    rw [Expr.length_encode]
    exact hps _ (List.getElem_mem _)
  set t₀ : Fin ps.length → Fin d := fun j => (Expr.encode code hr e ℓ)[ps[j.val]]'(hb j)
  have hfull : ∀ t : Fin ps.length → Fin d, Agrees code hr e ℓ ps (List.ofFn t) ↔ t₀ = t := by
    intro t
    have key := agrees_map_iff code hr e ℓ (List.finRange ps.length) (fun j => ps[j.val]) t
    rw [List.map_getElem_finRange, ← List.ofFn_eq_map] at key
    rw [key]
    constructor
    · intro h
      funext j
      have := h j (List.mem_finRange j)
      rw [List.getElem?_eq_getElem (hb j)] at this
      exact Option.some.inj this
    · rintro rfl j _
      exact List.getElem?_eq_getElem (hb j)
  have hkept : Agrees code hr e ℓ (((List.finRange ps.length).filter kp).map fun j => ps[j.val])
      (((List.finRange ps.length).filter kp).map val) ↔ ∀ j, kp j = true → t₀ j = val j := by
    rw [agrees_map_iff code hr e ℓ]
    constructor
    · intro h j hj
      have := h j (List.mem_filter.mpr ⟨List.mem_finRange j, hj⟩)
      rw [List.getElem?_eq_getElem (hb j)] at this
      exact Option.some.inj this
    · intro h j hj
      rw [List.getElem?_eq_getElem (hb j)]
      exact congrArg some (h j (List.mem_filter.mp hj).2)
  simp only [hfull]
  rw [Finset.sum_ite_eq]
  by_cases h : ∀ j, kp j = true → t₀ j = val j
  · rw [if_pos (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩), if_pos (hkept.mpr h)]
  · rw [if_neg (fun hm => h (Finset.mem_filter.mp hm).2), if_neg (fun hm => h (hkept.mp hm))]

/-- The kept indices of the private positions: those with a public source. -/
def keptIdx {M N : ℕ} (src : Fin M → Option (Fin N)) : List (Fin M) :=
  (List.finRange M).filter fun j => (src j).isSome

/-- The values of the kept positions at a public tuple. -/
def keptVal {M N : ℕ} (src : Fin M → Option (Fin N)) (z : Fin N → Fin d) : List (Fin d) :=
  (List.finRange M).filterMap fun j => (src j).map z

/-- The tuple of the private positions built from a public tuple at the kept positions and the values `w` at the
added ones. -/
def siteTuple {M N : ℕ} (src : Fin M → Option (Fin N)) (z : Fin N → Fin d) (w : Fin M → Fin d) : Fin M → Fin d :=
  fun j => (src j).elim (w j) z

theorem map_siteTuple_kept {M N : ℕ} (src : Fin M → Option (Fin N)) (z : Fin N → Fin d) (w : Fin M → Fin d)
    (L : List (Fin M)) :
    (L.filter fun j => (src j).isSome).map (siteTuple src z w) = L.filterMap fun j => (src j).map z := by
  induction L with
  | nil => rfl
  | cons j L ih =>
      cases h : src j with
      | none => simp [List.filter_cons, List.filterMap_cons, h, ih]
      | some i => simp [List.filter_cons, List.filterMap_cons, h, ih, siteTuple]

/-- **The comparison on the sites at the partial sums**: a public tuple missing a forced value, or whose
propagation fails, has the zero public partial sum; otherwise the private partial sum at the site tuple is the
public one. -/
theorem liftSum_sites (ρ₀ : H) {e e' : Expr S [] []} {ps ps' : List ℕ} (hps' : ∀ p ∈ ps', p < Expr.arity e')
    (src : Fin ps'.length → Option (Fin ps.length)) (forced : Fin ps.length → Option (Fin d))
    (prop : (Fin ps.length → Fin d) → Option (Fin ps'.length → Fin d)) (z : Fin ps.length → Fin d)
    (hZ : (∃ i c, forced i = some c ∧ z i ≠ c) →
      liftSum A dim σ P mat Pi readers Θ code hr ρ₀ e ps (List.ofFn z) = 0)
    (hW : (∀ i c, forced i = some c → z i = c) →
      liftSum A dim σ P mat Pi readers Θ code hr ρ₀ e ps (List.ofFn z) =
        liftSum A dim σ P mat Pi readers Θ code hr ρ₀ e' ((keptIdx src).map fun j => ps'[j.val]) (keptVal src z))
    (hUnone : (∀ i c, forced i = some c → z i = c) → prop z = none →
      liftSum A dim σ P mat Pi readers Θ code hr ρ₀ e' ((keptIdx src).map fun j => ps'[j.val]) (keptVal src z) = 0)
    (hUsome : ∀ w, (∀ i c, forced i = some c → z i = c) → prop z = some w →
      ∀ t : Fin ps'.length → Fin d, (∀ j i, src j = some i → t j = z i) → (∃ j, src j = none ∧ t j ≠ w j) →
        liftSum A dim σ P mat Pi readers Θ code hr ρ₀ e' ps' (List.ofFn t) = 0) :
    ((¬ ∀ i c, forced i = some c → z i = c) ∨ prop z = none →
        liftSum A dim σ P mat Pi readers Θ code hr ρ₀ e ps (List.ofFn z) = 0) ∧
      ∀ w, (∀ i c, forced i = some c → z i = c) → prop z = some w →
        liftSum A dim σ P mat Pi readers Θ code hr ρ₀ e ps (List.ofFn z) =
          liftSum A dim σ P mat Pi readers Θ code hr ρ₀ e' ps' (List.ofFn (siteTuple src z w)) := by
  classical
  refine ⟨fun h => ?_, fun w hc hw => ?_⟩
  · by_cases hc : ∀ i c, forced i = some c → z i = c
    · rcases h with h | h
      · exact absurd hc h
      · rw [hW hc, hUnone hc h]
    · apply hZ
      push_neg at hc
      exact hc
  · rw [hW hc]
    have hk := liftSum_kept_eq_sum A dim σ P mat Pi readers Θ code hr ρ₀ e' ps' hps' (fun j => (src j).isSome)
      (siteTuple src z w)
    rw [map_siteTuple_kept] at hk
    unfold keptIdx keptVal
    rw [hk]
    refine Finset.sum_eq_single_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ _ => rfl⟩) ?_
    intro t ht hne
    have hagree := (Finset.mem_filter.mp ht).2
    refine hUsome w hc hw t (fun j i hj => ?_) ?_
    · have := hagree j (by simp [hj])
      rw [this]
      simp [siteTuple, hj]
    · by_contra hall
      push_neg at hall
      apply hne
      funext j
      cases hj : src j with
      | none => simp [siteTuple, hj, hall j hj]
      | some i =>
          have := hagree j (by simp [hj])
          rw [this]

end Sites

end SymPlGH.Paper.Section14Record
