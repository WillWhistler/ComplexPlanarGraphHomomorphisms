module

public import SymPlGH.Decision.Compile.Bal.RowsSpec
public import SymPlGH.Decision.Mixed.Replica
public import SymPlGH.Decision.Arithmetic.MixedUnit

/-!
# The coordinate pairs of the mixed tests in the balanced numbering

Theorem 41.3 (for two assignments `x, y` of the entire same boundary, the linear functional
`L_{x,y}(T) = T(x,…,x,y) - T(y,…,y,x)`; the colours are numbered. The order of the digit list is part of the
construction) with Section 43 (the test at the single word `A A`, on the spans of the rows). The
balanced numbering (`tupleIdx`, the rows of the ordinary and graded odd branches) reads the **first** digit as most
significant; for the two marks it concatenates the digits of the first mark followed by those of the second.

* `mixedHeadList p u v = [u, …, u, v]` (`p` copies of `u`): the places of the head tuple at one mark;
  `ofFn_replicaHead` reads it off `replicaHead`.
* `mixedHeadIdx a p x y`: the flat coordinate of the head tuple at the pair codes `x = (x / a, x % a)` and
  `y = (y / a, y % a)` of the two marks; the tail tuple at `(x, y)` is the head tuple at `(y, x)`.
* `mixedPairs a p`: the coordinate pairs `(head (x, y), head (y, x))` of the tests on `A A`, for `a` coordinates of
  `A` and `p + 1` digits; primitive recursive (`mixedPairs_primrec`).
* `tupleIdx_mixedHeadList`: the balanced code of one mark `(x, …, x, y)` is `x Σ_{i=1}^{p} a^i + y`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Decision.Compile.Bal

open SymPlGH.Decision.Replica

/-- **The places of the head tuple at one mark**: `p` copies of `u`, then `v`. -/
def mixedHeadList (p u v : ℕ) : List ℕ := List.replicate p u ++ [v]

/-- The places of a head tuple, read in order. -/
theorem ofFn_replicaHead {X : Type*} (p : ℕ) (g : X → ℕ) (x y : X) :
    List.ofFn (fun t : Fin (p + 1) => g (replicaHead p x y t)) = mixedHeadList p (g x) (g y) := by
  apply List.ext_getElem
  · simp [mixedHeadList]
  · intro i h1 h2
    simp only [List.getElem_ofFn, replicaHead, mixedHeadList]
    simp only [List.length_ofFn] at h1
    by_cases hi : i < p
    · simp only [hi, ↓reduceIte]
      rw [List.getElem_append_left (by simpa using hi)]
      simp
    · have hi' : i = p := by omega
      subst hi'
      simp

/-- **The flat coordinate of the head tuple** on `A A` at the pair codes `x`, `y`: the first mark's places followed
by the second mark's places, first place most significant. -/
def mixedHeadIdx (a p x y : ℕ) : ℕ :=
  tupleIdx a (mixedHeadList p (x / a) (y / a) ++ mixedHeadList p (x % a) (y % a))

/-- **The coordinate pairs of the mixed tests** `L_{x,y}` (for Theorem 43.4) on `A A`, for `a` coordinates of `A` and
`p + 1` digits: the head tuple at `(x, y)` and the tail tuple, the head tuple at `(y, x)`. -/
def mixedPairs (a p : ℕ) : List ((ℕ × ℕ) × (ℕ × ℕ)) :=
  (List.range (a * a)).flatMap fun x => (List.range (a * a)).map fun y =>
    ((mixedHeadIdx a p x y, 0), (mixedHeadIdx a p y x, 0))

/-- Every pair of head indices of `x, y < a²` is a mixed pair. -/
theorem mem_mixedPairs {a p x y : ℕ} (hx : x < a * a) (hy : y < a * a) :
    ((mixedHeadIdx a p x y, 0), (mixedHeadIdx a p y x, 0)) ∈ mixedPairs a p := by
  simp only [mixedPairs, List.mem_flatMap, List.mem_range, List.mem_map]
  exact ⟨x, hx, y, hy, rfl⟩

/-- Every mixed pair is the pair of head indices of some `x, y < a²`. -/
theorem mixedPairs_mem {a p : ℕ} {w : (ℕ × ℕ) × (ℕ × ℕ)} (hw : w ∈ mixedPairs a p) :
    ∃ x < a * a, ∃ y < a * a, w = ((mixedHeadIdx a p x y, 0), (mixedHeadIdx a p y x, 0)) := by
  simp only [mixedPairs, List.mem_flatMap, List.mem_range, List.mem_map] at hw
  obtain ⟨x, hx, y, hy, rfl⟩ := hw
  exact ⟨x, hx, y, hy, rfl⟩

/-! ### The balanced code of one mark -/

/-- The base-`a` index of a concatenated tuple is `idx l · a^|m| + idx m`. -/
theorem tupleIdx_append_eq (a : ℕ) (l m : List ℕ) :
    tupleIdx a (l ++ m) = tupleIdx a l * a ^ m.length + tupleIdx a m := by
  unfold tupleIdx
  rw [List.foldl_append]
  generalize List.foldl (fun acc z => acc * a + z) 0 l = s
  induction m generalizing s with
  | nil => simp
  | cons z m ih =>
    simp only [List.foldl_cons, List.length_cons]
    rw [ih (s * a + z), ih (0 * a + z)]
    ring

/-! ### Computability -/

/-- `mixedHeadList` is primitive recursive as a function of the tuple of its arguments. -/
theorem mixedHeadList_primrec : Primrec fun x : ℕ × ℕ × ℕ => mixedHeadList x.1 x.2.1 x.2.2 :=
  Primrec.list_append.comp
    (Primrec.list_map (Primrec.list_range.comp Primrec.fst) (Primrec.fst.comp (Primrec.snd.comp Primrec.fst)).to₂
      |>.of_eq fun x => by simp [List.map_const'])
    (Primrec.list_cons.comp (Primrec.snd.comp Primrec.snd) (Primrec.const []))

/-- `mixedHeadIdx` is primitive recursive as a function of the tuple of its arguments. -/
theorem mixedHeadIdx_primrec : Primrec fun x : ℕ × ℕ × ℕ × ℕ => mixedHeadIdx x.1 x.2.1 x.2.2.1 x.2.2.2 := by
  have a := (Primrec.fst : Primrec fun x : ℕ × ℕ × ℕ × ℕ => x.1)
  have p := Primrec.fst.comp (Primrec.snd : Primrec fun x : ℕ × ℕ × ℕ × ℕ => x.2)
  have xx := Primrec.fst.comp (Primrec.snd.comp (Primrec.snd : Primrec fun x : ℕ × ℕ × ℕ × ℕ => x.2))
  have yy := Primrec.snd.comp (Primrec.snd.comp (Primrec.snd : Primrec fun x : ℕ × ℕ × ℕ × ℕ => x.2))
  exact tupleIdx_primrec.comp a (Primrec.list_append.comp
    (mixedHeadList_primrec.comp
      (Primrec.pair p (Primrec.pair (Primrec.nat_div.comp xx a) (Primrec.nat_div.comp yy a))))
    (mixedHeadList_primrec.comp
      (Primrec.pair p (Primrec.pair (Primrec.nat_mod.comp xx a) (Primrec.nat_mod.comp yy a)))))

/-- **The coordinate pairs of the mixed tests are primitive recursive.** -/
theorem mixedPairs_primrec : Primrec₂ mixedPairs := by
  have hr : Primrec fun x : ℕ × ℕ => List.range (x.1 * x.1) :=
    Primrec.list_range.comp (Primrec.nat_mul.comp Primrec.fst Primrec.fst)
  have inner : Primrec₂ fun (q : (ℕ × ℕ) × ℕ) (y : ℕ) =>
      ((mixedHeadIdx q.1.1 q.1.2 q.2 y, 0), (mixedHeadIdx q.1.1 q.1.2 y q.2, 0)) := by
    have a := Primrec.fst.comp (Primrec.fst.comp (Primrec.fst : Primrec fun z : ((ℕ × ℕ) × ℕ) × ℕ => z.1))
    have p := Primrec.snd.comp (Primrec.fst.comp (Primrec.fst : Primrec fun z : ((ℕ × ℕ) × ℕ) × ℕ => z.1))
    have xx := Primrec.snd.comp (Primrec.fst : Primrec fun z : ((ℕ × ℕ) × ℕ) × ℕ => z.1)
    have yy := (Primrec.snd : Primrec fun z : ((ℕ × ℕ) × ℕ) × ℕ => z.2)
    exact (Primrec.pair
      (Primrec.pair (mixedHeadIdx_primrec.comp (Primrec.pair a (Primrec.pair p (Primrec.pair xx yy))))
        (Primrec.const 0))
      (Primrec.pair (mixedHeadIdx_primrec.comp (Primrec.pair a (Primrec.pair p (Primrec.pair yy xx))))
        (Primrec.const 0)))
  exact Primrec.list_flatMap hr (Primrec.list_map (hr.comp Primrec.fst) inner).to₂

/-- The coordinate pairs at the digit count of the period `N` (`mixedPrefix N + 1` digits) are primitive
recursive in `a` and `N`. -/
theorem mixedPairs_period_primrec :
    Primrec₂ fun a N : ℕ => mixedPairs a (SymPlGH.Decision.Arithmetic.mixedPrefix N) :=
  mixedPairs_primrec.comp Primrec.fst (SymPlGH.Decision.Arithmetic.mixedPrefix_primrec.comp Primrec.snd)

end SymPlGH.Decision.Compile.Bal
