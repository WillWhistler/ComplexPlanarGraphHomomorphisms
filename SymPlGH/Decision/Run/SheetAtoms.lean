module

public import SymPlGH.Decision.Run.SheetLift
public import SymPlGH.Decision.Run.Quant

/-!
# The shape equations as atoms

Lemmas 45.3 and 17.29: the equations `Sem` of a shape on
the table of a code are a conjunction of atoms (`atoms`) in the complex
unknowns of the layout followed by the variables of the code, shifted past
the unknowns. `holds_atoms`: the atoms hold exactly when the entries of the
code have nonvanishing denominators and the unknowns solve `Sem`.
-/

@[expose] public section

namespace SymPlGH.Decision.Run.Sheet

open SymPlGH.Decision.RealTest SymPlGH.Structure
open NumC (one good_one val_one npow good_npow val_npow ofInt good_ofInt val_ofInt)
open scoped ComplexConjugate

/-! ### Building blocks -/

/-- `p ≠ 0`, as one atom on `|p|²`. -/
def nzAtom (p : CP) : Atom := (CP.reMulConj p p, neC)

/-- The nonzero atom holds exactly when the polynomial does not vanish. -/
theorem holds_nzAtom (y : ℕ → ℝ) (p : CP) : Atom.Holds y (nzAtom p) ↔ p.eval y ≠ 0 := by
  rw [nzAtom, holds_neC, CP.eval_reMulConj, Complex.mul_conj, Complex.ofReal_re, ne_eq,
    Complex.normSq_eq_zero]

/-- The imaginary unit. -/
def iC : CP := ([], MPoly.const 1)

/-- The polynomial `iC` evaluates to the imaginary unit. -/
@[simp] theorem eval_iC (y : ℕ → ℝ) : iC.eval y = Complex.I := by
  apply Complex.ext <;> simp [iC, CP.eval]

/-- A product of fractions. -/
def prodN (l : List NumC) : NumC := l.foldl NumC.mul one

/-- The product code of defined codes is defined and has the product of the values. -/
theorem prodN_spec (y : ℕ → ℝ) (l : List NumC) (h : ∀ a ∈ l, NumC.Good y a) :
    NumC.Good y (prodN l) ∧ NumC.val y (prodN l) = (l.map (NumC.val y)).prod := by
  have key : ∀ (l : List NumC) (acc : NumC), NumC.Good y acc → (∀ a ∈ l, NumC.Good y a) →
      NumC.Good y (l.foldl NumC.mul acc) ∧
        NumC.val y (l.foldl NumC.mul acc) = NumC.val y acc * (l.map (NumC.val y)).prod := by
    intro l
    induction l with
    | nil => intro acc g _; simp [g]
    | cons a l ih =>
      intro acc g h
      rw [List.foldl_cons]
      obtain ⟨g', v'⟩ := ih (NumC.mul acc a) (NumC.good_mul y g (h a (by simp)))
        fun b hb => h b (by simp [hb])
      refine ⟨g', ?_⟩
      rw [v', NumC.val_mul, List.map_cons, List.prod_cons, mul_assoc]
  obtain ⟨g, v⟩ := key l one (good_one y) h
  exact ⟨g, by rw [prodN, v, val_one, one_mul]⟩

/-- The product of `f` over `List.range n` is the product over `Finset.range n`. -/
theorem list_prod_range {M : Type*} [CommMonoid M] (f : ℕ → M) :
    ∀ n : ℕ, ((List.range n).map f).prod = ∏ i ∈ Finset.range n, f i
  | 0 => by simp
  | n + 1 => by
    rw [List.range_succ, List.map_append, List.prod_append, list_prod_range f n,
      Finset.prod_range_succ]
    simp

/-- The product code over a range is defined and has the product of the values. -/
theorem prodN_range (y : ℕ → ℝ) (n : ℕ) (f : ℕ → NumC) (h : ∀ i < n, NumC.Good y (f i)) :
    NumC.Good y (prodN ((List.range n).map f)) ∧
      NumC.val y (prodN ((List.range n).map f)) = ∏ i ∈ Finset.range n, NumC.val y (f i) := by
  obtain ⟨g, v⟩ := prodN_spec y _ (by
    intro a ha
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 ha
    exact h i (List.mem_range.1 hi))
  refine ⟨g, ?_⟩
  rw [v, List.map_map]
  exact list_prod_range _ _

/-- The sum code over a range is defined and has the sum of the values. -/
theorem sumN_range' (y : ℕ → ℝ) (n : ℕ) (f : ℕ → NumC) (h : ∀ i < n, NumC.Good y (f i)) :
    NumC.Good y (M1.sumN ((List.range n).map f)) ∧
      NumC.val y (M1.sumN ((List.range n).map f)) = ∑ i ∈ Finset.range n, NumC.val y (f i) := by
  obtain ⟨g, v⟩ := M1.sumN_spec y _ (by
    intro a ha
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 ha
    exact h i (List.mem_range.1 hi))
  refine ⟨g, ?_⟩
  rw [v, List.map_map]
  exact M1.list_sum_range _ _

/-- The unknown `j`. -/
abbrev vN (j : ℕ) : NumC := NumC.var j

/-- The parameter factor. -/
def wfN (e v w : ℕ) : NumC :=
  prodN ((List.range e).map fun j => if bit v j = bit w j then one else vN (iK j))

/-- The sign character. -/
def sgnN (e : ℕ) (β : ℕ → ℕ) (w : ℕ) : NumC :=
  prodN ((List.range e).map fun j =>
    if bit w j then NumC.sub one (NumC.mul (ofInt 2) (vN (β j))) else one)

/-- The moment of a label pair. -/
def momN (n : ℕ) (cl wl : ℕ → ℕ) (iθ : ℕ → ℕ) (a w d : ℕ) : NumC :=
  M1.sumN ((List.range n).map fun x => if cl x = a ∧ wl x = w then npow (vN (iθ x)) d else M1.zeroN)

section Values

variable (y : ℕ → ℝ)

/-- The word factor code is defined and has the word factor at the unknowns. -/
theorem wfN_spec (e v w : ℕ) : NumC.Good y (wfN e v w) ∧
    NumC.val y (wfN e v w) = wfC e (fun j => CP.unknown y (iK j)) v w := by
  obtain ⟨g, h⟩ := prodN_range y e (fun j => if bit v j = bit w j then one else vN (iK j))
    (fun j _ => by
    split_ifs
    · exact good_one y
    · exact NumC.good_var y _)
  refine ⟨g, ?_⟩
  rw [wfN, h, wfC]
  refine Finset.prod_congr rfl fun j _ => ?_
  split_ifs <;> simp

/-- The sign code is defined and has the sign factor at the unknowns. -/
theorem sgnN_spec (e : ℕ) (β : ℕ → ℕ) (w : ℕ) : NumC.Good y (sgnN e β w) ∧
    NumC.val y (sgnN e β w) = sgnC e (fun j => CP.unknown y (β j)) w := by
  have g2 : ∀ j, NumC.Good y (NumC.mul (ofInt 2) (vN (β j))) := fun j =>
    NumC.good_mul y (good_ofInt y 2) (NumC.good_var y _)
  obtain ⟨g, h⟩ := prodN_range y e (fun j =>
    if bit w j then NumC.sub one (NumC.mul (ofInt 2) (vN (β j))) else one) (fun j _ => by
    split_ifs
    · exact NumC.good_sub y (good_one y) (g2 j)
    · exact good_one y)
  refine ⟨g, ?_⟩
  rw [sgnN, h, sgnC]
  refine Finset.prod_congr rfl fun j _ => ?_
  split_ifs
  · rw [NumC.val_sub y (good_one y) (g2 j)]; simp
  · simp

/-- The moment code is defined and has the moment at the unknowns. -/
theorem momN_spec (n : ℕ) (cl wl : ℕ → ℕ) (iθ : ℕ → ℕ) (a w d : ℕ) :
    NumC.Good y (momN n cl wl iθ a w d) ∧
      NumC.val y (momN n cl wl iθ a w d) = momC n cl wl (fun x => CP.unknown y (iθ x)) a w d := by
  obtain ⟨g, h⟩ := sumN_range' y n
    (fun x => if cl x = a ∧ wl x = w then npow (vN (iθ x)) d else M1.zeroN) (fun x _ => by
    split_ifs
    · exact good_npow y (NumC.good_var y _) d
    · exact M1.good_zeroN y)
  refine ⟨g, ?_⟩
  rw [momN, h, momC]
  refine Finset.sum_congr rfl fun x _ => ?_
  split_ifs <;> simp

end Values

/-! ### Families of atoms -/

/-- All atoms of a list hold. -/
def HoldsAll (y : ℕ → ℝ) (as : List Atom) : Prop := ∀ a ∈ as, Atom.Holds y a

/-- A conjunction of atoms over an append holds exactly when both parts hold. -/
theorem holdsAll_append (y : ℕ → ℝ) (as bs : List Atom) :
    HoldsAll y (as ++ bs) ↔ HoldsAll y as ∧ HoldsAll y bs := by
  simp only [HoldsAll, List.mem_append]
  exact ⟨fun h => ⟨fun a ha => h a (Or.inl ha), fun a ha => h a (Or.inr ha)⟩,
    fun h a ha => ha.elim (h.1 a) (h.2 a)⟩

/-- A conjunction over a flat map over a range holds exactly when each part holds. -/
theorem holdsAll_flatMap (y : ℕ → ℝ) (n : ℕ) (f : ℕ → List Atom) :
    HoldsAll y ((List.range n).flatMap f) ↔ ∀ i < n, HoldsAll y (f i) := by
  simp only [HoldsAll, List.mem_flatMap, List.mem_range]
  exact ⟨fun h i hi a ha => h a ⟨i, hi, ha⟩, fun h a ⟨i, hi, ha⟩ => h i hi a ha⟩

/-- The equality atoms of two defined codes hold exactly when their values are equal. -/
theorem holdsAll_eq (y : ℕ → ℝ) {a b : NumC} (ha : NumC.Good y a) (hb : NumC.Good y b) :
    HoldsAll y (eqAtoms a b) ↔ NumC.val y a = NumC.val y b := holds_eqAtoms y ha hb

/-- The nonzero atoms of a list hold exactly when no polynomial vanishes. -/
theorem holdsAll_nz (y : ℕ → ℝ) (ps : List CP) :
    HoldsAll y (ps.map nzAtom) ↔ ∀ p ∈ ps, p.eval y ≠ 0 := by
  simp only [HoldsAll, List.mem_map]
  exact ⟨fun h p hp => (holds_nzAtom y p).1 (h _ ⟨p, hp, rfl⟩),
    fun h a ⟨p, hp, e⟩ => e ▸ (holds_nzAtom y p).2 (h p hp)⟩

variable (c : SheetCode) (N : ℕ) (g : Shape)

/-- The number of real variables of the unknowns. -/
def shiftK : ℕ := 2 * size c.rows c.cols N g

/-- The entry of the code, after the unknowns. -/
def entS (x y : ℕ) : NumC := NumC.shift (shiftK c N g) (c.entry x y)

/-- The atoms saying that the entries of the sheet are good. -/
def goodA : List Atom :=
  (List.range c.rows).flatMap fun x => ((List.range c.cols).map fun y => (entS c N g x y).2).map nzAtom

/-- The atom saying that the scale variable is nonzero. -/
def scaleA : List Atom := [CP.var 0].map nzAtom

/-- The atoms of the axis variables. -/
def axisA : List Atom :=
  (List.range g.e).flatMap fun j => [CP.var (iK j), CP.sub (CP.var (iK j)) (CP.int 1),
    CP.add (CP.var (iK j)) (CP.int 1), CP.sub (CP.var (iK j)) iC,
    CP.add (CP.var (iK j)) iC].map nzAtom

/-- The power equations. -/
def powA : List Atom :=
  ((List.range c.rows).flatMap fun x => eqAtoms (npow (vN (iT x)) N) one) ++
    ((List.range c.cols).flatMap fun y => eqAtoms (npow (vN (iT' y)) N) one) ++
    ((List.range g.m).flatMap fun a => (List.range g.m).flatMap fun b =>
      eqAtoms (npow (vN (iH a b)) N) one)

/-- The bit equations. -/
def bitA : List Atom :=
  ((List.range N).flatMap fun d => (List.range g.e).flatMap fun j =>
      eqAtoms (NumC.mul (vN (iB d j)) (vN (iB d j))) (vN (iB d j))) ++
    ((List.range N).flatMap fun d => (List.range g.e).flatMap fun j =>
      eqAtoms (NumC.mul (vN (iB' d j)) (vN (iB' d j))) (vN (iB' d j)))

/-- The Hadamard equations. -/
def hadA : List Atom :=
  (List.range g.m).flatMap fun a => (List.range g.m).flatMap fun a' =>
    eqAtoms (M1.sumN ((List.range g.m).map fun b => NumC.mul (vN (iH a b)) (NumC.conj (vN (iH a' b)))))
      (if a = a' then ofInt g.m else M1.zeroN)

/-- The entry equations. -/
def entA : List Atom :=
  (List.range c.rows).flatMap fun x => (List.range c.cols).flatMap fun y =>
    eqAtoms (entS c N g x y) (NumC.mul (NumC.mul (NumC.mul (NumC.mul (vN 0) (vN (iT x)))
      (vN (iT' y))) (vN (iH (g.lc x) (g.rc y)))) (wfN g.e (g.lw x) (g.rw y)))

/-- The moment equations. -/
def momA : List Atom :=
  ((List.range N).flatMap fun d => (List.range g.m).flatMap fun a =>
      (List.range (2 ^ g.e)).flatMap fun w =>
        eqAtoms (momN c.rows g.lc g.lw iT a w d)
          (NumC.mul (momN c.rows g.lc g.lw iT a 0 d) (sgnN g.e (iB d) w))) ++
    ((List.range N).flatMap fun d => (List.range g.m).flatMap fun b =>
      (List.range (2 ^ g.e)).flatMap fun w =>
        eqAtoms (momN c.cols g.rc g.rw iT' b w d)
          (NumC.mul (momN c.cols g.rc g.rw iT' b 0 d) (sgnN g.e (iB' d) w)))

/-- The ordinary equations, present only for ordinary sheets. -/
def ordA : List Atom :=
  if c.ordinary then
    ((List.range c.cols).flatMap fun y => eqAtoms (vN (iT' y)) (vN (iT y))) ++
      ((List.range g.m).flatMap fun a => (List.range g.m).flatMap fun b =>
        eqAtoms (vN (iH a b)) (vN (iH b a)))
  else []

/-- **The atoms of a shape on a code.** -/
def atoms : List Atom :=
  goodA c N g ++ scaleA ++ axisA g ++ powA c N g ++ bitA N g ++ hadA g ++ entA c N g ++
    momA c N g ++ ordA c g

/-! ### Semantics -/

variable {c N g}

/-- Every variable code is defined. -/
theorem good_vN (y : ℕ → ℝ) (j : ℕ) : NumC.Good y (vN j) := NumC.good_var y j

/-- The variable code `j` has the value of the complex unknown `j`. -/
theorem val_vN (y : ℕ → ℝ) (j : ℕ) : NumC.val y (vN j) = CP.unknown y j := NumC.val_var y j

/-- Every power of a variable code is defined. -/
theorem good_npowV (y : ℕ → ℝ) (j d : ℕ) : NumC.Good y (npow (vN j) d) := good_npow y (good_vN y j) d

/-- **The atoms hold exactly at the solutions.** -/
theorem holds_atoms (L L' : List ℝ) (hL' : L'.length = shiftK c N g) :
    HoldsAll (prepend L' (envOf L)) (atoms c N g) ↔
      (∀ x < c.rows, ∀ y < c.cols, NumC.Good (envOf L) (c.entry x y)) ∧
        Sem (fun x y => NumC.val (envOf L) (c.entry x y)) c.rows c.cols N c.ordinary g
          (CP.unknown (prepend L' (envOf L))) := by
  set Y := prepend L' (envOf L)
  have vE : ∀ x y, NumC.val Y (entS c N g x y) = NumC.val (envOf L) (c.entry x y) := fun x y => by
    rw [entS, ← hL']; exact NumC.val_shift L' _ _
  have gE : ∀ x y, NumC.Good Y (entS c N g x y) ↔ NumC.Good (envOf L) (c.entry x y) := fun x y => by
    rw [entS, ← hL']; exact NumC.good_shift L' _ _
  have gV := good_vN Y
  have vV := val_vN Y
  have gP := good_npowV Y
  have fGood : HoldsAll Y (goodA c N g) ↔
      ∀ x < c.rows, ∀ y < c.cols, NumC.Good (envOf L) (c.entry x y) := by
    rw [goodA, holdsAll_flatMap]
    refine forall₂_congr fun x _ => ?_
    rw [holdsAll_nz]
    simp only [List.mem_map, List.mem_range, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
    exact forall₂_congr fun y _ => gE x y
  have fScale : HoldsAll Y scaleA ↔ CP.unknown Y 0 ≠ 0 := by
    rw [scaleA, holdsAll_nz]; simp
  have fAxis : HoldsAll Y (axisA g) ↔ ∀ j < g.e, CP.unknown Y (iK j) ≠ 0 ∧
      CP.unknown Y (iK j) ≠ 1 ∧ CP.unknown Y (iK j) ≠ -1 ∧ CP.unknown Y (iK j) ≠ Complex.I ∧
      CP.unknown Y (iK j) ≠ -Complex.I := by
    rw [axisA, holdsAll_flatMap]
    refine forall₂_congr fun j _ => ?_
    rw [holdsAll_nz]
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
      CP.eval_var, CP.eval_sub, CP.eval_add, CP.eval_int, eval_iC, Int.cast_one, ne_eq,
      sub_eq_zero, add_eq_zero_iff_eq_neg]
  have fPow : HoldsAll Y (powA c N g) ↔ (∀ x < c.rows, CP.unknown Y (iT x) ^ N = 1) ∧
      (∀ y < c.cols, CP.unknown Y (iT' y) ^ N = 1) ∧
      ∀ a < g.m, ∀ b < g.m, CP.unknown Y (iH a b) ^ N = 1 := by
    rw [powA, holdsAll_append, holdsAll_append, and_assoc]
    refine and_congr ?_ (and_congr ?_ ?_)
    · rw [holdsAll_flatMap]
      refine forall₂_congr fun x _ => ?_
      rw [holdsAll_eq Y (gP _ _) (good_one Y), val_npow, val_one, vV]
    · rw [holdsAll_flatMap]
      refine forall₂_congr fun y _ => ?_
      rw [holdsAll_eq Y (gP _ _) (good_one Y), val_npow, val_one, vV]
    · rw [holdsAll_flatMap]
      refine forall₂_congr fun a _ => ?_
      rw [holdsAll_flatMap]
      refine forall₂_congr fun b _ => ?_
      rw [holdsAll_eq Y (gP _ _) (good_one Y), val_npow, val_one, vV]
  have fBit : HoldsAll Y (bitA N g) ↔
      (∀ d < N, ∀ j < g.e, CP.unknown Y (iB d j) * CP.unknown Y (iB d j) = CP.unknown Y (iB d j)) ∧
      ∀ d < N, ∀ j < g.e, CP.unknown Y (iB' d j) * CP.unknown Y (iB' d j) =
        CP.unknown Y (iB' d j) := by
    rw [bitA, holdsAll_append]
    refine and_congr ?_ ?_
    all_goals
      rw [holdsAll_flatMap]
      refine forall₂_congr fun d _ => ?_
      rw [holdsAll_flatMap]
      refine forall₂_congr fun j _ => ?_
      rw [holdsAll_eq Y (NumC.good_mul Y (gV _) (gV _)) (gV _), NumC.val_mul, vV]
  have fHad : HoldsAll Y (hadA g) ↔ ∀ a < g.m, ∀ a' < g.m,
      ∑ b ∈ Finset.range g.m, CP.unknown Y (iH a b) * conj (CP.unknown Y (iH a' b)) =
        if a = a' then (g.m : ℂ) else 0 := by
    rw [hadA, holdsAll_flatMap]
    refine forall₂_congr fun a _ => ?_
    rw [holdsAll_flatMap]
    refine forall₂_congr fun a' _ => ?_
    obtain ⟨g1, v1⟩ := sumN_range' Y g.m (fun b => NumC.mul (vN (iH a b)) (NumC.conj (vN (iH a' b))))
      (fun b _ => NumC.good_mul Y (gV _) (NumC.good_conj Y (gV _)))
    have g2 : NumC.Good Y (if a = a' then ofInt g.m else M1.zeroN) := by
      split_ifs
      · exact good_ofInt Y _
      · exact M1.good_zeroN Y
    rw [holdsAll_eq Y g1 g2, v1]
    simp only [NumC.val_mul, NumC.val_conj, vV]
    split_ifs <;> simp
  have fEnt : (∀ x < c.rows, ∀ y < c.cols, NumC.Good (envOf L) (c.entry x y)) →
      (HoldsAll Y (entA c N g) ↔ ∀ x < c.rows, ∀ y < c.cols,
        NumC.val (envOf L) (c.entry x y) = CP.unknown Y 0 * CP.unknown Y (iT x) *
          CP.unknown Y (iT' y) * CP.unknown Y (iH (g.lc x) (g.rc y)) *
          wfC g.e (fun j => CP.unknown Y (iK j)) (g.lw x) (g.rw y)) := by
    intro hg
    rw [entA, holdsAll_flatMap]
    refine forall₂_congr fun x hx => ?_
    rw [holdsAll_flatMap]
    refine forall₂_congr fun y hy => ?_
    obtain ⟨gw, vw⟩ := wfN_spec Y g.e (g.lw x) (g.rw y)
    rw [holdsAll_eq Y ((gE x y).2 (hg x hx y hy)) (NumC.good_mul Y (NumC.good_mul Y
      (NumC.good_mul Y (NumC.good_mul Y (gV _) (gV _)) (gV _)) (gV _)) gw), vE]
    simp only [NumC.val_mul, vV, vw]
  have fMom : HoldsAll Y (momA c N g) ↔
      (∀ d < N, ∀ a < g.m, ∀ w < 2 ^ g.e,
        momC c.rows g.lc g.lw (fun x => CP.unknown Y (iT x)) a w d =
          momC c.rows g.lc g.lw (fun x => CP.unknown Y (iT x)) a 0 d *
            sgnC g.e (fun j => CP.unknown Y (iB d j)) w) ∧
      ∀ d < N, ∀ b < g.m, ∀ w < 2 ^ g.e,
        momC c.cols g.rc g.rw (fun y => CP.unknown Y (iT' y)) b w d =
          momC c.cols g.rc g.rw (fun y => CP.unknown Y (iT' y)) b 0 d *
            sgnC g.e (fun j => CP.unknown Y (iB' d j)) w := by
    rw [momA, holdsAll_append]
    refine and_congr ?_ ?_
    all_goals
      rw [holdsAll_flatMap]
      refine forall₂_congr fun d _ => ?_
      rw [holdsAll_flatMap]
      refine forall₂_congr fun a _ => ?_
      rw [holdsAll_flatMap]
      refine forall₂_congr fun w _ => ?_
      rw [holdsAll_eq Y (momN_spec Y _ _ _ _ _ _ _).1 (NumC.good_mul Y (momN_spec Y _ _ _ _ _ _ _).1
        (sgnN_spec Y _ _ _).1), NumC.val_mul, (momN_spec Y _ _ _ _ _ _ _).2,
        (momN_spec Y _ _ _ _ _ _ _).2, (sgnN_spec Y _ _ _).2]
  have fOrd : HoldsAll Y (ordA c g) ↔ (c.ordinary = true →
      (∀ y < c.cols, CP.unknown Y (iT' y) = CP.unknown Y (iT y)) ∧
        ∀ a < g.m, ∀ b < g.m, CP.unknown Y (iH a b) = CP.unknown Y (iH b a)) := by
    rw [ordA]
    cases c.ordinary
    · simp [HoldsAll]
    · simp only [ite_true, forall_const]
      rw [holdsAll_append]
      refine and_congr ?_ ?_
      · rw [holdsAll_flatMap]
        refine forall₂_congr fun y _ => ?_
        rw [holdsAll_eq Y (gV _) (gV _), vV, vV]
      · rw [holdsAll_flatMap]
        refine forall₂_congr fun a _ => ?_
        rw [holdsAll_flatMap]
        refine forall₂_congr fun b _ => ?_
        rw [holdsAll_eq Y (gV _) (gV _), vV, vV]
  have split : HoldsAll Y (atoms c N g) ↔ HoldsAll Y (goodA c N g) ∧ HoldsAll Y scaleA ∧
      HoldsAll Y (axisA g) ∧ HoldsAll Y (powA c N g) ∧ HoldsAll Y (bitA N g) ∧
      HoldsAll Y (hadA g) ∧ HoldsAll Y (entA c N g) ∧ HoldsAll Y (momA c N g) ∧
      HoldsAll Y (ordA c g) := by
    simp only [atoms, holdsAll_append, and_assoc]
  rw [split, fGood]
  refine and_congr_right fun hg => ?_
  rw [fScale, fAxis, fPow, fBit, fHad, fEnt hg, fMom, fOrd]
  constructor
  · rintro ⟨h1, h2, ⟨h3, h4, h5⟩, ⟨h6, h7⟩, h8, h9, ⟨h10, h11⟩, h12⟩
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩
  · intro hs
    exact ⟨hs.scale, hs.axis, ⟨hs.left, hs.right, hs.core⟩, ⟨hs.bitL, hs.bitR⟩, hs.had, hs.entry,
      ⟨hs.momL, hs.momR⟩, hs.ord⟩

end SymPlGH.Decision.Run.Sheet
