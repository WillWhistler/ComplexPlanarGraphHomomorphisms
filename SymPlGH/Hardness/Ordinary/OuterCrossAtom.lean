module

public import SymPlGH.Hardness.Ordinary.OuterCrossedTest
public import SymPlGH.Problem.GluedLinked
public import SymPlGH.Problem.GluedTally

/-!
# The right crossing atom of width two

On the labels of a kit (`LabelKit`), at a level with `H` Hadamard and
symmetric, `X` of width `a`, `E = D(X)` of width `e`:

* `loopN`: further loops of one label at one port, with value, linkage and
  tallies;
* `crossCore`: the four-cycle `H, H̄, H, H̄` with spokes of the indicator of
  `E`; its value is the projected square (`crossCore_value`);
* `crossAtom`: the core glued at three junctions to the base/outer squares
  (`gluedGadget` of `liftCore`), with `7` loops of the average of `X` and `12`
  of the average of `E`. It is plane with ports `o₀ b₀ o₁ b₁ o₂ b₂ o₃ b₃`
  (outer strand first); every vertex and every port has undirected tally zero
  (`crossAtom_tallied`), it is linked (`crossAtom_linked`), and its value is
  exactly the crossing table of the outer strands times the block factor of
  the base strands (`crossAtom_value`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Hardness.Ordinary.Outer

open SymPlGH.Cable SymPlGH.Drawn SymPlGH.TwoSorted SymPlGH.Core
open scoped BigOperators ComplexConjugate Classical

variable {b : ℕ}

/-- A gadget with `t` further loops of one label at one port. -/
def loopN {n : ℕ} (g : Gadget b n) (j : Fin n) (k : Fin b) : ℕ → Gadget b n
  | 0 => g
  | t + 1 => loop (loopN g j k t) j k

/-- Adding `t` loops of label `k` at port `j` multiplies the gadget value by `M_k(x_j, x_j) ^ t`. -/
theorem loopN_value {C K : Type} [Fintype C] [Field K] (M : Fin b → Matrix C C K) {n : ℕ} (g : Gadget b n)
    (j : Fin n) (k : Fin b) (t : ℕ) (x : Fin n → C) :
    (loopN g j k t).value M x = g.value M x * M k (x j) (x j) ^ t := by
  induction t with
  | zero => simp [loopN]
  | succ t ih => rw [loopN, loop_value, ih, pow_succ, mul_assoc]

/-- Adding loops to a linked gadget gives a linked gadget. -/
theorem loopN_linked {n : ℕ} (g : Gadget b (n + 1)) (j : Fin (n + 1)) (k : Fin b) (t : ℕ) (h : Linked g) :
    Linked (loopN g j k t) := by
  induction t with
  | zero => exact h
  | succ t ih => exact loop_linked _ _ _ ih

/-- Adding loops of a charge-zero label to a gadget with zero tally keeps zero tally. -/
theorem loopN_tallied (charge : Fin b → ℤ) {n : ℕ} (g : Gadget b n) (j : Fin n) (k : Fin b) (t : ℕ)
    (hk : charge k = 0) (h : Tallied g charge (fun _ => 0)) : Tallied (loopN g j k t) charge (fun _ => 0) := by
  induction t with
  | zero => exact h
  | succ t ih =>
    refine (loop_tallied charge _ j k ih).congr charge ?_
    funext p
    simp [hk]

variable {ι : Type} [Fintype ι] [DecidableEq ι] {H : Matrix ι ι ℂ} (hH : H.IsHadamard) (X : Setoid ι)
variable {nT : ℕ}

/-- The core of the crossing: the four-cycle `H, H̄, H, H̄` with spokes of the
indicator of `E`. -/
def crossCore (k : LabelKit b nT) : Gadget b 4 :=
  squareGadget k.hp k.hm k.hp k.hm ![k.indE, k.indE, k.indE, k.indE]

/-- The right crossing atom. -/
def crossAtom (k : LabelKit b nT) : Gadget b 8 :=
  loopN (loopN (gluedGadget (liftCore (crossCore k)) k.hp k.hp k.hm k.hm k.indX k.indX k.indE k.indE)
    1 k.avX 7) 0 k.avE 12

/-- A fourfold sum over `d, c, b', a'` equals the same sum taken in the order `a', c, b', d`. -/
theorem sum_four_perm {α : Type} [Fintype α] (F : α → α → α → α → ℂ) :
    (∑ d, ∑ c, ∑ b', ∑ a', F a' b' c d) = ∑ a', ∑ c, ∑ b', ∑ d, F a' b' c d := by
  calc (∑ d, ∑ c, ∑ b', ∑ a', F a' b' c d) = ∑ d, ∑ c, ∑ a', ∑ b', F a' b' c d := by
        refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun c _ => Finset.sum_comm
    _ = ∑ d, ∑ a', ∑ c, ∑ b', F a' b' c d := Finset.sum_congr rfl fun d _ => Finset.sum_comm
    _ = ∑ a', ∑ d, ∑ c, ∑ b', F a' b' c d := Finset.sum_comm
    _ = ∑ a', ∑ c, ∑ d, ∑ b', F a' b' c d := Finset.sum_congr rfl fun a' _ => Finset.sum_comm
    _ = ∑ a', ∑ c, ∑ b', ∑ d, F a' b' c d := by
        refine Finset.sum_congr rfl fun a' _ => Finset.sum_congr rfl fun c _ => Finset.sum_comm

/-- Under the embedding, the crossing core reads as the projected square of `H` along the column
    dual of `X`. -/
theorem crossCore_value {K : Type} [Field K] (ce : K →+* ℂ) (hsym : ∀ i j, H i j = H j i)
    (Ts : Fin nT → Matrix ι ι ℝ) (M : Fin b → Matrix ι ι K) (k : LabelKit b nT)
    (reads : k.Reads ce H X (hadamardColumnDual H hH X) Ts M) (x : Fin 4 → ι) :
    ce ((crossCore k).value M x) = projectedSquare H (hadamardColumnDual H hH X) (x 0) (x 1) (x 2) (x 3) := by
  unfold crossCore projectedSquare
  rw [squareGadget_value]
  simp only [map_sum, map_mul, reads.hp, reads.hm, reads.indE, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
  simp only [Finset.sum_mul]
  rw [sum_four_perm]
  refine Finset.sum_congr rfl fun c₀ _ => Finset.sum_congr rfl fun c₂ _ =>
    Finset.sum_congr rfl fun c₁ _ => Finset.sum_congr rfl fun c₃ _ => ?_
  rw [hsym c₁ c₂]
  split_ifs <;> simp_all
  all_goals ring

/-- The glued gadget of the kit labels reads, after the complex embedding, as the glued binary of
    `H`, `X` and its dual. -/
theorem glued_reads {K : Type} [Field K] (ce : K →+* ℂ) (hsym : ∀ i j, H i j = H j i)
    (Ts : Fin nT → Matrix ι ι ℝ) (M : Fin b → Matrix ι ι K) (k : LabelKit b nT)
    (reads : k.Reads ce H X (hadamardColumnDual H hH X) Ts M) (g : Gadget b 6)
    (Q : ι → ι → ι → ι → ι → ι → ℂ)
    (hg : ∀ y : Fin 6 → ι, ce (g.value M y) = Q (y 0) (y 1) (y 2) (y 3) (y 4) (y 5)) (x : Fin 8 → ι) :
    ce ((gluedGadget g k.hp k.hp k.hm k.hm k.indX k.indX k.indE k.indE).value M x) =
      gluedB H X (hadamardColumnDual H hH X) Q ![x 0, x 2, x 4, x 6] ![x 1, x 3, x 5, x 7] := by
  rw [gluedGadget_value_map M ce H X (hadamardColumnDual H hH X) 1 1 reads.hp
    (fun u v => by rw [reads.hp, hsym]) (fun u v => by rw [reads.hm, hsym]) reads.hm
    (fun u v => by rw [reads.indX]) (fun u v => by rw [reads.indX]; simp only [X.comm'])
    (fun u v => by rw [reads.indE]) (fun u v => by rw [reads.indE]; simp only [(hadamardColumnDual H hH X).comm'])
    g Q hg x]
  ring


/-- The diagonal of the class-average label of `X` reads as `a⁻¹`, where `a` is the width of `X`. -/
theorem diag_avX {K : Type} [Field K] (ce : K →+* ℂ) (a : ℕ) (wX : ClassAverageWidth X a)
    (Ts : Fin nT → Matrix ι ι ℝ) (M : Fin b → Matrix ι ι K) (k : LabelKit b nT)
    (reads : k.Reads ce H X (hadamardColumnDual H hH X) Ts M) (u : ι) :
    ce (M k.avX u u) = (a : ℂ)⁻¹ := by
  rw [reads.avX, classAverage_complex X a wX, ite_eq_left (X.refl u)]

/-- The diagonal of the class-average label of the dual reads as `e⁻¹`, where `e` is its width. -/
theorem diag_avE {K : Type} [Field K] (ce : K →+* ℂ) (e : ℕ)
    (wE : ClassAverageWidth (hadamardColumnDual H hH X) e)
    (Ts : Fin nT → Matrix ι ι ℝ) (M : Fin b → Matrix ι ι K) (k : LabelKit b nT)
    (reads : k.Reads ce H X (hadamardColumnDual H hH X) Ts M) (u : ι) :
    ce (M k.avE u u) = (e : ℂ)⁻¹ := by
  rw [reads.avE, classAverage_complex _ e wE, ite_eq_left ((hadamardColumnDual H hH X).refl u)]

/-- **The value of the crossing atom**: exactly the crossing table of the
outer strands times the block factor of the base strands. -/
theorem crossAtom_value {K : Type} [Field K] (ce : K →+* ℂ) (hsym : ∀ i j, H i j = H j i)
    (a e : ℕ) (wX : ClassAverageWidth X a)
    (wE : ClassAverageWidth (hadamardColumnDual H hH X) e) (sat : a * e = Fintype.card ι)
    (incl : X ≤ hadamardColumnDual H hH X)
    (Ts : Fin nT → Matrix ι ι ℝ) (M : Fin b → Matrix ι ι K) (k : LabelKit b nT)
    (reads : k.Reads ce H X (hadamardColumnDual H hH X) Ts M) (y : Fin 8 → ι) :
    ce ((crossAtom k).value M y) =
      if X.r (y 1) (y 3) ∧ X.r (y 3) (y 5) ∧ X.r (y 5) (y 7) ∧
        (hadamardColumnDual H hH X).r (y 0) (y 4) ∧ (hadamardColumnDual H hH X).r (y 2) (y 6) then 1 else 0 := by
  unfold crossAtom
  rw [loopN_value, loopN_value, map_mul, map_mul, map_pow, map_pow,
    diag_avX hH X ce a wX Ts M k reads, diag_avE hH X ce e wE Ts M k reads,
    glued_reads hH X ce hsym Ts M k reads (liftCore (crossCore k))
      (fun k₀ _ k₁ k₂ _ k₃ => projectedSquare H (hadamardColumnDual H hH X) k₀ k₁ k₂ k₃)
      (fun z => by rw [liftCore_value, crossCore_value hH X ce hsym Ts M k reads]; rfl) y]
  have h := crossOO_normalised_glued hH X a e wX wE sat incl ![y 0, y 2, y 4, y 6] ![y 1, y 3, y 5, y 7]
  have hg : gluedB H X (hadamardColumnDual H hH X)
      (fun k₀ _ k₁ k₂ _ k₃ => projectedSquare H (hadamardColumnDual H hH X) k₀ k₁ k₂ k₃)
      ![y 0, y 2, y 4, y 6] ![y 1, y 3, y 5, y 7] =
      glued H X (hadamardColumnDual H hH X) (projectedSquare H (hadamardColumnDual H hH X))
        ![y 0, y 2, y 4, y 6] ![y 1, y 3, y 5, y 7] := rfl
  rw [hg, show ∀ u v w : ℂ, u * v * w = v * w * u from fun u v w => by ring, h]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.head_cons, Matrix.tail_cons]
  by_cases h1 : X.r (y 1) (y 3) <;> by_cases h2 : X.r (y 3) (y 5) <;> by_cases h3 : X.r (y 5) (y 7) <;>
    by_cases h4 : (hadamardColumnDual H hH X).r (y 0) (y 4) <;>
    by_cases h5 : (hadamardColumnDual H hH X).r (y 2) (y 6) <;> simp [h1, h2, h3, h4, h5]

/-- With charged kit labels, the crossing core has zero tally. -/
theorem crossCore_tallied (charge : Fin b → ℤ) (k : LabelKit b nT) (chg : k.Charged charge) :
    Tallied (crossCore k) charge (fun _ => 0) := by
  unfold crossCore
  refine (squareGadget_tallied charge _ _ _ _ _ (by simp [chg.hp, chg.hm, chg.indE])
    (by simp [chg.hp, chg.hm, chg.indE]) (by simp [chg.hp, chg.hm, chg.indE])
    (by simp [chg.hp, chg.hm, chg.indE])).congr charge ?_
  funext p
  fin_cases p <;> simp [chg.indE]

/-- With charged kit labels, the glued gadget of a gadget with zero tally has zero tally. -/
theorem glued_tallied (charge : Fin b → ℤ) (k : LabelKit b nT) (chg : k.Charged charge) (g : Gadget b 4)
    (h : Tallied g charge (fun _ => 0)) :
    Tallied (gluedGadget (liftCore g) k.hp k.hp k.hm k.hm k.indX k.indX k.indE k.indE) charge (fun _ => 0) :=
  gluedGadget_tallied charge _ _ _ _ _ _ _ _ _ chg.hp chg.hp chg.hm chg.hm chg.indX chg.indX chg.indE chg.indE
    (liftCore_tallied charge g h)

/-- The crossing atom of a kit is linked. -/
theorem crossAtom_linked (k : LabelKit b nT) : Linked (crossAtom k) :=
  loopN_linked _ _ _ _ (loopN_linked _ _ _ _ (gluedGadget_linked_of_linkedOn _ _ _ _ _ _ _ _ _
    (liftCore_linkedOn _ (squareGadget_linked _ _ _ _ _))))

/-- With charged kit labels, the crossing atom has zero tally at every vertex. -/
theorem crossAtom_tallied (k : LabelKit b nT) (charge : Fin b → ℤ) (chg : k.Charged charge) :
    Tallied (crossAtom k) charge (fun _ => 0) :=
  loopN_tallied charge _ _ _ _ chg.avE (loopN_tallied charge _ _ _ _ chg.avX
    (glued_tallied charge k chg _ (crossCore_tallied charge k chg)))

end SymPlGH.Hardness.Ordinary.Outer
