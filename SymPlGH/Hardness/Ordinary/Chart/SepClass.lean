module

public import SymPlGH.Hardness.Ordinary.Chart.SepNetwork
public import SymPlGH.Hardness.Ordinary.Chart.TestGadget

@[expose] public section

attribute [local simp] Function.swap

/-!
# The word gadget on classes

See Section 35. The physical word gadget
carries the edge `H`, its conjugate `H^{∘(D-1)}`, the rungs `H^{∘2}` and
`H^{∘(2D-2)}` made even by loops, the even family `T^{∘(a+1)}` of an even
actual binary `T` on the middle edge `β–μ`, and the families
`T^{∘(k+1)} ∘ H`, `T^{∘(k+1)} ∘ H^{∘(D-1)}` at the two ends of the last wire;
loops at the two terminals make it even (`loopedWord_mem_lib`). Every inner
vertex has as many `H` as `H̄` incidences, so the phases cancel and its class
matrix is a nonzero multiple of `classWord S A M`, the same sum on classes
with the core `S`, `A = Y^{∘(k+1)}`, `M = Y^{∘(a+1)}` and `Y` the class matrix
of `T` (`loopedWord_image`).
-/

noncomputable section

namespace SymPlGH.Hardness.Ordinary.Chart

open SymPlGH.Assembly SymPlGH.FiniteType PlanarCounting.Statement SymPlGH.GHStatement SymPlGH
open SymPlGH.Hardness.Ordinary
open scoped BigOperators Matrix ComplexConjugate

/-- The summand of the word sum on classes: the core `S` on the edges, its conjugate on the
conjugate edges, `S^2` and `conj S^2` on the rungs, `M` on the middle edge
and `A ∘ S`, `A ∘ conj S` at the ends of the last wire. -/
def classTerm {n : Type} (S A M : Matrix n n ℂ) (c c' b lc m lb la : n) : ℂ :=
  S c b * (A c la * S c la) * S la b ^ 2 * star (S la lb) *
    S lb b ^ 2 * star (S lb m) ^ 2 * M m b * S lb lc * star (S lc m) ^ 2 *
      (A lc c' * star (S lc c')) * star (S c' b)

/-- The word sum on classes (the sum of `classTerm` over the five inner classes). -/
def classWord {n : Type} [Fintype n] (S A M : Matrix n n ℂ) (c c' : n) : ℂ :=
  ∑ b, ∑ lc, ∑ m, ∑ lb, ∑ la, classTerm S A M c c' b lc m lb la

variable {q : ℕ} {P : Presentation q} {L : OrdLift P}

variable (P L) in
/-- The conjugate edge `H^{∘(D-1)}`. -/
def conjEdge : Matrix (Fin q) (Fin q) P.field.K := Matrix.of fun x y => edge P x y ^ (L.period - 1)

variable (P L) in
/-- The rung `H^{∘2}` with `D - 1` loops at both ends. -/
def rung : Matrix (Fin q) (Fin q) P.field.K :=
  Matrix.of fun x y => edge P x x ^ (L.period - 1) * edge P x y ^ (1 + 1) * edge P y y ^ (L.period - 1)

variable (P L) in
/-- The conjugate rung `H^{∘(2D-2)}` with one loop at both ends. -/
def conjRung : Matrix (Fin q) (Fin q) P.field.K :=
  Matrix.of fun x y => edge P x x ^ 1 * edge P x y ^ (2 * L.period - 3 + 1) * edge P y y ^ 1

variable (P L) in
/-- The physical word gadget with families `T^{∘(k+1)}` and `T^{∘(a+1)}`. -/
def physWord (T : Matrix (Fin q) (Fin q) P.field.K) (k a : ℕ) : Matrix (Fin q) (Fin q) P.field.K :=
  Matrix.of (wordValue (edge P) (powEdge P T k 0) (rung P L) (conjEdge P L) (conjRung P L)
    (Matrix.of fun x y => T x y ^ (a + 1)) (powEdge P T k (L.period - 2)))

variable (P L) in
/-- The word gadget with `D - 1` loops at the first and one at the second terminal. -/
def loopedWord (T : Matrix (Fin q) (Fin q) P.field.K) (k a : ℕ) : Matrix (Fin q) (Fin q) P.field.K :=
  Matrix.of fun x y => edge P x x ^ (L.period - 1) * physWord P L T k a x y * edge P y y ^ 1

/-! ### Membership in the library -/

/-- The conjugate edge lies in the library of type `(p - 1, p - 1)`. -/
theorem conjEdge_mem : conjEdge P L ∈ Lib P L (L.period - 1) (L.period - 1) := by
  have h := lib_pow (lib_edge P L) (L.period - 2)
  have e : L.period - 2 + 1 = L.period - 1 := by have := L.two_le_period; omega
  rw [e, one_mul] at h
  exact h

/-- The rung lies in the even library. -/
theorem rung_mem : rung P L ∈ Lib P L 0 0 := by
  have h := lib_loops (lib_pow (lib_edge P L) 1) (L.period - 1) (L.period - 1)
  refine lib_congr ?_ ?_ h <;>
  · have := L.two_le_period
    rw [show 1 * (1 + 1) + 2 * (L.period - 1) = L.period * 2 by omega, Nat.mul_mod_right,
      Nat.zero_mod]

/-- The conjugate rung lies in the even library. -/
theorem conjRung_mem : conjRung P L ∈ Lib P L 0 0 := by
  have h := lib_loops (lib_pow (lib_edge P L) (2 * L.period - 3)) 1 1
  refine lib_congr ?_ ?_ h <;>
  · have := L.two_le_period
    rw [show 1 * (2 * L.period - 3 + 1) + 2 * 1 = L.period * 2 by omega, Nat.mul_mod_right,
      Nat.zero_mod]

/-- The physical word gadget on an even library binary is actual. -/
theorem physWord_actual {T : Matrix (Fin q) (Fin q) P.field.K} (hT : T ∈ Lib P L 0 0) (k a : ℕ) :
    Actual P (physWord P L T k a) := by
  have hA : ∀ M ∈ {M : Matrix (Fin q) (Fin q) P.field.K | Actual P M},
      PlanarBinaryGraphValue ({edge P} : Set (Matrix (Fin q) (Fin q) P.field.K)) M :=
    fun M hM => hM
  refine PlanarBinaryGraphValue.of_actualLabels hA (wordValue_planar _ _ _ _ _ _ _ ?_ ?_ ?_ ?_ ?_ ?_
    ?_ ?_)
  · exact (lib_edge P L).1
  · exact (lib_transpose (lib_edge P L)).1
  · exact (powEdge_mem hT k 0).1
  · exact rung_mem.1
  · exact conjEdge_mem.1
  · exact conjRung_mem.1
  · exact (lib_pow hT a).1
  · exact (powEdge_mem hT k (L.period - 2)).1

/-- The looped word gadget on a library binary is actual. -/
theorem loopedWord_actual {T : Matrix (Fin q) (Fin q) P.field.K} (hT : T ∈ Lib P L 0 0)
    (k a : ℕ) : Actual P (loopedWord P L T k a) :=
  (physWord_actual hT k a).endpoint_loops (edge P) rfl (L.period - 1) 1

/-! ### Entries -/

/-- The `(p - 1)`-st power of a row phase is its inverse. -/
theorem phase_pow_pred (x : Fin q) : L.rowPhase x ^ (L.period - 1) = (L.rowPhase x)⁻¹ := by
  have h : L.rowPhase x ^ (L.period - 1) * L.rowPhase x = 1 := by
    rw [← pow_succ, Nat.sub_add_cancel L.period_pos, phase_pow_period]
  exact eq_inv_of_mul_eq_one_left h

/-- The `(p - 1)`-st power of a core entry is its conjugate. -/
theorem core_pow_pred (c d : Fin L.order) : L.core c d ^ (L.period - 1) = star (L.core c d) :=
  (star_eq_pow_pred_of_torsion L.period_pos (OrdinaryLift.core_torsion' (M := edge P) L c d)).symm

/-- The interaction entry is the scale times the row phases times the core entry. -/
theorem table_image (x y : Fin q) :
    P.field.complexEmbedding (P.interaction.table x y) =
      L.scale * L.rowPhase x * L.rowPhase y * L.core (L.rowClass x) (L.rowClass y) :=
  edge_entry P L x y

/-- The conjugate edge entry is the conjugate reading of the interaction. -/
theorem conjEdge_image (x y : Fin q) :
    P.field.complexEmbedding (conjEdge P L x y) = L.scale ^ (L.period - 1) *
      L.rowPhase x ^ (L.period - 1) * L.rowPhase y ^ (L.period - 1) *
        star (L.core (L.rowClass x) (L.rowClass y)) := by
  simp only [conjEdge, Matrix.of_apply, map_pow, table_image (L := L), mul_pow, core_pow_pred]

/-- With unit diagonal, the rung entry is a fixed power of the scale times the squared core entry. -/
theorem rung_image (hdiag : ∀ a, L.core a a = 1) (x y : Fin q) :
    P.field.complexEmbedding (rung P L x y) = L.scale ^ (L.period - 1) * L.scale ^ 2 *
      L.scale ^ (L.period - 1) * L.core (L.rowClass x) (L.rowClass y) ^ 2 := by
  have hx := L.rowPhase_ne_zero x
  have hy := L.rowPhase_ne_zero y
  simp only [rung, Matrix.of_apply, map_mul, map_pow, table_image (L := L), hdiag, mul_pow,
    phase_pow_pred]
  field_simp
  ring

/-- With unit diagonal, the conjugate rung entry is a fixed power of the scale times the squared
    conjugate core entry. -/
theorem conjRung_image (hdiag : ∀ a, L.core a a = 1) (x y : Fin q) :
    P.field.complexEmbedding (conjRung P L x y) = L.scale * (L.scale ^ (L.period - 1)) ^ 2 *
      L.scale * star (L.core (L.rowClass x) (L.rowClass y)) ^ 2 := by
  have hx := L.rowPhase_ne_zero x
  have hy := L.rowPhase_ne_zero y
  have e : 2 * L.period - 3 + 1 = (L.period - 1) * 2 := by have := L.two_le_period; omega
  simp only [conjRung, Matrix.of_apply, map_mul, map_pow, table_image (L := L), hdiag, e,
    pow_mul, mul_pow, phase_pow_pred, core_pow_pred]
  field_simp

/-- Under the complex embedding, the power edge entry at `x, y` is the class image to the power `k
    + 1` times the interaction reading `scale · phase x · phase y · core`. -/
theorem powEdge_image {T : Matrix (Fin q) (Fin q) P.field.K} {Y : Matrix (Fin L.order) (Fin L.order) ℂ}
    (hY : ∀ x y, P.field.complexEmbedding (T x y) = Y (L.rowClass x) (L.rowClass y)) (k : ℕ)
    (x y : Fin q) :
    P.field.complexEmbedding (powEdge P T k 0 x y) = Y (L.rowClass x) (L.rowClass y) ^ (k + 1) *
      (L.scale * L.rowPhase x * L.rowPhase y * L.core (L.rowClass x) (L.rowClass y)) := by
  simp only [powEdge, Matrix.of_apply, map_mul, map_pow, hY, table_image (L := L), zero_add, pow_one]

/-- Under the complex embedding, the conjugate power edge entry at `x, y` is the class image to the
    power `k + 1` times the conjugate reading `scale ^ (p - 1) · phase x ^ (p - 1) · phase y ^ (p -
    1) · conj core`. -/
theorem powEdge_conj_image {T : Matrix (Fin q) (Fin q) P.field.K}
    {Y : Matrix (Fin L.order) (Fin L.order) ℂ}
    (hY : ∀ x y, P.field.complexEmbedding (T x y) = Y (L.rowClass x) (L.rowClass y)) (k : ℕ)
    (x y : Fin q) :
    P.field.complexEmbedding (powEdge P T k (L.period - 2) x y) =
      Y (L.rowClass x) (L.rowClass y) ^ (k + 1) * (L.scale ^ (L.period - 1) *
        L.rowPhase x ^ (L.period - 1) * L.rowPhase y ^ (L.period - 1) *
          star (L.core (L.rowClass x) (L.rowClass y))) := by
  have e : L.period - 2 + 1 = L.period - 1 := by have := L.two_le_period; omega
  simp only [powEdge, Matrix.of_apply, map_mul, map_pow, hY, table_image (L := L), e, mul_pow,
    core_pow_pred]

/-! ### The class formula -/

/-- A fivefold sum over physical colours of a function of classes is `r ^ 5` times the sum over
    classes. -/
theorem sum_class5 (F : Fin L.order → Fin L.order → Fin L.order → Fin L.order → Fin L.order → ℂ) :
    ∑ b : Fin q, ∑ lc : Fin q, ∑ m : Fin q, ∑ lb : Fin q, ∑ la : Fin q,
      F (L.rowClass b) (L.rowClass lc) (L.rowClass m) (L.rowClass lb) (L.rowClass la) =
    (L.rowSize : ℂ) ^ 5 * ∑ b, ∑ lc, ∑ m, ∑ lb, ∑ la, F b lc m lb la := by
  have hs : ∀ g : Fin L.order → ℂ, ∑ x : Fin q, g (L.rowClass x) = (L.rowSize : ℂ) * ∑ a, g a :=
    fun g => by rw [L.toPeriodicLift.sum_rowClass g, nsmul_eq_mul]
  set t := (L.rowSize : ℂ)
  calc _ = ∑ b : Fin q, ∑ lc : Fin q, ∑ m : Fin q, ∑ lb : Fin q,
        t * ∑ la, F (L.rowClass b) (L.rowClass lc) (L.rowClass m) (L.rowClass lb) la :=
        Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun lc _ =>
          Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun lb _ => hs _
    _ = ∑ b : Fin q, ∑ lc : Fin q, ∑ m : Fin q,
        t * (t * ∑ lb, ∑ la, F (L.rowClass b) (L.rowClass lc) (L.rowClass m) lb la) :=
        Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun lc _ =>
          Finset.sum_congr rfl fun m _ => by
            rw [← Finset.mul_sum, hs (fun z => ∑ la, F _ _ _ z la)]
    _ = ∑ b : Fin q, ∑ lc : Fin q,
        t * (t * (t * ∑ m, ∑ lb, ∑ la, F (L.rowClass b) (L.rowClass lc) m lb la)) :=
        Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun lc _ => by
            rw [← Finset.mul_sum, ← Finset.mul_sum, hs (fun z => ∑ lb, ∑ la, F _ _ z lb la)]
    _ = ∑ b : Fin q,
        t * (t * (t * (t * ∑ lc, ∑ m, ∑ lb, ∑ la, F (L.rowClass b) lc m lb la))) :=
        Finset.sum_congr rfl fun b _ => by
            rw [← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum,
              hs (fun z => ∑ m, ∑ lb, ∑ la, F _ z m lb la)]
    _ = _ := by
        rw [← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum,
          hs (fun z => ∑ lc, ∑ m, ∑ lb, ∑ la, F z lc m lb la)]
        ring

/-- **The word gadget on classes**: the looped physical word gadget has
entries `κ · classWord S (Y^{∘(k+1)}) (Y^{∘(a+1)})` on classes. -/
theorem loopedWord_image (hdiag : ∀ a, L.core a a = 1) {T : Matrix (Fin q) (Fin q) P.field.K}
    {Y : Matrix (Fin L.order) (Fin L.order) ℂ}
    (hY : ∀ x y, P.field.complexEmbedding (T x y) = Y (L.rowClass x) (L.rowClass y)) :
    ∃ κ : ℂ, κ ≠ 0 ∧ ∀ (k a : ℕ) (x y : Fin q),
      P.field.complexEmbedding (loopedWord P L T k a x y) =
        κ * classWord L.core (Matrix.of fun c d => Y c d ^ (k + 1))
          (Matrix.of fun c d => Y c d ^ (a + 1)) (L.rowClass x) (L.rowClass y) := by
  have hs : L.scale ≠ 0 := L.scale_ne_zero
  have hu : L.scale ^ (L.period - 1) ≠ 0 := pow_ne_zero _ hs
  have ht : (L.rowSize : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr L.rowSize_pos.ne'
  have hp : ∀ v : Fin q, L.rowPhase v * L.rowPhase v ^ (L.period - 1) = 1 := fun v => by
    rw [← pow_succ', Nat.sub_add_cancel L.period_pos, phase_pow_period]
  refine ⟨(L.rowSize : ℂ) ^ 5 * (L.scale ^ (L.period - 1) * L.scale ^ 12 *
    (L.scale ^ (L.period - 1)) ^ 11), by simp [ht, hs, hu], ?_⟩
  intro k a x y
  set κ1 := L.scale ^ (L.period - 1) * L.scale ^ 12 * (L.scale ^ (L.period - 1)) ^ 11
  suffices key : P.field.complexEmbedding (loopedWord P L T k a x y) =
      (L.rowSize : ℂ) ^ 5 * ∑ b, ∑ lc, ∑ m, ∑ lb, ∑ la, κ1 * classTerm L.core
        (Matrix.of fun c d => Y c d ^ (k + 1)) (Matrix.of fun c d => Y c d ^ (a + 1))
        (L.rowClass x) (L.rowClass y) b lc m lb la by
    rw [key, classWord]
    simp only [Finset.mul_sum, mul_assoc]
  rw [← sum_class5 (fun b lc m lb la => κ1 * classTerm L.core
    (Matrix.of fun c d => Y c d ^ (k + 1)) (Matrix.of fun c d => Y c d ^ (a + 1))
    (L.rowClass x) (L.rowClass y) b lc m lb la)]
  simp only [loopedWord, physWord, wordValue, Matrix.of_apply, map_mul, map_pow, map_sum,
    Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun lc _ =>
    Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun lb _ =>
      Finset.sum_congr rfl fun la _ => ?_
  simp only [table_image (L := L), hdiag, powEdge_image hY, powEdge_conj_image hY,
    rung_image hdiag, conjRung_image hdiag, conjEdge_image, hY, classTerm, Matrix.of_apply]
  calc _ = κ1 * classTerm L.core (Matrix.of fun c d => Y c d ^ (k + 1)) (Matrix.of fun c d => Y c d ^ (a + 1))
        (L.rowClass x) (L.rowClass y) (L.rowClass b) (L.rowClass lc) (L.rowClass m)
        (L.rowClass lb) (L.rowClass la) *
      ((L.rowPhase x * L.rowPhase x ^ (L.period - 1)) ^ 2 *
        (L.rowPhase y * L.rowPhase y ^ (L.period - 1)) ^ 2 *
        (L.rowPhase b * L.rowPhase b ^ (L.period - 1)) *
        (L.rowPhase lc * L.rowPhase lc ^ (L.period - 1)) *
        (L.rowPhase lb * L.rowPhase lb ^ (L.period - 1)) *
        (L.rowPhase la * L.rowPhase la ^ (L.period - 1))) := by
        simp only [classTerm, Matrix.of_apply]
        ring
    _ = _ := by
        rw [hp, hp, hp, hp, hp, hp]
        simp only [classTerm, Matrix.of_apply]
        ring

end SymPlGH.Hardness.Ordinary.Chart
