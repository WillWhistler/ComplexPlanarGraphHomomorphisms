module

public import SymPlGH.Evaluation.Odd.Record.PaletteRanges
public import SymPlGH.Evaluation.Odd.Fine.ScaledBank
public import SymPlGH.Problem.CurrentDoubledProbe
public import SymPlGH.Core.MixedProbeCableUnitary
public import SymPlGH.Problem.NativeFine.NativeFineMatrixHost
public import SymPlGH.Even.Direct.BentCupChart

@[expose] public section

attribute [local simp] Function.swap

/-!
# Genuine mates, idempotents, cups and ranges in the palette bank (Lemma 15.16, Step 1)

Lemma 15.16 (the cable `R : D ⊗ C → C ⊗ D` of `c` and of its genuine mate). Here `R_(p_t)` is the
right multiplication by `p_t` on `C`, and a supported actual map is the restriction of an
actual map to the ranges of actual orthogonal projections at its two ends (Section 15).

* `reverseDualProbeChart_orderedProductChart`: the reversed dual of an ordered product of charts is the ordered product
  of the reversed duals in the opposite order; `reverseDualProbeChart_reverseDualProbeChart`: reversing twice is the
  identity (the bent chart of a cup is the ordered product of the chart and its reversed dual,
  `bentCupInclusion_eq_orderedProductChart`);
* `currentCodeMapBank_of_scaled_idem`: **a nonzero idempotent member up to a complex scale is a member**: the scale of
  an idempotent table is read off at a nonzero entry, as the ratio of two values of the coefficient field;
* `currentCodeMapBank_fieldSmul`, `exists_field_of_smul_mem`, `mem_of_smul_mem_field`: multiples by the coefficient
  field stay in the bank; **the scale between two members at the same charts is a value of the field**; a scaled member
  whose scale is a value of the field is a member;
* `currentCodeMapBank_oppositeProbe`, `scaledMem_oppositeProbe`: **the genuine mate of a passage of a one-site real
  probe through a word of any length is a member** at the reversed dual word, with the negated reversed currents and the
  reversed dual chart (the dual turn of the passage, `currentCodeMapBank_dualTranspose`);
* `currentCodeMapBank_dualWire`, `currentCodeMapBank_dualCup`: the identity of the reversed dual word, and **the cup
  `Σ eₐ ⊗ eₐ` on the reversed dual word followed by the word**, are members when the identity of the word is;
* `scaledMem_rangeIn`, `scaledMem_rangeOut`: the restrictions of a scaled member to the ranges of member projections.
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.TwoSorted.MarkedRectangularOperator

open SymPlGH SymPlGH.CopyPartition
open scoped Matrix Kronecker

variable {l r : ℕ}

/-- **The reversed dual of an ordered product of charts** is the ordered product of the reversed duals in the opposite
order. -/
theorem reverseDualProbeChart_orderedProductChart {n m : ℕ} {X Y : Type}
    (A' : Matrix (Fin n → Fin l ⊕ Fin r) X ℂ) (B' : Matrix (Fin m → Fin l ⊕ Fin r) Y ℂ) :
    (reverseDualProbeChart (orderedProductChart A' B')).submatrix
        (fun pins => pins ∘ Fin.cast (Nat.add_comm n m)) (Equiv.prodComm Y X) =
      orderedProductChart (reverseDualProbeChart B') (reverseDualProbeChart A') := by
  ext pins ⟨y, x⟩
  have h1 : (fun i : Fin n => ((pins ∘ Fin.cast (Nat.add_comm n m)) ∘ Fin.rev) (Fin.castAdd m i)) =
      fun i => pins (Fin.natAdd m (Fin.rev i)) := by
    funext i
    simp only [Function.comp_apply]
    congr 1
    ext
    simp only [Fin.val_cast, Fin.val_rev, Fin.val_castAdd, Fin.val_natAdd]
    omega
  have h2 : (fun j : Fin m => ((pins ∘ Fin.cast (Nat.add_comm n m)) ∘ Fin.rev) (Fin.natAdd n j)) =
      fun j => pins (Fin.castAdd n (Fin.rev j)) := by
    funext j
    simp only [Function.comp_apply]
    congr 1
    ext
    simp only [Fin.val_cast, Fin.val_rev, Fin.val_castAdd, Fin.val_natAdd]
    omega
  simp only [Matrix.submatrix_apply, Equiv.prodComm_apply, Prod.swap_prod_mk, reverseDualProbeChart,
    orderedProductChart, Matrix.of_apply, Fin.appendEquiv_symm_apply, id, Matrix.kroneckerMap_apply]
  rw [h1, h2, star_mul', mul_comm]
  rfl

/-- **Reversing the dual of a chart twice gives the chart back.** -/
theorem reverseDualProbeChart_reverseDualProbeChart {n : ℕ} {X : Type} (H : Matrix (Fin n → Fin l ⊕ Fin r) X ℂ) :
    reverseDualProbeChart (reverseDualProbeChart H) = H := by
  ext pins a
  have k : (pins ∘ Fin.rev) ∘ Fin.rev = pins := by funext i; simp
  simp only [reverseDualProbeChart, Matrix.of_apply, star_star, k]

end SymPlGH.TwoSorted.MarkedRectangularOperator

namespace SymPlGH.TwoSorted.ResiduePalette

open SymPlGH.TwoSorted.MarkedRectangularOperator SymPlGH SymPlGH.CopyPartition
open scoped Matrix Kronecker

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {a b c : ℕ} {I J : Type} [Fintype I] [Fintype J]
  {u : Fin a → Bool} {v : Fin b → Bool} {p : Fin a → R.PortCurrent} {q : Fin b → R.PortCurrent}
  {A : Matrix (Fin a → Fin l ⊕ Fin r) I ℂ} {B : Matrix (Fin b → Fin l ⊕ Fin r) J ℂ}

/-- **A nonzero idempotent member up to a complex scale is a member**: the table is the scale times an idempotent, so
the scale is the ratio of an entry of the square of the table to the same entry of the table, both values of the
coefficient field. -/
theorem currentCodeMapBank_of_scaled_idem [DecidableEq I] (iso : Aᴴ * A = 1) {E : Matrix I I ℂ}
    (h : E ∈ R.ScaledMem u u p p A A) (idem : E * E = E) (ne : E ≠ 0) :
    E ∈ R.currentCodeMapBank u u p p A A := by
  obtain ⟨c, hc, G, s, hs, table⟩ := h
  set e := P.field.complexEmbedding
  set X := A * E * Aᴴ with hX
  have hXX : X * X = X := by
    rw [hX]
    calc A * E * Aᴴ * (A * E * Aᴴ) = A * E * (Aᴴ * A) * E * Aᴴ := by simp only [Matrix.mul_assoc]
      _ = A * E * Aᴴ := by rw [iso, Matrix.mul_one, Matrix.mul_assoc A E E, idem]
  have hT : G.table.map e = (e s * c) • X := by
    rw [table, Matrix.mul_smul, Matrix.smul_mul, smul_smul, hX]
  have hX0 : X ≠ 0 := by
    intro h0
    apply ne
    have : Aᴴ * X * A = E := by
      rw [hX]
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Aᴴ A, iso]
      simp only [Matrix.one_mul, Matrix.mul_one]
    rw [← this, h0, Matrix.mul_zero, Matrix.zero_mul]
  obtain ⟨i, j, hij⟩ : ∃ i j, X i j ≠ 0 := by
    by_contra hall
    apply hX0
    ext i j
    by_contra hne
    exact hall ⟨i, j, hne⟩
  have hsc : e s * c ≠ 0 := mul_ne_zero ((map_ne_zero e).mpr hs) hc
  have hTij : (G.table.map e) i j ≠ 0 := by
    rw [hT, Matrix.smul_apply, smul_eq_mul]; exact mul_ne_zero hsc hij
  -- the square of the table is the scale times the table
  have hsq : G.table.map e * G.table.map e = (e s * c) • G.table.map e := by
    rw [hT, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hXX, smul_smul]
  set N : P.field.K := ∑ k, G.table i k * G.table k j
  have hN : e N = (G.table.map e * G.table.map e) i j := by
    simp only [N, map_sum, map_mul, Matrix.mul_apply, Matrix.map_apply]
  have htij : G.table i j ≠ 0 := by
    intro h0
    apply hTij
    rw [Matrix.map_apply, h0, map_zero]
  have hscale : e (N / G.table i j) = e s * c := by
    rw [map_div₀, hN, hsq, Matrix.smul_apply, smul_eq_mul]
    have : e (G.table i j) = (G.table.map e) i j := rfl
    rw [this]
    field_simp
  refine ⟨G, N / G.table i j, ?_, ?_⟩
  · intro h0
    rw [h0, map_zero] at hscale
    exact hsc hscale.symm
  · rw [hscale]
    exact hT

/-! ### Scales in the coefficient field -/

/-- **Multiples of a member by nonzero values of the coefficient field are members.** -/
theorem currentCodeMapBank_fieldSmul {M : Matrix J I ℂ} (h : M ∈ R.currentCodeMapBank u v p q A B)
    {t : P.field.K} (ht : t ≠ 0) : P.field.complexEmbedding t • M ∈ R.currentCodeMapBank u v p q A B := by
  obtain ⟨G, s, hs, table⟩ := h
  refine ⟨G, s * t⁻¹, mul_ne_zero hs (inv_ne_zero ht), ?_⟩
  rw [table, map_mul, map_inv₀, Matrix.mul_smul, Matrix.smul_mul, smul_smul, mul_assoc,
    inv_mul_cancel₀ ((map_ne_zero _).mpr ht), mul_one]

/-- **The scale between two members at the same charts is a value of the coefficient field**: if `M` and `c • M` are
members and `B M Aᴴ ≠ 0`, then `c` is a ratio of entries of the two tables and of the two field scales. -/
theorem exists_field_of_smul_mem {M : Matrix J I ℂ} (h : M ∈ R.currentCodeMapBank u v p q A B) {c : ℂ}
    (hc : c • M ∈ R.currentCodeMapBank u v p q A B) (live : B * M * Aᴴ ≠ 0) :
    ∃ t : P.field.K, P.field.complexEmbedding t = c := by
  obtain ⟨G, s, hs, table⟩ := h
  obtain ⟨G', s', hs', table'⟩ := hc
  set e := P.field.complexEmbedding
  obtain ⟨i, j, hij⟩ : ∃ i j, (B * M * Aᴴ) i j ≠ 0 := by
    by_contra hall
    apply live
    ext i j
    by_contra hne
    exact hall ⟨i, j, hne⟩
  have h1 := congrFun (congrFun table i) j
  have h2 := congrFun (congrFun table' i) j
  rw [Matrix.mul_smul, Matrix.smul_mul] at h2
  simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul] at h1 h2
  have es : e s ≠ 0 := (map_ne_zero e).mpr hs
  have es' : e s' ≠ 0 := (map_ne_zero e).mpr hs'
  have hG : G.table i j ≠ 0 := by
    intro h0
    rw [h0, map_zero] at h1
    exact mul_ne_zero es hij h1.symm
  refine ⟨G'.table i j * s / (s' * G.table i j), ?_⟩
  rw [map_div₀, map_mul, map_mul, h1, h2]
  field_simp

/-- **A scaled member whose scale is a value of the coefficient field is a member.** -/
theorem mem_of_smul_mem_field {M : Matrix J I ℂ} {c : ℂ} (hc : c ≠ 0)
    (h : c • M ∈ R.currentCodeMapBank u v p q A B) {t : P.field.K} (ht : P.field.complexEmbedding t = c) :
    M ∈ R.currentCodeMapBank u v p q A B := by
  have t0 : t ≠ 0 := by
    rintro rfl
    rw [map_zero] at ht
    exact hc ht.symm
  have k := currentCodeMapBank_fieldSmul h (inv_ne_zero t0)
  rwa [map_inv₀, ht, smul_smul, inv_mul_cancel₀ hc, one_smul] at k

/-! ### Genuine mates -/

private theorem append_rev_cast {α : Type*} {m n : ℕ} (xs : Fin m → α) (ys : Fin n → α) (h : n + m = m + n) :
    (Fin.append xs ys ∘ Fin.rev) ∘ Fin.cast h = Fin.append (ys ∘ Fin.rev) (xs ∘ Fin.rev) := by
  funext j
  simp only [Function.comp_apply, Fin.append_rev, Fin.cast_cast, Fin.cast_eq_self]

private theorem neg_append_rev_cast {m n : ℕ} (xs : Fin m → R.PortCurrent) (ys : Fin n → R.PortCurrent)
    (h : n + m = m + n) :
    (fun i => -(Fin.append xs ys) i.rev) ∘ Fin.cast h =
      Fin.append (fun i => -ys i.rev) (fun i => -xs i.rev) := by
  funext j
  simp only [Function.comp_apply, Fin.append_rev, Fin.cast_cast, Fin.cast_eq_self]
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j
  · simp only [Fin.append_left, Function.comp_apply]
  · simp only [Fin.append_right, Function.comp_apply]

private theorem rev_one {α : Type*} (x : Fin 1 → α) : x ∘ Fin.rev = x := by
  funext i
  fin_cases i
  rfl

private theorem neg_rev_zero : (fun i : Fin 1 => -(0 : Fin 1 → R.PortCurrent) i.rev) = 0 := by
  funext i
  simp only [Pi.zero_apply, neg_zero]

/-- **The genuine mate of a passage of a one-site real probe through a word of any length is a member** at the
reversed dual word, with the negated reversed currents and the reversed dual chart: the dual turn of the passage
(`currentCodeMapBank_dualTranspose`) with its cuts regrouped. -/
theorem currentCodeMapBank_oppositeProbe {n : ℕ} {X Y : Type} [Fintype X] [Fintype Y] {pr : Fin 1 → Bool}
    {x : Fin n → Bool} {xCur : Fin n → R.PortCurrent} {Jp : Matrix (Fin 1 → Fin l ⊕ Fin r) Y ℂ}
    {H : Matrix (Fin n → Fin l ⊕ Fin r) X ℂ} (probeReal : Jp.map star = Jp) {M : Matrix (X × Y) (Y × X) ℂ}
    (actual : M ∈ R.currentCodeMapBank (Fin.append pr x) (Fin.append x pr) (Fin.append 0 xCur)
      (Fin.append xCur 0) (orderedProductChart Jp H) (orderedProductChart H Jp)) :
    oppositeProbePassage M ∈ R.currentCodeMapBank (Fin.append pr (x ∘ Fin.rev)) (Fin.append (x ∘ Fin.rev) pr)
      (Fin.append 0 (fun i => -xCur i.rev)) (Fin.append (fun i => -xCur i.rev) 0)
      (orderedProductChart Jp (reverseDualProbeChart H)) (orderedProductChart (reverseDualProbeChart H) Jp) := by
  have dual := R.currentCodeMapBank_dualTranspose actual
  have hJ : reverseDualProbeChart Jp = Jp := by
    ext pins y
    have e := congrFun (congrFun probeReal (pins ∘ Fin.rev)) y
    simp only [reverseDualProbeChart, Matrix.of_apply, Matrix.map_apply] at e ⊢
    rw [e, rev_one]
  refine R.currentCodeMapBank_recastCuts dual (Nat.add_comm 1 n) (Nat.add_comm n 1) ?_ ?_ ?_ ?_
    (Equiv.prodComm Y X) (Equiv.prodComm X Y) ?_ ?_
  · rw [append_rev_cast, rev_one]
  · rw [append_rev_cast, rev_one]
  · rw [neg_append_rev_cast, neg_rev_zero]
  · rw [neg_append_rev_cast, neg_rev_zero]
  · rw [reverseDualProbeChart_orderedProductChart, hJ]
  · rw [reverseDualProbeChart_orderedProductChart, hJ]

/-- **The genuine mate of a scaled member** is a scaled member at the reversed dual word. -/
theorem scaledMem_oppositeProbe {n : ℕ} {X Y : Type} [Fintype X] [Fintype Y] {pr : Fin 1 → Bool}
    {x : Fin n → Bool} {xCur : Fin n → R.PortCurrent} {Jp : Matrix (Fin 1 → Fin l ⊕ Fin r) Y ℂ}
    {H : Matrix (Fin n → Fin l ⊕ Fin r) X ℂ} (probeReal : Jp.map star = Jp) {M : Matrix (X × Y) (Y × X) ℂ}
    (actual : M ∈ R.ScaledMem (Fin.append pr x) (Fin.append x pr) (Fin.append 0 xCur)
      (Fin.append xCur 0) (orderedProductChart Jp H) (orderedProductChart H Jp)) :
    oppositeProbePassage M ∈ R.ScaledMem (Fin.append pr (x ∘ Fin.rev)) (Fin.append (x ∘ Fin.rev) pr)
      (Fin.append 0 (fun i => -xCur i.rev)) (Fin.append (fun i => -xCur i.rev) 0)
      (orderedProductChart Jp (reverseDualProbeChart H)) (orderedProductChart (reverseDualProbeChart H) Jp) := by
  obtain ⟨e, he, h⟩ := actual
  refine ⟨e, he, ?_⟩
  have k := currentCodeMapBank_oppositeProbe probeReal h
  have s : oppositeProbePassage (e • M) = e • oppositeProbePassage M := by
    ext ⟨a, b⟩ ⟨c', d'⟩
    rfl
  rwa [s] at k

/-! ### Dual words -/

/-- **The identity of the reversed dual word is a member** when the identity of the word is. -/
theorem currentCodeMapBank_dualWire {n : ℕ} {X : Type} [Fintype X] [DecidableEq X] {x : Fin n → Bool}
    {xCur : Fin n → R.PortCurrent} {H : Matrix (Fin n → Fin l ⊕ Fin r) X ℂ}
    (wire : (1 : Matrix X X ℂ) ∈ R.currentCodeMapBank x x xCur xCur H H) :
    (1 : Matrix X X ℂ) ∈ R.currentCodeMapBank (x ∘ Fin.rev) (x ∘ Fin.rev) (fun i => -xCur i.rev)
      (fun i => -xCur i.rev) (reverseDualProbeChart H) (reverseDualProbeChart H) := by
  have h := R.currentCodeMapBank_dualTranspose wire
  rwa [Matrix.transpose_one] at h

/-- **The cup of the reversed dual of a word** (`Σ eₐ ⊗ eₐ` on `X̄ ⊗ X`) is a member, from the identity of the word. -/
theorem currentCodeMapBank_dualCup {n : ℕ} {X : Type} [Fintype X] [DecidableEq X] [Nonempty X]
    {x : Fin n → Bool} {xCur : Fin n → R.PortCurrent} {H : Matrix (Fin n → Fin l ⊕ Fin r) X ℂ}
    (wire : (1 : Matrix X X ℂ) ∈ R.currentCodeMapBank x x xCur xCur H H) :
    coordinateCupColumn ∈ R.currentCodeMapBank Fin.elim0 (Fin.append (x ∘ Fin.rev) x) Fin.elim0
      (Fin.append (fun i => -xCur i.rev) xCur) emptyPacketChart
      (orderedProductChart (reverseDualProbeChart H) H) := by
  have h := R.currentCodeMapBank_bendIdentity (reverseDualProbeChart H) (currentCodeMapBank_dualWire wire)
  have e1 : (x ∘ Fin.rev) ∘ Fin.rev = x := by funext i; simp
  have e2 : (fun i : Fin n => - -xCur i.rev.rev) = xCur := by funext i; simp
  rw [e1, e2, bentCupInclusion_eq_orderedProductChart, reverseDualProbeChart_reverseDualProbeChart] at h
  exact h

/-! ### Scaled members on ranges -/

/-- **A scaled member restricted at its input to the range of a member projection.** -/
theorem scaledMem_rangeIn [DecidableEq I] {I' : Type} [Fintype I'] (isoA : Aᴴ * A = 1) {Ji : Matrix I I' ℂ}
    {M : Matrix J I ℂ} (proj : Ji * Jiᴴ ∈ R.currentCodeMapBank u u p p A A) (mem : M ∈ R.ScaledMem u v p q A B) :
    M * Ji ∈ R.ScaledMem u v p q (A * Ji) B := by
  obtain ⟨e, he, h⟩ := mem
  refine ⟨e, he, ?_⟩
  have k := R.currentCodeMapBank_rangeIn isoA proj h
  rwa [Matrix.smul_mul] at k

/-- **A scaled member compressed at its output to the range of a member projection.** -/
theorem scaledMem_rangeOut [DecidableEq J] {J' : Type} [Fintype J'] (isoB : Bᴴ * B = 1) {Jo : Matrix J J' ℂ}
    {M : Matrix J I ℂ} (mem : M ∈ R.ScaledMem u v p q A B) (proj : Jo * Joᴴ ∈ R.currentCodeMapBank v v q q B B) :
    Joᴴ * M ∈ R.ScaledMem u v p q A (B * Jo) := by
  obtain ⟨e, he, h⟩ := mem
  refine ⟨e, he, ?_⟩
  have k := R.currentCodeMapBank_rangeOut isoB h proj
  rwa [Matrix.mul_smul] at k

end SymPlGH.TwoSorted.ResiduePalette
