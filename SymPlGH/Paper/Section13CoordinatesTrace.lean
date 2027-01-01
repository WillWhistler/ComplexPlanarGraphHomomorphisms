module

public import SymPlGH.Paper.Section13CoordinatesClosed

@[expose] public section

attribute [local simp] Function.swap

/-!
# The trace of a formal diagram (Theorem 13.16)

The trace of a map on a string of `n` wires is obtained by closing its legs with `n` nested cups
`cp 1` and their adjoints, without an exchange or a passage, because the basis is orthonormal
(`Diagram.close`, `Diagram.eval_close`): here the legs are closed one at a time from the right, and
closing the last leg is the partial trace (`Diagram.eval_ptr`). Hence for two formal diagrams `f`,
`g` with the same numbers of inputs and outputs, `tr (f^* g)` is in both senses the value of one
and the same formal diagram without legs (`Diagram.trace_eval_adj_mul`), and is the same for every
map `s` with `IsSymmetry S s` (`Diagram.trace_eq`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Coordinates

open Equiv
open scoped Matrix

variable {I : Type} [Fintype I] [DecidableEq I] {S : Set I}

/-- The adjoint of a formal diagram, generator by generator. -/
def Diagram.adj : {j k : ℕ} → Diagram S j k → Diagram S k j
  | _, _, .id n => .id n
  | _, _, .gen g => .gen g.adj
  | _, _, .comp f g => .comp (Diagram.adj g) (Diagram.adj f)
  | _, _, .tensor f g => .tensor (Diagram.adj f) (Diagram.adj g)

theorem Diagram.eval_adj {s : Mat I 2 2} (hs : sᴴ = s) :
    ∀ {j k : ℕ} (t : Diagram S j k), t.adj.eval s = (t.eval s)ᴴ
  | _, _, .id n => by simp [Diagram.adj, Diagram.eval]
  | _, _, .gen g => by simp only [Diagram.adj, Diagram.eval]; exact genVal_adj hs g
  | _, _, .comp f g => by
    simp only [Diagram.adj, Diagram.eval, Matrix.conjTranspose_mul, Diagram.eval_adj hs f,
      Diagram.eval_adj hs g]
  | _, _, .tensor f g => by
    simp only [Diagram.adj, Diagram.eval, juxt_conjTranspose, Diagram.eval_adj hs f,
      Diagram.eval_adj hs g]

/-- The cup `cp 1`. -/
def cupD : Diagram S 0 2 := .comp (.gen .ones) (.gen .cp)

/-- The adjoint of the cup. -/
def capD : Diagram S 2 0 := .comp (.gen .cpAdj) (.gen .onesAdj)

/-- Closing the last leg of a formal diagram with a cup and its adjoint. -/
def Diagram.ptr {n : ℕ} (t : Diagram S (n + 1) (n + 1)) : Diagram S n n :=
  Diagram.comp (k := n + 1 + 1)
    (Diagram.comp (k := n + 1 + 1) (Diagram.tensor (Diagram.id n) cupD) (Diagram.tensor t (Diagram.id 1)))
    (Diagram.tensor (Diagram.id n) capD)

/-- The partial trace over the last leg. -/
def ptrace {n : ℕ} (M : Mat I (n + 1) (n + 1)) : Mat I n n :=
  Matrix.of fun y x => ∑ c : I, M (Fin.snoc y c) (Fin.snoc x c)

theorem trace_ptrace {n : ℕ} (M : Mat I (n + 1) (n + 1)) : (ptrace M).trace = M.trace := by
  simp only [Matrix.trace, Matrix.diag, ptrace, Matrix.of_apply]
  rw [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv ((Equiv.prodComm _ _).trans (Fin.snocEquiv (fun _ : Fin (n + 1) => I))) _ _
    (fun p => rfl)

theorem cupV_apply (w : Fin 2 → I) (u : Fin 0 → I) :
    ((cpM I) * onesM I) w u = if w 0 = w 1 then 1 else 0 := by
  erw [Matrix.mul_apply]
  simp only [cpM, onesM, Matrix.of_apply, mul_one]
  rw [Finset.sum_eq_single (fun _ => w 0)]
  · by_cases h : w 0 = w 1
    · simp [h]
    · simp [h, Ne.symm h]
  · intro v _ hv
    rw [if_neg]
    rintro ⟨h0, -⟩
    exact hv (funext fun i => by rw [Subsingleton.elim i 0, h0])
  · simp

theorem juxt_cup_apply {n : ℕ} (Y : Fin (n + 2) → I) (x : Fin n → I) :
    juxt (1 : Mat I n n) ((cpM I) * onesM I) Y x =
      if (fun i => Y (Fin.castAdd 2 i)) = x ∧ Y (Fin.natAdd n 0) = Y (Fin.natAdd n 1) then 1 else 0 := by
  rw [juxt_apply, cupV_apply, Matrix.one_apply]
  rw [show (fun i => x (Fin.castAdd 0 i)) = x from rfl, ite_one_mul_ite_one]

theorem sum_cup_mul {n : ℕ} (y : Fin n → I) (F : (Fin (n + 2) → I) → ℂ) :
    ∑ Y : Fin (n + 2) → I, (if (fun i => Y (Fin.castAdd 2 i)) = y ∧
      Y (Fin.natAdd n 0) = Y (Fin.natAdd n 1) then (1 : ℂ) else 0) * F Y =
      ∑ c : I, F (Fin.append y ![c, c]) := by
  rw [← (Fin.appendEquiv n 2).sum_comp, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single y]
  · simp only [Fin.appendEquiv_apply, Fin.append_left, Fin.append_right]
    rw [← (piFinTwoEquiv fun _ => I).symm.sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.sum_eq_single c]
    · simp only [piFinTwoEquiv_symm_apply, Fin.cons_zero, Fin.cons_one, true_and, if_true, one_mul]
      congr 2
    · intro d _ hd
      simp only [piFinTwoEquiv_symm_apply, Fin.cons_zero, Fin.cons_one, true_and]
      rw [if_neg (Ne.symm hd), zero_mul]
    · simp
  · intro y' _ hy'
    refine Finset.sum_eq_zero fun w _ => ?_
    simp only [Fin.appendEquiv_apply, Fin.append_left]
    rw [if_neg (fun h => hy' h.1), zero_mul]
  · simp

theorem append_last {n : ℕ} (y : Fin n → I) (c : I) :
    Fin.append y ![c, c] (Fin.natAdd (n + 1) (0 : Fin 1)) = c := by
  rw [show (Fin.natAdd (n + 1) (0 : Fin 1) : Fin (n + 1 + 1)) = Fin.natAdd n (1 : Fin 2) from
    Fin.ext (by simp), Fin.append_right]; rfl

theorem append_castAdd_snoc {n : ℕ} (y : Fin n → I) (c : I) :
    (fun i : Fin (n + 1) => Fin.append y ![c, c] (Fin.castAdd 1 i)) = Fin.snoc y c := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · rw [Fin.snoc_last, show (Fin.castAdd 1 (Fin.last n) : Fin (n + 2)) = Fin.natAdd n (0 : Fin 2) from
      Fin.ext (by simp), Fin.append_right]; rfl
  · rw [Fin.snoc_castSucc, show (Fin.castAdd 1 (Fin.castSucc j) : Fin (n + 2)) = Fin.castAdd 2 j from
      Fin.ext (by simp), Fin.append_left]

/-- Closing the last leg is the partial trace. -/
theorem Diagram.eval_ptr {s : Mat I 2 2} {n : ℕ} (t : Diagram S (n + 1) (n + 1)) :
    t.ptr.eval s = ptrace (t.eval s) := by
  simp only [Diagram.ptr, Diagram.eval, cupD, capD, genVal]
  set B := juxt (1 : Mat I n n) ((cpM I) * onesM I) with hB
  have hcap : juxt (1 : Mat I n n) ((onesM I)ᴴ * (cpM I)ᴴ) = Bᴴ := by
    rw [hB, juxt_conjTranspose, Matrix.conjTranspose_mul, Matrix.conjTranspose_one]
  rw [hcap]
  refine Matrix.ext fun y x => ?_
  erw [Matrix.mul_apply]
  simp only [ptrace, Matrix.of_apply]
  have hrow : ∀ Y : Fin (n + 2) → I, Bᴴ y Y = if (fun i => Y (Fin.castAdd 2 i)) = y ∧
      Y (Fin.natAdd n 0) = Y (Fin.natAdd n 1) then 1 else 0 := by
    intro Y
    rw [Matrix.conjTranspose_apply, hB, juxt_cup_apply]
    split_ifs <;> simp
  simp only [hrow]
  rw [sum_cup_mul y]
  refine Finset.sum_congr rfl fun c _ => ?_
  erw [Matrix.mul_apply]
  have hcol : ∀ X : Fin (n + 2) → I, B X x = if (fun i => X (Fin.castAdd 2 i)) = x ∧
      X (Fin.natAdd n 0) = X (Fin.natAdd n 1) then 1 else 0 := fun X => by rw [hB, juxt_cup_apply]
  simp only [hcol]
  simp_rw [mul_comm _ (if _ then (1 : ℂ) else 0)]
  rw [sum_cup_mul x]
  rw [Finset.sum_eq_single c]
  · have hE : (fun i : Fin 1 => Fin.append y ![c, c] (Fin.natAdd (n + 1) i)) =
        (fun i => Fin.append x ![c, c] (Fin.natAdd (n + 1) i)) := funext fun i => by
      rw [Subsingleton.elim i 0, append_last, append_last]
    rw [juxt_apply, append_castAdd_snoc, append_castAdd_snoc]
    simp [Matrix.one_apply, hE]
  · intro d _ hd
    have hE : (fun i : Fin 1 => Fin.append y ![c, c] (Fin.natAdd (n + 1) i)) ≠
        (fun i => Fin.append x ![d, d] (Fin.natAdd (n + 1) i)) := fun h => by
      have := congrFun h 0
      rw [append_last, append_last] at this
      exact hd this.symm
    rw [juxt_apply]
    simp [Matrix.one_apply, hE]
  · simp

/-- Closing all legs. -/
def Diagram.close : (n : ℕ) → Diagram S n n → Diagram S 0 0
  | 0, t => t
  | n + 1, t => Diagram.close n t.ptr

theorem mat_zero_eq (M : Mat I 0 0) : M = M.trace • (1 : Mat I 0 0) := by
  refine Matrix.ext fun y x => ?_
  rw [Subsingleton.elim y x]
  simp only [Matrix.trace, Matrix.diag, Finset.univ_unique, Finset.sum_singleton, Matrix.smul_apply,
    Matrix.one_apply, if_true, smul_eq_mul, mul_one]
  congr 1 <;> exact Subsingleton.elim _ _

/-- **The trace by closing the legs**: the value of the closed diagram is the trace. -/
theorem Diagram.eval_close {s : Mat I 2 2} :
    ∀ (n : ℕ) (t : Diagram S n n), (t.close n).eval s = (t.eval s).trace • (1 : Mat I 0 0)
  | 0, t => mat_zero_eq _
  | n + 1, t => by rw [Diagram.close, Diagram.eval_close n, Diagram.eval_ptr, trace_ptrace]

/-- **The trace form is the value of a closed diagram**, hence the same for every `s`. -/
theorem Diagram.trace_eq {j k : ℕ} (f g : Diagram S j k) {s s' : Mat I 2 2} (hs : IsSymmetry S s)
    (hs' : IsSymmetry S s') :
    ((f.eval s)ᴴ * g.eval s).trace = ((f.eval s')ᴴ * g.eval s').trace := by
  have key : ∀ (s : Mat I 2 2), IsSymmetry S s →
      ((Diagram.comp g f.adj).close j).eval s = ((f.eval s)ᴴ * g.eval s).trace • (1 : Mat I 0 0) :=
    fun s hs => by rw [Diagram.eval_close, Diagram.eval, Diagram.eval_adj hs.selfAdjoint]
  have h := Diagram.eval_closed ((Diagram.comp g f.adj).close j) hs hs'
  rw [key s hs, key s' hs'] at h
  have := congrFun (congrFun h (fun i => i.elim0)) (fun i => i.elim0)
  simpa using this

end SymPlGH.Paper.Coordinates
