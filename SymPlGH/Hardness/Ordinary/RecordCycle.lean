module

public import SymPlGH.Hardness.Ordinary.OCalculus
public import SymPlGH.Hardness.Ordinary.ChartData

/-!
# Chains and cycles of a four-terminal member (Section 38)

See Lemma 38.5. A member of a plane calculus on the slots
`x₂, x₁, T, y₁, y₂` is read as the matrix `(x₁, x₂) ↦ (y₁, y₂)` at the middle
word `T` (`transferMat`). Gluing `y₁, y₂` of one copy to `x₁, x₂` of the next
multiplies these matrices (`exists_chain`), and closing the chain takes the
trace (`exists_cycle`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Hardness.Ordinary.Residual

open SymPlGH.FiniteType SymPlGH CompilerFactorization
open scoped BigOperators ComplexConjugate Classical

variable {A : Type} [Fintype A] [DecidableEq A] (P : PlaneCalculus A)

/-- The identity binary. -/
def idBin : List A → ℂ
  | [a, b] => if a = b then 1 else 0
  | _ => 0

/-- The identity binary belongs to the calculus. -/
theorem idBin_mem : (idBin : List A → ℂ) ∈ P.mem 2 := by
  have j := P.juxt P.equality P.equality
  have c1 := P.contract (m := 2) (k := 2) (P.mem_cast j (by omega : 3 + 3 = 2 + 2 + 2))
  have c2 := P.contract (m := 1) (k := 1) (P.mem_cast c1 (by omega : 2 + 2 = 1 + 2 + 1))
  refine P.congr c2 fun l hl => ?_
  match l, hl with
  | [a, b], _ =>
    simp only [List.take, List.drop, List.cons_append, List.nil_append, List.take_succ_cons,
      List.drop_succ_cons, idBin]
    have hq : ∀ x y z : A, (eqThree [x, y, z] : ℂ) = if x = y ∧ y = z then 1 else 0 := fun x y z => by
      simp only [eqThree]; by_cases h : x = y ∧ y = z <;> simp only [h, ↓reduceIte]
    simp only [hq]
    rw [Finset.sum_eq_single a (fun z _ hz => Finset.sum_eq_zero fun z1 _ => by simp [Ne.symm hz])
      (fun h => absurd (Finset.mem_univ _) h)]
    rw [Finset.sum_eq_single a (fun z _ hz => by simp [Ne.symm hz]) (fun h => absurd (Finset.mem_univ _) h)]
    by_cases h : a = b <;> simp [h]

/-- The matrix of a member on the slots `x₂, x₁, T, y₁, y₂` at the middle word `T`. -/
def transferMat (K : List A → ℂ) (T : List A) : Matrix (A × A) (A × A) ℂ :=
  fun x y => K (x.2 :: x.1 :: (T ++ [y.1, y.2]))

omit [Fintype A] [DecidableEq A] in
/-- Flattening `k + 1` blocks is flattening the first `k` blocks followed by the last. -/
theorem flatten_ofFn_succ {k : ℕ} (blk : Fin (k + 1) → List A) :
    (List.ofFn blk).flatten = (List.ofFn fun i : Fin k => blk i.castSucc).flatten ++ blk (Fin.last k) := by
  rw [List.ofFn_succ', List.concat_eq_append, List.flatten_append]
  simp

omit [Fintype A] [DecidableEq A] in
/-- Flattening `k` blocks of length `τ` gives a list of length `k τ`. -/
theorem length_flatten_ofFn {k τ : ℕ} (blk : Fin k → List A) (h : ∀ i, (blk i).length = τ) :
    (List.ofFn blk).flatten.length = k * τ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [flatten_ofFn_succ, List.length_append, ih _ fun i => h _, h]
    ring

/-- **Chains of copies multiply their matrices.** -/
theorem exists_chain {τ : ℕ} {K : List A → ℂ} (hK : K ∈ P.mem (2 + τ + 2)) :
    ∀ k : ℕ, ∃ g ∈ P.mem (2 + k * τ + 2), ∀ blk : Fin k → List A, (∀ i, (blk i).length = τ) →
      ∀ x₂ x₁ y₁ y₂ : A, g (x₂ :: x₁ :: ((List.ofFn blk).flatten ++ [y₁, y₂])) =
        wordProd (transferMat K) k blk (x₁, x₂) (y₁, y₂)
  | 0 => by
    refine ⟨_, P.mem_cast (P.rotate (P.juxt (idBin_mem P) (idBin_mem P))) (by omega), ?_⟩
    intro blk _ x₂ x₁ y₁ y₂
    show idBin [x₁, y₁] * idBin [y₂, x₂] = (1 : Matrix (A × A) (A × A) ℂ) (x₁, x₂) (y₁, y₂)
    simp only [idBin, Matrix.one_apply, Prod.ext_iff]
    by_cases h1 : x₁ = y₁
    · by_cases h2 : x₂ = y₂
      · simp [h1, h2]
      · simp [h1, h2, Ne.symm h2]
    · simp [h1]
  | k + 1 => by
    obtain ⟨g, hg, hval⟩ := exists_chain hK k
    have J := P.juxt hg hK
    have c1 := P.contract (m := 2 + k * τ + 1) (k := τ + 3)
      (P.mem_cast J (by ring : 2 + k * τ + 2 + (2 + τ + 2) = 2 + k * τ + 1 + 2 + (τ + 3)))
    have c2 := P.contract (m := 2 + k * τ) (k := τ + 2)
      (P.mem_cast c1 (by ring : 2 + k * τ + 1 + (τ + 3) = 2 + k * τ + 2 + (τ + 2)))
    refine ⟨_, P.mem_cast c2 (by ring), ?_⟩
    intro blk hblk x₂ x₁ y₁ y₂
    rw [flatten_ofFn_succ]
    have hv := hval (fun i => blk i.castSucc) (fun i => hblk _)
    have hf := length_flatten_ofFn (fun i : Fin k => blk i.castSucc) (fun i => hblk _)
    show _ = (wordProd (transferMat K) k (fun t => blk t.castSucc) * transferMat K (blk (Fin.last k)))
      (x₁, x₂) (y₁, y₂)
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    generalize (List.ofFn fun i : Fin k => blk i.castSucc).flatten = fl at hv hf ⊢
    generalize blk (Fin.last k) = T
    have e1 : (x₂ :: x₁ :: (fl ++ T ++ [y₁, y₂])).take (2 + k * τ) = x₂ :: x₁ :: fl := by
      rw [show x₂ :: x₁ :: (fl ++ T ++ [y₁, y₂]) = (x₂ :: x₁ :: fl) ++ (T ++ [y₁, y₂]) by simp,
        List.take_left' (by simp [hf]; omega)]
    have e2 : (x₂ :: x₁ :: (fl ++ T ++ [y₁, y₂])).drop (2 + k * τ) = T ++ [y₁, y₂] := by
      rw [show x₂ :: x₁ :: (fl ++ T ++ [y₁, y₂]) = (x₂ :: x₁ :: fl) ++ (T ++ [y₁, y₂]) by simp,
        List.drop_left' (by simp [hf]; omega)]
    simp only [e1, e2]
    have e3 : ∀ z z' : A, ((x₂ :: x₁ :: fl) ++ z :: z :: (T ++ [y₁, y₂])).take (2 + k * τ + 1) ++
        z' :: z' :: ((x₂ :: x₁ :: fl) ++ z :: z :: (T ++ [y₁, y₂])).drop (2 + k * τ + 1) =
        (x₂ :: x₁ :: (fl ++ [z, z'])) ++ (z' :: z :: (T ++ [y₁, y₂])) := by
      intro z z'
      rw [show (x₂ :: x₁ :: fl) ++ z :: z :: (T ++ [y₁, y₂]) =
          ((x₂ :: x₁ :: fl) ++ [z]) ++ z :: (T ++ [y₁, y₂]) by simp,
        List.take_left' (by simp [hf]; omega), List.drop_left' (by simp [hf]; omega)]
      simp
    simp only [e3]
    have hl : ∀ z z' : A, (x₂ :: x₁ :: (fl ++ [z, z'])).length = 2 + k * τ + 2 := fun z z' => by
      simp [hf]; omega
    have tk : ∀ (z z' : A) (R : List A), (x₂ :: x₁ :: (fl ++ [z, z']) ++ R).take (2 + k * τ + 2) =
        x₂ :: x₁ :: (fl ++ [z, z']) := fun z z' R => List.take_left' (hl z z')
    have dr : ∀ (z z' : A) (R : List A), (x₂ :: x₁ :: (fl ++ [z, z']) ++ R).drop (2 + k * τ + 2) = R :=
      fun z z' R => List.drop_left' (hl z z')
    simp only [tk, dr, hv]
    rfl

/-- **Closing a chain takes the trace.** -/
theorem exists_cycle {τ : ℕ} {K : List A → ℂ} (hK : K ∈ P.mem (2 + τ + 2)) (k : ℕ) :
    ∃ c ∈ P.mem (k * τ), ∀ blk : Fin k → List A, (∀ i, (blk i).length = τ) →
      c (List.ofFn blk).flatten = Matrix.trace (wordProd (transferMat K) k blk) := by
  obtain ⟨g, hg, hval⟩ := exists_chain P hK k
  have g1 := P.rotateN hg 2
  have c1 := P.contract (m := 1) (k := k * τ + 1) (P.mem_cast g1 (by ring))
  have c2 := P.contract (m := 0) (k := k * τ) (P.mem_cast c1 (by ring))
  refine ⟨_, P.mem_cast c2 (by ring), fun blk hblk => ?_⟩
  have hf := length_flatten_ofFn blk hblk
  simp only [List.take_zero, List.drop_zero, List.nil_append]
  have e : ∀ z z' : A, ((z :: z :: (List.ofFn blk).flatten).take 1 ++
      z' :: z' :: (z :: z :: (List.ofFn blk).flatten).drop 1).rotate 2 =
      z' :: z :: ((List.ofFn blk).flatten ++ [z, z']) := by
    intro z z'
    simp [List.rotate_cons_succ]
  simp only [e, hval blk hblk]
  rw [Matrix.trace, Fintype.sum_prod_type]
  rfl

end SymPlGH.Hardness.Ordinary.Residual
