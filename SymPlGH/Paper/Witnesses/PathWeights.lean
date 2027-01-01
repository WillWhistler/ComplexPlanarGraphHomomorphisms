module

public import SymPlGH.Paper.Witnesses.ColourBlocks

/-!
# Path weights along a list of transition tables, and mixed radix

The path convention of the native witnesses (Section 48, from the
count of Section 39): for fixed colours, a path `j = p₀, p₁, …, p_l` through
the integer transition tables of the edges has the weight
`T₁(p₀, p₁) ⋯ T_l(p_{l-1}, p_l) u(p_l)`, and a witness chooses one residue below
the absolute value of each factor. Here the tables are a list and the path a
list of indices.

* `listPathWeight`, `listPathFactors`: the weight and its factors.
* `pathWeight_eq_listPathWeight`: the weight of the counting problem is the
  list weight along the tables of the edges.
* `mixedValue`, `mixedDigits`: the residues of a witness as one rank below the
  absolute weight, and back.
-/

@[expose] public section

namespace SymPlGH.Paper.Witnesses

open PlanarCounting.Statement SymPlGH.GHStatement SymPlGH.GHStatement.CountingEvaluation

/-! ### Mixed radix -/

/-- The rank of digits `ds` in the bases `Bs`, least significant first. -/
def mixedValue : List ℕ → List ℕ → ℕ
  | B :: Bs, d :: ds => d + B * mixedValue Bs ds
  | _, _ => 0

/-- The digits of a rank in the bases `Bs`, least significant first. -/
def mixedDigits : List ℕ → ℕ → List ℕ
  | [], _ => []
  | B :: Bs, r => (r % B) :: mixedDigits Bs (r / B)

theorem mixedValue_lt : ∀ {Bs ds : List ℕ}, List.Forall₂ (· < ·) ds Bs → mixedValue Bs ds < Bs.prod
  | [], [], _ => by simp [mixedValue]
  | B :: Bs, d :: ds, h => by
      rw [List.forall₂_cons] at h
      have ih := mixedValue_lt h.2
      simp only [mixedValue, List.prod_cons]
      have : mixedValue Bs ds + 1 ≤ Bs.prod := ih
      nlinarith [h.1]

theorem mixedDigits_mixedValue : ∀ {Bs ds : List ℕ}, List.Forall₂ (· < ·) ds Bs →
    mixedDigits Bs (mixedValue Bs ds) = ds
  | [], [], _ => rfl
  | B :: Bs, d :: ds, h => by
      rw [List.forall₂_cons] at h
      have hB : 0 < B := lt_of_le_of_lt (Nat.zero_le _) h.1
      simp only [mixedValue, mixedDigits]
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h.1, Nat.add_mul_div_left _ _ hB,
        Nat.div_eq_of_lt h.1, Nat.zero_add, mixedDigits_mixedValue h.2]

theorem mixedDigits_fit : ∀ {Bs : List ℕ} {r : ℕ}, r < Bs.prod → List.Forall₂ (· < ·)
    (mixedDigits Bs r) Bs
  | [], _, _ => List.Forall₂.nil
  | B :: Bs, r, h => by
      simp only [List.prod_cons] at h
      have hB : 0 < B := by
        rcases Nat.eq_zero_or_pos B with hB | hB
        · rw [hB] at h; simp at h
        · exact hB
      refine List.Forall₂.cons (Nat.mod_lt _ hB) (mixedDigits_fit ?_)
      exact (Nat.div_lt_iff_lt_mul hB).mpr (by rw [Nat.mul_comm]; exact h)

theorem mixedValue_mixedDigits : ∀ {Bs : List ℕ} {r : ℕ}, r < Bs.prod → mixedValue Bs
    (mixedDigits Bs r) = r
  | [], r, h => by simp at h; simp [mixedValue]; omega
  | B :: Bs, r, h => by
      simp only [List.prod_cons] at h
      have hB : 0 < B := by
        rcases Nat.eq_zero_or_pos B with hB | hB
        · rw [hB] at h; simp at h
        · exact hB
      simp only [mixedDigits, mixedValue]
      rw [mixedValue_mixedDigits ((Nat.div_lt_iff_lt_mul hB).mpr (by rw [Nat.mul_comm]; exact h))]
      exact Nat.mod_add_div r B

/-! ### Path weights along a list of tables -/

/-- The weight of the index path `p` from `i` through the tables `L`, ending at the unit vector `U`;
zero when the lengths differ. -/
def listPathWeight (U : ℕ → ℤ) : List (ℕ → ℕ → ℤ) → ℕ → List ℕ → ℤ
  | [], i, [] => U i
  | A :: L, i, c :: p => A i c * listPathWeight U L c p
  | _, _, _ => 0

/-- The factors of the weight. -/
def listPathFactors (U : ℕ → ℤ) : List (ℕ → ℕ → ℤ) → ℕ → List ℕ → List ℤ
  | [], i, [] => [U i]
  | A :: L, i, c :: p => A i c :: listPathFactors U L c p
  | _, _, _ => [0]

theorem prod_listPathFactors (U : ℕ → ℤ) :
    ∀ (L : List (ℕ → ℕ → ℤ)) (i : ℕ) (p : List ℕ),
      (listPathFactors U L i p).prod = listPathWeight U L i p
  | [], i, [] => by simp [listPathFactors, listPathWeight]
  | [], i, _ :: _ => by simp [listPathFactors, listPathWeight]
  | _ :: _, i, [] => by simp [listPathFactors, listPathWeight]
  | A :: L, i, c :: p => by
      simp only [listPathFactors, listPathWeight, List.prod_cons, prod_listPathFactors U L c p]

theorem length_listPathFactors (U : ℕ → ℤ) :
    ∀ (L : List (ℕ → ℕ → ℤ)) (i : ℕ) (p : List ℕ), p.length = L.length →
      (listPathFactors U L i p).length = L.length + 1
  | [], i, [], _ => rfl
  | A :: L, i, c :: p, h => by
      simp only [listPathFactors, List.length_cons]
      rw [length_listPathFactors U L c p (by simpa using h)]
  | [], _, _ :: _, h => by simp at h
  | _ :: _, _, [], h => by simp at h

variable {q : ℕ} (P : Presentation q)

/-- The integer transition table of a pair of colours, read at natural indices, zero out of range.
-/
def natTableOf (a b : Fin q) (i k : ℕ) : ℤ :=
  if h : i < P.field.dimension ∧ k < P.field.dimension then intTable P a b ⟨i, h.1⟩ ⟨k, h.2⟩ else 0

/-- The integer unit vector at a natural index, zero out of range. -/
def natUnitOf (i : ℕ) : ℤ := if h : i < P.field.dimension then intUnit P ⟨i, h⟩ else 0

/-- The tables of the edges at a colouring. -/
def edgeTables {n m : ℕ} (src dst : Fin m → Fin n) (σ : Fin n → Fin q) : List (ℕ → ℕ → ℤ) :=
  List.ofFn fun t => natTableOf P (σ (src t)) (σ (dst t))

/-- The index path as a list. -/
def indexList {m d : ℕ} (p : Fin m → Fin d) : List ℕ := List.ofFn fun t => (p t : ℕ)

theorem pathWeight_eq_listPathWeight {n : ℕ} (σ : Fin n → Fin q) :
    ∀ (m : ℕ) (src dst : Fin m → Fin n) (j : Fin P.field.dimension)
        (p : Fin m → Fin P.field.dimension),
      pathWeight P n m src dst j σ p = listPathWeight (natUnitOf P) (edgeTables P src dst σ) j
          (indexList p)
  | 0, src, dst, j, p => by
      simp [pathWeight, edgeTables, indexList, listPathWeight, natUnitOf]
  | m + 1, src, dst, j, p => by
      have ih := pathWeight_eq_listPathWeight σ m (fun t => src t.succ) (fun t => dst t.succ) (p 0)
        (fun t => p t.succ)
      simp only [edgeTables, indexList, List.ofFn_succ, listPathWeight] at ih ⊢
      rw [← ih]
      simp only [pathWeight, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, Fin.castSucc_zero]
      have e : ∀ t : Fin m, (Fin.cons j p : Fin (m + 1 + 1) → Fin P.field.dimension) t.succ.castSucc
          =
          (Fin.cons (p 0) (fun t => p t.succ) : Fin (m + 1) → Fin P.field.dimension)
              t.castSucc := by
        intro t
        rw [← Fin.succ_castSucc, Fin.cons_succ]
        exact (congrFun (Fin.cons_self_tail p) t.castSucc).symm
      have e2 : ∀ t : Fin m, (Fin.cons j p : Fin (m + 1 + 1) → Fin P.field.dimension) t.succ.succ =
          (Fin.cons (p 0) (fun t => p t.succ) : Fin (m + 1) → Fin P.field.dimension) t.succ := by
        intro t; rw [Fin.cons_succ, Fin.cons_succ]
      have e3 : (Fin.cons j p : Fin (m + 1 + 1) → Fin P.field.dimension) (Fin.last (m + 1)) =
          (Fin.cons (p 0) (fun t => p t.succ) : Fin (m + 1) → Fin P.field.dimension)
              (Fin.last m) := by
        rw [← Fin.succ_last, Fin.cons_succ]
        cases m with
        | zero => rfl
        | succ m => rw [← Fin.succ_last, Fin.cons_succ]
      simp only [e, e3]
      have hp0 : (Fin.cons j p : Fin (m + 1 + 1) → Fin P.field.dimension) (Fin.succ 0) = p 0 :=
        Fin.cons_succ _ _ _
      simp only [natTableOf, (p 0).isLt, j.isLt, and_self, ↓reduceDIte, Fin.eta]
      ring

end SymPlGH.Paper.Witnesses
