module

public import SymPlGH.Hardness.Ordinary.RecordWords
public import SymPlGH.Hardness.Ordinary.RecordCrossing
public import SymPlGH.Paper.NeutralRecord.RecordAlgebra
public import SymPlGH.Paper.NeutralRecord.CouponChain
public import SymPlGH.Paper.NeutralRecord.CouponTables
public import SymPlGH.Paper.NeutralRecord.CouponTorsion
public import SymPlGH.Paper.NeutralRecord.RecordValue
public import SymPlGH.Paper.NeutralRecord.RecordGen
public import SymPlGH.Paper.NeutralRecord.RecordWords

/-!
# The record table (Section 38)

On compiler data at neutral terminals (`NeutralCompilerData`, Lemma 38.3).

Lemma 38.5: the cyclic word of `k` copies of `K` along
their `F`-wires, the two tag tuples of each copy identified by `O`-equalities
through the crossings, is a record. In a plane calculus on `F`-labels with
the record block on `F`-wires (`compressF_kBlock_neutral`), the mixed crossing and
the outer projection, the tags of the reflected coupon pass the two inner
`F`-wires (`exists_passTags`), and the cyclic word of `k` copies is a member
on the `2 k t₀` tag slots whose value is a fixed factor to the `k` times the
record table `recTab_neutral` on the outer labels (`exists_recordCycle_neutral`). The record
table is the trace of the word of the matrices `kMat_neutral` of the blocks, a sum
over words of pairs of tags (`recTab_eq_neutral`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Hardness.Ordinary

open SymPlGH.Assembly SymPlGH.FiniteType PlanarCounting.Statement SymPlGH.GHStatement SymPlGH
open CompilerFactorization Residual Moments Chart
open scoped BigOperators ComplexConjugate Classical

section Words

variable {ι n R : Type} [Fintype n] [DecidableEq n] [CommRing R]

/-- Word products agree when the matrices agree at the letters of the word. -/
theorem wordProd_congr_neutral {T T' : ι → Matrix n n R} : ∀ (k : ℕ) (w : Fin k → ι), (∀ i, T (w i) = T' (w i)) →
    wordProd T k w = wordProd T' k w
  | 0, _, _ => rfl
  | k + 1, w, h => by
    simp only [wordProd]
    rw [wordProd_congr_neutral k _ (fun i => h _), h]

end Words

/-- The blocks of length `n` of a word. -/
def oBlocks_neutral {α : Type} (k n : ℕ) (o : List α) : Fin k → List α := fun j => (o.drop (j * n)).take n

/-- Each block of a list of length `k n` cut into `k` blocks has length `n`. -/
theorem length_oBlocks_neutral {α : Type} {k n : ℕ} {o : List α} (ho : o.length = k * n) (j : Fin k) :
    (oBlocks_neutral k n o j).length = n := by
  have := j.isLt
  simp only [oBlocks_neutral, List.length_take, List.length_drop, ho]
  have : n ≤ k * n - j * n := by
    rw [← Nat.sub_mul]; exact Nat.le_mul_of_pos_left n (by omega)
  omega

/-- Cutting a list of length `k n` into `k` blocks and flattening recovers the list. -/
theorem flatten_oBlocks_neutral {α : Type} {n : ℕ} : ∀ (k : ℕ) (o : List α), o.length = k * n →
    (List.ofFn (oBlocks_neutral k n o)).flatten = o
  | 0, o, ho => by
    have h0 : o = [] := List.length_eq_zero_iff.mp (by simpa using ho)
    subst h0
    simp
  | k + 1, o, ho => by
    rw [Residual.flatten_ofFn_succ]
    have hkn : k * n + n = o.length := by rw [ho, Nat.succ_mul]
    have e : (fun i : Fin k => oBlocks_neutral (k + 1) n o i.castSucc) = oBlocks_neutral k n (o.take (k * n)) := by
      funext i
      have hi := i.isLt
      have hle : ↑i * n + n ≤ k * n := by
        rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right n (by omega)
      simp only [oBlocks_neutral, Fin.val_castSucc]
      rw [List.drop_take, List.take_take, Nat.min_eq_left (by omega)]
    have hlt : (o.take (k * n)).length = k * n := by simp; omega
    rw [e, flatten_oBlocks_neutral k _ hlt]
    simp only [oBlocks_neutral, Fin.val_last]
    rw [List.take_of_length_le (l := o.drop (k * n)) (i := n) (by simp; omega), List.take_append_drop]

/-- Mapping commutes with cutting into blocks. -/
theorem map_oBlocks_neutral {α β : Type} (f : α → β) (k n : ℕ) (o : List α) (j : Fin k) :
    (oBlocks_neutral k n o j).map f = oBlocks_neutral k n (o.map f) j := by
  simp [oBlocks_neutral, List.map_take, List.map_drop]

variable {q : ℕ} {P : Presentation q} {L : OrdLift P} {X : Matrix (Fin L.order) (Fin L.order) ℝ}
  {C : SeparatedChart P L X} {M : Matrix (Fin L.order) (Fin L.order) P.field.K} {r : ℝ}
  (D : NeutralCompilerData C M r) {t₀ : ℕ} (enc : D.F.Tag → Fin t₀ → Fin C.h)

/-- The matrix of a record block at the outer labels `τ` of its `2 t₀` tag slots. -/
def kMat_neutral (τ : List (Fin C.h)) : Matrix ((Fin C.h × Fin C.s) × (Fin C.h × Fin C.s))
    ((Fin C.h × Fin C.s) × (Fin C.h × Fin C.s)) ℂ :=
  fun x y => kFv_neutral D enc x.2 x.1 (τ.take t₀) y.1 y.2 (τ.drop t₀)

/-- **The record table** on the outer labels of the `2 k t₀` tag slots. -/
def recTab_neutral (k : ℕ) (o : List (Fin C.h)) : ℂ :=
  Matrix.trace (wordProd (kMat_neutral D enc) k (oBlocks_neutral k (2 * t₀) o))

/-- The factor of one copy of the record block in the cyclic word. -/
def copyFactor_neutral (C : SeparatedChart P L X) (t₀ : ℕ) (κP κ : ℂ) : ℂ :=
  (κP * κ ^ 2 * (Fintype.card (Fin C.s) : ℂ) ^ 2) ^ t₀ * (Fintype.card (Fin C.s) : ℂ) ^ t₀ *
    (kCount_neutral C t₀ : ℂ)

/-- **The cyclic word of the record block.** -/
theorem exists_recordCycle_neutral (Q : PlaneCalculus (Fin C.h × Fin C.s)) {Kg : List (Fin C.h × Fin C.s) → ℂ}
    (hKg : Kg ∈ Q.mem (2 * t₀ + 4))
    (hKv : ∀ l, l.length = 2 * t₀ + 4 → Kg l = (kCount_neutral C t₀ : ℂ) * kF_neutral D enc l)
    {κ : ℂ} {χ : List (Fin C.h × Fin C.s) → ℂ} (hχ : χ ∈ Q.mem 4)
    (cross : ∀ a b c d : Fin C.h × Fin C.s, χ [a, b, c, d] = κ * if a = c ∧ b.1 = d.1 then 1 else 0)
    {κP : ℂ} {proj : List (Fin C.h × Fin C.s) → ℂ} (hproj : proj ∈ Q.mem 2)
    (eproj : ∀ a b : Fin C.h × Fin C.s, proj [a, b] = κP * if a.1 = b.1 then 1 else 0) (k : ℕ) :
    ∃ c ∈ Q.mem (k * (2 * t₀)), ∀ l, l.length = k * (2 * t₀) →
      c l = copyFactor_neutral C t₀ κP κ ^ k * recTab_neutral D enc k (l.map Prod.fst) := by
  have hO : ∀ (P : List (Fin C.h × Fin C.s)) (y₁ y₂ : Fin C.h × Fin C.s) (z z' : List (Fin C.h × Fin C.s)),
      P.length = 2 + t₀ → z.length = t₀ → z.map Prod.fst = z'.map Prod.fst →
        Kg (P ++ y₁ :: y₂ :: z) = Kg (P ++ y₁ :: y₂ :: z') := by
    intro P y₁ y₂ z z' hP hz hzz
    obtain ⟨x₂, x₁, za, rfl, hza⟩ := exists_cons_cons_neutral (n := t₀) (l := P) (by rw [hP]; omega)
    have hz' : z'.length = t₀ := by rw [← List.length_map Prod.fst, ← hzz, List.length_map, hz]
    rw [hKv _ (by simp [hza, hz]; omega), hKv _ (by simp [hza, hz']; omega)]
    have e : ∀ w : List (Fin C.h × Fin C.s), x₂ :: x₁ :: za ++ y₁ :: y₂ :: w =
        x₂ :: x₁ :: (za ++ y₁ :: y₂ :: w) := fun w => by simp
    rw [e, e, kF_eq_kFv_neutral D enc _ _ _ _ _ _ hza hz, kF_eq_kFv_neutral D enc _ _ _ _ _ _ hza hz', hzz]
  obtain ⟨K', hK', hK'v⟩ := exists_passTags Q hχ cross hproj eproj (p := 2 + t₀) (t := t₀)
    (Q.mem_cast hKg (by ring)) hO
  have htr : ∀ T : List (Fin C.h × Fin C.s), T.length = 2 * t₀ →
      transferMat K' T = copyFactor_neutral C t₀ κP κ • kMat_neutral D enc (T.map Prod.fst) := by
    intro T hT
    ext x y
    have hza : (T.take t₀).length = t₀ := by simp [hT]; omega
    have hzr : (T.drop t₀).length = t₀ := by simp [hT]; omega
    have e : x.2 :: x.1 :: (T ++ [y.1, y.2]) = (x.2 :: x.1 :: T.take t₀) ++ T.drop t₀ ++ [y.1, y.2] := by
      conv_lhs => rw [← List.take_append_drop t₀ T]
      simp
    simp only [transferMat]
    rw [e, hK'v _ _ _ _ (by simp [hza]; omega) hzr]
    have e2 : x.2 :: x.1 :: T.take t₀ ++ y.1 :: y.2 :: T.drop t₀ =
        x.2 :: x.1 :: (T.take t₀ ++ y.1 :: y.2 :: T.drop t₀) := by simp
    rw [e2, hKv _ (by simp [hza, hzr]; omega), kF_eq_kFv_neutral D enc _ _ _ _ _ _ hza hzr]
    simp only [kMat_neutral, Matrix.smul_apply, smul_eq_mul, List.map_take, List.map_drop, copyFactor_neutral]
    ring
  obtain ⟨c, hc, hcv⟩ := exists_cycle Q (τ := 2 * t₀) (Q.mem_cast hK' (by ring)) k
  refine ⟨c, hc, fun l hl => ?_⟩
  have hb := length_oBlocks_neutral hl
  have hcl := hcv (oBlocks_neutral k (2 * t₀) l) hb
  rw [flatten_oBlocks_neutral k l hl] at hcl
  rw [hcl, wordProd_congr_neutral (T := transferMat K')
    (T' := fun T => copyFactor_neutral C t₀ κP κ • kMat_neutral D enc (T.map Prod.fst)) k (oBlocks_neutral k (2 * t₀) l)
    (fun i => htr _ (hb i))]
  have hs := wordProd_smul (fun _ => copyFactor_neutral C t₀ κP κ)
    (fun T : List (Fin C.h × Fin C.s) => kMat_neutral D enc (T.map Prod.fst)) k (oBlocks_neutral k (2 * t₀) l)
  beta_reduce at hs
  rw [hs, wordProd_comp (kMat_neutral D enc) (List.map Prod.fst),
    Matrix.trace_smul, smul_eq_mul, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have e : (fun i => List.map Prod.fst (oBlocks_neutral k (2 * t₀) l i)) = oBlocks_neutral k (2 * t₀) (l.map Prod.fst) :=
    funext fun j => map_oBlocks_neutral _ _ _ _ _
  rw [e]
  rfl

end SymPlGH.Hardness.Ordinary
