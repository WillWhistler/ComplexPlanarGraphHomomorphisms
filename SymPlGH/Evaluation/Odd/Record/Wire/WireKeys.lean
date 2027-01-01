module

public import SymPlGH.Evaluation.Odd.Record.Wire.WireTableLeft

/-!
# Window keys of an interval and their splits on chain composites

Lemma 15.24 (a moving object crossing a cut keeps both compatible end supports, and their
matrix indices are summed with the prescribed balance; at a leaf the matrix for each pair of boundary indices is
stored. At a join
the two child matrices are tensored and the common indices contracted).

An operator of a word `u₁ u₂` whose entries are sums `∑_n A_n((r, a), (r₁, a')) β_n(b, b')` acts on chain composites
through the window `n`: `K (X₁ ⋆ X₂) = ∑_n (A_n X₁) ⋆ ((1 ⊗ β_n) X₂)` (`chainComp_split_of_entries`). The window keys
of an interval with moving wires are:

* `tlKey u b H mo`: `wireLeftOp u b mo · Ĥ` for `H : u → u b` (wires leaving at the right end, the `R` line of the chain
  carried into `H`);
* `rmKey G a u b H mi mo`: `G ⊗ (wireLeftOp u b mo · Ĥ)` read at the entering `R` indices and wire coordinate `mi`
  (wires entering at the left end and leaving at the right end);
* `rmKey' G a u H mi`: `G ⊗ Ĥ` read at `mi` (wires entering only).

For `H = (1 ⊗ g)(f ⊗ 1)` through wires `x` crossing the cut, `tlKey` splits into `tlKey f` and `rmKey 1 g`
(`tlKey_split`), `rmKey G` into `rmKey G f` and `rmKey 1 g` (`rmKey_split`), and `rmKey' G` into `rmKey G f` and
`rmKey' 1 g` (`rmKey'_split`), all over the window `R × R × idx(x)`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped BigOperators

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

variable (R) in
/-- **An `R`-line matrix tensored with a matrix of word coordinates**: `(G ⊗ β)((r, a), (r', a')) = G r r' · β a a'`. -/
def lineKron {W : Type} (G : Matrix R.Reg R.Reg L.K) (β : Matrix W W L.K) : Matrix (R.Reg × W) (R.Reg × W) L.K :=
  Matrix.of fun p k => G p.1 k.1 * β p.2 k.2

/-- **A split of the entries gives a split on chain composites**: if the entries of an operator of `u₁ u₂` are
`∑_n A_n((r, a), (r₁, a')) β_n(b, b')`, then `K (X₁ ⋆ X₂) = ∑_n (A_n X₁) ⋆ ((1 ⊗ β_n) X₂)`. -/
theorem chainComp_split_of_entries {u₁ u₂ : List (Fin R.letters)} {N : Type} [Fintype N]
    (K : Matrix (R.Reg × WordIdx R.letterDim (u₁ ++ u₂)) (R.Reg × WordIdx R.letterDim (u₁ ++ u₂)) L.K)
    (A : N → Matrix (R.Reg × WordIdx R.letterDim u₁) (R.Reg × WordIdx R.letterDim u₁) L.K)
    (β : N → Matrix (WordIdx R.letterDim u₂) (WordIdx R.letterDim u₂) L.K)
    (hK : ∀ r a b r₁ a' b', K (r, (appendEquiv R.letterDim u₁ u₂).symm (a, b))
      (r₁, (appendEquiv R.letterDim u₁ u₂).symm (a', b')) = ∑ n, A n (r, a) (r₁, a') * β n b b')
    (X₁ : Matrix (R.Reg × WordIdx R.letterDim u₁) (R.Reg × Unit) L.K)
    (X₂ : Matrix (R.Reg × WordIdx R.letterDim u₂) (R.Reg × Unit) L.K) :
    K * R.chainComp X₁ X₂ = ∑ n, R.chainComp (A n * X₁) (R.lineKron 1 (β n) * X₂) := by
  ext ⟨r, i⟩ ⟨q, ⟨⟩⟩
  obtain ⟨⟨a, b⟩, rfl⟩ := (appendEquiv R.letterDim u₁ u₂).symm.surjective i
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.sum_apply]
  have hL : ∀ r₁ : R.Reg, (∑ k : WordIdx R.letterDim (u₁ ++ u₂),
      K (r, (appendEquiv R.letterDim u₁ u₂).symm (a, b)) (r₁, k) * R.chainComp X₁ X₂ (r₁, k) (q, ())) =
      ∑ a', ∑ b', ∑ n, ∑ s, A n (r, a) (r₁, a') * β n b b' * (X₁ (r₁, a') (s, ()) * X₂ (s, b') (q, ())) := by
    intro r₁
    rw [← (appendEquiv R.letterDim u₁ u₂).symm.sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a' _ => Finset.sum_congr rfl fun b' _ => ?_
    rw [hK]
    simp only [chainComp, Matrix.of_apply, Equiv.apply_symm_apply, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_comm
  simp only [hL]
  have hR : ∀ n, R.chainComp (A n * X₁) (R.lineKron 1 (β n) * X₂) (r, (appendEquiv R.letterDim u₁ u₂).symm (a, b))
      (q, ()) = ∑ s, ∑ r₁, ∑ a', ∑ b', A n (r, a) (r₁, a') * β n b b' * (X₁ (r₁, a') (s, ()) * X₂ (s, b') (q, ())) := by
    intro n
    simp only [chainComp, Matrix.of_apply, Equiv.apply_symm_apply]
    refine Finset.sum_congr rfl fun s _ => ?_
    have h1 : (A n * X₁) (r, a) (s, ()) = ∑ r₁, ∑ a', A n (r, a) (r₁, a') * X₁ (r₁, a') (s, ()) := by
      rw [Matrix.mul_apply, Fintype.sum_prod_type]
    have h2 : (R.lineKron 1 (β n) * X₂) (s, b) (q, ()) = ∑ b', β n b b' * X₂ (s, b') (q, ()) := by
      rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single s
        (fun s' _ hs => by simp [lineKron, Matrix.one_apply, Ne.symm hs]) (by simp)]
      simp [lineKron]
    rw [h1, h2, Finset.sum_mul]
    refine Finset.sum_congr rfl fun r₁ _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun a' _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun b' _ => by ring
  simp only [hR]
  simp only [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv
    { toFun := fun v => (v.2.2.2.1, v.2.2.2.2, v.1, v.2.1, v.2.2.1)
      invFun := fun u => (u.2.2.1, u.2.2.2.1, u.2.2.2.2, u.1, u.2.1)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl } _ _ (fun _ => rfl)

variable (laws) in
/-- **The key with wires leaving at the right end** (the `R` line of the chain carried into the map):
`wireLeftOp u b mo · M` for the matrix `M` of a map `u → u b`. -/
def tlKey (u b : List (Fin R.letters)) (M : Matrix (R.Reg × WordIdx R.letterDim (u ++ b)) (R.Reg × WordIdx R.letterDim u) L.K)
    (mo : R.Reg × R.Reg × WordIdx R.letterDim b) :
    Matrix (R.Reg × WordIdx R.letterDim u) (R.Reg × WordIdx R.letterDim u) L.K :=
  wireLeftOp laws u b mo * M

variable (laws) in
/-- **The key with wires entering at the left end and leaving at the right end**: the `R`-line matrix `G` tensored with
`wireLeftOp u b mo · M` read at the entering `R` indices and wire coordinate `mi`. -/
def rmKey (G : Matrix R.Reg R.Reg L.K) (a u b : List (Fin R.letters))
    (M : Matrix (R.Reg × WordIdx R.letterDim (u ++ b)) (R.Reg × WordIdx R.letterDim (a ++ u)) L.K)
    (mi : R.Reg × R.Reg × WordIdx R.letterDim a) (mo : R.Reg × R.Reg × WordIdx R.letterDim b) :
    Matrix (R.Reg × WordIdx R.letterDim u) (R.Reg × WordIdx R.letterDim u) L.K :=
  R.lineKron G (Matrix.of fun c c' => (wireLeftOp laws u b mo * M) (mi.1, c)
    (mi.2.1, (appendEquiv R.letterDim a u).symm (mi.2.2, c')))

/-- **The split of a key with leaving wires** (Section 15): for `f : u₁ → u₁ x'` and `g : x' u₂ → u₂ x`, the key of
`(1 ⊗ g)(f ⊗ 1)` with leaving wires `x` at `m` acts on chain composites through the window `R × R × idx(x')` as
`∑_n (tlKey f n X₁) ⋆ (rmKey 1 g n m X₂)`. -/
theorem tlKey_split {u₁ x' u₂ x : List (Fin R.letters)} (f : R.OMap u₁ (u₁ ++ x'))
    (g : R.OMap (x' ++ u₂) (u₂ ++ x)) (m : R.Reg × R.Reg × WordIdx R.letterDim x)
    (X₁ : Matrix (R.Reg × WordIdx R.letterDim u₁) (R.Reg × Unit) L.K)
    (X₂ : Matrix (R.Reg × WordIdx R.letterDim u₂) (R.Reg × Unit) L.K) :
    tlKey laws (u₁ ++ u₂) x ((atUnit (R.regAlgebra laws) (ocomp laws (otensor laws (oid laws u₁) g)
        (ocast R rfl (List.append_assoc u₁ x' u₂) (otensor laws f (oid laws u₂))))).submatrix
          (fun (k : R.Reg × WordIdx R.letterDim ((u₁ ++ u₂) ++ x)) =>
            (k.1, cast (congrArg (WordIdx R.letterDim) (List.append_assoc u₁ u₂ x)) k.2)) id) m * R.chainComp X₁ X₂ =
      ∑ n, R.chainComp (tlKey laws u₁ x' (atUnit (R.regAlgebra laws) f) n * X₁)
        (rmKey laws 1 x' u₂ x (atUnit (R.regAlgebra laws) g) n m * X₂) := by
  refine chainComp_split_of_entries _ (fun n => tlKey laws u₁ x' (atUnit (R.regAlgebra laws) f) n)
    (fun n => Matrix.of fun b b' => (wireLeftOp laws u₂ x m * atUnit (R.regAlgebra laws) g)
      (n.1, b) (n.2.1, (appendEquiv R.letterDim x' u₂).symm (n.2.2, b'))) ?_ X₁ X₂
  intro r a b r₁ a' b'
  exact wireLeftOp_wire_split (v := []) f g m r a b r₁ a' b'

/-- Casting a split index along associativity regroups the parts. -/
theorem cast_assoc_in {n : ℕ} (dim : Fin n → ℕ) (a u₁ u₂ : List (Fin n)) (w : WordIdx dim a)
    (c₁ : WordIdx dim u₁) (c₂ : WordIdx dim u₂) :
    cast (congrArg (WordIdx dim) (List.append_assoc a u₁ u₂).symm)
        ((appendEquiv dim a (u₁ ++ u₂)).symm (w, (appendEquiv dim u₁ u₂).symm (c₁, c₂))) =
      (appendEquiv dim (a ++ u₁) u₂).symm ((appendEquiv dim a u₁).symm (w, c₁), c₂) := by
  rw [← appendEquiv_cast_assoc_split dim a u₁ u₂ w c₁ c₂, Equiv.symm_apply_apply]

/-- **The split of a key with entering and leaving wires** (Section 15): for `f : a u₁ → u₁ x'` and
`g : x' u₂ → u₂ x`, the key `rmKey G` of `(1 ⊗ g)(f ⊗ 1)` at `(mi, m)` acts on chain composites through the window
`R × R × idx(x')` as `∑_n (rmKey G f mi n X₁) ⋆ (rmKey 1 g n m X₂)`. -/
theorem rmKey_split (G : Matrix R.Reg R.Reg L.K) {a u₁ x' u₂ x : List (Fin R.letters)}
    (f : R.OMap (a ++ u₁) (u₁ ++ x')) (g : R.OMap (x' ++ u₂) (u₂ ++ x))
    (mi : R.Reg × R.Reg × WordIdx R.letterDim a) (m : R.Reg × R.Reg × WordIdx R.letterDim x)
    (X₁ : Matrix (R.Reg × WordIdx R.letterDim u₁) (R.Reg × Unit) L.K)
    (X₂ : Matrix (R.Reg × WordIdx R.letterDim u₂) (R.Reg × Unit) L.K) :
    rmKey laws G a (u₁ ++ u₂) x ((atUnit (R.regAlgebra laws) (ocomp laws (otensor laws (oid laws u₁) g)
        (ocast R rfl (List.append_assoc u₁ x' u₂) (otensor laws f (oid laws u₂))))).submatrix
          (fun (k : R.Reg × WordIdx R.letterDim ((u₁ ++ u₂) ++ x)) =>
            (k.1, cast (congrArg (WordIdx R.letterDim) (List.append_assoc u₁ u₂ x)) k.2))
          (fun (k : R.Reg × WordIdx R.letterDim (a ++ (u₁ ++ u₂))) =>
            (k.1, cast (congrArg (WordIdx R.letterDim) (List.append_assoc a u₁ u₂).symm) k.2))) mi m *
        R.chainComp X₁ X₂ =
      ∑ n, R.chainComp (rmKey laws G a u₁ x' (atUnit (R.regAlgebra laws) f) mi n * X₁)
        (rmKey laws 1 x' u₂ x (atUnit (R.regAlgebra laws) g) n m * X₂) := by
  refine chainComp_split_of_entries _ (fun n => rmKey laws G a u₁ x' (atUnit (R.regAlgebra laws) f) mi n)
    (fun n => Matrix.of fun b b' => (wireLeftOp laws u₂ x m * atUnit (R.regAlgebra laws) g)
      (n.1, b) (n.2.1, (appendEquiv R.letterDim x' u₂).symm (n.2.2, b'))) ?_ X₁ X₂
  intro r c₁ c₂ r₁ c₁' c₂'
  have hsub : ∀ (A : Matrix (R.Reg × WordIdx R.letterDim (u₁ ++ u₂)) (R.Reg × WordIdx R.letterDim ((u₁ ++ u₂) ++ x)) L.K)
      (M : Matrix (R.Reg × WordIdx R.letterDim ((u₁ ++ u₂) ++ x)) (R.Reg × WordIdx R.letterDim ((a ++ u₁) ++ u₂)) L.K)
      p (k : R.Reg × WordIdx R.letterDim (a ++ (u₁ ++ u₂))),
      (A * M.submatrix id (fun (k : R.Reg × WordIdx R.letterDim (a ++ (u₁ ++ u₂))) =>
          (k.1, cast (congrArg (WordIdx R.letterDim) (List.append_assoc a u₁ u₂).symm) k.2))) p k =
        (A * M) p (k.1, cast (congrArg (WordIdx R.letterDim) (List.append_assoc a u₁ u₂).symm) k.2) := by
    intro A M p k
    simp [Matrix.mul_apply]
  simp only [rmKey, lineKron, Matrix.of_apply]
  rw [show ∀ (M : Matrix (R.Reg × WordIdx R.letterDim (u₁ ++ (u₂ ++ x))) (R.Reg × WordIdx R.letterDim ((a ++ u₁) ++ u₂)) L.K),
      M.submatrix (fun (k : R.Reg × WordIdx R.letterDim ((u₁ ++ u₂) ++ x)) =>
            (k.1, cast (congrArg (WordIdx R.letterDim) (List.append_assoc u₁ u₂ x)) k.2))
          (fun (k : R.Reg × WordIdx R.letterDim (a ++ (u₁ ++ u₂))) =>
            (k.1, cast (congrArg (WordIdx R.letterDim) (List.append_assoc a u₁ u₂).symm) k.2)) =
        (M.submatrix (fun (k : R.Reg × WordIdx R.letterDim ((u₁ ++ u₂) ++ x)) =>
            (k.1, cast (congrArg (WordIdx R.letterDim) (List.append_assoc u₁ u₂ x)) k.2)) id).submatrix id
          (fun (k : R.Reg × WordIdx R.letterDim (a ++ (u₁ ++ u₂))) =>
            (k.1, cast (congrArg (WordIdx R.letterDim) (List.append_assoc a u₁ u₂).symm) k.2)) from fun M => rfl,
    hsub]
  simp only [cast_assoc_in]
  rw [wireLeftOp_wire_split (v := a) f g m mi.1 c₁ c₂ mi.2.1 _ c₂', Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [mul_assoc]

/-- **An `R`-line matrix inserted before a key of the second kind** is the key with that `R`-line matrix. -/
theorem lineInsert_mul_lineKron {W : Type} [Fintype W] [DecidableEq W] (G : Matrix (R.Reg × Unit) (R.Reg × Unit) L.K)
    (β : Matrix W W L.K) :
    R.lineInsert (W := W) G * R.lineKron 1 β = R.lineKron (Matrix.of fun r r' => G (r, ()) (r', ())) β := by
  ext ⟨r, c⟩ ⟨r', c'⟩
  simp only [Matrix.mul_apply, lineInsert, lineKron, Matrix.of_apply, Fintype.sum_prod_type, Matrix.one_apply]
  rw [Finset.sum_eq_single r' (fun t _ ht => by simp [ht]) (by simp)]
  rw [Finset.sum_eq_single c (fun t _ ht => by simp [Ne.symm ht]) (by simp)]
  simp

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
