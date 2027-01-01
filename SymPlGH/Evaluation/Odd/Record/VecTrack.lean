module

public import SymPlGH.Evaluation.Odd.Record.FoldAssembly
public import SymPlGH.Evaluation.Odd.Record.Wire.WireKeyScheme
public import SymPlGH.Evaluation.Odd.Record.IntervalTree
public import SymPlGH.Evaluation.Odd.Record.Tree.TreeTrack

/-!
# Vector tracks on a tree of intervals

See Section 15.

A *vector track* on a tree of intervals (`VTrack`) gives every node a finite list of vectors on its word: at a leaf
combinations of the vectors of its position with a coefficient table (`leafVecs`: the multiplier vectors at the empty
word, the letter vectors at one piece), at a join a coefficient tensor `κ`, the vector `b` of the join being
`∑_{b₁, b₂} κ(b, b₁, b₂) • (v₁ b₁ ⋆ v₂ b₂)` (`VTrack.vec`). For a list `Γ` of `R`-line matrices containing the line
units `E_{s s'}` (`lineUnits`), the vectors `G ⊗ 1 · v b` (`G ∈ Γ`, `VTrack.vops`) split at every join by the scheme
`trackScheme`: the pairing of a chain composite with `(G ⊗ 1) v b` is
`∑_{b₁ b₂ s s'} κ(b, b₁, b₂) · (X₁^* (G ⊗ 1) v₁ b₁)(s, s') · (X₂^* (E_{s s'} ⊗ 1) v₂ b₂)(t, t')`
(`VTrack.vSchemeSplits`), since `G ⊗ 1` acts on the first half of a chain composite (`lineInsert_mul_chainOn`) and
the pairing of two chain composites inserts the pairing of the first halves on the `R` line (`vlinePair_chainOn`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open RecordDatum JoinCore JoinProg
open scoped BigOperators

/-! ## Lists of blocks -/

/-- Flat-mapping functions of `Fin k` multiplies the length by `k`. -/
theorem length_flatMap_ofFn {α β : Type} {k : ℕ} (l : List α) (f : α → Fin k → β) :
    (l.flatMap fun x => List.ofFn (f x)).length = l.length * k := by
  induction l with
  | nil => simp
  | cons x l ih => simp [List.flatMap_cons, ih, Nat.succ_mul, Nat.add_comm]

/-- **The entry `g k + b` of a list of blocks of length `k`** is the entry `b` of the block `g`. -/
theorem getD_flatMap_ofFn {α β : Type} {k : ℕ} (l : List α) (f : α → Fin k → β) (d : β) :
    ∀ (g b : ℕ) (hg : g < l.length) (hb : b < k),
      (l.flatMap fun x => List.ofFn (f x)).getD (g * k + b) d = f (l[g]'hg) ⟨b, hb⟩ := by
  induction l with
  | nil => intro g b hg; simp at hg
  | cons x l ih =>
    intro g b hg hb
    rw [List.flatMap_cons]
    cases g with
    | zero =>
      rw [Nat.zero_mul, Nat.zero_add, List.getD_append _ _ _ _ (by simpa using hb)]
      simp [hb]
    | succ g =>
      rw [List.getD_append_right _ _ _ _ (by simp [Nat.succ_mul]; omega)]
      have he : (g + 1) * k + b - (List.ofFn (f x)).length = g * k + b := by
        simp [Nat.succ_mul]; omega
      rw [he, ih g b (by simpa using hg) hb]
      rfl

/-- Reading past the end of the flat map gives the default. -/
theorem getD_flatMap_ofFn_of_le {α β : Type} {k : ℕ} (l : List α) (f : α → Fin k → β) (d : β) (o : ℕ)
    (ho : l.length * k ≤ o) : (l.flatMap fun x => List.ofFn (f x)).getD o d = d := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by rw [length_flatMap_ofFn]; exact ho)]
  rfl

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L}

/-- **An inserted `R`-line matrix commutes with a reindexing of the word.** -/
theorem lineInsert_mul_submatrix {W W' : Type} [Fintype W] [Fintype W'] [DecidableEq W] [DecidableEq W']
    (G : Matrix (R.Reg × Unit) (R.Reg × Unit) L.K) (e : W ≃ W') (M : Matrix (R.Reg × W') (R.Reg × Unit) L.K) :
    R.lineInsert (W := W) G * M.submatrix (Equiv.prodCongr (Equiv.refl R.Reg) e) id =
      (R.lineInsert (W := W') G * M).submatrix (Equiv.prodCongr (Equiv.refl R.Reg) e) id := by
  ext ⟨a, x⟩ q
  simp only [Matrix.mul_apply, Matrix.submatrix_apply, lineInsert, Matrix.of_apply, Fintype.sum_prod_type,
    Equiv.prodCongr_apply, Equiv.coe_refl, Prod.map_apply, id_eq]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_eq_single x (fun y _ hy => by simp [Ne.symm hy]) (by simp),
    Finset.sum_eq_single (e x) (fun y _ hy => by simp [Ne.symm hy]) (by simp)]
  simp

/-- The inserted identity is the identity. -/
theorem lineInsert_one {W : Type} [DecidableEq W] :
    R.lineInsert (W := W) (1 : Matrix (R.Reg × Unit) (R.Reg × Unit) L.K) = 1 := by
  ext ⟨a, x⟩ ⟨b, y⟩
  by_cases hab : a = b <;> by_cases hxy : x = y <;> simp [lineInsert, Matrix.one_apply, hab, hxy]

variable (R) in
/-- **The `R`-line matrix units** `E_{s s'}`, numbered `s c + s'`. -/
def lineUnits : List (Matrix (R.Reg × Unit) (R.Reg × Unit) L.K) :=
  (List.finRange (Fintype.card R.Reg)).flatMap fun s => List.ofFn fun s' : Fin (Fintype.card R.Reg) => lineUnit R s s'

/-- There is one line unit per pair of register values. -/
theorem length_lineUnits : (lineUnits R).length = Fintype.card R.Reg * Fintype.card R.Reg := by
  rw [lineUnits, length_flatMap_ofFn, List.length_finRange]

/-- The line unit list read at the index of `(s, s')` is that line unit. -/
theorem getD_lineUnits (Γ₀ : List (Matrix (R.Reg × Unit) (R.Reg × Unit) L.K)) (s s' : Fin (Fintype.card R.Reg)) :
    (Γ₀ ++ lineUnits R).getD (Γ₀.length + s.val * Fintype.card R.Reg + s'.val) 0 = lineUnit R s s' := by
  have hs : s.val < (List.finRange (Fintype.card R.Reg)).length := by
    rw [List.length_finRange]; exact s.isLt
  have h1 : (List.finRange (Fintype.card R.Reg))[s.val]'hs = s := Fin.ext (by simp)
  rw [Nat.add_assoc, List.getD_append_right _ _ _ _ (by omega), Nat.add_sub_cancel_left, lineUnits,
    getD_flatMap_ofFn _ _ _ s.val s'.val hs s'.isLt]
  simp only [h1]

end RecordDatum

namespace JoinProg

variable {K : Type}

/-- **The scheme of a join of a vector track**: for the vector `(g, b)` (the `R`-line matrix `g` of a list of `nΓ`,
whose line units start at `g₀`, applied to the vector `b` of the `k` of the join), the terms
`((g, b₁), s, s', (E_{s s'}, b₂))` with the coefficient `κ(b, b₁, b₂)`; the children have `k₁` and `k₂` vectors. -/
def trackScheme (nΓ g₀ c k k₁ k₂ : ℕ) (κ : ℕ → ℕ → ℕ → K) : List (List (VTerm K)) :=
  (List.finRange nΓ).flatMap fun g => List.ofFn fun b : Fin k =>
    (List.finRange k₁).flatMap fun b₁ : Fin k₁ => (List.finRange k₂).flatMap fun b₂ : Fin k₂ =>
      (List.finRange c).flatMap fun s : Fin c => List.ofFn fun s' : Fin c =>
        ((g.val * k₁ + b₁.val, s.val, s'.val, (g₀ + s.val * c + s'.val) * k₂ + b₂.val), κ b b₁ b₂)

end JoinProg

namespace VerShared

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {V : VerShared R laws}

/-- **An inserted `R`-line matrix acts on the first half of a chain composite.** -/
theorem lineInsert_mul_chainOn (A B : List (Fin V.pieces)) (G : Matrix (R.Reg × Unit) (R.Reg × Unit) L.K)
    (Y₁ : Matrix (R.Reg × WordIdx R.letterDim (A.map V.base)) (R.Reg × Unit) L.K)
    (Y₂ : Matrix (R.Reg × WordIdx R.letterDim (B.map V.base)) (R.Reg × Unit) L.K) :
    R.lineInsert (W := WordIdx R.letterDim ((A ++ B).map V.base)) G * chainOn A B Y₁ Y₂ =
      chainOn A B (R.lineInsert (W := WordIdx R.letterDim (A.map V.base)) G * Y₁) Y₂ := by
  rw [chainOn_eq_submatrix, chainOn_eq_submatrix, splitEquiv, RecordDatum.lineInsert_mul_submatrix,
    RecordDatum.lineInsert_mul_chainComp]

end VerShared

namespace VerificationData

open VerShared (chainOn)
variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {V : VerificationData R laws}

/-- The pairing is linear in the vector. -/
theorem vlinePair_sum_right {m : Type} [Fintype m] {ι : Type} [Fintype ι] (X : Matrix m (R.Reg × Unit) L.K)
    (v : ι → Matrix m (R.Reg × Unit) L.K) (t t' : ℕ) :
    vlinePair R X (∑ i, v i) t t' = ∑ i, vlinePair R X (v i) t t' := by
  unfold vlinePair
  split_ifs with h
  · rw [Matrix.mul_sum, Matrix.sum_apply]
  · simp

/-- The line pairing is linear in its second argument under scalars. -/
theorem vlinePair_smul_right {m : Type} [Fintype m] (X : Matrix m (R.Reg × Unit) L.K) (a : L.K)
    (v : Matrix m (R.Reg × Unit) L.K) (t t' : ℕ) :
    vlinePair R X (a • v) t t' = a * vlinePair R X v t t' := by
  unfold vlinePair
  split_ifs with h
  · rw [Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul]
  · simp

/-- The line pairing with zero is zero. -/
theorem vlinePair_zero_right {m : Type} [Fintype m] (X : Matrix m (R.Reg × Unit) L.K) (t t' : ℕ) :
    vlinePair R X 0 t t' = 0 := by
  unfold vlinePair
  split_ifs <;> simp

end VerificationData

namespace VerShared

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {V : VerShared R laws}
open VerificationData (vlinePair)

/-- **The pairing of two chain composites in numbered line indices** (Section 15): the pairing of the first halves at
`(s, s')` times the pairing of the second halves with the line unit `E_{s s'}` inserted. -/
theorem vlinePair_chainOn (A B : List (Fin V.pieces))
    (X₁ Y₁ : Matrix (R.Reg × WordIdx R.letterDim (A.map V.base)) (R.Reg × Unit) L.K)
    (X₂ Y₂ : Matrix (R.Reg × WordIdx R.letterDim (B.map V.base)) (R.Reg × Unit) L.K) (t t' : ℕ) :
    vlinePair R (chainOn A B X₁ X₂) (chainOn A B Y₁ Y₂) t t' =
      ∑ s : Fin (Fintype.card R.Reg), ∑ s' : Fin (Fintype.card R.Reg),
        vlinePair R X₁ Y₁ s s' *
          vlinePair R X₂ (R.lineInsert (W := WordIdx R.letterDim (B.map V.base)) (lineUnit R s s') * Y₂) t t' := by
  by_cases ht : t < Fintype.card R.Reg ∧ t' < Fintype.card R.Reg
  · have hp := adj_chainOn_mul_chainOn A B X₁ Y₁ X₂ Y₂
    rw [adj_mul_lineInsert_mul] at hp
    have hq := congrFun (congrFun hp ((Fintype.equivFin R.Reg).symm ⟨t, ht.1⟩, ()))
      ((Fintype.equivFin R.Reg).symm ⟨t', ht.2⟩, ())
    simp only [vlinePair, ht, and_self, dite_true, Fin.is_lt, Fin.eta]
    rw [hq]
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    rw [← (Fintype.equivFin R.Reg).symm.sum_comp]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [← (Fintype.equivFin R.Reg).symm.sum_comp]
    refine Finset.sum_congr rfl fun s' _ => ?_
    simp only [Matrix.mul_assoc]
    rfl
  · have h0 : ∀ {w : List (Fin R.letters)} (Y Z : Matrix (R.Reg × WordIdx R.letterDim w) (R.Reg × Unit) L.K),
        vlinePair R Y Z t t' = 0 := fun _ _ => by
      simp only [vlinePair]
      exact dite_eq_right_iff.mpr (fun h => absurd h ht)
    simp only [h0, mul_zero, Finset.sum_const_zero]

/-! ## Leaves of the track -/

variable (V) in
/-- The dimension of the position of a leaf of a tree of intervals: `rdim` at the empty word, that of the letter at
one piece. -/
def posDimU : List (Fin V.pieces) → ℕ
  | [] => R.rdim
  | [P] => R.posDim (some (V.base P))
  | _ :: _ :: _ => 0

variable (V) in
/-- **The vectors of the position of a leaf at its codes**: a multiplier position at the empty word, a letter position
at one piece. -/
def posVec : (U : List (Fin V.pieces)) → ℕ → Matrix (R.Reg × WordIdx R.letterDim (U.map V.base)) (R.Reg × Unit) L.K
  | [], q => R.multVec laws q
  | [P], q => R.letterVec laws (V.base P) q
  | _ :: _ :: _, _ => 0

variable (V) in
/-- **The vectors of a leaf from a coefficient table**: `∑_q A(e, q) • posVec q`. -/
def leafVecs (U : List (Fin V.pieces)) (A : ℕ → ℕ → L.K) :
    ℕ → Matrix (R.Reg × WordIdx R.letterDim (U.map V.base)) (R.Reg × Unit) L.K :=
  fun e => ∑ q ∈ Finset.range (V.posDimU U), A e q • V.posVec U q

/-! ## Vector tracks -/

variable (V) in
/-- **A vector track on a tree of intervals**: at a leaf `k` vectors on its word, combinations of the vectors of its
position with a coefficient table (`leafVecs`), at a join the number `k` of its vectors and their coefficient tensor
over the vectors of the two children. -/
inductive VTrack : ITree V.pieces → Type
  | leaf (U : List (Fin V.pieces)) (k : ℕ) (A : ℕ → ℕ → L.K) : VTrack (.leaf U)
  | node {l r : ITree V.pieces} (a : VTrack l) (b : VTrack r) (k : ℕ) (κ : ℕ → ℕ → ℕ → L.K) :
      VTrack (.node l r)

open VerificationData (list_sum_flatMap vlinePair_smul_right vlinePair_sum_right vlinePair_zero_right)

namespace VTrack

/-- The number of vectors of a node. -/
def dim : ∀ {t : ITree V.pieces}, V.VTrack t → ℕ
  | _, .leaf _ k _ => k
  | _, .node _ _ k _ => k

/-- **The vectors of a node of a track**: at a join `v b = ∑_{b₁ b₂} κ(b, b₁, b₂) • (v₁ b₁ ⋆ v₂ b₂)`. -/
def vec : ∀ {t : ITree V.pieces}, V.VTrack t → ℕ →
    Matrix (R.Reg × WordIdx R.letterDim (t.word.map V.base)) (R.Reg × Unit) L.K
  | _, .leaf U _ A, i => V.leafVecs U A i
  | _, .node (l := l) (r := r) a b _ κ, i =>
      ∑ b₁ : Fin a.dim, ∑ b₂ : Fin b.dim, κ i b₁ b₂ • chainOn l.word r.word (a.vec b₁) (b.vec b₂)

/-- A leaf track has its given dimension. -/
@[simp] theorem dim_leaf (U : List (Fin V.pieces)) (k : ℕ) (A : ℕ → ℕ → L.K) :
    (VTrack.leaf (V := V) U k A).dim = k := rfl

/-- A node track has its given dimension. -/
@[simp] theorem dim_node {l r : ITree V.pieces} (a : V.VTrack l) (b : V.VTrack r) (k : ℕ) (κ : ℕ → ℕ → ℕ → L.K) :
    (VTrack.node a b k κ).dim = k := rfl

/-- The vectors of a leaf track are the leaf vectors. -/
theorem vec_leaf (U : List (Fin V.pieces)) (k : ℕ) (A : ℕ → ℕ → L.K) (i : ℕ) :
    (VTrack.leaf (V := V) U k A).vec i = V.leafVecs U A i := rfl

/-- The vectors of a node track are the chain compositions of the children's vectors. -/
theorem vec_node {l r : ITree V.pieces} (a : V.VTrack l) (b : V.VTrack r) (k : ℕ) (κ : ℕ → ℕ → ℕ → L.K) (i : ℕ) :
    (VTrack.node a b k κ).vec i =
      ∑ b₁ : Fin a.dim, ∑ b₂ : Fin b.dim, κ i b₁ b₂ • chainOn l.word r.word (a.vec b₁) (b.vec b₂) := rfl

/-- The vectors of a node track within range are the chain compositions of the children's vectors.
-/
theorem vec_node_range {l r : ITree V.pieces} (a : V.VTrack l) (b : V.VTrack r) (k : ℕ) (κ : ℕ → ℕ → ℕ → L.K)
    (i : ℕ) : (VTrack.node a b k κ).vec i = ∑ b₁ ∈ Finset.range a.dim, ∑ b₂ ∈ Finset.range b.dim,
      κ i b₁ b₂ • chainOn l.word r.word (a.vec b₁) (b.vec b₂) := by
  rw [vec_node, Finset.sum_range]
  refine Finset.sum_congr rfl fun b₁ _ => ?_
  rw [Finset.sum_range]

/-- **The vectors carried by a node**: `G ⊗ 1 · v b` for the `R`-line matrices `G` of `Γ`, numbered `g k + b`. -/
def vops (Γ : List (Matrix (R.Reg × Unit) (R.Reg × Unit) L.K)) {t : ITree V.pieces} (S : V.VTrack t) :
    List (Matrix (R.Reg × WordIdx R.letterDim (t.word.map V.base)) (R.Reg × Unit) L.K) :=
  Γ.flatMap fun G => List.ofFn fun b : Fin S.dim =>
    R.lineInsert (W := WordIdx R.letterDim (t.word.map V.base)) G * S.vec b

/-- The track operators have one entry per key and dimension. -/
theorem length_vops (Γ : List (Matrix (R.Reg × Unit) (R.Reg × Unit) L.K)) {t : ITree V.pieces} (S : V.VTrack t) :
    (S.vops Γ).length = Γ.length * S.dim :=
  length_flatMap_ofFn _ _

/-- The track operator at a key and an index is the chain operator applied to the track vector. -/
theorem getD_vops (Γ : List (Matrix (R.Reg × Unit) (R.Reg × Unit) L.K)) {t : ITree V.pieces} (S : V.VTrack t)
    (g b : ℕ) (hg : g < Γ.length) (hb : b < S.dim) :
    (S.vops Γ).getD (g * S.dim + b) 0 = R.lineInsert (W := WordIdx R.letterDim (t.word.map V.base)) (Γ[g]'hg) * S.vec b :=
  getD_flatMap_ofFn _ _ _ g b hg hb

/-- **The vectors of a track split at every join** by `trackScheme` (Lemma 15.24). -/
theorem vSchemeSplits (Γ₀ : List (Matrix (R.Reg × Unit) (R.Reg × Unit) L.K)) {l r : ITree V.pieces}
    (a : V.VTrack l) (b : V.VTrack r) (k : ℕ) (κ : ℕ → ℕ → ℕ → L.K) :
    V.VSchemeSplits l.word r.word ((VTrack.node a b k κ).vops (Γ₀ ++ lineUnits R)) (a.vops (Γ₀ ++ lineUnits R))
      (b.vops (Γ₀ ++ lineUnits R))
      (trackScheme (Γ₀ ++ lineUnits R).length Γ₀.length (Fintype.card R.Reg) k a.dim b.dim κ) := by
  set Γ := Γ₀ ++ lineUnits R with hΓ
  set c := Fintype.card R.Reg with hc
  refine ⟨?_, fun o X₁ X₂ t t' => ?_⟩
  · rw [trackScheme, length_flatMap_ofFn, List.length_finRange]
    exact (length_vops Γ (VTrack.node a b k κ)).symm
  by_cases ho : o < Γ.length * k
  · have hk : 0 < k := Nat.pos_of_ne_zero fun h => by simp [h] at ho
    have hg : o / k < Γ.length := (Nat.div_lt_iff_lt_mul hk).mpr ho
    have hb : o % k < k := Nat.mod_lt _ hk
    have hdec : o = o / k * k + o % k := (Nat.div_add_mod' o k).symm
    have hv : @List.getD (Matrix (R.Reg × WordIdx R.letterDim ((l.word ++ r.word).map V.base)) (R.Reg × Unit) L.K)
        ((VTrack.node a b k κ).vops Γ) o 0 =
          R.lineInsert (W := WordIdx R.letterDim ((l.word ++ r.word).map V.base)) (Γ[o / k]'hg) *
            ∑ b₁ : Fin a.dim, ∑ b₂ : Fin b.dim, κ (o % k) b₁ b₂ • chainOn l.word r.word (a.vec b₁) (b.vec b₂) := by
      conv_lhs => rw [hdec]
      exact getD_vops Γ (VTrack.node a b k κ) (o / k) (o % k) hg hb
    have hs : (trackScheme Γ.length Γ₀.length c k a.dim b.dim κ).getD o [] =
        (List.finRange a.dim).flatMap fun b₁ : Fin a.dim => (List.finRange b.dim).flatMap fun b₂ : Fin b.dim =>
          (List.finRange c).flatMap fun s : Fin c => List.ofFn fun s' : Fin c =>
            (((o / k) * a.dim + b₁.val, s.val, s'.val, (Γ₀.length + s.val * c + s'.val) * b.dim + b₂.val),
              κ (o % k) b₁ b₂) := by
      conv_lhs => rw [hdec]
      rw [trackScheme, getD_flatMap_ofFn _ _ _ (o / k) (o % k) (by simpa using hg) hb]
      simp
    have hva : ∀ b₁ : Fin a.dim, (a.vops Γ).getD (o / k * a.dim + b₁.val) 0 =
        R.lineInsert (W := WordIdx R.letterDim (l.word.map V.base)) (Γ[o / k]'hg) * a.vec b₁ :=
      fun b₁ => getD_vops Γ a (o / k) b₁.val hg b₁.isLt
    have hvb : ∀ (b₂ : Fin b.dim) (s s' : Fin c),
        (b.vops Γ).getD ((Γ₀.length + s.val * c + s'.val) * b.dim + b₂.val) 0 =
          R.lineInsert (W := WordIdx R.letterDim (r.word.map V.base)) (lineUnit R s s') * b.vec b₂ := by
      intro b₂ s s'
      have hi : Γ₀.length + s.val * c + s'.val < Γ.length := by
        rw [hΓ, List.length_append, length_lineUnits]
        have h1 := s.isLt
        have h2 := s'.isLt
        nlinarith
      rw [getD_vops Γ b _ b₂.val hi b₂.isLt]
      congr 2
      rw [← List.getD_eq_getElem _ 0 hi]
      exact getD_lineUnits Γ₀ s s'
    rw [hv, hs]
    simp only [Matrix.mul_sum, Matrix.mul_smul, lineInsert_mul_chainOn, vlinePair_sum_right, vlinePair_smul_right,
      vlinePair_chainOn]
    simp only [List.map_flatMap, list_sum_flatMap, List.map_ofFn, List.sum_ofFn, ← Fin.sum_univ_def,
      Function.comp_def, hva, hvb]
    refine Finset.sum_congr rfl fun b₁ _ => Finset.sum_congr rfl fun b₂ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s' _ => ?_
    ring
  · have hv : @List.getD (Matrix (R.Reg × WordIdx R.letterDim ((l.word ++ r.word).map V.base)) (R.Reg × Unit) L.K)
        ((VTrack.node a b k κ).vops Γ) o 0 = 0 :=
      getD_flatMap_ofFn_of_le _ _ _ o (by simpa using ho)
    have hs : (trackScheme Γ.length Γ₀.length c k a.dim b.dim κ).getD o [] = [] :=
      getD_flatMap_ofFn_of_le _ _ _ o (by simpa using ho)
    rw [hv, hs, vlinePair_zero_right]
    rfl

end VTrack

end VerShared

end SymPlGH.Evaluation.Odd.Record
