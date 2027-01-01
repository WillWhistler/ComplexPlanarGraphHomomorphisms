module

public import SymPlGH.Paper.Section46MatchgateJoiningBlocks
public import SymPlGH.Paper.Section46NoMatchgateSums
public import SymPlGH.Paper.Section46WeightedRaw
public import SymPlGH.Paper.Section46WeightedBip

/-!
# Corollary 46.11: no linear combination of matchgate contractions

Corollary 46.11 (`coro:46.no-matchgate-combinations`) of Section 46.4, on the graphs of `K`
concentric circles joined along rays by four parallel edges.

* `arcMatrix` (`Π_n`), `cornerValue` (`Φ^{(a)}`), `sectorMatrix` (the matrix `E(n)` of a sector,
  the display (46.sector)), `sectorNine` (`n_{K,i}`) and `sectorTwo` (`2_K`), as printed.
* `sectorMatrix_mem`: Step 1, `E(n)` belongs to the class (46.class) at width `K l`, for either
  joining; the proof joins the corners and the arcs by Lemma 46.9 on strings of blocks
  (`Section46MatchgateJoiningBlocks`), along the ladder `Γ_1, …, Γ_K`.
* `coro_no_matchgate_combinations`: the corollary, from `Weighted.no_weighted_c8_raw` and
  `Weighted.no_weighted_bip_transfers`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.MatchgateCycles

open Finset Matrix SymPlGH.Bridge

/-! ## Tuples -/

section Tuples

variable {α : Type}

theorem append_apply_dite {m n : ℕ} (u : Fin m → α) (v : Fin n → α) (i : Fin (m + n)) :
    Fin.append u v i = if h : (i : ℕ) < m then u ⟨i, h⟩ else v ⟨i - m, by omega⟩ := by
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp [Fin.append_left]
  · simp only [Fin.append_right, Fin.val_natAdd]
    simp only [show ¬ (m + (j : ℕ) < m) by omega, ↓reduceDIte]
    congr 1
    ext
    simp

end Tuples

/-- Evaluate tuples built from `Fin.append`, `Fin.cast`, `Fin.castAdd`, `Fin.natAdd`, `Fin.rev`
at every index. -/
macro "tuple_eq" : tactic => `(tactic| (
  funext i
  simp only [append_apply_dite, Fin.val_cast, Fin.val_natAdd, Fin.val_castAdd, Fin.val_rev,
    revBlocks, Fin.val_mk, Fin.isValue, Fin.val_last, Fin.val_castSucc]
  split_ifs <;>
    (try simp only [Fin.val_cast, Fin.val_natAdd, Fin.val_castAdd, Fin.val_rev, Fin.val_mk,
      Fin.val_last, Fin.val_castSucc] at *) <;>
    first
    | rfl
    | omega
    | (congr 1; ext; simp only [Fin.val_cast, Fin.val_natAdd, Fin.val_castAdd, Fin.val_mk, Fin.val_rev, Fin.val_last, Fin.val_castSucc]; omega)
    | (congr 2; ext; simp only [Fin.val_cast, Fin.val_natAdd, Fin.val_castAdd, Fin.val_mk, Fin.val_rev, Fin.val_last, Fin.val_castSucc]; omega)))

/-! ## The matrices of the sectors, as printed -/

section Printed

variable (l : ℕ) (direct : Bool) (Θ Φ₂ : Finset (Fin (2 * l)) → ℂ) (Φ₆ : Finset (Fin (6 * l)) → ℂ)
  (Φ₁₀ : Finset (Fin (10 * l)) → ℂ)

/-- `Φ₂` read as a matrix of order `2^l`, with the entry `Φ₂(ξ, η)` at `(ξ, η)`. -/
def phiTwoMatrix : Matrix (Finset (Fin l)) (Finset (Fin l)) ℂ :=
  Matrix.of fun ξ η => Φ₂ (blockSet 2 l ![ξ, η])

/-- **The matrix of an arc** of `n` edges, `Π_n = Θ^ϱ (Φ₂ Θ^ϱ)^{n-1}`, where
`Θ^ϱ(η, ξ') = Θ(ϱη, ϱξ')` is `edgeMatrix` (`ϱ = rev` for the plane joining, the identity for
the direct joining). -/
def arcMatrix (n : ℕ) : Matrix (Finset (Fin l)) (Finset (Fin l)) ℂ :=
  edgeMatrix l direct Θ * (phiTwoMatrix l Φ₂ * edgeMatrix l direct Θ) ^ (n - 1)

/-- `Φ^{(a)}(ξ_a, ω_a, η_a, ω'_a)` at the corner of the circle `a + 1` (counted from `0`) of
`K` circles: `Φ₂(ξ, η)` for `K = 1`; `Φ₆(ξ, ω, η)` on the innermost circle and
`Φ₆(ξ, η, ω')` on the outermost; `Φ₁₀(ξ, ω, η, ω')` in between. -/
def cornerValue (K a : ℕ) (ξ η : Finset (Fin l)) (ω ω' : Fin 4 → Finset (Fin l)) : ℂ :=
  if K = 1 then Φ₂ (blockSet 2 l ![ξ, η])
  else if a = 0 then Φ₆ (blockSet 6 l ![ξ, ω 0, ω 1, ω 2, ω 3, η])
  else if a + 1 = K then Φ₆ (blockSet 6 l ![ξ, η, ω' 0, ω' 1, ω' 2, ω' 3])
  else Φ₁₀ (blockSet 10 l ![ξ, ω 0, ω 1, ω 2, ω 3, η, ω' 0, ω' 1, ω' 2, ω' 3])

/-- `ω_a`, the blocks of the corner `a` at the four edges to the next circle (absent on the
outermost circle), from the strings `ω_0, …, ω_{K-2}`. -/
def linkUp {K : ℕ} (ω : Fin (K - 1) → Fin 4 → Finset (Fin l)) (a : Fin K) :
    Fin 4 → Finset (Fin l) :=
  if h : (a : ℕ) < K - 1 then ω ⟨a, h⟩ else fun _ => ∅

/-- `ω'_a`, the blocks of the corner `a` at the four edges to the previous circle (absent on the
innermost circle), from the strings `ω'_1, …, ω'_{K-1}`. -/
def linkDown {K : ℕ} (ω' : Fin (K - 1) → Fin 4 → Finset (Fin l)) (a : Fin K) :
    Fin 4 → Finset (Fin l) :=
  if h : 0 < (a : ℕ) then ω' ⟨a - 1, by omega⟩ else fun _ => ∅

/-- **The matrix of the sector** `n = (n_1, …, n_K)` (46.sector), of order `2^{K l}`, with rows
and columns indexed by the sequences `ξ = (ξ_1, …, ξ_K)` of strings of `l` bits:
`E(n)(ξ, ξ') = Σ_{η, ω, ω'} Π_a Φ^{(a)}(ξ_a, ω_a, η_a, ω'_a) Π_{a<K} Π_j Θ(ϱω_{a,j}, ϱω'_{a+1,5-j})
Π_a Π_{n_a}(η_a, ξ'_a)`. -/
def sectorMatrix (K : ℕ) (n : Fin K → ℕ) :
    Matrix (Fin K → Finset (Fin l)) (Fin K → Finset (Fin l)) ℂ :=
  Matrix.of fun ξ ξ' => ∑ η : Fin K → Finset (Fin l), ∑ ω : Fin (K - 1) → Fin 4 → Finset (Fin l),
    ∑ ω' : Fin (K - 1) → Fin 4 → Finset (Fin l),
      (∏ a : Fin K, cornerValue l Φ₂ Φ₆ Φ₁₀ K (a : ℕ) (ξ a) (η a) (linkUp l ω a) (linkDown l ω' a)) *
      (∏ b : Fin (K - 1), ∏ j : Fin 4, edgeMatrix l direct Θ (ω b j) (ω' b j.rev)) *
      ∏ a, arcMatrix l direct Θ Φ₂ (n a) (η a) (ξ' a)

/-- The sector `n_{K,i}`: the arc of length `9` on the circle `i`, `8` on the others. -/
def sectorNine (K : ℕ) (i : Fin K) : Fin K → ℕ := fun a => if a = i then 9 else 8

/-- The sector `2_K`: all arcs of length `2`. -/
def sectorTwo (K : ℕ) : Fin K → ℕ := fun _ => 2

end Printed

/-! ## The direct joining reduces to the plane joining -/

theorem edgeMatrix_direct (l : ℕ) (Θ : Finset (Fin (2 * l)) → ℂ) :
    edgeMatrix l true Θ = edgeMatrix l false (revConj l Θ) := by
  ext η ξ
  simp only [edgeMatrix, Matrix.of_apply, facing, ite_true, Bool.false_eq_true, ite_false,
    twoBlockValue_revConj, revSet_revSet]

theorem sectorMatrix_direct (l : ℕ) (Θ Φ₂ : Finset (Fin (2 * l)) → ℂ)
    (Φ₆ : Finset (Fin (6 * l)) → ℂ) (Φ₁₀ : Finset (Fin (10 * l)) → ℂ) (K : ℕ) (n : Fin K → ℕ) :
    sectorMatrix l true Θ Φ₂ Φ₆ Φ₁₀ K n = sectorMatrix l false (revConj l Θ) Φ₂ Φ₆ Φ₁₀ K n := by
  simp only [sectorMatrix, arcMatrix, edgeMatrix_direct]

/-! ## The plane joining: the signatures of the arcs and of the corners -/

namespace SectorLadder

variable {l : ℕ} (Θ Φ₂ : Finset (Fin (2 * l)) → ℂ) (Φ₆ : Finset (Fin (6 * l)) → ℂ)
  (Φ₁₀ : Finset (Fin (10 * l)) → ℂ)

/-- The reversal of a string of `l` bits as a bijection. -/
def revEquiv (l : ℕ) : Finset (Fin l) ≃ Finset (Fin l) :=
  ⟨revSet l, revSet l, revSet_revSet, revSet_revSet⟩

theorem sum_fin_one {X : Type} [Fintype X] (f : (Fin 1 → X) → ℂ) :
    ∑ z, f z = ∑ w, f (fun _ => w) :=
  (Fintype.sum_equiv (Equiv.funUnique (Fin 1) X).symm _ _ (fun _ => rfl)).symm

theorem sum_fin_four {X : Type} [Fintype X] (f : (Fin 4 → X) → ℂ) :
    ∑ u, f u = ∑ a, ∑ b, ∑ c, ∑ d, f ![a, b, c, d] := by
  rw [← (Fin.consEquiv fun _ => X).sum_comp, Fintype.sum_prod_type]
  refine sum_congr rfl fun a _ => ?_
  rw [← (Fin.consEquiv fun _ => X).sum_comp, Fintype.sum_prod_type]
  refine sum_congr rfl fun b _ => ?_
  rw [← (Fin.consEquiv fun _ => X).sum_comp, Fintype.sum_prod_type]
  refine sum_congr rfl fun c _ => ?_
  rw [← (Fin.consEquiv fun _ => X).sum_comp, Fintype.sum_prod_type]
  refine sum_congr rfl fun d _ => ?_
  rw [Fintype.sum_unique]
  exact congrArg f (funext fun i => by fin_cases i <;> rfl)

/-- The edge signature on two blocks. -/
def thetaSig : (Fin 2 → Finset (Fin l)) → ℂ := fun x => twoBlockValue l Θ (x 0) (x 1)

/-- `Π_n` on two blocks: `(α, β) ↦ Π_n(rev α, rev β)`. -/
def arcSig (n : ℕ) : (Fin 2 → Finset (Fin l)) → ℂ :=
  fun x => arcMatrix l false Θ Φ₂ n (revSet l (x 0)) (revSet l (x 1))

def sixSig : (Fin 6 → Finset (Fin l)) → ℂ := fun x => Φ₆ (blockSet 6 l x)

def tenSig : (Fin 10 → Finset (Fin l)) → ℂ := fun x => Φ₁₀ (blockSet 10 l x)

variable {Θ Φ₂ Φ₆ Φ₁₀}

theorem thetaSig_mgi (hΘ : CaiFuMatchgateIdentities Θ) : BlockMGI (thetaSig Θ) :=
  blockMGI_twoBlockValue hΘ

theorem sixSig_mgi (hΦ₆ : CaiFuMatchgateIdentities Φ₆) : BlockMGI (sixSig Φ₆) :=
  (blockMGI_iff Φ₆).mpr hΦ₆

theorem tenSig_mgi (hΦ₁₀ : CaiFuMatchgateIdentities Φ₁₀) : BlockMGI (tenSig Φ₁₀) :=
  (blockMGI_iff Φ₁₀).mpr hΦ₁₀

theorem arcMatrix_succ_succ (k : ℕ) :
    arcMatrix l false Θ Φ₂ (k + 2) =
      edgeMatrix l false Θ * phiTwoMatrix l Φ₂ * arcMatrix l false Θ Φ₂ (k + 1) := by
  simp only [arcMatrix, Nat.add_sub_cancel, show k + 2 - 1 = k + 1 by omega, pow_succ',
    Matrix.mul_assoc]

theorem arcSig_mgi (hΘ : CaiFuMatchgateIdentities Θ) (hΦ₂ : CaiFuMatchgateIdentities Φ₂)
    (n : ℕ) : BlockMGI (arcSig Θ Φ₂ n) := by
  have base : BlockMGI (arcSig Θ Φ₂ 1) := by
    refine (thetaSig_mgi hΘ).congr fun x => ?_
    simp [arcSig, thetaSig, arcMatrix, edgeMatrix, facing, revSet_revSet]
  have step : ∀ k, BlockMGI (arcSig Θ Φ₂ (k + 1)) := by
    intro k
    induction k with
    | zero => exact base
    | succ k ih =>
      have hJ := (blockMGI_twoBlockValue (l := l) hΦ₂).join (A := 1) (S := 1) (B := 1) ih
      have hO := (thetaSig_mgi hΘ).join (A := 1) (S := 1) (B := 1) hJ
      refine hO.congr fun x => ?_
      simp only [arcSig, arcMatrix_succ_succ, Matrix.mul_apply, edgeMatrix, phiTwoMatrix,
        Matrix.of_apply, facing, Bool.false_eq_true, ite_false, revSet_revSet, sum_fin_one,
        thetaSig, Finset.sum_mul, Finset.mul_sum]
      rw [← (revEquiv l).sum_comp]
      conv_rhs => rw [Finset.sum_comm]
      refine sum_congr rfl fun w _ => sum_congr rfl fun v _ => ?_
      simp only [revEquiv, Equiv.coe_fn_mk, revSet_revSet, append_apply_dite, revBlocks,
        blockSet_two, twoBlockValue]
      simp [revSet_revSet, mul_assoc]
  rcases n with _ | k
  · exact (step 0).congr fun x => by simp [arcSig, arcMatrix]
  · exact step k

theorem sum_fin_four_rev {X : Type} [Fintype X] (f : (Fin 4 → X) → ℂ) :
    ∑ u, f u = ∑ d, ∑ c, ∑ b, ∑ a, f ![a, b, c, d] := by
  rw [← (Fin.snocEquiv fun _ => X).sum_comp, Fintype.sum_prod_type]
  refine sum_congr rfl fun d _ => ?_
  rw [← (Fin.snocEquiv fun _ => X).sum_comp, Fintype.sum_prod_type]
  refine sum_congr rfl fun c _ => ?_
  rw [← (Fin.snocEquiv fun _ => X).sum_comp, Fintype.sum_prod_type]
  refine sum_congr rfl fun b _ => ?_
  rw [← (Fin.snocEquiv fun _ => X).sum_comp, Fintype.sum_prod_type]
  refine sum_congr rfl fun a _ => ?_
  rw [Fintype.sum_unique]
  exact congrArg f (funext fun i => by fin_cases i <;> rfl)

variable (Θ Φ₂ Φ₆ Φ₁₀)

/-- The blocks `ξ_1, …, ξ_s, ω_1, …, ω_b, θ_s, …, θ_1`. -/
def pack {s b : ℕ} (ξ : Fin s → Finset (Fin l)) (ω : Fin b → Finset (Fin l))
    (θ : Fin s → Finset (Fin l)) : Fin (s + b + s) → Finset (Fin l) :=
  Fin.append (Fin.append ξ ω) (fun i => θ (Fin.rev i))

/-- The four edges between two corners: `Π_j Θ(ϱω_j, ϱω'_{5-j})`. -/
def edgeBundle (ω ω' : Fin 4 → Finset (Fin l)) : ℂ :=
  ∏ j : Fin 4, edgeMatrix l false Θ (ω j) (ω' j.rev)

/-- The corner of the innermost circle with its arc: `(ξ, ω, θ)`. -/
def firstSig (n : ℕ) : (Fin (5 + 1) → Finset (Fin l)) → ℂ := fun x =>
  ∑ z : Fin 1 → Finset (Fin l), sixSig Φ₆ (Fin.append (fun i => x (Fin.castAdd 1 i)) z) *
    arcSig Θ Φ₂ n (Fin.append (revBlocks z) (fun i => x (Fin.natAdd 5 i)))

/-- `Φ₁₀` read from the edges to the previous circle: `(ω', ξ, ω, η)`. -/
def tenRot : (Fin (4 + 6) → Finset (Fin l)) → ℂ := fun x =>
  tenSig Φ₁₀ (Fin.append (fun i => x (Fin.natAdd 4 i)) (fun i => x (Fin.castAdd 6 i)))

/-- A middle corner with its arc: `(ω', ξ, ω, θ)`. -/
def midSig (n : ℕ) : (Fin (9 + 1) → Finset (Fin l)) → ℂ := fun x =>
  ∑ z : Fin 1 → Finset (Fin l),
    tenRot Φ₁₀ (Fin.append (m := 9) (n := 1) (fun i : Fin 9 => x (Fin.castAdd 1 i)) z) *
    arcSig Θ Φ₂ n (Fin.append (revBlocks z) (fun i : Fin 1 => x (Fin.natAdd 9 i)))

/-- `Φ₆` of the outermost circle read from the edges to the previous circle: `(ω', ξ, η)`. -/
def sixRot : (Fin (4 + 2) → Finset (Fin l)) → ℂ := fun x =>
  sixSig Φ₆ (Fin.append (fun i => x (Fin.natAdd 4 i)) (fun i => x (Fin.castAdd 2 i)))

/-- The corner of the outermost circle with its arc: `(ω', ξ, θ)`. -/
def lastSig (n : ℕ) : (Fin (5 + 1) → Finset (Fin l)) → ℂ := fun x =>
  ∑ z : Fin 1 → Finset (Fin l),
    sixRot Φ₆ (Fin.append (m := 5) (n := 1) (fun i : Fin 5 => x (Fin.castAdd 1 i)) z) *
    arcSig Θ Φ₂ n (Fin.append (revBlocks z) (fun i : Fin 1 => x (Fin.natAdd 5 i)))

/-- One edge joined to the first block, the free end moved to the last place. -/
def attachEdge (r : ℕ) (G : (Fin (r + 1) → Finset (Fin l)) → ℂ) :
    (Fin (r + 1) → Finset (Fin l)) → ℂ := fun y =>
  (fun x : Fin (1 + r) → Finset (Fin l) => ∑ z : Fin 1 → Finset (Fin l),
    thetaSig Θ (Fin.append (fun i => x (Fin.castAdd r i)) z) *
      (fun x : Fin (1 + r) → Finset (Fin l) => G (fun i => x (Fin.cast (Nat.add_comm r 1) i)))
        (Fin.append (revBlocks z) (fun i => x (Fin.natAdd 1 i))))
  (Fin.append (fun i => y (Fin.natAdd r i)) (fun i => y (Fin.castAdd 1 i)))

/-- A middle corner with its arc and the four edges to the previous circle:
`(v, ξ, ω, θ)`. -/
def nextMid (n : ℕ) : (Fin (4 + 6) → Finset (Fin l)) → ℂ := fun x =>
  attachEdge Θ 9 (attachEdge Θ 9 (attachEdge Θ 9 (attachEdge Θ 9 (midSig Θ Φ₂ Φ₁₀ n))))
    (Fin.append (m := 6) (n := 4) (fun i : Fin 6 => x (Fin.natAdd 4 i)) (fun i : Fin 4 => x (Fin.castAdd 6 i)))

/-- The outermost corner with its arc and the four edges to the previous circle:
`(v, ξ, θ)`. -/
def nextLast (n : ℕ) : (Fin (4 + 2) → Finset (Fin l)) → ℂ := fun x =>
  attachEdge Θ 5 (attachEdge Θ 5 (attachEdge Θ 5 (attachEdge Θ 5 (lastSig Θ Φ₂ Φ₆ n))))
    (Fin.append (m := 2) (n := 4) (fun i : Fin 2 => x (Fin.natAdd 4 i)) (fun i : Fin 4 => x (Fin.castAdd 2 i)))

variable {Θ Φ₂ Φ₆ Φ₁₀}

section MGI

theorem firstSig_mgi (hΘ : CaiFuMatchgateIdentities Θ) (hΦ₂ : CaiFuMatchgateIdentities Φ₂) (hΦ₆ : CaiFuMatchgateIdentities Φ₆) (n : ℕ) : BlockMGI (firstSig Θ Φ₂ Φ₆ n) :=
  (sixSig_mgi hΦ₆).join (A := 5) (S := 1) (B := 1) (arcSig_mgi hΘ hΦ₂ n)

theorem midSig_mgi (hΘ : CaiFuMatchgateIdentities Θ) (hΦ₂ : CaiFuMatchgateIdentities Φ₂) (hΦ₁₀ : CaiFuMatchgateIdentities Φ₁₀) (n : ℕ) : BlockMGI (midSig Θ Φ₂ Φ₁₀ n) :=
  ((tenSig_mgi hΦ₁₀).swap (A := 6) (B := 4)).join (A := 9) (S := 1) (B := 1)
    (arcSig_mgi hΘ hΦ₂ n)

theorem lastSig_mgi (hΘ : CaiFuMatchgateIdentities Θ) (hΦ₂ : CaiFuMatchgateIdentities Φ₂) (hΦ₆ : CaiFuMatchgateIdentities Φ₆) (n : ℕ) : BlockMGI (lastSig Θ Φ₂ Φ₆ n) :=
  ((sixSig_mgi hΦ₆).swap (A := 2) (B := 4)).join (A := 5) (S := 1) (B := 1)
    (arcSig_mgi hΘ hΦ₂ n)

theorem attachEdge_mgi (hΘ : CaiFuMatchgateIdentities Θ) (r : ℕ) {G : (Fin (r + 1) → Finset (Fin l)) → ℂ} (hG : BlockMGI G) :
    BlockMGI (attachEdge Θ r G) :=
  ((thetaSig_mgi hΘ).join (A := 1) (S := 1) (B := r) (hG.cast (Nat.add_comm r 1))).swap

theorem nextMid_mgi (hΘ : CaiFuMatchgateIdentities Θ) (hΦ₂ : CaiFuMatchgateIdentities Φ₂) (hΦ₁₀ : CaiFuMatchgateIdentities Φ₁₀) (n : ℕ) : BlockMGI (nextMid Θ Φ₂ Φ₁₀ n) :=
  (attachEdge_mgi hΘ 9 (attachEdge_mgi hΘ 9 (attachEdge_mgi hΘ 9 (attachEdge_mgi hΘ 9
    (midSig_mgi hΘ hΦ₂ hΦ₁₀ n))))).swap (A := 6) (B := 4)

theorem nextLast_mgi (hΘ : CaiFuMatchgateIdentities Θ) (hΦ₂ : CaiFuMatchgateIdentities Φ₂) (hΦ₆ : CaiFuMatchgateIdentities Φ₆) (n : ℕ) : BlockMGI (nextLast Θ Φ₂ Φ₆ n) :=
  (attachEdge_mgi hΘ 5 (attachEdge_mgi hΘ 5 (attachEdge_mgi hΘ 5 (attachEdge_mgi hΘ 5
    (lastSig_mgi hΘ hΦ₂ hΦ₆ n))))).swap (A := 2) (B := 4)

end MGI

/-! ### Values -/

theorem firstSig_apply (n : ℕ) (x : Fin 6 → Finset (Fin l)) :
    firstSig Θ Φ₂ Φ₆ n x = ∑ η, Φ₆ (blockSet 6 l ![x 0, x 1, x 2, x 3, x 4, η]) *
      arcMatrix l false Θ Φ₂ n η (revSet l (x 5)) := by
  simp only [firstSig, sum_fin_one]
  refine sum_congr rfl fun η _ => ?_
  congr 1
  · simp only [sixSig]
    congr 2
    funext i
    fin_cases i <;> rfl
  · simp only [arcSig, append_apply_dite, revBlocks]
    simp [revSet_revSet]

theorem midSig_apply (n : ℕ) (x : Fin 10 → Finset (Fin l)) :
    midSig Θ Φ₂ Φ₁₀ n x = ∑ η,
      Φ₁₀ (blockSet 10 l ![x 4, x 5, x 6, x 7, x 8, η, x 0, x 1, x 2, x 3]) *
      arcMatrix l false Θ Φ₂ n η (revSet l (x 9)) := by
  simp only [midSig, sum_fin_one]
  refine sum_congr rfl fun η _ => ?_
  congr 1
  · simp only [tenRot, tenSig]
    congr 2
    funext i
    fin_cases i <;> rfl
  · simp only [arcSig, append_apply_dite, revBlocks]
    simp [revSet_revSet]

theorem lastSig_apply (n : ℕ) (x : Fin 6 → Finset (Fin l)) :
    lastSig Θ Φ₂ Φ₆ n x = ∑ η, Φ₆ (blockSet 6 l ![x 4, η, x 0, x 1, x 2, x 3]) *
      arcMatrix l false Θ Φ₂ n η (revSet l (x 5)) := by
  simp only [lastSig, sum_fin_one]
  refine sum_congr rfl fun η _ => ?_
  congr 1
  · simp only [sixRot, sixSig]
    congr 2
    funext i
    fin_cases i <;> rfl
  · simp only [arcSig, append_apply_dite, revBlocks]
    simp [revSet_revSet]

theorem attachEdge_apply (r : ℕ) (G : (Fin (r + 1) → Finset (Fin l)) → ℂ)
    (y : Fin (r + 1) → Finset (Fin l)) :
    attachEdge Θ r G y = ∑ w, twoBlockValue l Θ (y (Fin.last r)) w *
      G (fun i => if _h : (i : ℕ) = 0 then revSet l w else y ⟨i - 1, by omega⟩) := by
  simp only [attachEdge, sum_fin_one]
  refine sum_congr rfl fun w _ => ?_
  congr 2
  tuple_eq

theorem nextMid_apply (n : ℕ) (z ω : Fin 4 → Finset (Fin l)) (ξ θ : Finset (Fin l)) :
    nextMid Θ Φ₂ Φ₁₀ n (Fin.append (revBlocks z) (pack (fun _ : Fin 1 => ξ) ω (fun _ => θ))) =
      ∑ u : Fin 4 → Finset (Fin l), edgeBundle Θ z u * ∑ η,
        Φ₁₀ (blockSet 10 l ![ξ, ω 0, ω 1, ω 2, ω 3, η, u 0, u 1, u 2, u 3]) *
        arcMatrix l false Θ Φ₂ n η (revSet l θ) := by
  simp only [nextMid, attachEdge_apply, midSig_apply]
  rw [sum_fin_four_rev]
  simp only [Finset.mul_sum]
  conv_rhs => rw [← (revEquiv l).sum_comp]
  refine sum_congr rfl fun w3 _ => ?_
  conv_rhs => rw [← (revEquiv l).sum_comp]
  refine sum_congr rfl fun w2 _ => ?_
  conv_rhs => rw [← (revEquiv l).sum_comp]
  refine sum_congr rfl fun w1 _ => ?_
  conv_rhs => rw [← (revEquiv l).sum_comp]
  refine sum_congr rfl fun w0 _ => ?_
  refine sum_congr rfl fun η _ => ?_
  simp [edgeBundle, Fin.prod_univ_four, edgeMatrix, facing, revEquiv, revSet_revSet,
    append_apply_dite, pack, revBlocks]
  ring

theorem nextLast_apply (n : ℕ) (z : Fin 4 → Finset (Fin l)) (ω : Fin 0 → Finset (Fin l))
    (ξ θ : Finset (Fin l)) :
    nextLast Θ Φ₂ Φ₆ n (Fin.append (revBlocks z) (pack (fun _ : Fin 1 => ξ) ω (fun _ => θ))) =
      ∑ u : Fin 4 → Finset (Fin l), edgeBundle Θ z u * ∑ η,
        Φ₆ (blockSet 6 l ![ξ, η, u 0, u 1, u 2, u 3]) *
        arcMatrix l false Θ Φ₂ n η (revSet l θ) := by
  simp only [nextLast, attachEdge_apply, lastSig_apply]
  rw [sum_fin_four_rev]
  simp only [Finset.mul_sum]
  conv_rhs => rw [← (revEquiv l).sum_comp]
  refine sum_congr rfl fun w3 _ => ?_
  conv_rhs => rw [← (revEquiv l).sum_comp]
  refine sum_congr rfl fun w2 _ => ?_
  conv_rhs => rw [← (revEquiv l).sum_comp]
  refine sum_congr rfl fun w1 _ => ?_
  conv_rhs => rw [← (revEquiv l).sum_comp]
  refine sum_congr rfl fun w0 _ => ?_
  refine sum_congr rfl fun η _ => ?_
  simp [edgeBundle, Fin.prod_univ_four, edgeMatrix, facing, revEquiv, revSet_revSet,
    append_apply_dite, pack, revBlocks]
  ring

/-! ### The ladder of Step 1 -/

/-- One step of the ladder: the next corner joined along the four edges. The blocks of `Γ` are
`ξ_1, …, ξ_{s+1}, ω, θ_{s+1}, …, θ_1`; those of `N` are `v, ξ, ω', θ`. -/
def ladderStep {s b : ℕ} (Γ : (Fin ((s + 1) + 4 + (s + 1)) → Finset (Fin l)) → ℂ)
    (N : (Fin (4 + (1 + b + 1)) → Finset (Fin l)) → ℂ) :
    (Fin ((s + 2) + b + (s + 2)) → Finset (Fin l)) → ℂ :=
  fun x6 => (fun x5 : Fin (((s + 1) + (1 + b + 1)) + (s + 1)) → Finset (Fin l) =>
    (fun x4 : Fin ((s + 1) + ((s + 1) + (1 + b + 1))) → Finset (Fin l) =>
      (fun x3 : Fin (((s + 1) + (s + 1)) + (1 + b + 1)) → Finset (Fin l) =>
        ∑ z : Fin 4 → Finset (Fin l),
          (fun x2 : Fin (((s + 1) + (s + 1)) + 4) → Finset (Fin l) =>
            (fun x1 : Fin ((s + 1) + ((s + 1) + 4)) → Finset (Fin l) =>
              Γ (Fin.append (fun i => x1 (Fin.natAdd (s + 1) i))
                (fun i => x1 (Fin.castAdd ((s + 1) + 4) i))))
            (fun i => x2 (Fin.cast (by omega) i)))
          (Fin.append (fun i => x3 (Fin.castAdd (1 + b + 1) i)) z) *
          N (Fin.append (revBlocks z) (fun i => x3 (Fin.natAdd ((s + 1) + (s + 1)) i))))
      (fun i => x4 (Fin.cast (by omega) i)))
    (Fin.append (fun i => x5 (Fin.natAdd ((s + 1) + (1 + b + 1)) i))
      (fun i => x5 (Fin.castAdd (s + 1) i))))
  (fun i => x6 (Fin.cast (by omega) i))

theorem ladderStep_mgi {s b : ℕ} {Γ : (Fin ((s + 1) + 4 + (s + 1)) → Finset (Fin l)) → ℂ}
    {N : (Fin (4 + (1 + b + 1)) → Finset (Fin l)) → ℂ} (hΓ : BlockMGI Γ) (hN : BlockMGI N) :
    BlockMGI (ladderStep Γ N) :=
  ((((hΓ.swap.cast (by omega)).join hN).cast (by omega)).swap).cast (by omega)

theorem ladderStep_apply {s b : ℕ} (Γ : (Fin ((s + 1) + 4 + (s + 1)) → Finset (Fin l)) → ℂ)
    (N : (Fin (4 + (1 + b + 1)) → Finset (Fin l)) → ℂ) (ξ θ : Fin (s + 2) → Finset (Fin l))
    (ω : Fin b → Finset (Fin l)) :
    ladderStep Γ N (pack ξ ω θ) = ∑ z : Fin 4 → Finset (Fin l),
      Γ (pack (fun i => ξ (Fin.castSucc i)) z (fun i => θ (Fin.castSucc i))) *
      N (Fin.append (revBlocks z)
        (pack (fun _ : Fin 1 => ξ (Fin.last (s + 1))) ω (fun _ => θ (Fin.last (s + 1))))) := by
  simp only [ladderStep]
  refine sum_congr rfl fun z _ => ?_
  congr 1
  · congr 1
    simp only [pack]
    tuple_eq
  · congr 1
    simp only [pack]
    tuple_eq

variable (Θ Φ₂ Φ₆ Φ₁₀)

/-- The ladder `Γ_{s+1}` of the corners `0, …, s`: blocks `ξ, ω_s, θ` (reversed). -/
def ladder (n : ℕ → ℕ) : (s : ℕ) → (Fin ((s + 1) + 4 + (s + 1)) → Finset (Fin l)) → ℂ
  | 0 => firstSig Θ Φ₂ Φ₆ (n 0)
  | s + 1 => ladderStep (b := 4) (ladder n s) (nextMid Θ Φ₂ Φ₁₀ (n (s + 1)))

/-- `Γ_K` for `K = t + 2`: the blocks `ξ_1, …, ξ_K, θ_K, …, θ_1`. -/
def ladderFinal (n : ℕ → ℕ) (t : ℕ) : (Fin ((t + 2) + (t + 2)) → Finset (Fin l)) → ℂ :=
  fun x => ladderStep (b := 0) (ladder Θ Φ₂ Φ₆ Φ₁₀ n t) (nextLast Θ Φ₂ Φ₆ (n (t + 1)))
    (fun i => x (Fin.cast (by omega) i))

/-- A corner of the inner circles: `Φ₆(ξ, ω, η)` innermost, `Φ₁₀(ξ, ω, η, ω')` otherwise. -/
def innerCorner (a : ℕ) (ξ η : Finset (Fin l)) (ω ω' : Fin 4 → Finset (Fin l)) : ℂ :=
  if a = 0 then Φ₆ (blockSet 6 l ![ξ, ω 0, ω 1, ω 2, ω 3, η])
  else Φ₁₀ (blockSet 10 l ![ξ, ω 0, ω 1, ω 2, ω 3, η, ω' 0, ω' 1, ω' 2, ω' 3])

/-- The corners `0, …, s` with the edges between them and their arcs, `ω_s = z` free. -/
def prefixSum (n : ℕ → ℕ) (s : ℕ) (ξ θ : Fin (s + 1) → Finset (Fin l))
    (z : Fin 4 → Finset (Fin l)) : ℂ :=
  ∑ η : Fin (s + 1) → Finset (Fin l), ∑ Ω : Fin s → Fin 4 → Finset (Fin l),
    ∑ U : Fin s → Fin 4 → Finset (Fin l),
      (∏ a : Fin (s + 1), innerCorner Φ₆ Φ₁₀ a (ξ a) (η a) (Fin.snoc (α := fun _ => Fin 4 → Finset (Fin l)) Ω z a)
        (if h : 0 < (a : ℕ) then U ⟨a - 1, by omega⟩ else fun _ => ∅)) *
      (∏ b : Fin s, edgeBundle Θ (Ω b) (U b)) *
      ∏ a : Fin (s + 1), arcMatrix l false Θ Φ₂ (n a) (η a) (revSet l (θ a))

/-- The corners `0, …, s` and a last corner `C`, with the edges between them and the arcs. -/
def chainSum (n : ℕ → ℕ) (s : ℕ)
    (C : Finset (Fin l) → Finset (Fin l) → (Fin 4 → Finset (Fin l)) → (Fin 4 → Finset (Fin l)) → ℂ)
    (ξ θ : Fin (s + 2) → Finset (Fin l)) (w : Fin 4 → Finset (Fin l)) : ℂ :=
  ∑ η : Fin (s + 2) → Finset (Fin l), ∑ Ω : Fin (s + 1) → Fin 4 → Finset (Fin l),
    ∑ U : Fin (s + 1) → Fin 4 → Finset (Fin l),
      (∏ a : Fin (s + 1), innerCorner Φ₆ Φ₁₀ a (ξ a.castSucc) (η a.castSucc) (Ω a)
        (if h : 0 < (a : ℕ) then U ⟨a - 1, by omega⟩ else fun _ => ∅)) *
      C (ξ (Fin.last _)) (η (Fin.last _)) w (U (Fin.last _)) *
      (∏ b : Fin (s + 1), edgeBundle Θ (Ω b) (U b)) *
      ∏ a : Fin (s + 2), arcMatrix l false Θ Φ₂ (n a) (η a) (revSet l (θ a))

variable {Θ Φ₂ Φ₆ Φ₁₀}

theorem snoc_mk_of_lt {X : Type} {s : ℕ} (f : Fin s → X) (x : X) (k : ℕ) (hk : k < s) :
    (Fin.snoc (α := fun _ => X) f x ⟨k, by omega⟩ : X) = f ⟨k, hk⟩ := by
  rw [show (⟨k, by omega⟩ : Fin (s + 1)) = Fin.castSucc ⟨k, hk⟩ from rfl, Fin.snoc_castSucc]

/-- The variables of a chain: the last ones apart. -/
def chainEquiv (s : ℕ) :
    (Fin (s + 2) → Finset (Fin l)) × (Fin (s + 1) → Fin 4 → Finset (Fin l)) ×
      (Fin (s + 1) → Fin 4 → Finset (Fin l)) ≃
    (Fin 4 → Finset (Fin l)) × (Fin 4 → Finset (Fin l)) × Finset (Fin l) ×
      (Fin (s + 1) → Finset (Fin l)) × (Fin s → Fin 4 → Finset (Fin l)) ×
      (Fin s → Fin 4 → Finset (Fin l)) where
  toFun p := (p.2.1 (Fin.last s), p.2.2 (Fin.last s), p.1 (Fin.last (s + 1)), Fin.init p.1,
    Fin.init p.2.1, Fin.init p.2.2)
  invFun q := (Fin.snoc (α := fun _ => Finset (Fin l)) q.2.2.2.1 q.2.2.1,
    Fin.snoc (α := fun _ => Fin 4 → Finset (Fin l)) q.2.2.2.2.1 q.1,
    Fin.snoc (α := fun _ => Fin 4 → Finset (Fin l)) q.2.2.2.2.2 q.2.1)
  left_inv p := by simp
  right_inv q := by simp

/-- **Splitting off the last corner.** -/
theorem chainSum_eq (n : ℕ → ℕ) (s : ℕ)
    (C : Finset (Fin l) → Finset (Fin l) → (Fin 4 → Finset (Fin l)) → (Fin 4 → Finset (Fin l)) → ℂ)
    (ξ θ : Fin (s + 2) → Finset (Fin l)) (w : Fin 4 → Finset (Fin l)) :
    chainSum Θ Φ₂ Φ₆ Φ₁₀ n s C ξ θ w = ∑ z, prefixSum Θ Φ₂ Φ₆ Φ₁₀ n s (Fin.init ξ) (Fin.init θ) z *
      ∑ u, edgeBundle Θ z u * ∑ η, C (ξ (Fin.last _)) η w u *
        arcMatrix l false Θ Φ₂ (n (s + 1)) η (revSet l (θ (Fin.last _))) := by
  simp only [chainSum, prefixSum, Finset.sum_mul, Finset.mul_sum]
  simp only [← Fintype.sum_prod_type' (γ := ℂ)]
  refine Fintype.sum_equiv (chainEquiv (l := l) s) _ _ fun p => ?_
  obtain ⟨η, Ω, U⟩ := p
  simp only [chainEquiv, Equiv.coe_fn_mk]
  rw [Fin.prod_univ_castSucc (fun b => edgeBundle Θ (Ω b) (U b)),
    Fin.prod_univ_castSucc (fun a => arcMatrix l false Θ Φ₂ (n a) (η a) (revSet l (θ a)))]
  have hc : ∀ a : Fin (s + 1),
      innerCorner Φ₆ Φ₁₀ a (ξ a.castSucc) (η a.castSucc) (Ω a)
        (if h : 0 < (a : ℕ) then U ⟨a - 1, by omega⟩ else fun _ => ∅) =
      innerCorner Φ₆ Φ₁₀ a (Fin.init ξ a) (Fin.init η a) (Fin.snoc (α := fun _ => Fin 4 → Finset (Fin l)) (Fin.init Ω) (Ω (Fin.last s)) a)
        (if h : 0 < (a : ℕ) then Fin.init U ⟨a - 1, by omega⟩ else fun _ => ∅) := by
    intro a
    rw [Fin.snoc_init_self]
    rfl
  simp only [hc, Fin.val_castSucc, Fin.val_last]
  simp only [Fin.init]
  ring

variable (Φ₆ Φ₁₀) in
/-- A middle corner as the last corner of a chain. -/
def midCorner (ξ η : Finset (Fin l)) (w u : Fin 4 → Finset (Fin l)) : ℂ :=
  Φ₁₀ (blockSet 10 l ![ξ, w 0, w 1, w 2, w 3, η, u 0, u 1, u 2, u 3])

variable (Φ₆) in
/-- The outermost corner as the last corner of a chain. -/
def outerCorner (ξ η : Finset (Fin l)) (_w u : Fin 4 → Finset (Fin l)) : ℂ :=
  Φ₆ (blockSet 6 l ![ξ, η, u 0, u 1, u 2, u 3])

theorem prefixSum_zero (n : ℕ → ℕ) (ξ θ : Fin 1 → Finset (Fin l)) (z : Fin 4 → Finset (Fin l)) :
    prefixSum Θ Φ₂ Φ₆ Φ₁₀ n 0 ξ θ z = ∑ η, Φ₆ (blockSet 6 l ![ξ 0, z 0, z 1, z 2, z 3, η]) *
      arcMatrix l false Θ Φ₂ (n 0) η (revSet l (θ 0)) := by
  simp only [prefixSum, Fintype.sum_unique, Finset.univ_eq_empty,
    Finset.prod_empty, mul_one]
  rw [sum_fin_one]
  refine sum_congr rfl fun η _ => ?_
  simp only [Fin.prod_univ_succ, Fin.prod_univ_zero, mul_one, innerCorner, Fin.val_zero, ite_true]
  simp [Fin.snoc]

theorem prefixSum_succ (n : ℕ → ℕ) (s : ℕ) (ξ θ : Fin (s + 2) → Finset (Fin l))
    (w : Fin 4 → Finset (Fin l)) :
    prefixSum Θ Φ₂ Φ₆ Φ₁₀ n (s + 1) ξ θ w = chainSum Θ Φ₂ Φ₆ Φ₁₀ n s (midCorner Φ₁₀) ξ θ w := by
  simp only [prefixSum, chainSum]
  refine sum_congr rfl fun η _ => sum_congr rfl fun Ω _ => sum_congr rfl fun U _ => ?_
  rw [Fin.prod_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last, Fin.val_castSucc, Fin.val_last]
  have hlast : innerCorner Φ₆ Φ₁₀ (s + 1) (ξ (Fin.last (s + 1))) (η (Fin.last (s + 1))) w
      (if h : 0 < s + 1 then U ⟨s + 1 - 1, by omega⟩ else fun _ => ∅) =
      midCorner Φ₁₀ (ξ (Fin.last (s + 1))) (η (Fin.last (s + 1))) w (U (Fin.last s)) := by
    simp only [innerCorner, Nat.add_one_ne_zero, ite_false, midCorner, Nat.add_sub_cancel,
      Nat.zero_lt_succ, dite_true]
    rfl
  rw [hlast]

theorem ladder_mgi (hΘ : CaiFuMatchgateIdentities Θ) (hΦ₂ : CaiFuMatchgateIdentities Φ₂)
    (hΦ₆ : CaiFuMatchgateIdentities Φ₆) (hΦ₁₀ : CaiFuMatchgateIdentities Φ₁₀) (n : ℕ → ℕ) :
    ∀ s, BlockMGI (ladder Θ Φ₂ Φ₆ Φ₁₀ n s)
  | 0 => firstSig_mgi hΘ hΦ₂ hΦ₆ (n 0)
  | s + 1 => ladderStep_mgi (ladder_mgi hΘ hΦ₂ hΦ₆ hΦ₁₀ n s) (nextMid_mgi hΘ hΦ₂ hΦ₁₀ (n (s + 1)))

theorem ladderFinal_mgi (hΘ : CaiFuMatchgateIdentities Θ) (hΦ₂ : CaiFuMatchgateIdentities Φ₂)
    (hΦ₆ : CaiFuMatchgateIdentities Φ₆) (hΦ₁₀ : CaiFuMatchgateIdentities Φ₁₀) (n : ℕ → ℕ)
    (t : ℕ) : BlockMGI (ladderFinal Θ Φ₂ Φ₆ Φ₁₀ n t) :=
  (ladderStep_mgi (ladder_mgi hΘ hΦ₂ hΦ₆ hΦ₁₀ n t) (nextLast_mgi hΘ hΦ₂ hΦ₆ (n (t + 1)))).cast
    (by omega)

theorem ladder_apply (n : ℕ → ℕ) :
    ∀ (s : ℕ) (ξ θ : Fin (s + 1) → Finset (Fin l)) (z : Fin 4 → Finset (Fin l)),
      ladder Θ Φ₂ Φ₆ Φ₁₀ n s (pack ξ z θ) = prefixSum Θ Φ₂ Φ₆ Φ₁₀ n s ξ θ z
  | 0, ξ, θ, z => by
    rw [prefixSum_zero]
    simp only [ladder]
    rw [firstSig_apply]
    rfl
  | s + 1, ξ, θ, w => by
    simp only [ladder]
    rw [ladderStep_apply, prefixSum_succ, chainSum_eq]
    refine sum_congr rfl fun z _ => ?_
    rw [ladder_apply n s, nextMid_apply]
    rfl

theorem ladderFinal_apply (n : ℕ → ℕ) (t : ℕ) (ξ ξ' : Fin (t + 2) → Finset (Fin l)) :
    ladderFinal Θ Φ₂ Φ₆ Φ₁₀ n t (Fin.append ξ (revBlocks ξ')) =
      chainSum Θ Φ₂ Φ₆ Φ₁₀ n t (outerCorner Φ₆) ξ (fun a => revSet l (ξ' a)) (fun _ => ∅) := by
  have e : (fun i => Fin.append ξ (revBlocks ξ') (Fin.cast (by omega) i)) =
      pack (b := 0) ξ Fin.elim0 (fun a => revSet l (ξ' a)) := by
    simp only [pack]
    tuple_eq
  simp only [ladderFinal]
  rw [e, ladderStep_apply, chainSum_eq]
  refine sum_congr rfl fun z _ => ?_
  rw [ladder_apply, nextLast_apply]
  rfl

end SectorLadder

open SectorLadder

/-! ## Step 1: the matrix of a sector belongs to the class `(46.class)` -/

section Membership

variable {l : ℕ} {Θ Φ₂ : Finset (Fin (2 * l)) → ℂ} {Φ₆ : Finset (Fin (6 * l)) → ℂ}
  {Φ₁₀ : Finset (Fin (10 * l)) → ℂ}

theorem cornerValue_inner {t a : ℕ} (ha : a < t + 1) (ξ η : Finset (Fin l))
    (ω ω' : Fin 4 → Finset (Fin l)) :
    cornerValue l Φ₂ Φ₆ Φ₁₀ (t + 2) a ξ η ω ω' = innerCorner Φ₆ Φ₁₀ a ξ η ω ω' := by
  simp only [cornerValue, innerCorner]
  split_ifs <;> first | rfl | omega

theorem cornerValue_outer (t : ℕ) (ξ η : Finset (Fin l)) (ω ω' : Fin 4 → Finset (Fin l)) :
    cornerValue l Φ₂ Φ₆ Φ₁₀ (t + 2) (t + 1) ξ η ω ω' = outerCorner Φ₆ ξ η ω ω' := by
  unfold cornerValue outerCorner
  have h1 : ¬ (t + 2 = 1) := by omega
  have h2 : ¬ (t + 1 = 0) := by omega
  simp only [h1, h2, ↓reduceIte]

/-- The printed matrix of a sector (plane joining) is the chain of its corners. -/
theorem sectorMatrix_eq_chainSum (t : ℕ) (n : Fin (t + 2) → ℕ)
    (ξ ξ' : Fin (t + 2) → Finset (Fin l)) :
    sectorMatrix l false Θ Φ₂ Φ₆ Φ₁₀ (t + 2) n ξ ξ' =
      chainSum Θ Φ₂ Φ₆ Φ₁₀ (fun a => if h : a < t + 2 then n ⟨a, h⟩ else 0) t (outerCorner Φ₆) ξ
        (fun a => revSet l (ξ' a)) (fun _ => ∅) := by
  simp only [sectorMatrix, chainSum, Matrix.of_apply]
  refine sum_congr rfl fun η _ => sum_congr rfl fun ω _ => sum_congr rfl fun ω' _ => ?_
  rw [Fin.prod_univ_castSucc]
  have hin : ∀ a : Fin (t + 1),
      cornerValue l Φ₂ Φ₆ Φ₁₀ (t + 2) (a.castSucc : ℕ) (ξ a.castSucc) (η a.castSucc)
        (linkUp l ω a.castSucc) (linkDown l ω' a.castSucc) =
      innerCorner Φ₆ Φ₁₀ a (ξ a.castSucc) (η a.castSucc) (ω a)
        (if h : 0 < (a : ℕ) then ω' ⟨a - 1, by omega⟩ else fun _ => ∅) := by
    intro a
    rw [Fin.val_castSucc, cornerValue_inner a.isLt]
    simp only [linkUp, linkDown, Fin.val_castSucc]
    simp only [show (a : ℕ) < t + 2 - 1 by omega, ↓reduceDIte]
    rfl
  have hout : cornerValue l Φ₂ Φ₆ Φ₁₀ (t + 2) (Fin.last (t + 1) : ℕ) (ξ (Fin.last (t + 1)))
      (η (Fin.last (t + 1))) (linkUp l ω (Fin.last (t + 1))) (linkDown l ω' (Fin.last (t + 1))) =
      outerCorner Φ₆ (ξ (Fin.last (t + 1))) (η (Fin.last (t + 1))) (fun _ => ∅) (ω' (Fin.last t)) := by
    rw [Fin.val_last, cornerValue_outer]
    simp only [outerCorner, linkDown, Fin.val_last]
    simp only [show 0 < t + 1 by omega, ↓reduceDIte]
    rfl
  simp only [hin, hout, revSet_revSet, Fin.is_lt, dite_true, Fin.eta]
  rfl

/-- **Step 1** for `K ≥ 2` circles: the matrix `E(n)`, its rows and columns read as strings of
`K l` bits, belongs to the class `(46.class)` at width `K l`, for either joining. -/
theorem sectorMatrix_mem (direct : Bool) (hΘ : CaiFuMatchgateIdentities Θ)
    (hΦ₂ : CaiFuMatchgateIdentities Φ₂) (hΦ₆ : CaiFuMatchgateIdentities Φ₆)
    (hΦ₁₀ : CaiFuMatchgateIdentities Φ₁₀) (t : ℕ) (n : Fin (t + 2) → ℕ) :
    ∃ M ∈ matchgateClass ((t + 2) * l), ∀ ξ ξ',
      M (blockSet (t + 2) l ξ) (blockSet (t + 2) l ξ') =
        sectorMatrix l direct Θ Φ₂ Φ₆ Φ₁₀ (t + 2) n ξ ξ' := by
  have plane : ∀ {Θ' : Finset (Fin (2 * l)) → ℂ}, CaiFuMatchgateIdentities Θ' →
      ∃ M ∈ matchgateClass ((t + 2) * l), ∀ ξ ξ',
        M (blockSet (t + 2) l ξ) (blockSet (t + 2) l ξ') =
          sectorMatrix l false Θ' Φ₂ Φ₆ Φ₁₀ (t + 2) n ξ ξ' := by
    intro Θ' hΘ'
    obtain ⟨M, hM, hv⟩ := (ladderFinal_mgi hΘ' hΦ₂ hΦ₆ hΦ₁₀
      (fun a => if h : a < t + 2 then n ⟨a, h⟩ else 0) t).gammaMatrix_mem
    exact ⟨M, hM, fun ξ ξ' => by rw [hv, ladderFinal_apply, sectorMatrix_eq_chainSum]⟩
  cases direct
  · exact plane hΘ
  · simp only [sectorMatrix_direct]
    exact plane (caiFu_revConj hΘ)

end Membership

/-- `E(n)` with its rows and columns read as strings of `K l` bits. -/
def sectorTransfer (l : ℕ) (direct : Bool) (Θ Φ₂ : Finset (Fin (2 * l)) → ℂ)
    (Φ₆ : Finset (Fin (6 * l)) → ℂ) (Φ₁₀ : Finset (Fin (10 * l)) → ℂ) (K : ℕ) (n : Fin K → ℕ) :
    Matrix (Finset (Fin (K * l))) (Finset (Fin (K * l))) ℂ :=
  Matrix.reindex (blockStringEquiv K l) (blockStringEquiv K l)
    (sectorMatrix l direct Θ Φ₂ Φ₆ Φ₁₀ K n)

theorem sectorTransfer_mem {l : ℕ} {Θ Φ₂ : Finset (Fin (2 * l)) → ℂ}
    {Φ₆ : Finset (Fin (6 * l)) → ℂ} {Φ₁₀ : Finset (Fin (10 * l)) → ℂ} (direct : Bool)
    (hΘ : CaiFuMatchgateIdentities Θ) (hΦ₂ : CaiFuMatchgateIdentities Φ₂)
    (hΦ₆ : CaiFuMatchgateIdentities Φ₆) (hΦ₁₀ : CaiFuMatchgateIdentities Φ₁₀) {K : ℕ}
    (hK : 2 ≤ K) (n : Fin K → ℕ) :
    sectorTransfer l direct Θ Φ₂ Φ₆ Φ₁₀ K n ∈ matchgateClass (K * l) := by
  obtain ⟨t, rfl⟩ : ∃ t, K = t + 2 := ⟨K - 2, by omega⟩
  obtain ⟨M, hM, hv⟩ := sectorMatrix_mem direct hΘ hΦ₂ hΦ₆ hΦ₁₀ t n
  convert hM using 1
  ext S T
  rw [← blockSet_blockPart S, ← blockSet_blockPart T, hv]
  simp only [sectorTransfer, Matrix.reindex_apply, Matrix.submatrix_apply, blockStringEquiv,
    Equiv.coe_fn_symm_mk]
  congr 1 <;> exact funext (blockPart_blockSet _)

theorem trace_reindex_self {m n : Type} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (e : m ≃ n) (A : Matrix m m ℂ) : (Matrix.reindex e e A).trace = A.trace := by
  simp only [Matrix.trace, Matrix.diag, Matrix.reindex_apply, Matrix.submatrix_apply]
  exact e.symm.sum_comp (fun i => A i i)

theorem ofFn_get_map {α β : Type} (w : List α) (f : α → β) :
    List.ofFn (fun j => f (w.get j)) = w.map f := by
  induction w with
  | nil => rfl
  | cons x w ih =>
    rw [List.ofFn_succ, List.map_cons]
    congr 1

theorem count_eq_card_get {α : Type} [DecidableEq α] (w : List α) (a : α) :
    w.count a = (univ.filter fun j : Fin w.length => w.get j = a).card := by
  rw [Finset.card_filter]
  induction w with
  | nil => rfl
  | cons x w ih =>
    show _ = ∑ i : Fin (w.length + 1), (if (x :: w).get i = a then 1 else 0)
    rw [List.count_cons, Fin.sum_univ_succ, ih]
    simp only [List.length_cons, List.get_eq_getElem, Fin.val_zero, List.getElem_cons_zero,
      Fin.val_succ, List.getElem_cons_succ, beq_iff_eq]
    split_ifs with hx <;> simp [hx, add_comm]

/-! ## The corollary -/

/-- **A new Corollary of Section 46.4** (no linear combination of matchgate contractions for `C₈`
and for `bip(H₁₂^±)`). Let `h ≥ 1`, let `c_1, …, c_h` be complex numbers, let one of the two
joinings be fixed (`direct`), and for `g = 1, …, h` let `l_g ≥ 1` and let `Θ_g`, `Φ_{2,g}`,
`Φ_{6,g}` and `Φ_{10,g}` be functions of `2 l_g`, of `2 l_g`, of `6 l_g` and of `10 l_g` bits
that satisfy the matchgate identities (27.mgi), with the matrices `E_g(n)` of the sectors
(`sectorMatrix`, the display (46.sector)).
(i) For `K = 2·8^h + 1` there are an integer `p ≥ 1` and indices `i_1, …, i_p` in `{1, …, K}` with
`Σ_g c_g Tr(E_g(n_{K,i_1}) ⋯ E_g(n_{K,i_p})) ≠ Π_{a=1}^K Tr(C₈^{8p+p_a})`, where `p_a` is the
number of the `j` with `i_j = a`.
(ii) There are integers `K ≥ 1` and `p ≥ 1` with `Σ_g c_g Tr(E_g(2_K)^p) ≠ 2·12^K·48^{Kp}`. -/
theorem coro_no_matchgate_combinations (direct : Bool) {h : ℕ} (_hh : 1 ≤ h) (c : Fin h → ℂ)
    (l : Fin h → ℕ) (hl : ∀ g, 1 ≤ l g) (Θ Φ₂ : ∀ g, Finset (Fin (2 * l g)) → ℂ)
    (Φ₆ : ∀ g, Finset (Fin (6 * l g)) → ℂ) (Φ₁₀ : ∀ g, Finset (Fin (10 * l g)) → ℂ)
    (hΘ : ∀ g, CaiFuMatchgateIdentities (Θ g)) (hΦ₂ : ∀ g, CaiFuMatchgateIdentities (Φ₂ g))
    (hΦ₆ : ∀ g, CaiFuMatchgateIdentities (Φ₆ g)) (hΦ₁₀ : ∀ g, CaiFuMatchgateIdentities (Φ₁₀ g)) :
    (∃ p : ℕ, 1 ≤ p ∧ ∃ i : Fin p → Fin (2 * 8 ^ h + 1),
      ∑ g, c g * (List.ofFn fun j => sectorMatrix (l g) direct (Θ g) (Φ₂ g) (Φ₆ g) (Φ₁₀ g)
        (2 * 8 ^ h + 1) (sectorNine (2 * 8 ^ h + 1) (i j))).prod.trace ≠
      ∏ a, (c8Complex ^ (8 * p + (univ.filter fun j => i j = a).card)).trace) ∧
    (∃ K : ℕ, 1 ≤ K ∧ ∃ p : ℕ, 1 ≤ p ∧
      ∑ g, c g * ((sectorMatrix (l g) direct (Θ g) (Φ₂ g) (Φ₆ g) (Φ₁₀ g) K (sectorTwo K)) ^ p).trace ≠
        2 * 12 ^ K * 48 ^ (K * p)) := by
  constructor
  · set K := 2 * 8 ^ h + 1 with hK
    obtain ⟨w, hw, hne⟩ := Weighted.no_weighted_c8_raw (k := K) (by omega) c (fun g => K * l g)
      (fun g i => sectorTransfer (l g) direct (Θ g) (Φ₂ g) (Φ₆ g) (Φ₁₀ g) K (sectorNine K i))
      (fun g i => sectorTransfer_mem direct (hΘ g) (hΦ₂ g) (hΦ₆ g) (hΦ₁₀ g)
        (by have := Nat.one_le_pow h 8 (by norm_num); omega) _)
    refine ⟨w.length, List.length_pos_iff.mpr hw, w.get, fun he => hne ?_⟩
    rw [Weighted.rawRowTarget]
    simp only [count_eq_card_get]
    rw [← he]
    refine sum_congr rfl fun g _ => ?_
    congr 1
    rw [ofFn_get_map w (fun i => sectorMatrix (l g) direct (Θ g) (Φ₂ g) (Φ₆ g) (Φ₁₀ g) K
      (sectorNine K i)), ← trace_reindex_self (blockStringEquiv K (l g))]
    congr 1
    rw [← Matrix.coe_reindexAlgEquiv ℂ ℂ, map_list_prod, List.map_map]
    rfl
  · obtain ⟨k, hk, p, hp, hne⟩ := Weighted.no_weighted_bip_transfers c (fun k g => k * l g)
      (fun k hk g => Nat.mul_pos (by omega) (hl g))
      (fun k g => sectorTransfer (l g) direct (Θ g) (Φ₂ g) (Φ₆ g) (Φ₁₀ g) k (sectorTwo k))
      (fun k hk g => sectorTransfer_mem direct (hΘ g) (hΦ₂ g) (hΦ₆ g) (hΦ₁₀ g) hk _)
    refine ⟨k, by omega, p, by omega, fun he => hne ?_⟩
    rw [← pow_mul, ← he]
    refine sum_congr rfl fun g _ => ?_
    congr 1
    rw [sectorTransfer, ← Matrix.coe_reindexAlgEquiv ℂ ℂ, ← map_pow, Matrix.coe_reindexAlgEquiv,
      trace_reindex_self]

end SymPlGH.Paper.MatchgateCycles
