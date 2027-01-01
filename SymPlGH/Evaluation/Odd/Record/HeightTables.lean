module

public import SymPlGH.Evaluation.Odd.Record.HeightFamily
public import SymPlGH.Evaluation.Odd.Record.FibreRank

@[expose] public section

attribute [local simp] Function.swap

/-!
# The size of the tables of the tree of intervals

Theorem 15.20 (every saved basis column is one ambient projected coordinate, and every saved
*matrix element* is an ambient contraction between such columns, which gives polynomial height **directly**
for all these matrix elements, including ones at intermediate intervals), Section 15 (each space has
polynomial dimension), the proof of Lemma 15.24 (the rank bound).

The tables of a node are the blocks `(f_j^* X f_{j'})(t, t')` of its family `f` at its keys `X` (`semTab`). Their
encoded size is bounded by three polynomial quantities:

* the number of members: a family fixed by `𝔇` and linearly independent has at most `|R| · rank 𝔇` members
  (`card_le_mul_rank`), and `rank 𝔇 ≤ (2 (ℓ + 1)^d)^{|C|} · rank(L_e)` (`rank_stateMat_corner_poly`);
* the number of keys (a hypothesis of polynomial form);
* the coordinate bound of the entries, from those of the family (`FamBounded`) and of the keys (`OpBounded`), the
  conjugation acting by a fixed rational matrix (`entry_coordinateBound`).

`cap_of_nodes`: **there is `K` such that, whenever every table of a tree is the table of a node of length at most
`N` with these bounds, every table of the tree has encoded size at most `K (N + 1)^K`.** This is the size clause of
`JoinTreePrinter` with the cap `B = K (N + 1)^K`.
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH SymPlGH.Statement
open RecordDatum VerificationData JoinCore JoinProg
open scoped BigOperators

namespace Height

/-! ## The number of members of a family -/

/-- **A linearly independent family fixed by `Q` has at most `|k| · rank Q` members.** -/
theorem card_le_mul_rank {K : Type} [Field K] {m k : Type} [Fintype m] [DecidableEq m] [Fintype k] {n : ℕ}
    (Q : Matrix m m K) (f : Fin n → Matrix m k K) (hli : LinearIndependent K f) (hfix : ∀ s, Q * f s = f s) :
    n ≤ Fintype.card k * Q.rank := by
  classical
  let W := LinearMap.range Q.mulVecLin
  have hcol : ∀ s j, (fun i => f s i j) ∈ W := fun s j => ⟨fun i => f s i j, by
    funext i
    have := congrFun (congrFun (hfix s) i) j
    simpa [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.mul_apply] using this⟩
  let g : Fin n → (k → W) := fun s j => ⟨fun i => f s i j, hcol s j⟩
  let T : Matrix m k K →ₗ[K] (k → m → K) :=
    { toFun := fun X j i => X i j
      map_add' := fun X Y => rfl
      map_smul' := fun c X => rfl }
  have hT : LinearMap.ker T = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro X hX
    ext i j
    exact congrFun (congrFun hX j) i
  let Φ : (k → W) →ₗ[K] (k → m → K) := LinearMap.pi fun j => W.subtype ∘ₗ LinearMap.proj j
  have hg : LinearIndependent K g := by
    apply LinearIndependent.of_comp Φ
    have hcomp : Φ ∘ g = T ∘ f := by
      funext s
      rfl
    rw [hcomp]
    exact hli.map' T hT
  have hcard := hg.fintype_card_le_finrank
  rw [Fintype.card_fin, Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, smul_eq_mul] at hcard
  rw [← Matrix.finrank_range_mulVecLin]
  exact hcard

/-! ## The coordinate bound of an entry of a table -/

section Entry

variable (L : ExactFieldPresentation) (R : RecordDatum L)

/-- The denominator of the conjugation of the record field on rational coordinates. -/
abbrev conjDen : ℕ := commonDenominator (homValues (P := recPres L) R.conj)

/-- The numerator bound of the conjugation of the record field on rational coordinates. -/
abbrev conjNum : ℕ := commonNumeratorBound (homValues (P := recPres L) R.conj)

/-- **The base of the entry estimates**: at least `2`, dominating the structure constants, the conjugation, the
degree of the record field, the dimension of `R` and the letter dimensions (through `dmax`). -/
def entryBase (dmax : ℕ) : ℕ :=
  sDen (recPres L) + sNum (recPres L) + (recPres L).dimension + Fintype.card R.Reg + dmax + conjDen L R +
    conjNum L R + 2

variable {L R}

/-- **The coordinate bound of an entry of a table** `(R.adj f_j * X * f_{j'})(t, t')`. -/
theorem entry_coordinateBound {m : Type} [Fintype m] {Df Bf DX BX : ℕ}
    {a b : Matrix m (R.Reg × Unit) L.K} {X : Matrix m m L.K} (ha : MatBound (recPres L) Df Bf a)
    (hb : MatBound (recPres L) Df Bf b) (hX : MatBound (recPres L) DX BX X) (p q : R.Reg × Unit) :
    (recPres L).CoordinateBound (Df * conjDen L R * DX * sDen (recPres L) * Df * sDen (recPres L))
      (Fintype.card m * ((recPres L).dimension * (recPres L).dimension *
        (Fintype.card m * ((recPres L).dimension * (recPres L).dimension *
          ((recPres L).dimension * Bf * conjNum L R) * BX * sNum (recPres L))) * Bf * sNum (recPres L)))
      ((R.adj a * X * b) p q) :=
  (((MatBound.transpose_map (P := recPres L) R.conj ha).mul hX).mul hb).2 p q

end Entry

/-! ## Polynomial bookkeeping -/

/-- One level of a framed list: `2 (k (s + 1) + 1) ≤ (2 a (b + 1) + 2) Q^(e+f)`. -/
theorem list_level_le {Q a b e f k s : ℕ} (hQ : 1 ≤ Q) (hk : k ≤ a * Q ^ e) (hs : s ≤ b * Q ^ f) :
    2 * (k * (s + 1) + 1) ≤ (2 * a * (b + 1) + 2) * Q ^ (e + f) := by
  have hQe : 1 ≤ Q ^ e := Nat.one_le_pow _ _ hQ
  have hQf : 1 ≤ Q ^ f := Nat.one_le_pow _ _ hQ
  have h1 : s + 1 ≤ (b + 1) * Q ^ f := by nlinarith
  have h2 : k * (s + 1) ≤ a * (b + 1) * Q ^ (e + f) := by
    calc k * (s + 1) ≤ a * Q ^ e * ((b + 1) * Q ^ f) := Nat.mul_le_mul hk h1
      _ = a * (b + 1) * Q ^ (e + f) := by rw [pow_add]; ring
  have hQef : 1 ≤ Q ^ (e + f) := Nat.one_le_pow _ _ hQ
  nlinarith

/-- **The size of a nested block list** with `n` members, `c` line indices and entries of size at most `eb`. -/
theorem encBlk_size_le {K : Type} (E : BitEncoding K) {c n : ℕ} (B : Blocks K c n) (eb : ℕ)
    (h : ∀ j j' t t', E.size (B j j' t t') ≤ eb) :
    (listBitEncoding (listBitEncoding (listBitEncoding (listBitEncoding E)))).size (encBlk B) ≤
      2 * (n * (2 * (c * (2 * (n * (2 * (c * (eb + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) := by
  unfold encBlk
  refine (listBitEncoding_size_le _ _ _ fun v hv => ?_).trans (by rw [List.length_ofFn])
  obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hv
  refine (listBitEncoding_size_le _ _ _ fun v hv => ?_).trans (by rw [List.length_ofFn])
  obtain ⟨t, rfl⟩ := List.mem_ofFn.mp hv
  refine (listBitEncoding_size_le _ _ _ fun v hv => ?_).trans (by rw [List.length_ofFn])
  obtain ⟨j', rfl⟩ := List.mem_ofFn.mp hv
  refine (listBitEncoding_size_le _ _ _ fun v hv => ?_).trans (by rw [List.length_ofFn])
  obtain ⟨t', rfl⟩ := List.mem_ofFn.mp hv
  exact h j j' t t'

/-! ## The bound of a node -/

/-- **An operator with a coordinate bound of size at most `2^(Ko (ℓ + 1)³)`.** -/
def OpBounded {L : ExactFieldPresentation} (Ko ℓ : ℕ) {m n : Type} (X : Matrix m n L.K) : Prop :=
  ∃ D B : ℕ, MatBound (recPres L) D B X ∧ D ≤ 2 ^ (Ko * (ℓ + 1) ^ 3) ∧ B ≤ 2 ^ (Ko * (ℓ + 1) ^ 3)

/-- **A key of level `ℓ` is an operator of the cubic budget** when `5 · size M ≤ Ko`. -/
theorem KeyBounded.op_bounded {L : ExactFieldPresentation} {R : RecordDatum L} {D₀ B₀ T dmax Ko ℓ : ℕ}
    {m n : Type} {X : Matrix m n L.K} (h : KeyBounded D₀ B₀ T ℓ X)
    (hKo : 5 * Nat.size (heightBase L R D₀ B₀ T dmax) ≤ Ko) : OpBounded Ko ℓ X := by
  set M := heightBase L R D₀ B₀ T dmax
  have hcube : ℓ ≤ (ℓ + 1) ^ 3 := (Nat.le_succ ℓ).trans (Nat.le_self_pow (by norm_num) _)
  have h5 : Nat.size M * (5 * ℓ) ≤ Ko * (ℓ + 1) ^ 3 := by
    calc Nat.size M * (5 * ℓ) = (5 * Nat.size M) * ℓ := by ring
      _ ≤ Ko * (ℓ + 1) ^ 3 := Nat.mul_le_mul hKo hcube
  have h2 : Nat.size M * (2 * ℓ) ≤ Nat.size M * (5 * ℓ) := Nat.mul_le_mul_left _ (by omega)
  refine ⟨_, _, h, ?_, ?_⟩
  · calc keyDen L D₀ ℓ ≤ M ^ (2 * ℓ) := keyDen_le_heightBase ℓ
      _ ≤ 2 ^ (Nat.size M * (2 * ℓ)) := pow_heightBase_le _
      _ ≤ 2 ^ (Ko * (ℓ + 1) ^ 3) := Nat.pow_le_pow_right (by norm_num) (h2.trans h5)
  · calc keyNum L B₀ T ℓ ≤ M ^ (5 * ℓ) := keyNum_le_heightBase ℓ
      _ ≤ 2 ^ (Nat.size M * (5 * ℓ)) := pow_heightBase_le _
      _ ≤ 2 ^ (Ko * (ℓ + 1) ^ 3) := Nat.pow_le_pow_right (by norm_num) h5

end Height

end SymPlGH.Evaluation.Odd.Record
