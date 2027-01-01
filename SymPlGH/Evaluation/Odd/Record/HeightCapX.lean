module

public import SymPlGH.Evaluation.Odd.Record.HeightCap
public import SymPlGH.Evaluation.Odd.Record.JoinFoldX

@[expose] public section

attribute [local simp] Function.swap

/-!
# The cap of the fold with vector tables, labels and an extension

Theorem 15.20 (all resulting bit lengths are polynomial; local contractions forming a table from
previously saved tables are sums of polynomially many products of bounded length at binary nodes),
Section 15.

The values of a node of the fold of `JoinFoldX` are its tables, its vector tables, its labels and an extra component.
Beside the tables (`Height.tableSize_le_of_node`), the vector tables of a family of the budget of `FamBounded` at
vectors of the budget of `OpBounded` have entries of size `O((ℓ + 1)³)` (`vecEntry_size_le`), so their encoded size is
polynomial (`vtabSize_le_of_node`). With labels of polynomially many entries below a fixed bound and an extra
component of polynomial size, every value of the tree has encoded size at most `K (N + 1)^K` (`treeFoldX_cap`).
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH SymPlGH.Statement
open RecordDatum VerificationData JoinCore JoinProg
open VerShared (classAverageOp opCoords)
open scoped BigOperators

namespace Height

variable {L : ExactFieldPresentation} {R : RecordDatum L}

/-- The constant of the vector-entry estimate. -/
def vecConst (L : ExactFieldPresentation) (R : RecordDatum L) (dmax Kf Kv : ℕ) : ℕ :=
  2 * ((recPres L).dimension * (3 * (2 * Kf + 2 * Kv + 9 * Nat.size (entryBase L R dmax) + 3) + 4) + 1)

/-- **The size of an entry of a vector table at a node of length `ℓ`** is at most `vecConst · (ℓ + 1)³`. -/
theorem vecEntry_size_le {dmax Kf Kv ℓ : ℕ} (hdmax : ∀ a, R.letterDim a ≤ dmax) {w : List (Fin R.letters)}
    (hw : w.length = ℓ) {n : ℕ} (f : Fin n → Matrix (R.Reg × WordIdx R.letterDim w) (R.Reg × Unit) L.K)
    (hf : FamBounded Kf ℓ f) {v : Matrix (R.Reg × WordIdx R.letterDim w) (R.Reg × Unit) L.K}
    (hv : OpBounded Kv ℓ v) (j : Fin n) (p q : R.Reg × Unit) :
    (recPres L).bitEncoding.size ((R.adj (f j) * v) p q) ≤ vecConst L R dmax Kf Kv * (ℓ + 1) ^ 3 := by
  obtain ⟨Df, Bf, hfm, hDf0, hDf, hBf⟩ := hf
  obtain ⟨Dv, Bv, hvm, hDv, hBv⟩ := hv
  set μ := Nat.size (entryBase L R dmax)
  set F := Kf * ℓ ^ 3
  set G := Kv * (ℓ + 1) ^ 3
  have hc : ∀ {x}, x ≤ entryBase L R dmax → x ≤ 2 ^ μ := fun hx => le_two_pow_size_entryBase hx
  have hδ : (recPres L).dimension ≤ 2 ^ μ := hc (by unfold entryBase; omega)
  have hs : sDen (recPres L) ≤ 2 ^ μ := hc (by unfold entryBase; omega)
  have hb : sNum (recPres L) ≤ 2 ^ μ := hc (by unfold entryBase; omega)
  have hEc : conjDen L R ≤ 2 ^ μ := hc (by unfold entryBase; omega)
  have hBc : conjNum L R ≤ 2 ^ μ := hc (by unfold entryBase; omega)
  have hcm : Fintype.card (R.Reg × WordIdx R.letterDim w) ≤ 2 ^ (μ * (ℓ + 1)) := by
    rw [Fintype.card_prod, pow_mul, ← hw, pow_succ, mul_comm]
    exact Nat.mul_le_mul ((card_wordIdx_le R.letterDim hdmax w).trans
      (Nat.pow_le_pow_left (hc (by unfold entryBase; omega)) _)) (hc (by unfold entryBase; omega))
  have hbound := ((MatBound.transpose_map (P := recPres L) R.conj (hfm j)).mul hvm).2 p q
  have hD : Df * conjDen L R * Dv * sDen (recPres L) ≤ 2 ^ (F + G + 2 * μ) := by
    calc Df * conjDen L R * Dv * sDen (recPres L) ≤ 2 ^ F * 2 ^ μ * 2 ^ G * 2 ^ μ :=
          Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hDf hEc) hDv) hs
      _ = 2 ^ (F + G + 2 * μ) := by rw [← pow_add, ← pow_add, ← pow_add]; ring_nf
  have hB : Fintype.card (R.Reg × WordIdx R.letterDim w) * ((recPres L).dimension * (recPres L).dimension *
      ((recPres L).dimension * Bf * conjNum L R) * Bv * sNum (recPres L)) ≤
      2 ^ (μ * (ℓ + 1) + 5 * μ + F + G) := by
    calc Fintype.card (R.Reg × WordIdx R.letterDim w) * ((recPres L).dimension * (recPres L).dimension *
          ((recPres L).dimension * Bf * conjNum L R) * Bv * sNum (recPres L))
        ≤ 2 ^ (μ * (ℓ + 1)) * (2 ^ μ * 2 ^ μ * (2 ^ μ * 2 ^ F * 2 ^ μ) * 2 ^ G * 2 ^ μ) := by gcongr
      _ = 2 ^ (μ * (ℓ + 1) + 5 * μ + F + G) := by simp only [← pow_add]; ring_nf
  have hsize := Presentation.fieldSize_le_of_coordinateBound (recPres L) hbound
  have hsD := size_le_of_le_two_pow hD
  have hsB := size_le_of_le_two_pow hB
  have hQ : 1 ≤ (ℓ + 1) ^ 3 := Nat.one_le_pow _ _ (Nat.succ_pos ℓ)
  have hF : F ≤ Kf * (ℓ + 1) ^ 3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_succ ℓ) 3)
  have hl : ℓ + 1 ≤ (ℓ + 1) ^ 3 := Nat.le_self_pow (by norm_num) _
  have hS : Nat.size (Fintype.card (R.Reg × WordIdx R.letterDim w) * ((recPres L).dimension *
      (recPres L).dimension * ((recPres L).dimension * Bf * conjNum L R) * Bv * sNum (recPres L))) +
      Nat.size (Df * conjDen L R * Dv * sDen (recPres L)) + 1 ≤
      (2 * Kf + 2 * Kv + 9 * μ + 3) * (ℓ + 1) ^ 3 := by
    have hμl : μ * (ℓ + 1) ≤ μ * (ℓ + 1) ^ 3 := Nat.mul_le_mul_left _ hl
    have hμQ : μ ≤ μ * (ℓ + 1) ^ 3 := Nat.le_mul_of_pos_right _ hQ
    have hG : G = Kv * (ℓ + 1) ^ 3 := rfl
    have hexp : (2 * Kf + 2 * Kv + 9 * μ + 3) * (ℓ + 1) ^ 3 =
        2 * (Kf * (ℓ + 1) ^ 3) + 2 * (Kv * (ℓ + 1) ^ 3) + 9 * (μ * (ℓ + 1) ^ 3) + 3 * (ℓ + 1) ^ 3 := by ring
    rw [hexp]
    omega
  calc (recPres L).bitEncoding.size ((R.adj (f j) * v) p q)
      ≤ 2 * ((recPres L).dimension * (3 * ((2 * Kf + 2 * Kv + 9 * μ + 3) * (ℓ + 1) ^ 3) + 4) + 1) := by
        refine hsize.trans ?_
        gcongr
    _ ≤ vecConst L R dmax Kf Kv * (ℓ + 1) ^ 3 := by
        unfold vecConst
        nlinarith

/-- **The members of a corner family of a node of length at most `N`** are at most `nA (N + 1)^pe`. -/
theorem famCount_le_of_node {laws : R.Laws} {V : VerificationData R laws} (snake : R.Snake)
    (hb : R.StandardBends) (C : Type) [Fintype C] [DecidableEq C] {d : ℕ} (hd : ∀ a, V.spin a ≤ d)
    (N : ℕ) (A : List (Fin V.pieces)) (cls : Fin A.length → C) (D : V.NMor [] A) (n : ℕ)
    (f : Fin n → Matrix (R.Reg × WordIdx R.letterDim (A.map V.base)) (R.Reg × Unit) L.K)
    (hN : A.length ≤ N) (hcls : ∀ i j, cls i = cls j → A.get i = A.get j)
    (hD : D.ω = opCoords A (V.classAverageOp A cls)) (hfam : IsCornerFamily laws (V.stateMat A D) f)
    (hli : LinearIndependent L.K f) :
    n ≤ Fintype.card R.Reg * (2 ^ Fintype.card C * (R.leftMul V.comp).rank) * (N + 1) ^ (d * Fintype.card C) := by
  have hℓQ : A.length + 1 ≤ N + 1 := Nat.succ_le_succ hN
  have h1 := card_le_mul_rank (V.stateMat A D) f hli fun s => (hfam.1 s).2
  have h2 := rank_stateMat_corner_poly snake hb A cls hcls D hD d fun i => hd _
  have hcard : Fintype.card (R.Reg × Unit) = Fintype.card R.Reg := by simp
  rw [hcard] at h1
  calc n ≤ Fintype.card R.Reg * (V.stateMat A D).rank := h1
    _ ≤ Fintype.card R.Reg * ((2 * (A.length + 1) ^ d) ^ Fintype.card C * (R.leftMul V.comp).rank) :=
        Nat.mul_le_mul_left _ h2
    _ = Fintype.card R.Reg * (2 ^ Fintype.card C * (R.leftMul V.comp).rank) * ((A.length + 1) ^ (d * Fintype.card C)) := by
        simp only [mul_pow, ← pow_mul]; ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hℓQ _)

/-- **The encoded size of the labels of a node** with at most `nL (N + 1)^pL` labels of length at most `N` and entries
at most `cr` is at most `K (N + 1)^K`. -/
theorem labelsSize_le (nL pL cr : ℕ) :
    ∃ K : ℕ, ∀ (N : ℕ) (labs : List (List (ℕ × ℕ))), labs.length ≤ nL * (N + 1) ^ pL →
      (∀ ℓ ∈ labs, ℓ.length ≤ N ∧ ∀ p ∈ ℓ, p.1 ≤ cr ∧ p.2 ≤ cr) → labelsBits.size labs ≤ K * (N + 1) ^ K := by
  set eL := 3 * natBitEncoding.size cr + 1
  set b1 := 2 * 1 * (eL + 1) + 2
  set b2 := 2 * nL * (b1 + 1) + 2
  refine ⟨b2 + (pL + (1 + 0)), fun N labs hlen hent => ?_⟩
  have hQ : 1 ≤ N + 1 := Nat.succ_pos N
  have hp : ∀ p : ℕ × ℕ, p.1 ≤ cr ∧ p.2 ≤ cr → (prodBitEncoding natBitEncoding natBitEncoding).size p ≤ eL := by
    intro p hp
    rw [prodBitEncoding_size]
    have h1 := natBitEncoding_size_mono hp.1
    have h2 := natBitEncoding_size_mono hp.2
    simp only [eL]
    omega
  have hinner : ∀ ℓ ∈ labs, (listBitEncoding (prodBitEncoding natBitEncoding natBitEncoding)).size ℓ ≤
      b1 * (N + 1) ^ (1 + 0) := by
    intro ℓ hℓ
    refine (listBitEncoding_size_le _ ℓ eL fun p hpℓ => hp p ((hent ℓ hℓ).2 p hpℓ)).trans ?_
    have hN : ℓ.length ≤ 1 * (N + 1) ^ 1 := by have := (hent ℓ hℓ).1; simp; omega
    exact list_level_le hQ hN (show eL ≤ eL * (N + 1) ^ 0 by simp)
  refine (listBitEncoding_size_le _ labs _ hinner).trans ?_
  refine (list_level_le hQ hlen le_rfl).trans ?_
  exact Nat.mul_le_mul (Nat.le_add_right _ _) (Nat.pow_le_pow_right hQ (Nat.le_add_left _ _))

end Height

end SymPlGH.Evaluation.Odd.Record
