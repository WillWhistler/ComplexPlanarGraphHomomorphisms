module

public import SymPlGH.Evaluation.Odd.Record.HeightTables

@[expose] public section

attribute [local simp] Function.swap

/-!
# The cap of the fold over the tree of intervals

Theorem 15.20 and Lemma 15.24: all bit lengths are polynomial; a table formed from saved tables is a sum of
polynomially many products of bounded length at binary nodes, so the determinant bound is never iterated as a height
recurrence down the tree; each space has polynomial dimension.

The encoded size of the tables of a node of length `ℓ ≤ N` is at most `K (N + 1)^K` for one `K` fixed by the data:
the entries have size `O((ℓ + 1)³)` (`entry_size_le`), the family has at most `|R| · 2^{|C|} rank(L_e) (ℓ + 1)^{d|C|}`
members, and there are at most `co (ℓ + 1)^ko` keys (`tableSize_le_of_node`). Hence the cap of the printer of the tree
of intervals (`cap_of_nodes`).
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

/-- `x ≤ 2^e` bounds the binary size of `x` by `e + 1`. -/
theorem size_le_of_le_two_pow {x e : ℕ} (h : x ≤ 2 ^ e) : Nat.size x ≤ e + 1 :=
  Nat.size_le.mpr (lt_of_le_of_lt h (Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self e)))

/-- Every number at most the entry base is at most two to the size of the entry base. -/
theorem le_two_pow_size_entryBase {dmax x : ℕ} (hx : x ≤ entryBase L R dmax) :
    x ≤ 2 ^ Nat.size (entryBase L R dmax) :=
  hx.trans (Nat.lt_size_self _).le

/-- The constant of the entry estimate. -/
def entryConst (L : ExactFieldPresentation) (R : RecordDatum L) (dmax Kf Ko : ℕ) : ℕ :=
  2 * ((recPres L).dimension * (3 * (4 * Kf + 2 * Ko + 13 * Nat.size (entryBase L R dmax) + 3) + 4) + 1)

/-- **The size of an entry of a table at a node of length `ℓ`** is at most `entryConst · (ℓ + 1)³`. -/
theorem entry_size_le {dmax Kf Ko ℓ : ℕ} (hdmax : ∀ a, R.letterDim a ≤ dmax) {w : List (Fin R.letters)}
    (hw : w.length = ℓ) {n : ℕ} (f : Fin n → Matrix (R.Reg × WordIdx R.letterDim w) (R.Reg × Unit) L.K)
    (hf : FamBounded Kf ℓ f) {X : Matrix (R.Reg × WordIdx R.letterDim w) (R.Reg × WordIdx R.letterDim w) L.K}
    (hX : OpBounded Ko ℓ X) (j j' : Fin n) (p q : R.Reg × Unit) :
    (recPres L).bitEncoding.size ((R.adj (f j) * X * f j') p q) ≤ entryConst L R dmax Kf Ko * (ℓ + 1) ^ 3 := by
  obtain ⟨Df, Bf, hfm, hDf0, hDf, hBf⟩ := hf
  obtain ⟨DX, BX, hXm, hDX, hBX⟩ := hX
  set μ := Nat.size (entryBase L R dmax)
  set F := Kf * ℓ ^ 3
  set G := Ko * (ℓ + 1) ^ 3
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
  have hbound := entry_coordinateBound (R := R) (hfm j) (hfm j') hXm p q
  have hD : Df * conjDen L R * DX * sDen (recPres L) * Df * sDen (recPres L) ≤ 2 ^ (2 * F + G + 3 * μ) := by
    calc Df * conjDen L R * DX * sDen (recPres L) * Df * sDen (recPres L)
        ≤ 2 ^ F * 2 ^ μ * 2 ^ G * 2 ^ μ * 2 ^ F * 2 ^ μ :=
          Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hDf hEc) hDX) hs) hDf) hs
      _ = 2 ^ (2 * F + G + 3 * μ) := by rw [← pow_add, ← pow_add, ← pow_add, ← pow_add, ← pow_add]; ring_nf
  have hB : Fintype.card (R.Reg × WordIdx R.letterDim w) * ((recPres L).dimension * (recPres L).dimension *
      (Fintype.card (R.Reg × WordIdx R.letterDim w) * ((recPres L).dimension * (recPres L).dimension *
        ((recPres L).dimension * Bf * conjNum L R) * BX * sNum (recPres L))) * Bf * sNum (recPres L)) ≤
      2 ^ (2 * (μ * (ℓ + 1)) + 8 * μ + 2 * F + G) := by
    calc Fintype.card (R.Reg × WordIdx R.letterDim w) * ((recPres L).dimension * (recPres L).dimension *
          (Fintype.card (R.Reg × WordIdx R.letterDim w) * ((recPres L).dimension * (recPres L).dimension *
            ((recPres L).dimension * Bf * conjNum L R) * BX * sNum (recPres L))) * Bf * sNum (recPres L))
        ≤ 2 ^ (μ * (ℓ + 1)) * (2 ^ μ * 2 ^ μ * (2 ^ (μ * (ℓ + 1)) * (2 ^ μ * 2 ^ μ * (2 ^ μ * 2 ^ F * 2 ^ μ) *
            2 ^ G * 2 ^ μ)) * 2 ^ F * 2 ^ μ) := by gcongr
      _ = 2 ^ (2 * (μ * (ℓ + 1)) + 8 * μ + 2 * F + G) := by
          simp only [← pow_add]; ring_nf
  have hsize := Presentation.fieldSize_le_of_coordinateBound (recPres L) hbound
  have hsD := size_le_of_le_two_pow hD
  have hsB := size_le_of_le_two_pow hB
  have hQ : 1 ≤ (ℓ + 1) ^ 3 := Nat.one_le_pow _ _ (Nat.succ_pos ℓ)
  have hF : F ≤ Kf * (ℓ + 1) ^ 3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_succ ℓ) 3)
  have hl : ℓ + 1 ≤ (ℓ + 1) ^ 3 := Nat.le_self_pow (by norm_num) _
  have hS : Nat.size (Fintype.card (R.Reg × WordIdx R.letterDim w) * ((recPres L).dimension *
      (recPres L).dimension * (Fintype.card (R.Reg × WordIdx R.letterDim w) * ((recPres L).dimension *
        (recPres L).dimension * ((recPres L).dimension * Bf * conjNum L R) * BX * sNum (recPres L))) * Bf *
          sNum (recPres L))) +
      Nat.size (Df * conjDen L R * DX * sDen (recPres L) * Df * sDen (recPres L)) + 1 ≤
      (4 * Kf + 2 * Ko + 13 * μ + 3) * (ℓ + 1) ^ 3 := by
    have hμl : μ * (ℓ + 1) ≤ μ * (ℓ + 1) ^ 3 := Nat.mul_le_mul_left _ hl
    have hμQ : μ ≤ μ * (ℓ + 1) ^ 3 := Nat.le_mul_of_pos_right _ hQ
    have hG : G = Ko * (ℓ + 1) ^ 3 := rfl
    have hexp : (4 * Kf + 2 * Ko + 13 * μ + 3) * (ℓ + 1) ^ 3 =
        4 * (Kf * (ℓ + 1) ^ 3) + 2 * (Ko * (ℓ + 1) ^ 3) + 13 * (μ * (ℓ + 1) ^ 3) + 3 * (ℓ + 1) ^ 3 := by ring
    rw [hexp]
    omega
  calc (recPres L).bitEncoding.size ((R.adj (f j) * X * f j') p q)
      ≤ 2 * ((recPres L).dimension * (3 * ((4 * Kf + 2 * Ko + 13 * μ + 3) * (ℓ + 1) ^ 3) + 4) + 1) := by
        refine hsize.trans ?_
        gcongr
    _ ≤ entryConst L R dmax Kf Ko * (ℓ + 1) ^ 3 := by
        unfold entryConst
        nlinarith

end Height

end SymPlGH.Evaluation.Odd.Record
