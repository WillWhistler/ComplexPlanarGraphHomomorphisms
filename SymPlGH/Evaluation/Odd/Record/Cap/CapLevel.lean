module

public import SymPlGH.Evaluation.Odd.Record.HeightCapX

@[expose] public section

attribute [local simp] Function.swap

/-!
# The cap of the fold at a level above the length of the nodes

Theorem 15.20 (all resulting bit lengths are polynomial; local contractions forming a table from
previously saved tables are sums of polynomially many products of bounded length at binary nodes),
Section 15.

The caps of `HeightCap` and `HeightCapX` bound the values of a node by its length `ℓ`. On a tree of intervals with
empty leaves and joins with one child the bounds of the keys, the family and the vectors of a node are read at a level
`σ ≥ ℓ` (the number of leaves of its subtree): the entries of the tables and of the vector tables have size
`O((σ + 1)³)` (`entry_size_le_level`, `vecEntry_size_le_level`); a linearly independent family fixed by the corner has
polynomially many members (`famCount_le_of_fixed`); the tables and the vector tables of a node of level at most `N`
have size polynomial in `N` (`tableSize_le_level`, `vtabSize_le_level`); hence the cap of the fold whose values have
the bounds of `ValBounds` at levels at most `N` (`treeFoldX_cap_level`).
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

/-- The number of indices of a word of bounded length and letter dimensions is bounded by the level. -/
theorem card_reg_wordIdx_le_level {dmax ℓ μ : ℕ} (hdmax : ∀ a, R.letterDim a ≤ dmax) {w : List (Fin R.letters)}
    (hw : w.length ≤ ℓ) (hd : dmax ≤ 2 ^ μ) (hc : Fintype.card R.Reg ≤ 2 ^ μ) :
    Fintype.card (R.Reg × WordIdx R.letterDim w) ≤ 2 ^ (μ * (ℓ + 1)) := by
  rw [Fintype.card_prod, pow_mul, pow_succ, mul_comm]
  exact Nat.mul_le_mul ((card_wordIdx_le R.letterDim hdmax w).trans ((Nat.pow_le_pow_left hd _).trans
    (Nat.pow_le_pow_right (Nat.two_pow_pos μ) hw))) hc

/-- **The size of an entry of a table at a node of length at most `ℓ`** is at most `entryConst · (ℓ + 1)³`. -/
theorem entry_size_le_level {dmax Kf Ko ℓ : ℕ} (hdmax : ∀ a, R.letterDim a ≤ dmax) {w : List (Fin R.letters)}
    (hw : w.length ≤ ℓ) {n : ℕ} (f : Fin n → Matrix (R.Reg × WordIdx R.letterDim w) (R.Reg × Unit) L.K)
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
  have hcm : Fintype.card (R.Reg × WordIdx R.letterDim w) ≤ 2 ^ (μ * (ℓ + 1)) :=
    card_reg_wordIdx_le_level hdmax hw (hc (by unfold entryBase; omega)) (hc (by unfold entryBase; omega))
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

/-- **The size of an entry of a vector table at a node of length at most `ℓ`** is at most `vecConst · (ℓ + 1)³`. -/
theorem vecEntry_size_le_level {dmax Kf Kv ℓ : ℕ} (hdmax : ∀ a, R.letterDim a ≤ dmax) {w : List (Fin R.letters)}
    (hw : w.length ≤ ℓ) {n : ℕ} (f : Fin n → Matrix (R.Reg × WordIdx R.letterDim w) (R.Reg × Unit) L.K)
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
  have hcm : Fintype.card (R.Reg × WordIdx R.letterDim w) ≤ 2 ^ (μ * (ℓ + 1)) :=
    card_reg_wordIdx_le_level hdmax hw (hc (by unfold entryBase; omega)) (hc (by unfold entryBase; omega))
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

/-- **A linearly independent family fixed by the corner of a node of length at most `σ`** has at most
`|R|² 2^{|C|} (σ + 1)^{d |C|}` members (`rank L_e ≤ |R|`). -/
theorem famCount_le_of_fixed {laws : R.Laws} {V : VerificationData R laws} (snake : R.Snake)
    (hb : R.StandardBends) (C : Type) [Fintype C] [DecidableEq C] {d : ℕ} (hd : ∀ a, V.spin a ≤ d)
    (σ : ℕ) (A : List (Fin V.pieces)) (cls : Fin A.length → C) (D : V.NMor [] A) (n : ℕ)
    (f : Fin n → Matrix (R.Reg × WordIdx R.letterDim (A.map V.base)) (R.Reg × Unit) L.K)
    (hσ : A.length ≤ σ) (hcls : ∀ i j, cls i = cls j → A.get i = A.get j)
    (hD : D.ω = opCoords A (V.classAverageOp A cls)) (hfix : ∀ s, V.stateMat A D * f s = f s)
    (hli : LinearIndependent L.K f) :
    n ≤ Fintype.card R.Reg * (2 ^ Fintype.card C * Fintype.card R.Reg) * (σ + 1) ^ (d * Fintype.card C) := by
  have hℓQ : A.length + 1 ≤ σ + 1 := Nat.succ_le_succ hσ
  have h1 := card_le_mul_rank (V.stateMat A D) f hli hfix
  have h2 := rank_stateMat_corner_poly snake hb A cls hcls D hD d fun i => hd _
  have h3 : (R.leftMul V.comp).rank ≤ Fintype.card R.Reg := Matrix.rank_le_card_width _
  have hcard : Fintype.card (R.Reg × Unit) = Fintype.card R.Reg := by simp
  rw [hcard] at h1
  calc n ≤ Fintype.card R.Reg * (V.stateMat A D).rank := h1
    _ ≤ Fintype.card R.Reg * ((2 * (A.length + 1) ^ d) ^ Fintype.card C * Fintype.card R.Reg) :=
        Nat.mul_le_mul_left _ (h2.trans (Nat.mul_le_mul_left _ h3))
    _ = Fintype.card R.Reg * (2 ^ Fintype.card C * Fintype.card R.Reg) *
        ((A.length + 1) ^ (d * Fintype.card C)) := by
        simp only [mul_pow, ← pow_mul]; ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hℓQ _)

/-- **The encoded size of the tables of a family at a level `σ ≤ N`** is at most `K (N + 1)^K`, for a family of at
most `nA (σ + 1)^pe` members of the budget `Kf` at `σ`, on a word of at most `σ` letters, at at most `co (σ + 1)^ko`
keys of the budget `Ko` at `σ`. -/
theorem tableSize_le_level {dmax : ℕ} (hdmax : ∀ a, R.letterDim a ≤ dmax) (Kf Ko co ko nA pe : ℕ) :
    ∃ K : ℕ, ∀ (N σ : ℕ) (w : List (Fin R.letters)) (n : ℕ)
      (f : Fin n → Matrix (R.Reg × WordIdx R.letterDim w) (R.Reg × Unit) L.K)
      (ops : List (Matrix (R.Reg × WordIdx R.letterDim w) (R.Reg × WordIdx R.letterDim w) L.K)),
      w.length ≤ σ → σ ≤ N → n ≤ nA * (σ + 1) ^ pe → FamBounded Kf σ f → (∀ X ∈ ops, OpBounded Ko σ X) →
      ops.length ≤ co * (σ + 1) ^ ko →
      (listBitEncoding (listBitEncoding (listBitEncoding (listBitEncoding (listBitEncoding
        (recPres L).bitEncoding))))).size (semTab R f ops) ≤ K * (N + 1) ^ K := by
  set c := Fintype.card R.Reg
  set eA := entryConst L R dmax Kf Ko
  set a1 := 2 * c * (eA + 1) + 2
  set a2 := 2 * nA * (a1 + 1) + 2
  set a3 := 2 * c * (a2 + 1) + 2
  set a4 := 2 * nA * (a3 + 1) + 2
  set a5 := 2 * co * (a4 + 1) + 2
  set E := ko + (pe + (0 + (pe + (0 + 3))))
  refine ⟨a5 + E, fun N σ w n f ops hw hσN hn hfb hops hlen => ?_⟩
  have hQ : 1 ≤ N + 1 := Nat.succ_pos N
  have hσQ : σ + 1 ≤ N + 1 := Nat.succ_le_succ hσN
  have hn' : n ≤ nA * (N + 1) ^ pe := hn.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hσQ _))
  have heb : ∀ X ∈ ops, ∀ j j' t t', (recPres L).bitEncoding.size (blocksOf R f X j j' t t') ≤
      eA * (N + 1) ^ 3 := by
    intro X hX j j' t t'
    exact (entry_size_le_level hdmax hw f hfb (hops X hX) j j' _ _).trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hσQ 3))
  have hc0 : c ≤ c * (N + 1) ^ 0 := by simp
  have hl1 : 2 * (c * (eA * (N + 1) ^ 3 + 1) + 1) ≤ a1 * (N + 1) ^ (0 + 3) := list_level_le hQ hc0 le_rfl
  have hl2 : 2 * (n * (2 * (c * (eA * (N + 1) ^ 3 + 1) + 1) + 1) + 1) ≤ a2 * (N + 1) ^ (pe + (0 + 3)) :=
    list_level_le hQ hn' hl1
  have hl3 : 2 * (c * (2 * (n * (2 * (c * (eA * (N + 1) ^ 3 + 1) + 1) + 1) + 1) + 1) + 1) ≤
      a3 * (N + 1) ^ (0 + (pe + (0 + 3))) := list_level_le hQ hc0 hl2
  have hl4 : 2 * (n * (2 * (c * (2 * (n * (2 * (c * (eA * (N + 1) ^ 3 + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) ≤
      a4 * (N + 1) ^ (pe + (0 + (pe + (0 + 3)))) := list_level_le hQ hn' hl3
  have hops' : ops.length ≤ co * (N + 1) ^ ko := hlen.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hσQ _))
  have hblk : ∀ X ∈ ops, (listBitEncoding (listBitEncoding (listBitEncoding (listBitEncoding
      (recPres L).bitEncoding)))).size (encBlk (blocksOf R f X)) ≤ a4 * (N + 1) ^ (pe + (0 + (pe + (0 + 3)))) :=
    fun X hX => (encBlk_size_le _ _ _ (heb X hX)).trans hl4
  have htot : (listBitEncoding (listBitEncoding (listBitEncoding (listBitEncoding (listBitEncoding
      (recPres L).bitEncoding))))).size (semTab R f ops) ≤ a5 * (N + 1) ^ E := by
    unfold semTab
    refine (listBitEncoding_size_le _ _ (a4 * (N + 1) ^ (pe + (0 + (pe + (0 + 3))))) fun v hv => ?_).trans ?_
    · obtain ⟨X, hX, rfl⟩ := List.mem_map.mp hv
      exact hblk X hX
    · rw [List.length_map]
      exact list_level_le hQ hops' le_rfl
  calc _ ≤ a5 * (N + 1) ^ E := htot
    _ ≤ (a5 + E) * (N + 1) ^ (a5 + E) :=
      Nat.mul_le_mul (Nat.le_add_right _ _) (Nat.pow_le_pow_right hQ (Nat.le_add_left _ _))

/-- **The encoded size of the vector tables of a family at a level `σ ≤ N`** is at most `K (N + 1)^K`, for a family
of at most `nA (σ + 1)^pe` members of the budget `Kf` at `σ`, on a word of at most `σ` letters, at at most `cv`
vectors of the budget `Kv` at `σ`. -/
theorem vtabSize_le_level {dmax : ℕ} (hdmax : ∀ a, R.letterDim a ≤ dmax) (Kf Kv cv nA pe : ℕ) :
    ∃ K : ℕ, ∀ (N σ : ℕ) (w : List (Fin R.letters)) (n : ℕ)
      (f : Fin n → Matrix (R.Reg × WordIdx R.letterDim w) (R.Reg × Unit) L.K)
      (vops : List (Matrix (R.Reg × WordIdx R.letterDim w) (R.Reg × Unit) L.K)),
      w.length ≤ σ → σ ≤ N → n ≤ nA * (σ + 1) ^ pe → FamBounded Kf σ f → (∀ v ∈ vops, OpBounded Kv σ v) →
      vops.length ≤ cv →
      (listBitEncoding (listBitEncoding (listBitEncoding (listBitEncoding
        (recPres L).bitEncoding)))).size (vTab R f vops) ≤ K * (N + 1) ^ K := by
  set c := Fintype.card R.Reg
  set eV := vecConst L R dmax Kf Kv
  set a1 := 2 * c * (eV + 1) + 2
  set a2 := 2 * c * (a1 + 1) + 2
  set a3 := 2 * nA * (a2 + 1) + 2
  set a4 := 2 * cv * (a3 + 1) + 2
  set E := 0 + (pe + (0 + (0 + 3)))
  refine ⟨a4 + E, fun N σ w n f vops hw hσN hn hfb hvs hlen => ?_⟩
  have hQ : 1 ≤ N + 1 := Nat.succ_pos N
  have hσQ : σ + 1 ≤ N + 1 := Nat.succ_le_succ hσN
  have hn' : n ≤ nA * (N + 1) ^ pe := hn.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hσQ _))
  have heb : ∀ v ∈ vops, ∀ j p q, (recPres L).bitEncoding.size ((R.adj (f j) * v) p q) ≤ eV * (N + 1) ^ 3 := by
    intro v hv j p q
    exact (vecEntry_size_le_level hdmax hw f hfb (hvs v hv) j p q).trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hσQ 3))
  have hc0 : c ≤ c * (N + 1) ^ 0 := by simp
  have hl1 : 2 * (c * (eV * (N + 1) ^ 3 + 1) + 1) ≤ a1 * (N + 1) ^ (0 + 3) := list_level_le hQ hc0 le_rfl
  have hl2 : 2 * (c * (2 * (c * (eV * (N + 1) ^ 3 + 1) + 1) + 1) + 1) ≤ a2 * (N + 1) ^ (0 + (0 + 3)) :=
    list_level_le hQ hc0 hl1
  have hl3 : 2 * (n * (2 * (c * (2 * (c * (eV * (N + 1) ^ 3 + 1) + 1) + 1) + 1) + 1) + 1) ≤
      a3 * (N + 1) ^ (pe + (0 + (0 + 3))) := list_level_le hQ hn' hl2
  have hblk : ∀ v ∈ vops, (listBitEncoding (listBitEncoding (listBitEncoding
      (recPres L).bitEncoding))).size (vBlk R f v) ≤ a3 * (N + 1) ^ (pe + (0 + (0 + 3))) := by
    intro v hv
    refine le_trans ?_ hl3
    unfold vBlk
    refine (listBitEncoding_size_le _ _ _ fun r hr => ?_).trans (by rw [List.length_ofFn])
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hr
    refine (listBitEncoding_size_le _ _ _ fun r' hr' => ?_).trans (by rw [List.length_ofFn])
    obtain ⟨t, rfl⟩ := List.mem_ofFn.mp hr'
    refine (listBitEncoding_size_le _ _ _ fun x hx => ?_).trans (by rw [List.length_ofFn])
    obtain ⟨s, rfl⟩ := List.mem_ofFn.mp hx
    exact heb v hv j _ _
  have hcv : vops.length ≤ cv * (N + 1) ^ 0 := by simpa using hlen
  have hlenv : (vTab R f vops).length = vops.length := by simp [vTab]
  have h1 := listBitEncoding_size_le _ (vTab R f vops) (a3 * (N + 1) ^ (pe + (0 + (0 + 3)))) fun u hu => by
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hu
    exact hblk v hv
  have h2 : 2 * ((vTab R f vops).length * (a3 * (N + 1) ^ (pe + (0 + (0 + 3))) + 1) + 1) ≤
      a4 * (N + 1) ^ (0 + (pe + (0 + (0 + 3)))) := by
    rw [hlenv]
    exact list_level_le hQ hcv le_rfl
  calc _ ≤ a4 * (N + 1) ^ (0 + (pe + (0 + (0 + 3)))) := h1.trans h2
    _ ≤ (a4 + E) * (N + 1) ^ (a4 + E) :=
      Nat.mul_le_mul (Nat.le_add_right _ _) (Nat.pow_le_pow_right hQ (Nat.le_add_left _ _))

variable (R) in
/-- **The bounds of a value of the fold at a level `σ ≤ N`**: its tables and vector tables those of a family of at
most `nA (σ + 1)^pe` members of the budget `Kf` at `σ`, on a word of at most `σ` letters, at at most `co (σ + 1)^ko`
keys of the budget `Ko` and at most `cv` vectors of the budget `Kv` at `σ`; its labels as many as the members, of
length at most `N` with entries at most `cr`; its extra component of size at most `Ke (N + 1)^Ke`. -/
def ValBounds (Kf Ko co ko Kv cv cr Ke nA pe : ℕ) (X : FoldExt (recPres L)) (N : ℕ) (x : NodeVal L.K × X.E) :
    Prop :=
  ∃ (σ : ℕ) (w : List (Fin R.letters)) (n : ℕ) (f : Fin n → Matrix (R.Reg × WordIdx R.letterDim w) (R.Reg × Unit) L.K)
    (ops : List (Matrix (R.Reg × WordIdx R.letterDim w) (R.Reg × WordIdx R.letterDim w) L.K))
    (vops : List (Matrix (R.Reg × WordIdx R.letterDim w) (R.Reg × Unit) L.K)),
    w.length ≤ σ ∧ σ ≤ N ∧ x.1.1 = semTab R f ops ∧ x.1.2.1 = vTab R f vops ∧ x.1.2.2.length = n ∧
      n ≤ nA * (σ + 1) ^ pe ∧ FamBounded Kf σ f ∧ (∀ Y ∈ ops, OpBounded Ko σ Y) ∧
      ops.length ≤ co * (σ + 1) ^ ko ∧ (∀ v ∈ vops, OpBounded Kv σ v) ∧ vops.length ≤ cv ∧
      (∀ ℓ ∈ x.1.2.2, ℓ.length ≤ N ∧ ∀ p ∈ ℓ, p.1 ≤ cr ∧ p.2 ≤ cr) ∧ X.bits.size x.2 ≤ Ke * (N + 1) ^ Ke

/-- **The cap of the fold at levels** (Section 15): there is `K` such that, whenever every value of a tree has the
bounds of `ValBounds` at a level at most `N`, every value of the tree has encoded size at most `K (N + 1)^K`. -/
theorem treeFoldX_cap_level {dmax : ℕ} (hdmax : ∀ a, R.letterDim a ≤ dmax)
    (Kf Ko co ko Kv cv cr Ke nA pe : ℕ) (conj : L.K →+* L.K) (c : ℕ) (X : FoldExt (recPres L)) :
    ∃ K : ℕ, ∀ (N : ℕ) (t : JVTreeX L.K X.E),
      (∀ x ∈ t.evals conj c X, ValBounds R Kf Ko co ko Kv cv cr Ke nA pe X N x) →
      ∀ x ∈ t.evals conj c X, (valXBits (recPres L) X).size x ≤ K * (N + 1) ^ K := by
  obtain ⟨K1, hK1⟩ := tableSize_le_level hdmax Kf Ko co ko nA pe
  obtain ⟨K2, hK2⟩ := vtabSize_le_level hdmax Kf Kv cv nA pe
  obtain ⟨K3, hK3⟩ := labelsSize_le nA pe cr
  set M := K1 + K2 + K3 + Ke
  refine ⟨4 * K1 + 4 * K2 + 2 * K3 + Ke + 5 + M, fun N t h x hx => ?_⟩
  obtain ⟨σ, w, n, f, ops, vops, hw, hσN, hT, hV, hL, hn, hfb, hops, hlen, hvs, hvlen, hent, hE⟩ := h x hx
  have hQ : 1 ≤ N + 1 := Nat.succ_pos N
  have hσQ : σ + 1 ≤ N + 1 := Nat.succ_le_succ hσN
  have hT' := hK1 N σ w n f ops hw hσN hn hfb hops hlen
  have hV' := hK2 N σ w n f vops hw hσN hn hfb hvs hvlen
  have hn' : n ≤ nA * (N + 1) ^ pe := hn.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hσQ _))
  have hL' := hK3 N x.1.2.2 (hL ▸ hn') hent
  rw [← hT] at hT'
  rw [← hV] at hV'
  have hp : ∀ k, k ≤ M → (N + 1) ^ k ≤ (N + 1) ^ M := fun k hk => Nat.pow_le_pow_right hQ hk
  have h1 := hp K1 (by omega)
  have h2 := hp K2 (by omega)
  have h3 := hp K3 (by omega)
  have h4 := hp Ke (by omega)
  have hM : (N + 1) ^ M ≤ (N + 1) ^ (4 * K1 + 4 * K2 + 2 * K3 + Ke + 5 + M) :=
    Nat.pow_le_pow_right hQ (Nat.le_add_left _ _)
  have h0 : 1 ≤ (N + 1) ^ M := Nat.one_le_pow _ _ hQ
  have hsz : (valXBits (recPres L) X).size x =
      4 * (listBitEncoding (listBitEncoding (listBitEncoding (listBitEncoding (listBitEncoding
        (recPres L).bitEncoding))))).size x.1.1 +
      4 * (listBitEncoding (listBitEncoding (listBitEncoding (listBitEncoding
        (recPres L).bitEncoding)))).size x.1.2.1 + 2 * labelsBits.size x.1.2.2 + 5 + X.bits.size x.2 := by
    simp only [valXBits, nodeValBits, prodBitEncoding_size]
    ring
  rw [hsz]
  have e1 : K1 * (N + 1) ^ K1 ≤ K1 * (N + 1) ^ M := Nat.mul_le_mul_left _ h1
  have e2 : K2 * (N + 1) ^ K2 ≤ K2 * (N + 1) ^ M := Nat.mul_le_mul_left _ h2
  have e3 : K3 * (N + 1) ^ K3 ≤ K3 * (N + 1) ^ M := Nat.mul_le_mul_left _ h3
  have e4 : Ke * (N + 1) ^ Ke ≤ Ke * (N + 1) ^ M := Nat.mul_le_mul_left _ h4
  calc _ ≤ (4 * K1 + 4 * K2 + 2 * K3 + Ke + 5) * (N + 1) ^ M := by nlinarith
    _ ≤ (4 * K1 + 4 * K2 + 2 * K3 + Ke + 5 + M) * (N + 1) ^ (4 * K1 + 4 * K2 + 2 * K3 + Ke + 5 + M) :=
      Nat.mul_le_mul (Nat.le_add_right _ _) hM

end Height

end SymPlGH.Evaluation.Odd.Record
