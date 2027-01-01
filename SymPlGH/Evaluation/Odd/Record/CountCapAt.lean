module

public import SymPlGH.Evaluation.Odd.Record.CombFoldCap
public import SymPlGH.Evaluation.Odd.Record.HeightColumns
public import SymPlGH.Evaluation.Odd.Record.HeightCapXAt

@[expose] public section

attribute [local simp] Function.swap

/-!
# The cap of the fold of a comb from a bound of the number of members

Lemma 15.24 (all bit lengths are polynomial; a local contraction forming a table from
saved tables is a sum of polynomially many products of bounded length at binary nodes).

The value of a node of a fold is bounded by the number of members of its family, the sizes of the entries of its tables
at keys on columns and of its vector tables, the numbers of its keys and vectors, and its labels. Here a node is any
value whose family on a word of letters has at most `nA (N + 1)^pe` members, with entries `O((ℓ + 1)³)` at a level
`ℓ ≤ N` (`Height.NodeCount`), and the caps are stated from these bounds alone:

* `Height.tableSize_le_of_count`, `Height.vtabSize_le_of_count`: **the encoded sizes of the tables and of the vector
  tables of such a node are at most `K (N + 1)^K`**;
* `Height.treeFoldX_capCount`, `Height.nodeCount_size_le`: **the caps of the fold with an extension**;
* `Height.combX_capCount`: **the cap of the fold of a comb with the extension `combX`**, whose values are values of such
  nodes or of size at most a constant.

A linearly independent family fixed by a projection `𝔇` has at most `|R| rank 𝔇` members (`Height.card_le_mul_rank`), so
the bound of the number of members comes from a polynomial bound of the rank of the corner projection.
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH SymPlGH.Statement
open RecordDatum JoinCore JoinProg
open scoped BigOperators

variable {L : ExactFieldPresentation}

namespace Height

variable (R : RecordDatum L)

/-! ## The tables of a node with a bounded number of members -/

/-- **The encoded size of the tables of a node at keys on columns** (Lemma 15.24): for a family of at
most `nA (N + 1)^pe` members, keys whose entries have size at most `eC (ℓ + 1)³` and at most `co (ℓ + 1)^ko` keys, at a
level `ℓ ≤ N`, the tables have encoded size at most `K (N + 1)^K`. -/
theorem tableSize_le_of_count (eC co ko nA pe : ℕ) :
    ∃ K : ℕ, ∀ (N : ℕ) (w : List (Fin R.letters)) (ℓ n : ℕ)
      (f : Fin n → Matrix (R.Reg × WordIdx R.letterDim w) (R.Reg × Unit) L.K)
      (Ks : List (ColKey R (R.Reg × WordIdx R.letterDim w))),
      ℓ ≤ N → n ≤ nA * (N + 1) ^ pe → (∀ K ∈ Ks, KeyEntries (eC * (ℓ + 1) ^ 3) f K) →
      Ks.length ≤ co * (ℓ + 1) ^ ko →
      (listBitEncoding (listBitEncoding (listBitEncoding (listBitEncoding (listBitEncoding
        (recPres L).bitEncoding))))).size (semTabC R f Ks) ≤ K * (N + 1) ^ K := by
  set c := Fintype.card R.Reg
  set a1 := 2 * c * (eC + 1) + 2
  set a2 := 2 * nA * (a1 + 1) + 2
  set a3 := 2 * c * (a2 + 1) + 2
  set a4 := 2 * nA * (a3 + 1) + 2
  set a5 := 2 * co * (a4 + 1) + 2
  set E := ko + (pe + (0 + (pe + (0 + 3))))
  refine ⟨a5 + E, fun N w ℓ n f Ks hN hn hks hlen => ?_⟩
  have hQ : 1 ≤ N + 1 := Nat.succ_pos N
  have hℓQ : ℓ + 1 ≤ N + 1 := Nat.succ_le_succ hN
  have heb : ∀ K ∈ Ks, ∀ j j' t t', (recPres L).bitEncoding.size (blocksOfC R f K j j' t t') ≤
      eC * (N + 1) ^ 3 := by
    intro K hK j j' t t'
    exact (hks K hK j j' t t').trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hℓQ 3))
  have hc0 : c ≤ c * (N + 1) ^ 0 := by simp
  have hl1 : 2 * (c * (eC * (N + 1) ^ 3 + 1) + 1) ≤ a1 * (N + 1) ^ (0 + 3) := list_level_le hQ hc0 le_rfl
  have hl2 : 2 * (n * (2 * (c * (eC * (N + 1) ^ 3 + 1) + 1) + 1) + 1) ≤ a2 * (N + 1) ^ (pe + (0 + 3)) :=
    list_level_le hQ hn hl1
  have hl3 : 2 * (c * (2 * (n * (2 * (c * (eC * (N + 1) ^ 3 + 1) + 1) + 1) + 1) + 1) + 1) ≤
      a3 * (N + 1) ^ (0 + (pe + (0 + 3))) := list_level_le hQ hc0 hl2
  have hl4 : 2 * (n * (2 * (c * (2 * (n * (2 * (c * (eC * (N + 1) ^ 3 + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) ≤
      a4 * (N + 1) ^ (pe + (0 + (pe + (0 + 3)))) := list_level_le hQ hn hl3
  have hops' : Ks.length ≤ co * (N + 1) ^ ko := hlen.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hℓQ _))
  have hblk : ∀ K ∈ Ks, (listBitEncoding (listBitEncoding (listBitEncoding (listBitEncoding
      (recPres L).bitEncoding)))).size (encBlk (blocksOfC R f K)) ≤ a4 * (N + 1) ^ (pe + (0 + (pe + (0 + 3)))) :=
    fun K hK => (encBlk_size_le _ _ _ (heb K hK)).trans hl4
  have htot : (listBitEncoding (listBitEncoding (listBitEncoding (listBitEncoding (listBitEncoding
      (recPres L).bitEncoding))))).size (semTabC R f Ks) ≤ a5 * (N + 1) ^ E := by
    unfold semTabC
    refine (listBitEncoding_size_le _ _ (a4 * (N + 1) ^ (pe + (0 + (pe + (0 + 3))))) fun v hv => ?_).trans ?_
    · obtain ⟨K, hK, rfl⟩ := List.mem_map.mp hv
      exact hblk K hK
    · rw [List.length_map]
      exact list_level_le hQ hops' le_rfl
  calc _ ≤ a5 * (N + 1) ^ E := htot
    _ ≤ (a5 + E) * (N + 1) ^ (a5 + E) :=
      Nat.mul_le_mul (Nat.le_add_right _ _) (Nat.pow_le_pow_right hQ (Nat.le_add_left _ _))

/-- **The encoded size of the vector tables of a node** (Theorem 15.20): for a family of at most
`nA (N + 1)^pe` members, at
most `cv` vectors whose pairings with the members have size at most `eV (ℓ + 1)³`, at a level `ℓ ≤ N`, the vector
tables have encoded size at most `K (N + 1)^K`. -/
theorem vtabSize_le_of_count (eV cv nA pe : ℕ) :
    ∃ K : ℕ, ∀ (N : ℕ) (w : List (Fin R.letters)) (ℓ n : ℕ)
      (f : Fin n → Matrix (R.Reg × WordIdx R.letterDim w) (R.Reg × Unit) L.K)
      (vops : List (Matrix (R.Reg × WordIdx R.letterDim w) (R.Reg × Unit) L.K)),
      ℓ ≤ N → n ≤ nA * (N + 1) ^ pe →
      (∀ v ∈ vops, ∀ j p q, (recPres L).bitEncoding.size ((R.adj (f j) * v) p q) ≤ eV * (ℓ + 1) ^ 3) →
      vops.length ≤ cv →
      (listBitEncoding (listBitEncoding (listBitEncoding (listBitEncoding
        (recPres L).bitEncoding)))).size (vTab R f vops) ≤ K * (N + 1) ^ K := by
  set c := Fintype.card R.Reg
  set a1 := 2 * c * (eV + 1) + 2
  set a2 := 2 * c * (a1 + 1) + 2
  set a3 := 2 * nA * (a2 + 1) + 2
  set a4 := 2 * cv * (a3 + 1) + 2
  set E := 0 + (pe + (0 + (0 + 3)))
  refine ⟨a4 + E, fun N w ℓ n f vops hN hn hvs hlen => ?_⟩
  have hQ : 1 ≤ N + 1 := Nat.succ_pos N
  have hℓQ : ℓ + 1 ≤ N + 1 := Nat.succ_le_succ hN
  have heb : ∀ v ∈ vops, ∀ j p q, (recPres L).bitEncoding.size ((R.adj (f j) * v) p q) ≤ eV * (N + 1) ^ 3 := by
    intro v hv j p q
    exact (hvs v hv j p q).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hℓQ 3))
  have hc0 : c ≤ c * (N + 1) ^ 0 := by simp
  have hl1 : 2 * (c * (eV * (N + 1) ^ 3 + 1) + 1) ≤ a1 * (N + 1) ^ (0 + 3) := list_level_le hQ hc0 le_rfl
  have hl2 : 2 * (c * (2 * (c * (eV * (N + 1) ^ 3 + 1) + 1) + 1) + 1) ≤ a2 * (N + 1) ^ (0 + (0 + 3)) :=
    list_level_le hQ hc0 hl1
  have hl3 : 2 * (n * (2 * (c * (2 * (c * (eV * (N + 1) ^ 3 + 1) + 1) + 1) + 1) + 1) + 1) ≤
      a3 * (N + 1) ^ (pe + (0 + (0 + 3))) := list_level_le hQ hn hl2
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

/-! ## The caps of the fold -/

/-- **The value of a node with a bounded number of members** (Section 15): its tables are those of a family of at
most `nA (N + 1)^pe` members on a word of letters at keys on columns with entries of size `O((ℓ + 1)³)` at a level
`ℓ ≤ N`, at most `co (ℓ + 1)^ko` keys, its vector tables those of the family at at most `cv` vectors with pairings of
size `O((ℓ + 1)³)`, its labels as many as the members, of length at most `N` with entries at most `cr`. -/
def NodeCount (eC co ko eV cv cr nA pe N : ℕ) (x : NodeVal L.K) : Prop :=
  ∃ (w : List (Fin R.letters)) (ℓ n : ℕ) (f : Fin n → Matrix (R.Reg × WordIdx R.letterDim w) (R.Reg × Unit) L.K)
    (Ks : List (ColKey R (R.Reg × WordIdx R.letterDim w)))
    (vops : List (Matrix (R.Reg × WordIdx R.letterDim w) (R.Reg × Unit) L.K)),
    ℓ ≤ N ∧ n ≤ nA * (N + 1) ^ pe ∧ x.1 = semTabC R f Ks ∧ x.2.1 = vTab R f vops ∧ x.2.2.length = n ∧
    (∀ K ∈ Ks, KeyEntries (eC * (ℓ + 1) ^ 3) f K) ∧ Ks.length ≤ co * (ℓ + 1) ^ ko ∧
    (∀ v ∈ vops, ∀ j p q, (recPres L).bitEncoding.size ((R.adj (f j) * v) p q) ≤ eV * (ℓ + 1) ^ 3) ∧
    vops.length ≤ cv ∧ (∀ ℓ' ∈ x.2.2, ℓ'.length ≤ N ∧ ∀ p ∈ ℓ', p.1 ≤ cr ∧ p.2 ≤ cr)

/-- **The cap of the fold with an extension for nodes with a bounded number of members** (Section 15): there is `K`
such that, whenever every value of a tree is the value of a node with a bounded number of members (`NodeCount`) with
an extra component of size at most `Ke (N + 1)^Ke`, every value of the tree has encoded size at most `K (N + 1)^K`. -/
theorem treeFoldX_capCount (eC co ko eV cv cr nA pe Ke : ℕ) (conj : L.K →+* L.K) (c : ℕ) (X : FoldExt (recPres L)) :
    ∃ K : ℕ, ∀ (N : ℕ) (t : JVTreeX L.K X.E),
      (∀ x ∈ t.evals conj c X, NodeCount R eC co ko eV cv cr nA pe N x.1 ∧ X.bits.size x.2 ≤ Ke * (N + 1) ^ Ke) →
      ∀ x ∈ t.evals conj c X, (valXBits (recPres L) X).size x ≤ K * (N + 1) ^ K := by
  obtain ⟨K1, hK1⟩ := tableSize_le_of_count R eC co ko nA pe
  obtain ⟨K2, hK2⟩ := vtabSize_le_of_count R eV cv nA pe
  obtain ⟨K3, hK3⟩ := labelsSize_le nA pe cr
  set M := K1 + K2 + K3 + Ke
  refine ⟨4 * K1 + 4 * K2 + 2 * K3 + Ke + 5 + M, fun N t h x hx => ?_⟩
  obtain ⟨⟨w, ℓ, n, f, Ks, vops, hN, hn, hT, hV, hL, hks, hlen, hvs, hvlen, hent⟩, hE⟩ := h x hx
  have hQ : 1 ≤ N + 1 := Nat.succ_pos N
  have hT' := hK1 N w ℓ n f Ks hN hn hks hlen
  have hV' := hK2 N w ℓ n f vops hN hn hvs hvlen
  have hL' := hK3 N x.1.2.2 (hL ▸ hn) hent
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

/-- **The value of a node with a bounded number of members and an extra component of polynomial size has polynomial
size** (`treeFoldX_capCount` at a one-leaf tree). -/
theorem nodeCount_size_le (eC co ko eV cv cr nA pe Ke : ℕ) (conj : L.K →+* L.K) (c : ℕ) (X : FoldExt (recPres L)) :
    ∃ K : ℕ, ∀ (N : ℕ) (x : NodeVal L.K) (e : X.E), NodeCount R eC co ko eV cv cr nA pe N x →
      X.bits.size e ≤ Ke * (N + 1) ^ Ke → (valXBits (recPres L) X).size (x, e) ≤ K * (N + 1) ^ K := by
  obtain ⟨K, hK⟩ := treeFoldX_capCount R eC co ko eV cv cr nA pe Ke conj c X
  refine ⟨K, fun N x e hx he => hK N (.leaf x e) (fun y hy => ?_) (x, e) (by simp [JVTreeX.evals])⟩
  simp only [JVTreeX.evals, List.mem_singleton] at hy
  subst hy
  exact ⟨hx, he⟩

/-- **The cap of the fold of a comb from bounds of the numbers of members** (Section 15): there is `K` such that, for
every tree of at most `2N + 1` nodes whose static data are within `(cS (N + 1)^kS, Kl (N + 1)^Kl)` and each of whose
values is either the value of a node with a bounded number of members (`NodeCount`) or of size at most `c₁`, every
value of the tree has encoded size at most `K (N + 1)^K`. -/
theorem combX_capCount (eC co ko eV cv cr nA pe cS kS Kl c₁ : ℕ) (conj₀ conj : L.K →+* L.K) (c₀ c d np : ℕ) :
    ∃ K : ℕ, ∀ (N : ℕ) (t : JVTreeX L.K (CombExt.combX (recPres L) conj c d np).E),
      t.size ≤ 2 * N + 1 →
      CombExt.StaticOK (recPres L) conj c d np (cS * (N + 1) ^ kS) (Kl * (N + 1) ^ Kl) t →
      (∀ x ∈ t.evals conj₀ c₀ (CombExt.combX (recPres L) conj c d np),
        NodeCount R eC co ko eV cv cr nA pe N x.1 ∨
          (valXBits (recPres L) (CombExt.combX (recPres L) conj c d np)).size x ≤ c₁) →
      ∀ x ∈ t.evals conj₀ c₀ (CombExt.combX (recPres L) conj c d np),
        (valXBits (recPres L) (CombExt.combX (recPres L) conj c d np)).size x ≤ K * (N + 1) ^ K := by
  obtain ⟨K₁, hK₁⟩ := tableSize_le_of_count R eC co ko nA pe
  obtain ⟨c₂, e₁, hoj⟩ := CombExt.opJoin_size_le (recPres L) conj c
  set K₁' := K₁ + c₁ with hK₁'
  obtain ⟨M, hM⟩ : ∃ M, M = K₁' + Kl + cS + kS + c₂ * (2 * K₁' + 2) ^ e₁ + K₁' * e₁ + 1 := ⟨_, rfl⟩
  obtain ⟨K, hK⟩ := nodeCount_size_le R eC co ko eV cv cr nA pe ((44 + 8 * d) * (M * M) + 2 * M)
    conj₀ c₀ (CombExt.combX (recPres L) conj c d np)
  refine ⟨K + c₁, fun N t hsz hS h x hx => ?_⟩
  have hQ : 1 ≤ N + 1 := Nat.succ_pos N
  have hQK : 1 ≤ (N + 1) ^ K₁ := Nat.one_le_pow _ _ hQ
  -- the tables of all values
  have hTt : ∀ y ∈ t.evals conj₀ c₀ (CombExt.combX (recPres L) conj c d np),
      (listBitEncoding (listBitEncoding (listBitEncoding (listBitEncoding (listBitEncoding
        (recPres L).bitEncoding))))).size y.1.1 ≤ K₁' * (N + 1) ^ K₁ := fun y hy => by
    rcases h y hy with hy' | hy'
    · obtain ⟨w, ℓ, n, f, Ks, vops, hN, hn, hT, -, -, hks, hlen, -⟩ := hy'
      rw [hT]
      refine (hK₁ N w ℓ n f Ks hN hn hks hlen).trans ?_
      exact Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
    · refine (tabSize_le_valSize _ y).trans (hy'.trans ?_)
      calc c₁ ≤ K₁' := Nat.le_add_left _ _
        _ = K₁' * 1 := (mul_one _).symm
        _ ≤ K₁' * (N + 1) ^ K₁ := Nat.mul_le_mul_left _ hQK
  have hP : ∀ T : Tab (recPres L).K, (listBitEncoding (listBitEncoding (listBitEncoding (listBitEncoding
      (listBitEncoding (recPres L).bitEncoding))))).size T ≤ K₁' * (N + 1) ^ K₁ →
      (prodBitEncoding (listBitEncoding natBitEncoding) (listBitEncoding (listBitEncoding
        (recPres L).bitEncoding))).size ((OpJoin.opJoinProgram (recPres L) conj c).run (T, 0)) ≤
        c₂ * (2 * (K₁' * (N + 1) ^ K₁) + 2) ^ e₁ := fun T hT' =>
    (hoj T).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
  have hrec := (CombExt.recOK_evals (recPres L) conj c d np conj₀ c₀ hP t hS hTt).2 x hx
  rcases h x hx with hx' | hx'
  swap
  · calc _ ≤ c₁ := hx'
      _ = c₁ * 1 := (mul_one _).symm
      _ ≤ (K + c₁) * (N + 1) ^ (K + c₁) := Nat.mul_le_mul (Nat.le_add_left _ _) (Nat.one_le_pow _ _ hQ)
  -- the record of the value
  have hE : (CombExt.combEBits (recPres L)).size x.2 ≤
      ((44 + 8 * d) * (M * M) + 2 * M) * (N + 1) ^ ((44 + 8 * d) * (M * M) + 2 * M) := by
    refine (CombExt.combEBits_size_le_of_recOK (recPres L) d hrec).trans ?_
    obtain ⟨W, hW⟩ : ∃ W, W = M * (N + 1) ^ M := ⟨_, rfl⟩
    have hM1 : 1 ≤ M := by omega
    have hQM : ∀ k, k ≤ M → (N + 1) ^ k ≤ (N + 1) ^ M := fun k hk => Nat.pow_le_pow_right hQ hk
    have hQ1 : 1 ≤ (N + 1) ^ M := Nat.one_le_pow _ _ hQ
    have hW1 : 1 ≤ W := by
      rw [hW]
      calc 1 = 1 * 1 := rfl
        _ ≤ M * (N + 1) ^ M := Nat.mul_le_mul hM1 hQ1
    have hle : ∀ a k, a ≤ M → k ≤ M → a * (N + 1) ^ k ≤ W := fun a k ha hk => by
      rw [hW]; exact Nat.mul_le_mul ha (hQM k hk)
    have hBL : Kl * (N + 1) ^ Kl ≤ W := hle _ _ (by omega) (by omega)
    have hBS : cS * (N + 1) ^ kS ≤ W := hle _ _ (by omega) (by omega)
    have hBP : c₂ * (2 * (K₁' * (N + 1) ^ K₁) + 2) ^ e₁ ≤ W := by
      have h1 : 2 * (K₁' * (N + 1) ^ K₁) + 2 ≤ (2 * K₁' + 2) * (N + 1) ^ K₁ := by nlinarith
      calc c₂ * (2 * (K₁' * (N + 1) ^ K₁) + 2) ^ e₁ ≤ c₂ * ((2 * K₁' + 2) * (N + 1) ^ K₁) ^ e₁ :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h1 _)
        _ = c₂ * (2 * K₁' + 2) ^ e₁ * (N + 1) ^ (K₁ * e₁) := by rw [mul_pow, ← pow_mul]; ring
        _ ≤ W := hle _ _ (by omega) (by
            have : K₁ * e₁ ≤ K₁' * e₁ := Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
            omega)
    have hNW : 2 * N + 1 ≤ 2 * W := by
      have h1 : N + 1 ≤ (N + 1) ^ M := by
        calc N + 1 = (N + 1) ^ 1 := (pow_one _).symm
          _ ≤ (N + 1) ^ M := hQM 1 hM1
      have h2 : (N + 1) ^ M ≤ W := by rw [hW]; exact Nat.le_mul_of_pos_left _ (by omega)
      omega
    have hH : Kl * (N + 1) ^ Kl + t.size ≤ 3 * W := by omega
    have hWW : W ≤ W * W := Nat.le_mul_of_pos_right _ hW1
    have hWd : W * d ≤ W * W * d := Nat.mul_le_mul_right _ hWW
    have hprod : (Kl * (N + 1) ^ Kl + t.size) * (Kl * (N + 1) ^ Kl + c₂ * (2 * (K₁' * (N + 1) ^ K₁) + 2) ^ e₁ + 1)
        ≤ 6 * (W * W) + 3 * W := by
      calc _ ≤ (3 * W) * (2 * W + 1) := Nat.mul_le_mul hH (by omega)
        _ = 6 * (W * W) + 3 * W := by ring
    have hprod2 : (Kl * (N + 1) ^ Kl + c₂ * (2 * (K₁' * (N + 1) ^ K₁) + 2) ^ e₁) * d ≤ 2 * (W * d) := by
      calc _ ≤ (2 * W) * d := Nat.mul_le_mul_right _ (by omega)
        _ = 2 * (W * d) := by ring
    have hfin : 44 * (W * W) + 8 * (W * W * d) = (44 + 8 * d) * (M * M) * (N + 1) ^ (2 * M) := by
      rw [hW]; ring
    calc _ ≤ 44 * (W * W) + 8 * (W * W * d) := by omega
      _ = (44 + 8 * d) * (M * M) * (N + 1) ^ (2 * M) := hfin
      _ ≤ ((44 + 8 * d) * (M * M) + 2 * M) * (N + 1) ^ ((44 + 8 * d) * (M * M) + 2 * M) :=
        Nat.mul_le_mul (Nat.le_add_right _ _) (Nat.pow_le_pow_right hQ (Nat.le_add_left _ _))
  have hfin := hK N x.1 x.2 hx' hE
  calc _ ≤ K * (N + 1) ^ K := hfin
    _ ≤ (K + c₁) * (N + 1) ^ (K + c₁) :=
      Nat.mul_le_mul (Nat.le_add_right _ _) (Nat.pow_le_pow_right hQ (Nat.le_add_right _ _))

end Height

end SymPlGH.Evaluation.Odd.Record
