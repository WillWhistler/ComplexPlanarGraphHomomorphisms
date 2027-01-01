module

public import SymPlGH.Decision.Bounded.Combine
public import SymPlGH.Decision.Bounded.FactorAt

/-!
# Bounded sharp data (Section 44)

Lemma 43.8: there is a computable bound on the lengths of the maps `b` of
Lemma 43.2 and the added symmetric states that gives passing data, including the variable checks. In a target
with central symmetric letters, `a` jointly faithful ordinary readings of dimensions at most `p` (`JointRead`,
Lemma 43.1 with Theorem 13.32; one ordinary fibre is the case `a = 1`), duals of the remainders and of the words,
and isometric pair comparisons with words of length at most `e`: for any length function `Gl` with
`Gl m ≥ 2m + 2e + 4`, some `m = m_a`, `a ≤ r + b`, along `m_0 = 6`, `m_{a+1} = 2(Gl(m_a) + m_a)` carries maps `b` on
words of length at most `m` and the symmetry `stSpaces m` (cups and all states of length at most `m`) passing every
check of Lemma 43.2, with `H` all maps at `|U| + |V| ≤ Gl m` (`exists_boundedSharpData`), with at most
`dim End(R̄_i R_j)` maps `b` for each pair, on right-nested words (`exists_boundedSharpData_card`).
Here `r` is the total dimension of the endomorphism spaces `End(R̄_i R_j)` and `b` the height of the tree of
leading monomials in `ℕ^K`, `K ≥ 2ap²` holding the real coordinates of the tuples of unitaries of the readings
(`jcoordEmb`), with bound `j ↦ m_{r+j+1}`. The wraps of Section 44 enter through `Gl`.
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Bounded

open CategoryTheory MonoidalCategory
open SymPlGH.CompactOpening SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Words
open SymPlGH.Decision.Spaces.Sharp SymPlGH.Decision.Spaces.Pair SymPlGH.Decision.Compile.Bal
open SymPlGH.Decision.Spaces.Fibres SymPlGH.Decision.Compile

universe u v

/-- The real coordinates of `a` matrices of sizes `n i ≤ p` placed among `K ≥ 2ap²` variables. -/
def jcoordEmb {a p K : ℕ} (n : Fin a → ℕ) (hn : ∀ i, n i ≤ p) (h : a * (2 * p * p) ≤ K) :
    (Σ i, Fin (n i) × Fin (n i) × Bool) ↪ Fin K :=
  (Fintype.equivFin (Σ i, Fin (n i) × Fin (n i) × Bool)).toEmbedding.trans (Fin.castLEEmb (by
    rw [Fintype.card_sigma]
    refine le_trans ?_ h
    calc ∑ i, Fintype.card (Fin (n i) × Fin (n i) × Bool) ≤ ∑ _i : Fin a, 2 * p * p :=
          Finset.sum_le_sum fun i _ => by
            simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
            have := hn i
            nlinarith
      _ = a * (2 * p * p) := by simp))

/-- The sequence of lengths: `m_0 = 6`, `m_{a+1} = 2(Gl(m_a) + m_a)`. -/
def sharpSeq (Gl : ℕ → ℕ) : ℕ → ℕ := mseq (fun m => 2 * (Gl m + m)) 6

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]
variable {κ : Type} {R : κ → C} {D : Bool → C} {d : MonoidalDagger C}

/-- **Bounded sharp data** (Section 44), with at most `dim End(R̄_i R_j)` maps `b` for each pair, on
right-nested words. -/
theorem exists_boundedSharpData_card [Fintype κ] (hF : FixedTensorsStatement)
    (rows : ∀ X : C, d.toComplexDagger.RowState X) (fin : ∀ X Y : C, FiniteDimensional ℂ (X ⟶ Y))
    (Z : CentralLetters D d) {r : 𝟙_ C ⟶ D false ⊗ D true} {s : 𝟙_ C ⟶ D true ⊗ D false} {p : ℕ}
    (J : JointRead Z r s p) {K : ℕ} (hK : J.a * (2 * p * p) ≤ K)
    (dR : Option κ → C) (pairR : ∀ i, ExactPairing (dR i) (rem R i))
    (dw : Word Bool → Word Bool) (pairW : ∀ V, ExactPairing (real D (dw V)) (real D V))
    (hdw : ∀ V, wlen (dw V) = wlen V) (E : Decompositions κ Bool R D) (hE : E.Isometric d) {e : ℕ}
    (hEl : ∀ i l, ∀ x ∈ E.blocks i l, wlen x.2.1 ≤ e) (Gl : ℕ → ℕ) (hGl : ∀ m, 2 * m + 2 * e + 4 ≤ Gl m) :
    ∃ a ≤ (∑ t : Option κ × Option κ, Module.finrank ℂ (dR t.1 ⊗ rem R t.2 ⟶ dR t.1 ⊗ rem R t.2)) +
        SymPlGH.Decision.Bounds.treeHeight K (fun j => sharpSeq Gl
          ((∑ t : Option κ × Option κ, Module.finrank ℂ (dR t.1 ⊗ rem R t.2 ⟶ dR t.1 ⊗ rem R t.2)) + (j + 1))),
      ∃ bs : RemainderMaps κ Bool R D, (∀ i j, Finite (bs.idx i j)) ∧
        (∀ i j, Nat.card (bs.idx i j) ≤ Module.finrank ℂ (dR i ⊗ rem R j ⟶ dR i ⊗ rem R j)) ∧
        (∀ i j (x : bs.idx i j), ∃ l : List Bool, bs.word x = canonL l ∧ l.length ≤ sharpSeq Gl a) ∧
        (∀ i j (x : bs.idx i j), wlen (bs.word x) ≤ sharpSeq Gl a) ∧
        AppendChecks (stSpaces (d := d) fin r s (sharpSeq Gl a)) bs (centralPassages R Z) E
          (listGens (stGens fin r s (sharpSeq Gl a))) ∧
        (∀ g ∈ stGens fin r s (sharpSeq Gl a), g.2.2 ∈ (stSpaces (d := d) fin r s (sharpSeq Gl a)).S g.1 g.2.1) ∧
        ∀ i U j V, wlen U + wlen V ≤ Gl (sharpSeq Gl a) →
          H (stSpaces (d := d) fin r s (sharpSeq Gl a)) bs i U j V = ⊤ := by
  have hg : ∀ m, m ≤ 2 * (Gl m + m) := fun m => by omega
  obtain ⟨a, ha, hQ, hS⟩ := exists_stable_interval fin dR dw pairW hdw J hF (jcoordEmb J.n J.n_le hK)
    (fun m => 2 * (Gl m + m)) hg (le_refl 6)
  refine ⟨a, ha, ?_⟩
  set m := sharpSeq Gl a
  have hQ' : ∀ i j, throughSpan (real D) (fun w => wlen w ≤ Gl m) (dR i ⊗ rem R j) ≤
      throughSpan (real D) (fun w => wlen w ≤ m) (dR i ⊗ rem R j) := fun i j => by
    refine le_trans (throughSpan_mono (real D) (fun w hw => ?_) _) (hQ (i, j)).le
    simp only [m, sharpSeq] at hw
    omega
  obtain ⟨bs, hbs, hcard, hcan, hbw, hfac⟩ := exists_remainderMaps_at_card rows fin dR pairR dw pairW hdw hQ'
  have hS' : ∀ U V, (stSpaces (d := d) fin r s (2 * (Gl m + m))).S U V ≤ (stSpaces (d := d) fin r s m).S U V :=
    hS
  obtain ⟨hA, hsg, hH⟩ := passing_of_stable_core fin r s dw pairW hdw Z E hE hEl bs hbw hfac hS' (hGl m)
  exact ⟨bs, hbs, hcard, hcan, hbw, hA, hsg, hH⟩

end SymPlGH.Decision.Bounded
