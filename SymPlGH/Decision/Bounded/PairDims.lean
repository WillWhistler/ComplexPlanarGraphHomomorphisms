module

public import SymPlGH.Decision.Bounded.Dims
public import SymPlGH.Decision.Spaces.Pair.Duals
public import SymPlGH.Decision.Spaces.Pair.Remainders

/-!
# Sizes of the letters and remainders of the pair criterion (Theorem 43.9)

Theorem 43.9, for the construction of the pair criterion. With `n` generators
realized with at most `p` coordinates, central letters realized with at most `c` coordinates (`c ≤ p²` when
each `Z_P` is a summand of `P P`) and a reference of dimension at most `k`:

* a word of positive length `w` in letters of size at most `c` has size at most `c ^ w`
  (`card_real_le_pow`), for every size submultiplicative on tensor products and invariant under isomorphisms
  (`real_le_pow_of`);
* the letters `D` and `D̄` have at most `(n + n²) c²` coordinates (`card_letter_true_le`,
  `card_letter_false_le`, Theorem 43.9), the conjugates of the pieces being realized within the
  reversed words of conjugate letters (`card_dual_eq`, `card_rigidDual_le`);
* `L` has at most `n c` coordinates, and so has its conjugate (`card_L_le`, `card_Lpair_dual_le`);
* a remainder `L^ε P_{q₁} ⋯ P_{q_j}` and its conjugate have at most `max k (n c) · p^n · k` coordinates
  (`card_rem_le`, `card_dualRem_le`).
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Bounded

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.CompactOpening SymPlGH.ComplexDagger SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Pair
open SymPlGH.Evaluation.Odd.Chains SymPlGH.Evaluation.Odd.Chains.BimCat SymPlGH.Decision.Compile.Bal
open SymPlGH.Decision.Spaces.Fibres SymPlGH.Decision.Spaces.Words SymPlGH.Decision.Spaces.Sharp

universe u v

attribute [local instance] karoubiLinear
attribute [local instance] IdempotentCompletion.monoidal
attribute [local instance] CompactOpening.karoubi_monoidal_preadditive
attribute [local instance] CompactOpening.karoubi_monoidal_linear

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}
  {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K} (G : BimFunctor d F)
variable {Λ : Type} {Zl : Λ → C}

/-- A word without letters is isomorphic to the unit. -/
theorem nonempty_iso_unit_of_wlen {L : Type} (D : L → C) : ∀ U : Word L, wlen U = 0 →
    Nonempty (real D U ≅ 𝟙_ C)
  | .empty, _ => ⟨Iso.refl _⟩
  | .letter _, h => absurd h (by simp [wlen])
  | .tensor U V, h => by
    have h' : wlen U + wlen V = 0 := h
    obtain ⟨e⟩ := nonempty_iso_unit_of_wlen D U (by omega)
    obtain ⟨f⟩ := nonempty_iso_unit_of_wlen D V (by omega)
    exact ⟨tensorIso e f ≪≫ λ_ _⟩

/-- **Words of positive length in letters of size at most `c`** have size at most `c ^ |U|`, for a size
submultiplicative on tensor products and invariant under isomorphisms. -/
theorem real_le_pow_of {M : Type*} [Category M] [MonoidalCategory M] [Preadditive M] [Linear ℂ M]
    [MonoidalPreadditive M] [MonoidalLinear ℂ M] (s : M → ℕ) (hs : ∀ X Y : M, s (X ⊗ Y) ≤ s X * s Y)
    (hiso : ∀ {X Y : M}, (X ≅ Y) → s X = s Y) {L : Type} (D : L → M) (c : ℕ) (hc : ∀ a, s (D a) ≤ c) :
    ∀ U : Word L, 0 < wlen U → s (real D U) ≤ c ^ wlen U
  | .empty, h => absurd h (by simp [Fibres.wlen])
  | .letter a, _ => by simpa [Fibres.wlen, real] using hc a
  | .tensor U V, h => by
    have hw : wlen (Word.tensor U V) = wlen U + wlen V := rfl
    rcases Nat.eq_zero_or_pos (wlen U) with hU | hU
    · have hV : 0 < wlen V := by rw [hw] at h; omega
      obtain ⟨e⟩ := nonempty_iso_unit_of_wlen D U hU
      rw [hiso (show real D (.tensor U V) ≅ real D V from tensorIso e (Iso.refl _) ≪≫ λ_ _), hw, hU, zero_add]
      exact real_le_pow_of s hs hiso D c hc V hV
    rcases Nat.eq_zero_or_pos (wlen V) with hV | hV
    · obtain ⟨e⟩ := nonempty_iso_unit_of_wlen D V hV
      rw [hiso (show real D (.tensor U V) ≅ real D U from tensorIso (Iso.refl _) e ≪≫ ρ_ _), hw, hV, add_zero]
      exact real_le_pow_of s hs hiso D c hc U hU
    rw [hw, pow_add]
    exact (hs (real D U) (real D V)).trans
      (Nat.mul_le_mul (real_le_pow_of s hs hiso D c hc U hU) (real_le_pow_of s hs hiso D c hc V hV))

/-- Words of positive length in letters realized with at most `c` coordinates. -/
theorem card_real_le_pow {L : Type} (D : L → C) (c : ℕ)
    (hc : ∀ a, Fintype.card (G.obj (D a)).bim.ι ≤ c) :
    ∀ U : Word L, 0 < wlen U → Fintype.card (G.obj (real D U)).bim.ι ≤ c ^ wlen U :=
  real_le_pow_of (fun X => Fintype.card (G.obj X).bim.ι) (card_tensor_obj_le G) (fun e => card_obj_eq G e) D c hc


section Letter

variable {Z : CentralLetters Zl d}

/-- **A realized range of central words** has at most the size of its realized word. -/
theorem card_realizeObj_le (X : CentralRanges Z) :
    Fintype.card (G.ranges.obj (realizeObj Z X)).bim.ι ≤ Fintype.card (G.obj (real Zl X.obj.X.obj)).bim.ι :=
  card_ranges_le G (realizeObj Z X)

variable (U : PairSetup d Zl) {Γ : Type} [Fintype Γ] (lt : Γ → Λ) (sums : HasOrthSums d)

/-- If every letter realizes with at most `c` coordinates, every summand realizes with at most `c *
    c` coordinates. -/
theorem card_summand_le {c : ℕ} (hc1 : 1 ≤ c) (hc : ∀ a, Fintype.card (G.obj (Zl a)).bim.ι ≤ c)
    (k : Fin (Fintype.card (Γ ⊕ (Γ × Γ)))) :
    Fintype.card (G.ranges.obj (U.summand lt k)).bim.ι ≤ c * c := by
  refine (card_realizeObj_le G _).trans ?_
  rcases h : (PairSetup.pieceEquiv (Γ := Γ)).symm k with g | ⟨g, g'⟩
  · change Fintype.card (G.obj (real Zl (.letter (lt g)))).bim.ι ≤ c * c
    have := card_real_le_pow G Zl c hc (.letter (lt g)) (by simp [wlen])
    simp only [wlen, pow_one] at this
    nlinarith
  · change Fintype.card (G.obj (real Zl (.tensor (.letter (lt g)) (.letter (lt g'))))).bim.ι ≤ c * c
    have := card_real_le_pow G Zl c hc (.tensor (.letter (lt g)) (.letter (lt g'))) (by simp [wlen])
    simpa [wlen, pow_two] using this

/-- **The size of the letter `D`** (Theorem 43.9). -/
theorem card_letter_true_le {c : ℕ} (hc1 : 1 ≤ c) (hc : ∀ a, Fintype.card (G.obj (Zl a)).bim.ι ≤ c) :
    Fintype.card (G.ranges.obj (U.letter lt sums true)).bim.ι ≤
      (Fintype.card Γ + Fintype.card Γ * Fintype.card Γ) * (c * c) := by
  refine (card_le_of_orthDecomp G.ranges (U.letterDecomp lt sums)).trans ?_
  refine (Finset.sum_le_sum fun k _ => card_summand_le G U lt hc1 hc k).trans ?_
  simp [Finset.sum_const, Fintype.card_sum, Fintype.card_prod]

end Letter


section Duals

variable {Z : CentralLetters Zl d}

/-- The realization of an isomorphism of ranges of central words. -/
def realizeIso {X Y : CentralRanges Z} (e : X ≅ Y) : realizeObj Z X ≅ realizeObj Z Y where
  hom := realize e.hom
  inv := realize e.inv
  hom_inv_id := by rw [← realize_comp, e.hom_inv_id, realize_id]
  inv_hom_id := by rw [← realize_comp, e.inv_hom_id, realize_id]

/-- **Any conjugate of a range is realized with the size of the right dual.** -/
theorem card_dual_eq [RightRigidCategory (CentralRanges Z)] (X : CentralRanges Z)
    (P : SymPlGH.Tensor.Symmetry.ConjugatePair (DaggerKaroubi.monoidalDagger (centralDagger Z)) X) :
    Fintype.card (G.ranges.obj (realizeObj Z P.dual)).bim.ι =
      Fintype.card (G.ranges.obj (realizeObj Z Xᘁ)).bim.ι :=
  card_obj_eq G.ranges (realizeIso (rightDualIso P.exactPairing inferInstance))

end Duals


section Rigid

variable (U : PairSetup d Zl)

/-- **The right dual of a range of central words** is realized within the dual word. -/
theorem card_rigidDual_le (X : CentralRanges U.Z) :
    letI := U.rigid
    Fintype.card (G.ranges.obj (realizeObj U.Z Xᘁ)).bim.ι ≤
      Fintype.card (G.obj (real Zl (dualWord U.Q X.obj.X.obj))).bim.ι := by
  let _ := U.rigid
  exact card_realizeObj_le G _

end Rigid


section LetterBar

variable (U : PairSetup d Zl) {Γ : Type} [Fintype Γ] (lt : Γ → Λ) (sums : HasOrthSums d)

/-- If every letter realizes with at most `c` coordinates, every conjugate summand realizes with at
    most `c * c` coordinates. -/
theorem card_summandBar_le {c : ℕ} (hc1 : 1 ≤ c) (hc : ∀ a, Fintype.card (G.obj (Zl a)).bim.ι ≤ c)
    (k : Fin (Fintype.card (Γ ⊕ (Γ × Γ)))) :
    Fintype.card (G.ranges.obj (U.summandBar lt k)).bim.ι ≤ c * c := by
  let _ := U.rigid
  have e := card_dual_eq G (U.piece lt ((PairSetup.pieceEquiv (Γ := Γ)).symm k))
    (U.piecePair lt ((PairSetup.pieceEquiv (Γ := Γ)).symm k))
  change Fintype.card (G.ranges.obj (realizeObj U.Z (U.piecePair lt _).dual)).bim.ι ≤ c * c
  rw [e]
  refine (card_rigidDual_le G U _).trans ?_
  rcases (PairSetup.pieceEquiv (Γ := Γ)).symm k with g | ⟨g, g'⟩
  · change Fintype.card (G.obj (real Zl (.letter (U.Q.conj (lt g))))).bim.ι ≤ c * c
    have := card_real_le_pow G Zl c hc (.letter (U.Q.conj (lt g))) (by simp [wlen])
    simp only [wlen, pow_one] at this
    nlinarith
  · change Fintype.card (G.obj (real Zl (.tensor (.letter (U.Q.conj (lt g'))) (.letter (U.Q.conj (lt g)))))).bim.ι ≤
      c * c
    have := card_real_le_pow G Zl c hc (.tensor (.letter (U.Q.conj (lt g'))) (.letter (U.Q.conj (lt g))))
      (by simp [wlen])
    simpa [wlen, pow_two] using this

/-- **The size of the letter `D̄`** (Theorem 43.9). -/
theorem card_letter_false_le {c : ℕ} (hc1 : 1 ≤ c) (hc : ∀ a, Fintype.card (G.obj (Zl a)).bim.ι ≤ c) :
    Fintype.card (G.ranges.obj (U.letter lt sums false)).bim.ι ≤
      (Fintype.card Γ + Fintype.card Γ * Fintype.card Γ) * (c * c) := by
  refine (card_le_of_orthDecomp G.ranges (U.letterBarDecomp lt sums)).trans ?_
  refine (Finset.sum_le_sum fun k _ => card_summandBar_le G U lt hc1 hc k).trans ?_
  simp [Finset.sum_const, Fintype.card_sum, Fintype.card_prod]

end LetterBar


section Remainders

variable (U : PairSetup d Zl) {Γ : Type} [Fintype Γ] (lt : Γ → Λ) (sums : HasOrthSums d)

/-- The range bimodule of the unit has as many coordinates as the base algebra `F.k`. -/
theorem card_unit_ranges : Fintype.card (G.ranges.obj (𝟙_ (TargetRanges d))).bim.ι = F.k :=
  (card_unit_obj G.ranges).trans (by
    change Fintype.card (Fin F.k) = F.k
    exact Fintype.card_fin _)

/-- **The size of `L`.** -/
theorem card_L_le {c : ℕ} (hc : ∀ a, Fintype.card (G.obj (Zl a)).bim.ι ≤ c) :
    Fintype.card (G.ranges.obj (U.Lobj lt sums)).bim.ι ≤ Fintype.card Γ * c := by
  refine (card_le_of_orthDecomp G.ranges (U.Ldecomp lt sums)).trans ?_
  refine (Finset.sum_le_sum (g := fun _ => c) fun k _ => ?_).trans (by simp [Finset.sum_const])
  refine (card_realizeObj_le G _).trans ?_
  change Fintype.card (G.obj (real Zl (.letter (lt _)))).bim.ι ≤ c
  simpa [wlen] using card_real_le_pow G Zl c hc (.letter (lt ((PairSetup.letterEquiv (Γ := Γ)).symm k)))
    (by simp [wlen])

/-- **The size of a power `L^ε`.** -/
theorem card_Lpow_le {c k : ℕ} (hc : ∀ a, Fintype.card (G.obj (Zl a)).bim.ι ≤ c) (hk : F.k ≤ k) (b : Bool) :
    Fintype.card (G.ranges.obj (U.Lpow lt sums b)).bim.ι ≤ max k (Fintype.card Γ * c) := by
  cases b
  · exact (card_unit_ranges G).le.trans (hk.trans (le_max_left _ _))
  · exact (card_L_le G U lt sums hc).trans (le_max_right _ _)

/-- **The size of a word in the generators.** -/
theorem card_listObj_le {L : Type} (Pc : L → C) {p k : ℕ} (hp : ∀ q, Fintype.card (G.obj (Pc q)).bim.ι ≤ p)
    (hk : F.k ≤ k) : ∀ w : List L,
      Fintype.card (G.ranges.obj (Words.listObj (fun q => incl d (Pc q)) w)).bim.ι ≤ p ^ w.length * k
  | [] => by simpa using (card_unit_ranges G).le.trans hk
  | q :: w => by
    refine (card_tensor_obj_le G.ranges _ _).trans ?_
    have h1 : Fintype.card (G.ranges.obj (incl d (Pc q))).bim.ι ≤ p :=
      (card_ranges_le G _).trans (hp q)
    have h2 := card_listObj_le Pc hp hk w
    calc _ ≤ p * (p ^ w.length * k) := Nat.mul_le_mul h1 h2
      _ = p ^ (q :: w).length * k := by simp [pow_succ]; ring

/-- **The conjugate of a negative part** is realized within the conjugate letter. -/
theorem card_negPair_dual_le {c : ℕ} (hc : ∀ a, Fintype.card (G.obj (Zl a)).bim.ι ≤ c)
    (k : Fin (Fintype.card Γ)) :
    Fintype.card (G.ranges.obj (U.negPair lt k).dual).bim.ι ≤ c := by
  let _ := U.rigid
  change Fintype.card (G.ranges.obj (realizeObj U.Z (U.negObj (lt _))ᘁ)).bim.ι ≤ c
  refine (card_rigidDual_le G U _).trans ?_
  change Fintype.card (G.obj (real Zl (.letter (U.Q.conj (lt ((PairSetup.letterEquiv (Γ := Γ)).symm k)))))).bim.ι ≤ c
  simpa [wlen] using card_real_le_pow G Zl c hc
    (.letter (U.Q.conj (lt ((PairSetup.letterEquiv (Γ := Γ)).symm k)))) (by simp [wlen])

/-- **The size of the conjugate of `L^ε`.** -/
theorem card_Lpair_dual_le {c k : ℕ} (hc : ∀ a, Fintype.card (G.obj (Zl a)).bim.ι ≤ c) (hk : F.k ≤ k)
    (b : Bool) :
    Fintype.card (G.ranges.obj (U.Lpair lt sums b).dual).bim.ι ≤ max k (Fintype.card Γ * c) := by
  cases b
  · exact (card_unit_ranges G).le.trans (hk.trans (le_max_left _ _))
  · refine le_trans ?_ (le_max_right _ _)
    refine (card_le_of_orthDecomp G.ranges (U.exists_Lbar lt sums).choose_spec.some).trans ?_
    refine (Finset.sum_le_sum (g := fun _ => c) fun j _ => card_negPair_dual_le G U lt hc j).trans ?_
    simp [Finset.sum_const]

variable [LinearOrder Γ] (Pc : Γ → C) (selfDual : ∀ p, ExactPairing (Pc p) (Pc p))

/-- **The size of the conjugate of a word in the generators.** -/
theorem card_listPair_dual_le {p k : ℕ} (hp : ∀ q, Fintype.card (G.obj (Pc q)).bim.ι ≤ p)
    (hk : F.k ≤ k) : ∀ w : List Γ,
      Fintype.card (G.ranges.obj (PairSetup.listPair Pc selfDual w).dual).bim.ι ≤ p ^ w.length * k
  | [] => by
    change Fintype.card (G.ranges.obj (𝟙_ (TargetRanges d))).bim.ι ≤ p ^ 0 * k
    simpa using (card_unit_ranges G).le.trans hk
  | q :: w => by
    refine (card_tensor_obj_le G.ranges _ _).trans ?_
    have h1 : Fintype.card (G.ranges.obj (incl d (Pc q))).bim.ι ≤ p :=
      (card_ranges_le G _).trans (hp q)
    have h2 := card_listPair_dual_le hp hk w
    calc _ ≤ (p ^ w.length * k) * p := Nat.mul_le_mul h2 h1
      _ = p ^ (q :: w).length * k := by simp [pow_succ]; ring

/-- **The size of a remainder** (for Theorem 43.9). -/
theorem card_rem_le {c p k : ℕ} (hc : ∀ a, Fintype.card (G.obj (Zl a)).bim.ι ≤ c)
    (hp : ∀ q, Fintype.card (G.obj (Pc q)).bim.ι ≤ p) (hp1 : 1 ≤ p) (hk : F.k ≤ k)
    (i : Option (Finset Γ × Bool)) :
    Fintype.card (G.ranges.obj (rem (U.remObj lt sums Pc) i)).bim.ι ≤
      max k (Fintype.card Γ * c) * (p ^ Fintype.card Γ * k) := by
  rcases i with _ | ⟨S, b⟩
  · refine (card_unit_ranges G).le.trans ?_
    rcases Nat.eq_zero_or_pos F.k with h0 | h0
    · simp [h0]
    · have : 1 ≤ max k (Fintype.card Γ * c) := le_trans (hk.trans' h0) (le_max_left _ _)
      have : 1 ≤ p ^ Fintype.card Γ := Nat.one_le_pow _ _ hp1
      calc F.k ≤ k := hk
        _ ≤ 1 * (1 * k) := by simp
        _ ≤ _ := Nat.mul_le_mul ‹1 ≤ max _ _› (Nat.mul_le_mul this le_rfl)
  · refine (card_tensor_obj_le G.ranges _ _).trans (Nat.mul_le_mul (card_Lpow_le G U lt sums hc hk b) ?_)
    refine (card_listObj_le G Pc hp hk _).trans (Nat.mul_le_mul (Nat.pow_le_pow_right hp1 ?_) le_rfl)
    simpa using S.card_le_univ

/-- **The size of the dual of a remainder** (for Theorem 43.9). -/
theorem card_dualRem_le {c p k : ℕ} (hc : ∀ a, Fintype.card (G.obj (Zl a)).bim.ι ≤ c)
    (hp : ∀ q, Fintype.card (G.obj (Pc q)).bim.ι ≤ p) (hp1 : 1 ≤ p) (hk : F.k ≤ k)
    (i : Option (Finset Γ × Bool)) :
    Fintype.card (G.ranges.obj (U.dualRem lt sums Pc selfDual i)).bim.ι ≤
      max k (Fintype.card Γ * c) * (p ^ Fintype.card Γ * k) := by
  rcases i with _ | ⟨S, b⟩
  · refine (card_unit_ranges G).le.trans ?_
    rcases Nat.eq_zero_or_pos F.k with h0 | h0
    · simp [h0]
    · have : 1 ≤ max k (Fintype.card Γ * c) := le_trans (hk.trans' h0) (le_max_left _ _)
      have : 1 ≤ p ^ Fintype.card Γ := Nat.one_le_pow _ _ hp1
      calc F.k ≤ k := hk
        _ ≤ 1 * (1 * k) := by simp
        _ ≤ _ := Nat.mul_le_mul ‹1 ≤ max _ _› (Nat.mul_le_mul this le_rfl)
  · refine (card_tensor_obj_le G.ranges _ _).trans ?_
    rw [Nat.mul_comm (max _ _)]
    refine Nat.mul_le_mul ?_ (card_Lpair_dual_le G U lt sums hc hk b)
    refine (card_listPair_dual_le G Pc selfDual hp hk _).trans (Nat.mul_le_mul (Nat.pow_le_pow_right hp1 ?_) le_rfl)
    simpa using S.card_le_univ

end Remainders

end SymPlGH.Decision.Bounded
