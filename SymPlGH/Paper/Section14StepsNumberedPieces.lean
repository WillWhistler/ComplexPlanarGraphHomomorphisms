module

public import SymPlGH.Paper.Section13StepsFamilySingle
public import SymPlGH.Paper.Section14StepsNumberedParts

/-!
# Numbered parts of the factors (Lemma 14.32)

Let a wire `L_i` of a family of label wires decompose a wire `Y` by projections of rank at most one,
carried by projections of rank at most one, and let `Y` have as many dimensions as `L_i` has numbers.
With a numbering adjoined, `N ⊗ Y` is the orthogonal sum of the numbered parts `Θ_j`, one for each
number, each part is single (Lemma 13.23), and the matching of each part is a bijection of the set of
all simple summands of `N` (`numberedParts_matching`): the multiplicity of the simple module of a
summand `γ` in the free left module `N ⊗ Y` is `dim Y · δ_γ`, which the numbered parts share.
`fam_numberedParts_matching` is the statement for a decomposition of a carrier of the family.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.StepsNumberedPieces

open Matrix SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Structure
open SymPlGH.Paper.StepsNumberedAlgebra SymPlGH.Paper.StepsFamilyNumbering
open SymPlGH.Paper.StepsSingleParts SymPlGH.Paper.StepsNumberedParts SymPlGH.Paper.StepsFamilySingle
open scoped Matrix Kronecker

variable {K : Type} [Fintype K] [DecidableEq K] {A : NumAlg K} (W : Wedderburn A)
  {Y : Type} [Fintype Y] [DecidableEq Y]

/-- The trace of the left action of a corner unit on `N ⊗ Y` is `δ_b dim Y`. -/
theorem trace_lact_corner (b : W.B) :
    (A.lact (Y := Y) (W.e b (W.i0 b) (W.i0 b)) * (A.O ⊗ₖ (1 : Matrix Y Y ℂ))).trace =
      (W.size b : ℂ) * Fintype.card Y := by
  rw [NumAlg.lact, ← Matrix.mul_kronecker_mul, Matrix.one_mul, A.leftMulM_O, Matrix.trace_kronecker,
    trace_lmul_corner, Matrix.trace_one]

/-- **The matching of a family of projections is a bijection**: let projections `Θ_j` on `N ⊗ Y`,
`j` ranging over a set of `dim Y` numbers, commute with both actions, have the sum `O ⊗ 1`, and have
single ranges. Then the range of each `Θ_j` matches the simple summands on its left bijectively with
those on its right: there is a bijection `λ_j` of the summands, preserving the sizes, such that the
multiplicity of the pair `(b, c)` is `1` if `c = λ_j(b)` and `0` otherwise. -/
theorem matching_of_single {Jn : Type} [Fintype Jn] {Pn : Matrix (Y × K) (K × Y) ℂ}
    (iso : Pnᴴ * Pn = A.O ⊗ₖ (1 : Matrix Y Y ℂ)) (coiso : Pn * Pnᴴ = (1 : Matrix Y Y ℂ) ⊗ₖ A.O)
    (hρ : ∀ w, A.InNum w → A.ract Pn w = rhoPass A Pn w)
    (Θ : Jn → Matrix (K × Y) (K × Y) ℂ) (hcomm : ∀ j, A.Commutes Pn Pn (Θ j))
    (Θidem : ∀ j, Θ j * Θ j = Θ j) (Θsum : ∑ j, Θ j = A.O ⊗ₖ (1 : Matrix Y Y ℂ))
    (single : ∀ j, IsSingle A W Pn (LinearMap.range (Θ j).mulVecLin))
    (hcard : Fintype.card Y = Fintype.card Jn) (j : Jn) :
    ∃ lam : W.B ≃ W.B, (∀ b, W.size (lam b) = W.size b) ∧
      ∀ b c, pairMult A W Pn (LinearMap.range (Θ j).mulVecLin) b c = if c = lam b then 1 else 0 := by
  classical
  set V := fun j => LinearMap.range (Θ j).mulVecLin
  have pm := fun j => pairMult_eq W coiso hρ (hcomm j) (Θidem j)
  -- the matching of the numbered part `j`
  let lam : Jn → W.B → Option W.B := fun j b =>
    if h : ∃ c, pairMult A W Pn (V j) b c = 1 then some h.choose else none
  have lam_some : ∀ j b c, lam j b = some c → pairMult A W Pn (V j) b c = 1 := by
    intro j b c h
    simp only [lam] at h
    split_ifs at h with hc
    · cases h; exact hc.choose_spec
  have m01 : ∀ j b c, cornerRank W Pn (Θ j) b c = 0 ∨ cornerRank W Pn (Θ j) b c = 1 := by
    intro j b c
    rcases (single j).1 b c with e | e <;> rw [pm j] at e
    · left; exact_mod_cast e
    · right; exact_mod_cast e
  have m1 : ∀ j b c, cornerRank W Pn (Θ j) b c = 1 ↔ pairMult A W Pn (V j) b c = 1 := by
    intro j b c; rw [pm j]; constructor
    · intro e; rw [e]; norm_num
    · intro e; exact_mod_cast e
  have size_eq : ∀ j b, matchedSize W.size (lam j b) =
      ∑ c, cornerRank W Pn (Θ j) b c * W.size c := by
    intro j b
    by_cases hc : ∃ c, pairMult A W Pn (V j) b c = 1
    · have hl : lam j b = some hc.choose := by simp only [lam, dif_pos hc]
      rw [hl, matchedSize, Option.elim, Finset.sum_eq_single hc.choose]
      · rw [(m1 j b _).2 hc.choose_spec, one_mul]
      · intro c _ hne
        rcases m01 j b c with e | e
        · rw [e, zero_mul]
        · exact absurd ((single j).2.1 b _ c hc.choose_spec ((m1 j b c).1 e)) (Ne.symm hne)
      · simp
    · have hl : lam j b = none := by simp only [lam, dif_neg hc]
      rw [hl, matchedSize, Option.elim]
      symm
      refine Finset.sum_eq_zero fun c _ => ?_
      rcases m01 j b c with e | e
      · rw [e, zero_mul]
      · exact absurd ⟨c, (m1 j b c).1 e⟩ hc
  have count : ∀ b, ∑ j, matchedSize W.size (lam j b) = Fintype.card Jn * W.size b := by
    intro b
    have tl := fun j => trace_left_count W iso coiso hρ (hcomm j) (Θidem j) b
    have hsum : ∑ j, (A.lact (Y := Y) (W.e b (W.i0 b) (W.i0 b)) * Θ j).trace =
        (W.size b : ℂ) * Fintype.card Y := by
      rw [← Matrix.trace_sum, ← Matrix.mul_sum, Θsum, trace_lact_corner]
    simp only [tl] at hsum
    have e : ((∑ j, matchedSize W.size (lam j b) : ℕ) : ℂ) =
        ((Fintype.card Jn * W.size b : ℕ) : ℂ) := by
      simp only [size_eq]
      push_cast
      rw [← hcard, mul_comm, ← hsum]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_comm _ _
    exact_mod_cast e
  have inj : ∀ j γ₁ γ₂ γ', lam j γ₁ = some γ' → lam j γ₂ = some γ' → γ₁ = γ₂ :=
    fun j γ₁ γ₂ γ' h₁ h₂ => (single j).2.2.1 γ₁ γ₂ γ' (lam_some j γ₁ γ' h₁) (lam_some j γ₂ γ' h₂)
  obtain ⟨e, he⟩ := matching_bijective W.size W.size_pos lam inj count j
  refine ⟨e, fun b => (he b).2, fun b c => ?_⟩
  have h1 := lam_some j b (e b) (he b).1
  split_ifs with hc
  · subst hc; exact h1
  · rcases (single j).1 b c with z | z
    · exact z
    · exact absurd ((single j).2.1 b c (e b) z h1) hc

variable {ι : Type} {X : ι → Type} [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
  {J : ι → Type} [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)]

/-- **Lemma 14.32 (numbered parts), in an algebra of numberings.** Let the wire `L_i` decompose `Y` by
projections `Q_a = θ(e_a ⊗ ·)` of rank at most one, carried by projections `Q'_a` of rank at most
one, the numbered parts commuting with both actions, and let `dim Y` be the number of numbers of
`L_i`. With a numbering adjoined, `N ⊗ Y` is the orthogonal sum of the numbered parts `Θ_j`, one for
each number; each is single; and each matches the simple summands of `N` on its left bijectively with
those on its right. -/
theorem numberedParts_matching (Wn : NumWires A ι X J)
    (L : ListPass A Wn id (fun _ => Equiv.refl _) (fun _ j => j) Y)
    (hρL : ∀ w, A.InNum w → A.ract L.Pn w = rhoPass A L.Pn w) (iw : ι)
    (θ : Matrix Y (X iw × Y) ℂ) (herm : ∀ a, (NumWires.decQ θ a).IsHermitian)
    (idem : ∀ a, NumWires.decQ θ a * NumWires.decQ θ a = NumWires.decQ θ a)
    (sum : ∑ a, NumWires.decQ θ a = 1) (rank : ∀ a, (NumWires.decQ θ a).rank ≤ 1)
    (hΘ : ∀ j, A.Commutes L.Pn L.Pn (Wn.Theta θ j))
    (Q' : X iw → Matrix Y Y ℂ) (carried : Wn.IsCarried L.Pn θ Q') (rank' : ∀ a, (Q' a).rank ≤ 1)
    (hcard : Fintype.card Y = Fintype.card (J iw)) :
    ((∀ j, A.IsMap (Wn.Theta θ j)) ∧ (∀ j, (Wn.Theta θ j)ᴴ = Wn.Theta θ j) ∧
      (∀ j j', Wn.Theta θ j * Wn.Theta θ j' = if j = j' then Wn.Theta θ j else 0) ∧
      ∑ j, Wn.Theta θ j = A.O ⊗ₖ (1 : Matrix Y Y ℂ)) ∧
    (∀ j, IsSingle A W L.Pn (LinearMap.range (Wn.Theta θ j).mulVecLin)) ∧
    ∀ j, ∃ lam : W.B ≃ W.B, (∀ b, W.size (lam b) = W.size b) ∧
      ∀ b c, pairMult A W L.Pn (LinearMap.range (Wn.Theta θ j).mulVecLin) b c =
        if c = lam b then 1 else 0 := by
  obtain ⟨parts, single⟩ := numberedParts_single W Wn L hρL iw θ herm idem sum rank hΘ Q' carried rank'
  refine ⟨parts, single, fun j => ?_⟩
  exact matching_of_single W L.iso L.coiso hρL (Wn.Theta θ) hΘ
    (fun j => by rw [parts.2.2.1 j j, if_pos rfl]) parts.2.2.2 single hcard j

/-- **Lemma 14.32 for a family of label wires**: for a decomposition of a carrier `Y` of the family
by the wire `L_s` with projections of rank at most one, carried by projections of rank at most one,
and `dim Y = dim L_s`, the numbered parts are an orthogonal resolution of `N ⊗ Y`, one for each number,
each single, and each matches the simple summands of `N` on its left bijectively with those on its
right. -/
theorem fam_numberedParts_matching {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} {n : ℕ}
    {sort : Fin (n + 2) → σ} {k : ℕ} (R : F.SlotResolution sort k)
    (full : ∀ s, F.slotCount sort s = Fintype.card (F.X s))
    (W : Wedderburn (famAlg R)) (s : σ) (P : F.Carrier Y)
    (θ : Matrix Y (F.X s × Y) ℂ) (hθ : CodeFamily.Carrier.Hom ((F.lineCarrier s).tensor P) P θ)
    (herm : ∀ a, (NumWires.decQ θ a).IsHermitian)
    (idem : ∀ a, NumWires.decQ θ a * NumWires.decQ θ a = NumWires.decQ θ a)
    (sum : ∑ a, NumWires.decQ θ a = 1) (rank : ∀ a, (NumWires.decQ θ a).rank ≤ 1)
    (Q' : F.X s → Matrix Y Y ℂ) (carried : (famWires R full).IsCarried (F.compPass P sort R.ι) θ Q')
    (rank' : ∀ a, (Q' a).rank ≤ 1) (hcard : Fintype.card Y = Fintype.card (F.X s)) :
    ((∀ j, (famAlg R).IsMap ((famWires R full).Theta θ j)) ∧
      (∀ j, ((famWires R full).Theta θ j)ᴴ = (famWires R full).Theta θ j) ∧
      (∀ j j', (famWires R full).Theta θ j * (famWires R full).Theta θ j' =
        if j = j' then (famWires R full).Theta θ j else 0) ∧
      ∑ j, (famWires R full).Theta θ j = (famAlg R).O ⊗ₖ (1 : Matrix Y Y ℂ)) ∧
    (∀ j, IsSingle (famAlg R) W (F.compPass P sort R.ι)
      (LinearMap.range ((famWires R full).Theta θ j).mulVecLin)) ∧
    ∀ j, ∃ lam : W.B ≃ W.B, (∀ b, W.size (lam b) = W.size b) ∧
      ∀ b c, pairMult (famAlg R) W (F.compPass P sort R.ι)
        (LinearMap.range ((famWires R full).Theta θ j).mulVecLin) b c = if c = lam b then 1 else 0 := by
  obtain ⟨parts, single⟩ := fam_numberedParts_single R full W s P θ hθ herm idem sum rank Q' carried rank'
  refine ⟨parts, single, fun j => ?_⟩
  exact matching_of_single W (famPass R full P).iso (famPass R full P).coiso
    (fun w _ => fam_ract_eq_rho R P w) ((famWires R full).Theta θ)
    (fun j => fam_Theta_commutes R full s P θ hθ j)
    (fun j => by rw [parts.2.2.1 j j, if_pos rfl]) parts.2.2.2 single
    (by rw [hcard, Fintype.card_fin, full]) j

end SymPlGH.Paper.StepsNumberedPieces
