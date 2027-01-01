module

public import SymPlGH.Even.Direct.Table.TableProductsR
public import SymPlGH.Even.Direct.EntranceVacuumCoupons
public import SymPlGH.Even.Direct.ExprNaturality

/-!
# The current cups of the banks

Lemma 14.20 (`coev_N`, the genuine cup of a current `N` and its dual), Lemma 14.23
(the folded body; a current cup is a bounded coupon at which
strands end), Theorem 14.1 (every old letter is realised with its range projection; an old
coupon is a nonzero multiple of the compression of an actual placed state).

The current cup of a current `M` of the bank of the shore `s` is the identity of its letter `N` bent along its output,
a state on `[(N, false), (N, true)]` reading `1` exactly on equal coordinates (`EvenTableLetters.cupState`,
`cupState_pair`). It is natural for the passages of both strands (`cupState_natural`), and it is actual: the range
projection of the letter, compressed by the coordinates of the letter, is a nonzero multiple of the identity
(`compress_projection`), so its bend is a nonzero multiple of the cup (`cupState_actual`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.TwoSorted
open scoped BigOperators

/-- The coordinate isometry of the word `[(n, false)]` is that of the letter `n`. -/
theorem wordEmbed_single {q : ℕ} {K' : Type} [Field K'] [StarRing K'] (fine : ℕ → List Bool)
    (embed : ℕ → ℕ → List (Fin q ⊕ Fin q) → K') (n a : ℕ)
    (z : Fin (wordFine fine [(n, false)]).length → Fin q ⊕ Fin q) :
    wordEmbed fine embed [(n, false)] [a] (List.ofFn z) = embed n a (List.ofFn z) := by
  have lz : (orFine fine (n, false)).length = (List.ofFn z).length := by simp [wordFine, orFine]
  rw [wordEmbed, lz, List.take_length, List.drop_length]
  simp [wordEmbed, orEmbed]

/-- **The compression of a placed map between one-letter words**: the coordinate isometries of the words
`[(n, false)]` are those of the letter `n`. -/
theorem compress_single_single {q : ℕ} {P : Presentation q q} {K' : Type} [Field K'] [StarRing K']
    (ι : P.field.K →+* K') (fine : ℕ → List Bool) (embed : ℕ → ℕ → List (Fin q ⊕ Fin q) → K') (n : ℕ)
    (M : Matrix (Fin (wordFine fine [(n, false)]).length → Fin q ⊕ Fin q)
      (Fin (wordFine fine [(n, false)]).length → Fin q ⊕ Fin q) P.field.K) (a b : ℕ) :
    compress ι fine embed [(n, false)] [(n, false)] M [a] [b] =
      ∑ y : Fin (wordFine fine [(n, false)]).length → Fin q ⊕ Fin q,
        ∑ x : Fin (wordFine fine [(n, false)]).length → Fin q ⊕ Fin q,
          star (embed n a (List.ofFn y)) * ι (M y x) * embed n b (List.ofFn x) := by
  unfold compress
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => ?_
  rw [wordEmbed_single, wordEmbed_single]

/-- A double sum of products through a middle sum factors through the middle index. -/
theorem sum_sum_mid {K : Type} [CommSemiring K] {Y Z : Type} [Fintype Y] [Fintype Z] (A B : Y → Z → K) :
    ∑ y : Y, ∑ x : Y, ∑ k : Z, A y k * B x k = ∑ k : Z, (∑ y : Y, A y k) * ∑ x : Y, B x k := by
  calc ∑ y : Y, ∑ x : Y, ∑ k : Z, A y k * B x k = ∑ y : Y, ∑ k : Z, ∑ x : Y, A y k * B x k :=
        Finset.sum_congr rfl fun y _ => Finset.sum_comm
    _ = ∑ k : Z, ∑ y : Y, ∑ x : Y, A y k * B x k := Finset.sum_comm
    _ = ∑ k : Z, (∑ y : Y, A y k) * ∑ x : Y, B x k := by simp only [Finset.sum_mul_sum]

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}

namespace EvenTableLetters

variable (E : EvenTableLetters D DL DR C)

/-- **The current cup of a current of a bank** (for Lemma 14.13): the identity of its letter `N` bent along its
output, a state on `[(N, false), (N, true)]`. -/
def cupState (s : Bool) (M : TableBank DL DR s) : List ℕ → E.K.K :=
  bendState [(E.bankN s M, false)] fun o i => if o = i then 1 else 0

/-- The current cup reads `1` exactly on equal coordinates. -/
theorem cupState_pair (s : Bool) (M : TableBank DL DR s) (a b : ℕ) :
    E.cupState s M [a, b] = if a = b then 1 else 0 := by
  rw [cupState, show [a, b] = [a] ++ [b] from rfl, bendState_append _ _ [a] [b] rfl]
  by_cases h : a = b
  · subst h
    simp
  · have h' : ¬b = a := fun e => h e.symm
    simp [h, h']

/-- **The current cup is natural for the passages of both strands** (Lemma 14.23: the cup `coev_N` is natural for both
passages): the identity is natural, and the dual letter carries the mates. -/
theorem cupState_natural (s' s : Bool) (M : TableBank DL DR s) :
    IsNaturalState E.dim q (E.pass s') [(E.bankN s M, false), (E.bankN s M, true)] (E.cupState s M) := by
  have old : MagicBlocks.OnWord E.oldLetters [(E.bankN s M, false)] := by
    intro a ha
    rw [List.mem_singleton.mp ha]
    exact E.bankKey_mem s M
  exact isNaturalState_bend (E.magic s') (E.mate s') [(E.bankN s M, false)] [(E.bankN s M, false)] old old _
    (isNaturalMap_identity _)

/-- The physical word of the letter of a current is that of its table letter. -/
theorem wordFine_bank (s : Bool) (M : TableBank DL DR s) :
    wordFine E.fine [(E.bankN s M, false)] = (E.tableLetter (bankKey DL DR s M)).fine := by
  rw [wordFine_single]
  exact E.fine_index _

/-- The currents of the letter of a current are those of its table letter. -/
theorem wordCurrent_bank (s : Bool) (M : TableBank DL DR s) :
    wordCurrent D.residuePalette E.current [(E.bankN s M, false)] = (E.tableLetter (bankKey DL DR s M)).current := by
  rw [wordCurrent_single]
  exact E.current_index _

/-- **The range projection of the letter of a current, compressed, is a nonzero multiple of the identity**
(Theorem 14.1): read through the coordinates of the letter, the placed range projection `c Σ_a e_a e_a^*` gives
`c` on equal coordinates and `0` elsewhere, by the isometry of the coordinates. -/
theorem compress_projection (s : Bool) (M : TableBank DL DR s) :
    ∃ c : E.K.K, c ≠ 0 ∧ ∃ G : MarkedRectangularOperator D.residuePalette
        (wordFine E.fine [(E.bankN s M, false)]).get (wordFine E.fine [(E.bankN s M, false)]).get
        (currentAt D.residuePalette (wordCurrent D.residuePalette E.current [(E.bankN s M, false)]))
        (currentAt D.residuePalette (wordCurrent D.residuePalette E.current [(E.bankN s M, false)])),
      ∀ a b, a < E.dim (E.bankN s M) → b < E.dim (E.bankN s M) →
        compress E.ι E.fine E.embed [(E.bankN s M, false)] [(E.bankN s M, false)] G.table [a] [b] =
          c * if a = b then 1 else 0 := by
  set Λ := E.tableLetter (bankKey DL DR s M) with hΛ
  obtain ⟨c, hc, G₀, hG₀⟩ := Λ.projection
  have hw := E.wordFine_bank s M
  have hcur := E.wordCurrent_bank s M
  have hl : (wordFine E.fine [(E.bankN s M, false)]).length = Λ.fine.length := by rw [hw]
  have hfg : Λ.fine.get ∘ Fin.cast hl = (wordFine E.fine [(E.bankN s M, false)]).get := by
    funext i
    simp only [Function.comp_apply, List.get_eq_getElem, Fin.val_cast]
    congr 1
    exact hw.symm
  have hcg : currentAt D.residuePalette Λ.current ∘ Fin.cast hl =
      currentAt D.residuePalette (wordCurrent D.residuePalette E.current [(E.bankN s M, false)]) := by
    funext i
    simp only [Function.comp_apply, currentAt, Fin.val_cast]
    rw [hcur]
  let G := recastOperator G₀ hl hl hfg hfg hcg hcg
  have hdim : E.dim (E.bankN s M) = Λ.dim := E.dim_index _
  have hemb : E.embed (E.bankN s M) = Λ.embed := rfl
  refine ⟨c, hc, G, fun a b ha hb => ?_⟩
  rw [compress_single_single]
  -- move the sums to the colourings of the table letter
  have e : ∀ y x : Fin (wordFine E.fine [(E.bankN s M, false)]).length → Fin q ⊕ Fin q,
      E.ι (G.table y x) = c * ∑ k : Fin Λ.dim, Λ.embed k (List.ofFn (y ∘ Fin.cast hl.symm)) *
        star (Λ.embed k (List.ofFn (x ∘ Fin.cast hl.symm))) := by
    intro y x
    rw [recastOperator_table]
    exact hG₀ _ _
  have ofFn_cast : ∀ y : Fin (wordFine E.fine [(E.bankN s M, false)]).length → Fin q ⊕ Fin q,
      List.ofFn (y ∘ Fin.cast hl.symm) = List.ofFn y := fun y => (List.ofFn_congr hl y).symm
  simp only [e, ofFn_cast]
  -- the isometry of the coordinates of the letter
  have iso : ∀ k₁ k₂, k₁ < Λ.dim → k₂ < Λ.dim →
      ∑ y : Fin (wordFine E.fine [(E.bankN s M, false)]).length → Fin q ⊕ Fin q,
        star (Λ.embed k₁ (List.ofFn y)) * Λ.embed k₂ (List.ofFn y) = if k₁ = k₂ then 1 else 0 := by
    intro k₁ k₂ h₁ h₂
    rw [← Λ.isometry k₁ k₂ h₁ h₂]
    refine Fintype.sum_equiv (Equiv.arrowCongr (finCongr hl) (Equiv.refl _)) _ _ fun y => ?_
    have ey : (Equiv.arrowCongr (finCongr hl) (Equiv.refl (Fin q ⊕ Fin q))) y = y ∘ Fin.cast hl.symm := by
      funext k
      simp [Equiv.arrowCongr_apply]
    rw [ey, ofFn_cast]
  have ha' : a < Λ.dim := hdim ▸ ha
  have hb' : b < Λ.dim := hdim ▸ hb
  calc ∑ y : Fin (wordFine E.fine [(E.bankN s M, false)]).length → Fin q ⊕ Fin q,
        ∑ x : Fin (wordFine E.fine [(E.bankN s M, false)]).length → Fin q ⊕ Fin q,
          star (E.embed (E.bankN s M) a (List.ofFn y)) *
            (c * ∑ k : Fin Λ.dim, Λ.embed k (List.ofFn y) * star (Λ.embed k (List.ofFn x))) *
            E.embed (E.bankN s M) b (List.ofFn x)
      = c * ∑ k : Fin Λ.dim,
          (∑ y : Fin (wordFine E.fine [(E.bankN s M, false)]).length → Fin q ⊕ Fin q,
            star (Λ.embed a (List.ofFn y)) * Λ.embed k (List.ofFn y)) *
          ∑ x : Fin (wordFine E.fine [(E.bankN s M, false)]).length → Fin q ⊕ Fin q,
            star (Λ.embed k (List.ofFn x)) * Λ.embed b (List.ofFn x) := by
        have hs : ∀ y x : Fin (wordFine E.fine [(E.bankN s M, false)]).length → Fin q ⊕ Fin q,
            star (E.embed (E.bankN s M) a (List.ofFn y)) *
              (c * ∑ k : Fin Λ.dim, Λ.embed k (List.ofFn y) * star (Λ.embed k (List.ofFn x))) *
              E.embed (E.bankN s M) b (List.ofFn x) =
            c * ∑ k : Fin Λ.dim, (star (Λ.embed a (List.ofFn y)) * Λ.embed k (List.ofFn y)) *
              (star (Λ.embed k (List.ofFn x)) * Λ.embed b (List.ofFn x)) := by
          intro y x
          rw [hemb]
          simp only [Finset.mul_sum, Finset.sum_mul]
          exact Finset.sum_congr rfl fun k _ => by ring
        simp only [hs, ← Finset.mul_sum]
        rw [sum_sum_mid]
    _ = c * ∑ k : Fin Λ.dim, (if a = k.val then 1 else 0) * (if k.val = b then 1 else 0) := by
        first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | congr 1
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [iso a k.val ha' k.isLt, iso k.val b k.isLt hb']
    _ = c * if a = b then 1 else 0 := by
        congr 1
        rw [Finset.sum_eq_single ⟨a, ha'⟩]
        · simp
        · intro k _ hk
          have : ¬a = k.val := fun h => hk (Fin.ext h.symm)
          simp [this]
        · intro h
          exact absurd (Finset.mem_univ _) h

/-- **The current cup is actual** (Theorem 14.1): it is a nonzero multiple of the compression of the bent range
projection of the letter of the current. -/
theorem cupState_actual (s : Bool) (M : TableBank DL DR s) :
    E.ActualState [(E.bankN s M, false), (E.bankN s M, true)] (E.cupState s M) := by
  obtain ⟨c, hc, G, hG⟩ := E.compress_projection s M
  have old : ∀ a ∈ [(E.bankN s M, false)] ++ [(E.bankN s M, false)], a.1 ∈ E.oldLetters := by
    intro a ha
    simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl <;> exact E.bankKey_mem s M
  have bent : E.ActualState [(E.bankN s M, false), (E.bankN s M, true)]
      (bendState [(E.bankN s M, false)] fun y x =>
        compress E.ι E.fine E.embed [(E.bankN s M, false)] [(E.bankN s M, false)] G.table y x) := by
    cases s
    · exact E.actualState_bend DL.control.mirror DL.control.edge DL.control.left DL.control.right _ _ old G
    · exact E.actualState_bend DR.control.mirror DR.control.edge DR.control.left DR.control.right _ _ old G
  obtain ⟨G', σ, hσ, hG'⟩ := bent
  refine ⟨G', (star c)⁻¹ * σ, mul_ne_zero (inv_ne_zero (star_ne_zero.mpr hc)) hσ, fun o vo => ?_⟩
  obtain ⟨a, b, rfl, ha, hb⟩ : ∃ a b, o = [a, b] ∧ a < E.dim (E.bankN s M) ∧ b < E.dim (E.bankN s M) := by
    rcases vo with _ | ⟨h₁, _ | ⟨h₂, _ | _⟩⟩
    exact ⟨_, _, rfl, h₁, h₂⟩
  rw [mul_assoc, ← hG' [a, b] (by exact List.Forall₂.cons ha (List.Forall₂.cons hb List.Forall₂.nil)),
    show [a, b] = [a] ++ [b] from rfl, bendState_append _ _ [a] [b] rfl, List.reverse_singleton, hG b a hb ha,
    ← show [a, b] = [a] ++ [b] from rfl, E.cupState_pair]
  have hc' : star c ≠ 0 := star_ne_zero.mpr hc
  by_cases h : a = b
  · subst h
    simp [hc']
  · have h' : ¬b = a := fun e => h e.symm
    simp [h, h']

end EvenTableLetters

end SymPlGH.Record.Direct
