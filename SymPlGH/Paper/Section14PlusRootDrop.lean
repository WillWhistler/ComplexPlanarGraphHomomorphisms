module

public import SymPlGH.Paper.Section14PlusColourKeyDisc
public import SymPlGH.Paper.Section14PlusRootRowRead
public import SymPlGH.Paper.Section14PlusKeyDiscZCong
public import SymPlGH.Paper.Section14PlusFoldEnvDiscSet

/-!
# The marginal of the record regrouped by the colour readers (proof of Lemma 14.36, the root)

The readers at a set `Q` of coordinates of the labels of a closed expression are replaced by identities
(`dropReads`, `dropLab`). When no coordinate of the variables of the text lies in `Q`, agreement with a tuple of labels
of the variables is constant on the fibres of `dropLab` (`agrees_iff_of_dropLab_eq`), so the marginal of the record at
the tuple is the sum over the labellings of the expression with the readers replaced that agree with it
(`DropAgrees`) of the record of that expression (`sum_agrees_readRoot_dropReads`, `plusMarginal_dropReads`): the
readers of a letter sum to the identity (Lemma 15.17).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Evaluation.Odd.Record Matrix
open scoped BigOperators

attribute [local instance] Classical.propDecidable

section DropAgrees

variable {n : ℕ} {S : CouponSignature n} {G : Type} {readers : Fin n → ℕ} {d : ℕ} (code : G ↪ Fin d)
  (hr : ∀ a, readers a ≤ d)

/-- **Labels with the same image read down agree at every coordinate off `Q`.** -/
theorem getElem?_encode_of_dropLab_eq :
    ∀ (Q : ℕ → Bool) {u v : List (Fin n)} (e : Expr S u v) (μ₁ μ₂ : Expr.Labels G readers e),
      dropLab Q e μ₁ = dropLab Q e μ₂ → ∀ p, Q p = false →
        (Expr.encode code hr e μ₁)[p]? = (Expr.encode code hr e μ₂)[p]?
  | _, _, _, .coupon _, μ₁, μ₂, h, _, _ => by
      change μ₁ = μ₂ at h
      rw [h]
  | _, _, _, .id _, μ₁, μ₂, h, _, _ => by
      change μ₁ = μ₂ at h
      rw [h]
  | Q, _, _, .read a, μ₁, μ₂, h, p, hp => by
      change readOrIdLab (Q 1) a μ₁ = readOrIdLab (Q 1) a μ₂ at h
      change [code μ₁.1, Expr.readerLetter hr μ₁.2][p]? = [code μ₂.1, Expr.readerLetter hr μ₂.2][p]?
      revert h
      generalize hb : Q 1 = b
      cases b with
      | true =>
        intro h
        change μ₁.1 = μ₂.1 at h
        rcases p with _ | _ | p
        · simp [h]
        · rw [hp] at hb
          exact absurd hb (by simp)
        · simp
      | false =>
        intro h
        change μ₁ = μ₂ at h
        rw [h]
  | Q, _, _, .comp f g, μ₁, μ₂, h, p, hp => by
      have h1 : μ₁.1 = μ₂.1 := congrArg (fun x => x.1) h
      have hf : dropLab (fun i => Q (i + 1)) f μ₁.2.1 = dropLab (fun i => Q (i + 1)) f μ₂.2.1 :=
        congrArg (fun x => x.2.1) h
      have hg : dropLab (fun i => Q (i + (1 + Expr.arity f))) g μ₁.2.2 =
          dropLab (fun i => Q (i + (1 + Expr.arity f))) g μ₂.2.2 := congrArg (fun x => x.2.2) h
      change (code μ₁.1 :: (Expr.encode code hr f μ₁.2.1 ++ Expr.encode code hr g μ₁.2.2))[p]? =
        (code μ₂.1 :: (Expr.encode code hr f μ₂.2.1 ++ Expr.encode code hr g μ₂.2.2))[p]?
      rcases p with _ | k
      · simp [h1]
      · simp only [List.getElem?_cons_succ]
        by_cases hk : k < Expr.arity f
        · rw [List.getElem?_append_left (by rw [Expr.length_encode]; exact hk),
            List.getElem?_append_left (by rw [Expr.length_encode]; exact hk)]
          exact getElem?_encode_of_dropLab_eq (fun i => Q (i + 1)) f _ _ hf k hp
        · rw [List.getElem?_append_right (by rw [Expr.length_encode]; omega),
            List.getElem?_append_right (by rw [Expr.length_encode]; omega), Expr.length_encode,
            Expr.length_encode]
          refine getElem?_encode_of_dropLab_eq (fun i => Q (i + (1 + Expr.arity f))) g _ _ hg _ ?_
          rw [show k - Expr.arity f + (1 + Expr.arity f) = k + 1 by omega]
          exact hp
  | Q, _, _, .tensor f g, μ₁, μ₂, h, p, hp => by
      have h1 : μ₁.1 = μ₂.1 := congrArg (fun x => x.1) h
      have hf : dropLab (fun i => Q (i + 1)) f μ₁.2.1 = dropLab (fun i => Q (i + 1)) f μ₂.2.1 :=
        congrArg (fun x => x.2.1) h
      have hg : dropLab (fun i => Q (i + (1 + Expr.arity f))) g μ₁.2.2 =
          dropLab (fun i => Q (i + (1 + Expr.arity f))) g μ₂.2.2 := congrArg (fun x => x.2.2) h
      change (code μ₁.1 :: (Expr.encode code hr f μ₁.2.1 ++ Expr.encode code hr g μ₁.2.2))[p]? =
        (code μ₂.1 :: (Expr.encode code hr f μ₂.2.1 ++ Expr.encode code hr g μ₂.2.2))[p]?
      rcases p with _ | k
      · simp [h1]
      · simp only [List.getElem?_cons_succ]
        by_cases hk : k < Expr.arity f
        · rw [List.getElem?_append_left (by rw [Expr.length_encode]; exact hk),
            List.getElem?_append_left (by rw [Expr.length_encode]; exact hk)]
          exact getElem?_encode_of_dropLab_eq (fun i => Q (i + 1)) f _ _ hf k hp
        · rw [List.getElem?_append_right (by rw [Expr.length_encode]; omega),
            List.getElem?_append_right (by rw [Expr.length_encode]; omega), Expr.length_encode,
            Expr.length_encode]
          refine getElem?_encode_of_dropLab_eq (fun i => Q (i + (1 + Expr.arity f))) g _ _ hg _ ?_
          rw [show k - Expr.arity f + (1 + Expr.arity f) = k + 1 by omega]
          exact hp

/-- **Agreement at coordinates off `Q` is constant on the fibres of `dropLab`.** -/
theorem agrees_iff_of_dropLab_eq (Q : ℕ → Bool) {u v : List (Fin n)} (e : Expr S u v) {ps : List ℕ}
    (hQ : ∀ p ∈ ps, Q p = false) (y : List (Fin d)) {μ₁ μ₂ : Expr.Labels G readers e}
    (h : dropLab Q e μ₁ = dropLab Q e μ₂) : Agrees code hr e μ₁ ps y ↔ Agrees code hr e μ₂ ps y := by
  unfold Agrees
  constructor
  · intro h'
    exact forall₂_imp_of_mem_left (fun p t hp ht => by
      rw [← getElem?_encode_of_dropLab_eq code hr Q e μ₁ μ₂ h p (hQ p hp)]; exact ht) h'
  · intro h'
    exact forall₂_imp_of_mem_left (fun p t hp ht => by
      rw [getElem?_encode_of_dropLab_eq code hr Q e μ₁ μ₂ h p (hQ p hp)]; exact ht) h'

/-- **A labelling of the expression with the readers at `Q` replaced agrees with a tuple** when it is the image of a
labelling agreeing with the tuple. -/
def DropAgrees (Q : ℕ → Bool) {u v : List (Fin n)} (e : Expr S u v) (ps : List ℕ) (y : List (Fin d))
    (μ' : Expr.Labels G readers (dropReads Q e)) : Prop :=
  ∃ μ, dropLab Q e μ = μ' ∧ Agrees code hr e μ ps y

/-- Off `Q`, every labelling of a fibre of an image agreeing with a tuple agrees with it. -/
theorem agrees_of_dropAgrees (Q : ℕ → Bool) {u v : List (Fin n)} (e : Expr S u v) {ps : List ℕ}
    (hQ : ∀ p ∈ ps, Q p = false) (y : List (Fin d)) {μ : Expr.Labels G readers e}
    (h : DropAgrees code hr Q e ps y (dropLab Q e μ)) : Agrees code hr e μ ps y := by
  obtain ⟨μ₀, h0, ha⟩ := h
  exact (agrees_iff_of_dropLab_eq code hr Q e hQ y h0).mp ha

end DropAgrees

section Regroup

variable {n : ℕ} {S : CouponSignature n} {𝕜 : Type} [CommRing 𝕜] {Λ : Type} [Fintype Λ] [DecidableEq Λ]
  {H : Type} [Group H] {G : Type} [Fintype G] {d : ℕ}
variable (A : RegAlgebra Λ 𝕜) (dim : Fin n → ℕ) (σ : Fin n → H)
  (P : H → ∀ a, RefPassage Λ (Fin (dim a)) 𝕜)
  (mat : ∀ k, Matrix (WordIdx dim (S.output k)) (WordIdx dim (S.input k)) 𝕜)
  (Pi : H → G → Matrix (Λ × Λ) (Λ × Λ) 𝕜) (readers : Fin n → ℕ)
  (Θ : H → ∀ a, Fin (readers a) → Matrix (Λ × WordIdx dim [a]) (Λ × WordIdx dim [a]) 𝕜)
  (code : G ↪ Fin d) (hr : ∀ a, readers a ≤ d)

attribute [local instance] SymPlGH.Evaluation.Odd.Record.Expr.labelsFintype

/-- **The root reading of the sum of the lifted terms agreeing with a tuple, regrouped by the readers at `Q`**: when no
coordinate of `ps` lies in `Q`, it is the sum, over the labellings of the expression with the readers at `Q` replaced by
identities that agree with the tuple, of the root reading of their lifted terms (Lemma 15.17). -/
theorem sum_agrees_readRoot_dropReads (hΘ : ∀ l a, ∑ i, Θ l a i = 1) (comul : Matrix (Λ × Λ) Λ 𝕜) (h ζ : Λ → 𝕜)
    (Q : ℕ → Bool) (ρ : H) (e : Expr S [] []) {ps : List ℕ} (hQ : ∀ p ∈ ps, Q p = false) (y : List (Fin d)) :
    ∑ μ : Expr.Labels G readers e, (if Agrees code hr e μ ps y then
        Expr.readRoot (dim := dim) comul h ζ (Expr.liftTerm A dim σ P mat Pi readers Θ ρ e μ) else 0) =
      ∑ μ' : Expr.Labels G readers (dropReads Q e), (if DropAgrees code hr Q e ps y μ' then
        Expr.readRoot (dim := dim) comul h ζ (Expr.liftTerm A dim σ P mat Pi readers Θ ρ (dropReads Q e) μ')
        else 0) := by
  rw [← Finset.sum_fiberwise Finset.univ (fun μ => dropLab Q e μ)]
  refine Finset.sum_congr rfl fun μ' _ => ?_
  by_cases hd : DropAgrees code hr Q e ps y μ'
  · rw [ite_eq_left hd, ← liftTerm_dropReads_sum A dim σ P mat Pi readers Θ hΘ Q ρ e μ', map_sum,
      Finset.sum_filter]
    refine Finset.sum_congr rfl fun μ _ => ?_
    by_cases hμ : dropLab Q e μ = μ'
    · subst hμ
      rw [ite_eq_left rfl, ite_eq_left rfl, ite_eq_left (agrees_of_dropAgrees code hr Q e hQ y hd)]
    · rw [ite_eq_right hμ, ite_eq_right hμ, map_zero]
  · rw [ite_eq_right hd, Finset.sum_filter]
    refine Finset.sum_eq_zero fun μ _ => ?_
    by_cases hμ : dropLab Q e μ = μ'
    · rw [ite_eq_left hμ, ite_eq_right (fun ha => hd ⟨μ, hμ, ha⟩)]
    · rw [ite_eq_right hμ]

end Regroup

end SymPlGH.Paper.Section14Record
