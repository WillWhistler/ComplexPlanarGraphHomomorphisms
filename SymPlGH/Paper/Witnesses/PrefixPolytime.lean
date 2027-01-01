module

public import SymPlGH.Paper.Witnesses.ClimbProgram
public import SymPlGH.Paper.Witnesses.PrefixProof
public import SymPlGH.Paper.Witnesses.Defs

/-!
# The prefix lemma

The prefix lemma (Section 48): if the choices of the witnesses form a
binary tree of depth given in unary by a polynomial-time program, and the
signed imbalance at every prefix is computed by a polynomial-time program,
then the witnesses have a direct pairing. A witness is a leaf `p` with a rank
`r < |f p|`, of the sign of `f p`; menus with more children are refined into
binary choices with invalid codes of imbalance zero.
-/

@[expose] public section

namespace SymPlGH.Paper.Witnesses

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured

/-! ### The witness sets -/

/-- A leaf given as a tuple, with a rank. -/
def leafEmbedding (L : ℕ) : ((_ : Fin L → Bool) × ℕ) ↪ List Bool × ℕ where
  toFun w := (List.ofFn w.1, w.2)
  inj' := by
    rintro ⟨v, r⟩ ⟨v', r'⟩ h
    simp only [Prod.mk.injEq, List.ofFn_inj] at h
    obtain ⟨rfl, rfl⟩ := h
    rfl

@[simp] theorem leafEmbedding_apply (L : ℕ) (w : (_ : Fin L → Bool) × ℕ) :
    leafEmbedding L w = (List.ofFn w.1, w.2) := rfl

/-- The witnesses of sign `pos` (positive when `true`) at depth `L`. -/
def leafWitnesses (f : List Bool → ℤ) (L : ℕ) (pos : Bool) : Finset (List Bool × ℕ) :=
  ((Finset.univ.filter (fun v : Fin L → Bool =>
      if pos then 0 < f (List.ofFn v) else f (List.ofFn v) < 0)).sigma
    (fun v => Finset.range (f (List.ofFn v)).natAbs)).map (leafEmbedding L)

theorem exists_ofFn {L : ℕ} {p : List Bool} (h : p.length = L) : ∃ v : Fin L → Bool, List.ofFn v =
    p := by
  subst h
  exact ⟨fun i => p[i], List.ofFn_getElem⟩

theorem mem_leafWitnesses (f : List Bool → ℤ) (L : ℕ) (pos : Bool) (w : List Bool × ℕ) :
    w ∈ leafWitnesses f L pos ↔ IsWitness f L w ∧ (if pos then 0 < f w.1 else f w.1 < 0) := by
  constructor
  · intro h
    rw [leafWitnesses, Finset.mem_map] at h
    obtain ⟨⟨v, r⟩, ha, rfl⟩ := h
    rw [Finset.mem_sigma, Finset.mem_filter, Finset.mem_range] at ha
    exact ⟨⟨by simp, by simpa using ha.2⟩, by simpa using ha.1.2⟩
  · rintro ⟨⟨hl, hr⟩, hs⟩
    obtain ⟨v, hv⟩ := exists_ofFn hl
    rw [leafWitnesses, Finset.mem_map]
    refine ⟨⟨v, w.2⟩, ?_, ?_⟩
    · rw [Finset.mem_sigma, Finset.mem_filter, Finset.mem_range]
      exact ⟨⟨Finset.mem_univ _, by rw [hv]; exact hs⟩, by rw [hv]; exact hr⟩
    · rw [leafEmbedding_apply, hv]

theorem card_leafWitnesses (f : List Bool → ℤ) (L : ℕ) (pos : Bool) :
    ((leafWitnesses f L pos).card : ℤ) =
      ∑ v ∈ Finset.univ.filter (fun v : Fin L → Bool =>
        if pos then 0 < f (List.ofFn v) else f (List.ofFn v) < 0),
            ((f (List.ofFn v)).natAbs : ℤ) := by
  simp [leafWitnesses, Finset.card_sigma]

/-- The imbalance below a node is the sum over the leaves below it. -/
theorem sum_leaves {f : List Bool → ℤ} {L : ℕ} (hf : Additive f L) :
    ∀ (n : ℕ) (u : List Bool), u.length + n = L →
      ∑ v : Fin n → Bool, f (u ++ List.ofFn v) = f u := by
  intro n
  induction n with
  | zero => intro u _; simp
  | succ n ih =>
      intro u hl
      rw [← (Fin.consEquiv (fun _ => Bool)).sum_comp, Fintype.sum_prod_type, Fintype.sum_bool]
      simp only [Fin.consEquiv_apply, List.ofFn_succ, Fin.cons_zero, Fin.cons_succ]
      have h1 := ih (u ++ [true]) (by simp; omega)
      have h0 := ih (u ++ [false]) (by simp; omega)
      simp only [List.append_assoc, List.singleton_append] at h1 h0
      rw [h1, h0, hf u (by omega)]
      ring

theorem imbalance_leafWitnesses {f : List Bool → ℤ} {L : ℕ} (hf : Additive f L) :
    imbalance (leafWitnesses f L true) (leafWitnesses f L false) = f [] := by
  unfold imbalance
  rw [card_leafWitnesses, card_leafWitnesses]
  simp only [ite_true, Bool.false_eq_true, ite_false]
  have hs := sum_leaves hf L [] (by simp)
  simp only [List.nil_append] at hs
  rw [← hs, ← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun v : Fin L → Bool => 0 < f (List.ofFn v)),
    ← Finset.sum_filter_add_sum_filter_not (Finset.univ.filter fun v : Fin L → Bool => ¬ 0 < f
        (List.ofFn v))
      (fun v => f (List.ofFn v) < 0)]
  have e1 : ∑ v ∈ Finset.univ.filter (fun v : Fin L → Bool => 0 < f (List.ofFn v)),
      ((f (List.ofFn v)).natAbs : ℤ) = ∑ v ∈ Finset.univ.filter
          (fun v : Fin L → Bool => 0 < f (List.ofFn v)),
      f (List.ofFn v) := by
    apply Finset.sum_congr rfl; intro v hv; simp at hv; omega
  have e2 : ∑ v ∈ Finset.univ.filter (fun v : Fin L → Bool => f (List.ofFn v) < 0),
      ((f (List.ofFn v)).natAbs : ℤ) = - ∑ v ∈ (Finset.univ.filter fun v : Fin L → Bool =>
        ¬ 0 < f (List.ofFn v)).filter (fun v => f (List.ofFn v) < 0), f (List.ofFn v) := by
    rw [Finset.filter_filter, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr
    · ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
    · intro v hv; simp at hv; omega
  have e3 : ∑ v ∈ (Finset.univ.filter fun v : Fin L → Bool => ¬ 0 < f (List.ofFn v)).filter
      (fun v => ¬ f (List.ofFn v) < 0), f (List.ofFn v) = 0 := by
    apply Finset.sum_eq_zero; intro v hv; simp at hv; omega
  rw [e1, e2, e3]
  ring

/-! ### The pairing programs -/

variable {X : Type} {eX : BitEncoding X} [Inhabited X]
  (Fp : Program (X × List Bool) ℤ (prodBitEncoding eX pathBits) intBitEncoding)
  (Lp : Program X (List Unit) eX levelBits)

/-- The encoding of witnesses: a leaf and a rank. -/
abbrev witnessBits : BitEncoding (List Bool × ℕ) := prodBitEncoding pathBits natBitEncoding

/-- The partner program. -/
noncomputable def partnerProgram :
    Program (X × (List Bool × ℕ)) (List Bool × ℕ) (prodBitEncoding eX witnessBits) witnessBits :=
  (selectByBool witnessBits).comp
    (((projectFirst boolBitEncoding witnessBits).comp (climbProgram Fp)).fanout
      (((projectSecond boolBitEncoding witnessBits).comp (climbProgram Fp)).fanout
        (projectSecond eX witnessBits)))

/-- The rank program. -/
noncomputable def rankProgram :
    Program (X × (List Bool × ℕ)) ℕ (prodBitEncoding eX witnessBits) natBitEncoding :=
  (selectByBool natBitEncoding).comp
    (((projectFirst boolBitEncoding witnessBits).comp (climbProgram Fp)).fanout
      ((constant _ natBitEncoding 0).fanout
        ((projectSecond pathBits natBitEncoding).comp
          ((projectSecond boolBitEncoding witnessBits).comp (climbProgram Fp)))))

/-- The unrank program: descend from the root through the depth of the input. -/
noncomputable def unrankProgram :
    Program (X × ℕ) (List Bool × ℕ) (prodBitEncoding eX natBitEncoding) witnessBits :=
  (descendProgram Fp).comp ((projectFirst eX natBitEncoding).fanout
    ((constant _ pathBits []).fanout ((Lp.comp (projectFirst eX natBitEncoding)).fanout
      (projectSecond eX natBitEncoding))))

theorem partnerProgram_run (x : X) (w : List Bool × ℕ) :
    (partnerProgram Fp).run (x, w) = partnerOf (readAt Fp x) w := by
  obtain ⟨p, r⟩ := w
  simp only [partnerProgram, Program.comp_run, Program.fanout_run, projectFirst_run,
      projectSecond_run,
    selectByBool_run, climbProgram_run, partnerOf]
  cases climb (readAt Fp x) [] p r <;> rfl

theorem rankProgram_run (x : X) (w : List Bool × ℕ) :
    (rankProgram Fp).run (x, w) = rankOf (readAt Fp x) w := by
  obtain ⟨p, r⟩ := w
  simp only [rankProgram, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
    selectByBool_run, climbProgram_run, constant_run, rankOf]
  cases climb (readAt Fp x) [] p r <;> rfl

theorem unrankProgram_run (x : X) (k : ℕ) :
    (unrankProgram Fp Lp).run (x, k) = unrankOf (readAt Fp x) (Lp.run x).length k := by
  simp only [unrankProgram, Program.comp_run, Program.fanout_run, projectFirst_run,
      projectSecond_run,
    constant_run, descendProgram_run, unrankOf]

/-- The positive and negative witnesses at an input. -/
def prefixWitnesses (pos : Bool) (x : X) : Finset (List Bool × ℕ) :=
  leafWitnesses (readAt Fp x) (Lp.run x).length pos

omit [Inhabited X] in
theorem mem_union_prefixWitnesses (x : X) (w : List Bool × ℕ) :
    w ∈ prefixWitnesses Fp Lp true x ∪ prefixWitnesses Fp Lp false x ↔
      IsWitness (readAt Fp x) (Lp.run x).length w := by
  simp only [prefixWitnesses, Finset.mem_union, mem_leafWitnesses, ite_true, Bool.false_eq_true,
      ite_false]
  constructor
  · rintro (⟨h, -⟩ | ⟨h, -⟩) <;> exact h
  · intro h
    have : (readAt Fp x w.1) ≠ 0 := by intro h0; have := h.2; rw [h0] at this; simp at this
    rcases lt_or_gt_of_ne this with hl | hl
    · exact Or.inr ⟨h, hl⟩
    · exact Or.inl ⟨h, hl⟩

/-- **The prefix lemma** (Section 48). For a polynomial-time prefix
imbalance `Fp`, additive at every node above the depth given in unary by the
polynomial-time program `Lp`, the leaf witnesses have a direct pairing. -/
noncomputable def prefixDirectPairing
    (hadd : ∀ x, Additive (readAt Fp x) (Lp.run x).length) :
    DirectPairing eX witnessBits (prefixWitnesses Fp Lp true) (prefixWitnesses Fp Lp false) := by
  have hP := fun x => prefix_pairing (readAt Fp x) (Lp.run x).length (hadd x)
  have himb : ∀ x, imbalance (prefixWitnesses Fp Lp true x) (prefixWitnesses Fp Lp false x) =
      readAt Fp x [] := fun x => imbalance_leafWitnesses (hadd x)
  have hpos : ∀ x w, w ∈ prefixWitnesses Fp Lp true x ↔
      IsWitness (readAt Fp x) (Lp.run x).length w ∧ 0 < readAt Fp x w.1 := fun x w => by
    simp [prefixWitnesses, mem_leafWitnesses]
  have hneg : ∀ x w, w ∈ prefixWitnesses Fp Lp false x ↔
      IsWitness (readAt Fp x) (Lp.run x).length w ∧ readAt Fp x w.1 < 0 := fun x w => by
    simp [prefixWitnesses, mem_leafWitnesses]
  have hnz : ∀ x w, IsWitness (readAt Fp x) (Lp.run x).length w → readAt Fp x w.1 ≠ 0 := by
    intro x w h h0; have := h.2; rw [h0] at this; simp at this
  exact {
    partner := (partnerProgram Fp).run
    rank := (rankProgram Fp).run
    unrank := (unrankProgram Fp Lp).run
    partner_polytime := (partnerProgram Fp).polytime
    rank_polytime := (rankProgram Fp).polytime
    unrank_polytime := (unrankProgram Fp Lp).polytime
    partner_mem := fun x w hw => by
      rw [mem_union_prefixWitnesses] at hw ⊢
      rw [partnerProgram_run]; exact ((hP x).1 w hw).1
    partner_partner := fun x w hw => by
      rw [mem_union_prefixWitnesses] at hw
      rw [partnerProgram_run, partnerProgram_run]; exact ((hP x).1 w hw).2.1
    partner_pos := fun x w hw hne => by
      rw [partnerProgram_run] at hne ⊢
      obtain ⟨hw, hs⟩ := (hpos x w).1 hw
      have h := (hP x).1 w hw
      exact (hneg x _).2 ⟨h.1, (h.2.2.1 hne).1 hs⟩
    partner_neg := fun x w hw hne => by
      rw [partnerProgram_run] at hne ⊢
      obtain ⟨hw, hs⟩ := (hneg x w).1 hw
      have h := (hP x).1 w hw
      have h2 := h.2.2.1 hne
      have h3 := hnz x _ h.1
      refine (hpos x _).2 ⟨h.1, ?_⟩
      rcases lt_or_gt_of_ne h3 with hl | hl
      · exact absurd (h2.2 hl) (by omega)
      · exact hl
    fixed_pos := fun x w hw hfix => by
      rw [partnerProgram_run] at hfix
      obtain ⟨hw, hs⟩ := (hpos x w).1 hw
      rw [himb]; exact ((hP x).1 w hw).2.2.2 hfix |>.1.1.1 hs
    fixed_neg := fun x w hw hfix => by
      rw [partnerProgram_run] at hfix
      obtain ⟨hw, hs⟩ := (hneg x w).1 hw
      rw [himb]; exact ((hP x).1 w hw).2.2.2 hfix |>.1.2.1 hs
    rank_lt := fun x w hw hfix => by
      rw [partnerProgram_run] at hfix
      rw [mem_union_prefixWitnesses] at hw
      rw [rankProgram_run, himb]; exact (((hP x).1 w hw).2.2.2 hfix).2.1
    unrank_rank := fun x w hw hfix => by
      rw [partnerProgram_run] at hfix
      rw [mem_union_prefixWitnesses] at hw
      rw [rankProgram_run, unrankProgram_run]; exact (((hP x).1 w hw).2.2.2 hfix).2.2
    unrank_mem := fun x k hk => by
      rw [himb] at hk
      obtain ⟨h1, h2, h3⟩ := (hP x).2 k hk
      rw [unrankProgram_run, partnerProgram_run, rankProgram_run, mem_union_prefixWitnesses]
      exact ⟨h1, h2, h3⟩ }

end SymPlGH.Paper.Witnesses
