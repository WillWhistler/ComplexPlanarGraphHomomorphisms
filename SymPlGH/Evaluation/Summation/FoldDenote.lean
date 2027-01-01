module

public import SymPlGH.Evaluation.Summation.FrameFold

/-!
# The hypotheses of a fold from the relations its definitions denote

Section 12 (the witness of a union of preserved pieces and of the fibres of a label congruence), read on the
definitions of a fold (`FoldHyps`).

When every definition of a fold names earlier definitions only and no base relation, and a family of relations `rel`
satisfies the identity of every definition (a union of pieces on the domain, or the fibre of a label on an earlier
relation), the relations of the definitions are `rel` (`foldRel_eq_of_denote`). So the hypotheses of the fold reduce to
the frame and the preservation of the domain, the preservation of the relations of the unions, and the label
congruences of the fibres with their query (`foldHyps_of_denote`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Summation

open SymPlGH SymPlGH.Core SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Record

section Denote

variable {C : Type} {bits : BitEncoding C} {n d r : ℕ} {op : Fin d → Fin d → Fin d → Fin d}
  {dom : (Fin n → Fin d) → Prop} {lab : ℕ → (Fin n → Fin d) → Fin r}
  {query : Program ((C × ℕ) × List (Fin d)) (Fin r)
    (prodBitEncoding (prodBitEncoding bits natBitEncoding) (listBitEncoding (finBitEncoding d))) (finBitEncoding r)}
  {c : C} {domCode : RecordFrameCode d} {defs : FoldDefs r}

variable (dom lab defs) in
/-- **The local identities of the definitions of a fold** for a family of relations: every piece names earlier
definitions and no base relation, every fibre an earlier definition; the relation of a union is the union of its pieces
on the domain, that of a fibre the fibre of its label on the relation of its definition. -/
structure Denotes (rel : ℕ → (Fin n → Fin d) → Prop) : Prop where
  refs : ∀ i (h : i < defs.length), ∀ pc ∈ defs[i].1, pc.1 = [] ∧ ∀ j ∈ pc.2, j < i
  fibreEarlier : ∀ i (h : i < defs.length), ∀ ref ∈ defs[i].2, ref.1 < i
  union : ∀ i (h : i < defs.length), defs[i].2 = none →
    ∀ z, rel i z ↔ dom z ∧ ∃ pc ∈ defs[i].1, ∀ j ∈ pc.2, rel j z
  fibre : ∀ i (h : i < defs.length), ∀ ref ∈ defs[i].2, ∀ z, rel i z ↔ rel ref.1 z ∧ lab ref.2.1 z = ref.2.2

/-- **The relations of the definitions are the denoted relations.** -/
theorem foldRel_eq_of_denote {rel : ℕ → (Fin n → Fin d) → Prop} (H : Denotes dom lab defs rel) :
    ∀ i < defs.length, FoldRel dom (fun _ _ => False) lab defs i = rel i := by
  intro i
  induction i using Nat.strong_induction_on with
  | ind i ih =>
      intro hi
      rcases hdf : defs[i].2 with _ | ref
      · rw [foldRel_eq dom _ lab defs hi]
        funext z
        have hpcs : defs[i] = (defs[i].1, none) := by
          rw [← hdf]
        rw [hpcs, foldDefRel_none]
        apply propext
        rw [H.union i hi hdf z]
        constructor
        · rintro ⟨pc, hpc, hd, -, hj⟩
          refine ⟨hd, pc, hpc, fun j hj' => ?_⟩
          have hlt := (H.refs i hi pc hpc).2 j hj'
          have e := ih j hlt (lt_trans hlt hi)
          rw [← e]
          have := hj j hj'
          rwa [getD_foldRels_take dom _ lab defs (Nat.le_of_lt hi) hlt] at this
        · rintro ⟨hd, pc, hpc, hj⟩
          refine ⟨pc, hpc, hd, fun b hb => ?_, fun j hj' => ?_⟩
          · rw [(H.refs i hi pc hpc).1] at hb
            exact absurd hb (List.not_mem_nil)
          · have hlt := (H.refs i hi pc hpc).2 j hj'
            rw [getD_foldRels_take dom _ lab defs (Nat.le_of_lt hi) hlt, ih j hlt (lt_trans hlt hi)]
            exact hj j hj'
      · have hmem : ref ∈ defs[i].2 := by rw [hdf]; rfl
        have hlt := H.fibreEarlier i hi ref hmem
        rw [foldRel_fibre dom _ lab defs hi hdf hlt, ih ref.1 hlt (lt_trans hlt hi)]
        funext z
        exact propext (H.fibre i hi ref hmem z).symm

/-- **The hypotheses of a fold from the relations its definitions denote** (Section 12): the frame and the
preservation of the domain, the local identities of the definitions, the preservation of the relations of the unions,
and for every fibre the label congruence on the relation of its definition, read by the query. -/
theorem foldHyps_of_denote {rel : ℕ → (Fin n → Fin d) → Prop} (hdomFor : RecordFrameFor dom domCode)
    (hdomClosed : PreservesRelation op dom) (H : Denotes dom lab defs rel)
    (hclosed : ∀ i (h : i < defs.length), defs[i].2 = none → PreservesRelation op (rel i))
    (hcong : ∀ i (h : i < defs.length), ∀ ref ∈ defs[i].2, LabelCongruence op (rel ref.1) (lab ref.2.1))
    (hread : ∀ i (h : i < defs.length), ∀ ref ∈ defs[i].2, ∀ a, rel ref.1 a →
      query.run ((c, ref.2.1), List.ofFn a) = lab ref.2.1 a) :
    FoldHyps op dom (fun _ _ => False) lab query c domCode [] defs := by
  have heq := foldRel_eq_of_denote H
  refine ⟨hdomFor, hdomClosed, fun b h => absurd h (Nat.not_lt_zero b), fun b h => absurd h (Nat.not_lt_zero b),
    fun df hdf pc hpc b hb => ?_, fun i hi pc hpc j hj => (H.refs i hi pc hpc).2 j hj, H.fibreEarlier,
    fun i hi hnone => ?_, fun i hi ref href => ?_, fun i hi ref href a ha => ?_⟩
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hdf
    rw [(H.refs i hi pc hpc).1] at hb
    exact absurd hb (List.not_mem_nil)
  · rw [heq i hi]
    exact hclosed i hi hnone
  · have hlt := H.fibreEarlier i hi ref href
    rw [heq ref.1 (lt_trans hlt hi)]
    exact hcong i hi ref href
  · have hlt := H.fibreEarlier i hi ref href
    rw [heq ref.1 (lt_trans hlt hi)] at ha
    exact hread i hi ref href a ha

/-! ## Definitions placed at an index -/

variable (dom lab) in
/-- **The local identities of a list of definitions placed at the index `base`** of a fold: the identities of
`Denotes` for the definition `l[i]` at the index `base + i`. -/
structure DenotesAt (base : ℕ) (l : FoldDefs r) (rel : ℕ → (Fin n → Fin d) → Prop) : Prop where
  refs : ∀ i (h : i < l.length), ∀ pc ∈ l[i].1, pc.1 = [] ∧ ∀ j ∈ pc.2, j < base + i
  fibreEarlier : ∀ i (h : i < l.length), ∀ ref ∈ l[i].2, ref.1 < base + i
  union : ∀ i (h : i < l.length), l[i].2 = none →
    ∀ z, rel (base + i) z ↔ dom z ∧ ∃ pc ∈ l[i].1, ∀ j ∈ pc.2, rel j z
  fibre : ∀ i (h : i < l.length), ∀ ref ∈ l[i].2, ∀ z, rel (base + i) z ↔ rel ref.1 z ∧ lab ref.2.1 z = ref.2.2

/-- The identities of a list at the index `0` are those of the fold of the list. -/
theorem denotes_of_denotesAt {l : FoldDefs r} {rel : ℕ → (Fin n → Fin d) → Prop} (H : DenotesAt dom lab 0 l rel) :
    Denotes dom lab l rel where
  refs i h pc hpc := by simpa using H.refs i h pc hpc
  fibreEarlier i h ref href := by simpa using H.fibreEarlier i h ref href
  union i h hn z := by simpa using H.union i h hn z
  fibre i h ref href z := by simpa using H.fibre i h ref href z

/-- **The identities of two consecutive lists of definitions** give those of their concatenation. -/
theorem DenotesAt.append {base : ℕ} {l₁ l₂ : FoldDefs r} {rel : ℕ → (Fin n → Fin d) → Prop}
    (H₁ : DenotesAt dom lab base l₁ rel) (H₂ : DenotesAt dom lab (base + l₁.length) l₂ rel) :
    DenotesAt dom lab base (l₁ ++ l₂) rel := by
  have split : ∀ i (h : i < (l₁ ++ l₂).length), (∃ h₁ : i < l₁.length, (l₁ ++ l₂)[i] = l₁[i]) ∨
      (∃ h₂ : i - l₁.length < l₂.length, l₁.length ≤ i ∧ (l₁ ++ l₂)[i] = l₂[i - l₁.length]) := by
    intro i h
    by_cases hi : i < l₁.length
    · exact Or.inl ⟨hi, List.getElem_append_left hi⟩
    · rw [List.length_append] at h
      exact Or.inr ⟨by omega, by omega, List.getElem_append_right (by omega)⟩
  have hidx : ∀ i, l₁.length ≤ i → base + l₁.length + (i - l₁.length) = base + i := by intro i hi; omega
  refine ⟨fun i h pc hpc => ?_, fun i h ref href => ?_, fun i h hn z => ?_, fun i h ref href z => ?_⟩
  · rcases split i h with ⟨h₁, e⟩ | ⟨h₂, hle, e⟩
    · rw [e] at hpc
      exact H₁.refs i h₁ pc hpc
    · rw [e] at hpc
      obtain ⟨hb, hj⟩ := H₂.refs _ h₂ pc hpc
      exact ⟨hb, fun j hj' => by have := hj j hj'; omega⟩
  · rcases split i h with ⟨h₁, e⟩ | ⟨h₂, hle, e⟩
    · rw [e] at href
      exact H₁.fibreEarlier i h₁ ref href
    · rw [e] at href
      have := H₂.fibreEarlier _ h₂ ref href
      omega
  · rcases split i h with ⟨h₁, e⟩ | ⟨h₂, hle, e⟩
    · rw [e] at hn ⊢
      exact H₁.union i h₁ hn z
    · rw [e] at hn ⊢
      rw [← hidx i hle]
      exact H₂.union _ h₂ hn z
  · rcases split i h with ⟨h₁, e⟩ | ⟨h₂, hle, e⟩
    · rw [e] at href
      exact H₁.fibre i h₁ ref href z
    · rw [e] at href
      rw [← hidx i hle]
      exact H₂.fibre _ h₂ ref href z

/-- **The definitions of a fold denote its own relations** when every piece names earlier definitions and no base
relation and every fibre an earlier definition. -/
theorem denotesAt_foldRel {rel : ℕ → (Fin n → Fin d) → Prop}
    (hrefs : ∀ i (h : i < defs.length), ∀ pc ∈ defs[i].1, pc.1 = [] ∧ ∀ j ∈ pc.2, j < i)
    (hfib : ∀ i (h : i < defs.length), ∀ ref ∈ defs[i].2, ref.1 < i)
    (hrel : ∀ j < defs.length, rel j = FoldRel dom (fun _ _ => False) lab defs j) :
    DenotesAt dom lab 0 defs rel := by
  refine ⟨fun i h pc hpc => by simpa using hrefs i h pc hpc, fun i h ref href => by simpa using hfib i h ref href,
    fun i h hn z => ?_, fun i h ref href z => ?_⟩
  · rw [Nat.zero_add, hrel i h, foldRel_eq dom _ lab defs h]
    have hpcs : defs[i] = (defs[i].1, none) := by rw [← hn]
    rw [hpcs, foldDefRel_none]
    unfold DefRel FramePieceRel
    constructor
    · rintro ⟨pc, hpc, hd, -, hj⟩
      refine ⟨hd, pc, hpc, fun j hj' => ?_⟩
      have hlt := (hrefs i h pc hpc).2 j hj'
      rw [hrel j (lt_trans hlt h)]
      have := hj j hj'
      rwa [getD_foldRels_take dom _ lab defs (Nat.le_of_lt h) hlt] at this
    · rintro ⟨hd, pc, hpc, hj⟩
      refine ⟨pc, hpc, hd, fun b hb => ?_, fun j hj' => ?_⟩
      · rw [(hrefs i h pc hpc).1] at hb
        exact absurd hb List.not_mem_nil
      · have hlt := (hrefs i h pc hpc).2 j hj'
        rw [getD_foldRels_take dom _ lab defs (Nat.le_of_lt h) hlt, ← hrel j (lt_trans hlt h)]
        exact hj j hj'
  · have hlt := hfib i h ref href
    rw [Nat.zero_add, hrel i h, foldRel_fibre dom _ lab defs h href hlt, hrel ref.1 (lt_trans hlt h)]

end Denote

end SymPlGH.Evaluation.Summation
