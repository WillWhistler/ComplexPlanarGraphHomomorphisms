module

public import SymPlGH.Paper.Section14DiscBitsFixed
public import SymPlGH.Paper.Section14CompositeSeamRel

/-!
# Marked wires through a disc with seams inserted (Section 14.10, Lemma 14.55)

A seam is two local tensors in their ports before a disc, the first from the port `p` of the disc to `p₁`, the second
back to `p` (`SeamLayers`). When the two face the same way (both a local tensor beside the identity of a word after
it, or both beside the identity of a word before it, `AlignedPair`), every marking of the seam passes its wires
unchanged, and it is active only if a wire of `p` is marked (`SeamPass`, `seamPass_atom_ident`, `seamPass_ident_atom`).
So every marking of the term of a disc with such seams inserted is a marking of the term of the disc, at least as
active (`SeamRel.termBits_incl`), and the marked wires of the disc with the seams are those of every expression whose
marked wires are those of the disc (`SeamRel.bitsIncl`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Record SymPlGH.Evaluation.Odd.Record

variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram)

/-- **Every marking of `t'` is a marking of `t`**, with the same marked wires at the two sides, at least as active. -/
def TermBitsIncl (t' t : Term Letter (Piece P)) : Prop :=
  ∀ bs bt act, termBits Cat ws t' bs bt act → ∃ act', termBits Cat ws t bs bt act' ∧ (act = true → act' = true)

/-- **A seam passes every marking**: through the two local tensors `l₁`, `l₂` of a seam the marked wires are unchanged,
and the seam is active only if a wire at its source is marked. -/
def SeamPass (l₁ l₂ : Term Letter (Piece P)) : Prop :=
  ∀ bs m bt a₁ a₂, termBits Cat ws l₁ bs m a₁ → termBits Cat ws l₂ m bt a₂ →
    bt = bs ∧ ((a₁ || a₂) = true → bs.any id = true)

/-- **Every seam of the condition `Q` passes every marking.** -/
def SeamsPass (Q : Term Letter (Piece P) → Prop) : Prop :=
  ∀ (p p₁ : Word) (l₁ l₂ : Term Letter (Piece P)) (d : Disc Letter (Piece P)),
    SeamLayers (plusKinds Cat ws) Q p p₁ l₁ l₂ d → SeamPass Cat ws l₁ l₂

/-- **The two local tensors of a seam face the same way**: both a local tensor beside the identity of a word after it,
or both beside the identity of a word before it. -/
def AlignedPair (l₁ l₂ : Term Letter (Piece P)) : Prop :=
  ∃ (x₁ x₂ : Piece P) (w₁ w₂ : Word), x₁.kind = .local ∧ x₂.kind = .local ∧
    ((l₁ = .tensor (.atom x₁) (.ident w₁) ∧ l₂ = .tensor (.atom x₂) (.ident w₂)) ∨
      (l₁ = .tensor (.ident w₁) (.atom x₁) ∧ l₂ = .tensor (.ident w₂) (.atom x₂)))

variable {Cat ws}

/-! ## Unmarked prefixes and suffixes -/

theorem replicate_append_cancel {a b : ℕ} {x y : List Bool}
    (h : List.replicate a false ++ x = List.replicate b false ++ y) (hab : a ≤ b) :
    x = List.replicate (b - a) false ++ y := by
  rw [show b = a + (b - a) by omega, List.replicate_add, List.append_assoc] at h
  simpa using List.append_cancel_left h

theorem append_replicate_cancel {a b : ℕ} {x y : List Bool}
    (h : x ++ List.replicate a false = y ++ List.replicate b false) (hab : a ≤ b) :
    x = y ++ List.replicate (b - a) false := by
  have h' := congrArg List.reverse h
  simp only [List.reverse_append, List.reverse_replicate] at h'
  have := congrArg List.reverse (replicate_append_cancel h' hab)
  simpa [List.reverse_append, List.reverse_replicate] using this

theorem any_replicate_append (n : ℕ) (x : List Bool) :
    (List.replicate n false ++ x).any id = x.any id := by
  simp [List.any_append]

theorem any_append_replicate (n : ℕ) (x : List Bool) :
    (x ++ List.replicate n false).any id = x.any id := by
  simp [List.any_append]

/-! ## Seams facing the same way pass every marking -/

/-- **Two local tensors beside the identity of a word after them pass every marking**, from the lengths of their
sides: the source of the first and the target of the second are one string, and so are the target of the first and
the source of the second. -/
theorem seamPass_atom_ident {x₁ x₂ : Piece P} {w₁ w₂ : Word} (hx₁ : x₁.kind = .local) (hx₂ : x₂.kind = .local)
    (h1 : x₁.src.length + w₁.length = x₂.tgt.length + w₂.length)
    (h2 : x₁.tgt.length + w₁.length = x₂.src.length + w₂.length) :
    SeamPass Cat ws (.tensor (.atom x₁) (.ident w₁)) (.tensor (.atom x₂) (.ident w₂)) := by
  intro bs m bt a₁ a₂ hl₁ hl₂
  obtain ⟨v₁, hv₁, rfl, rfl, rfl⟩ := termBits_atomIdent hx₁ hl₁
  obtain ⟨v₂, hv₂, hm, rfl, rfl⟩ := termBits_atomIdent hx₂ hl₂
  rcases Nat.le_total x₁.tgt.length x₂.src.length with hle | hle
  · have e := replicate_append_cancel hm hle
    subst e
    simp only [List.length_append, List.length_replicate] at hv₁
    refine ⟨?_, ?_⟩
    · rw [← List.append_assoc, ← List.replicate_add]
      congr 2
      omega
    · intro h
      simp only [any_replicate_append, Bool.or_self] at h ⊢
      exact h
  · have e := replicate_append_cancel hm.symm hle
    subst e
    simp only [List.length_append, List.length_replicate] at hv₂
    refine ⟨?_, ?_⟩
    · rw [← List.append_assoc, ← List.replicate_add]
      congr 2
      omega
    · intro h
      simp only [any_replicate_append, Bool.or_self] at h ⊢
      exact h

/-- **Two local tensors beside the identity of a word before them pass every marking**, from the lengths of their
sides. -/
theorem seamPass_ident_atom {x₁ x₂ : Piece P} {w₁ w₂ : Word} (hx₁ : x₁.kind = .local) (hx₂ : x₂.kind = .local)
    (h1 : w₁.length + x₁.src.length = w₂.length + x₂.tgt.length)
    (h2 : w₁.length + x₁.tgt.length = w₂.length + x₂.src.length) :
    SeamPass Cat ws (.tensor (.ident w₁) (.atom x₁)) (.tensor (.ident w₂) (.atom x₂)) := by
  intro bs m bt a₁ a₂ hl₁ hl₂
  obtain ⟨v₁, hv₁, rfl, rfl, rfl⟩ := termBits_identAtom hx₁ hl₁
  obtain ⟨v₂, hv₂, hm, rfl, rfl⟩ := termBits_identAtom hx₂ hl₂
  rcases Nat.le_total x₁.tgt.length x₂.src.length with hle | hle
  · have e := append_replicate_cancel hm hle
    subst e
    simp only [List.length_append, List.length_replicate] at hv₁
    refine ⟨?_, ?_⟩
    · rw [List.append_assoc, ← List.replicate_add]
      congr 2
      omega
    · intro h
      simp only [any_append_replicate, Bool.or_self] at h ⊢
      exact h
  · have e := append_replicate_cancel hm.symm hle
    subst e
    simp only [List.length_append, List.length_replicate] at hv₂
    refine ⟨?_, ?_⟩
    · rw [List.append_assoc, ← List.replicate_add]
      congr 2
      omega
    · intro h
      simp only [any_append_replicate, Bool.or_self] at h ⊢
      exact h

/-- **The two local tensors of a seam that face the same way pass every marking.** -/
theorem seamPass_of_aligned {Q : Term Letter (Piece P) → Prop} {p p₁ : Word} {l₁ l₂ : Term Letter (Piece P)}
    {d : Disc Letter (Piece P)} (hl : SeamLayers (plusKinds Cat ws) Q p p₁ l₁ l₂ d) (ha : AlignedPair l₁ l₂) :
    SeamPass Cat ws l₁ l₂ := by
  obtain ⟨-, -, s1, t1, -, -, -, s2, t2, -, -, -, -⟩ := hl
  obtain ⟨x₁, x₂, w₁, w₂, hx₁, hx₂, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := ha
  · simp only [Term.src, Term.tgt, plusKinds] at s1 t1 s2 t2
    refine seamPass_atom_ident hx₁ hx₂ ?_ ?_
    · have := congrArg List.length (s1.trans t2.symm); simpa using this
    · have := congrArg List.length (t1.trans s2.symm); simpa using this
  · simp only [Term.src, Term.tgt, plusKinds] at s1 t1 s2 t2
    refine seamPass_ident_atom hx₁ hx₂ ?_ ?_
    · have := congrArg List.length (s1.trans t2.symm); simpa using this
    · have := congrArg List.length (t1.trans s2.symm); simpa using this

/-- **Every seam passes every marking where the two local tensors of every seam face the same way.** -/
theorem seamsPass_of_aligned {Q : Term Letter (Piece P) → Prop}
    (h : ∀ (p p₁ : Word) (l₁ l₂ : Term Letter (Piece P)) (d : Disc Letter (Piece P)),
      SeamLayers (plusKinds Cat ws) Q p p₁ l₁ l₂ d → AlignedPair l₁ l₂) :
    SeamsPass Cat ws Q :=
  fun p p₁ l₁ l₂ d hl => seamPass_of_aligned hl (h p p₁ l₁ l₂ d hl)

/-! ## Markings along the constructions -/

theorem termBitsIncl_refl (t : Term Letter (Piece P)) : TermBitsIncl Cat ws t t :=
  fun _ _ act h => ⟨act, h, id⟩

theorem termBitsIncl_comp {f' f g' g : Term Letter (Piece P)} (hf : TermBitsIncl Cat ws f' f)
    (hg : TermBitsIncl Cat ws g' g) : TermBitsIncl Cat ws (.comp f' g') (.comp f g) := by
  intro bs bt act h
  obtain ⟨m, a₁, a₂, h1, h2, rfl⟩ := termBits_comp.mp h
  obtain ⟨b₁, k1, i1⟩ := hf _ _ _ h1
  obtain ⟨b₂, k2, i2⟩ := hg _ _ _ h2
  refine ⟨b₁ || b₂, termBits_comp.mpr ⟨m, b₁, b₂, k1, k2, rfl⟩, fun ha => ?_⟩
  rcases Bool.or_eq_true_iff.mp ha with ha | ha
  · simp [i1 ha]
  · simp [i2 ha]

theorem termBitsIncl_tensor {f' f g' g : Term Letter (Piece P)} (hf : TermBitsIncl Cat ws f' f)
    (hg : TermBitsIncl Cat ws g' g) : TermBitsIncl Cat ws (.tensor f' g') (.tensor f g) := by
  intro bs bt act h
  obtain ⟨b₁, b₂, c₁, c₂, a₁, a₂, rfl, rfl, h1, h2, rfl⟩ := termBits_tensor.mp h
  obtain ⟨d₁, k1, i1⟩ := hf _ _ _ h1
  obtain ⟨d₂, k2, i2⟩ := hg _ _ _ h2
  refine ⟨d₁ || d₂, termBits_tensor.mpr ⟨b₁, b₂, c₁, c₂, d₁, d₂, rfl, rfl, k1, k2, rfl⟩, fun ha => ?_⟩
  rcases Bool.or_eq_true_iff.mp ha with ha | ha
  · simp [i1 ha]
  · simp [i2 ha]

variable {Q : Term Letter (Piece P) → Prop}

/-- **A seam inserted before a disc**: every marking of the seam and the disc after it is a marking of the disc, at
least as active, when the seam passes every marking. -/
theorem termBitsIncl_seam {p₁ : Word} {l₁ l₂ : Term Letter (Piece P)} {d' d : Disc Letter (Piece P)} {p : Word}
    (hs : SeamPass Cat ws l₁ l₂)
    (hd : TermBitsIncl Cat ws (Disc.term (plusKinds Cat ws) d') (Disc.term (plusKinds Cat ws) d)) :
    TermBitsIncl Cat ws
      (Disc.term (plusKinds Cat ws) (.local p (some l₁) (.disc (.local p₁ (some l₂) (.disc d' .nil)) .nil)))
      (Disc.term (plusKinds Cat ws) d) := by
  intro bs bt act h
  simp only [Disc.term, Body.term] at h
  obtain ⟨m, a₁, aR, h1, hR, rfl⟩ := termBits_comp.mp h
  have hR' := termBits_tensor_nil' Cat ws hR
  obtain ⟨m₂, a₂, a₃, h2, h3, rfl⟩ := termBits_comp.mp hR'
  have h3' := termBits_tensor_nil' Cat ws h3
  obtain ⟨rfl, hact⟩ := hs bs m m₂ a₁ a₂ h1 h2
  obtain ⟨a', k, i⟩ := hd _ _ _ h3'
  refine ⟨a', k, fun ha => ?_⟩
  by_cases h₃ : a₃ = true
  · exact i h₃
  · have h12 : (a₁ || a₂) = true := by
      cases a₁ <;> cases a₂ <;> cases a₃ <;> simp_all
    exact termBits_act (Cat := Cat) (ws := ws) _ k (by simp [hact h12])

mutual
/-- **Every marking of the term of a disc with seams inserted is a marking of the term of the disc**, at least as
active, when every seam passes every marking. -/
theorem SeamRel.termBits_incl (hp : SeamsPass Cat ws Q) : ∀ {d' d : Disc Letter (Piece P)},
    SeamRel (plusKinds Cat ws) Q d' d →
      TermBitsIncl Cat ws (Disc.term (plusKinds Cat ws) d') (Disc.term (plusKinds Cat ws) d)
  | _, _, .local _ none hb => by
      simp only [Disc.term]; exact BodyRel.termBits_incl hp hb
  | _, _, .local _ (some l) hb => by
      simp only [Disc.term]; exact termBitsIncl_comp (termBitsIncl_refl l) (BodyRel.termBits_incl hp hb)
  | _, _, .wrap _ _ _ hd => by
      simp only [Disc.term]
      exact termBitsIncl_comp (termBitsIncl_refl _) (termBitsIncl_comp (termBitsIncl_refl _)
        (termBitsIncl_tensor (termBitsIncl_refl _) (termBitsIncl_tensor (SeamRel.termBits_incl hp hd)
          (termBitsIncl_refl _))))
  | _, _, .bend _ => termBitsIncl_refl _
  | _, _, .pairing _ _ _ _ hd => by
      simp only [Disc.term]; exact termBitsIncl_comp (SeamRel.termBits_incl hp hd) (termBitsIncl_refl _)
  | _, _, .bendFront _ _ hd => by
      simp only [Disc.term]
      exact termBitsIncl_comp (termBitsIncl_refl _)
        (termBitsIncl_tensor (SeamRel.termBits_incl hp hd) (termBitsIncl_refl _))
  | _, _, .seam p p₁ l₁ l₂ hd hl => termBitsIncl_seam (hp p p₁ l₁ l₂ _ hl) (SeamRel.termBits_incl hp hd)

/-- **Every marking of the juxtaposition of a construction with seams inserted is one of the construction.** -/
theorem BodyRel.termBits_incl (hp : SeamsPass Cat ws Q) : ∀ {b' b : Body Letter (Piece P)},
    BodyRel (plusKinds Cat ws) Q b' b →
      TermBitsIncl Cat ws (Body.term (plusKinds Cat ws) b') (Body.term (plusKinds Cat ws) b)
  | _, _, .nil => termBitsIncl_refl _
  | _, _, .disc hd r => by
      simp only [Body.term]
      exact termBitsIncl_tensor (SeamRel.termBits_incl hp hd) (BodyRel.termBits_incl hp r)
  | _, _, .leg _ r => by
      simp only [Body.term]
      exact termBitsIncl_tensor (termBitsIncl_refl _) (BodyRel.termBits_incl hp r)
end

/-- **The marked wires of a disc with seams inserted are those of every expression whose marked wires are those of the
disc**, when every seam passes every marking. -/
theorem SeamRel.bitsIncl (hp : SeamsPass Cat ws Q) {d' d : Disc Letter (Piece P)}
    (hr : SeamRel (plusKinds Cat ws) Q d' d) {x : CExpr P.R.signature}
    (h : BitsIncl Cat ws (Disc.term (plusKinds Cat ws) d) x) :
    BitsIncl Cat ws (Disc.term (plusKinds Cat ws) d') x := by
  intro bs bt act hb
  obtain ⟨a', k, i⟩ := SeamRel.termBits_incl hp hr bs bt act hb
  obtain ⟨a'', k', i'⟩ := h bs bt a' k
  exact ⟨a'', k', fun ha => i' (i ha)⟩

end SymPlGH.Paper.Section14Composite
