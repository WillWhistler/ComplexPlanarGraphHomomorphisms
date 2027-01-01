module

public import SymPlGH.Paper.Section14DiscBitsSeam
public import SymPlGH.Paper.Section14CompositeRotationDiscSeamRelR

/-!
# Marked wires through a disc with seams of the maps of the rotated forms (Section 14.10, Lemma 14.55)

With a condition on the pair of local tensors of each seam (`SeamRel2`), every marking of the term of a disc with seams
inserted is a marking of the term of the disc, at least as active, when every seam passes every marking
(`SeamRel2.termBits_incl`). The seams of the maps of the rotated forms (`SeamPairR`) face the same way, the inclusion
and its adjoint being local tensors, so they pass every marking (`seamsPass2_pairR`), and the marked wires of the disc
with the seams are those of every expression whose marked wires are those of the disc (`SeamRelPR.bitsIncl`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Record SymPlGH.Evaluation.Odd.Record

variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram)

/-- **Every seam of the condition `Q₂` on its pair passes every marking.** -/
def SeamsPass2 (Q₂ : Term Letter (Piece P) → Term Letter (Piece P) → Prop) : Prop :=
  ∀ (p p₁ : Word) (l₁ l₂ : Term Letter (Piece P)) (d : Disc Letter (Piece P)),
    SeamLayers2 (plusKinds Cat ws) Q₂ p p₁ l₁ l₂ d → SeamPass Cat ws l₁ l₂

variable {Cat ws} {Q₂ : Term Letter (Piece P) → Term Letter (Piece P) → Prop}

mutual
/-- **Every marking of the term of a disc with seams inserted is a marking of the term of the disc**, at least as
active, when every seam passes every marking. -/
theorem SeamRel2.termBits_incl (hp : SeamsPass2 Cat ws Q₂) : ∀ {d' d : Disc Letter (Piece P)},
    SeamRel2 (plusKinds Cat ws) Q₂ d' d →
      TermBitsIncl Cat ws (Disc.term (plusKinds Cat ws) d') (Disc.term (plusKinds Cat ws) d)
  | _, _, .local _ none hb => by
      simp only [Disc.term]; exact BodyRel2.termBits_incl hp hb
  | _, _, .local _ (some l) hb => by
      simp only [Disc.term]; exact termBitsIncl_comp (termBitsIncl_refl l) (BodyRel2.termBits_incl hp hb)
  | _, _, .wrap _ _ _ hd => by
      simp only [Disc.term]
      exact termBitsIncl_comp (termBitsIncl_refl _) (termBitsIncl_comp (termBitsIncl_refl _)
        (termBitsIncl_tensor (termBitsIncl_refl _) (termBitsIncl_tensor (SeamRel2.termBits_incl hp hd)
          (termBitsIncl_refl _))))
  | _, _, .bend _ => termBitsIncl_refl _
  | _, _, .pairing _ _ _ _ hd => by
      simp only [Disc.term]; exact termBitsIncl_comp (SeamRel2.termBits_incl hp hd) (termBitsIncl_refl _)
  | _, _, .bendFront _ _ hd => by
      simp only [Disc.term]
      exact termBitsIncl_comp (termBitsIncl_refl _)
        (termBitsIncl_tensor (SeamRel2.termBits_incl hp hd) (termBitsIncl_refl _))
  | _, _, .seam p p₁ l₁ l₂ hd hl _ => termBitsIncl_seam (hp p p₁ l₁ l₂ _ hl) (SeamRel2.termBits_incl hp hd)

/-- **Every marking of the juxtaposition of a construction with seams inserted is one of the construction.** -/
theorem BodyRel2.termBits_incl (hp : SeamsPass2 Cat ws Q₂) : ∀ {b' b : Body Letter (Piece P)},
    BodyRel2 (plusKinds Cat ws) Q₂ b' b →
      TermBitsIncl Cat ws (Body.term (plusKinds Cat ws) b') (Body.term (plusKinds Cat ws) b)
  | _, _, .nil => termBitsIncl_refl _
  | _, _, .disc hd r => by
      simp only [Body.term]
      exact termBitsIncl_tensor (SeamRel2.termBits_incl hp hd) (BodyRel2.termBits_incl hp r)
  | _, _, .leg _ r => by
      simp only [Body.term]
      exact termBitsIncl_tensor (termBitsIncl_refl _) (BodyRel2.termBits_incl hp r)
end

/-- **The marked wires of a disc with seams inserted are those of every expression whose marked wires are those of the
disc**, when every seam passes every marking. -/
theorem SeamRel2.bitsIncl (hp : SeamsPass2 Cat ws Q₂) {d' d : Disc Letter (Piece P)}
    (hr : SeamRel2 (plusKinds Cat ws) Q₂ d' d) {x : CExpr P.R.signature}
    (h : BitsIncl Cat ws (Disc.term (plusKinds Cat ws) d) x) :
    BitsIncl Cat ws (Disc.term (plusKinds Cat ws) d') x := by
  intro bs bt act hb
  obtain ⟨a', k, i⟩ := SeamRel2.termBits_incl hp hr bs bt act hb
  obtain ⟨a'', k', i'⟩ := h bs bt a' k
  exact ⟨a'', k', fun ha => i' (i ha)⟩

/-! ## The seams of the maps of the rotated forms -/

variable {leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature} {rotAt : ℕ → Prop}

/-- **A local tensor of a seam of a map of a rotated form is a local tensor.** -/
theorem SeamPieceR.kind_local {a : Piece P} (h : SeamPieceR Cat ws leg rotAt a) : a.kind = .local := by
  obtain ⟨i, kk, s, M, -, -, ⟨j, -, rfl, -, -⟩ | ⟨j, -, rfl, -, -⟩⟩ := h <;> rfl

/-- **The two local tensors of a seam of a map of a rotated form face the same way.** -/
theorem SeamPairR.aligned {l₁ l₂ : Term Letter (Piece P)} (h : SeamPairR Cat ws leg rotAt l₁ l₂) :
    AlignedPair l₁ l₂ := by
  obtain ⟨w, a₁, a₂, -, h1, h2, hl⟩ := h
  exact ⟨a₁, a₂, w, w, h1.kind_local, h2.kind_local, hl⟩

variable (Cat ws leg rotAt) in
/-- **The seams of the maps of the rotated forms pass every marking.** -/
theorem seamsPass2_pairR : SeamsPass2 Cat ws (SeamPairR Cat ws leg rotAt) := by
  intro p p₁ l₁ l₂ d hl
  obtain ⟨i1, t1, s1, g1, a1, i2, t2, s2, g2, a2, hp, hq⟩ := hl
  exact seamPass_of_aligned (Q := fun _ => True)
    ⟨i1, t1, s1, g1, a1, i2, t2, s2, g2, a2, hp, trivial, trivial⟩ hq.aligned

/-- **The marked wires of a disc with the seams of the maps of the rotated forms inserted are those of every expression
whose marked wires are those of the disc.** -/
theorem SeamRelPR.bitsIncl {d' d : Disc Letter (Piece P)} (hr : SeamRelPR Cat ws leg rotAt d' d)
    {x : CExpr P.R.signature} (h : BitsIncl Cat ws (Disc.term (plusKinds Cat ws) d) x) :
    BitsIncl Cat ws (Disc.term (plusKinds Cat ws) d') x :=
  SeamRel2.bitsIncl (seamsPass2_pairR Cat ws leg rotAt) hr h

end SymPlGH.Paper.Section14Composite
