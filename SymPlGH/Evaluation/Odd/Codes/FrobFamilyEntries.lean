module

public import SymPlGH.Evaluation.Odd.Codes.FrobDiagAlgebraic
public import SymPlGH.Evaluation.Odd.Codes.FrobFrameChainL

/-!
# The entries of a family of Frobenius codes (Section 15)

Lemma 15.23 (the entries of the datum lie in a number field), Section 15.

The entries of the projections, products and units of the codes of a family and of their crossings form a finite set
(`FrobCodeFamily.entries`). It is algebraic when the family is (`FrobCodeFamily.entries_algebraic`), and a family whose
entries lie in the image of the complex embedding of a field `L` is over `L` (`FrobCodeFamily.overL_of_entries`). The
column map of the chain of the old reference into the regular frame is over `L` when the family, the resolution of the
frame and the old reference are (`FrameChain.frameChainOf_K_overL_of_family`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Codes

open Matrix SymPlGH.Evaluation.Frames
open SymPlGH.Evaluation.Odd.Record (MatOverL)
open PlanarCounting.Statement (ExactFieldPresentation)

namespace FrobCodeFamily

variable {σ : Type} [Fintype σ] [DecidableEq σ] (F : FrobCodeFamily σ)

open scoped Classical in
/-- **The entries of a family of codes**: those of the projection, the product and the unit of every code and of the
crossing of every two codes. -/
def entries : Finset ℂ :=
  (Finset.univ.biUnion fun s =>
    ((Finset.univ.image fun p : (F.code s).H × (F.code s).H => (F.code s).P p.1 p.2) ∪
      Finset.univ.image fun p : (F.code s).H × ((F.code s).H × (F.code s).H) => (F.code s).m p.1 p.2) ∪
      Finset.univ.image fun p : (F.code s).H × Unit => (F.code s).η p.1 p.2) ∪
    Finset.univ.biUnion fun st : σ × σ =>
      Finset.univ.image fun p : ((F.code st.2).H × (F.code st.1).H) × ((F.code st.1).H × (F.code st.2).H) =>
        F.T st.1 st.2 p.1 p.2

/-- The entries of the projections lie in the entry set. -/
theorem P_mem_entries (s : σ) (a b : (F.code s).H) : (F.code s).P a b ∈ F.entries := by
  classical
  unfold entries
  refine Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨s, Finset.mem_univ _, ?_⟩)
  exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(a, b), Finset.mem_univ _, rfl⟩))

/-- The entries of the multiplications lie in the entry set. -/
theorem m_mem_entries (s : σ) (a : (F.code s).H) (p : (F.code s).H × (F.code s).H) :
    (F.code s).m a p ∈ F.entries := by
  classical
  unfold entries
  refine Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨s, Finset.mem_univ _, ?_⟩)
  exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(a, p), Finset.mem_univ _, rfl⟩))

/-- The entries of the units lie in the entry set. -/
theorem η_mem_entries (s : σ) (a : (F.code s).H) (u : Unit) : (F.code s).η a u ∈ F.entries := by
  classical
  unfold entries
  refine Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨s, Finset.mem_univ _, ?_⟩)
  exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(a, u), Finset.mem_univ _, rfl⟩)

/-- The entries of the crossings lie in the entry set. -/
theorem T_mem_entries (s t : σ) (p : (F.code t).H × (F.code s).H) (q : (F.code s).H × (F.code t).H) :
    F.T s t p q ∈ F.entries := by
  classical
  unfold entries
  refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨(s, t), Finset.mem_univ _, ?_⟩)
  exact Finset.mem_image.mpr ⟨(p, q), Finset.mem_univ _, rfl⟩

/-- **The entries of an algebraic family are algebraic.** -/
theorem entries_algebraic (hF : F.Algebraic) : ∀ z ∈ F.entries, IsAlgebraic ℚ z := by
  classical
  intro z hz
  unfold entries at hz
  simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ, true_and] at hz
  rcases hz with ⟨s, (⟨p, rfl⟩ | ⟨p, rfl⟩) | ⟨p, rfl⟩⟩ | ⟨st, p, rfl⟩
  · exact hF.P s _ _
  · exact hF.m s _ _
  · exact hF.η s _ _
  · exact hF.T _ _ _ _

/-- **A family whose entries lie in the image of the complex embedding of `L` is over `L`.** -/
theorem overL_of_entries {L : ExactFieldPresentation} (h : ∀ z ∈ F.entries, z ∈ L.complexEmbedding.range) :
    F.OverL L where
  P s a b := h _ (F.P_mem_entries s a b)
  m s a p := h _ (F.m_mem_entries s a p)
  η s a u := h _ (F.η_mem_entries s a u)
  T s t p q := h _ (F.T_mem_entries s t p q)

end FrobCodeFamily

namespace FrameChain

variable {σ τ : Type} [Fintype σ] [DecidableEq σ] [Fintype τ] [DecidableEq τ] {L : ExactFieldPresentation}
  (F : CodeFamily σ) (G : FrobCodeFamily τ) (M : FrobMixedCrossing F.toFrob G) (C : (F.toFrob.sum G M).Coords)
  (O : OuterOpening F) (conj : L.K →+* L.K)
  (hc : ∀ z, L.complexEmbedding (conj z) = starRingEnd ℂ (L.complexEmbedding z)) {k' : ℕ}
  (R'' : C.FrameResolution k')

include conj hc

/-- **The column map of the chain of the old reference into the regular frame is over `L`** when the extended family,
the resolution of the frame and the old reference are over `L`. -/
theorem frameChainOf_K_overL_of_family (hΦ : (F.toFrob.sum G M).OverL L) (hR'' : MatOverL L R''.ι)
    (hO : MatOverL L O.res.ι) : MatOverL L (frameChainOf F G M C O R'').K :=
  chainK_overL F G M C O _ _ _ conj hc R'' hΦ hR'' hO

end FrameChain

end SymPlGH.Evaluation.Odd.Codes
