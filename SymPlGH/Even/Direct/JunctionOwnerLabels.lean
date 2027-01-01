module

public import SymPlGH.Even.Direct.Replay.ReplayOwnerLabels
public import SymPlGH.Even.Direct.StemBundle

/-!
# The junctions are typed by the labels of their ports

Lemma 14.23 (the grouping junctions are genuine cups of a concatenated word) and
Lemma 14.34 (an owner recipe has empty source and target equal to the concatenation of its
ordered port words).

The labelled segments of the dual of a word are its labelled segments reversed, each dual (`dualLabels`); taking duals
twice gives back the segments (`dualLabels_dualLabels`), and a port read from its other end carries the dual segments
(`portLabels_flip`). A junction, the genuine cup of a word `w` beside two identities of the empty word, is typed by
labels `P` on `w` and their duals on its dual (`junctionRecipe_labelTyped`). So a bundling junction is typed by the
labels of its ports when the crossings it reads carry the duals of the labels of its bundle
(`bundleNode_ownerLabels`), and an unbundling junction when its bundle carries the labels of the parts it sends
(`unbundleNode_ownerLabels`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner

/-! ## Dual labels -/

/-- The labelled segments of the dual of a dual word are its labelled segments. -/
theorem dualLabels_dualLabels (l : List LabelSeg) : dualLabels (dualLabels l) = l := by
  simp only [dualLabels, List.map_reverse, List.reverse_reverse, List.map_map]
  conv_rhs => rw [← List.map_id l]
  refine List.map_congr_left fun x _ => ?_
  obtain ⟨a, b, c⟩ := x
  simp [LabelSeg.dual]

/-- The dual labels have the length of the labels. -/
theorem length_dualLabels (l : List LabelSeg) : (dualLabels l).length = l.length := by
  simp [dualLabels]

/-- The dual labels of a concatenation are the dual labels of the parts in reverse order. -/
theorem dualLabels_append (l₁ l₂ : List LabelSeg) : dualLabels (l₁ ++ l₂) = dualLabels l₂ ++ dualLabels l₁ := by
  simp [dualLabels, List.map_append, List.reverse_append]

/-- **A port read from its other end carries the dual labelled segments.** -/
theorem portLabels_flip (p : MacroState) (e : ℕ) (b : Bool) :
    portLabels p (e, !b) = dualLabels (portLabels p (e, b)) := by
  cases b <;> simp [portLabels, dualLabels_dualLabels]

/-! ## Junctions -/

/-- **A junction is typed by the labels of its ports** (Lemmas 14.23 and 14.34): the genuine cup of a word reads labels
`P` on the word and their duals on its dual; the empty word reads no segment. -/
theorem junctionRecipe_labelTyped (ws : WordProgram) (listOne : ℕ → Bool) (tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ)
    {e₀ w : ℕ} (P : List LabelSeg) (empty : ws.word e₀ = []) (hP : P.length = (ws.word w).length) :
    ∃ lab : ℕ → List LabelSeg, (junctionRecipe e₀ w).LabelTyped lab ws listOne tsrc ∧
      (junctionRecipe e₀ w).lblSrc lab = [] ∧ (junctionRecipe e₀ w).lblTgt lab = P ++ dualLabels P := by
  let lab : ℕ → List LabelSeg := fun a => if a = w then P else []
  have lw : lab w = P := by simp [lab]
  have l0 : lab e₀ = [] := by
    by_cases h : e₀ = w
    · subst h
      rw [empty, List.length_nil, List.length_eq_zero_iff] at hP
      simp [lab, hP]
    · simp [lab, h]
  refine ⟨lab, ?_, ?_, ?_⟩
  · simp only [junctionRecipe, Expr.LabelTyped]
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · simp [l0, empty]
    · simp [l0, empty]
    · rw [lw, hP]
    · simp only [Expr.lblTgt, Expr.lblSrc, l0, List.append_nil]
  · simp only [junctionRecipe, Expr.lblSrc, l0, List.append_nil]
  · simp only [junctionRecipe, Expr.lblTgt, lw]

/-- **A bundling junction is typed by the labels of its ports** (Lemma 14.23): its bundle carries as
many labelled segments
as the letters of its word, and the crossings it reads carry their duals. -/
theorem bundleNode_ownerLabels (p : MacroState) (listOne : ℕ → Bool) (tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ)
    {e₀ w B : ℕ} {ξ : List (ℕ × Bool)} (empty : p.1.1.word e₀ = [])
    (hlen : (portLabels p (B, false)).length = (p.1.1.word w).length)
    (hdual : (ξ.reverse.map fun q => (q.1, !q.2)).flatMap (portLabels p) = dualLabels (portLabels p (B, false))) :
    ∃ lab : ℕ → List LabelSeg, (junctionRecipe e₀ w).LabelTyped lab p.1.1 listOne tsrc ∧
      (junctionRecipe e₀ w).lblSrc lab = [] ∧
      (junctionRecipe e₀ w).lblTgt lab = (bundleNode e₀ w B ξ).2.flatMap (portLabels p) := by
  obtain ⟨lab, ht, hs, hg⟩ := junctionRecipe_labelTyped p.1.1 listOne tsrc (portLabels p (B, false)) empty hlen
  refine ⟨lab, ht, hs, ?_⟩
  rw [hg, bundleNode, List.flatMap_cons, hdual]

/-- **An unbundling junction is typed by the labels of its ports** (Lemma 14.23): the parts it sends
carry as many labelled
segments as the letters of its word, and its bundle carries the same segments. -/
theorem unbundleNode_ownerLabels (p : MacroState) (listOne : ℕ → Bool) (tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ)
    {e₀ w B' : ℕ} {σ : ℕ → ℕ} {ξ : List (ℕ × Bool)} (empty : p.1.1.word e₀ = [])
    (hlen : ((ξ.map fun q => (σ q.1, q.2)).flatMap (portLabels p)).length = (p.1.1.word w).length)
    (hB : portLabels p (B', false) = (ξ.map fun q => (σ q.1, q.2)).flatMap (portLabels p)) :
    ∃ lab : ℕ → List LabelSeg, (junctionRecipe e₀ w).LabelTyped lab p.1.1 listOne tsrc ∧
      (junctionRecipe e₀ w).lblSrc lab = [] ∧
      (junctionRecipe e₀ w).lblTgt lab = (unbundleNode e₀ w B' σ ξ).2.flatMap (portLabels p) := by
  obtain ⟨lab, ht, hs, hg⟩ := junctionRecipe_labelTyped p.1.1 listOne tsrc _ empty hlen
  refine ⟨lab, ht, hs, ?_⟩
  rw [hg, unbundleNode, List.flatMap_append, List.flatMap_singleton,
    show ((B', true) : ℕ × Bool) = (B', !false) from rfl, portLabels_flip, hB]

end SymPlGH.Record.Direct
