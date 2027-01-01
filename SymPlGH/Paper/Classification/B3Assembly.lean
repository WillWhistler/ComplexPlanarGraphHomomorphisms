module

public import SymPlGH.Paper.Classification.B3Bridge
public import SymPlGH.Paper.HadamardPartsNormalForms
/-!
# Theorem B (3): every Hadamard part of every normal form

If the problems of a block and of one Hadamard part `D₀` of some normal form
of it reduce to each other, then so do the problems of the block and of every
Hadamard part of every normal form: by Lemma 3.2(ii) `D₀` is a Hadamard part
of every normal form, and two Hadamard parts of one normal form reduce to each
other (the identity after Lemma 3.2). The chain of the proof of Theorem B,
built from any normal form, supplies such a `D₀`.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Classification

open PlanarCounting.Statement SymPlGH.GHStatement

/-- **From one Hadamard part to all**, nonbipartite blocks. -/
theorem reduces_of_hadamardPart {q m n : ℕ} {P : Presentation q}
    {F : NormalForm P.denotation.table} {D : Presentation m}
    (hD : F.toPaper.IsHadamardPartOf (Matrix.of D.denotation.table))
    (toD : Nonempty (PublicFiniteQuery P D)) (fromD : Nonempty (PublicFiniteQuery D P))
    {Q : Presentation n} (S : HadamardPart F Q.denotation.table) :
    Reduces P Q ∧ Reduces Q P := by
  obtain ⟨toD⟩ := toD
  obtain ⟨fromD⟩ := fromD
  obtain ⟨⟨toQ⟩, ⟨fromQ⟩⟩ := S.nonempty_queries_of_isHadamardPartOf hD
  exact ⟨reduces_of_publicFiniteQuery (fromQ.comp toD),
    reduces_of_publicFiniteQuery (fromD.comp toQ)⟩

/-- **From one Hadamard part to all**, bipartite blocks. -/
theorem reduces_of_bipartiteHadamardPart {k l₀ r₀ : ℕ} {L R : Type} {B : L → R → Qbar}
    {P : Presentation k} {F : BipartiteNormalForm B} {F₀ : ExactFieldPresentation}
    {B₀ : Fin l₀ → Fin r₀ → F₀.K}
    (hD : F.toPaper.IsHadamardPartOf (Matrix.of fun x y => F₀.intoQbar (B₀ x y)))
    (toD : Nonempty (PublicFiniteQuery P (SymPlGH.Paper.bipartiteDouble F₀ B₀)))
    (fromD : Nonempty (PublicFiniteQuery (SymPlGH.Paper.bipartiteDouble F₀ B₀) P))
    {l' r' : ℕ} {D : Fin l' → Fin r' → Qbar} {Q : Presentation (l' + r')}
    (hQ : Q.denotation.table = double D) (S : BipartiteHadamardPart F D) :
    Reduces P Q ∧ Reduces Q P := by
  obtain ⟨toD⟩ := toD
  obtain ⟨fromD⟩ := fromD
  have hQ' := eq_bipartiteDouble hQ
  obtain rfl := intoQbar_blockOfDouble hQ
  obtain ⟨⟨toQ⟩, ⟨fromQ⟩⟩ :=
    BipartiteHadamardPart.nonempty_queries_of_isHadamardPartOf Q.field F₀ (blockOfDouble Q) B₀ S hD
  have key := And.intro (reduces_of_publicFiniteQuery (fromQ.comp toD))
    (reduces_of_publicFiniteQuery (fromD.comp toQ))
  rw [← hQ'] at key
  exact key

end SymPlGH.Classification
