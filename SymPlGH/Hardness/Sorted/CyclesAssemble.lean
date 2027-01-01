module

public import SymPlGH.Hardness.Sorted.CyclesAugMain
public import SymPlGH.Hardness.Sorted.CyclesParity
public import SymPlGH.Hardness.Sorted.CyclesNormalFn

/-!
# The matchgate product form from the cut binaries and the Boolean step

Section 27 assembled (Lemma 27.14): for a plane class whose plane
networks have absorbing cut binaries (`CutBinaries`),
the one-constraint network of every normalized member factorizes (Theorem 27.6), and so
do its gluing with its conjugate mirror (the norm) and its ladders
(the pairings). If moreover every one-bit signature `φ_g` read
from the one-constraint factorization is a matchgate Lemma 27.12, every
normalized member has matchgate product form
(`PlaneClass.normalizedProductForm_of_cut`), and hence every nonzero
member of positive arity has matchgate product form with one parity
(`PlaneClass.prodMG_of_cut`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Hardness.Sorted.Cycles

open PlanarHom.Boolean (Cube)
open SymPlGH.Bridge
open scoped ComplexConjugate Classical

variable {e : ℕ} {G : Type} [Fintype G] {group : Fin e → G}

/-- **(Lemma 27.9)**: the normalized product form at arity `n ≥ 2` from
the cut binaries and the matchgate property of the one-bit signatures. -/
theorem PlaneClass.normalizedProductForm_of_cut (C : PlaneClass group) (he : 0 < e)
    (hcut : CutBinaries C) {n : ℕ} (hn : 2 ≤ n)
    (hmg : ∀ Q ∈ C.mem n,
      (∀ as : List (Cube e), as.length = n → (∀ x ∈ as, IsConst group x) →
        (walshL as Q ≠ 0 ↔ listSum as = cube0)) →
      walshL (List.replicate n cube0) Q = 1 →
      ∀ F₁ : (oneNet n).Factorization group (fun _ => walshFn n Q),
        ∀ g, CaiFuMatchgateIdentities (phi F₁ g)) :
    NormalizedProductForm C n := by
  refine normalizedProductForm_of C fun Q hQ hev hone => ?_
  have hA : NormalFn group n (walshFn n Q) := C.normalFn hQ hev hone
  have h1 : 1 ≤ n := by omega
  let F₁ : (oneNet n).Factorization group (fun _ => walshFn n Q) :=
    Classical.choice (nonempty_factorization hcut he _ (planeNetOneNet h1) _ (fun _ => ⟨Q, hQ, rfl⟩)
      fun _ => hA)
  refine ⟨F₁, hmg Q hQ hev hone F₁, ?_, ?_⟩
  · -- the norm, from the gluing with the conjugate mirror
    have hQ2 : ∀ c, ∃ Q' ∈ C.mem ((glueNet n).ar c),
        glueFn (walshFn n Q) (mirrorFn (walshFn n Q)) c = fun α => walshL (List.ofFn α) Q' := by
      intro c
      cases c
      · exact ⟨Q, hQ, rfl⟩
      · exact ⟨mirrorT Q, C.mirror hQ, mirrorFn_walshFn Q⟩
    have hA2 : ∀ c, NormalFn group ((glueNet n).ar c)
        (glueFn (walshFn n Q) (mirrorFn (walshFn n Q)) c) := by
      intro c
      cases c
      · exact hA
      · exact hA.mirror
    exact norm_eq_prodFn hA F₁ (Classical.choice (nonempty_factorization hcut he _ (planeNetGlueNet h1) _ hQ2
      hA2))
  · -- the pairings, from the ladders
    exact pairing_realizable hA F₁ (fun ops hops =>
      Classical.choice (nonempty_factorization hcut he _ (planeNetLadderP ops h1 hops) _
        (fun _ => ⟨Q, hQ, rfl⟩) fun _ => hA))

/-- **The matchgate product form with the parity** from the cut binaries and the Boolean
step: every nonzero member of positive arity has a Walsh transform of
matchgate product form supported on the tuples of one sum. -/
theorem PlaneClass.prodMG_of_cut (C : PlaneClass group) (he : 0 < e) (hcut : CutBinaries C)
    {n : ℕ}
    (hmg : 2 ≤ n + 1 → ∀ Q ∈ C.mem (n + 1),
      (∀ as : List (Cube e), as.length = n + 1 → (∀ x ∈ as, IsConst group x) →
        (walshL as Q ≠ 0 ↔ listSum as = cube0)) →
      walshL (List.replicate (n + 1) cube0) Q = 1 →
      ∀ F₁ : (oneNet (n + 1)).Factorization group (fun _ => walshFn (n + 1) Q),
        ∀ g, CaiFuMatchgateIdentities (phi F₁ g))
    {f : Tensor e} (hf : f ∈ C.mem (n + 1))
    (hnz : ∃ x : Fin (n + 1) → Cube e, f (List.ofFn x) ≠ 0) :
    ProdMG group (n + 1) (fun as => walshL as f) ∧
      ∃ ε : Cube e, IsConst group ε ∧ ∀ as : List (Cube e), as.length = n + 1 →
        walshL as f ≠ 0 → listSum as = ε :=
  C.prodMG_of_normalized (fun h2 => C.normalizedProductForm_of_cut he hcut h2 (hmg h2)) hf hnz

end SymPlGH.Hardness.Sorted.Cycles
