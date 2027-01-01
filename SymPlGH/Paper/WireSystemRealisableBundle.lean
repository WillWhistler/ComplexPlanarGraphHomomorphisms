module

public import SymPlGH.Paper.WireSystemRealisableLaws

/-!
# Lemma 14.13 with the boxes of the paper: the realisable vectors

Lemma 14.13 at the matrix of the datum, with the boxes and the maps of the system as Step 7 of its proof defines them:
the boxes are the realisable vectors on the strings, the maps of the system the realisable maps between strings that
commute with the passages of both colours. `wireSystem_realisableLaws` bundles, at every even datum of finite raw
type, the wire system with base vectors (the laws (W1) to (W4) and (B1)), (B2), the unit, the zero vectors and the
cups, the three operations on boxes, (B3), (B4) in the form of Lemma 14.20(a) (one term), (B5), (B6), Lemma 14.20(b)
and the finiteness of the lines of the Gram matrices of the closed trees.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.WireSystemRoute

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.CopyPartition SymPlGH.TwoSorted
  FieldReaderCycle

/-- **Finite type provides a wire system with base vectors at the matrix of the datum, with the boxes of the paper**
(Lemma 14.13 with Step 7 of its proof, and Lemma 14.20). For an even datum `D` with a framed cyclic presentation `Cy`
of finite raw type, the replay table of the route at the replica of order one of `D` at roots is a wire system with
base vectors whose Hadamard matrix is the block of `D`, and, with the realisable vectors as boxes and the realisable
maps commuting with both passages as maps of the system:

* (B2) at every vacuum of a bank, the diagonal blocks of the passage through the dual of its current send the vacuum
  to a nonzero constant times a listed readout of that side;
* the number `1`, the zero vectors and the cups of the strings are boxes; boxes are closed under juxtaposition,
  rotation and closing a string against its dual;
* (B3) the base vectors are boxes;
* (B4), Lemma 14.20(a): every box on a string based at the source one is a nonzero multiple of one base-vector form
  `J(β_{N'} ⊗ β_N)` with `J` a map of the system;
* (B5) the two emitted vectors of every base-vector form with a map of the system are boxes;
* (B6) the values of the closed trees are boxes;
* Lemma 14.20(b): every linear combination of boxes on such a string is a sum of at most `dim Y` base-vector forms;
* the Gram matrices of the closed trees of each side lie on finitely many lines. -/
theorem wireSystem_realisableLaws {q : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
    {D : FramedProductData P₀ R₀} {n : ℕ}
    (Cy : FramedCyclicPresentation D n) (even : FramedCyclicPresentation.IsEvenDatum D n)
    (raw : Cy.HasFiniteRawType) :
    ∃ E : EvenRouteEntrance (D.replica 1 (Cy.rootCoefficients 1)) (Cy.replicaAtRoots 1),
      letI := E.nonempty
      ∃ _ : RouteWireSystem E.X,
        (∀ a b : Fin q, (routeTable E.X (routeTyping E.X)).H (Fin.cast (pow_one q).symm a)
          (Fin.cast (pow_one q).symm b) = (routeLetters E.X).ι
            (Cy.rootCoefficients 1 (D.presentation.block a b))) ∧
        -- (B2)
        (∀ s, ∀ ω ∈ (routeTable E.X (routeTyping E.X)).vacua s,
          ∃ k ∈ (routeTable E.X (routeTyping E.X)).decoders s, ∃ c : (routeLetters E.X).K.K, c ≠ 0 ∧
            ∀ x, x < (routeTable E.X (routeTyping E.X)).q →
              ∀ a', a' < (routeTable E.X (routeTyping E.X)).old.dim ((routeExtraction E.X).vacLetter ω) →
                ∑ a : Fin ((routeTable E.X (routeTyping E.X)).old.dim ((routeExtraction E.X).vacLetter ω)),
                    (routeTable E.X (routeTyping E.X)).pass s ((routeExtraction E.X).vacLetter ω, true)
                        x x a' a.val *
                      (routeTable E.X (routeTyping E.X)).old.coupon ω []
                        [((routeExtraction E.X).vacLetter ω, true)] [a.val] [] =
                  c * (routeTable E.X (routeTyping E.X)).old.coupon k []
                    [((routeExtraction E.X).vacLetter ω, true),
                      ((if s then (routeTable E.X (routeTyping E.X)).L.strandR
                        else (routeTable E.X (routeTyping E.X)).L.strandL), false)] [a', x] []) ∧
        -- the unit, the zero vectors and the cups
        IsRealisableBox E.X [] (fun _ => 1) ∧
        (∀ Y : Word, IsRealisableBox E.X Y fun _ => 0) ∧
        (∀ Y : Word, (∀ a ∈ Y, a.1 ∈ (routeTable E.X (routeTyping E.X)).oldLetters) →
          IsRealisableBox E.X (Y ++ WordNode.dualWord Y)
            fun l => if l.drop Y.length = (l.take Y.length).reverse then 1 else 0) ∧
        -- juxtaposition
        (∀ (Y₁ Y₂ : Word) (ψ₁ ψ₂ : List ℕ → (routeLetters E.X).K.K),
          (∀ a ∈ Y₁, a.1 ∈ (routeTable E.X (routeTyping E.X)).oldLetters) →
          (∀ a ∈ Y₂, a.1 ∈ (routeTable E.X (routeTyping E.X)).oldLetters) →
          IsRealisableBox E.X Y₁ ψ₁ → IsRealisableBox E.X Y₂ ψ₂ →
          IsRealisableBox E.X (Y₁ ++ Y₂) fun l => ψ₁ (l.take Y₁.length) * ψ₂ (l.drop Y₁.length)) ∧
        -- rotation
        (∀ (W R : Word) (ψ : List ℕ → (routeLetters E.X).K.K),
          (∀ a ∈ W, a.1 ∈ (routeTable E.X (routeTyping E.X)).oldLetters) →
          (∀ a ∈ R, a.1 ∈ (routeTable E.X (routeTyping E.X)).oldLetters) →
          IsRealisableBox E.X (W ++ R) ψ →
          IsRealisableBox E.X (R ++ W) fun l => ψ (l.drop R.length ++ l.take R.length)) ∧
        -- closing
        (∀ (Y₁ Y Y₂ : Word) (ψ : List ℕ → (routeLetters E.X).K.K),
          (∀ a ∈ Y₁, a.1 ∈ (routeTable E.X (routeTyping E.X)).oldLetters) →
          (∀ a ∈ Y, a.1 ∈ (routeTable E.X (routeTyping E.X)).oldLetters) →
          (∀ a ∈ Y₂, a.1 ∈ (routeTable E.X (routeTyping E.X)).oldLetters) →
          IsRealisableBox E.X (Y₁ ++ ((Y ++ WordNode.dualWord Y) ++ Y₂)) ψ →
          IsRealisableBox E.X (Y₁ ++ Y₂) fun l => sumOver (routeTable E.X (routeTyping E.X)).old.dim Y
            (fun x => ψ (l.take Y₁.length ++ ((x ++ x.reverse) ++ l.drop Y₁.length)))) ∧
        -- (B3)
        (∀ s, ∀ ω ∈ (routeTable E.X (routeTyping E.X)).vacua s,
          IsRealisableBox E.X [((routeExtraction E.X).vacLetter ω, true)]
            fun y => (routeTable E.X (routeTyping E.X)).old.coupon ω []
              [((routeExtraction E.X).vacLetter ω, true)] y []) ∧
        -- (B4): Lemma 14.20(a)
        (∀ (Y : Word) (ψ : List ℕ → (routeLetters E.X).K.K),
          (∀ a ∈ Y, a.1 ∈ (routeTable E.X (routeTyping E.X)).oldLetters) →
          PathChain (routeTable E.X (routeTyping E.X)).letterPath 1 Y → IsRealisableBox E.X Y ψ →
          ∃ ωR ∈ (routeTable E.X (routeTyping E.X)).vacua true,
          ∃ ωL ∈ (routeTable E.X (routeTyping E.X)).vacua false, ∃ J : List ℕ → List ℕ → (routeLetters E.X).K.K,
            IsSystemMap E.X (baseWord E.X [ωR, ωL]) Y J ∧
            ∃ c : (routeLetters E.X).K.K, c ≠ 0 ∧ ∀ y, Valid (routeTable E.X (routeTyping E.X)).old.dim Y y →
              ψ y = c * sumOver (routeTable E.X (routeTyping E.X)).old.dim (baseWord E.X [ωR, ωL])
                (fun b => J y b * baseState E.X [ωR, ωL] b)) ∧
        -- (B5)
        (∀ (Y : Word) (oR : Option ℕ), (∀ a ∈ Y, a.1 ∈ (routeTable E.X (routeTyping E.X)).oldLetters) →
          (∀ ω ∈ oR, ω ∈ (routeTable E.X (routeTyping E.X)).vacua true) →
          ∀ ω ∈ (routeTable E.X (routeTyping E.X)).vacua false, ∀ J : List ℕ → List ℕ → (routeLetters E.X).K.K,
          IsSystemMap E.X (baseWord E.X (oR.toList ++ [ω])) Y J → ∀ c : (routeLetters E.X).K.K,
            IsRealisableBox E.X (Y ++ WordNode.dualWord [((routeExtraction E.X).vacLetter ω, true)])
              fun l => c * sumOver (routeTable E.X (routeTyping E.X)).old.dim (baseWord E.X oR.toList) (fun b =>
                J (l.take Y.length) (b ++ (l.drop Y.length).reverse) * baseState E.X oR.toList b)) ∧
        (∀ (Y : Word), (∀ a ∈ Y, a.1 ∈ (routeTable E.X (routeTyping E.X)).oldLetters) →
          ∀ ω ∈ (routeTable E.X (routeTyping E.X)).vacua true, ∀ (oL : Option ℕ),
          (∀ ω ∈ oL, ω ∈ (routeTable E.X (routeTyping E.X)).vacua false) →
          ∀ J : List ℕ → List ℕ → (routeLetters E.X).K.K,
          IsSystemMap E.X (baseWord E.X ([ω] ++ oL.toList)) Y J → ∀ c : (routeLetters E.X).K.K,
            IsRealisableBox E.X (Y ++ WordNode.dualWord [((routeExtraction E.X).vacLetter ω, true)])
              fun l => c * sumOver (routeTable E.X (routeTyping E.X)).old.dim (baseWord E.X oL.toList) (fun b =>
                J (l.take Y.length) ((l.drop Y.length).reverse ++ b) * baseState E.X oL.toList b)) ∧
        -- (B6)
        (∀ (word : ℕ → Word) (t : RootTree), t.Good (routeTable E.X (routeTyping E.X)) word →
          IsRealisableBox E.X (t.portWord word) (t.state (routeTable E.X (routeTyping E.X)) word)) ∧
        -- Lemma 14.20(b)
        (∀ (Y : Word) (m : ℕ) (es : Fin m → List ℕ → (routeLetters E.X).K.K) (κ : Fin m → (routeLetters E.X).K.K)
          (ψ : List ℕ → (routeLetters E.X).K.K),
          (∀ a ∈ Y, a.1 ∈ (routeTable E.X (routeTyping E.X)).oldLetters) →
          PathChain (routeTable E.X (routeTyping E.X)).letterPath 1 Y → (∀ k, IsRealisableBox E.X Y (es k)) →
          (∀ y, Valid (routeTable E.X (routeTyping E.X)).old.dim Y y → ψ y = ∑ k, κ k * es k y) →
          ∃ forms : List (List ℕ → (routeLetters E.X).K.K),
            forms.length ≤ (SymPlGH.Decision.Even.Cert.dimsOf (routeTable E.X (routeTyping E.X)).old.dim Y).prod ∧
            (∀ φ ∈ forms, IsSystemForm E.X Y φ) ∧
            ∀ y, Valid (routeTable E.X (routeTyping E.X)).old.dim Y y → ψ y = (forms.map fun φ => φ y).sum) ∧
        -- the lines of the Gram matrices of the closed trees
        ∀ [DecidableEq (routeLetters E.X).K.K] (s : Bool),
          {ρ | ∃ (word : ℕ → Word) (t : RootTree), t.shore = s ∧
            t.Good (routeTable E.X (routeTyping E.X)) word ∧
            rayOf (t.gram (routeTable E.X (routeTyping E.X)) word) = ρ}.Finite := by
  obtain ⟨E, ⟨W⟩, hH⟩ := exists_routeWireSystem_of_finiteRawType Cy even raw
  let _ : Nonempty (Fin (q ^ 1)) := E.nonempty
  exact ⟨E, W, hH, fun s ω hω => RouteWireSystem.baseVector_readout s hω, isRealisable_one,
    fun Y => isRealisable_zero Y, fun Y hY => isRealisable_cup Y hY,
    fun Y₁ Y₂ ψ₁ ψ₂ h₁ h₂ r₁ r₂ => IsRealisable.juxtapose h₁ h₂ r₁ r₂,
    fun W R ψ hW hR h => IsRealisable.rotate hW hR h,
    fun Y₁ Y Y₂ ψ h₁ hY h₂ h => IsRealisable.close h₁ hY h₂ h,
    fun s ω hω => isRealisable_baseVector s hω,
    fun Y ψ hY based h => realisable_baseVectorForm hY based h,
    fun Y oR hY hR ω hω J hJ c => isRealisable_emitted hY oR hR hω J hJ c,
    fun Y hY ω hω oL hL J hJ c => isRealisable_emittedRight hY hω oL hL J hJ c,
    fun word t good => isRealisable_closedTree word t good,
    fun Y m es κ ψ hY based real hψ => exists_systemForms_of_combination hY based es real κ hψ,
    fun s => W.closedTree_gram_lines_finite s⟩

end SymPlGH.Paper.WireSystemRoute
