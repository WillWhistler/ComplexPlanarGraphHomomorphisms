module

public import SymPlGH.Paper.Section33OneComponentInsertable

/-!
# Lemma 33.8 (one component), as printed

At a host whose problem is not `#P`-hard, with a choice whose Hadamard factor `H` has unit
diagonal, every factor `U` of `H` is universal: if some matrix `R` insertable at `U` (the list of
`R ⊗ I` and `𝟙 ⊗ I`, read on the colours, is insertable in the sense of Section 18) is symmetric and
positive definite, with a constant diagonal and positive entries, every entry of `Y₂(U)` is `1`.

* `oneComponent_full`: **Lemma 33.8**.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.OneComponent

open SymPlGH.GHStatement SymPlGH.Assembly SymPlGH.Hardness.Ordinary SymPlGH.Hardness.Ordinary.Channel
open SymPlGH.Paper.IndexInsertable

/-- **Lemma 33.8 (one component)**, as printed. Suppose that the problem of the host `P` is not
`#P`-hard, and let `L` be a choice whose Hadamard factor `H = L.core` has unit diagonal. Let `U`
be a factor of `H`: a bijection `φ` of the indices with pairs `(a, r)`, signs `γ` and matrices `U`
and `V` with unit diagonal, with `H((a, r), (a', r')) = γ(a, r) γ(a', r') U(a, a') V(r, r')`, such
that `𝟙 ⊗ I` is insertable. If some matrix `R` that is insertable at `U` (`R ⊗ I` is insertable,
together with `𝟙 ⊗ I`: the list of their pullbacks to the colours is insertable,
`IndexListInsertable`) is symmetric and positive definite, with a constant diagonal and with all
entries positive, then every entry of `Y₂(U)` is `1`. -/
theorem oneComponent_full {q : ℕ} (P : Presentation q) (L : OrdLift P)
    (hdiag : ∀ a, L.core a a = 1) (nh : ¬ IsTuringHard P) :
    ∀ {α W : Type} [Fintype α] [DecidableEq α] [Fintype W] [DecidableEq W]
      (T : TensorForm L.core α W), (∀ p, T.U p p = 1) → (∀ w, T.V w w = 1) →
      ∀ R : Matrix α α ℝ,
        IndexListInsertable L
          (fun i y y' => ((![tensorLift T R, tensorLift T (Matrix.of fun _ _ => 1)] i y y' : ℝ) :
            ℂ)) →
        R.IsSymm → RealPosDef R → (∀ a b, 0 < R a b) → (∃ d, ∀ a, R a a = d) →
          ∀ a b, bTwo T.U a b = 1 := by
  intro α W _ _ _ _ T hU hV R insertable symm pd pos hd
  have : Nonempty α := ⟨(T.φ ⟨0, L.order_pos⟩).1⟩
  have : Nonempty W := ⟨(T.φ ⟨0, L.order_pos⟩).2⟩
  exact oneComponent_insertable P L hdiag nh T hU hV R insertable symm pd pos hd

/-- **Lemma 33.8 (one component).** The printed statement: `oneComponent_full`. -/
alias oneComponent := oneComponent_full

end SymPlGH.Paper.OneComponent
