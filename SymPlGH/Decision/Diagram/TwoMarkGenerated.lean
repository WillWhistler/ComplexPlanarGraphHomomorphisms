module

public import SymPlGH.Decision.Diagram.Realize
public import SymPlGH.Decision.Negative.CandValue

/-!
# Drawn two-mark tables are decoded readings of generated maps

Theorem 41.3 (for any passing candidate the spaces contain the relevant replica
diagrams), Section 43 (every two-mark class table occurs; the rows on the replica with the sole self-dual
carrier `A`, encoding `A` identically and `X` isometrically in `A A`) and Lemma 43.1.

A literal expression whose base literal matrices are the image slots of a certificate (clause (I):
each image intertwines with its literal matrix through the encodings) is the decoded reading of a
generated map, over a word encoding whose unit identities are clause (U) (`LitF.generated`); it is
read back by any left inverse of the encoding of its target (`Intw.decode_left`). No isometry is
used: the encodings enter only through `WordEnc` and the left inverse, so the encoding `ι` of the
odd sort into `A A` may be taken unnormalised (`ι^* ι = ‖f‖² · 1`, left inverse `ι^* / ‖f‖²`, both
with entries in the field of the sheet).

* `twoMark_generated`: the two-mark table of every drawn graph with admissible vertex rows, as an
  effect on the tested word `A A` and as a state on it (Section 43 reads the tested space
  into the tested word);
* `typedTwoMark_generated`: the same for the typed tables of the sorted branches, whose vertex weights
  are the sort indicators (`typedBoundaryGraphValue_eq_gval`).
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Diagram

open CategoryTheory MonoidalCategory SymPlGH.Decision.Compile SymPlGH.Decision.Compile.Bal
open SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Words

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  {d : SymPlGH.MonoidalDagger C} {r : FlatCat d} {κ Λ Col σ : Type} [Fintype Col] [ColNum Col]
  [DecidableEq Col] [Nonempty Col] {R : κ → C} {D : Λ → C} {nL : Λ ⊕ κ → ℕ} {jL : Λ ⊕ κ → FM}
  {η : FM} {G : ∀ X Y : Word (Λ ⊕ κ), Set (real (gl R D) X ⟶ real (gl R D) Y)}
  {base : Word (Λ ⊕ κ) → Word (Λ ⊕ κ) → FM → Prop}

local notation "q" => Fintype.card Col

/-- **A literal expression in the image slots is the decoded reading of a generated map**, read
back by a left inverse `M` of the encoding of its target. -/
theorem LitF.generated (hW : WordEnc r (gl R D) nL jL η)
    (hbase : ∀ X Y t, base X Y t → ∃ g ∈ G X Y, Intw r (wsize nL X) (wsize nL Y)
      (wenc r (gl R D) nL jL η X) (wenc r (gl R D) nL jL η Y) g t)
    {X Y : Word (Λ ⊕ κ)} {n m : ℕ} {T : List Col → List Col → ℂ} (hT : LitF nL base X Y n m T)
    {M : FM} (hM : fmul (wsize nL Y) (r.osz (real (gl R D) Y)) (wsize nL Y) M
      (wenc r (gl R D) nL jL η Y) = fid (wsize nL Y)) :
    ∃ f : real (gl R D) X ⟶ real (gl R D) Y, Generated d G f ∧
      Intw r (wsize nL X) (wsize nL Y) (wenc r (gl R D) nL jL η X) (wenc r (gl R D) nL jL η Y) f
        (flat m n T) ∧
      fmul (wsize nL Y) (r.osz (real (gl R D) Y)) (wsize nL X) M
        (fmul (r.osz (real (gl R D) Y)) (r.osz (real (gl R D) X)) (wsize nL X) (r.read f)
          (wenc r (gl R D) nL jL η X)) = flat m n T := by
  obtain ⟨f, hf, hi⟩ := exists_generated_of_lit hW hbase hT.2.2
  exact ⟨f, hf, hi, Intw.decode_left hi hM⟩

/-- The two-mark table of a graph as a function on colour lists. -/
def twoMarkTab {V E0 : Type} [Fintype V] [Fintype E0] (Gr : PlanarHom.MultiGraph (Fin 2 ⊕ V) E0)
    (W : Matrix Col Col ℂ) (wt : V → Col → ℂ) : List Col → ℂ
  | [x₀, x₁] => Negative.gval Gr W wt ![x₀, x₁]
  | _ => 0

/-- The two-mark sum of the conjugate data is the conjugate of the two-mark sum. -/
theorem gval_star {V E0 : Type} [Fintype V] [Fintype E0] (G : PlanarHom.MultiGraph (Fin 2 ⊕ V) E0)
    (W : Matrix Col Col ℂ) (wt : V → Col → ℂ) (x : Fin 2 → Col) :
    star (Negative.gval G W wt x) = Negative.gval G (W.map star) (fun v c => star (wt v c)) x := by
  simp only [Negative.gval, star_sum, star_mul', star_prod, Matrix.map_apply]

/-- **Drawn two-mark tables as literal states with the table itself** (Theorem 41.3 and Section 43): the adjoint
of the literal effect of the conjugate data. The palette must realize the edge state
of `conj W` on the sorts of the two ends of every graph edge and the spiders with the conjugate
vertex weights. -/
theorem twoMark_state_realized {lt : σ → Λ ⊕ κ} (hlt : ∀ s, nL (lt s) = q) (dl : σ → σ)
    (hdl : ∀ s, dl (dl s) = s) (γ : σ → Col → ℂ) (hγ : ∀ s c, γ s c * star (γ s c) = 1)
    (hcup : ∀ s, LitF nL base .empty (wT lt [s, dl s]) 0 2 fun y _ => pairD (γ s) y)
    (Adm : List σ → (Col → ℂ) → Prop)
    (hsp : ∀ ss u, Adm ss u → RealizedMem nL base lt ss (spiderEff u)) (sA : σ)
    (hdlA : dl sA = sA) (hγA : ∀ c, γ sA c = 1) {V E0 : Type} [Fintype V] [Fintype E0]
    [DecidableEq E0] (Gr : PlanarHom.MultiGraph (Fin 2 ⊕ V) E0)
    (Dr : SymPlGH.OrderedBoundaryDrawing Gr) (W : Matrix Col Col ℂ) (wt : V → Col → ℂ)
    (srt : Port E0 → σ) (hA : ∀ i b, srt (.inr i, b) = sA)
    (hWc : ∀ e, W.map star ∈ edgeWs nL base lt (srt (.inl e, true)) (srt (.inl e, false)))
    (hAdm : ∀ (u : Fin 2 ⊕ V) (w : List (Port E0)), w.Nodup →
      (∀ p, p ∈ w ↔ portAt Gr p = some u) →
        Adm (psorts srt w) (markWeight (fun v c => star (wt v c)) u)) :
    LitF nL base .empty (wT lt [sA, sA]) 0 2 fun y _ => twoMarkTab Gr W wt y := by
  have hT := twoMark_realized hlt dl hdl γ hγ hcup Adm hsp sA hdlA hγA Gr Dr (W.map star)
    (fun v c => star (wt v c)) srt hA hWc hAdm
  refine (LitF.adjoint hT).congr fun y _ hy _ => ?_
  match y, hy with
  | [x₀, x₁], _ =>
    simp only [twoMarkTab]
    rw [gval_star]
    congr 1
    · ext a b; simp
    · funext v c; simp

end SymPlGH.Decision.Diagram
