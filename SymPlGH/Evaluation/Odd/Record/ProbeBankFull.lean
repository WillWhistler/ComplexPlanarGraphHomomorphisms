module

public import SymPlGH.Evaluation.Odd.Record.TermDiagram
public import SymPlGH.Evaluation.Odd.Record.RootColumn
public import SymPlGH.Even.Direct.RecordProbeDiagram
/-!
# The probe columns of the islands lie in a finite bank, from a finite-type full alphabet

Lemma 12.7 with Theorem 13.30 (the regular injective-tuple idempotent is
applied once, at a fixed root reading of an actual frame bundle, and is not adjoined to the palette; every member of
that signature is `L(W)` for an actual tensor `W` at `b`), Lemma 13.28 (restriction there is a single linear map).

The regular restriction is not an actual tensor, so the record's own compressed tensors need not have
finite type over all diagrams. The text reads every probe map as a fixed linear reading of an actual
tensor of the full frame, the restriction applied once at the boundary. Here:

* `exists_bank_of_alphabetRows`: rows read linearly from diagrams of any alphabet with finitely many rays
  between every two words, between boundedly many pairs of words, lie in a finite bank;
* `RecordDatum.unitOf_compressed`: when the datum's tensors are the compressions (by isometries `κ` at
  the letters) of the readings of a full alphabet on the same generators, every generator rooted and all
  but the unit two-sided, every probe map is the compression of the full reading of a diagram
  (the rooted diagrams of `realisedAs_unitOf`, `compress_diagram`);
* `RecordDatum.exists_probeColumnBank_of_full`: the probe columns lie in a finite bank when the full
  alphabet has finite type.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.Decision.Spaces SymPlGH.Record.Direct
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped BigOperators Kronecker

/-- **Rows read linearly from diagrams of an alphabet of finite type lie in a finite bank** (Theorems 13.30 and 15.22):
rows over a subfield of `ℂ` whose complex images are, up to a scalar, fixed linear readings of typed diagrams between
boundedly many pairs of words. -/
theorem exists_bank_of_alphabetRows {L : ExactFieldPresentation} {Λ : Type} (A : Alphabet Λ)
    (hFT : ∀ X Y : Word Λ, (projectiveRay ℂ '' Set.range (A.read' : Diagram A.Gen X Y → _)).Finite)
    {ι : Type} [Fintype ι] (S : Set (ι → L.K)) {nb : ℕ} (X Y : Fin nb → Word Λ)
    (Lin : ∀ m, Word.Mat A.dim (X m) (Y m) →ₗ[ℂ] (ι → ℂ))
    (real : ∀ x ∈ S, ∃ (m : Fin nb) (D : Diagram A.Gen (X m) (Y m)) (s : ℂ),
      (fun p => L.complexEmbedding (x p)) = s • Lin m (A.read' D)) :
    ∃ (n : ℕ) (rep : Fin n → ι → L.K), (∀ r, rep r ≠ 0) ∧ ∀ x ∈ S, InRowBank rep x := by
  classical
  have banks := fun m : Fin nb => exists_bank_of_rays_linear
    (Set.range (A.read' : Diagram A.Gen (X m) (Y m) → _)) (hFT (X m) (Y m)) (Lin m)
  choose n rep hne hrep using banks
  obtain ⟨N, repC, -, hrepC⟩ := exists_bank_of_fintype
    (fun t : (Σ m : Fin nb, Fin (n m)) => rep t.1 t.2)
  have lift : ∀ (m : Fin nb) (y : ι → ℂ), InRowBank (rep m) y → InRowBank repC y := by
    intro m y hy
    rcases hy with h0 | ⟨t, r, _, rfl⟩
    · exact Or.inl h0
    · exact hrepC ⟨m, r⟩ t
  refine exists_bank_of_complexBank L.complexEmbedding S repC fun x hx => ?_
  obtain ⟨m, D, s, e⟩ := real x hx
  rw [e]
  exact lift m _ (hrep m _ ⟨D, rfl⟩ s)

variable {L : ExactFieldPresentation} {R : RecordDatum L}

/-- The compression at the boundary of the probe words, as a linear map. -/
def compressLin {X Y : Word (Option (Fin R.letters))} (df : Option (Fin R.letters) → ℕ)
    (κl : ∀ a, Matrix (Fin (df a)) (Fin (R.tensorsR.dim a)) ℂ) :
    Word.Mat df X Y →ₗ[ℂ] Matrix (R.IX Y) (R.IX X) ℂ where
  toFun F := (wordCompression R.tensorsR.dim df κl Y)ᴴ * F * wordCompression R.tensorsR.dim df κl X
  map_add' F G := by rw [Matrix.mul_add, Matrix.add_mul]
  map_smul' t F := by rw [Matrix.mul_smul, Matrix.smul_mul]; rfl

end SymPlGH.Evaluation.Odd.Record
