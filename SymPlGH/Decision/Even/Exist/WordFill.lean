module

public import SymPlGH.Decision.Even.Exist.CertBlocks
public import SymPlGH.Decision.Even.Exist.Word

/-!
# The word laws of an even certificate from its remainders

See Lemmas 14.20 and 43.2. For remainders with names (`RemData.Names`) whose sizes are the dimensions
of the shape, the word laws hold in the native class of the remainders (`RemData.wordLaws_of`) when the decomposition
blocks of the shape are the flat reads of native coisometries onto names whose squares sum to the identity (the
blocks of `RemData.exists_blocks`), the listed generators are members of the class, and the codes and sizes of the
blocks and generators are those of the layout. Schur's lemma at the names is `RemData.schur`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Even.Exist

open SymPlGH.Even.Support SymPlGH.Even.Support.NativeObject SymPlGH.TwoSorted SymPlGH.Record.Direct Matrix
open SymPlGH.NativeOwner SymPlGH.Decision.Compile SymPlGH.Decision.Compile.Bal SymPlGH.Decision.Even.Cert
open scoped Matrix Kronecker BigOperators

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T}
  {C : D.RightEntranceCarriers DR.control period phasePeriod}

variable {E : EvenTableLetters D DL DR C}

namespace RemData

variable (Q : RemData E) (K : KindObjs D.residuePalette) (Mi : MirrorData D.residuePalette)

/-- When the name sizes are the letter dimensions, the size of a remainder code is its code
    dimension. -/
theorem sz_rem_eq {t : Shape} (hdim : ∀ r, Q.sz r = t.dim r) (c : ℕ) : (Q.family K).sz (.rem c) = dimC t c := by
  rcases c with _ | r
  · rfl
  · simp only [dimC, Nat.add_one_ne_zero, ite_false, Nat.add_sub_cancel]
    exact hdim r

/-- The size of a pair of remainders is the product of their code dimensions. -/
theorem eszL_pair {t : Shape} (hdim : ∀ r, Q.sz r = t.dim r) (c c' : ℕ) :
    eszL (Q.family K).sz [.rem c, .rem c'] = dimC t c * dimC t c' := by
  simp only [eszL, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, Q.sz_rem_eq K hdim]

/-- The size of a single remainder is its code dimension. -/
theorem eszL_one {t : Shape} (hdim : ∀ r, Q.sz r = t.dim r) (c : ℕ) :
    eszL (Q.family K).sz [.rem c] = dimC t c := by
  simp only [eszL, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, Q.sz_rem_eq K hdim]

/-- **The decomposition blocks of a pair of remainders** in the shape: the flat reads of native coisometries onto
names whose squares sum to the identity, with the sizes of their words. -/
def BlocksAt (t : Shape) (B : ℕ → FM) (nN c l : ℕ) : Prop :=
  ∃ (m : ℕ) (code : Fin m → ℕ) (slot : Fin m → ℕ) (e : ∀ k, Matrix (wordObj (Q.family K).obj [.rem (code k)]).X
      (wordObj (Q.family K).obj [.rem c, .rem (l + 1)]).X ℂ),
    t.eblk c l = List.ofFn (fun k => (code k, [0], slot k)) ∧ (∀ k, code k ≤ nN) ∧
    (∀ k, e k ∈ (wordObj (Q.family K).obj [.rem c, .rem (l + 1)]).Hom (wordObj (Q.family K).obj [.rem (code k)])) ∧
    ∑ k, (e k)ᴴ * e k = 1 ∧
    (∀ k, t.mat B (slot k) = (Q.family K).flat [.rem c, .rem (l + 1)] [.rem (code k)] (e k)) ∧
    (∀ k, t.rows (slot k) = dimC t (code k) ∧ t.cols (slot k) = dimC t c * dimC t (l + 1))

/-- **The word laws of an even certificate from its remainders** (Lemma 14.20). -/
theorem wordLaws_of {nN : ℕ} (hN : Q.Names nN) {t : Shape} {B : ℕ → FM} (hdim : ∀ r, Q.sz r = t.dim r)
    (hnN : nN ≤ t.nrem) (hblk : ∀ c ≤ t.nrem, ∀ l < t.nrem, Q.BlocksAt K t B nN c l)
    (hblk0 : ∀ c l, ¬ (c ≤ t.nrem ∧ l < t.nrem) → t.eblk c l = [])
    (hgenCodes : ∀ g ∈ t.catGens, ∀ c ∈ g.1 ++ g.2.1, c ≤ t.nrem)
    (hgenSize : ∀ g ∈ t.catGens, t.rows g.2.2 = gsz t g.2.1 ∧ t.cols g.2.2 = gsz t g.1)
    (hgen : ∀ g ∈ t.catGens, t.mat B g.2.2 ∈ ((Q.family K).nc Mi).N (g.1.map .rem) (g.2.1.map .rem)) :
    WordLaws t B ((Q.family K).nc Mi) nN := by
  -- the blocks of every pair, inside and outside the range
  have hin : ∀ c l, ∀ e ∈ t.eblk c l, c ≤ t.nrem ∧ l < t.nrem := by
    intro c l e he
    by_contra h
    rw [hblk0 c l h] at he
    exact absurd he List.not_mem_nil
  refine ⟨Q.sz_rem_eq K hdim, hnN, fun c l e he => ?_, fun c l e he => ?_, fun c hc l hl e he => ?_,
    fun c hc l hl e he => ?_, fun c hc l hl => ?_, hgenCodes, hgenSize, hgen, fun k k' hk hk' F hF => ?_⟩
  · obtain ⟨hc, hl⟩ := hin c l e he
    obtain ⟨m, code, slot, f, heb, -⟩ := hblk c hc l hl
    rw [heb, List.mem_ofFn] at he
    obtain ⟨k, rfl⟩ := he
    rfl
  · obtain ⟨hc, hl⟩ := hin c l e he
    obtain ⟨m, code, slot, f, heb, hcode, -⟩ := hblk c hc l hl
    rw [heb, List.mem_ofFn] at he
    obtain ⟨k, rfl⟩ := he
    exact hcode k
  · obtain ⟨m, code, slot, f, heb, -, -, -, -, hsz⟩ := hblk c hc l hl
    rw [heb, List.mem_ofFn] at he
    obtain ⟨k, rfl⟩ := he
    exact hsz k
  · obtain ⟨m, code, slot, f, heb, -, hf, -, hmat, -⟩ := hblk c hc l hl
    rw [heb, List.mem_ofFn] at he
    obtain ⟨k, rfl⟩ := he
    rw [hmat k]
    exact ⟨f k, hf k, rfl⟩
  · obtain ⟨m, code, slot, f, heb, -, -, hsum, hmat, -⟩ := hblk c hc l hl
    rw [heb, List.map_ofFn, List.sum_ofFn]
    have hterm : ∀ k, fmul (dimC t c * dimC t (l + 1)) (dimC t (code k)) (dimC t c * dimC t (l + 1))
        (fadj (dimC t (code k)) (dimC t c * dimC t (l + 1)) (t.mat B (slot k))) (t.mat B (slot k)) =
        (Q.family K).flat [.rem c, .rem (l + 1)] [.rem c, .rem (l + 1)] ((f k)ᴴ * f k) := by
      intro k
      rw [hmat k]
      have h1 := (Q.family K).flat_mul (f k) (f k)ᴴ
      have h2 := (Q.family K).flat_conjTranspose (f k)
      rw [Q.eszL_pair K hdim, Q.eszL_one K hdim] at h1 h2
      rw [h2] at h1
      exact h1.symm
    simp only [Function.comp_apply, hterm]
    have hone := (Q.family K).flat_one [.rem c, .rem (l + 1)]
    rw [Q.eszL_pair K hdim] at hone
    rw [← hone, ← hsum]
    change ∑ k, (Q.family K).flatₗ _ _ ((f k)ᴴ * f k) = (Q.family K).flatₗ _ _ (∑ k, (f k)ᴴ * f k)
    rw [map_sum]
  · obtain ⟨a, ha⟩ := Q.schur K Mi hN hk hk' hF
    refine ⟨a, ?_⟩
    rw [ha, Q.sz_rem_eq K hdim]

end RemData

end SymPlGH.Decision.Even.Exist
