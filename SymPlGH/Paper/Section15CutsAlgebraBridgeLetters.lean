module

public import SymPlGH.Paper.Section15CutsAlgebraBridgeShore
public import SymPlGH.Evaluation.Odd.Record.FrobNewCodes

/-!
# Lemma 15.72(iii): the passages of the letters of charge `±1` through `𝒩` are tied to those through the numberings of
the coarse classes

The record datum of the verification component over the regular frame of the family of the coarse classes and the new
codes (`FrobNewCodes.exists_fusedRecord`) has, at a letter `a`, the passage of the regular frame through the charged
carrier of `a` (`ResolvedChargedData.emb_passage_eq`, `carrierLetters`). At a letter of charge `±1` the coarse classes
pass that carrier as the old charged carrier (`FrobNewCodes.charged_pass_inl`), so the chain `K` of the old reference
ties the passage to the compressed passage of the old frame through the old charged carrier, the passage of the
record datum over the numberings of the coarse classes (`ChargedInputData.emb_passage_eq`).

* `base_letter_tie`: the tie at a letter of charge `±1`;
* `mapRing_wordPassage_c`, `Tie.wordPassage_of_mem`, `wordPassC_tie`: ties of the letters of a word give the tie of
  the passage of the word, read in `ℂ`;
* `oldLetterPass`, `baseK_wordPassC_tie`: **the passage through `𝒩` of a word of letters of charge `±1` is tied by
  `K` to the passage of the word through the numberings of the coarse classes**, in the datum read at the letters of
  charge `±1`;
* `oldWordPass`, `baseKChain`, `baseK_regC_mul`, `baseK_print_tie`: the reference of that datum, read in `ℂ`, has
  the product of `𝒩`; on the sub-bimodule `1 ⊗ K` of the lift `X ⊗ ℛ` the two actions of the element of the
  record reference reading as `coarseBridge z` are those of the numbering `ι^* z` on the lift over the numberings
  of the coarse classes.

Paper: paragraph after Lemma 15.67; Lemma 15.72(iii).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Codes
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker

/-! ### Words of tied letters -/

section Words

variable {Λ Λ₀ : Type} [Fintype Λ] [DecidableEq Λ] [Fintype Λ₀] [DecidableEq Λ₀] {K : Matrix Λ Λ₀ ℂ}

/-- **Ties of the letters of a word give the tie of the word.** -/
theorem Tie.wordPassage_of_mem {n : ℕ} {dim : Fin n → ℕ} (P : ∀ a, RefPassage Λ (Fin (dim a)) ℂ)
    (P₀ : ∀ a, RefPassage Λ₀ (Fin (dim a)) ℂ) :
    ∀ w : List (Fin n), (∀ a ∈ w, Tie K (P a).c (P₀ a).c) →
      Tie K (Record.wordPassage P w).c (Record.wordPassage P₀ w).c
  | [], _ => Tie.trivial
  | a :: w, h => Tie.cable (h a List.mem_cons_self)
      (Tie.wordPassage_of_mem P P₀ w fun b hb => h b (List.mem_cons_of_mem a hb))

/-- **The passage of a word read in another ring is the passage of the word of the letters read there.** -/
theorem mapRing_wordPassage_c {𝕜 𝕜' : Type} [CommRing 𝕜] [CommRing 𝕜'] (f : 𝕜 →+* 𝕜') {n : ℕ} {dim : Fin n → ℕ}
    (P : ∀ a, RefPassage Λ (Fin (dim a)) 𝕜) :
    ∀ w : List (Fin n), ((wordPassage P w).mapRing f).c = (wordPassage (fun a => (P a).mapRing f) w).c
  | [] => by
      ext ⟨⟨⟩, v⟩ ⟨u, ⟨⟩⟩
      simp only [RefPassage.mapRing, wordPassage, RefPassage.trivial, Matrix.map_apply, Matrix.of_apply]
      split_ifs <;> simp
  | a :: w => by
      ext ⟨⟨ya, yw⟩, v⟩ ⟨u, ⟨za, zw⟩⟩
      have ih := mapRing_wordPassage_c f P w
      change (((P a).cable (wordPassage P w)).c.map f) ((ya, yw), v) (u, (za, zw)) =
        (((P a).mapRing f).cable (wordPassage (fun a => (P a).mapRing f) w)).c ((ya, yw), v) (u, (za, zw))
      rw [Matrix.map_apply, RefPassage.cable_c_apply, RefPassage.cable_c_apply, map_sum]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [map_mul, ← ih]
      rfl

variable {L : ExactFieldPresentation} {R : RecordDatum L} (laws : R.Laws) {K' : Matrix R.Reg Λ₀ ℂ}

/-- **Ties of the letters of a word, read in `ℂ`, give the tie of the passage of the word read in `ℂ`.** -/
theorem wordPassC_tie (P₀ : ∀ a, RefPassage Λ₀ (Fin (R.letterDim a)) ℂ) (u : List (Fin R.letters))
    (h : ∀ a ∈ u, Tie K' ((R.passage a).map L.complexEmbedding) (P₀ a).c) :
    Tie K' (R.wordPassC laws u).c (wordPassage P₀ u).c := by
  show Tie K' ((wordPassage (R.refPassage laws) u).mapRing L.complexEmbedding).c (wordPassage P₀ u).c
  rw [mapRing_wordPassage_c]
  exact Tie.wordPassage_of_mem _ P₀ u h

end Words

/-! ### The letters of charge `±1` of the record datum of the verification component -/

section Letters

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} (N : FrobNewCodes S) (O : OuterOpening S.outer) {Cd : N.family.Coords}
  {k' : ℕ} (R' : Cd.FrameResolution k')
  {rd}
  (X : ResolvedChargedData D period R'.toSlotFrame (R'.carrierLetters N.charged) N.letterSort rd)

/-- **The tie at a letter of charge `±1`** (Lemma 15.72(iii)): the passage of the record datum through the letter,
read in `ℂ`, is tied by the chain of the old reference to the compressed passage of the old frame through the old
charged carrier. -/
theorem base_letter_tie (a : Fin (Charged.dLetters period)) (ha : Charged.IsKept period (Charged.chargeOf period a)) :
    Tie (numChain S.outer N.G N.mixed Cd O R').K ((X.base.passage a).map X.L.complexEmbedding)
      (S.outer.compPass (chargedDCarrier period S.V S.W a) O.sort O.res.ι) := by
  have e : (X.base.passage a).map X.L.complexEmbedding =
      (frobRefPass R' (N.charged (Charged.chargeOf period a))).c := by
    ext ⟨y', v⟩ ⟨u, y⟩
    exact X.emb_passage_eq a y' v u y
  rw [e]
  exact frobRefPass_tie S.outer N.G N.mixed Cd O R' (chargedCarrier period S.V S.W (Charged.chargeOf period a))
    (N.charged (Charged.chargeOf period a)) (N.charged_pass_inl (Charged.chargeOf period a) ha)

variable (S) in
/-- **The passage of the numberings of the coarse classes through a charged letter**: the compressed passage of the
old frame through the old charged carrier. -/
def oldLetterPass (a : Fin (Charged.dLetters period)) : RefPassage (Fin O.k) (Fin q) ℂ where
  c := S.outer.compPass (chargedDCarrier period S.V S.W a) O.sort O.res.ι
  cinv := (S.outer.compPass (chargedDCarrier period S.V S.W a) O.sort O.res.ι)ᴴ
  c_cinv := (O.res.compPass_unitary' (P := chargedDCarrier period S.V S.W a)).2
  cinv_c := (O.res.compPass_unitary' (P := chargedDCarrier period S.V S.W a)).1

/-- **The passage through `𝒩` of a word of letters of charge `±1` is tied by `K` to the passage of the word through
the numberings of the coarse classes** (Lemma 15.72(iii)), in the datum read at the letters of charge `±1`. -/
theorem baseK_wordPassC_tie (u : List (Fin X.baseK.letters)) (hu : ∀ a ∈ u, Charged.IsKeptD period a) :
    Tie (numChain S.outer N.G N.mixed Cd O R').K (X.baseK.wordPassC X.baseK_laws u).c
      (wordPassage (oldLetterPass S O) u).c :=
  wordPassC_tie X.baseK_laws (oldLetterPass S O) u fun a ha => by
    rw [X.baseK_passage (hu a ha)]
    exact base_letter_tie N O R' X a (hu a ha)

/-- **The product of the reference of the datum read at the letters of charge `±1`, read in `ℂ`, is the product of
`𝒩`.** -/
theorem baseK_regC_mul : (X.baseK.regC X.baseK_laws).mul = Cd.compMul R'.ι := by
  ext i ⟨a, b⟩
  exact X.embK_mul_eq i a b

/-- The passage of a word through the numberings of the coarse classes, on the coordinates of the word of the datum
read at the letters of charge `±1`. -/
abbrev oldWordPass (u : List (Fin X.baseK.letters)) : RefPassage (Fin O.k) (WordIdx X.baseK.letterDim u) ℂ :=
  wordPassage (oldLetterPass S O) u

/-- The chain of the old reference, as a map into the reference of the datum read at the letters of charge `±1`. -/
abbrev baseKChain : Matrix X.baseK.Reg (Fin O.k) ℂ := (numChain S.outer N.G N.mixed Cd O R').K

/-- **The two actions on the sub-bimodule `1 ⊗ K` of the lift `X ⊗ ℛ`** (Lemma 15.72(iii)): for a word of letters of
charge `±1` and an element `z'` of the record reference reading as `coarseBridge z`, the left action of `z'` carried
past the lift, and its right action, are carried by `1 ⊗ K` to those of the numbering `ι^* z` on the lift over the
numberings of the coarse classes, through the passage of the word. -/
theorem baseK_print_tie (u : List (Fin X.baseK.letters)) (hu : ∀ a ∈ u, Charged.IsKeptD period a)
    {z : S.outer.Tup O.sort → ℂ} {z' : X.baseK.Reg → X.L.K}
    (hv : X.baseK.vecC z' = coarseBridge (numChain S.outer N.G N.mixed Cd O R') z) :
    printLeft X.baseK_laws u z' *
        ((1 : Matrix (WordIdx X.baseK.letterDim u) (WordIdx X.baseK.letterDim u) ℂ) ⊗ₖ
          baseKChain N O R' X) =
      ((1 : Matrix (WordIdx X.baseK.letterDim u) (WordIdx X.baseK.letterDim u) ℂ) ⊗ₖ
          baseKChain N O R' X) *
        ((oldWordPass N O R' X u).c *
          (mulLeft (S.outer.compMulOf O.sort O.res.ι) (O.res.ιᴴ *ᵥ z) ⊗ₖ
            (1 : Matrix (WordIdx X.baseK.letterDim u) (WordIdx X.baseK.letterDim u) ℂ)) *
          (oldWordPass N O R' X u).cinv) ∧
    printRight X.baseK_laws u z' *
        ((1 : Matrix (WordIdx X.baseK.letterDim u) (WordIdx X.baseK.letterDim u) ℂ) ⊗ₖ
          baseKChain N O R' X) =
      ((1 : Matrix (WordIdx X.baseK.letterDim u) (WordIdx X.baseK.letterDim u) ℂ) ⊗ₖ
          baseKChain N O R' X) *
        ((1 : Matrix (WordIdx X.baseK.letterDim u) (WordIdx X.baseK.letterDim u) ℂ) ⊗ₖ
          mulRight (S.outer.compMulOf O.sort O.res.ι) (O.res.ιᴴ *ᵥ z)) := by
  have hm := baseK_regC_mul N R' X
  have hL : X.baseK.leftMulC z' * baseKChain N O R' X =
      baseKChain N O R' X * mulLeft (S.outer.compMulOf O.sort O.res.ι) (O.res.ιᴴ *ᵥ z) := by
    rw [← leftMulR_regC_vecC X.baseK_laws, hv]
    exact leftMulR_bridge (numChain S.outer N.G N.mixed Cd O R') hm z
  have hR : rightMulR (X.baseK.regC X.baseK_laws) (X.baseK.vecC z') * baseKChain N O R' X =
      baseKChain N O R' X * mulRight (S.outer.compMulOf O.sort O.res.ι) (O.res.ιᴴ *ᵥ z) := by
    rw [hv]
    exact rightMulR_bridge (numChain S.outer N.G N.mixed Cd O R') hm z
  exact ⟨printLeft_tie X.baseK_laws (baseK_wordPassC_tie N O R' X u hu) hL, printRight_tie X.baseK_laws hR⟩

end Letters

end SymPlGH.Paper.Section15Steps
