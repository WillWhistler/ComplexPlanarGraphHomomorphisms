module

public import SymPlGH.Evaluation.Ordinary.Record.PhysStateTables

/-!
# The chart ranges of the physical record tables

A field line is left untagged: the line permutation specifies the other incident label from either one, and its
homogeneous coordinate is unique at that pair of labels; the presented matrices of the roles
(Lemmas 17.19 and 17.27). The chart range of a word is the Kronecker product of the chart ranges of its letters
(`wordIsoRange_cons`): the identity on a sort letter, the projection `w w*` onto the state `w` of a field line. Every
product vector of class coordinates whose letter vectors are fixed by the chart ranges of their letters is fixed by
the chart range of its word (`wordIsoRange_wv`), so the chart range of the output word fixes every presented role
matrix (`wordIsoRange_presentedRole`).

On the physical record tables the class vectors and the line vectors are fixed by the chart ranges: on a sort letter
the chart range is the identity, and on a field line the class vectors and the line vector are the state of the line
(`physStateIota_fix`). So the chart range of the output word of every coupon fixes its matrix (`physMatC_range`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open SymPlGH.Evaluation.Parity SymPlGH.Evaluation.Structural SymPlGH.Decision.Spaces Word
open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Ordinary SymPlGH.Geometry LabelProp Strand CodeLegs
open PlanarCounting.Statement SymPlGH.GHStatement
open SymPlGH.Evaluation.Ordinary.Palette (PaletteData PLetter letterWordL rL wordPaletteIdx lineExtAlph RoleParity
  statePalette stateIota stateIota_iso linePass)
open SymPlGH.Evaluation.Symmetric (ofEquiv_mul_adj_self)
open Matrix
open scoped Matrix Kronecker

/-! ## The chart range of a word -/

section Ranges

variable {n : ℕ} {dW dS : Fin n → ℕ} (ι : ∀ x, Matrix (Fin (dW x)) (Fin (dS x)) ℂ)

/-- The range projection of the empty word is the identity. -/
theorem wordIsoRange_nil : wordIsoRange ι [] = 1 := by
  simp [wordIsoRange, wordIsoChart]

/-- **The chart range of a word is the Kronecker product of the chart ranges of its letters.** -/
theorem wordIsoRange_cons (x : Fin n) (w : List (Fin n)) :
    wordIsoRange ι (x :: w) = (ι x * (ι x)ᴴ) ⊗ₖ wordIsoRange ι w := by
  show (ι x ⊗ₖ wordIsoChart ι w) * (ι x ⊗ₖ wordIsoChart ι w)ᴴ = _
  rw [conjTranspose_kronecker, ← mul_kronecker_mul]
  rfl

end Ranges

/-- A matrix fixing the output vectors of a sum of rank-one maps fixes the sum. -/
theorem mul_ketBra_of_fix {α β I : Type} [Fintype α] [Fintype I] (Q : Matrix α α ℂ) (out : I → α → ℂ)
    (inn : I → β → ℂ) (h : ∀ i, Q *ᵥ out i = out i) : Q * ketBra out inn = ketBra out inn := by
  have e : Q * ketBra out inn = ketBra (fun i => Q *ᵥ out i) inn := by
    ext a b
    simp only [Matrix.mul_apply, ketBra, mulVec, dotProduct, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun c _ => ?_
    ring
  rw [e]
  simp only [h]

/-! ## Product vectors of class coordinates -/

section Coords

variable {N : ℕ} {W : Type} {L : ExactFieldPresentation} {T : TypedRecordTables L} {ρ : CompiledRoles T N W}
  {dim : Fin T.letters → ℕ} {nC : ℕ} (cc : ClassCoords ρ (𝕜 := ℂ) dim nC) {dS : Fin T.letters → ℕ}
  (ι : ∀ x, Matrix (Fin (dim x)) (Fin (dS x)) ℂ)
  (hs : ∀ a C, (ι (ρ.letter a) * (ι (ρ.letter a))ᴴ) *ᵥ cc.sort a C = cc.sort a C)
  (hl : ∀ ℓ, (ι (ρ.letter (CompiledLetter.ofLine ℓ)) * (ι (ρ.letter (CompiledLetter.ofLine ℓ)))ᴴ) *ᵥ cc.line ℓ =
    cc.line ℓ)

include hs hl in
/-- **The chart range of a letter fixes its letter vectors** when it fixes its class vectors and line vector. -/
theorem letterVec_fix (a : CompiledLetter N) (cs : List (Fin nC)) :
    (ι (ρ.letter a) * (ι (ρ.letter a))ᴴ) *ᵥ letterVec cc a cs = letterVec cc a cs := by
  cases a with
  | line r d => exact hl (r, d)
  | even =>
    cases cs with
    | nil => exact mulVec_zero _
    | cons C _ => exact hs .even C
  | odd o =>
    cases cs with
    | nil => exact mulVec_zero _
    | cons C _ => exact hs (.odd o) C

include hs hl in
/-- **The chart range of a word fixes its product vectors** when the chart ranges of the letters fix the class vectors
and the line vectors. -/
theorem wordIsoRange_wv : ∀ (w : List (CompiledLetter N)) (cs : List (Fin nC)),
    wordIsoRange ι (w.map ρ.letter) *ᵥ wv cc w cs = wv cc w cs
  | [], _ => by
    show wordIsoRange ι [] *ᵥ _ = _
    rw [wordIsoRange_nil, one_mulVec]
  | a :: w, cs => by
    show wordIsoRange ι (ρ.letter a :: w.map ρ.letter) *ᵥ wordVec cc (a :: w) (ρ.letter a :: w.map ρ.letter) cs =
      wordVec cc (a :: w) (ρ.letter a :: w.map ρ.letter) cs
    have hv : wordVec cc (a :: w) (ρ.letter a :: w.map ρ.letter) cs =
        fun p : Fin (dim (ρ.letter a)) × WordIdx dim (w.map ρ.letter) =>
          letterVec cc a cs p.1 * wordVec cc w (w.map ρ.letter) (restClasses a cs) p.2 := by
      funext ⟨i, j⟩
      exact wordVec_cons cc a w (w.map ρ.letter) cs i j
    have hk : ∀ {α β : Type} [Fintype α] [Fintype β] (A : Matrix α α ℂ) (B : Matrix β β ℂ) (u : α → ℂ) (v : β → ℂ),
        (A ⊗ₖ B) *ᵥ (fun p : α × β => u p.1 * v p.2) = fun p => (A *ᵥ u) p.1 * (B *ᵥ v) p.2 := by
      intro α β _ _ A B u v
      funext ⟨i₀, j₀⟩
      simp only [mulVec, dotProduct, kroneckerMap_apply, Fintype.sum_prod_type, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      ring
    rw [wordIsoRange_cons, hv, hk _ _ (letterVec cc a cs)
      (wordVec cc w (w.map ρ.letter) (restClasses a cs)), letterVec_fix cc ι hs hl a cs,
      wordIsoRange_wv w (restClasses a cs)]

include hs hl in
/-- The range projection fixes scalar multiples of class product vectors. -/
theorem wordIsoRange_smul_wv (w : List (CompiledLetter N)) (s : ℂ) (cs : List (Fin nC)) :
    wordIsoRange ι (w.map ρ.letter) *ᵥ (s • wv cc w cs) = s • wv cc w cs := by
  rw [mulVec_smul, wordIsoRange_wv cc ι hs hl w cs]

include hs hl in
/-- The range projection fixes sums of class product vectors. -/
theorem wordIsoRange_sum_wv (w : List (CompiledLetter N)) (g : Fin nC → List (Fin nC)) :
    wordIsoRange ι (w.map ρ.letter) *ᵥ (∑ C, wv cc w (g C)) = ∑ C, wv cc w (g C) := by
  rw [mulVec_sum]
  exact Finset.sum_congr rfl fun C _ => wordIsoRange_wv cc ι hs hl w (g C)

include hs hl in
/-- The range projection fixes combinations of class product vectors. -/
theorem wordIsoRange_sum_smul_wv (w : List (CompiledLetter N)) (f : Fin nC → ℂ) (g : Fin nC → List (Fin nC)) :
    wordIsoRange ι (w.map ρ.letter) *ᵥ (∑ C, f C • wv cc w (g C)) = ∑ C, f C • wv cc w (g C) := by
  rw [mulVec_sum]
  exact Finset.sum_congr rfl fun C _ => wordIsoRange_smul_wv cc ι hs hl w (f C) (g C)

/-- The range projection of the empty word fixes every vector. -/
theorem wordIsoRange_nil_mulVec (v : Unit → ℂ) : wordIsoRange ι [] *ᵥ v = v := by
  rw [wordIsoRange_nil, one_mulVec]

include hs hl in
/-- **The chart range of the output word fixes the presented matrix of every role.** -/
theorem wordIsoRange_presentedRole (U : Fin nC → Fin nC → ℂ) (wt : LineLetter N → Fin nC → ℂ) :
    ∀ k : CompiledRole N W, wordIsoRange ι ((k.output ρ.words).map ρ.letter) * presentedRole cc U wt k =
      presentedRole cc U wt k
  | .root => mul_ketBra_of_fix _ _ _ fun _ => wordIsoRange_sum_wv cc ι hs hl [.even] fun C => [C]
  | .copy => mul_ketBra_of_fix _ _ _ fun C => wordIsoRange_wv cc ι hs hl [.even, .even] [C, C]
  | .counit => mul_ketBra_of_fix _ _ _ fun _ => wordIsoRange_nil_mulVec ι _
  | .split o => mul_ketBra_of_fix _ _ _ fun C => wordIsoRange_wv cc ι hs hl [.odd o, .even] [C, C]
  | .cup o => mul_ketBra_of_fix _ _ _ fun C => wordIsoRange_wv cc ι hs hl [.odd o, .odd (!o)] [C, C]
  | .edge o => mul_ketBra_of_fix _ _ _ fun C =>
      wordIsoRange_sum_smul_wv cc ι hs hl [.odd o] (fun D => U D C) fun D => [D]
  | .cap _ => mul_ketBra_of_fix _ _ _ fun _ => wordIsoRange_nil_mulVec ι _
  | .evenField r => mul_ketBra_of_fix _ _ _ fun C => wordIsoRange_smul_wv cc ι hs hl [.even] (wt (r, false) C) [C]
  | .oddField r o => mul_ketBra_of_fix _ _ _ fun C => wordIsoRange_smul_wv cc ι hs hl [.odd o] (wt (r, !o) C) [C]
  | .oddLeaf _ _ => mul_ketBra_of_fix _ _ _ fun _ => wordIsoRange_nil_mulVec ι _
  | .exch ℓ o => mul_ketBra_of_fix _ _ _ fun C => wordIsoRange_wv cc ι hs hl [.odd o, .ofLine ℓ] [C]
  | .swap ℓ ℓ' => mul_ketBra_of_fix _ _ _ fun _ => wordIsoRange_wv cc ι hs hl [.ofLine ℓ', .ofLine ℓ] []
  | .block w => mul_ketBra_of_fix _ _ _ fun C => wordIsoRange_wv cc ι hs hl ((ρ.words w).map .ofLine ++ [.even]) [C]

end Coords

/-! ## The chart ranges of the letters of the state palette -/

section StateRange

variable {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {M : Matrix (Fin q) (Fin q) K}
  {L : SymPlGH.Assembly.OrdinaryLift fun x y => ι (M x y)} (P : PaletteData L)
  {W : Type} (words : W → List (LineLetter L.period))
  {n : ℕ} (σ : Fin n → PLetter L.period) (dW : Fin n → ℕ)
  (eL : ∀ x, Fin (dW x) ≃ Index (lineExtAlph P words).dim (letterWordL P (σ x)))

/-- **The chart range of a letter** is the range projection of the chart of its palette letter, read in the
coordinates of the letter. -/
theorem stateChart_range (x : Fin n) : stateChart P words σ dW eL x * (stateChart P words σ dW eL x)ᴴ =
    (stateIota P words (σ x) * (stateIota P words (σ x))ᴴ).submatrix (eL x) (eL x) := by
  rw [stateChart, conjTranspose_submatrix, submatrix_mul_equiv]

/-- **The chart of a sort letter is a permutation**: its range projection is the identity. -/
theorem stateIota_range_sort : ∀ b : CompiledLetter L.period, (∀ r d, b ≠ .line r d) →
    stateIota P words (some b) * (stateIota P words (some b))ᴴ = 1
  | .line r d, h => absurd rfl (h r d)
  | .even, _ => ofEquiv_mul_adj_self _
  | .odd _, _ => ofEquiv_mul_adj_self _

end StateRange

/-! ## The chart ranges of the physical record tables -/

section Phys

variable {q : ℕ} {P : Presentation q}
  (Lf : SymPlGH.Assembly.OrdinaryLift fun x y => P.field.complexEmbedding (Matrix.of P.interaction.table x y))
  (hdiag : ∀ a, Lf.core a a = 1) (scale : Lf.scale = 1)
  (frt : SymPlGH.FiniteType.OrdinaryFRT (Matrix.of P.interaction.table))
  {r₀ : ℕ} (hr₀ : Odd r₀) (hrh₀ : r₀ < Lf.period) (hW₀ : ∃ a, liftMoment Lf a r₀ ≠ 0)

attribute [local instance] physChargeComm physChargeFintype physChargeDecEq physBlockFintype

/-- The coordinates of a compiled letter in the tables, read on the realized word of its palette letter. -/
def physLetterIdxC (b : CompiledLetter Lf.period) :
    Fin (physDimC Lf hdiag scale frt hr₀ hrh₀ hW₀ b) ≃
      Index (lineExtAlph (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀)
        (physWords Lf hdiag scale frt hr₀ hrh₀ hW₀)).dim
        (letterWordL (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀) (some b)) :=
  wordPaletteIdx (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀) (physWords Lf hdiag scale frt hr₀ hrh₀ hW₀)
    (.letter (some b))

/-- **The chart range of a letter fixes its class vectors**: on a sort letter it is the identity, on a field line
the class vectors are the state of the line, fixed by the range projection of the state. -/
theorem physStateIota_fix (b : CompiledLetter Lf.period) (C : Fin Lf.order) :
    ((stateIota (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀) (physWords Lf hdiag scale frt hr₀ hrh₀ hW₀)
          (some b) *
        (stateIota (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀) (physWords Lf hdiag scale frt hr₀ hrh₀ hW₀)
          (some b))ᴴ).submatrix
        (physLetterIdxC Lf hdiag scale frt hr₀ hrh₀ hW₀ b) (physLetterIdxC Lf hdiag scale frt hr₀ hrh₀ hW₀ b)) *ᵥ
      physSv Lf hdiag scale frt hr₀ hrh₀ hW₀ b C =
      physSv Lf hdiag scale frt hr₀ hrh₀ hW₀ b C := by
  cases b with
  | line r d =>
    have hs : ∑ y, star ((linePass (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀) (r, d)).state y) *
        (linePass (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀) (r, d)).state y = 1 := by
      have h := congrFun (congrFun (Palette.palLineState_isometry (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀)
        (r, d)) ()) ()
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq] at h
      exact h
    funext i
    show ∑ j, (∑ _k : Fin 1,
        (linePass (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀) (r, d)).state
          (wordPaletteIdx (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀) (physWords Lf hdiag scale frt hr₀ hrh₀ hW₀)
            (.letter (some (.line r d))) i) *
        star ((linePass (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀) (r, d)).state
          (wordPaletteIdx (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀) (physWords Lf hdiag scale frt hr₀ hrh₀ hW₀)
            (.letter (some (.line r d))) j))) *
        (linePass (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀) (r, d)).state
          (wordPaletteIdx (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀) (physWords Lf hdiag scale frt hr₀ hrh₀ hW₀)
            (.letter (some (.line r d))) j) =
      (linePass (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀) (r, d)).state
        (wordPaletteIdx (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀) (physWords Lf hdiag scale frt hr₀ hrh₀ hW₀)
          (.letter (some (.line r d))) i)
    simp only [Fin.sum_univ_one, mul_assoc]
    rw [← Finset.mul_sum, Equiv.sum_comp (wordPaletteIdx (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀)
      (physWords Lf hdiag scale frt hr₀ hrh₀ hW₀) (.letter (some (.line r d))))
      (fun y => star ((linePass (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀) (r, d)).state y) *
        (linePass (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀) (r, d)).state y)]
    exact (congrArg (fun t => (linePass (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀) (r, d)).state
      (wordPaletteIdx (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀) (physWords Lf hdiag scale frt hr₀ hrh₀ hW₀)
        (.letter (some (.line r d))) i) * t) hs).trans (mul_one _)
  | even =>
    rw [stateIota_range_sort _ _ .even (fun _ _ h => by cases h), submatrix_one_equiv, one_mulVec]
  | odd o =>
    rw [stateIota_range_sort _ _ (.odd o) (fun _ _ h => by cases h), submatrix_one_equiv, one_mulVec]

/-- **The chart range of a letter of the tables fixes its class vectors.** -/
theorem physChart_fix (x : Fin (Fintype.card (CompiledLetter Lf.period))) (C : Fin Lf.order) :
    (stateChart (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀) (physWords Lf hdiag scale frt hr₀ hrh₀ hW₀)
          (physσ Lf) (presDim Lf.period (physDimC Lf hdiag scale frt hr₀ hrh₀ hW₀))
          (physLetterIdx Lf hdiag scale frt hr₀ hrh₀ hW₀) x *
        (stateChart (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀) (physWords Lf hdiag scale frt hr₀ hrh₀ hW₀)
          (physσ Lf) (presDim Lf.period (physDimC Lf hdiag scale frt hr₀ hrh₀ hW₀))
          (physLetterIdx Lf hdiag scale frt hr₀ hrh₀ hW₀) x)ᴴ) *ᵥ
      physSv Lf hdiag scale frt hr₀ hrh₀ hW₀ ((compiledLetterIdx Lf.period).symm x) C =
      physSv Lf hdiag scale frt hr₀ hrh₀ hW₀ ((compiledLetterIdx Lf.period).symm x) C := by
  rw [stateChart_range]
  exact physStateIota_fix Lf hdiag scale frt hr₀ hrh₀ hW₀ ((compiledLetterIdx Lf.period).symm x) C

/-- **The chart range of a letter of the tables fixes its line vector.** -/
theorem physChart_fix_line (x : Fin (Fintype.card (CompiledLetter Lf.period))) :
    (stateChart (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀) (physWords Lf hdiag scale frt hr₀ hrh₀ hW₀)
          (physσ Lf) (presDim Lf.period (physDimC Lf hdiag scale frt hr₀ hrh₀ hW₀))
          (physLetterIdx Lf hdiag scale frt hr₀ hrh₀ hW₀) x *
        (stateChart (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀) (physWords Lf hdiag scale frt hr₀ hrh₀ hW₀)
          (physσ Lf) (presDim Lf.period (physDimC Lf hdiag scale frt hr₀ hrh₀ hW₀))
          (physLetterIdx Lf hdiag scale frt hr₀ hrh₀ hW₀) x)ᴴ) *ᵥ
      physLv Lf hdiag scale frt hr₀ hrh₀ hW₀ ((compiledLetterIdx Lf.period).symm x) =
      physLv Lf hdiag scale frt hr₀ hrh₀ hW₀ ((compiledLetterIdx Lf.period).symm x) :=
  physChart_fix Lf hdiag scale frt hr₀ hrh₀ hW₀ x ⟨0, Lf.order_pos⟩

/-- **The chart range of the output word fixes every presented role matrix of the physical record tables.** -/
theorem physPres_range (k : CompiledRole Lf.period (PhysBlock Lf hdiag scale frt hr₀ hrh₀ hW₀)) :
    wordIsoRange (stateChart (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀)
        (physWords Lf hdiag scale frt hr₀ hrh₀ hW₀) (physσ Lf)
        (presDim Lf.period (physDimC Lf hdiag scale frt hr₀ hrh₀ hW₀))
        (physLetterIdx Lf hdiag scale frt hr₀ hrh₀ hW₀))
        ((k.output (physWords Lf hdiag scale frt hr₀ hrh₀ hW₀)).map (compiledLetterIdx Lf.period)) *
      physPres Lf hdiag scale frt hr₀ hrh₀ hW₀ k = physPres Lf hdiag scale frt hr₀ hrh₀ hW₀ k :=
  wordIsoRange_presentedRole
    (presCoords P.field (physDimC Lf hdiag scale frt hr₀ hrh₀ hW₀)
      (Subtype.val : PhysBlock Lf hdiag scale frt hr₀ hrh₀ hW₀ → List (LineLetter Lf.period))
      (fun _ => 0) (fun _ => 1) (fun _ _ => 1) (fun _ => Fin.sum_univ_one _)
      (physSv Lf hdiag scale frt hr₀ hrh₀ hW₀) (physLv Lf hdiag scale frt hr₀ hrh₀ hW₀))
    (stateChart (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀) (physWords Lf hdiag scale frt hr₀ hrh₀ hW₀)
      (physσ Lf) (presDim Lf.period (physDimC Lf hdiag scale frt hr₀ hrh₀ hW₀))
      (physLetterIdx Lf hdiag scale frt hr₀ hrh₀ hW₀))
    (fun a C => physChart_fix Lf hdiag scale frt hr₀ hrh₀ hW₀ (compiledLetterIdx Lf.period a) C)
    (fun ℓ => physChart_fix_line Lf hdiag scale frt hr₀ hrh₀ hW₀
      (compiledLetterIdx Lf.period (CompiledLetter.ofLine ℓ)))
    (physU Lf) (physWt Lf) k

end Phys

/-! ## The atoms of the physical record tables preserve the chart ranges -/

namespace Ribbon

section Tables

variable {q : ℕ} {P : Presentation q}
  {Lf : SymPlGH.Assembly.OrdinaryLift fun x y => P.field.complexEmbedding (Matrix.of P.interaction.table x y)}
  {hdiag : ∀ a, Lf.core a a = 1} {scale : Lf.scale = 1}
  {frt : SymPlGH.FiniteType.OrdinaryFRT (Matrix.of P.interaction.table)}
  {r₀ : ℕ} {hr₀ : Odd r₀} {hrh₀ : r₀ < Lf.period} {hW₀ : ∃ a, liftMoment Lf a r₀ ≠ 0}
  (T : PhysTagsC Lf hdiag scale frt hr₀ hrh₀ hW₀) {extra : Finset ℂ} (R : PhysRecordField P (physCover T extra))

attribute [local instance] physChargeComm physChargeFintype physChargeDecEq physBlockFintype

/-- **The chart range of the output word of a coupon fixes its matrix** (`physPres_range`). -/
theorem physMatC_range (c : Fin (physTables T R).signature.coupons) :
    wordIsoRange (physChart T R) ((physTables T R).signature.output c) * physMatC T R c = physMatC T R c := by
  rw [physMatC, physTables_mat_map T R c]
  exact physPres_range Lf hdiag scale frt hr₀ hrh₀ hW₀ (physRoleOf T R c)


end Tables

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
