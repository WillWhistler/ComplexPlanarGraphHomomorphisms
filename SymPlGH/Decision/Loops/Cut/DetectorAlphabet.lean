module

public import SymPlGH.Decision.Loops.Cut.GradingWraps
public import SymPlGH.Decision.Spaces.Pair.DetectorSetup
public import SymPlGH.Decision.Spaces.Pair.CentralColumn

/-!
# The chain lengths of the alphabet of the pair setup of the detector ranges (Section 44)

Section 44 (each alphabet letter, including the duals, has chain length at most `a = max(n + 2, 4)`, since
each detector or its dual is a summand of a pair of chains, the optional minus part is a range of their sum,
and the positive generator contains at most two such parts in any term), at a simple unit `o` of `T_c`, for
the pair setup of the detector ranges (`detectorPairSetup`):

* `OrthDecomp.rowIso`: an orthogonal sum embeds isometrically in the sum of its summands;
* `rangeToIncl`: a range embeds isometrically in the range of the identity of its object;
* `exists_cmpLetter_chain`, `exists_cmpPair_chain`: a compressed detector range lies isometrically in the restricted
  chain word `o P P o` of its chain (Section 44), and a product of two of them in `o P P P' P' o`;
* `exists_piece_chain`, `exists_pieceDual_chain`, `exists_neg_chain`: the summands of the symmetric letter `D`, their
  right duals (the summands of `D̄`, through `piecePair_dual`) and the negative parts lie isometrically in restricted
  chain words of length at most four;
* `alphabetCL_detector`: the two symmetric letters and the restricted remainders `L^ε ⊗ o P_S o` have chain length
  at most `|Γ| + 4` (`AlphabetCL`).
-/

@[expose] public section

noncomputable section

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Loops.Cut

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.CompactOpening SymPlGH.ComplexDagger SymPlGH.IdempotentCompletion
open SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Pair SymPlGH.Decision.Spaces.Words
open SymPlGH.Tensor.Symmetry SymPlGH.Decision.Compile.Bal

attribute [local instance] karoubiLinear
attribute [local instance] IdempotentCompletion.monoidal
attribute [local instance] CompactOpening.karoubi_monoidal_preadditive
attribute [local instance] CompactOpening.karoubi_monoidal_linear
attribute [local instance] Corner.monoidal

universe u v

/-! ### Orthogonal sums and ranges -/

section Generic

variable {K : Type u} [Category.{v} K] [MonoidalCategory K] [Preadditive K] [Linear ℂ K]
  [MonoidalPreadditive K] [MonoidalLinear ℂ K] {dK : MonoidalDagger K}

/-- **An orthogonal sum embeds isometrically in the sum of its summands**: the adjoints of the inclusions. -/
theorem OrthDecomp.rowIso {X : K} {n : ℕ} {A : Fin n → K} (O : OrthDecomp dK X n A) :
    RowIso dK X A (List.finRange n) := by
  refine ⟨(List.finRange n).map fun j => ⟨j, dK.adjoint (O.ι j)⟩, by rw [List.map_map]; exact List.map_id _, ?_⟩
  rw [gram_map']
  simp only [dK.adjoint_adjoint]
  rw [← Fin.sum_univ_def]
  exact O.total

/-- **A range embeds in the range of the identity of its object**, by its projection. -/
def rangeToIncl (Y : TargetRanges dK) : Y ⟶ incl dK Y.obj.X :=
  ObjectProperty.homMk ⟨Y.obj.p, by
    change Y.obj.p ≫ Y.obj.p ≫ 𝟙 _ = Y.obj.p
    rw [Category.comp_id, Y.obj.idem]⟩

/-- The map from a range to its inclusion is an isometry. -/
theorem rangeToIncl_isometry (Y : TargetRanges dK) :
    IsIsometry (DaggerKaroubi.monoidalDagger dK) (rangeToIncl Y) := by
  apply DaggerKaroubi.underlying_injective
  change Y.obj.p ≫ dK.adjoint Y.obj.p = Y.obj.p
  rw [show dK.adjoint Y.obj.p = Y.obj.p from Y.property, Y.obj.idem]

/-- The adjoint of a unitary is an isometry. -/
theorem isIsometry_adjoint_of_unitary {X Y : K} {f : X ⟶ Y} (hf : IsUnitary dK f) : IsIsometry dK (dK.adjoint f) := by
  unfold IsIsometry
  rw [dK.adjoint_adjoint]
  exact hf.2

/-- The monotonicity of the chain length of an alphabet. -/
theorem AlphabetCL.mono {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
    [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C} {Od : OddDetectorData d}
    {o : 𝟙_ (NaturalComponent Od.Xs Od.gens) ⟶ 𝟙_ (NaturalComponent Od.Xs Od.gens)}
    [Fact (UnitProj (tcDagger Od.Xs Od.gens) o)]
    {D : Bool → TargetRanges (Corner.dagger (d := tcDagger Od.Xs Od.gens) (o := o))} {κ : Type}
    {Rm : κ → TargetRanges (Corner.dagger (d := tcDagger Od.Xs Od.gens) (o := o))} {a a' : ℕ}
    (h : AlphabetCL Od o D Rm a) (ha : a ≤ a') : AlphabetCL Od o D Rm a' :=
  ⟨fun b => (h.1 b).imp fun _ hw => ⟨fun w hw' => (hw.1 w hw').trans ha, hw.2⟩,
    fun i => (h.2 i).imp fun _ hw => ⟨fun w hw' => (hw.1 w hw').trans ha, hw.2⟩⟩

end Generic

/-! ### The detector ranges in restricted chain words -/

section Detector

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C} (Od : OddDetectorData d)
  (o : 𝟙_ (NaturalComponent Od.Xs Od.gens) ⟶ 𝟙_ (NaturalComponent Od.Xs Od.gens))
  [Fact (UnitProj (tcDagger Od.Xs Od.gens) o)]

/-- **A compressed detector range lies isometrically in the restricted chain word `o P P o` of its chain** (Section 44:
the detector range of a chain lies isometrically in `P P`). -/
theorem exists_cmpLetter_chain (x : Od.Γ) :
    ∃ f : incl (Corner.dagger (d := tcDagger Od.Xs Od.gens) (o := o)) (cmp o (Od.R.letter x)) ⟶
        PairSetup.cword o (tcChain Od) [x, x],
      IsIsometry (DaggerKaroubi.monoidalDagger (Corner.dagger (d := tcDagger Od.Xs Od.gens) (o := o))) f := by
  have hj : IsIsometry (DaggerKaroubi.monoidalDagger (tcDagger Od.Xs Od.gens))
      (Od.ι x ≫ tcChain Od x ◁ (ρ_ (tcChain Od x)).inv) :=
    IsIsometry.comp (Od.iso x)
      (IsIsometry.whiskerLeft _ (IsIsometry.of_unitary (LetterPassages.isUnitary_rightUnitor_inv _)))
  exact ⟨fullMap rfl rfl (cmpMap o (Od.ι x ≫ tcChain Od x ◁ (ρ_ (tcChain Od x)).inv)),
    fullMap_isometry rfl rfl (cmpMap_isometry hj)⟩

/-- **A product of two compressed detector ranges lies isometrically in a restricted chain word of length four**:
the product of their embeddings, merged. -/
theorem exists_cmpPair_chain (x y : Od.Γ) :
    ∃ f : incl (Corner.dagger (d := tcDagger Od.Xs Od.gens) (o := o))
        (cmp o (Od.R.letter x) ⊗ cmp o (Od.R.letter y)) ⟶ PairSetup.cword o (tcChain Od) ([x, x] ++ [y, y]),
      IsIsometry (DaggerKaroubi.monoidalDagger (Corner.dagger (d := tcDagger Od.Xs Od.gens) (o := o))) f := by
  obtain ⟨fx, hx⟩ := exists_cmpLetter_chain Od o x
  obtain ⟨fy, hy⟩ := exists_cmpLetter_chain Od o y
  obtain ⟨m, hm⟩ := PairSetup.exists_mergeO (o := o) (tcChain Od) [x, x] [y, y]
  refine ⟨(DaggerKaroubi.monoidalDagger (Corner.dagger (d := tcDagger Od.Xs Od.gens) (o := o))).adjoint
      (inclTensor (dK := Corner.dagger (d := tcDagger Od.Xs Od.gens) (o := o)) (cmp o (Od.R.letter x))
        (cmp o (Od.R.letter y))) ≫ (fx ▷ _ ≫ _ ◁ fy) ≫ m, ?_⟩
  exact IsIsometry.comp (isIsometry_adjoint_of_unitary (inclTensor_unitary _ _))
    (IsIsometry.comp (IsIsometry.comp (IsIsometry.whiskerRight hx _) (IsIsometry.whiskerLeft _ hy)) hm)

variable (rows : ∀ X : C, d.toComplexDagger.RowState X) (fin : ∀ X Y : C, FiniteDimensional ℂ (X ⟶ Y))
  (Q : CentralDuals Od.R.tcRangeCentralLetters) (hs : SimpleUnit (tcDagger Od.Xs Od.gens) o)
  (sc : HasOrthSums (Corner.dagger (d := tcDagger Od.Xs Od.gens) (o := o)))

/-- The chain word of a summand of `D`: its detector ranges, each doubled. -/
def pieceWord : Od.Γ ⊕ (Od.Γ × Od.Γ) → List Od.Γ
  | .inl g => [g, g]
  | .inr (g, g') => [g, g] ++ [g', g']

/-- The chain word of the right dual of a summand of `D`: its conjugate detector ranges in the reversed order, each
doubled. -/
def pieceDualWord (conj : Od.Γ → Od.Γ) : Od.Γ ⊕ (Od.Γ × Od.Γ) → List Od.Γ
  | .inl g => [conj g, conj g]
  | .inr (g, g') => [conj g', conj g'] ++ [conj g, conj g]

/-- Every piece word has at most four tokens. -/
theorem length_pieceWord_le (k : Od.Γ ⊕ (Od.Γ × Od.Γ)) : (pieceWord Od k).length ≤ 4 := by
  rcases k with g | ⟨g, g'⟩ <;> simp [pieceWord]

/-- Every dual piece word has at most four tokens. -/
theorem length_pieceDualWord_le (conj : Od.Γ → Od.Γ) (k : Od.Γ ⊕ (Od.Γ × Od.Γ)) :
    (pieceDualWord Od conj k).length ≤ 4 := by
  rcases k with g | ⟨g, g'⟩ <;> simp [pieceDualWord]

/-- **A summand of `D` lies isometrically in a restricted chain word** (Section 44: the positive generator contains at
most two such parts in any term). -/
theorem exists_piece_chain (k : Od.Γ ⊕ (Od.Γ × Od.Γ)) :
    ∃ f : realizeObj (detectorPairSetup Od.R rows fin Q hs).Z ((detectorPairSetup Od.R rows fin Q hs).piece id k) ⟶
        PairSetup.cword o (tcChain Od) (pieceWord Od k),
      IsIsometry (DaggerKaroubi.monoidalDagger (Corner.dagger (d := tcDagger Od.Xs Od.gens) (o := o))) f := by
  rcases k with g | ⟨g, g'⟩
  · obtain ⟨f, hf⟩ := exists_cmpLetter_chain Od o g
    exact ⟨rangeToIncl _ ≫ f, IsIsometry.comp (rangeToIncl_isometry _) hf⟩
  · obtain ⟨f, hf⟩ := exists_cmpPair_chain Od o g g'
    exact ⟨rangeToIncl _ ≫ f, IsIsometry.comp (rangeToIncl_isometry _) hf⟩

/-- The object of the right dual of a positive part: the conjugate compressed detector range. -/
theorem pieceDual_obj_inl (g : Od.Γ) :
    (realizeObj (detectorPairSetup Od.R rows fin Q hs).Z
      ((detectorPairSetup Od.R rows fin Q hs).pieceDual id (.inl g))).obj.X = cmp o (Od.R.letter (Q.conj g)) := rfl

/-- The object of the right dual of a product of two negative parts: the conjugate compressed detector ranges in the
reversed order. -/
theorem pieceDual_obj_inr (g g' : Od.Γ) :
    (realizeObj (detectorPairSetup Od.R rows fin Q hs).Z
      ((detectorPairSetup Od.R rows fin Q hs).pieceDual id (.inr (g, g')))).obj.X =
        cmp o (Od.R.letter (Q.conj g')) ⊗ cmp o (Od.R.letter (Q.conj g)) := rfl

/-- The conjugate of a positive part lies isometrically in the restricted chain word of its conjugate detector
range. -/
theorem exists_pieceDual_chain_inl (g : Od.Γ) :
    ∃ f : realizeObj (detectorPairSetup Od.R rows fin Q hs).Z
        ((detectorPairSetup Od.R rows fin Q hs).piecePair id (.inl g)).dual ⟶
          PairSetup.cword o (tcChain Od) [Q.conj g, Q.conj g],
      IsIsometry (DaggerKaroubi.monoidalDagger (Corner.dagger (d := tcDagger Od.Xs Od.gens) (o := o))) f := by
  have e := congrArg (realizeObj (detectorPairSetup Od.R rows fin Q hs).Z)
    ((detectorPairSetup Od.R rows fin Q hs).piecePair_dual id (.inl g))
  obtain ⟨f, hf⟩ := exists_cmpLetter_chain Od o (Q.conj g)
  have hi := congrArg (incl (Corner.dagger (d := tcDagger Od.Xs Od.gens) (o := o)))
    (pieceDual_obj_inl Od o rows fin Q hs g)
  exact ⟨eqToHom e ≫ rangeToIncl _ ≫ eqToHom hi ≫ f,
    IsIsometry.comp (IsIsometry.of_unitary (isUnitary_eqToHom e)) (IsIsometry.comp (rangeToIncl_isometry _)
      (IsIsometry.comp (IsIsometry.of_unitary (isUnitary_eqToHom hi)) hf))⟩

/-- The conjugate of a product of two negative parts lies isometrically in a restricted chain word of length four. -/
theorem exists_pieceDual_chain_inr (g g' : Od.Γ) :
    ∃ f : realizeObj (detectorPairSetup Od.R rows fin Q hs).Z
        ((detectorPairSetup Od.R rows fin Q hs).piecePair id (.inr (g, g'))).dual ⟶
          PairSetup.cword o (tcChain Od) ([Q.conj g', Q.conj g'] ++ [Q.conj g, Q.conj g]),
      IsIsometry (DaggerKaroubi.monoidalDagger (Corner.dagger (d := tcDagger Od.Xs Od.gens) (o := o))) f := by
  have e := congrArg (realizeObj (detectorPairSetup Od.R rows fin Q hs).Z)
    ((detectorPairSetup Od.R rows fin Q hs).piecePair_dual id (.inr (g, g')))
  obtain ⟨f, hf⟩ := exists_cmpPair_chain Od o (Q.conj g') (Q.conj g)
  have hi := congrArg (incl (Corner.dagger (d := tcDagger Od.Xs Od.gens) (o := o)))
    (pieceDual_obj_inr Od o rows fin Q hs g g')
  exact ⟨eqToHom e ≫ rangeToIncl _ ≫ eqToHom hi ≫ f,
    IsIsometry.comp (IsIsometry.of_unitary (isUnitary_eqToHom e)) (IsIsometry.comp (rangeToIncl_isometry _)
      (IsIsometry.comp (IsIsometry.of_unitary (isUnitary_eqToHom hi)) hf))⟩

/-- **The conjugate of a summand of `D` lies isometrically in a restricted chain word** (Section 44: each detector or
its dual is a summand of a pair of chains): the conjugate of the summand is the range of the dual central word, of the
conjugate detector ranges (`piecePair_dual`). -/
theorem exists_pieceDual_chain (k : Od.Γ ⊕ (Od.Γ × Od.Γ)) :
    ∃ f : realizeObj (detectorPairSetup Od.R rows fin Q hs).Z
        ((detectorPairSetup Od.R rows fin Q hs).piecePair id k).dual ⟶
          PairSetup.cword o (tcChain Od) (pieceDualWord Od Q.conj k),
      IsIsometry (DaggerKaroubi.monoidalDagger (Corner.dagger (d := tcDagger Od.Xs Od.gens) (o := o))) f := by
  rcases k with g | ⟨g, g'⟩
  · exact exists_pieceDual_chain_inl Od o rows fin Q hs g
  · exact exists_pieceDual_chain_inr Od o rows fin Q hs g g'

/-- **A negative part of a detector range lies isometrically in the restricted chain word `o P P o`** (Section 44: the
optional minus part is a range of their sum). -/
theorem exists_neg_chain (g : Od.Γ) :
    ∃ f : realizeObj (detectorPairSetup Od.R rows fin Q hs).Z ((detectorPairSetup Od.R rows fin Q hs).negObj g) ⟶
        PairSetup.cword o (tcChain Od) [g, g],
      IsIsometry (DaggerKaroubi.monoidalDagger (Corner.dagger (d := tcDagger Od.Xs Od.gens) (o := o))) f := by
  obtain ⟨f, hf⟩ := exists_cmpLetter_chain Od o g
  exact ⟨rangeToIncl _ ≫ f, IsIsometry.comp (rangeToIncl_isometry _) hf⟩

/-- **The symmetric letters have chain length at most four**: the summands of `D`, and their right duals for `D̄`. -/
theorem exists_rowIso_letter (b : Bool) :
    ∃ ws : List (List Od.Γ), (∀ w ∈ ws, w.length ≤ 4) ∧
      RowIso (DaggerKaroubi.monoidalDagger (Corner.dagger (d := tcDagger Od.Xs Od.gens) (o := o)))
        ((detectorPairSetup Od.R rows fin Q hs).letter id sc b) (PairSetup.cword o (tcChain Od)) ws := by
  cases b
  · have hR := OrthDecomp.rowIso ((detectorPairSetup Od.R rows fin Q hs).letterBarDecomp id sc)
    choose f hf using fun k : Fin (Fintype.card (Od.Γ ⊕ (Od.Γ × Od.Γ))) =>
      exists_pieceDual_chain Od o rows fin Q hs ((PairSetup.pieceEquiv (Γ := Od.Γ)).symm k)
    refine ⟨(List.finRange _).map fun k => pieceDualWord Od Q.conj ((PairSetup.pieceEquiv (Γ := Od.Γ)).symm k), ?_,
      hR.map (fun k => pieceDualWord Od Q.conj ((PairSetup.pieceEquiv (Γ := Od.Γ)).symm k)) f fun k _ => hf k⟩
    intro w hw
    obtain ⟨k, -, rfl⟩ := List.mem_map.1 hw
    exact length_pieceDualWord_le Od Q.conj _
  · have hR := OrthDecomp.rowIso ((detectorPairSetup Od.R rows fin Q hs).letterDecomp id sc)
    choose f hf using fun k : Fin (Fintype.card (Od.Γ ⊕ (Od.Γ × Od.Γ))) =>
      exists_piece_chain Od o rows fin Q hs ((PairSetup.pieceEquiv (Γ := Od.Γ)).symm k)
    refine ⟨(List.finRange _).map fun k => pieceWord Od ((PairSetup.pieceEquiv (Γ := Od.Γ)).symm k), ?_,
      hR.map (fun k => pieceWord Od ((PairSetup.pieceEquiv (Γ := Od.Γ)).symm k)) f fun k _ => hf k⟩
    intro w hw
    obtain ⟨k, -, rfl⟩ := List.mem_map.1 hw
    exact length_pieceWord_le Od _

/-- **The restricted remainders `L^ε ⊗ o P_S o` have chain length at most `|Γ| + 2`** (Section 44): the negative parts
of `L` in restricted chain words of length two, merged with the restricted chain word of `S`. -/
theorem exists_rowIso_rem (x : Finset Od.Γ × Bool) :
    ∃ ws : List (List Od.Γ), (∀ w ∈ ws, w.length ≤ Fintype.card Od.Γ + 2) ∧
      RowIso (DaggerKaroubi.monoidalDagger (Corner.dagger (d := tcDagger Od.Xs Od.gens) (o := o)))
        ((detectorPairSetup Od.R rows fin Q hs).remObjO id sc (tcChain Od) x) (PairSetup.cword o (tcChain Od)) ws := by
  obtain ⟨S, ε⟩ := x
  have hS : (S.sort (· ≤ ·)).length ≤ Fintype.card Od.Γ := by
    rw [Finset.length_sort]; exact Finset.card_le_univ S
  cases ε
  · refine ⟨[S.sort (· ≤ ·)], fun w hw => by rw [List.mem_singleton.1 hw]; omega, ?_⟩
    refine ⟨[⟨S.sort (· ≤ ·), (λ_ _).hom⟩], rfl, ?_⟩
    rw [gram_cons, gram_nil, add_zero]
    exact (LetterPassages.isUnitary_leftUnitor_hom _).1
  · have hL := OrthDecomp.rowIso ((detectorPairSetup Od.R rows fin Q hs).Ldecomp id sc)
    choose f hf using fun k : Fin (Fintype.card Od.Γ) =>
      exists_neg_chain Od o rows fin Q hs ((PairSetup.letterEquiv (Γ := Od.Γ)).symm k)
    have h1 := (hL.map (fun k => [(PairSetup.letterEquiv (Γ := Od.Γ)).symm k,
      (PairSetup.letterEquiv (Γ := Od.Γ)).symm k]) f fun k _ => hf k).whiskerRight
        (PairSetup.cword o (tcChain Od) (S.sort (· ≤ ·)))
    choose m hm using fun w : List Od.Γ => PairSetup.exists_mergeO (o := o) (tcChain Od) w (S.sort (· ≤ ·))
    refine ⟨_, ?_, h1.map (fun w => w ++ S.sort (· ≤ ·)) m fun w _ => hm w⟩
    intro w hw
    obtain ⟨w', hw', rfl⟩ := List.mem_map.1 hw
    obtain ⟨k, -, rfl⟩ := List.mem_map.1 hw'
    simp only [List.length_append, List.length_cons, List.length_nil]
    omega

/-- **The alphabet of the pair setup of the detector ranges has chain length at most `|Γ| + 4`** (Section 44: each
alphabet letter, including the duals, has chain length at most `a = max(n + 2, 4)`): the two symmetric letters and
the restricted remainders. -/
theorem alphabetCL_detector :
    AlphabetCL Od o ((detectorPairSetup Od.R rows fin Q hs).letter id sc)
      ((detectorPairSetup Od.R rows fin Q hs).remObjO id sc (tcChain Od)) (Fintype.card Od.Γ + 4) := by
  refine ⟨fun b => ?_, fun x => ?_⟩
  · obtain ⟨ws, hw, h⟩ := exists_rowIso_letter Od o rows fin Q hs sc b
    exact ⟨ws, fun w hw' => (hw w hw').trans (by omega), h⟩
  · obtain ⟨ws, hw, h⟩ := exists_rowIso_rem Od o rows fin Q hs sc x
    exact ⟨ws, fun w hw' => (hw w hw').trans (by omega), h⟩

end Detector

end SymPlGH.Decision.Loops.Cut
