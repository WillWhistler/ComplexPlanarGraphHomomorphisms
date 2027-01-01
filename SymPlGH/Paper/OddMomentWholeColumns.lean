module

public import SymPlGH.Paper.OddMomentSquaresRemainders

/-!
# The comparisons of Lemma 43.6 (c) over any signed alphabet

The remainders of Lemma 43.6 (b) over a signed alphabet `Sa` with letters `Ex` (`Ex true = D`):
the products `P_S` of subsets `S` of the generating wires in increasing order, each followed or
not by the odd buffer (`remSigned`). The comparison of two remainders is an isometric column into
at most `2^n` standard strings, `n` the number of generating wires, each with at most `n + 2`
letters `Ex` (`exists_blockColumn_signed`, `exists_decompositions_signed`).
-/

@[expose] public section

noncomputable section

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.Paper.OddMoment

open CategoryTheory MonoidalCategory
open SymPlGH.CompactOpening SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Words
open SymPlGH.Decision.Spaces.Pair SymPlGH.Decision.Spaces.Sharp SymPlGH.Tensor.Symmetry
open SymPlGH.Decision.Spaces.Fibres SymPlGH.Decision.Spaces.Pair.PairSetup

universe u v

variable {K : Type u} [Category.{v} K] [MonoidalCategory K] [Preadditive K] [Linear ℂ K]
  [MonoidalPreadditive K] [MonoidalLinear ℂ K]

/-- **The remainders of Lemma 43.6 (b)** over a signed alphabet: the product `P_S` of a subset of
the generating wires in increasing order, followed (`true`) or not (`false`) by the odd buffer. -/
def remSigned {dd : MonoidalDagger K} {Ι : Type} (Sa : SignedAlphabet dd Ι) {Γ : Type} [LinearOrder Γ]
    (P : Γ → K) (x : Finset Γ × Bool) : K :=
  listObj P (x.1.sort (· ≤ ·)) ⊗ Sa.bufPow x.2

/-- The reading of the word of `a` letters `Ex` is `D^a`. -/
theorem real_exWord_signed {dd : MonoidalDagger K} {Ι : Type} (Sa : SignedAlphabet dd Ι) (Ex : Bool → K)
    (hD : Ex true = Sa.D) : ∀ a : ℕ, real Ex (exWord a) = Sa.Dpow a
  | 0 => rfl
  | a + 1 => by
    change Ex true ⊗ real Ex (exWord a) = Sa.D ⊗ Sa.Dpow a
    rw [hD, real_exWord_signed Sa Ex hD a]

/-- **The comparison of two remainders** `P_S L^ε` and `P_T L^ε'` as an isometric column into
standard strings: at most `2^n` of them, `n` the number of generating wires, each with at most
`n + 2` letters `Ex`. -/
theorem exists_blockColumn_signed (dd : MonoidalDagger K) {Ι : Type} (Sa : SignedAlphabet dd Ι)
    (Ex : Bool → K) (hD : Ex true = Sa.D) (ZE : CentralLetters Ex dd) {Γ : Type} [Fintype Γ]
    [LinearOrder Γ] (P : Γ → K) (e : Γ → Ι) (hPD : PairData dd P (fun p => Sa.z (e p)))
    (i : Option (Finset Γ × Bool)) (l : Finset Γ × Bool) :
    ∃ c : List (Σ q : Option (Finset Γ × Bool) × Word Bool,
      rem (remSigned Sa P) i ⊗ remSigned Sa P l ⟶ rem (remSigned Sa P) q.1 ⊗ real Ex q.2),
      IsoColumn dd c ∧ (∀ x ∈ c, wlen x.1.2 ≤ Fintype.card Γ + 2) ∧ c.length ≤ 2 ^ Fintype.card Γ := by
  rcases i with _ | ⟨S, ε⟩
  · refine ⟨[⟨(some l, .empty), (λ_ _).hom ≫ (ρ_ _).inv⟩], IsoColumn.single _ _ (IsIsometry.comp
      (LetterPassages.isUnitary_leftUnitor_hom _).1 (LetterPassages.isUnitary_rightUnitor_inv _).1), ?_, ?_⟩
    · intro x hx
      simp only [List.mem_singleton] at hx
      subst hx
      simp [wlen]
    · simp only [List.length_singleton]
      exact Nat.one_le_two_pow
  obtain ⟨T, ε'⟩ := l
  let PP := fun w : List Γ => listObj P w
  have hTs : (T.sort (· ≤ ·)).Pairwise (· < ·) := (Finset.sortedLT_sort T).pairwise
  obtain ⟨j, hj⟩ := exists_joinZ (Zc := P) (d := dd) (S.sort (· ≤ ·)) (T.sort (· ≤ ·)) (𝟙_ K)
  obtain ⟨zs, T', f, hf, hT', hzs⟩ := exists_reductionAppend hPD (S.sort (· ≤ ·))
    (T.sort (· ≤ ·)) hTs
  have hsort : T' = T'.toFinset.sort (· ≤ ·) :=
    ((List.toFinset_sort (· ≤ ·) (hT'.imp ne_of_lt)).2 (hT'.imp le_of_lt)).symm
  have hzw : listObj (fun p => Sa.z (e p)) zs = listObj Sa.z (zs.map e) :=
    (listObj_map Sa.z e zs).symm
  let M := Sa.bufPow ε ⊗ Sa.bufPow ε'
  let g0 : rem (remSigned Sa P) (some (S, ε)) ⊗ remSigned Sa P (T, ε') ⟶
      listObj Sa.z (zs.map e) ⊗ (PP T' ⊗ M) :=
    (α_ _ _ _).hom ≫ PP (S.sort (· ≤ ·)) ◁ ((α_ _ _ _).inv ≫ Sa.passBuf ε (PP (T.sort (· ≤ ·))) ▷ _ ≫
      (α_ _ _ _).hom) ≫ (α_ _ _ _).inv ≫
      (PP (S.sort (· ≤ ·)) ◁ (ρ_ _).inv ≫ j ≫ (ρ_ _).hom) ▷ M ≫ f ▷ M ≫ (α_ _ _ _).hom ≫ eqToHom hzw ▷ _
  have hg0 : IsIsometry dd g0 :=
    IsIsometry.comp (LetterPassages.isUnitary_assoc_hom _ _ _).1 (IsIsometry.comp
      (IsIsometry.whiskerLeft _ (IsIsometry.comp (LetterPassages.isUnitary_assoc_inv _ _ _).1
        (IsIsometry.comp (IsIsometry.whiskerRight (Sa.passBuf_isIsometry ε _) _)
          (LetterPassages.isUnitary_assoc_hom _ _ _).1)))
      (IsIsometry.comp (LetterPassages.isUnitary_assoc_inv _ _ _).1
        (IsIsometry.comp (IsIsometry.whiskerRight (IsIsometry.comp
          (IsIsometry.whiskerLeft _ (LetterPassages.isUnitary_rightUnitor_inv _).1)
          (IsIsometry.comp hj (LetterPassages.isUnitary_rightUnitor_hom _).1)) _)
          (IsIsometry.comp (IsIsometry.whiskerRight hf _) (IsIsometry.comp
            (LetterPassages.isUnitary_assoc_hom _ _ _).1
            (IsIsometry.whiskerRight (isIsometry_eqToHom _) _))))))
  let c1 := tensorColumn (Sa.centralColumnS (zs.map e)) (T' := fun _ : Unit => PP T' ⊗ M) [⟨(), 𝟙 _⟩]
  let q : (ℕ × Bool) × Unit → Option (Finset Γ × Bool) × Word Bool := fun t =>
    (some (T'.toFinset, SignedAlphabet.ebuf t.1.2 ε ε'),
      .tensor (exWord (SignedAlphabet.nbuf t.1.2 ε ε')) (exWord t.1.1))
  let rest : ∀ t : (ℕ × Bool) × Unit, (Sa.Dpow t.1.1 ⊗ Sa.bufPow t.1.2) ⊗ (PP T' ⊗ M) ⟶
      rem (remSigned Sa P) (q t).1 ⊗ real Ex (q t).2 := fun t =>
    (α_ _ _ _).hom ≫ Sa.Dpow t.1.1 ◁ ((α_ _ _ _).inv ≫ Sa.passBuf t.1.2 (PP T') ▷ M ≫ (α_ _ _ _).hom) ≫
      Sa.Dpow t.1.1 ◁ PP T' ◁ (Sa.tripleBuf t.1.2 ε ε' ≫
        eqToHom (real_exWord_signed Sa Ex hD _).symm ▷ _ ≫
        ZE.crossing (exWord (SignedAlphabet.nbuf t.1.2 ε ε')) _) ≫
      Sa.Dpow t.1.1 ◁ (α_ _ _ _).inv ≫
      eqToHom (real_exWord_signed Sa Ex hD _).symm ▷ _ ≫
      ZE.crossing (exWord t.1.1) _ ≫ (α_ _ _ _).hom ≫
      (eqToHom (congrArg PP hsort) ▷ _) ▷ _
  have hrest : ∀ t, IsIsometry dd (rest t) := fun t =>
    IsIsometry.comp (LetterPassages.isUnitary_assoc_hom _ _ _).1 (IsIsometry.comp
      (IsIsometry.whiskerLeft _ (IsIsometry.comp (LetterPassages.isUnitary_assoc_inv _ _ _).1
        (IsIsometry.comp (IsIsometry.whiskerRight (Sa.passBuf_isIsometry _ _) _)
          (LetterPassages.isUnitary_assoc_hom _ _ _).1)))
      (IsIsometry.comp (IsIsometry.whiskerLeft _ (IsIsometry.whiskerLeft _ (IsIsometry.comp
          (Sa.tripleBuf_isIsometry _ _ _) (IsIsometry.comp (IsIsometry.whiskerRight (isIsometry_eqToHom _) _)
            (crossing_comp_adjoint ZE _ _)))))
        (IsIsometry.comp (IsIsometry.whiskerLeft _ (LetterPassages.isUnitary_assoc_inv _ _ _).1)
          (IsIsometry.comp (IsIsometry.whiskerRight (isIsometry_eqToHom _) _)
            (IsIsometry.comp (crossing_comp_adjoint ZE _ _)
              (IsIsometry.comp (LetterPassages.isUnitary_assoc_hom _ _ _).1
                (IsIsometry.whiskerRight (IsIsometry.whiskerRight (isIsometry_eqToHom _) _) _)))))))
  refine ⟨bindColumn (bindColumn (T := fun _ : Unit => listObj Sa.z (zs.map e) ⊗ (PP T' ⊗ M))
      [⟨(), g0⟩] fun _ => c1) fun t => [⟨q t, rest t⟩], ?_, ?_, ?_⟩
  · exact IsoColumn.bind (d := dd) (IsoColumn.bind (d := dd) (IsoColumn.single (d := dd) () g0 (by exact hg0))
      fun _ => IsoColumn.tensor (d := dd) (Sa.isoColumn_centralColumnS _) (isoColumn_id (e := dd) _)) fun t =>
        IsoColumn.single (d := dd) (T := fun q : Option (Finset Γ × Bool) × Word Bool =>
          rem (remSigned Sa P) q.1 ⊗ real Ex q.2) (q t) (rest t) (hrest t)
  · intro x hx
    obtain ⟨y, hy, z, hz, hx1⟩ := fst_mem_bindColumn hx
    simp only [List.mem_singleton] at hz
    subst hz
    obtain ⟨_, _, w, hw, hy1⟩ := fst_mem_bindColumn hy
    obtain ⟨a, ha, _, _, hw1⟩ := fst_mem_tensorColumn hw
    have hc := Sa.centralColumnS_count (zs.map e) a ha
    have hn := SignedAlphabet.nbuf_le_one y.1.1.2 ε ε'
    have hS : (S.sort (· ≤ ·)).length ≤ Fintype.card Γ := by
      rw [Finset.length_sort]; exact Finset.card_le_univ S
    have ha1 : y.1.1.1 = a.1.1 := by rw [hy1, hw1]
    rw [hx1]
    simp only [q, wlen, wlen_exWord, List.length_map] at hc ⊢
    split_ifs at hc <;> omega
  · have hl : (Sa.centralColumnS (zs.map e)).length ≤ 2 ^ Fintype.card Γ := by
      rw [Sa.centralColumnS_length, List.length_map]
      have hS : (S.sort (· ≤ ·)).length ≤ Fintype.card Γ := by
        rw [Finset.length_sort]; exact Finset.card_le_univ S
      exact Nat.pow_le_pow_right (by omega) (hzs.trans hS)
    refine (length_bindColumn_le _ _ (B := 1) fun _ => by simp).trans ?_
    refine (Nat.mul_le_mul_right _ (length_bindColumn_le _ _ (B := c1.length) fun _ => le_rfl)).trans ?_
    simp only [c1, length_tensorColumn, List.length_singleton, one_mul, mul_one]
    exact hl

/-- **The comparisons of Lemma 43.6 (c)** over any signed alphabet: isometric decompositions of the
products of two remainders into at most `2^n` standard strings, `n` the number of generating
wires, each with at most `n + 2` letters `Ex`. -/
theorem exists_decompositions_signed (dd : MonoidalDagger K) {Ι : Type} (Sa : SignedAlphabet dd Ι)
    (Ex : Bool → K) (hD : Ex true = Sa.D) (ZE : CentralLetters Ex dd) {Γ : Type} [Fintype Γ]
    [LinearOrder Γ] (P : Γ → K) (e : Γ → Ι) (hPD : PairData dd P (fun p => Sa.z (e p))) :
    ∃ E : Decompositions (Finset Γ × Bool) Bool
        (fun x => listObj P (x.1.sort (· ≤ ·)) ⊗ Sa.bufPow x.2) Ex,
      E.Isometric dd ∧ (∀ i l, ∀ x ∈ E.blocks i l, wlen x.2.1 ≤ Fintype.card Γ + 2) ∧
        ∀ i l, (E.blocks i l).length ≤ 2 ^ Fintype.card Γ := by
  choose c hc hl hn using exists_blockColumn_signed dd Sa Ex hD ZE P e hPD
  refine ⟨⟨fun i l => (c i l).map fun x => ⟨x.1.1, x.1.2, x.2⟩⟩, fun i l => ?_, fun i l x hx => ?_,
    fun i l => (List.length_map _).trans_le (hn i l)⟩
  · unfold IsIsometryList
    rw [List.map_map]
    exact hc i l
  · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
    exact hl i l y hy

end SymPlGH.Paper.OddMoment
