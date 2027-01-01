module

public import SymPlGH.Paper.OddMomentSquaresAlphabet
public import SymPlGH.Paper.Section44ReductionAppend
public import SymPlGH.Decision.Spaces.Pair.Duals

/-!
# The remainders and the comparisons of Lemma 43.6 (b), (c)

The remainders of Lemma 43.6 (b) are the products `P_S` of subsets `S` of the generating wires in increasing order,
each followed or not by the odd wire `Y⁻` (`remObjSq`); with the unit they have the nested duals (`remPairSq`), and the
words of `Ex` and its dual have theirs (`pairDEx`).

The comparison of two remainders `P_S (Y⁻)^ε` and `P_T (Y⁻)^ε'` (`exists_blockColumnSq`): the wire `(Y⁻)^ε` passes
`P_T` by its half-braiding; `P_S P_T` reduces to a word of at most `|S|` wires `Z` followed by an increasing word
`P_{T'}` (`Words.exists_reductionAppend`); the word of wires `Z` has an isometric column of `2^m` terms into
`Ex^a ⊗ (Y⁻)^δ`, `a + δ ≤ m` (`SignedAlphabet.centralColumnS`); `(Y⁻)^δ` passes `P_{T'}`; the three odd buffers
`(Y⁻)^δ (Y⁻)^ε (Y⁻)^ε'` give at most one `Ex` and at most one `Y⁻` by the one isometry `J : Y⁻ Y⁻ ⟶ Ex`
(`tripleBuf`); and the wires `Ex` move to the right by their half-braidings. So the comparison is an isometry into at
most `2^n` standard strings, `n` the number of generating wires, each with at most `n + 2` wires `Ex`
(`exists_decompositionsSq`).
-/

@[expose] public section

noncomputable section

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Tensor.Symmetry.SignedAlphabet

open CategoryTheory MonoidalCategory
open SymPlGH.CompactOpening SymPlGH.Decision.Spaces.Words SymPlGH.Decision.Spaces.Pair

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}
variable {Ι : Type} (S : SignedAlphabet d Ι)

/-- The odd buffer `L^δ` passes an object. -/
def passBuf : (δ : Bool) → (X : C) → S.bufPow δ ⊗ X ⟶ X ⊗ S.bufPow δ
  | false, X => (λ_ X).hom ≫ (ρ_ X).inv
  | true, X => S.pass X

theorem passBuf_isIsometry : ∀ (δ : Bool) (X : C), IsIsometry d (S.passBuf δ X)
  | false, X => IsIsometry.comp (LetterPassages.isUnitary_leftUnitor_hom _).1
      (LetterPassages.isUnitary_rightUnitor_inv _).1
  | true, X => S.pass_iso X

/-- The number of letters `D` left by three odd buffers. -/
def nbuf : Bool → Bool → Bool → ℕ
  | true, true, _ => 1
  | true, false, true => 1
  | false, true, true => 1
  | _, _, _ => 0

/-- The odd buffer left by three odd buffers. -/
def ebuf : Bool → Bool → Bool → Bool
  | true, true, true => true
  | true, false, false => true
  | false, true, false => true
  | false, false, true => true
  | _, _, _ => false

theorem nbuf_le_one (a b c : Bool) : nbuf a b c ≤ 1 := by
  cases a <;> cases b <;> cases c <;> simp [nbuf]

/-- **Three odd buffers**: two of them pair into one letter `D` by `J`. -/
def tripleBuf : (a b c : Bool) →
    S.bufPow a ⊗ (S.bufPow b ⊗ S.bufPow c) ⟶ S.Dpow (nbuf a b c) ⊗ S.bufPow (ebuf a b c)
  | false, false, false => (λ_ _).hom
  | false, false, true => (λ_ _).hom
  | false, true, false => (λ_ _).hom ≫ (ρ_ _).hom ≫ (λ_ _).inv
  | true, false, false => _ ◁ (λ_ _).hom ≫ (ρ_ _).hom ≫ (λ_ _).inv
  | true, true, false => _ ◁ (ρ_ _).hom ≫ S.pairJS ≫ (ρ_ _).inv ≫ (ρ_ _).inv
  | true, false, true => _ ◁ (λ_ _).hom ≫ S.pairJS ≫ (ρ_ _).inv ≫ (ρ_ _).inv
  | false, true, true => (λ_ _).hom ≫ S.pairJS ≫ (ρ_ _).inv ≫ (ρ_ _).inv
  | true, true, true => (α_ _ _ _).inv ≫ S.pairJS ▷ _ ≫ (ρ_ _).inv ▷ _

theorem tripleBuf_isIsometry : ∀ a b c : Bool, IsIsometry d (S.tripleBuf a b c)
  | false, false, false => (LetterPassages.isUnitary_leftUnitor_hom _).1
  | false, false, true => (LetterPassages.isUnitary_leftUnitor_hom _).1
  | false, true, false => IsIsometry.comp (LetterPassages.isUnitary_leftUnitor_hom _).1
      (IsIsometry.comp (LetterPassages.isUnitary_rightUnitor_hom _).1 (LetterPassages.isUnitary_leftUnitor_inv _).1)
  | true, false, false => IsIsometry.comp
      (IsIsometry.whiskerLeft _ (LetterPassages.isUnitary_leftUnitor_hom _).1)
      (IsIsometry.comp (LetterPassages.isUnitary_rightUnitor_hom _).1 (LetterPassages.isUnitary_leftUnitor_inv _).1)
  | true, true, false => IsIsometry.comp
      (IsIsometry.whiskerLeft _ (LetterPassages.isUnitary_rightUnitor_hom _).1)
      (IsIsometry.comp S.pairJS_isIsometry (IsIsometry.comp (LetterPassages.isUnitary_rightUnitor_inv _).1
        (LetterPassages.isUnitary_rightUnitor_inv _).1))
  | true, false, true => IsIsometry.comp
      (IsIsometry.whiskerLeft _ (LetterPassages.isUnitary_leftUnitor_hom _).1)
      (IsIsometry.comp S.pairJS_isIsometry (IsIsometry.comp (LetterPassages.isUnitary_rightUnitor_inv _).1
        (LetterPassages.isUnitary_rightUnitor_inv _).1))
  | false, true, true => IsIsometry.comp (LetterPassages.isUnitary_leftUnitor_hom _).1
      (IsIsometry.comp S.pairJS_isIsometry (IsIsometry.comp (LetterPassages.isUnitary_rightUnitor_inv _).1
        (LetterPassages.isUnitary_rightUnitor_inv _).1))
  | true, true, true => IsIsometry.comp (LetterPassages.isUnitary_assoc_inv _ _ _).1
      (IsIsometry.comp (IsIsometry.whiskerRight S.pairJS_isIsometry _)
        (IsIsometry.whiskerRight (LetterPassages.isUnitary_rightUnitor_inv _).1 _))

end SymPlGH.Tensor.Symmetry.SignedAlphabet

namespace SymPlGH.Decision.Spaces.Pair

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.CompactOpening SymPlGH.ComplexDagger SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Words
open SymPlGH.Decision.Spaces.Sharp SymPlGH.Tensor.Symmetry SymPlGH.Decision.Spaces.Fibres

universe u v

attribute [local instance] karoubiLinear
attribute [local instance] IdempotentCompletion.monoidal
attribute [local instance] CompactOpening.karoubi_monoidal_preadditive
attribute [local instance] CompactOpening.karoubi_monoidal_linear
attribute [local instance] IdempotentCompletion.symmetric

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]
variable {Λ : Type} {Zl : Λ → C} {d : MonoidalDagger C}

local notation "dK" => DaggerKaroubi.monoidalDagger d

namespace PairSetup

variable (U : PairSetup d Zl) {Ι : Type} [Fintype Ι] (lt : Ι → Λ) (sums : HasOrthSums d)
  {Γ : Type} [Fintype Γ] [LinearOrder Γ] (Pc : Γ → C)

/-- **The remainders of Lemma 43.6 (b)**: the product `P_S` of a subset of the generating wires in increasing
order, followed (`true`) or not (`false`) by the odd wire `Y⁻`. -/
def remObjSq (x : Finset Γ × Bool) : TargetRanges d :=
  listObj (fun p => incl d (Pc p)) (x.1.sort (· ≤ ·)) ⊗ (U.signedEx lt sums).bufPow x.2

theorem remObjSq_eq (x : Finset Γ × Bool) :
    U.remObjSq lt sums Pc x = listObj (fun p => incl d (Pc p)) (x.1.sort (· ≤ ·)) ⊗ (U.signedEx lt sums).bufPow x.2 :=
  rfl

theorem bufPow_false : (U.signedEx lt sums).bufPow false = 𝟙_ (TargetRanges d) := rfl

theorem bufPow_true : (U.signedEx lt sums).bufPow true = U.Lobj lt sums := rfl

/-- The conjugate pairs of the odd buffer. -/
def bufPair : ∀ b, ConjugatePair dK ((U.signedEx lt sums).bufPow b)
  | false => unitPair
  | true => U.Lpair lt sums true

variable (selfDual : ∀ p, ExactPairing (Pc p) (Pc p))

/-- **The conjugate pairs of the remainders**, the nested ones. -/
def remPairSq : ∀ i : Option (Finset Γ × Bool), ConjugatePair dK (rem (U.remObjSq lt sums Pc) i)
  | none => unitPair
  | some x => (listPair Pc selfDual (x.1.sort (· ≤ ·))).tensorPair (U.bufPair lt sums x.2)

/-- The duals of the remainders. -/
def dualRemSq (i : Option (Finset Γ × Bool)) : TargetRanges d := (U.remPairSq lt sums Pc selfDual i).dual

/-- **The exact pairings of the remainders with their duals.** -/
@[instance_reducible]
def pairRemSq (i : Option (Finset Γ × Bool)) :
    ExactPairing (U.dualRemSq lt sums Pc selfDual i) (rem (U.remObjSq lt sums Pc) i) :=
  (U.remPairSq lt sums Pc selfDual i).dualPair.exactPairing

/-- **The exact pairings of the words in `Ex` and its dual** with their duals, nested from the letters. -/
@[instance_reducible]
def pairDEx : (V : Word Bool) →
    ExactPairing (real (U.letterEx lt sums) (dualD V)) (real (U.letterEx lt sums) V)
  | .empty => exactPairingUnit
  | .letter true => (U.letterExPair lt sums).dualPair.exactPairing
  | .letter false => (U.letterExPair lt sums).exactPairing
  | .tensor X Y =>
    letI := pairDEx X
    letI := pairDEx Y
    ExactPairing.tensor (X₁ := real (U.letterEx lt sums) (dualD Y))
      (X₂ := real (U.letterEx lt sums) (dualD X)) (Y₁ := real (U.letterEx lt sums) Y)
      (Y₂ := real (U.letterEx lt sums) X)

end PairSetup

theorem listObj_map {K : Type u} [Category.{v} K] [MonoidalCategory K] {α β : Type} (F : β → K) (e : α → β) :
    ∀ w : List α, listObj F (w.map e) = listObj (fun a => F (e a)) w
  | [] => rfl
  | a :: w => by
    change F (e a) ⊗ listObj F (w.map e) = F (e a) ⊗ listObj (fun a => F (e a)) w
    rw [listObj_map F e w]

namespace PairSetup

variable (U : PairSetup d Zl) {Ι : Type} [Fintype Ι] (lt : Ι → Λ) (sums : HasOrthSums d)
  {Γ : Type} [Fintype Γ] [LinearOrder Γ] (Pc : Γ → C) (e : Γ → Ι)

/-- **The comparison of two remainders** `P_S (Y⁻)^ε` and `P_T (Y⁻)^ε'` as an isometric column into standard
strings: at most `2^n` of them, `n` the number of generating wires, each with at most `n + 2` wires `Ex`. -/
theorem exists_blockColumnSq (hPD : PairData d Pc (fun p => Zl (lt (e p))))
    (i : Option (Finset Γ × Bool)) (l : Finset Γ × Bool) :
    ∃ c : List (Σ q : Option (Finset Γ × Bool) × Word Bool,
      rem (U.remObjSq lt sums Pc) i ⊗ U.remObjSq lt sums Pc l ⟶
        rem (U.remObjSq lt sums Pc) q.1 ⊗ real (U.letterEx lt sums) q.2),
      IsoColumn dK c ∧ (∀ x ∈ c, wlen x.1.2 ≤ Fintype.card Γ + 2) ∧ c.length ≤ 2 ^ Fintype.card Γ := by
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
  let Sa := U.signedEx lt sums
  let P := fun w : List Γ => listObj (fun p => incl d (Pc p)) w
  have hTs : (T.sort (· ≤ ·)).Pairwise (· < ·) := (Finset.sortedLT_sort T).pairwise
  obtain ⟨j, hj⟩ := exists_joinZ (Zc := fun p => incl d (Pc p)) (d := dK) (S.sort (· ≤ ·)) (T.sort (· ≤ ·))
    (𝟙_ (TargetRanges d))
  obtain ⟨zs, T', f, hf, hT', hzs⟩ := exists_reductionAppend (lift_pair_data hPD) (S.sort (· ≤ ·))
    (T.sort (· ≤ ·)) hTs
  have hsort : T' = T'.toFinset.sort (· ≤ ·) :=
    ((List.toFinset_sort (· ≤ ·) (hT'.imp ne_of_lt)).2 (hT'.imp le_of_lt)).symm
  have hzw : listObj (fun p => incl d (Zl (lt (e p)))) zs = listObj Sa.z (zs.map e) :=
    (listObj_map Sa.z e zs).symm
  let M := Sa.bufPow ε ⊗ Sa.bufPow ε'
  let g0 : rem (U.remObjSq lt sums Pc) (some (S, ε)) ⊗ U.remObjSq lt sums Pc (T, ε') ⟶
      listObj Sa.z (zs.map e) ⊗ (P T' ⊗ M) :=
    (α_ _ _ _).hom ≫ P (S.sort (· ≤ ·)) ◁ ((α_ _ _ _).inv ≫ Sa.passBuf ε (P (T.sort (· ≤ ·))) ▷ _ ≫
      (α_ _ _ _).hom) ≫ (α_ _ _ _).inv ≫
      (P (S.sort (· ≤ ·)) ◁ (ρ_ _).inv ≫ j ≫ (ρ_ _).hom) ▷ M ≫ f ▷ M ≫ (α_ _ _ _).hom ≫ eqToHom hzw ▷ _
  have hg0 : IsIsometry dK g0 :=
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
  let c1 := tensorColumn (Sa.centralColumnS (zs.map e)) (T' := fun _ : Unit => P T' ⊗ M) [⟨(), 𝟙 _⟩]
  let q : (ℕ × Bool) × Unit → Option (Finset Γ × Bool) × Word Bool := fun t =>
    (some (T'.toFinset, SignedAlphabet.ebuf t.1.2 ε ε'),
      .tensor (exWord (SignedAlphabet.nbuf t.1.2 ε ε')) (exWord t.1.1))
  let rest : ∀ t : (ℕ × Bool) × Unit, (Sa.Dpow t.1.1 ⊗ Sa.bufPow t.1.2) ⊗ (P T' ⊗ M) ⟶
      rem (U.remObjSq lt sums Pc) (q t).1 ⊗ real (U.letterEx lt sums) (q t).2 := fun t =>
    (α_ _ _ _).hom ≫ Sa.Dpow t.1.1 ◁ ((α_ _ _ _).inv ≫ Sa.passBuf t.1.2 (P T') ▷ M ≫ (α_ _ _ _).hom) ≫
      Sa.Dpow t.1.1 ◁ P T' ◁ (Sa.tripleBuf t.1.2 ε ε' ≫
        eqToHom (U.real_exWord lt sums _).symm ▷ _ ≫
        (U.pairLettersEx lt sums).crossing (exWord (SignedAlphabet.nbuf t.1.2 ε ε')) _) ≫
      Sa.Dpow t.1.1 ◁ (α_ _ _ _).inv ≫
      eqToHom (U.real_exWord lt sums _).symm ▷ _ ≫
      (U.pairLettersEx lt sums).crossing (exWord t.1.1) _ ≫ (α_ _ _ _).hom ≫
      (eqToHom (congrArg P hsort) ▷ _) ▷ _
  have hrest : ∀ t, IsIsometry dK (rest t) := fun t =>
    IsIsometry.comp (LetterPassages.isUnitary_assoc_hom _ _ _).1 (IsIsometry.comp
      (IsIsometry.whiskerLeft _ (IsIsometry.comp (LetterPassages.isUnitary_assoc_inv _ _ _).1
        (IsIsometry.comp (IsIsometry.whiskerRight (Sa.passBuf_isIsometry _ _) _)
          (LetterPassages.isUnitary_assoc_hom _ _ _).1)))
      (IsIsometry.comp (IsIsometry.whiskerLeft _ (IsIsometry.whiskerLeft _ (IsIsometry.comp
          (Sa.tripleBuf_isIsometry _ _ _) (IsIsometry.comp (IsIsometry.whiskerRight (isIsometry_eqToHom _) _)
            (crossing_comp_adjoint (U.pairLettersEx lt sums) _ _)))))
        (IsIsometry.comp (IsIsometry.whiskerLeft _ (LetterPassages.isUnitary_assoc_inv _ _ _).1)
          (IsIsometry.comp (IsIsometry.whiskerRight (isIsometry_eqToHom _) _)
            (IsIsometry.comp (crossing_comp_adjoint (U.pairLettersEx lt sums) _ _)
              (IsIsometry.comp (LetterPassages.isUnitary_assoc_hom _ _ _).1
                (IsIsometry.whiskerRight (IsIsometry.whiskerRight (isIsometry_eqToHom _) _) _)))))))
  refine ⟨bindColumn (bindColumn (T := fun _ : Unit => listObj Sa.z (zs.map e) ⊗ (P T' ⊗ M))
      [⟨(), g0⟩] fun _ => c1) fun t => [⟨q t, rest t⟩], ?_, ?_, ?_⟩
  · exact IsoColumn.bind (d := dK) (IsoColumn.bind (d := dK) (IsoColumn.single (d := dK) () g0 (by exact hg0)) fun _ =>
      IsoColumn.tensor (d := dK) (Sa.isoColumn_centralColumnS _) (isoColumn_id (e := dK) _)) fun t =>
        IsoColumn.single (d := dK) (T := fun q : Option (Finset Γ × Bool) × Word Bool =>
          rem (U.remObjSq lt sums Pc) q.1 ⊗ real (U.letterEx lt sums) q.2) (q t) (rest t) (hrest t)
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

/-- **The comparisons of Lemma 43.6 (c)**: isometric decompositions of the products of two remainders into at most
`2^n` standard strings, `n` the number of generating wires, each with at most `n + 2` wires `Ex`. -/
theorem exists_decompositionsSq (hPD : PairData d Pc (fun p => Zl (lt (e p)))) :
    ∃ E : Decompositions (Finset Γ × Bool) Bool (U.remObjSq lt sums Pc) (U.letterEx lt sums),
      E.Isometric dK ∧ (∀ i l, ∀ x ∈ E.blocks i l, wlen x.2.1 ≤ Fintype.card Γ + 2) ∧
        ∀ i l, (E.blocks i l).length ≤ 2 ^ Fintype.card Γ := by
  choose c hc hl hn using U.exists_blockColumnSq lt sums Pc e hPD
  refine ⟨⟨fun i l => (c i l).map fun x => ⟨x.1.1, x.1.2, x.2⟩⟩, fun i l => ?_, fun i l x hx => ?_,
    fun i l => (List.length_map _).trans_le (hn i l)⟩
  · unfold IsIsometryList
    rw [List.map_map]
    exact hc i l
  · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
    exact hl i l y hy

end PairSetup

end SymPlGH.Decision.Spaces.Pair
