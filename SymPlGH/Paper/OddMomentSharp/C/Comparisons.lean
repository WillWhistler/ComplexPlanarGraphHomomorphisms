module

public import SymPlGH.Decision.Spaces.Pair.Remainders

/-!
# The comparison words of Theorem 43.9: at most one central letter per generator, plus two

In the pair criterion a product `R_i R_l` of two remainders is rearranged into a central word followed by an
increasing word in the letters, and the central word, together with the two further wires of the remainders,
decomposes into words in the exchangeable letters. The library bounds these words by `2 |Γ| + 2`, counting one
central letter for every letter of the product. The reduction emits a central letter only where a letter is met a
second time (`exists_reductionL_count`: the central letters and the letters left over together have the length of
the word, and every letter of the word is left over). A product of two remainders reads two strictly increasing
words, so at most `|Γ|` letters repeat (`exists_reduction_append`), and the comparison words have at most
`|Γ| + 2` letters (`PairSetup.exists_decompositions_cmp`). At one generator these are the three exchangeable wires
of a standard string of a comparison.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Spaces.Words

open CategoryTheory MonoidalCategory
open SymPlGH.CompactOpening

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}
variable {Ltr : Type} [LinearOrder Ltr] {Pc Zc : Ltr → C}

/-- **Inserting a letter into an increasing word, counted exactly**: the new increasing word holds exactly the
old letters and the inserted one, and the emitted central letters and the new word together have one letter more
than the old word. -/
theorem exists_insertL_count (hD : PairData d Pc Zc) (p : Ltr) : ∀ (S : List Ltr), S.Pairwise (· < ·) →
    ∃ (zs S' : List Ltr) (f : Pc p ⊗ listObj Pc S ⟶ listObj Zc zs ⊗ listObj Pc S'),
      IsIsometry d f ∧ S'.Pairwise (· < ·) ∧ (∀ x ∈ S', x ∈ S ∨ x = p) ∧ (∀ x ∈ S, x ∈ S') ∧ p ∈ S' ∧
        zs.length + S'.length = S.length + 1
  | [], _ => ⟨[], [p], (λ_ _).inv, (LetterPassages.isUnitary_leftUnitor_inv _).1,
      List.pairwise_singleton _ p, by simp, by simp, by simp, by simp⟩
  | q :: rest, hS => by
    rcases lt_trichotomy p q with h | rfl | h
    · refine ⟨[], p :: q :: rest, (λ_ _).inv, (LetterPassages.isUnitary_leftUnitor_inv _).1, ?_, ?_,
        fun x hx => List.mem_cons_of_mem _ hx, List.mem_cons_self, by simp⟩
      · refine List.Pairwise.cons ?_ hS
        intro b hb
        rcases List.mem_cons.1 hb with rfl | hb
        · exact h
        · exact h.trans (List.rel_of_pairwise_cons hS hb)
      · intro x hx
        rcases List.mem_cons.1 hx with rfl | hx
        · exact Or.inr rfl
        · exact Or.inl hx
    · obtain ⟨j, hj⟩ := hD.J p
      refine ⟨[p], p :: rest, (α_ _ _ _).inv ≫ j ▷ _ ≫ (α_ _ _ _).hom ≫ (ρ_ _).inv ▷ _, ?_, hS,
        fun x hx => Or.inl hx, fun x hx => hx, List.mem_cons_self, by simp only [List.length_cons, List.length_nil]; omega⟩
      exact IsIsometry.comp (LetterPassages.isUnitary_assoc_inv _ _ _).1 (IsIsometry.comp
        (hj.whiskerRight _) (IsIsometry.comp (LetterPassages.isUnitary_assoc_hom _ _ _).1
          (IsIsometry.whiskerRight
            (show IsIsometry d (ρ_ _).inv from (LetterPassages.isUnitary_rightUnitor_inv _).1) _)))
    · obtain ⟨s, hs⟩ := hD.swap p q
      obtain ⟨zs, S', g, hg, hS', hmem, hsup, hp, hlen⟩ :=
        exists_insertL_count hD p rest (List.Pairwise.of_cons hS)
      obtain ⟨m, hm⟩ := exists_moveP hD q zs
      refine ⟨zs, q :: S', (α_ _ _ _).inv ≫ s ▷ _ ≫ (α_ _ _ _).hom ≫ Pc q ◁ g ≫ (α_ _ _ _).inv ≫
        m ▷ _ ≫ (α_ _ _ _).hom, ?_, ?_, ?_, ?_, List.mem_cons_of_mem _ hp, by
          simp only [List.length_cons]; omega⟩
      · exact IsIsometry.comp (LetterPassages.isUnitary_assoc_inv _ _ _).1 (IsIsometry.comp
          (hs.1 |> fun a => (show IsIsometry d s from a).whiskerRight _)
          (IsIsometry.comp (LetterPassages.isUnitary_assoc_hom _ _ _).1 (IsIsometry.comp
            (hg.whiskerLeft _) (IsIsometry.comp (LetterPassages.isUnitary_assoc_inv _ _ _).1
              (IsIsometry.comp (hm.whiskerRight _) (LetterPassages.isUnitary_assoc_hom _ _ _).1)))))
      · refine List.Pairwise.cons ?_ hS'
        intro b hb
        rcases hmem b hb with hb | rfl
        · exact List.rel_of_pairwise_cons hS hb
        · exact h
      · intro x hx
        rcases List.mem_cons.1 hx with rfl | hx
        · exact Or.inl List.mem_cons_self
        · rcases hmem x hx with hx | rfl
          · exact Or.inl (List.mem_cons_of_mem _ hx)
          · exact Or.inr rfl
      · intro x hx
        rcases List.mem_cons.1 hx with rfl | hx
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (hsup x hx)

/-- **The reduction of a word, counted exactly**: the central letters and the increasing word left over together
have the length of the word, and every letter of the word is left over. -/
theorem exists_reductionL_count (hD : PairData d Pc Zc) : ∀ w : List Ltr,
    ∃ (zs S : List Ltr) (f : listObj Pc w ⟶ listObj Zc zs ⊗ listObj Pc S),
      IsIsometry d f ∧ S.Pairwise (· < ·) ∧ (∀ x ∈ w, x ∈ S) ∧ zs.length + S.length = w.length
  | [] => ⟨[], [], (λ_ _).inv, (LetterPassages.isUnitary_leftUnitor_inv _).1, List.Pairwise.nil,
      by simp, rfl⟩
  | p :: w => by
    obtain ⟨zs, S, f, hf, hS, hw, hl⟩ := exists_reductionL_count hD w
    obtain ⟨m, hm⟩ := exists_moveP hD p zs
    obtain ⟨zs', S', g, hg, hS', -, hsup, hp, hl'⟩ := exists_insertL_count hD p S hS
    obtain ⟨k, hk⟩ := exists_joinZ (Zc := Zc) (d := d) zs zs' (listObj Pc S')
    refine ⟨zs ++ zs', S', Pc p ◁ f ≫ (α_ _ _ _).inv ≫ m ▷ _ ≫ (α_ _ _ _).hom ≫
      listObj Zc zs ◁ g ≫ k, ?_, hS', ?_, by simp only [List.length_append, List.length_cons]; omega⟩
    · exact IsIsometry.comp (hf.whiskerLeft _) (IsIsometry.comp (LetterPassages.isUnitary_assoc_inv _ _ _).1
        (IsIsometry.comp (hm.whiskerRight _) (IsIsometry.comp (LetterPassages.isUnitary_assoc_hom _ _ _).1
          (IsIsometry.comp (hg.whiskerLeft _) hk))))
    · intro x hx
      rcases List.mem_cons.1 hx with rfl | hx
      · exact hp
      · exact hsup x (hw x hx)

/-- **The central letters of a product with a word without repetitions**: reducing `A ++ B` with `B` free of
repeated letters emits at most `|A|` central letters. -/
theorem exists_reduction_append (hD : PairData d Pc Zc) (A B : List Ltr) (hB : B.Nodup) :
    ∃ (zs S : List Ltr) (f : listObj Pc (A ++ B) ⟶ listObj Zc zs ⊗ listObj Pc S),
      IsIsometry d f ∧ S.Pairwise (· < ·) ∧ zs.length ≤ A.length := by
  classical
  obtain ⟨zs, S, f, hf, hS, hw, hl⟩ := exists_reductionL_count hD (A ++ B)
  refine ⟨zs, S, f, hf, hS, ?_⟩
  have hsub : B.toFinset ⊆ S.toFinset := fun x hx => by
    rw [List.mem_toFinset] at hx ⊢
    exact hw x (List.mem_append_right _ hx)
  have h1 : B.length ≤ S.length := by
    rw [← List.toFinset_card_of_nodup hB]
    exact (Finset.card_le_card hsub).trans (List.toFinset_card_le S)
  rw [List.length_append] at hl
  omega

end SymPlGH.Decision.Spaces.Words

namespace SymPlGH.Decision.Spaces.Pair

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.CompactOpening SymPlGH.ComplexDagger SymPlGH.Decision.Spaces.Words
open SymPlGH.Decision.Spaces.Sharp SymPlGH.Tensor.Symmetry

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]
variable {Λ : Type} {Zl : Λ → C} {d : MonoidalDagger C}

attribute [local instance] karoubiLinear
attribute [local instance] IdempotentCompletion.monoidal
attribute [local instance] CompactOpening.karoubi_monoidal_preadditive
attribute [local instance] CompactOpening.karoubi_monoidal_linear
attribute [local instance] IdempotentCompletion.symmetric

namespace PairSetup

variable (U : PairSetup d Zl) {Γ : Type} [Fintype Γ] [LinearOrder Γ] (lt : Γ → Λ)
  (sums : HasOrthSums d) (Pc : Γ → C)

local notation "dK" => DaggerKaroubi.monoidalDagger d

/-- **The decomposition of a product of two remainders with comparison words of at most `|Γ| + 2` letters**:
the isometric column of the pair criterion, whose words in the exchangeable letters have at most one central
letter for each generator and the two further wires. -/
theorem exists_blockColumn_cmp (hPD : PairData d Pc (fun p => Zl (lt p)))
    (i : Option (Finset Γ × Bool)) (l : Finset Γ × Bool) :
    ∃ c : List (Σ q : Option (Finset Γ × Bool) × Word Bool,
      rem (U.remObj lt sums Pc) i ⊗ U.remObj lt sums Pc l ⟶
        rem (U.remObj lt sums Pc) q.1 ⊗ real (U.letter lt sums) q.2),
      IsoColumn (DaggerKaroubi.monoidalDagger d) c ∧
        (∀ x ∈ c, Fibres.wlen x.1.2 ≤ Fintype.card Γ + 2) ∧
        c.length ≤ blockBound (Fintype.card Γ) := by
  obtain ⟨f1, hf1⟩ := U.exists_front lt sums Pc i l
  obtain ⟨zs, T, f2, hf2, hT, hzs⟩ :=
    exists_reduction_append (lift_pair_data hPD) (remWord i).2 (l.1.sort (· ≤ ·)) (Finset.sort_nodup _ _)
  have hzsΓ : zs.length ≤ Fintype.card Γ := hzs.trans (length_remWord_le i)
  have hsort : T = T.toFinset.sort (· ≤ ·) :=
    ((List.toFinset_sort (· ≤ ·) (hT.imp ne_of_lt)).2 (hT.imp le_of_lt)).symm
  let A := U.Lpow lt sums (remWord i).1
  let B := U.Lpow lt sums l.2
  let PT := listObj (fun p => incl d (Pc p)) T
  let Dl := U.letter lt sums
  let g0 : rem (U.remObj lt sums Pc) i ⊗ U.remObj lt sums Pc l ⟶
      A ⊗ (B ⊗ (listObj (U.zObj lt) zs ⊗ PT)) := f1 ≫ A ◁ B ◁ f2
  let c1 := tensorColumn (T := fun _ : Unit => A) [⟨(), 𝟙 A⟩]
    (tensorColumn (T := fun _ : Unit => B) [⟨(), 𝟙 B⟩]
      (tensorColumn (U.centralColumn lt sums zs) (T' := fun _ : Unit => PT) [⟨(), 𝟙 PT⟩]))
  let c2 : ∀ t : Unit × (Unit × ((Word Bool × Bool) × Unit)),
      List (Σ t' : Unit × ((Word Bool × Bool) × Unit),
        A ⊗ (B ⊗ ((real Dl t.2.2.1.1 ⊗ U.Lpow lt sums t.2.2.1.2) ⊗ PT)) ⟶
          A ⊗ ((real Dl t'.2.1.1 ⊗ U.Lpow lt sums t'.2.1.2) ⊗ PT)) := fun t =>
    bindColumn (T := fun _ : Unit => A ⊗ ((B ⊗ (real Dl t.2.2.1.1 ⊗ U.Lpow lt sums t.2.2.1.2)) ⊗ PT))
      [⟨(), A ◁ (α_ _ _ _).inv⟩] fun _ =>
        tensorColumn (T := fun _ : Unit => A) [⟨(), 𝟙 A⟩]
          (tensorColumn (U.lColumn lt sums l.2 t.2.2.1) (T' := fun _ : Unit => PT) [⟨(), 𝟙 PT⟩])
  let c3 : ∀ t : Unit × ((Word Bool × Bool) × Unit),
      List (Σ t' : (Word Bool × Bool) × Unit,
        A ⊗ ((real Dl t.2.1.1 ⊗ U.Lpow lt sums t.2.1.2) ⊗ PT) ⟶
          (real Dl t'.1.1 ⊗ U.Lpow lt sums t'.1.2) ⊗ PT) := fun t =>
    bindColumn (T := fun _ : Unit => (A ⊗ (real Dl t.2.1.1 ⊗ U.Lpow lt sums t.2.1.2)) ⊗ PT)
      [⟨(), (α_ _ _ _).inv⟩] fun _ =>
        tensorColumn (U.lColumn lt sums (remWord i).1 t.2.1) (T' := fun _ : Unit => PT) [⟨(), 𝟙 PT⟩]
  let c4 : ∀ t : (Word Bool × Bool) × Unit,
      List (Σ q : Option (Finset Γ × Bool) × Word Bool,
        (real Dl t.1.1 ⊗ U.Lpow lt sums t.1.2) ⊗ PT ⟶
          rem (U.remObj lt sums Pc) q.1 ⊗ real Dl q.2) := fun t =>
    [⟨(some (T.toFinset, t.1.2), t.1.1), (α_ _ _ _).hom ≫
      (U.pairLetters lt sums).crossing t.1.1 _ ≫
        (U.Lpow lt sums t.1.2 ◁ eqToHom (congrArg (listObj (fun p => incl d (Pc p))) hsort)) ▷ _⟩]
  refine ⟨bindColumn (bindColumn (bindColumn
    (bindColumn (T := fun _ : Unit => A ⊗ (B ⊗ (listObj (U.zObj lt) zs ⊗ PT)))
      [⟨(), g0⟩] fun _ => c1) c2) c3) c4, ?_, ?_, ?_⟩
  rotate_left
  · intro x hx
    obtain ⟨y3, hy3, z4, hz4, hx4⟩ := fst_mem_bindColumn hx
    simp only [c4, List.mem_singleton] at hz4
    obtain ⟨y2, hy2, z3, hz3, hy3e⟩ := fst_mem_bindColumn hy3
    simp only [c3] at hz3
    obtain ⟨_, _, w3, hw3, hz3e⟩ := fst_mem_bindColumn hz3
    obtain ⟨u3, hu3, _, _, hw3e⟩ := fst_mem_tensorColumn hw3
    obtain ⟨y1, hy1, z2, hz2, hy2e⟩ := fst_mem_bindColumn hy2
    simp only [c2] at hz2
    obtain ⟨_, _, w2, hw2, hz2e⟩ := fst_mem_bindColumn hz2
    obtain ⟨_, _, v2, hv2, hw2e⟩ := fst_mem_tensorColumn hw2
    obtain ⟨u2, hu2, _, _, hv2e⟩ := fst_mem_tensorColumn hv2
    obtain ⟨y0, _, z1, hz1, hy1e⟩ := fst_mem_bindColumn hy1
    simp only [c1] at hz1
    obtain ⟨_, _, a1, ha1, hz1e⟩ := fst_mem_tensorColumn hz1
    obtain ⟨_, _, b1, hb1, ha1e⟩ := fst_mem_tensorColumn ha1
    obtain ⟨t1, ht1, _, _, hb1e⟩ := fst_mem_tensorColumn hb1
    have l1 := U.wlen_centralColumn lt sums zs t1 ht1
    have l2 := U.wlen_lColumn lt sums l.2 _ u2 hu2
    have l3 := U.wlen_lColumn lt sums (remWord i).1 _ u3 hu3
    have e1 : Fibres.wlen y1.1.2.2.1.1 = Fibres.wlen t1.1.1 := by
      rw [hy1e, hz1e, ha1e, hb1e]
    have e2 : Fibres.wlen y2.1.2.1.1 = Fibres.wlen u2.1.1 := by
      rw [hy2e, hz2e, hw2e, hv2e]
    have e3 : Fibres.wlen y3.1.1.1 = Fibres.wlen u3.1.1 := by
      rw [hy3e, hz3e, hw3e]
    have e4 : Fibres.wlen x.1.2 = Fibres.wlen y3.1.1.1 := by
      rw [hx4, hz4]
    omega
  · have hzs' : zs.length ≤ 2 * Fintype.card Γ := by omega
    have hp : (2 * (Fintype.card Γ + 1)) ^ zs.length ≤ (2 * (Fintype.card Γ + 1)) ^ (2 * Fintype.card Γ) :=
      Nat.pow_le_pow_right (by omega) hzs'
    have hc := (U.length_centralColumn_le lt sums zs).trans hp
    refine (length_bindColumn_le _ _ (B := 1) fun _ => by simp [c4]).trans ?_
    refine (Nat.mul_le_mul_right _ (length_bindColumn_le _ _ (B := (Fintype.card Γ + 1) ^ 2)
      fun t => ?_)).trans ?_
    · simp only [c3]
      refine (length_bindColumn_le _ _ (B := (Fintype.card Γ + 1) ^ 2) fun _ => ?_).trans (by simp)
      simp only [length_tensorColumn, List.length_singleton, mul_one]
      exact U.length_lColumn_le lt sums _ _
    refine (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (length_bindColumn_le _ _
      (B := (Fintype.card Γ + 1) ^ 2) fun t => ?_))).trans ?_
    · simp only [c2]
      refine (length_bindColumn_le _ _ (B := (Fintype.card Γ + 1) ^ 2) fun _ => ?_).trans (by simp)
      simp only [length_tensorColumn, List.length_singleton, one_mul, mul_one]
      exact U.length_lColumn_le lt sums _ _
    refine (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (length_bindColumn_le _ _
      (B := (2 * (Fintype.card Γ + 1)) ^ (2 * Fintype.card Γ)) fun _ => ?_)))).trans ?_
    · simp only [c1, length_tensorColumn, List.length_singleton, one_mul, mul_one]
      exact hc
    simp only [List.length_singleton, one_mul, mul_one]
    exact le_of_eq (by unfold blockBound; ring)
  refine IsoColumn.bind (d := dK) (IsoColumn.bind (d := dK) (IsoColumn.bind (d := dK)
    (IsoColumn.bind (d := dK) (IsoColumn.single (d := dK) _ _ ?_) fun _ => ?_) fun t => ?_)
      fun t => ?_) fun t => ?_
  · exact IsIsometry.comp hf1 (IsIsometry.whiskerLeft _ (IsIsometry.whiskerLeft _ hf2))
  · exact IsoColumn.tensor (d := dK) (isoColumn_id _) (IsoColumn.tensor (d := dK) (isoColumn_id _)
      (IsoColumn.tensor (d := dK) (U.isoColumn_centralColumn lt sums zs) (isoColumn_id _)))
  · dsimp only [c2]
    refine IsoColumn.bind (d := dK) (IsoColumn.single (d := dK) () _ ?_) fun _ => ?_
    · exact IsIsometry.whiskerLeft _ (IsIsometry.of_unitary (LetterPassages.isUnitary_assoc_inv _ _ _))
    exact IsoColumn.tensor (d := dK) (isoColumn_id _)
      (IsoColumn.tensor (d := dK) (U.isoColumn_lColumn lt sums _ _) (isoColumn_id _))
  · dsimp only [c3]
    refine IsoColumn.bind (d := dK) (IsoColumn.single (d := dK) () _ ?_) fun _ => ?_
    · exact IsIsometry.of_unitary (LetterPassages.isUnitary_assoc_inv _ _ _)
    exact IsoColumn.tensor (d := dK) (U.isoColumn_lColumn lt sums _ _) (isoColumn_id _)
  · exact IsoColumn.single (d := dK) _ _
      (IsIsometry.comp (IsIsometry.of_unitary (LetterPassages.isUnitary_assoc_hom _ _ _))
        (IsIsometry.comp (crossing_comp_adjoint (U.pairLetters lt sums) _ _)
          (IsIsometry.whiskerRight (IsIsometry.whiskerLeft _ (isIsometry_eqToHom _)) _)))


/-- **The isometric decompositions `R_i R_l → ⊕ R_k B` with comparison words of at most `|Γ| + 2` letters**, and
at most `blockBound |Γ|` blocks. At one generator the words have at most three letters. -/
theorem exists_decompositions_cmp (hPD : PairData d Pc (fun p => Zl (lt p))) :
    ∃ E : Decompositions (Finset Γ × Bool) Bool (U.remObj lt sums Pc) (U.letter lt sums),
      E.Isometric (DaggerKaroubi.monoidalDagger d) ∧
        (∀ i l, ∀ x ∈ E.blocks i l, Fibres.wlen x.2.1 ≤ Fintype.card Γ + 2) ∧
        ∀ i l, (E.blocks i l).length ≤ blockBound (Fintype.card Γ) := by
  choose c hc hl hn using U.exists_blockColumn_cmp lt sums Pc hPD
  refine ⟨⟨fun i l => (c i l).map fun x => ⟨x.1.1, x.1.2, x.2⟩⟩, fun i l => ?_, fun i l x hx => ?_,
    fun i l => (List.length_map _).trans_le (hn i l)⟩
  · unfold IsIsometryList
    rw [List.map_map]
    exact hc i l
  · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
    exact hl i l y hy

end PairSetup

end SymPlGH.Decision.Spaces.Pair
