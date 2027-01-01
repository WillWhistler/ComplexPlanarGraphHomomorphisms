module

public import SymPlGH.Paper.OddMomentSharp.C.Comparisons

/-!
# The comparisons of Theorem 43.9 end at two remainders

The decomposition of a product `R_i R_l` of two remainders (`PairSetup.exists_blockColumn_cmp`) rearranges it
into the further wires, a central word and an increasing word `T` in the letters; its blocks are the remainders
`R_(T, ε)` followed by words in the exchangeable letters. So every comparison has its blocks at the two
remainders `R_(S, false)` and `R_(S, true)` of a single `S` (`PairSetup.exists_decompositions_tgt`): the two
standard strings of a comparison of Theorem 43.9, each with at most `|Γ| + 2` exchangeable wires.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false
set_option linter.unusedSectionVars false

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

/-- **The decomposition of a product of two remainders into at most two standard strings** (Theorem 43.9): as
`exists_blockColumn_cmp`, and all its blocks end at the remainders `R_(S, false)` and `R_(S, true)` of one `S`;
the isometric column of the pair criterion, whose words in the exchangeable letters have at most one central
letter for each generator and the two further wires. -/
theorem exists_blockColumn_tgt (hPD : PairData d Pc (fun p => Zl (lt p)))
    (i : Option (Finset Γ × Bool)) (l : Finset Γ × Bool) :
    ∃ c : List (Σ q : Option (Finset Γ × Bool) × Word Bool,
      rem (U.remObj lt sums Pc) i ⊗ U.remObj lt sums Pc l ⟶
        rem (U.remObj lt sums Pc) q.1 ⊗ real (U.letter lt sums) q.2),
      IsoColumn (DaggerKaroubi.monoidalDagger d) c ∧
        (∀ x ∈ c, Fibres.wlen x.1.2 ≤ Fintype.card Γ + 2) ∧
        c.length ≤ blockBound (Fintype.card Γ) ∧
        ∃ S : Finset Γ, ∀ x ∈ c, ∃ ε : Bool, x.1.1 = some (S, ε) := by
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
      [⟨(), g0⟩] fun _ => c1) c2) c3) c4, ?_, ?_, ?_, ?_⟩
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
  · refine ⟨T.toFinset, fun x hx => ?_⟩
    obtain ⟨y3, -, z4, hz4, hx4⟩ := fst_mem_bindColumn hx
    simp only [c4, List.mem_singleton] at hz4
    exact ⟨y3.1.1.2, by rw [hx4, hz4]⟩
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


/-- **The isometric decompositions `R_i R_l → ⊕ R_k B` with comparison words of at most `|Γ| + 2` letters**, at
most `blockBound |Γ|` blocks, all ending at the two remainders `R_(S, false)`, `R_(S, true)` of one `S`. At one generator the words have at most three letters. -/
theorem exists_decompositions_tgt (hPD : PairData d Pc (fun p => Zl (lt p))) :
    ∃ E : Decompositions (Finset Γ × Bool) Bool (U.remObj lt sums Pc) (U.letter lt sums),
      E.Isometric (DaggerKaroubi.monoidalDagger d) ∧
        (∀ i l, ∀ x ∈ E.blocks i l, Fibres.wlen x.2.1 ≤ Fintype.card Γ + 2) ∧
        (∀ i l, (E.blocks i l).length ≤ blockBound (Fintype.card Γ)) ∧
        ∀ i l, ∃ S : Finset Γ, ∀ x ∈ E.blocks i l, ∃ ε : Bool, x.1 = some (S, ε) := by
  choose c hc hl hn ht using U.exists_blockColumn_tgt lt sums Pc hPD
  refine ⟨⟨fun i l => (c i l).map fun x => ⟨x.1.1, x.1.2, x.2⟩⟩, fun i l => ?_, fun i l x hx => ?_,
    fun i l => (List.length_map _).trans_le (hn i l), fun i l => ?_⟩
  · unfold IsIsometryList
    rw [List.map_map]
    exact hc i l
  · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
    exact hl i l y hy

  · obtain ⟨S, hS⟩ := ht i l
    refine ⟨S, fun x hx => ?_⟩
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
    exact hS y hy

end PairSetup

end SymPlGH.Decision.Spaces.Pair
