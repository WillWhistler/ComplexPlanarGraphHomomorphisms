module

public import SymPlGH.Evaluation.Summation.Ratios
public import SymPlGH.Evaluation.Ordinary.Record.FamilyRatio
public import SymPlGH.Problem.CaiChen.CaiChenClosedRecordFamily
public import SymPlGH.Problem.Record.RecordProductFrame
public import SymPlGH.Problem.Record.RecordIntersectionFold
public import SymPlGH.Problem.Record.RecordUnionFrame
public import SymPlGH.Paper.Section12PositiveTests

/-!
# Printed statements of Section 12, each as one theorem

* `lemma_12_1_printed`: Lemma 12.1 (the table of a closed family of finite type).
* `lemma_12_5_printed`: Lemma 12.5 (products, intersections and preserved unions).
* `lemma_12_7_printed`: Lemma 12.7 (positive tests).
-/

@[expose] public section

noncomputable section

universe u

namespace SymPlGH.Paper

open SymPlGH SymPlGH.Core SymPlGH.Statement SymPlGH.Complexity.Structured
open PlanarCounting.Statement SymPlGH.Problem SymPlGH.Problem.CaiChen

/-- **Lemma 12.1** (the table lemma). Let `family` be a closed family of finite type on `d` labels.
(a) The ratios of two nonzero entries of one member, for all members, lie in one finite set;
hence they are roots of unity whose orders divide one integer `n₀`. (b) One Mal'tsev operation
`φ` (`φ(a, b, b) = a = φ(b, b, a)`) preserves the support of every member. (c) Over the last
position, the nonzero rows of a member have at most `d` directions. (d) For every member, the
relation "the rows at `u` and `u'` are nonzero and have the same direction" is preserved by
`φ`. -/
theorem lemma_12_1_printed_core {d : ℕ} {P : Presentation d} (family : ClosedRecordFamily P)
    (finite : (projectiveRay P.K '' family.functions (d * d)).Finite) :
    (∃ ratios : Finset P.K, ∀ n (f : (Fin n → Fin d) → P.K), f ∈ family.functions n →
      ∀ a b, f a ≠ 0 → f b / f a ∈ ratios) ∧
    (∃ n₀ : ℕ, 0 < n₀ ∧ ∀ n (f : (Fin n → Fin d) → P.K), f ∈ family.functions n →
      ∀ a b, f a ≠ 0 → f b ≠ 0 → (f b / f a) ^ n₀ = 1) ∧
    ∃ op : Fin d → Fin d → Fin d → Fin d, IsMalTsev op ∧
      (∀ n (f : (Fin n → Fin d) → P.K), f ∈ family.functions n →
        PreservesRelation op (fun a => f a ≠ 0)) ∧
      (∀ n (f : (Fin (n + 1) → Fin d) → P.K), f ∈ family.functions (n + 1) →
        (nonplanarNonzeroRowRaySet P f).card ≤ d) ∧
      (∀ n (f : (Fin (n + 1) → Fin d) → P.K), f ∈ family.functions (n + 1) →
        PreservesRelation op (NonplanarNonzeroRowRayRelation P f)) := by
  classical
  obtain ⟨S, hS⟩ := Evaluation.Summation.exists_finite_ratios family finite
  obtain ⟨op, hop, supp, rows⟩ := ClosedRecordFamily.exists_commonMalTsev P family finite
  refine ⟨⟨S, hS⟩, ?_, op, hop, supp,
    fun n f mem => ClosedRecordFamily.nonzeroRowRaySet_card_le P family finite f mem, rows⟩
  let k : P.K → ℕ := fun x => if h : ∃ k : ℕ, 0 < k ∧ x ^ k = 1 then h.choose else 1
  have kpos (x : P.K) : 0 < k x := by
    simp only [k]; split_ifs with h
    · exact h.choose_spec.1
    · exact one_pos
  refine ⟨∏ x ∈ S, k x, Finset.prod_pos fun x _ => kpos x, fun n f mem a b ha hb => ?_⟩
  have root : ∃ j : ℕ, 0 < j ∧ (f b / f a) ^ j = 1 := by
    obtain ⟨j, hj, e⟩ := Evaluation.Ordinary.TypedRecord.ratio_pow_eq_one family finite mem hb ha
    exact ⟨j, hj, e⟩
  have hk : (f b / f a) ^ k (f b / f a) = 1 := by
    simp only [k, root, dite_true]; exact root.choose_spec.2
  obtain ⟨t, ht⟩ := Finset.dvd_prod_of_mem k (hS n f mem a b ha)
  rw [ht, pow_mul, hk, one_pow]

/-- **Lemma 12.5** (products, intersections, unions). Witness sets of products, of intersections and of
preserved unions of preserved sets are computed in polynomial time from witness sets of these
sets (the programs `appendRecordFrameProgram`, `recordIntersectFramesProgram`,
`recordUnionFrameProgram`). -/
theorem lemma_12_5_printed :
    (∀ {n m d : ℕ} {l : (Fin n → Fin d) → Prop} {r : (Fin m → Fin d) → Prop}
      {a b : Record.RecordFrameCode d}, Record.RecordFrameFor l a → Record.RecordFrameFor r b →
      Record.RecordFrameFor (Record.AppendRecordRelation l r)
        ((Record.appendRecordFrameProgram d).run (a, b))) ∧
    (∀ {d n : ℕ} {Key : Type} (fallback : Fin d) (op : Fin d → Fin d → Fin d → Fin d),
      IsMalTsev op → ∀ (markers : List Unit), markers.length = n →
      ∀ (keys : List Key) (code : Key → Record.RecordFrameCode d)
        (relation : Key → (Fin n → Fin d) → Prop),
      (∀ key ∈ keys, PreservesRelation op (relation key)) →
      (∀ key ∈ keys, Record.RecordFrameFor (relation key) (code key)) →
      let result := (Record.recordIntersectFramesProgram fallback op).run (markers, keys.map code)
      Record.RecordFrameFor (fun x => ∀ key ∈ keys, relation key x) result ∧
        result.2.length ≤ 1 + n * d) ∧
    (∀ {d n : ℕ} {Key : Type u} (fallback : Fin d) (op : Fin d → Fin d → Fin d → Fin d),
      IsMalTsev op → ∀ (relation : Key → (Fin n → Fin d) → Prop)
        (code : Key → Record.RecordFrameCode d) (keys : List Key),
      (∀ key ∈ keys, Record.RecordFrameFor (relation key) (code key)) →
      (∀ key ∈ keys, PreservesRelation op (relation key)) →
      PreservesRelation op (fun a => ∃ key ∈ keys, relation key a) →
      ∀ (markers : List Unit), markers.length = n →
      Record.RecordFrameFor (fun a => ∃ key ∈ keys, relation key a)
        ((Record.recordUnionFrameProgram d fallback op).run (markers, keys.map code))) := by
  refine ⟨?_, ?_, ?_⟩
  · intro n m d l r a b ha hb
    exact Record.appendRecordFrameProgram_for ha hb
  · intro d n Key fallback op malTsev markers arity keys code relation closed certified
    exact Record.recordIntersectFramesProgram_for fallback op malTsev markers arity keys code
      relation closed certified
  · intro d n Key fallback op malTsev relation code keys forPiece closed unionClosed markers size
    exact Record.recordUnionFrameProgram_for fallback op malTsev relation code keys forPiece closed
      unionClosed markers size

namespace PositiveTests

open Matrix
open SymPlGH.Evaluation.Odd.Record
open SymPlGH.Evaluation.Odd.Overlap (IsGram OneNonzeroValue positiveTest positiveTest_iff)

/-- **Lemma 12.7** (positive tests). Let `Inv` be preserved by the operation `φ` of a closed
family of finite type, and `M z` (`z ∈ Inv`) positive semidefinite matrices of one size whose
traces `tr(M z M z')` have one nonzero value. (a) Two nonzero matrices among them are equal or
have product zero, and `tr(M z M z') ≠ 0` if and only if `M z` and `M z'` are nonzero and equal.
(b) For `K` zero or a nonzero multiple of a member, and `ρ` commuting with `φ` with
`tr(M z M z') ≠ 0 ↔ K(ρ(z, z')) ≠ 0`, the relation "`M z` and `M z'` are nonzero and equal" is
preserved, and so is `{z : M z = M z₀}` for every `z₀` with `M z₀ ≠ 0`. -/
theorem lemma_12_7_printed_core {d : ℕ} {P : Presentation d} (family : ClosedRecordFamily P)
    {op : Fin d → Fin d → Fin d → Fin d} {n : ℕ} {ι : Type} [Fintype ι]
    (hfam : ∀ m (f : (Fin m → Fin d) → P.K), f ∈ family.functions m →
      PreservesRelation op (fun a => f a ≠ 0))
    (malTsev : IsMalTsev op)
    (Inv : (Fin n → Fin d) → Prop) (hInv : PreservesRelation op Inv)
    (M : (Fin n → Fin d) → Matrix ι ι ℂ) (pos : ∀ z, Inv z → IsGram (M z))
    (R1 : OneNonzeroValue fun (z w : {z // Inv z}) => (M z.1 * M w.1).trace) :
    (∀ {z z' : Fin n → Fin d}, Inv z → Inv z' → M z ≠ 0 → M z' ≠ 0 →
      M z = M z' ∨ M z * M z' = 0) ∧
    (∀ {z z' : Fin n → Fin d}, Inv z → Inv z' →
      ((M z * M z').trace ≠ 0 ↔ M z ≠ 0 ∧ M z' ≠ 0 ∧ M z = M z')) ∧
    (∀ {m : ℕ} {G : (Fin m → Fin d) → P.K}, (G = 0 ∨ G ∈ family.scaled.functions m) →
      ∀ (ρ : (Fin n → Fin d) → (Fin n → Fin d) → Fin m → Fin d),
      (∀ w₁ w₂ w₃ w₁' w₂' w₃', Inv w₁ → Inv w₂ → Inv w₃ → Inv w₁' → Inv w₂' → Inv w₃' →
        ρ (combineTuple op w₁ w₂ w₃) (combineTuple op w₁' w₂' w₃') =
          combineTuple op (ρ w₁ w₁') (ρ w₂ w₂') (ρ w₃ w₃')) →
      (∀ z z', Inv z → Inv z' → ((M z * M z').trace ≠ 0 ↔ G (ρ z z') ≠ 0)) →
      (∀ {z₁ z₂ z₃ z₁' z₂' z₃' : Fin n → Fin d},
        Inv z₁ ∧ Inv z₁' ∧ M z₁ ≠ 0 ∧ M z₁ = M z₁' →
        Inv z₂ ∧ Inv z₂' ∧ M z₂ ≠ 0 ∧ M z₂ = M z₂' →
        Inv z₃ ∧ Inv z₃' ∧ M z₃ ≠ 0 ∧ M z₃ = M z₃' →
        Inv (combineTuple op z₁ z₂ z₃) ∧ Inv (combineTuple op z₁' z₂' z₃') ∧
          M (combineTuple op z₁ z₂ z₃) ≠ 0 ∧
          M (combineTuple op z₁ z₂ z₃) = M (combineTuple op z₁' z₂' z₃')) ∧
      ∀ {z₀ : Fin n → Fin d}, Inv z₀ → M z₀ ≠ 0 →
        PreservesRelation op (fun z => Inv z ∧ M z = M z₀)) := by
  refine ⟨fun {z z'} hz hz' nz nz' => positiveTest (M := fun a : {z // Inv z} => M a.1)
      (fun a => pos a.1 a.2) R1 (z := ⟨z, hz⟩) (w := ⟨z', hz'⟩) nz nz',
    fun {z z'} hz hz' => ?_, ?_⟩
  · rw [trace_ne_zero_iff_nonzero_eq Inv M pos R1 hz hz']
    exact ⟨fun ⟨nz, e⟩ => ⟨nz, e ▸ nz, e⟩, fun ⟨nz, _, e⟩ => ⟨nz, e⟩⟩
  · intro m G hG ρ hρ hkern
    exact ⟨fun h₁ h₂ h₃ => positiveTest_pair_preserved family hfam Inv hInv M pos R1 hG ρ hρ hkern
        h₁ h₂ h₃,
      fun h₀ nz₀ => positiveTest_class_preserved family hfam malTsev Inv hInv M pos R1 hG ρ hρ
        hkern h₀ nz₀⟩

end PositiveTests

end SymPlGH.Paper
