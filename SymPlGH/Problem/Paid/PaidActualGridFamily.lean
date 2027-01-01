module

public import SymPlGH.Problem.Paid.PaidActualGridGadget

/-!
# One paid roster for a finite family of actual grid gadgets

Each appended graph keeps the original lift labels and all previously
adjoined tables. The resulting single query accepts occurrences
of the entire original and extended languages in the same instance.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open PlanarCounting.Statement (ExactFieldPresentation)
open PlanarHom.Complexity.MixedCode PlanarHom.FiniteLanguageAliases
open scoped Classical

variable {Q W I : Type} [Fintype I] {q b u dt n a : ℕ}
variable {qbits : SymPlGH.BitEncoding Q} {wbits : SymPlGH.BitEncoding W} {oracle : Q → W}

set_option backward.isDefEq.respectTransparency false in
/-- Literal planar grid gadget values can all be paid on one physical
shore, without dropping any label or changing the source oracle. -/
theorem exists_paidActualGridFamily
    (F : ExactFieldPresentation)
    (M : Fin b → Matrix (Fin q) (Fin q) F.K) (U : Fin u → Fin q → F.K)
    (D : Fin dt → Set (Fin q)) (B : Fin b → Fin dt → Fin dt → Prop) (T : Fin u → Fin dt → Prop)
    (labels : Fin n → Fin b) (tag : Fin dt) (placed : ∀ l, B (labels l) tag tag)
    (projection : D tag → I) (width : ℕ) (positive : 0 < width)
    (fibres : ∀ i, Nat.card {x : D tag // projection x = i} = width)
    (Y : Fin n → Matrix I I F.K)
    (read : ∀ l (x y : D tag), M (labels l) x.val y.val = Y l (projection x) (projection y))
    (paid : DomainProductQuery F.planarHomBasis M U (fun _ => 1) D B T qbits wbits oracle)
    (Z : Fin a → Matrix I I F.K) (actual : ∀ i, PlanarBinaryGraphValue (Set.range Y) (Z i)) :
    ∃ (c : ℕ) (M' : Fin c → Matrix (Fin q) (Fin q) F.K)
      (B' : Fin c → Fin dt → Fin dt → Prop) (keep : Fin b → Fin c) (added : Fin a → Fin c),
      (∀ l, M' (keep l) = M l ∧ B' (keep l) = B l) ∧
      (∀ i, B' (added i) tag tag) ∧
      (∀ i (x y : D tag), M' (added i) x.val y.val = Z i (projection x) (projection y)) ∧
      Nonempty (DomainProductQuery F.planarHomBasis M' U (fun _ => 1) D B' T qbits wbits oracle) := by
  induction a with
  | zero =>
    exact ⟨b,M,B,id,Fin.elim0,fun _ => ⟨rfl,rfl⟩,fun i => i.elim0,fun i _ _ => i.elim0,⟨paid⟩⟩
  | succ a ih =>
    obtain ⟨c,M₀,B₀,keep,old,retained,oldPlaced,old_read,⟨access⟩⟩ :=
      ih (fun i => Z i.castSucc) (fun i => actual i.castSucc)
    let label := keep ∘ labels
    have placed₀ (i : Fin n) : B₀ (label i) tag tag := by
      simpa only [label, Function.comp_apply, (retained (labels i)).2] using placed i
    have read₀ (i : Fin n) (x y : D tag) :
        M₀ (label i) x.val y.val = Y i (projection x) (projection y) := by
      simpa only [label, Function.comp_apply, (retained (labels i)).1] using read i x y
    obtain ⟨M',retainedTable,readLast,available⟩ :=
      exists_paidActualGridGadget F M₀ U D B₀ T label tag placed₀ projection width positive fibres
        Y read₀ access (Z (Fin.last a)) (actual (Fin.last a))
    let policy (x y : Fin dt) := x = tag ∧ y = tag
    let B' := appendOne (appendOne B₀ policy) policy
    let retain (i : Fin c) : Fin (c+1+1) := (i.castAdd 1).castAdd 1
    have retainedPolicy (i : Fin c) : B' (retain i) = B₀ i := by
      simp only [B', retain, appendOne_old]
    let newLabel : Fin (a+1) → Fin (c+1+1) :=
      Fin.lastCases (Fin.last (c+1)) (fun i => retain (old i))
    refine ⟨c+1+1, M', B', retain ∘ keep, newLabel, fun l => ?_, ?_, ?_, available⟩
    · exact ⟨(retainedTable (keep l)).trans (retained l).1,
        (retainedPolicy (keep l)).trans (retained l).2⟩
    · intro i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simp only [newLabel, Fin.lastCases_last, B', appendOne_aux, policy, and_self]
      · simpa only [newLabel, Fin.lastCases_castSucc, retainedPolicy] using oldPlaced j
    · intro i x y
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simpa only [newLabel, Fin.lastCases_last] using readLast x y
      · simpa only [newLabel, Fin.lastCases_castSucc, retain, retainedTable] using old_read j x y

end SymPlGH.TwoSorted
