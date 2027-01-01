module

public import SymPlGH.Evaluation.Odd.Record.LegFamily

/-!
# Labels on code legs: the labelled calculus of planar maps with free code legs

Lemma 13.27 (the labels of a placed gadget are read on free classical
code legs; on the free legs the frame uses code copy, the crossings of codes and the counit).

A label of shape `σ` is read on `legWidth σ` code legs (`legCode σ`): a slot permutation on the
block of its resolution, a reader slot on the block of its reader, a pair on the two blocks in
order. A labelled map of shape `σ` holds (`legCalculus`) when it is a planar map with free code
legs read at the code of the labels, vanishing off the codes. A rearrangement of the factors of a
label shape permutes the blocks of legs (`rearr_legCode`), so it is a reindexing of the legs along
a bijection of positions: the crossings of blocks of code legs.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix Shape LabShape
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker BigOperators

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {q : ℕ}

namespace RecordCodeLegs

variable (CL : RecordCodeLegs R laws q)

/-- The number of code legs of a label shape. -/
def legWidth : LabShape R.letters → ℕ
  | .unit => 0
  | .perm => CL.resWord.length
  | .reader a => (CL.rdWord a).length
  | .prod a b => legWidth a + legWidth b

/-- The code legs of the labels of a shape. -/
def legCode : (σ : LabShape R.letters) → LabShape.Idx R.Perms R.readerCount σ → Fin (CL.legWidth σ) → Fin q
  | .unit, _ => Fin.elim0
  | .perm, g => CL.resBlock g
  | .reader a, i => CL.rdBlock a i
  | .prod a b, x => Fin.append (legCode a x.1) (legCode b x.2)

section Append

variable {α : Type} {m n p m' n' : ℕ}

/-- Appending two tuples in the other order is appending them and reindexing by the flip. -/
theorem append_flip (a : Fin m → α) (b : Fin n → α) : Fin.append b a = Fin.append a b ∘ finAddFlip := by
  funext i
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i
  · rw [Function.comp_apply, finAddFlip_apply_castAdd, Fin.append_left, Fin.append_right]
  · rw [Function.comp_apply, finAddFlip_apply_natAdd, Fin.append_left, Fin.append_right]

/-- Appending tuples is associative up to reindexing along `m + (n + p) = (m + n) + p`. -/
theorem append_assoc' (a : Fin m → α) (b : Fin n → α) (c : Fin p → α) :
    Fin.append a (Fin.append b c) = Fin.append (Fin.append a b) c ∘ finCongr (Nat.add_assoc m n p).symm := by
  rw [Fin.append_assoc]
  funext i
  simp

/-- A tuple is the empty tuple appended to it, reindexed along `0 + n = n`. -/
theorem elim0_append' (v : Fin n → α) : v = Fin.append Fin.elim0 v ∘ finCongr (Nat.zero_add n).symm := by
  rw [Fin.elim0_append]
  funext i
  simp

/-- A tuple is itself appended with the empty tuple, reindexed along `n + 0 = n`. -/
theorem append_elim0' (v : Fin n → α) : v = Fin.append v Fin.elim0 ∘ finCongr (Nat.add_zero n).symm := by
  rw [Fin.append_elim0]
  funext i
  simp

/-- Appending reindexed tuples is reindexing the appended tuple along the sum of the reindexings. -/
theorem append_comp (a : Fin m → α) (b : Fin n → α) (π : Fin m' ≃ Fin m) (π' : Fin n' ≃ Fin n) :
    Fin.append (a ∘ π) (b ∘ π') =
      Fin.append a b ∘ ((finSumFinEquiv.symm.trans (π.sumCongr π')).trans finSumFinEquiv) := by
  funext i
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i
  · simp
  · simp

end Append

/-- **A rearrangement of labels permutes the blocks of code legs.** -/
theorem rearr_legCode : ∀ {a b : LabShape R.letters} (r : Rearr a b),
    ∃ π : Fin (CL.legWidth b) ≃ Fin (CL.legWidth a), ∀ x : LabShape.Idx R.Perms R.readerCount a,
      CL.legCode b (Rearr.equiv (G := R.Perms) (readers := R.readerCount) r x) = CL.legCode a x ∘ π
  | _, _, .refl _ => ⟨Equiv.refl _, fun _ => rfl⟩
  | _, _, .comm _ _ => ⟨finAddFlip, fun _ => append_flip _ _⟩
  | _, _, .assoc _ _ _ => ⟨finCongr (Nat.add_assoc _ _ _).symm, fun _ => append_assoc' _ _ _⟩
  | _, _, .unitL _ => ⟨finCongr (Nat.zero_add _).symm, fun _ => elim0_append' _⟩
  | _, _, .unitR _ => ⟨finCongr (Nat.add_zero _).symm, fun _ => append_elim0' _⟩
  | _, _, .congr r r' => by
    obtain ⟨π, hπ⟩ := rearr_legCode r
    obtain ⟨π', hπ'⟩ := rearr_legCode r'
    refine ⟨(finSumFinEquiv.symm.trans (Equiv.sumCongr π π')).trans finSumFinEquiv, fun x => ?_⟩
    change Fin.append (CL.legCode _ (Rearr.equiv (G := R.Perms) (readers := R.readerCount) r x.1)) (CL.legCode _ (Rearr.equiv (G := R.Perms) (readers := R.readerCount) r' x.2)) = _
    rw [hπ, hπ']
    exact append_comp _ _ _ _
  | _, _, .trans r r' => by
    obtain ⟨π, hπ⟩ := rearr_legCode r
    obtain ⟨π', hπ'⟩ := rearr_legCode r'
    refine ⟨π'.trans π, fun x => ?_⟩
    change CL.legCode _ (Rearr.equiv (G := R.Perms) (readers := R.readerCount) r' (Rearr.equiv (G := R.Perms) (readers := R.readerCount) r x)) = _
    rw [hπ', hπ]
    rfl
  | _, _, .symm r => by
    obtain ⟨π, hπ⟩ := rearr_legCode r
    refine ⟨π.symm, fun y => ?_⟩
    have h := hπ ((Rearr.equiv (G := R.Perms) (readers := R.readerCount) r).symm y)
    rw [Equiv.apply_symm_apply] at h
    change CL.legCode _ ((Rearr.equiv (G := R.Perms) (readers := R.readerCount) r).symm y) = _
    rw [h]
    funext i
    simp

end RecordCodeLegs

variable (R laws) (CL : RecordCodeLegs R laws q)

local notation "⟦" s "⟧" => Idx R.Reg R.letterDim s

/-- **The labelled calculus of planar maps with free code legs**: a labelled map of shape `σ` holds
when it is a planar map with free code legs (of the given generators `X`, by default none) read at the code legs
of its labels, vanishing off these codes. -/
def legCalculus (X : LegGens R q := fun _ => False) : LabelledCalculus L.K R.Reg R.letterDim R.Perms R.readerCount where
  Holds {σ s t} T := ∃ T' : (Fin (CL.legWidth σ) → Fin q) → Matrix ⟦t⟧ ⟦s⟧ L.K,
    PlanarHolds R laws CL X T' ∧ (∀ x, T x = T' (CL.legCode σ x)) ∧
      ∀ u, (∀ x, CL.legCode σ x ≠ u) → T' u = 0
  one := ⟨fun _ => 1, PlanarHolds.one, fun _ => rfl, fun u h =>
    absurd (funext fun i => Fin.elim0 i) (h ())⟩
  mul := by
    rintro σ σ' s t r M N ⟨M', hM, eM, zM⟩ ⟨N', hN, eN, zN⟩
    refine ⟨_, PlanarHolds.mul M' N' hM hN, fun x => ?_, fun u hu => ?_⟩
    · simp only [RecordCodeLegs.legCode, Fin.append_left, Fin.append_right]
      rw [eM, eN]
    · by_cases h1 : ∃ x, CL.legCode σ x = fun i => u (Fin.castAdd _ i)
      · by_cases h2 : ∃ y, CL.legCode σ' y = fun j => u (Fin.natAdd _ j)
        · obtain ⟨x, hx⟩ := h1
          obtain ⟨y, hy⟩ := h2
          exfalso
          refine hu (x, y) ?_
          simp only [RecordCodeLegs.legCode, hx, hy]
          exact Fin.append_castAdd_natAdd
        · push Not at h2
          rw [zN _ h2, Matrix.mul_zero]
      · push Not at h1
        rw [zM _ h1, Matrix.zero_mul]
  kron_one := by
    rintro σ s t w M ⟨M', hM, eM, zM⟩
    refine ⟨_, PlanarHolds.kron_one M' hM, fun x => ?_, fun u hu => ?_⟩
    · exact congrArg (fun A => A ⊗ₖ _) (eM x)
    · rw [zM u hu, Matrix.zero_kronecker]
  const_kron := by
    rintro σ s t s' t' M N ⟨M0, hM0, eM0, -⟩ ⟨N', hN, eN, zN⟩
    have hM : PlanarHolds R laws CL X (m := 0) (fun _ => M) := hM0.congr' (funext fun v => by
      have e := eM0 ()
      simp only at e
      rw [e]
      congr 1
      funext i
      exact i.elim0)
    refine ⟨_, PlanarHolds.const_kron M N' hM hN, fun x => ?_, fun u hu => ?_⟩
    · exact congrArg (fun B => M ⊗ₖ B) (eN x)
    · rw [zN u hu, Matrix.kronecker_zero]
  relabel := by
    rintro σ σ' s t M r ⟨M', hM, eM, zM⟩
    obtain ⟨π, hπ⟩ := CL.rearr_legCode r
    refine ⟨fun u => M' (u ∘ π), PlanarHolds.reindex M' π hM, fun x => ?_, fun u hu => ?_⟩
    · simp only [Function.comp_apply, eM, hπ]
    · refine zM _ fun y hy => ?_
      refine hu ((Rearr.equiv (G := R.Perms) (readers := R.readerCount) r).symm y) ?_
      have h := hπ ((Rearr.equiv (G := R.Perms) (readers := R.readerCount) r).symm y)
      rw [Equiv.apply_symm_apply, hy] at h
      funext i
      have := congrFun h (π.symm i)
      simpa using this.symm
  assoc := ⟨_, PlanarHolds.assoc, fun _ => rfl, fun u h => absurd (funext fun i => Fin.elim0 i) (h ())⟩
  assoc_symm := ⟨_, PlanarHolds.assoc_symm, fun _ => rfl, fun u h =>
    absurd (funext fun i => Fin.elim0 i) (h ())⟩

end SymPlGH.Evaluation.Odd.Record
