module

public import SymPlGH.Evaluation.Ordinary.Record.Q.QSecCodes
public import SymPlGH.Evaluation.Ordinary.Record.Strands.QSecTup
public import SymPlGH.Evaluation.Ordinary.Record.Strands.Notation

/-!
# The sectors of the relaxed cups of type Q

The dual basis can be taken as the basis on a reversed wire; at the blocks of type Q, the sector
of a coordinate of `X` (Lemma 17.27).

The partner of a strand coordinate on the dual letter reverses the strands and inverts their transitions; the
multiplicity strand of the typed `X` goes to that of its dual, and the inversion keeps the code, so the strand-local
sector is the same on the two legs (`qSecStrand_relPartner`). Hence the matrix parts of the relaxed cups at the twist
`τ`, restricted to the sector `τ` of the letter leg, have the sector `τ` on both legs and the twist zero off `X`
(`entrySec_qRelCup`, the hypothesis `hcup` of `entrySec_qM₀C`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open SymPlGH.Evaluation.Odd.Record Strand LabelProp
open Matrix

namespace Ribbon

section Partner

variable {G : Type} [_root_.Group G] [DecidableEq G] {k sd : ℕ} (crd : G × Fin k ↪ Fin sd)

/-- Coordinate inversion preserves not being a coordinate. -/
theorem not_range_jinv {v : Fin sd} (h : ¬ ∃ p, crd p = v) : ¬ ∃ p, crd p = jinv crd v := by
  rintro ⟨p, hp⟩
  apply h
  refine ⟨(p.1⁻¹, p.2), ?_⟩
  rw [← jinv_crd crd, hp, jinv_jinv]

/-- The code read on a strand is kept by the transition inversion. -/
theorem code_jinv {β : Type} (f : Fin k → β) (d : β) (v : Fin sd) :
    (open Classical in if hv : ∃ p, crd p = jinv crd v then f hv.choose.2 else d) =
      (open Classical in if hv : ∃ p, crd p = v then f hv.choose.2 else d) := by
  classical
  by_cases h : ∃ p, crd p = v
  · obtain ⟨p, rfl⟩ := id h
    have h' : ∃ p', crd p' = jinv crd (crd p) := ⟨(p.1⁻¹, p.2), (jinv_crd crd _ _).symm⟩
    rw [dite_eq_left_of_eq_true (eq_true h'), dite_eq_left_of_eq_true (eq_true h)]
    have e1 := crd.injective (h'.choose_spec.trans (jinv_crd crd _ _))
    have e2 := crd.injective h.choose_spec
    rw [e1, e2]
  · rw [dite_eq_right_of_eq_false (eq_false (not_range_jinv crd h)), dite_eq_right_of_eq_false (eq_false h)]

end Partner

section Relaxed

variable {N : ℕ} [NeZero N] {W : Type} {L : PlanarCounting.Statement.ExactFieldPresentation}
  {T : TypedRecordTables L} (ρ : CompiledRoles T N W) [DecidablePred (QIsX ρ)] [NeZero T.letters]
  {sd : ℕ} [NeZero sd] {s : Fin T.letters → ℕ} (hsd : ∀ y, s (ρ.letter (CompiledLetter.dualL y)) = s (ρ.letter y))
  {G : Type} [_root_.Group G] [DecidableEq G] {k : ℕ} (crd : G × Fin k ↪ Fin sd) {K : Type} [CommRing K]
  (rdS : ∀ y, Fin (sd ^ s y) → Fin 2)

/-- The entry sector of a cast block is that of the block. -/
theorem entrySec_castBlkW {n : ℕ} {isX : Fin n → Prop} [DecidablePred isX] {Λ : Type} {dS : Fin n → ℕ}
    {rd : ∀ x, Fin (dS x) → Fin 2} {u u' v v' : List (Fin n)} (hu : u = u') (hv : v = v') {δo δi : ℕ → Fin 2}
    {τ : Fin 2} {X : Path Λ u → Path Λ v → Matrix (WordIdx dS v) (WordIdx dS u) K}
    (h : ∀ p q, EntrySec isX rd δo δi τ (X p q)) (p : Path Λ u') (q : Path Λ v') :
    EntrySec isX rd δo δi τ (castBlkW hu hv X p q) := by
  subst hu; subst hv; exact h p q

variable (hdual : ∀ x c, rdS (ρ.letter (CompiledLetter.dualL x)) (relPartner ρ hsd crd x c) = rdS (ρ.letter x) c)
  (h0 : ∀ y c, ¬ QIsX ρ y → rdS y c = 0)

include hdual h0 in
/-- **The matrix parts of the relaxed cup of a letter have the sector of the twist on both legs.** -/
theorem entrySec_qRelM₀ (x : CompiledLetter N) (τ : Fin 2) :
    EntrySec (QIsX ρ) rdS (fun _ => 0) (fun _ => 0) τ (qRelM₀ ρ hsd crd (K := K) rdS x τ) := by
  intro o i hne
  obtain ⟨c1, c2, ⟨⟩⟩ := o
  have hc : rdS (ρ.letter x) c2 = τ ∧ c1 = relPartner ρ hsd crd x c2 := by
    unfold qRelM₀ at hne
    split_ifs at hne with hh
    · exact hh
    · exact absurd rfl hne
  obtain ⟨hτ, rfl⟩ := hc
  refine ⟨fun m hm _ => ?_, fun m hm => absurd hm (by simp), fun hn _ => ?_⟩
  · match m, hm with
    | 0, _ => show rdS _ (relPartner ρ hsd crd x c2) = τ + 0; rw [hdual, hτ, add_zero]
    | 1, _ => show rdS _ c2 = τ + 0; rw [hτ, add_zero]
  · rw [← hτ]
    exact h0 _ _ (hn 1 (by simp))

end Relaxed

section Gauge

open SymPlGH.Decision.Spaces Word SymPlGH.Evaluation.Ordinary CodeLegs

attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq

variable {N : ℕ} [NeZero N] {W : Type} {Lp : PlanarCounting.Statement.ExactFieldPresentation}
  {T : TypedRecordTables Lp} {ρ : CompiledRoles T N W}
  {ι : Type} {F : Alphabet (Option ι)} {J₀ : Type} [Fintype J₀] [DecidableEq J₀]
  {line neutral evenSort : Option ι → Prop} {reader : ∀ W : Word (Option ι), Set (Mat F.dim W W)}
  {R : RegularFibre F J₀} {P : PlainPalette R line neutral evenSort reader} {σ' : Fin T.letters → ι}
  {LB : LetterBends ρ F σ'} {Blk : Type} [Fintype Blk] [DecidableEq Blk] {B : ℕ} [NeZero B]
  {ML MR : ∀ y : Option ι, Blk → Fin B → Fin B → ∀ l m : J₀, Matrix (R.Idx (.letter y) l m) (R.Idx (.letter y) l m) ℂ}
  {G' : Type} [Fintype G'] [DecidableEq G']
  {TA : G' → ∀ l m : J₀, Matrix (R.Idx (.letter (someL σ' (ρ.letter .even))) l m)
    (R.Idx (.letter (someL σ' (ρ.letter .even))) l m) ℂ}
  {ιg : G' → G'} {blkOf : G' → Blk × Blk} {K : ℕ}
  {PX : ∀ (b : Bool) (l m : J₀), Matrix (R.Idx (.letter (letterX ρ σ' b)) l m)
    (R.Idx (.letter (letterX ρ σ' b)) l m) ℂ}

open scoped Notation.LA_strands

variable {V : ∀ (y : Option ι) (l m : J₀), Matrix (R.Idx (.letter y) l m) (R.Idx (.letter y) l m) ℂ}
  {famA : ∀ l m : J₀, R.Idx (.letter LA) l m → G'} {multA : ∀ l m : J₀, R.Idx (.letter LA) l m → Fin 2}
  {rowA colA : ∀ l m : J₀, R.Idx (.letter LA) l m → Fin B}
  {blkX : ∀ (b : Bool) (l m : J₀), R.Idx (.letter (letterX ρ σ' b)) l m → Blk × Blk}
  {rowX colX : ∀ (b : Bool) (l m : J₀), R.Idx (.letter (letterX ρ σ' b)) l m → Fin B}
  {multX : ∀ (b : Bool) (l m : J₀), R.Idx (.letter (letterX ρ σ' b)) l m → Fin K}
  {liveX : ∀ (b : Bool) (l m : J₀), R.Idx (.letter (letterX ρ σ' b)) l m → Bool}
  {πX : ∀ l m : J₀, R.Idx (.letter (letterX ρ σ' true)) l m ≃ R.Idx (.letter (letterX ρ σ' false)) m l}
  {lA GrA : ∀ l m : J₀, Matrix (R.Idx (.letter LA) l m) (R.Idx (.letter LA) l m) ℂ}
  {lX rX GrX : ∀ (b : Bool) (l m : J₀), Matrix (R.Idx (.letter (letterX ρ σ' b)) l m)
    (R.Idx (.letter (letterX ρ σ' b)) l m) ℂ} {Mq : QMultCoords K}


/-- The reversed cup index at the multiplicity strand. -/
theorem cupRevIdx_multIdx (b : Bool) (j : Fin (sOf ρ (ρ.letter (CompiledLetter.dualL (.odd b)))))
    (hj : j.val = multIdx (!b)) : (cupRevIdx ρ (sOf ρ) (sOf_dualL ρ) (.odd b) j).val = multIdx b := by
  rw [cupRevIdx_val, sOf_odd ρ, hj]
  cases b <;> simp [multIdx]

open Classical in
/-- **The strand-local sector is the same on the two legs of a relaxed cup**: the partner on the dual letter keeps the
code of the multiplicity strand up to the transition inversion. -/
theorem qSecStrand_relPartner {Gq : Type} [_root_.Group Gq] [DecidableEq Gq] {sd : ℕ}
    (crd : Gq × Fin (qCodeN σ' P G' Blk B K) ↪ Fin sd) (x : CompiledLetter N) (c : Fin (sd ^ sOf ρ (ρ.letter x))) :
    qSecStrand (ρ := ρ) (σ' := σ') (P := P) (G' := G') (Blk := Blk) (B := B) (Mq := Mq) crd
        (ρ.letter (CompiledLetter.dualL x)) (relPartner ρ (sOf_dualL ρ) crd x c) =
      qSecStrand (ρ := ρ) (σ' := σ') (P := P) (G' := G') (Blk := Blk) (B := B) (Mq := Mq) crd (ρ.letter x) c := by
  cases x with
  | odd b =>
    have h1 : ∃ b', ρ.letter (CompiledLetter.dualL (.odd b)) = ρ.letter (.odd b') := ⟨!b, rfl⟩
    have h2 : ∃ b', ρ.letter (CompiledLetter.odd b : CompiledLetter N) = ρ.letter (.odd b') := ⟨b, rfl⟩
    have c1 : h1.choose = !b := (CompiledLetter.odd.inj (ρ.letter_injective h1.choose_spec)).symm
    have c2 : h2.choose = b := (CompiledLetter.odd.inj (ρ.letter_injective h2.choose_spec)).symm
    unfold qSecStrand
    rw [dite_eq_left_of_eq_true (eq_true h1), dite_eq_left_of_eq_true (eq_true h2), c1, c2]
    have h4 : multIdx b < sOf ρ (ρ.letter (.odd b)) := by rw [sOf_odd ρ]; cases b <;> simp [multIdx]
    have h4' : multIdx (!b) < sOf ρ (ρ.letter (CompiledLetter.dualL (.odd b))) := by
      show multIdx (!b) < sOf ρ (ρ.letter (.odd (!b))); rw [sOf_odd ρ]; cases b <;> simp [multIdx]
    have hs : strandAt (relPartner ρ (sOf_dualL ρ) crd (.odd b) c) (multIdx (!b)) =
        (strandAt c (multIdx b)).map (jinv crd) := by
      unfold strandAt relPartner
      rw [dite_eq_left_of_eq_true (eq_true h4'), dite_eq_left_of_eq_true (eq_true h4), Option.map_some,
        Equiv.symm_apply_apply]
      rw [show cupRevIdx ρ (sOf ρ) (sOf_dualL ρ) (.odd b) ⟨multIdx (!b), h4'⟩ = ⟨multIdx b, h4⟩ from
        Fin.ext (cupRevIdx_multIdx (ρ := ρ) b ⟨multIdx (!b), h4'⟩ rfl)]
    rw [hs]
    cases strandAt c (multIdx b) with
    | none => rfl
    | some v =>
      simp only [Option.map_some]
      exact code_jinv crd _ 0 v
  | even =>
    have h1 : ¬ ∃ b', ρ.letter (CompiledLetter.dualL (.even : CompiledLetter N)) = ρ.letter (.odd b') := by
      rintro ⟨b', h⟩; cases ρ.letter_injective h
    have h2 : ¬ ∃ b', ρ.letter (.even : CompiledLetter N) = ρ.letter (.odd b') := by
      rintro ⟨b', h⟩; cases ρ.letter_injective h
    unfold qSecStrand
    rw [dite_eq_right_of_eq_false (eq_false h1), dite_eq_right_of_eq_false (eq_false h2)]
  | line r o =>
    have h1 : ¬ ∃ b', ρ.letter (CompiledLetter.dualL (.line r o : CompiledLetter N)) = ρ.letter (.odd b') := by
      rintro ⟨b', h⟩; cases ρ.letter_injective h
    have h2 : ¬ ∃ b', ρ.letter (.line r o : CompiledLetter N) = ρ.letter (.odd b') := by
      rintro ⟨b', h⟩; cases ρ.letter_injective h
    unfold qSecStrand
    rw [dite_eq_right_of_eq_false (eq_false h1), dite_eq_right_of_eq_false (eq_false h2)]

open Classical in
/-- The strand-local sector vanishes off the typed `X` and its dual. -/
theorem qSecStrand_eq_zero {Gq : Type} {sd : ℕ} (crd : Gq × Fin (qCodeN σ' P G' Blk B K) ↪ Fin sd)
    (y : Fin T.letters) (c : Fin (sd ^ sOf ρ y)) (hy : ¬ QIsX ρ y) :
    qSecStrand (ρ := ρ) (σ' := σ') (P := P) (G' := G') (Blk := Blk) (B := B) (Mq := Mq) crd y c = 0 := by
  unfold qSecStrand
  exact dite_eq_right_of_eq_false (eq_false hy)

end Gauge

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
