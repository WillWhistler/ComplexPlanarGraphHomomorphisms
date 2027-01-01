module

public import SymPlGH.Evaluation.Ordinary.Record.RolesLines

/-!
# The presented role matrices in coordinates

See Section 17. The entries of the
presented matrix of each role (`presentedRole`) on right-nested words of one or two letters: sums
over the classes of products of class vectors and line vectors (`presentedRole_exch_apply`, …).
In physical coordinates they are the entries of the physical coupons (`physRole_exch`, …), with the
class vectors `e_C` on the strand, `j e_C` and `jᵛ e_C` on the pair, and the field states of the
lines. A matrix on right-nested words is passed by a projection when its flattening is
(`projPasses_reindex`): the unitors are generated.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open SymPlGH.Evaluation.Parity SymPlGH.Evaluation.Structural SymPlGH.Decision.Spaces Word
open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Ordinary SymPlGH.Geometry
open PlanarCounting.Statement SymPlGH.GHStatement
open OrderedCoordinateMatrix Matrix

section Generic

variable {N : ℕ} {W : Type} {L : ExactFieldPresentation} {T : TypedRecordTables L}
  {ρ : CompiledRoles T N W} {dim : Fin T.letters → ℕ} {n : ℕ} (cc : ClassCoords ρ (𝕜 := ℂ) dim n)
  (U : Fin n → Fin n → ℂ) (wt : LineLetter N → Fin n → ℂ)

open CompiledLetter

/-- Entrywise formula for the presented exchange role. -/
theorem presentedRole_exch_apply (ℓ : LineLetter N) (o : Bool) (z₁ : Fin (dim (ρ.letter (odd o))))
    (z₂ : Fin (dim (ρ.letter (ofLine ℓ)))) (x₁ : Fin (dim (ρ.letter (ofLine ℓ))))
    (x₂ : Fin (dim (ρ.letter (odd o)))) :
    presentedRole cc U wt (.exch ℓ o) (z₁, (z₂, ())) (x₁, (x₂, ())) =
      ∑ C, cc.sort (odd o) C z₁ * (cc.line ℓ z₂ * 1) * star (cc.line ℓ x₁ * (cc.sort (odd o) C x₂ * 1)) := by
  simp only [presentedRole, ketBra]
  refine Finset.sum_congr rfl fun C _ => ?_
  show wordVec cc [odd o, ofLine ℓ] [ρ.letter (odd o), ρ.letter (ofLine ℓ)] [C] (z₁, (z₂, ())) *
    star (wordVec cc [ofLine ℓ, odd o] [ρ.letter (ofLine ℓ), ρ.letter (odd o)] [C] (x₁, (x₂, ()))) = _
  rw [wordVec_cons, wordVec_cons, wordVec_cons, wordVec_cons]
  rfl

/-- Entrywise formula for the presented split role. -/
theorem presentedRole_split_apply (o : Bool) (z₁ : Fin (dim (ρ.letter (odd o))))
    (z₂ : Fin (dim (ρ.letter even))) (x₁ : Fin (dim (ρ.letter (odd o)))) :
    presentedRole cc U wt (.split o) (z₁, (z₂, ())) (x₁, ()) =
      ∑ C, cc.sort (odd o) C z₁ * (cc.sort even C z₂ * 1) * star (cc.sort (odd o) C x₁ * 1) := by
  simp only [presentedRole, ketBra]
  refine Finset.sum_congr rfl fun C _ => ?_
  show wordVec cc [odd o, even] [ρ.letter (odd o), ρ.letter even] [C, C] (z₁, (z₂, ())) *
    star (wordVec cc [odd o] [ρ.letter (odd o)] [C] (x₁, ())) = _
  rw [wordVec_cons, wordVec_cons, wordVec_cons]
  rfl

/-- Entrywise formula for the presented cup role. -/
theorem presentedRole_cup_apply (o : Bool) (z₁ : Fin (dim (ρ.letter (odd o))))
    (z₂ : Fin (dim (ρ.letter (odd (!o))))) (x₁ : Fin (dim (ρ.letter even))) :
    presentedRole cc U wt (.cup o) (z₁, (z₂, ())) (x₁, ()) =
      ∑ C, cc.sort (odd o) C z₁ * (cc.sort (odd (!o)) C z₂ * 1) * star (cc.sort even C x₁ * 1) := by
  simp only [presentedRole, ketBra]
  refine Finset.sum_congr rfl fun C _ => ?_
  show wordVec cc [odd o, odd (!o)] [ρ.letter (odd o), ρ.letter (odd (!o))] [C, C] (z₁, (z₂, ())) *
    star (wordVec cc [even] [ρ.letter even] [C] (x₁, ())) = _
  rw [wordVec_cons, wordVec_cons, wordVec_cons]
  rfl

/-- Entrywise formula for the presented edge role. -/
theorem presentedRole_edge_apply (o : Bool) (z₁ x₁ : Fin (dim (ρ.letter (odd o)))) :
    presentedRole cc U wt (.edge o) (z₁, ()) (x₁, ()) =
      ∑ C, (∑ D, U D C * (cc.sort (odd o) D z₁ * 1)) * star (cc.sort (odd o) C x₁ * 1) := by
  simp only [presentedRole, ketBra]
  refine Finset.sum_congr rfl fun C _ => congrArg₂ (· * ·) ?_ ?_
  · erw [Finset.sum_apply]
    refine Finset.sum_congr rfl fun D _ => ?_
    rw [Pi.smul_apply, smul_eq_mul]
    show U D C * wordVec cc [odd o] [ρ.letter (odd o)] [D] (z₁, ()) = _
    rw [wordVec_cons]
    rfl
  · show star (wordVec cc [odd o] [ρ.letter (odd o)] [C] (x₁, ())) = _
    rw [wordVec_cons]
    rfl

/-- Entrywise formula for the presented cap role. -/
theorem presentedRole_cap_apply (o : Bool) (u : Unit) (x₁ : Fin (dim (ρ.letter (odd o))))
    (x₂ : Fin (dim (ρ.letter (odd (!o))))) :
    presentedRole cc U wt (.cap o) u (x₁, (x₂, ())) =
      ∑ p : Fin n × Fin n, (if p.1 = p.2 then (1 : ℂ) else 0) *
        star (cc.sort (odd o) p.1 x₁ * (cc.sort (odd (!o)) p.2 x₂ * 1)) := by
  simp only [presentedRole, ketBra]
  refine Finset.sum_congr rfl fun p _ => ?_
  show _ * star (wordVec cc [odd o, odd (!o)] [ρ.letter (odd o), ρ.letter (odd (!o))] [p.1, p.2]
    (x₁, (x₂, ()))) = _
  rw [wordVec_cons, wordVec_cons]
  rfl

/-- Entrywise formula for the presented even field role. -/
theorem presentedRole_evenField_apply (r : Fin N) (z₁ : Fin (dim (ρ.letter even)))
    (x₁ : Fin (dim (ρ.letter (line r false)))) (x₂ : Fin (dim (ρ.letter even))) :
    presentedRole cc U wt (.evenField r) (z₁, ()) (x₁, (x₂, ())) =
      ∑ C, wt (r, false) C * (cc.sort even C z₁ * 1) *
        star (cc.line (r, false) x₁ * (cc.sort even C x₂ * 1)) := by
  simp only [presentedRole, ketBra, Pi.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun C _ => ?_
  show wt (r, false) C * wordVec cc [even] [ρ.letter even] [C] (z₁, ()) *
    star (wordVec cc [line r false, even] [ρ.letter (line r false), ρ.letter even] [C] (x₁, (x₂, ()))) = _
  rw [wordVec_cons, wordVec_cons, wordVec_cons]
  rfl

/-- Entrywise formula for the presented odd field role. -/
theorem presentedRole_oddField_apply (r : Fin N) (o : Bool) (z₁ : Fin (dim (ρ.letter (odd o))))
    (x₁ : Fin (dim (ρ.letter (line r (!o))))) (x₂ : Fin (dim (ρ.letter even))) :
    presentedRole cc U wt (.oddField r o) (z₁, ()) (x₁, (x₂, ())) =
      ∑ C, wt (r, !o) C * (cc.sort (odd o) C z₁ * 1) *
        star (cc.line (r, !o) x₁ * (cc.sort even C x₂ * 1)) := by
  simp only [presentedRole, ketBra, Pi.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun C _ => ?_
  show wt (r, !o) C * wordVec cc [odd o] [ρ.letter (odd o)] [C] (z₁, ()) *
    star (wordVec cc [line r (!o), even] [ρ.letter (line r (!o)), ρ.letter even] [C] (x₁, (x₂, ()))) = _
  rw [wordVec_cons, wordVec_cons, wordVec_cons]
  rfl

/-- Entrywise formula for the presented odd leaf role. -/
theorem presentedRole_oddLeaf_apply (r : Fin N) (o : Bool) (u : Unit)
    (x₁ : Fin (dim (ρ.letter (line r o)))) (x₂ : Fin (dim (ρ.letter (odd o)))) :
    presentedRole cc U wt (.oddLeaf r o) u (x₁, (x₂, ())) =
      ∑ C, wt (r, o) C * star (cc.line (r, o) x₁ * (cc.sort (odd o) C x₂ * 1)) := by
  simp only [presentedRole, ketBra]
  refine Finset.sum_congr rfl fun C _ => ?_
  show wt (r, o) C * star (wordVec cc [line r o, odd o] [ρ.letter (line r o), ρ.letter (odd o)] [C]
    (x₁, (x₂, ()))) = _
  rw [wordVec_cons, wordVec_cons]
  rfl

end Generic

end SymPlGH.Evaluation.Ordinary.TypedRecord

namespace SymPlGH.Evaluation.Ordinary

open SymPlGH.Evaluation.Parity SymPlGH.Evaluation.Structural SymPlGH.Decision.Spaces Word
open OrderedCoordinateMatrix Matrix

variable {n : ℕ} {D : TriangleData n} {PK E : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ}

/-- **A projection passing the generated maps passes every reindexing of a map it passes by
generated permutations.** -/
theorem projPasses_reindex
    (hgen : ∀ {X Y : Word Unit} {g : Matrix (cI D PK Y) (cI D PK X) ℂ},
      g ∈ (codeAlphabet D PK).homSpan X Y → ProjPasses D PK E g)
    {X Y X' Y' : Word Unit} (eX : cI D PK X' ≃ cI D PK X) (eY : cI D PK Y' ≃ cI D PK Y)
    (hX : ofEquiv eX ∈ (codeAlphabet D PK).homSpan X' X)
    (hY : ofEquiv eY.symm ∈ (codeAlphabet D PK).homSpan Y Y')
    {g : Matrix (cI D PK Y) (cI D PK X) ℂ} (hg : ProjPasses D PK E g) :
    ProjPasses D PK E (Matrix.of fun y x => g (eY y) (eX x)) := by
  have h := ((hgen hX).comp hg).comp (hgen hY)
  have e : (Matrix.of fun y x => g (eY y) (eX x)) = ofEquiv eY.symm * (g * ofEquiv eX) := by
    ext y x
    rw [ofEquiv_mul_apply, mul_ofEquiv_apply', Equiv.symm_symm]
    rfl
  rw [e]
  exact h

/-- The right unitor of a word is generated. -/
theorem unitR_mem_code (A : Word Unit) :
    ofEquiv (Equiv.prodUnique (cI D PK A) Unit) ∈ (codeAlphabet D PK).homSpan (.tensor A .empty) A :=
  (codeAlphabet D PK).read_mem (.unitR A)

/-- The right unitor inside a word of two letters is generated. -/
theorem unitR₂_mem_code (A B : Word Unit) :
    ofEquiv ((Equiv.refl (cI D PK A)).prodCongr (Equiv.prodUnique (cI D PK B) Unit)) ∈
      (codeAlphabet D PK).homSpan (.tensor A (.tensor B .empty)) (.tensor A B) :=
  (codeAlphabet D PK).ofEquiv_mem_prod ((codeAlphabet D PK).ofEquiv_refl_mem A) (unitR_mem_code B)

end SymPlGH.Evaluation.Ordinary
