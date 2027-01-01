module

public import SymPlGH.Paper.Section14PlusSideChainCoded
public import SymPlGH.Paper.Section14PlusDenBimodule
public import SymPlGH.Paper.Section14PlusRotDenRegroupLaws

/-!
# Moves of expressions with codes at every lift (proof of Lemma 14.36, with Lemma 14.43)

For the data of the summed terms with the reader laws (`PTData.ReaderLaws`: the product law of the passages, the
readers right-linear and commuting with the left action), an expression with codes at every lift is
**right-linear** (`CodedE.RL`) when its summed term at the unit is right-linear at every lift, and **commutes with the
left action** (`CodedE.LC`) when its summed term does at every lift. Readers with any prescribed code, parts with no
prescribed code, composites and tensor products are right-linear; readers, identities and composites commute with the
left action, and so do tensor products whose second arm keeps the permutation of its words.

* `alike_bimod`: (6b) a right-linear first arm moves before a second arm commuting with the left action and keeping
  the permutation of its words;
* `alike_idW_tensor_idW`, `alike_tensor_idW_nil`, `alike_idW_nil_tensor`: identities;
* `CodedE.compC`: a composite along an equality of the middle words, with `alike_compC`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Record.RecordDatum
open scoped BigOperators Kronecker

attribute [local instance] Classical.propDecidable
attribute [local instance] PTData.grp

variable {n : ℕ} {S : CouponSignature n} {d : ℕ} {Dt : PTData S d}

/-- A reader whose prescribed code is not a slot of its letter has summed term zero. -/
theorem partDen_read_of_not_slot (ρ : Dt.H) (a : Fin n) (c : ℕ → Option (Fin d)) (y : Fin d) (h1 : c 1 = some y)
    (hy : ∀ i : Fin (Dt.readers a), Expr.readerLetter Dt.hr i ≠ y) : Dt.den ρ (Expr.read a) c = 0 := by
  unfold PTData.den partDen partTerm
  have hz : ∀ ℓ : Expr.Labels Dt.R.Perms Dt.readers (Expr.read (S := S) a),
      ¬ PAgrees Dt.code Dt.hr c (Expr.read a) ℓ := by
    intro ℓ hℓ
    have := hℓ 1 y h1
    simp only [Expr.encode, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at this
    exact hy _ this
  simp only [hz, ↓reduceIte, Finset.sum_const_zero]
  ext p q
  simp [atUnit]

/-- **The reader laws of the data** (Lemma 13.19, Lemma 13.25): the passages satisfy the product law, and the readers
are right-linear for the passage of their letter and commute with the left action. -/
structure PTData.ReaderLaws (Dt : PTData S d) : Prop where
  passLeft : ∀ l a, (Dt.P l a).PassLeft (Dt.R.regAlgebra Dt.laws)
  read_rightLin : ∀ l a i, RightLin (Dt.R.regAlgebra Dt.laws) (wordPassageAt Dt.σ Dt.P [a] l)
    (wordPassageAt Dt.σ Dt.P [a] l) (Dt.Θ l a i)
  read_leftComm : ∀ l a i, DenLeftComm Dt.laws (Dt.Θ l a i)

namespace CodedE

/-- **Right-linear at every lift.** -/
def RL {u v : List (Fin n)} (x : CodedE Dt u v) : Prop :=
  ∀ ρ, DenRightLin Dt.R Dt.laws Dt.dim Dt.σ Dt.P Dt.mat Dt.B Dt.Θ Dt.code Dt.hr ρ x.e (x.c ρ)

/-- **Commuting with the left action at every lift.** -/
def LC {u v : List (Fin n)} (x : CodedE Dt u v) : Prop := ∀ ρ, DenLeftComm Dt.laws (x.den ρ)

theorem RL.comp {u v w : List (Fin n)} {x : CodedE Dt u v} {y : CodedE Dt v w} (hx : x.RL) (hy : y.RL) :
    (x.comp y).RL := fun ρ => by
  have hc : (x.comp y).c ρ = nodeCodes (Expr.arity x.e) (x.c ρ) (y.c ρ) := rfl
  refine denRightLin_comp Dt.R Dt.laws Dt.dim Dt.σ Dt.P Dt.mat Dt.B Dt.Θ Dt.code Dt.hr Dt.complete ρ x.e y.e _ rfl
    ?_ ?_
  · rw [hc, cArmL_nodeCodes x.e rfl, cutCodes_of_ge (x.cut ρ)]
    exact hx ρ
  · rw [hc, cArmR_nodeCodes x.e rfl]
    exact hy ρ

theorem RL.tensor (hB : Dt.ReaderLaws) {u v u' v' : List (Fin n)} {x : CodedE Dt u v} {y : CodedE Dt u' v'}
    (hx : x.RL) (hy : y.RL) : (x.tensor y).RL := fun ρ => by
  have hc : (x.tensor y).c ρ = nodeCodes (Expr.arity x.e) (x.c (leftLift Dt.σ v' ρ)) (y.c ρ) := rfl
  refine denRightLin_tensor Dt.R Dt.laws Dt.dim Dt.σ Dt.P Dt.mat Dt.B Dt.Θ Dt.code Dt.hr Dt.complete hB.passLeft ρ
    x.e y.e _ rfl ?_ ?_
  · rw [hc, cArmL_nodeCodes x.e rfl, cutCodes_of_ge (x.cut _)]
    exact hx _
  · rw [hc, cArmR_nodeCodes x.e rfl]
    exact hy ρ

theorem RL.free {u v : List (Fin n)} (e : Expr S u v) : (free (Dt := Dt) e).RL := fun ρ =>
  denRightLin_free Dt.R Dt.laws Dt.dim Dt.σ Dt.P Dt.mat Dt.B Dt.Θ Dt.code Dt.hr Dt.complete Dt.readers_complete ρ e

theorem RL.idW (w : List (Fin n)) : (idW (Dt := Dt) w).RL := RL.free _

theorem rdC_none (a : Fin n) : rdC (Dt := Dt) a none = free (Expr.read a) := by
  unfold rdC free
  congr 1
  funext ρ j
  split_ifs <;> rfl

theorem RL.rdC (hB : Dt.ReaderLaws) (a : Fin n) (o : Option (Fin d)) : (CodedE.rdC (Dt := Dt) a o).RL := by
  rcases o with _ | y
  · rw [rdC_none]
    exact RL.free _
  · intro ρ
    by_cases hy : ∃ i : Fin (Dt.readers a), Expr.readerLetter Dt.hr i = y
    · obtain ⟨i, rfl⟩ := hy
      exact denRightLin_read Dt.R Dt.laws Dt.dim Dt.σ Dt.P Dt.mat Dt.B Dt.Θ Dt.code Dt.hr Dt.complete
        hB.read_rightLin ρ a i _ rfl rfl (fun j hj => by show (if j = 1 then _ else none) = none; rw [if_neg (by omega)])
    · push Not at hy
      unfold DenRightLin
      have h0 := partDen_read_of_not_slot (Dt := Dt) ρ a ((CodedE.rdC (Dt := Dt) a (some y)).c ρ) y rfl hy
      unfold PTData.den at h0
      rw [show (CodedE.rdC (Dt := Dt) a (some y)).e = Expr.read a from rfl, h0]
      intro z
      rw [Matrix.zero_mul, Matrix.mul_zero]

theorem LC.comp {u v w : List (Fin n)} {x : CodedE Dt u v} {y : CodedE Dt v w} (hx : x.LC) (hy : y.LC) :
    (x.comp y).LC := fun ρ => by
  rw [den_comp]
  exact DenLeftComm.mul Dt.R Dt.laws (hy ρ) (hx ρ)

theorem LC.tensor (hB : Dt.ReaderLaws) {u v u' v' : List (Fin n)} {x : CodedE Dt u v} {y : CodedE Dt u' v'}
    (hperm : wordPerm Dt.σ u' = wordPerm Dt.σ v') (hx : x.LC) (hy : y.LC) : (x.tensor y).LC := fun ρ => by
  have hc : (x.tensor y).c ρ = nodeCodes (Expr.arity x.e) (x.c (leftLift Dt.σ v' ρ)) (y.c ρ) := rfl
  unfold den
  refine denLeftComm_tensor Dt.R Dt.laws Dt.dim Dt.σ Dt.P Dt.mat Dt.B Dt.Θ Dt.code Dt.hr Dt.complete hB.passLeft ρ
    x.e y.e _ rfl hperm ?_ ?_
  · rw [hc, cArmL_nodeCodes x.e rfl, cutCodes_of_ge (x.cut _)]
    exact hx _
  · rw [hc, cArmR_nodeCodes x.e rfl]
    exact hy ρ

theorem LC.idW (w : List (Fin n)) : (idW (Dt := Dt) w).LC := fun ρ => by
  rw [den_idW]
  exact denLeftComm_one Dt.R Dt.laws

theorem LC.rdC (hB : Dt.ReaderLaws) (a : Fin n) (o : Option (Fin d)) : (CodedE.rdC (Dt := Dt) a o).LC := by
  rcases o with _ | y
  · intro ρ
    rw [rdC_none, den_free]
    rw [show Expr.value Dt.dim Dt.mat (Expr.read (S := S) a) = 1 from rfl, conjugate_one]
    exact denLeftComm_one Dt.R Dt.laws
  · intro ρ
    by_cases hy : ∃ i : Fin (Dt.readers a), Expr.readerLetter Dt.hr i = y
    · obtain ⟨i, rfl⟩ := hy
      exact denLeftComm_read Dt.R Dt.laws Dt.dim Dt.σ Dt.P Dt.mat Dt.B Dt.Θ Dt.code Dt.hr Dt.complete
        hB.read_leftComm ρ a i _ rfl rfl (fun j hj => by show (if j = 1 then _ else none) = none; rw [if_neg (by omega)])
    · push Not at hy
      unfold den
      rw [show (CodedE.rdC (Dt := Dt) a (some y)).e = Expr.read a from rfl,
        partDen_read_of_not_slot (Dt := Dt) ρ a ((CodedE.rdC (Dt := Dt) a (some y)).c ρ) y rfl hy]
      exact denLeftComm_zero Dt.R Dt.laws

theorem LC.of_alike {u v u' v' : List (Fin n)} {x : CodedE Dt u v} {y : CodedE Dt u' v'} (h : x.Alike y)
    (hx : x.LC) : y.LC := by
  obtain ⟨rfl, rfl, hd⟩ := h
  intro ρ
  rw [← eq_of_heq (hd ρ)]
  exact hx ρ

/-- **(6b) for bimodule parts**: a right-linear first arm moves before a second arm commuting with the left action and
keeping the permutation of its words. -/
theorem alike_bimod {u v u' v' : List (Fin n)} (x : CodedE Dt u v) (y : CodedE Dt u' v') (hx : x.RL) (hy : y.LC)
    (hperm : wordPerm Dt.σ u' = wordPerm Dt.σ v') :
    (x.tensor y).Alike ((x.tensor (idW u')).comp ((idW v).tensor y)) :=
  alike_of_den fun ρ => by
    have hl : leftLift Dt.σ v' ρ = leftLift Dt.σ u' ρ := by simp [leftLift, hperm]
    have h := partDen_tensor_comm_left_bimod Dt.R Dt.laws Dt.dim Dt.σ Dt.P Dt.mat Dt.B Dt.Θ Dt.code Dt.hr
      Dt.complete Dt.readers_complete ρ x.e y.e (x.c (leftLift Dt.σ u' ρ)) (y.c ρ) hperm
      (by rw [cutCodes_of_ge (x.cut _)]; exact hx _) (hy ρ)
    simp only [den, comp, tensor, free, idW, PTData.den, hl]
    exact h

/-! ## Identities -/

theorem alike_idW_tensor_idW (u v : List (Fin n)) :
    ((idW (Dt := Dt) u).tensor (idW v)).Alike (idW (u ++ v)) := by
  unfold idW
  rw [tensor_free]
  refine alike_free _ _ rfl rfl (heq_of_eq ?_)
  show ((1 : Matrix (WordIdx Dt.dim u) (WordIdx Dt.dim u) Dt.L.K) ⊗ₖ
      (1 : Matrix (WordIdx Dt.dim v) (WordIdx Dt.dim v) Dt.L.K)).submatrix (appendEquiv Dt.dim u v)
      (appendEquiv Dt.dim u v) = 1
  rw [Matrix.one_kronecker_one, Matrix.submatrix_one_equiv]

/-- **A composite along an equality of the middle words.** -/
def compC {u v v' w : List (Fin n)} (x : CodedE Dt u v) (y : CodedE Dt v' w) (h : v' = v) : CodedE Dt u w :=
  x.comp (y.cast h rfl)

theorem alike_compC {u v v' w u₁ v₁ w₁ : List (Fin n)} {x : CodedE Dt u v} {y : CodedE Dt v' w} (h : v' = v)
    {x' : CodedE Dt u₁ v₁} {y' : CodedE Dt v₁ w₁} (hx : x.Alike x') (hy : y.Alike y') :
    (x.compC y h).Alike (x'.comp y') :=
  Alike.comp hx ((alike_cast h rfl y).trans hy)


/-- **The identity of the empty word on the left** changes nothing. -/
theorem alike_idW_nil_tensor {u v : List (Fin n)} (y : CodedE Dt u v) : ((idW (Dt := Dt) []).tensor y).Alike y :=
  alike_of_den fun ρ => den_tensor_nil_left Dt ρ (Expr.id []) y.e rfl (y.c ρ)

/-- **The identity of the empty word on the right** changes nothing. -/
theorem alike_tensor_idW_nil {u v : List (Fin n)} (x : CodedE Dt u v) : (x.tensor (idW (Dt := Dt) [])).Alike x := by
  refine ⟨List.append_nil u, List.append_nil v, fun ρ => ?_⟩
  have h := denS_tensor_nil_right Dt ρ x.e (Expr.id []) rfl (x.c ρ)
  rw [cutCodes_of_ge (x.cut ρ)] at h
  have hl : leftLift Dt.σ ([] : List (Fin n)) ρ = ρ := leftLift_nil Dt.σ ρ
  exact (denS_eq_parts Dt (by
    show Dt.denS ρ (Expr.tensor x.e (Expr.id [])) (nodeCodes (Expr.arity x.e) (x.c (leftLift Dt.σ [] ρ)) noCodes) = _
    rw [hl]; exact h)).2.2

/-- **A part with no prescribed code.** -/
def IsFree {u v : List (Fin n)} (x : CodedE Dt u v) : Prop := ∃ e : Expr S u v, x = free e

theorem IsFree.free {u v : List (Fin n)} (e : Expr S u v) : (free (Dt := Dt) e).IsFree := ⟨e, rfl⟩

theorem IsFree.idW (w : List (Fin n)) : (idW (Dt := Dt) w).IsFree := ⟨_, rfl⟩

theorem IsFree.comp {u v w : List (Fin n)} {x : CodedE Dt u v} {y : CodedE Dt v w} (hx : x.IsFree)
    (hy : y.IsFree) : (x.comp y).IsFree := by
  obtain ⟨e, rfl⟩ := hx
  obtain ⟨e', rfl⟩ := hy
  exact ⟨_, comp_free e e'⟩

theorem IsFree.tensor {u v u' v' : List (Fin n)} {x : CodedE Dt u v} {y : CodedE Dt u' v'} (hx : x.IsFree)
    (hy : y.IsFree) : (x.tensor y).IsFree := by
  obtain ⟨e, rfl⟩ := hx
  obtain ⟨e', rfl⟩ := hy
  exact ⟨_, tensor_free e e'⟩

theorem IsFree.cast {u v u' v' : List (Fin n)} {x : CodedE Dt u v} (hu : u = u') (hv : v = v') (hx : x.IsFree) :
    (x.cast hu hv).IsFree := by
  subst hu hv
  exact hx

theorem IsFree.compC {u v v' w : List (Fin n)} {x : CodedE Dt u v} {y : CodedE Dt v' w} (h : v' = v)
    (hx : x.IsFree) (hy : y.IsFree) : (x.compC y h).IsFree :=
  hx.comp (hy.cast h rfl)

/-- **A part with no prescribed code on the left and a part on the right pass each other.** -/
theorem alike_swap_free {u v u' v' : List (Fin n)} {x : CodedE Dt u v} (hx : x.IsFree) (y : CodedE Dt u' v') :
    ((x.tensor (idW u')).comp ((idW v).tensor y)).Alike (((idW u).tensor y).comp (x.tensor (idW v'))) := by
  obtain ⟨e, rfl⟩ := hx
  exact (alike_free_left e y).symm.trans (alike_whisker _ _)

/-- **An identity splits along a concatenation.** -/
theorem alike_idW_append (u v : List (Fin n)) : (idW (Dt := Dt) (u ++ v)).Alike ((idW u).tensor (idW v)) :=
  (alike_idW_tensor_idW u v).symm

end CodedE

end SymPlGH.Paper.Section14Record
