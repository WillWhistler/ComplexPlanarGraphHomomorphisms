module

public import SymPlGH.Core.ProbeCopyBlocks
public import SymPlGH.Core.SuccessivePassageUnitarity

/-!
# Reflection and the unit read of a two-probe exchange

The two COPY product laws give Hermitian blocks in both
directions of the exchange. These imply reflection of the
four probe labels. The two unit flips then also give their
counit reads, including for the genuine adjoint.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CopyPartition

open scoped Matrix Classical

variable {P Q : Type*} [Fintype P] [Fintype Q] [DecidableEq P] [DecidableEq Q]

omit [Fintype P] [Fintype Q] [DecidableEq P] [DecidableEq Q] in
/-- Read the second probe as the moving label in the same
exchange, by exchanging the two matrix indices at each cut. -/
def secondProbeExchange (C : Matrix (Q×P) (P×Q) ℂ) : Matrix (P×Q) (Q×P) ℂ :=
  C.submatrix (Equiv.prodComm P Q) (Equiv.prodComm Q P)

omit [Fintype P] [Fintype Q] [DecidableEq P] [DecidableEq Q] in
/-- Hermitian passage blocks give the probe exchange reflection. -/
theorem probeExchange_reflection_of_hermitian
    (C : Matrix (Q×P) (P×Q) ℂ)
    (first : ∀ v a, (passageBlock C v a).IsHermitian)
    (second : ∀ u b, (passageBlock (secondProbeExchange C) u b).IsHermitian)
    (p : Q×P) (q : P×Q) : C p q = C q.swap p.swap := by
  obtain ⟨u,v⟩ := p
  obtain ⟨a,b⟩ := q
  have one : star (C (b,v) (a,u)) = C (u,v) (a,b) :=
    congrFun (congrFun (first v a) u) b
  have two : star (C (b,a) (v,u)) = C (b,v) (a,u) :=
    congrFun (congrFun (second b u) v) a
  rw [← one,← two,star_star]
  rfl

/-- The two COPY naturalities and unitarity give reflection of
the four ports of the exchange. -/
theorem probeExchange_reflection
    (C : Matrix (Q×P) (P×Q) ℂ) (iso : Cᴴ*C=1) (coiso : C*Cᴴ=1)
    (first : MatrixPassNatural (successiveCablePassage C C) C (coordinateCopy (C := P))ᴴ)
    (second : MatrixPassNatural (successiveCablePassage (secondProbeExchange C) (secondProbeExchange C))
      (secondProbeExchange C) (coordinateCopy (C := Q))ᴴ) :
    ∀ (p : Q×P) (q : P×Q), C p q = C q.swap p.swap := by
  have other := (reindexPassage_unitary (Equiv.prodComm P Q) (Equiv.prodComm Q P) C iso coiso).2
  exact probeExchange_reflection_of_hermitian C
    (fun v a => (passageBlock_projection_of_copyNatural C coiso first v a).1)
    (fun u b => (passageBlock_projection_of_copyNatural _ other second u b).1)

/-- The unit vector of either coordinate COPY passes the
other probe in the original typed order. -/
structure ProbeExchangeUnits (C : Matrix (Q×P) (P×Q) ℂ) : Prop where
  first : ∀ (u : Q) (v : P) (b : Q), (∑ a, C (u,v) (a,b)) = if u = b then 1 else 0
  second : ∀ (u : Q) (v a : P), (∑ b, C (u,v) (a,b)) = if v = a then 1 else 0

variable {C : Matrix (Q×P) (P×Q) ℂ}

/-- For probe exchange units, summing `C ((u, v), (a, b))` over `u` gives one when `a = v` and zero
    otherwise. -/
theorem ProbeExchangeUnits.counit_first (unit : ProbeExchangeUnits C)
    (reflect : ∀ (p : Q×P) (q : P×Q), C p q = C q.swap p.swap)
    (v a : P) (b : Q) : (∑ u, C (u,v) (a,b)) = if a = v then 1 else 0 := by
  calc
    _ = ∑ u, C (b,a) (v,u) := Finset.sum_congr rfl fun u _ => reflect (u,v) (a,b)
    _ = _ := unit.second b a v

/-- Summing the exchange unit over its second output gives the indicator of `b = u`. -/
theorem ProbeExchangeUnits.counit_second (unit : ProbeExchangeUnits C)
    (reflect : ∀ (p : Q×P) (q : P×Q), C p q = C q.swap p.swap)
    (u : Q) (a : P) (b : Q) : (∑ v, C (u,v) (a,b)) = if b = u then 1 else 0 := by
  calc
    _ = ∑ v, C (b,a) (v,u) := Finset.sum_congr rfl fun v _ => reflect (u,v) (a,b)
    _ = _ := unit.first b a u

/-- The genuine adjoint has the two unit flips in reversed
probe types. -/
theorem ProbeExchangeUnits.adjoint (unit : ProbeExchangeUnits C)
    (reflect : ∀ (p : Q×P) (q : P×Q), C p q = C q.swap p.swap) :
    ProbeExchangeUnits Cᴴ := by
  constructor
  · intro u v b
    simp only [Matrix.conjTranspose_apply,← star_sum,unit.counit_first reflect,apply_ite,star_one,star_zero]
    by_cases h : u = b <;> simp [h]
  · intro u v a
    simp only [Matrix.conjTranspose_apply,← star_sum,unit.counit_second reflect,apply_ite,star_one,star_zero]
    by_cases h : v = a <;> simp [h]

/-- The full coordinate unit passes the pair of outer rails. -/
theorem ProbeExchangeUnits.sum_input (unit : ProbeExchangeUnits C) (p : Q×P) :
    ∑ q, C p q = 1 := by
  obtain ⟨u,v⟩ := p
  rw [Fintype.sum_prod_type]
  simp [unit.second]

/-- The corresponding sum on the output rails is also one. -/
theorem ProbeExchangeUnits.sum_output (unit : ProbeExchangeUnits C)
    (reflect : ∀ (p : Q×P) (q : P×Q), C p q = C q.swap p.swap) (q : P×Q) :
    ∑ p, C p q = 1 := by
  obtain ⟨a,b⟩ := q
  rw [Fintype.sum_prod_type]
  simp [unit.counit_second reflect]

end SymPlGH.CopyPartition
