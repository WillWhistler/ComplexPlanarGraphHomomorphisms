module

public import SymPlGH.Problem.Marked.MarkedCupInsertion
public import SymPlGH.Problem.Native.NativeMatrixHostProduct
public import SymPlGH.Problem.Marked.MarkedOperatorCup
public import SymPlGH.Problem.Marked.MarkedUniformOperators
public import SymPlGH.Problem.Marked.MarkedChartSewing
public import SymPlGH.Core.PartialTraceIsometricSupport

/-!
# Close a neutral exterior site of a charged host

Bend the neutral identity and insert its two legs after the
host. One leg is a spectator while the other is closed against
the genuine cap. All retained host currents keep their labels.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.MarkedRectangularOperator

open SymPlGH Matrix
open scoped Matrix Classical Kronecker

variable {l r a : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {host : Fin a → Bool} {p : Fin a → R.PortCurrent} {side : Bool}

local notation "Colour" => Fin l ⊕ Fin r
local notation "site" => (fun _ : Fin 1 => side)
local notation "zero" => (fun _ : Fin 1 => (0 : R.PortCurrent))

private theorem appendEmpty {n : ℕ} {S : Type} (x : Fin n → S) (y : Fin 0 → S) :
    Fin.append x y = x := by
  have eq : y = Fin.elim0 := funext fun i => i.elim0
  rw [eq, Fin.append_elim0]
  rfl

private def exteriorCup (wire : MarkedRectangularOperator R site site zero zero) :
    MarkedRectangularOperator R Fin.elim0 (Fin.append site site) Fin.elim0 (Fin.append zero zero) :=
  wire.bendInput.castWordsAndCurrents rfl rfl rfl
    (congrArg (Fin.append zero) (funext fun _ => neg_zero))

private theorem exteriorCup_table (wire : MarkedRectangularOperator R site site zero zero)
    (u v : Fin 1 → Colour) :
    (exteriorCup wire).table (Fin.append u v) Fin.elim0 = wire.table u v := by
  rw [exteriorCup, table_castWordsAndCurrents]
  have same : v ∘ Fin.rev = v := by funext i; fin_cases i; rfl
  simpa only [same] using wire.table_bendInput v u

private def exteriorCupAfter (Q : MarkedRectangularOperator R host host p p)
    (wire : MarkedRectangularOperator R site site zero zero) :
    MarkedRectangularOperator R host (Fin.append (Fin.append host site) site)
      p (Fin.append (Fin.append p zero) zero) :=
  (Q.insertCupBetween (UniformNeutralMarkedOperator.empty R side) (exteriorCup wire)).castWordsAndCurrents
    (appendEmpty _ _) (congrArg (Fin.append (Fin.append host site)) (appendEmpty _ _))
    (appendEmpty _ _) (congrArg (Fin.append (Fin.append p zero)) (appendEmpty _ _))

private theorem exteriorCupAfter_table (Q : MarkedRectangularOperator R host host p p)
    (wire : MarkedRectangularOperator R site site zero zero)
    (x y : Fin a → Colour) (u v : Fin 1 → Colour) :
    (exteriorCupAfter Q wire).table (Fin.append (Fin.append y u) v) x =
      Q.table y x * wire.table u v := by
  rw [exteriorCupAfter, table_castWordsAndCurrents]
  have raw := Q.table_insertCupBetween (UniformNeutralMarkedOperator.empty R side)
    (exteriorCup wire) x Fin.elim0 y Fin.elim0 u v
  rwa [appendEmpty x, appendEmpty v, UniformNeutralMarkedOperator.table_empty, mul_one, exteriorCup_table] at raw

variable {X I : Type} [Fintype X] [DecidableEq X] [Fintype I] [DecidableEq I]

private def traceCupAfter : Matrix ((X × I) × I) X ℂ :=
  Matrix.of fun p x => ((1 : Matrix X X ℂ) p.1.1 x) * ((1 : Matrix I I ℂ) p.1.2 p.2)

private theorem traceCupAfter_eq_partialTrace (Z : Matrix (X × I) (X × I) ℂ) :
    let C := traceCupAfter (X := X) (I := I)
    Cᴴ * ((Z ⊗ₖ (1 : Matrix I I ℂ)) * C) = traceSecondFactor Z := by
  intro C
  ext x y
  let I₀ := (1 : Matrix I I ℂ)
  have right (u : X × I) (j : I) :
      ((Z ⊗ₖ I₀) * C) (u,j) y = Z u (y,j) := by
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kronecker_apply,
      C, traceCupAfter, Matrix.of_apply, Matrix.one_apply, I₀, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    rw [Finset.sum_comm]
    simp
  change (∑ t : (X × I) × I, star (C t x) * ((Z ⊗ₖ I₀) * C) t y) =
    (∑ i, Z (x,i) (y,i))
  rw [Fintype.sum_prod_type]
  simp only [right]
  simp only [Fintype.sum_prod_type, C, traceCupAfter, Matrix.of_apply, Matrix.one_apply, apply_ite,
    star_one, star_zero, ite_mul, mul_one, mul_zero, one_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [Finset.sum_comm]
  simp

private theorem productChart_apply_append {m n : ℕ} {A B : Type}
    (J : Matrix (Fin m → Colour) A ℂ) (K : Matrix (Fin n → Colour) B ℂ)
    (x : Fin m → Colour) (y : Fin n → Colour) (i : A) (j : B) :
    orderedProductChart J K (Fin.append x y) (i,j) = J x i * K y j := by
  change (J ⊗ₖ K) ((Fin.appendEquiv m n).symm ((Fin.appendEquiv m n) (x,y))) (i,j) = _
  rw [Equiv.symm_apply_apply, Matrix.kronecker_apply]

private theorem exteriorCupAfter_read
    (Q : MarkedRectangularOperator R host host p p) (wire : MarkedRectangularOperator R site site zero zero)
    (embed : P.field.K →+* ℂ) (q w : P.field.K)
    (K : Matrix (Fin a → Colour) X ℂ) (J : Matrix (Fin 1 → Colour) I ℂ)
    (qRead : Q.table.map embed = embed q • (K * Kᴴ))
    (wRead : wire.table.map embed = embed w • (J * Jᴴ))
    (real : ∀ y i, star (J y i) = J y i) :
    (exteriorCupAfter Q wire).table.map embed = embed (q*w) •
      (orderedProductChart (orderedProductChart K J) J * (traceCupAfter (X := X) (I := I)) * Kᴴ) := by
  ext y x
  obtain ⟨⟨lead,v⟩,rfl⟩ := (Fin.appendEquiv (a+1) 1).surjective y
  obtain ⟨⟨y,u⟩,rfl⟩ := (Fin.appendEquiv a 1).surjective lead
  have pin (j : X) :
      (orderedProductChart (orderedProductChart K J) J * (traceCupAfter (X := X) (I := I)))
        (Fin.append (Fin.append y u) v) j = K y j * (J * Jᴴ) u v := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_prod_type]
    simp only [productChart_apply_append, traceCupAfter, Matrix.of_apply, Matrix.one_apply,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    rw [Matrix.mul_apply, Finset.mul_sum, Finset.sum_comm]
    simp [real, mul_assoc]
  change embed ((exteriorCupAfter Q wire).table (Fin.append (Fin.append y u) v) x) = _
  rw [exteriorCupAfter_table, map_mul]
  have qentry := congrFun (congrFun qRead y) x
  have wentry := congrFun (congrFun wRead u) v
  change embed (Q.table y x) = embed q * (K*Kᴴ) y x at qentry
  change embed (wire.table u v) = embed w * (J*Jᴴ) u v at wentry
  rw [qentry, wentry, Matrix.smul_apply, smul_eq_mul, map_mul, mul_mul_mul_comm]
  congr 1
  change (K*Kᴴ) y x * (J*Jᴴ) u v =
    ((orderedProductChart (orderedProductChart K J) J * (traceCupAfter (X := X) (I := I))) * Kᴴ)
      (Fin.append (Fin.append y u) v) x
  conv_lhs => rw [Matrix.mul_apply, Finset.sum_mul]
  conv_rhs => rw [Matrix.mul_apply]; simp only [pin]
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- The fielded last-site trace retains exactly the two host
current words. Each bend of the neutral wire is paid explicitly. -/
theorem exists_markedChargedHostTrace
    (Q : MarkedRectangularOperator R host host p p)
    (wire : MarkedRectangularOperator R site site zero zero)
    (G : MarkedRectangularOperator R (Fin.append host site) (Fin.append host site)
      (Fin.append p zero) (Fin.append p zero))
    (mirror : MarkedMirrorPlacement R) (embed : P.field.K →+* ℂ)
    (conj : P.field.K →+* P.field.K) (compatible : ∀ z, embed (conj z) = star (embed z))
    (edge : ∀ x y, embed (P.block x y ^ (mirror.period-1)) = star (embed (P.block x y)))
    (left : ∀ m x, embed (P.leftFields.get (mirror.leftLabel m) x) = star (embed (P.leftFields.get m x)))
    (right : ∀ m x, embed (P.rightFields.get (mirror.rightLabel m) x) = star (embed (P.rightFields.get m x)))
    (K : Matrix (Fin a → Colour) X ℂ) (J : Matrix (Fin 1 → Colour) I ℂ)
    (kIso : Kᴴ*K = 1) (jIso : Jᴴ*J = 1) (real : ∀ y i, star (J y i) = J y i)
    (Z : Matrix (X × I) (X × I) ℂ) (q w g : P.field.K)
    (qRead : Q.table.map embed = embed q • (K*Kᴴ))
    (wRead : wire.table.map embed = embed w • (J*Jᴴ))
    (gRead : G.table.map embed = embed g •
      (orderedProductChart K J * Z * (orderedProductChart K J)ᴴ)) :
    ∃ T : MarkedRectangularOperator R host host p p,
      T.table.map embed = embed (conj (q*w) * ((g*w)*(q*w))) • (K * traceSecondFactor Z * Kᴴ) := by
  let C := traceCupAfter (X := X) (I := I)
  let big := orderedProductChart (orderedProductChart K J) J
  let start := exteriorCupAfter Q wire
  let T := (start.series (G.parallel wire)).series (start.adjoint mirror)
  have begin := exteriorCupAfter_read Q wire embed q w K J qRead wRead real
  have finish : (start.adjoint mirror).table.map embed =
      embed (conj (q*w)) • (K * Cᴴ * bigᴴ) := by
    rw [start.table_map_adjoint mirror embed edge left right, begin]
    change (embed (q*w) • (big * C * Kᴴ))ᴴ = _
    rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, ← compatible, Matrix.mul_assoc]
  have middle := table_map_parallel_supported G wire embed (orderedProductChart K J)
    (orderedProductChart K J) J J Z (1 : Matrix I I ℂ) g w gRead
    (by simpa only [Matrix.mul_one] using wRead)
  have iso := orderedProductChart_isometry (orderedProductChart K J) J
    (orderedProductChart_isometry K J kIso jIso) jIso
  have first := table_map_series_supported start (G.parallel wire) embed K big big
    C (Z ⊗ₖ (1 : Matrix I I ℂ)) (q*w) (g*w) iso begin middle
  have whole := table_map_series_supported (start.series (G.parallel wire)) (start.adjoint mirror)
    embed K big K ((Z ⊗ₖ (1 : Matrix I I ℂ)) * C) Cᴴ ((g*w)*(q*w)) (conj (q*w)) iso first finish
  rw [show Cᴴ * ((Z ⊗ₖ (1 : Matrix I I ℂ)) * C) = traceSecondFactor Z from traceCupAfter_eq_partialTrace Z] at whole
  exact ⟨T,whole⟩

end SymPlGH.TwoSorted.MarkedRectangularOperator
