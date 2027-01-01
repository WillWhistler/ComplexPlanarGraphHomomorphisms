module

public import SymPlGH.Evaluation.Odd.Typed.Words
public import SymPlGH.Problem.Marked.MarkedUniformOperators

/-!
# Strands and coherence maps of typed words as marked operators

See Section 44. The identity of a typed word, and its
reassociations and unit insertions, are actual up to a nonzero scalar: they are the matrices
of parallel products of theta wires (`exists_thetaWire`), read with the boundary positions
renumbered.

* `ThetaData R emb`: a period `h` of the block, divisible by both residue moduli, with a
  Hadamard complex reading of the block whose entries have order dividing `h`;
* `exists_wireOp`: every word has a marked operator reading as a nonzero multiple of `1`;
* `exists_assocOp`, `exists_unitLeftOp`, `exists_unitRightOp`: the coherence matrices are
  nonzero multiples of matrices of marked operators.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Typed

open SymPlGH.TwoSorted SymPlGH.Decision.Spaces Word OrderedCoordinateMatrix
open scoped BigOperators Kronecker Matrix

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P}

/-- The data under which every typed strand is a theta wire. -/
structure ThetaData (R : ResiduePalette P) (emb : P.field.K →+* ℂ) where
  period : ℕ
  positive : 0 < period
  leftDiv : R.leftOrder ∣ period
  rightDiv : R.rightOrder ∣ period
  hadamard : Matrix.IsHadamard (fun x y => emb (P.block x y))
  torsion : ∀ x y, emb (P.block x y) ^ period = 1
  colours : 0 < q

/-- Renumber the input positions of a marked operator along an equality of lengths. -/
def castIn {a a' b : ℕ} {u : Fin a → Bool} {v : Fin b → Bool} {p : Fin a → R.PortCurrent}
    {p' : Fin b → R.PortCurrent} (h : a' = a) (G : MarkedRectangularOperator R u v p p') :
    MarkedRectangularOperator R (u ∘ Fin.cast h) v (p ∘ Fin.cast h) p' := by
  subst h
  exact G

/-- The table of a marked operator with its input arity cast is the original table read through the
    cast. -/
theorem table_castIn {a a' b : ℕ} {u : Fin a → Bool} {v : Fin b → Bool} {p : Fin a → R.PortCurrent}
    {p' : Fin b → R.PortCurrent} (h : a' = a) (G : MarkedRectangularOperator R u v p p')
    (y : Fin b → Fin q ⊕ Fin q) (x : Fin a' → Fin q ⊕ Fin q) :
    (castIn h G).table y x = G.table y (x ∘ Fin.cast h.symm) := by
  subst h
  rfl

variable (emb : P.field.K →+* ℂ)

/-- **Strands** (Lemma 15.6): every typed word has a marked operator whose matrix is a nonzero
multiple of the identity. -/
theorem exists_wireOp (T : ThetaData R emb) :
    ∀ W : Word (Letter R), ∃ (G : Op W W) (κ : ℂ), κ ≠ 0 ∧ readTable emb G = κ • 1
  | .empty => by
    refine ⟨(UniformNeutralMarkedOperator.empty R false).castWordsAndCurrents
      (funext fun i => i.elim0) (funext fun i => i.elim0) (funext fun i => i.elim0)
      (funext fun i => i.elim0), 1, one_ne_zero, ?_⟩
    funext y x
    refine (congrArg emb ((congrFun (congrFun (MarkedRectangularOperator.table_castWordsAndCurrents _ _ _ _ _)
      (colours .empty y)) (colours .empty x)).trans
        (UniformNeutralMarkedOperator.table_empty R false _ _))).trans ?_
    simp [Subsingleton.elim y x]
  | .letter a => by
    obtain ⟨G, m, _, read⟩ := exists_thetaWire R emb T.period T.positive T.leftDiv T.rightDiv
      T.hadamard T.torsion a.1 a.2
    refine ⟨G, (q : ℂ) ^ m, pow_ne_zero _ (Nat.cast_ne_zero.mpr T.colours.ne'), ?_⟩
    funext y x
    refine (read (colours (.letter a) y) (colours (.letter a) x)).trans ?_
    have typed : ∀ j, shoreSide (colours (.letter a) y j) = a.1 := fun j => colours_typed _ y j
    split_ifs with hc
    · obtain ⟨_, eq⟩ := hc
      have := colours_injective _ eq
      subst this
      simp
    · by_cases same : y = x
      · subst same
        exact (hc ⟨typed, rfl⟩).elim
      · simp [same]
  | .tensor X Y => by
    obtain ⟨G, κ, κne, readG⟩ := exists_wireOp T X
    obtain ⟨H, μ, μne, readH⟩ := exists_wireOp T Y
    refine ⟨tensorOp G H, κ * μ, mul_ne_zero κne μne, ?_⟩
    rw [readTable_tensorOp, readG, readH, Matrix.smul_kronecker, Matrix.kronecker_smul,
      Matrix.one_kronecker_one, smul_smul]

/-- A renumbering of the positions of a word that carries coordinates along a bijection is a
nonzero multiple of the matrix of a marked operator. -/
theorem exists_reindexOp (T : ThetaData R emb) {W W' : Word (Letter R)} (h : len W = len W')
    (e : Index (fun _ => q) W ≃ Index (fun _ => q) W')
    (hflat : flat W = flat W' ∘ Fin.cast h)
    (hcol : ∀ x, colours W x = colours W' (e x) ∘ Fin.cast h) :
    ∃ (G : Op W W') (c : ℂ), ofEquiv e = c • readTable emb G := by
  obtain ⟨G, κ, κne, read⟩ := exists_wireOp emb T W'
  have hs : shores W' ∘ Fin.cast h = shores W := by
    funext j; simp only [shores, hflat, Function.comp_apply]
  have hc : currents W' ∘ Fin.cast h = currents W := by
    funext j; simp only [currents, hflat, Function.comp_apply]
  refine ⟨(castIn h G).castWordsAndCurrents hs rfl hc rfl, κ⁻¹, ?_⟩
  funext y x
  have key : ((castIn h G).castWordsAndCurrents hs rfl hc rfl).table = (castIn h G).table :=
    MarkedRectangularOperator.table_castWordsAndCurrents _ _ _ _ _
  have entry : readTable emb ((castIn h G).castWordsAndCurrents hs rfl hc rfl) y x =
      readTable emb G y (e x) := by
    show emb (((castIn h G).castWordsAndCurrents hs rfl hc rfl).table (colours W' y) (colours W x)) = _
    rw [key, table_castIn, hcol]
    have cancel : (colours W' (e x) ∘ Fin.cast h) ∘ Fin.cast h.symm = colours W' (e x) := by
      funext j; simp
    rw [cancel]
    rfl
  rw [Matrix.smul_apply, entry, read, Matrix.smul_apply, Matrix.one_apply, ofEquiv_apply, smul_eq_mul,
    smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ κne, one_mul]

/-- The colours of a left-bracketed triple index agree with those of the right-bracketed one up to
    the arity cast. -/
theorem colours_assoc (X Y Z : Word (Letter R)) (i : Index (fun _ => q) X) (j : Index (fun _ => q) Y)
    (k : Index (fun _ => q) Z) :
    colours (.tensor (.tensor X Y) Z) (((i, j), k) : Index (fun _ => q) (.tensor (.tensor X Y) Z)) =
      colours (.tensor X (.tensor Y Z)) ((i, (j, k)) : Index (fun _ => q) (.tensor X (.tensor Y Z))) ∘
        Fin.cast (Nat.add_assoc _ _ _) := by
  rw [colours_tensor, colours_tensor, colours_tensor, colours_tensor]
  exact Fin.append_assoc _ _ _

/-- **The associator** is a nonzero multiple of the matrix of a marked operator. -/
theorem exists_assocOp (T : ThetaData R emb) (X Y Z : Word (Letter R)) :
    ∃ (G : Op (.tensor (.tensor X Y) Z) (.tensor X (.tensor Y Z))) (c : ℂ),
      ofEquiv (Equiv.prodAssoc (Index (fun _ => q) X) (Index (fun _ => q) Y) (Index (fun _ => q) Z)) =
        c • readTable emb G :=
  exists_reindexOp emb T (Nat.add_assoc _ _ _) _ (Fin.append_assoc _ _ _)
    (fun ⟨⟨i, j⟩, k⟩ => colours_assoc X Y Z i j k)

/-- **The left unitor** is a nonzero multiple of the matrix of a marked operator. -/
theorem exists_unitLeftOp (T : ThetaData R emb) (X : Word (Letter R)) :
    ∃ (G : Op (.tensor .empty X) X) (c : ℂ),
      ofEquiv (Equiv.uniqueProd (Index (fun _ => q) X) Unit) = c • readTable emb G := by
  refine exists_reindexOp emb T (Nat.zero_add _) _ (Fin.elim0_append (flat X)) ?_
  rintro ⟨u, i⟩
  rw [colours_tensor]
  have empty : colours (R := R) .empty u = Fin.elim0 := funext fun j => j.elim0
  rw [empty]
  exact Fin.elim0_append (colours X i)

/-- **The right unitor** is a nonzero multiple of the matrix of a marked operator. -/
theorem exists_unitRightOp (T : ThetaData R emb) (X : Word (Letter R)) :
    ∃ (G : Op (.tensor X .empty) X) (c : ℂ),
      ofEquiv (Equiv.prodUnique (Index (fun _ => q) X) Unit) = c • readTable emb G := by
  refine exists_reindexOp emb T (W := .tensor X .empty) (W' := X) (Nat.add_zero _) _
    (Fin.append_elim0 (flat X)) ?_
  rintro ⟨i, u⟩
  rw [colours_tensor]
  have empty : colours (R := R) .empty u = Fin.elim0 := funext fun j => j.elim0
  rw [empty]
  exact Fin.append_elim0 (colours X i)

end SymPlGH.Evaluation.Odd.Typed
