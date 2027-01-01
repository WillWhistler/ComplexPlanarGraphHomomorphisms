module

public import SymPlGH.Evaluation.Odd.Record.WordAlgebra
public import SymPlGH.Evaluation.Odd.Record.FibreWval

@[expose] public section

attribute [local simp] Function.swap

/-!
# The product, the trace and the pairing of the letter algebra of a word, as diagrams and in a fibre

Lemma 15.24 (the product of the neutral algebra of a word), Theorem 15.20 and Lemma 15.17 (`H_T = End(S_T)`;
the positive trace is the ordinary trace), Lemma 15.24.

The word product and the positive trace of `H_U` are diagrams of the generators (`VDiag.moveLeft`, `VDiag.wordMul`,
`VDiag.wordTrace`), read in coordinates as the signed permutation of `moveIdx` (`VDiag.omega_moveLeft`), the word
product site matrix (`VDiag.omega_wordMul_eq`) and the sum of the diagonal coordinates
(`VDiag.omega_wordTrace_mul_apply`). A fibre on the structure diagrams reads them so (`LetterFibre.map_wordMul`,
`LetterFibre.map_wordTrace`). With the operator of a state (`opOf`, the inverse of `opCoordsOf`): the product of two
states is the product of their operators, the trace of a state is the trace of its operator, and the pairing of a
state with its own adjoint is the squared Hilbert–Schmidt norm of its operator (`LetterFibre.opOf_map_prod`,
`LetterFibre.map_trace`, `LetterFibre.map_pairing`).
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Overlap (SiteIdx WordSiteIdx SiteMatrix siteKron siteAdj siteSwap siteMul siteUnit
  siteTrace siteParity sgn)
open RecordDatum
open VerificationData (moveIdx moveExp mulVal wordMulMat opCoordsOf siteKron_cons_apply siteKron_two_apply
  moveIdx_append siteAppendEquiv_symm_cons wordParity_eq_spinParity)

/-- Signs are real. -/
theorem star_sgn_eq_sgn (e : ZMod 2) : star (sgn ℂ e) = sgn ℂ e := by
  unfold sgn; split_ifs <;> simp

/-! ## The product and the trace of a word as diagrams -/

variable {L : ExactFieldPresentation} {R : RecordDatum L} (G : VGens R)

/-- **A letter carried left past a word**, as a diagram: `U a W → a U W`, by the symmetries. -/
def VDiag.moveLeft (a : Fin G.pieces) : ∀ U W : List (Fin G.pieces), VDiag G (U ++ a :: W) (a :: (U ++ W))
  | [], W => VDiag.id (a :: W)
  | b :: U, W => VDiag.comp (V := [b, a] ++ (U ++ W))
      (VDiag.tensor (U := [b, a]) (V := [a, b]) (U' := U ++ W) (V' := U ++ W) (VDiag.symm b a) (VDiag.id (U ++ W)))
      (VDiag.tensor (U := [b]) (V := [b]) (U' := U ++ a :: W) (V' := a :: (U ++ W)) (VDiag.id [b])
        (VDiag.moveLeft a U W))

/-- **The product of the letter algebra of a word**, as a diagram `U U → U`. -/
def VDiag.wordMul : ∀ U : List (Fin G.pieces), VDiag G (U ++ U) U
  | [] => VDiag.id []
  | a :: U => VDiag.comp (V := [a, a] ++ (U ++ U))
      (VDiag.tensor (U := [a, a]) (V := [a]) (U' := U ++ U) (V' := U) (VDiag.mul a) (VDiag.wordMul U))
      (VDiag.tensor (U := [a]) (V := [a]) (U' := U ++ a :: U) (V' := a :: (U ++ U)) (VDiag.id [a])
        (VDiag.moveLeft G a U U))

/-- **The positive trace of a letter algebra**: the adjoint of its unit. -/
def VDiag.traceLetter (a : Fin G.pieces) : VDiag G [a] [] := VDiag.adj (VDiag.unit a)

/-- **The positive trace of a word**: the tensor product of the traces of its letter algebras. -/
def VDiag.wordTrace : ∀ W : List (Fin G.pieces), VDiag G W []
  | [] => VDiag.id []
  | a :: W => VDiag.tensor (U := [a]) (V := []) (U' := W) (V' := []) (VDiag.traceLetter G a) (VDiag.wordTrace W)

variable {G}

/-- The trace of a word of live pieces is a diagram on live pieces. -/
theorem VDiag.liveIn_wordTrace {live : Fin G.pieces → Prop} :
    ∀ W : List (Fin G.pieces), (∀ p ∈ W, live p) → (VDiag.wordTrace G W).LiveIn live
  | [], _ => fun p hp => absurd hp List.not_mem_nil
  | a :: W, hW => ⟨hW a (by simp), VDiag.liveIn_wordTrace W fun p hp => hW p (by simp [hp])⟩

/-- The coordinates of moving a letter left past a word headed by a letter. -/
theorem VDiag.omega_moveLeft_cons (a b : Fin G.pieces) (U W : List (Fin G.pieces))
    (IH : ∀ (row : WordSiteIdx (pieceSites G.spin G.parity) (a :: (U ++ W)))
      (col : WordSiteIdx (pieceSites G.spin G.parity) (U ++ a :: W)),
      (VDiag.moveLeft G a U W).omega row col =
        if row = moveIdx a U W col then sgn ℂ (moveExp a U W col) else 0)
    (r₁ : SiteIdx (pieceSites G.spin G.parity) a) (r₂ : SiteIdx (pieceSites G.spin G.parity) b)
    (r₃ : WordSiteIdx (pieceSites G.spin G.parity) (U ++ W))
    (c : SiteIdx (pieceSites G.spin G.parity) b)
    (rest : WordSiteIdx (pieceSites G.spin G.parity) (U ++ a :: W)) :
    (VDiag.moveLeft G a (b :: U) W).omega (r₁, r₂, r₃) (c, rest) =
      if ((r₁, r₂, r₃) : WordSiteIdx (pieceSites G.spin G.parity) (a :: (b :: U ++ W))) =
          moveIdx a (b :: U) W (c, rest) then
        sgn ℂ (moveExp a (b :: U) W (c, rest)) else 0 := by
  have h : (VDiag.moveLeft G a (b :: U) W).omega (r₁, r₂, r₃) (c, rest) =
      ∑ m₁, ∑ m₂, ∑ m₃, (siteSwap (S := pieceSites G.spin G.parity) b a (r₁, (r₂, ())) (m₁, (m₂, ())) *
        (1 : Matrix (WordSiteIdx (pieceSites G.spin G.parity) (U ++ W))
          (WordSiteIdx (pieceSites G.spin G.parity) (U ++ W)) ℂ) r₃ m₃) *
      ((1 : Matrix (WordSiteIdx (pieceSites G.spin G.parity) [b])
          (WordSiteIdx (pieceSites G.spin G.parity) [b]) ℂ) (m₁, ()) (c, ()) *
        (VDiag.moveLeft G a U W).omega (m₂, m₃) rest) := by
    simp only [VDiag.moveLeft, VDiag.omega]
    rw [Matrix.mul_apply]
    refine (Fintype.sum_prod_type _).trans (Finset.sum_congr rfl fun m₁ _ => ?_)
    exact (Fintype.sum_prod_type _).trans
      (Finset.sum_congr rfl fun m₂ _ => Finset.sum_congr rfl fun m₃ _ => rfl)
  rw [h]
  rw [Finset.sum_eq_single c (fun m₁ _ hm => by simp [Matrix.one_apply, hm]) (by simp)]
  rw [Finset.sum_eq_single r₁ (fun m₂ _ hm => by simp [siteSwap, Ne.symm hm]) (by simp)]
  rw [Finset.sum_eq_single r₃ (fun m₃ _ hm => by simp [Ne.symm hm]) (by simp)]
  rw [IH]
  simp only [siteSwap, Matrix.of_apply, Matrix.one_apply, moveIdx, moveExp, sgn_add, true_and,
    ite_true, one_mul, mul_one]
  by_cases h₂ : r₂ = c
  · subst h₂
    by_cases h₁ : (r₁, r₃) = moveIdx a U W rest
    · have e₁ : r₁ = (moveIdx a U W rest).1 := by rw [← h₁]
      have e₃ : r₃ = (moveIdx a U W rest).2 := by rw [← h₁]
      simp only [ite_true, e₁, e₃]
    · simp only [h₁, ite_false, mul_zero]
      split_ifs with e
      · exfalso
        apply h₁
        have e₁ : r₁ = (moveIdx a U W rest).1 := congrArg Prod.fst e
        have e₃ : r₃ = (moveIdx a U W rest).2 := congrArg (fun q => q.2.2) e
        rw [e₁, e₃]
      · rfl
  · simp [h₂]

/-- **The moved letter in coordinates**: the diagram `moveLeft` reads the coordinate `(u, x, w)` as `(x, u, w)` with
the sign `(-1)^{|x| |u|}`. -/
theorem VDiag.omega_moveLeft (a : Fin G.pieces) :
    ∀ (U W : List (Fin G.pieces)) (row : WordSiteIdx (pieceSites G.spin G.parity) (a :: (U ++ W)))
      (col : WordSiteIdx (pieceSites G.spin G.parity) (U ++ a :: W)),
      (VDiag.moveLeft G a U W).omega row col =
        if row = moveIdx a U W col then sgn ℂ (moveExp a U W col) else 0
  | [], W, row, col => by
    simp only [VDiag.moveLeft, VDiag.omega, Matrix.one_apply, moveIdx, moveExp]
    split_ifs <;> simp_all [sgn]
  | b :: U, W, ⟨r₁, r₂, r₃⟩, ⟨c, rest⟩ =>
    VDiag.omega_moveLeft_cons a b U W (VDiag.omega_moveLeft a U W) r₁ r₂ r₃ c rest

/-- The coordinates of the word product of a word headed by a letter. -/
theorem VDiag.omega_wordMul_cons (a : Fin G.pieces) (U : List (Fin G.pieces))
    (IH : ∀ z x y : WordSiteIdx (pieceSites G.spin G.parity) U,
      (VDiag.wordMul G U).omega z ((Overlap.siteAppendEquiv (pieceSites G.spin G.parity) U U).symm (x, y)) =
        mulVal U z x y)
    (z₁ : SiteIdx (pieceSites G.spin G.parity) a) (zr : WordSiteIdx (pieceSites G.spin G.parity) U)
    (x₁ : SiteIdx (pieceSites G.spin G.parity) a) (xr : WordSiteIdx (pieceSites G.spin G.parity) U)
    (y₁ : SiteIdx (pieceSites G.spin G.parity) a) (yr : WordSiteIdx (pieceSites G.spin G.parity) U) :
    (VDiag.wordMul G (a :: U)).omega (z₁, zr)
        ((Overlap.siteAppendEquiv (pieceSites G.spin G.parity) (a :: U) (a :: U)).symm ((x₁, xr), (y₁, yr))) =
      mulVal (a :: U) (z₁, zr) (x₁, xr) (y₁, yr) := by
  rw [siteAppendEquiv_symm_cons]
  obtain ⟨hm₁, hm₂⟩ := moveIdx_append a U U xr y₁ yr
  set rest := (Overlap.siteAppendEquiv (pieceSites G.spin G.parity) U (a :: U)).symm (xr, (y₁, yr))
    with hrest
  have h : (VDiag.wordMul G (a :: U)).omega (z₁, zr) (x₁, rest) =
      ∑ m₁, ∑ m₂, ∑ m₃,
        (Overlap.siteMul (S := pieceSites G.spin G.parity) a (z₁, ()) (m₁, (m₂, ())) *
          (VDiag.wordMul G U).omega zr m₃) *
        ((1 : Matrix (WordSiteIdx (pieceSites G.spin G.parity) [a])
            (WordSiteIdx (pieceSites G.spin G.parity) [a]) ℂ) (m₁, ()) (x₁, ()) *
          (VDiag.moveLeft G a U U).omega (m₂, m₃) rest) := by
    simp only [VDiag.wordMul, VDiag.omega]
    rw [Matrix.mul_apply]
    refine (Fintype.sum_prod_type _).trans (Finset.sum_congr rfl fun m₁ _ => ?_)
    exact (Fintype.sum_prod_type _).trans
      (Finset.sum_congr rfl fun m₂ _ => Finset.sum_congr rfl fun m₃ _ => rfl)
  rw [h]
  rw [Finset.sum_eq_single x₁ (fun m₁ _ hm => by simp [hm]) (by simp)]
  rw [Finset.sum_eq_single y₁ (fun m₂ _ hm => by simp [VDiag.omega_moveLeft, hm₁, hm]) (by simp)]
  rw [Finset.sum_eq_single ((Overlap.siteAppendEquiv (pieceSites G.spin G.parity) U U).symm (xr, yr))
    (fun m₃ _ hm => by simp [VDiag.omega_moveLeft, hm₁, hm]) (by simp)]
  rw [VDiag.omega_moveLeft, hm₁, hm₂, IH]
  simp only [Matrix.one_apply, ite_true, one_mul, mulVal, Overlap.siteMul, Matrix.of_apply]
  have hz : (z₁ = (x₁.1, y₁.2)) ↔ (z₁.1 = x₁.1 ∧ z₁.2 = y₁.2) := Prod.ext_iff
  simp only [hz]
  split_ifs <;> ring

/-- **The word product in coordinates**: at a split coordinate `(x, y)` it is `mulVal`. -/
theorem VDiag.omega_wordMul :
    ∀ (U : List (Fin G.pieces)) (z x y : WordSiteIdx (pieceSites G.spin G.parity) U),
      (VDiag.wordMul G U).omega z ((Overlap.siteAppendEquiv (pieceSites G.spin G.parity) U U).symm (x, y)) =
        mulVal U z x y
  | [], z, x, y => by
    simp only [VDiag.wordMul, VDiag.omega]
    rfl
  | a :: U, ⟨z₁, zr⟩, ⟨x₁, xr⟩, ⟨y₁, yr⟩ =>
    VDiag.omega_wordMul_cons a U (VDiag.omega_wordMul U) z₁ zr x₁ xr y₁ yr

/-- **The word product in coordinates is the word product site matrix.** -/
theorem VDiag.omega_wordMul_eq (U : List (Fin G.pieces)) : (VDiag.wordMul G U).omega = wordMulMat U := by
  ext z c
  obtain ⟨⟨x, y⟩, rfl⟩ := (Overlap.siteAppendEquiv (pieceSites G.spin G.parity) U U).symm.surjective c
  rw [VDiag.omega_wordMul]
  simp only [wordMulMat, Matrix.of_apply, Equiv.apply_symm_apply]

/-- The coordinates of the trace of a letter are the site trace. -/
theorem VDiag.omega_traceLetter (a : Fin G.pieces) :
    (VDiag.traceLetter G a).omega = siteTrace (S := pieceSites G.spin G.parity) a := by
  ext y x
  simp [VDiag.traceLetter, VDiag.omega, siteAdj, siteUnit, siteTrace, Matrix.transpose_apply]

/-- **The trace of a word reads the diagonal coordinates**: `Tr_W(v) = ∑_s v(E_{ss})`. -/
theorem VDiag.omega_wordTrace_mul_apply :
    ∀ (W : List (Fin G.pieces)) (v : SiteMatrix ℂ (pieceSites G.spin G.parity) [] W),
      ((VDiag.wordTrace G W).omega * v) () () =
        ∑ s : WordIdx G.spin W, v (siteIdx (parity := G.parity) s s) ()
  | [], v => by
    simp only [VDiag.wordTrace, VDiag.omega, Matrix.one_mul]
    simp only [Finset.univ_unique, Finset.sum_singleton]
  | a :: W, v => by
    have ih := fun v' => VDiag.omega_wordTrace_mul_apply W v'
    have h : (VDiag.wordTrace G (a :: W)).omega =
        siteKron (siteTrace (S := pieceSites G.spin G.parity) a) (VDiag.wordTrace G W).omega := by
      simp only [VDiag.wordTrace, VDiag.omega]
      rw [← VDiag.omega_traceLetter]
    rw [h, Matrix.mul_apply]
    change ∑ z : SiteIdx (pieceSites G.spin G.parity) a × WordSiteIdx (pieceSites G.spin G.parity) W,
        (if z.1.1 = z.1.2 then (1 : ℂ) else 0) * (VDiag.wordTrace G W).omega () z.2 * v z () = _
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single i]
    · simp only [ite_true, one_mul]
      have := ih (Matrix.of fun z₂ _ => v ((i, i), z₂) ())
      rw [Matrix.mul_apply] at this
      exact this
    · intro j _ hj
      refine Finset.sum_eq_zero fun z₂ _ => ?_
      simp [Ne.symm hj]
    · simp

/-- The trace of a word on the coordinates of an operator is its trace. -/
theorem VDiag.omega_wordTrace_opCoordsOf (W : List (Fin G.pieces))
    (X : Matrix (WordIdx G.spin W) (WordIdx G.spin W) ℂ) :
    ((VDiag.wordTrace G W).omega * opCoordsOf G.parity W X) () () = X.trace := by
  rw [VDiag.omega_wordTrace_mul_apply, Matrix.trace]
  refine Finset.sum_congr rfl fun s _ => ?_
  simp only [opCoordsOf, Matrix.of_apply, signExp_siteIdx_diag, rowOf_siteIdx, colOf_siteIdx, Matrix.diag_apply]
  simp [sgn]

/-! ## The diagrams with other fibre values -/

variable {w : ∀ k, SiteMatrix ℂ (pieceSites G.spin G.parity) (G.src k) (G.tgt k)}

/-- The word trace keeps its value with the weights. -/
theorem VDiag.withWval_wordTrace :
    ∀ W : List (Fin G.pieces), (VDiag.wordTrace G W).withWval (w := w) = VDiag.wordTrace (G.withWval w) W
  | [] => rfl
  | a :: W => by
    simp only [VDiag.wordTrace, VDiag.traceLetter, VDiag.withWval, VDiag.withWval_wordTrace W]

/-! ## In a fibre on the structure diagrams -/

variable (laws : R.Laws) {z : R.Reg → L.K} (Φ : LetterFibre laws (G := G) z)

/-- **A fibre reads the trace of a word of live pieces as the trace of the word in coordinates.** -/
theorem LetterFibre.map_wordTrace (W : List (Fin G.pieces)) (hW : ∀ p ∈ W, ocut R z (G.proj p) ≠ 0) :
    Φ.map W [] (cplx ((VDiag.wordTrace G W).phys laws z)) = (VDiag.wordTrace G W).omega := by
  have h := fibre_phys_eq_omega Φ.toDiagramFibre ((VDiag.wordTrace G W).withWval) (by
    rw [VDiag.withWval_wordTrace]
    exact VDiag.liveIn_wordTrace (G := G.withWval fun k => Φ.map (G.src k) (G.tgt k) (cplx (ocut R z (G.val k)))) W hW)
  rw [VDiag.phys_withWval, VDiag.withWval_wordTrace] at h
  refine h.trans ?_
  have e : ∀ W' : List (Fin G.pieces),
      (VDiag.wordTrace (G.withWval fun k => Φ.map (G.src k) (G.tgt k) (cplx (ocut R z (G.val k)))) W').omega =
        (VDiag.wordTrace G W').omega := by
    intro W'
    induction W' with
    | nil => rfl
    | cons a W' ih =>
      simp only [VDiag.wordTrace, VDiag.omega]
      rw [ih]
      rfl
  exact e W

/-- **The trace of a state of a word of live pieces is the trace of its operator** in a fibre. -/
theorem LetterFibre.map_trace {U : List (Fin G.pieces)} (hU : ∀ p ∈ U, ocut R z (G.proj p) ≠ 0)
    (x : VDiag G [] U) :
    Φ.map [] [] (cplx ((VDiag.comp (VDiag.wordTrace G U) x).phys laws z)) () () =
      (opOf U (Φ.map [] U (cplx (x.phys laws z)))).trace := by
  have h := Φ.map_comp x (VDiag.wordTrace G U)
  change Φ.map [] [] (cplx (ocomp laws ((VDiag.wordTrace G U).phys laws z) (x.phys laws z))) () () = _
  rw [h, Φ.map_wordTrace laws U hU]
  conv_lhs => rw [← opCoordsOf_opOf U (Φ.map [] U (cplx (x.phys laws z)))]
  exact VDiag.omega_wordTrace_opCoordsOf U _

end SymPlGH.Evaluation.Odd.Record
