module

public import SymPlGH.Evaluation.Odd.Record.Whole.WholeStructural
public import SymPlGH.Evaluation.Odd.Record.WordAlgebra

@[expose] public section

attribute [local simp] Function.swap

/-!
# The reading of the whole neutral maps at an atom

Lemma 15.17 (on each simple component of the endomorphisms of the unit the verification category
carries the graded fibre functor of Theorem 13.32, with standard positive bends), Lemma 15.17 (the
endomorphism algebra of a word of pieces is the product of the transported letter algebras, with the neutral crossings
in the products), Lemma 15.24 (the curl and the graded dimensions of a letter).

* `WholeLifts.NeutralAt`: the neutral maps cut by an atom of the scalar algebra.
* `WholeLifts.moveLeftW`, `WholeLifts.mulWord`, `WholeLifts.stateMul`: a whole type carried left past a word, the
  product of the whole algebra of a word, and of two of its states.
* `WholeLifts.placeMid`, `WholeLifts.placeExt`, `WholeLifts.midTrace`: a state of a middle word placed between the
  units, an exterior state with the unit on the middle word, and the middle trace of a state.
* `WholeLifts.AtomReading`, `WholeLifts.AtomReading.Laws`: a reading of the neutral maps between words of pieces at an
  atom in the coordinates of the site matrices of the spin spaces `S_{a,e}`, `dim S_{a,e} = b_a`, with the even indices
  first; it is a faithful even `*`-functor, monoidal, reading the product, the unit and the crossings of the whole
  letters as `siteMul`, `siteUnit` and `siteSwap`.
* `WholeLifts.AtomReading.op`: the operator on `S_U` of a state, the inverse of the operator coordinates applied to its
  reading (`AtomReading.opCoords_op`); it is faithful on the states at the atom (`AtomReading.op_injective`).
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)
open Matrix
open SymPlGH.Evaluation.Odd.Overlap (SiteMatrix siteKron siteAdj siteSwap siteMul siteUnit parityOp)

namespace RecordDatum

namespace WholeLifts

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} (W : R.WholeLifts laws)
variable {p : ℕ}

/-- **A neutral map at an atom**: a neutral map cut by the atom. -/
def NeutralAt (e : W.Atom) {U U' : List W.T} (f : R.OMap (W.wword U) (W.wword U')) : Prop :=
  W.NeutralMap f ∧ ocut R e.1 f = f

/-- **The loop of a whole type** (for Lemma 15.16): `w^† s w` with `w = m^† u` and `s` the self-crossing; at an atom it
is `t²`, `t` the difference of the even and the odd spin dimensions. -/
def loop (t : W.T) : R.OMap [] [] :=
  ocomp laws (oadj laws (ocomp laws (oadj laws (W.mul t)) (W.unit t)))
    (ocomp laws (W.cross t t) (ocomp laws (oadj laws (W.mul t)) (W.unit t)))

/-- The word of the types of a concatenation is the concatenation. -/
theorem wword_map_append_ty (ty : Fin p → W.T) (U U' : List (Fin p)) :
    W.wword ((U ++ U').map ty) = W.wword (U.map ty) ++ W.wword (U'.map ty) := by simp [wword]

/-- The word of the types of a pair is the concatenation of their words. -/
theorem wword_map_pair (ty : Fin p → W.T) (a c : Fin p) :
    W.wword ([a, c].map ty) = W.word (ty a) ++ W.word (ty c) := by simp [wword]

/-- The word of the type of a single piece is its word. -/
theorem wword_map_single (ty : Fin p → W.T) (a : Fin p) : W.wword ([a].map ty) = W.word (ty a) := by simp [wword]

/-- **A whole type carried left past a word** `U t V → t U V` (Lemma 15.17): the cabled crossings, compressed by the
range projections. -/
def moveLeftW (t : W.T) : ∀ U V : List W.T, R.OMap (W.wword (U ++ t :: V)) (W.wword (t :: (U ++ V)))
  | [], V => W.projWord (t :: V)
  | t' :: U, V => ocomp laws
      (ocast R rfl (by simp [wword]) (otensor laws (W.cross t' t) (W.projWord (U ++ V))))
      (ocast R (by simp [wword]) (v' := (W.word t' ++ W.word t) ++ W.wword (U ++ V)) (by simp [wword])
        (otensor laws (W.proj t') (moveLeftW t U V)))

/-- **The product of the whole algebra of a word** `A_U A_U → A_U` (Lemma 15.17): the letters of the second factor
carried left to their partners by the crossings, then multiplied letter by letter. -/
def mulWord : ∀ U : List W.T, R.OMap (W.wword U ++ W.wword U) (W.wword U)
  | [] => oid laws []
  | t :: U => ocomp laws
      (ocast R rfl (by simp [wword]) (otensor laws (W.mul t) (mulWord U)))
      (ocast R (by simp [wword]) (v' := (W.word t ++ W.word t) ++ (W.wword U ++ W.wword U)) (by simp [wword])
        (otensor laws (W.proj t) (W.moveLeftW t U U)))

/-- **The product of two states of a word**: `m_U (x ⊗ y)`. -/
def stateMul (U : List W.T) (x y : R.OMap [] (W.wword U)) : R.OMap [] (W.wword U) :=
  ocomp laws (W.mulWord U) (otensor laws x y)

/-- **A state of the middle word placed between the units**: `u_L ⊗ y ⊗ u_R`. -/
def placeMid (Lw M Rw : List W.T) (y : R.OMap [] (W.wword M)) : R.OMap [] (W.wword (Lw ++ M ++ Rw)) :=
  ocast R rfl (by simp [wword]) (otensor laws (otensor laws (W.unitWord Lw) y) (W.unitWord Rw))

/-- **An exterior state with the unit on the middle word**: `(1_L ⊗ u_M ⊗ 1_R) y'`. -/
def placeExt (Lw M Rw : List W.T) (y' : R.OMap [] (W.wword (Lw ++ Rw))) : R.OMap [] (W.wword (Lw ++ M ++ Rw)) :=
  ocomp laws (ocast R (by simp [wword]) (by simp [wword])
    (otensor laws (otensor laws (oid laws (W.wword Lw)) (W.unitWord M)) (oid laws (W.wword Rw)))) y'

/-- **The middle trace of a state against a placed state**: `(1_L ⊗ u_M^† ⊗ 1_R)(ỹ x)`, `ỹ` the placed state. -/
def midTrace (Lw M Rw : List W.T) (y : R.OMap [] (W.wword M)) (x : R.OMap [] (W.wword (Lw ++ M ++ Rw))) :
    R.OMap [] (W.wword (Lw ++ Rw)) :=
  ocomp laws (ocast R (by simp [wword]) (by simp [wword])
    (otensor laws (otensor laws (oid laws (W.wword Lw)) (oadj laws (W.unitWord M))) (oid laws (W.wword Rw))))
    (W.stateMul _ (W.placeMid Lw M Rw y) x)

variable (ty : Fin p → W.T) (sp : Fin p → ℕ) (par : Fin p → ℕ → ZMod 2)

/-- **A reading at an atom** (for Lemma 15.16): twists of the pieces, and the reading of the maps between
the neutral words of words of pieces in the coordinates of the site matrices of the spin spaces, of dimensions `sp`
and parities `par`. -/
structure AtomReading (e : W.Atom) where
  twist : Fin p → ℕ
  omega : ∀ U V : List (Fin p), R.OMapC (W.wword (U.map ty)) (W.wword (V.map ty)) →ₗ[ℂ]
    SiteMatrix ℂ (pieceSites sp par) U V

variable {W ty sp par}

/-- **The laws of a reading at an atom** (for Lemma 15.16): `S_{a,e}` has dimension `b_a`; `t_a² = w^† s w`
at `e`; the `(b_a + t_a)/2` even indices come first; on the neutral maps at `e` the reading is a faithful even
`*`-functor, monoidal, reading the product, the unit and the crossings of the whole letters as `siteMul`, `siteUnit`,
`siteSwap`. -/
structure AtomReading.Laws {e : W.Atom} (ρ : W.AtomReading ty sp par e) : Prop where
  spin_eq : sp = W.dim ∘ ty
  twist_sq : ∀ a, ocut R e.1 (W.loop (ty a)) = ((ρ.twist a : L.K) ^ 2) • ocut R e.1 (oid laws [])
  twist_le : ∀ a, ρ.twist a ≤ sp a ∧ Even (sp a + ρ.twist a)
  parity_eq : ∀ a i, par a i = if 2 * i < sp a + ρ.twist a then 0 else 1
  omega_comp : ∀ {U V X : List (Fin p)} (f : R.OMap (W.wword (U.map ty)) (W.wword (V.map ty)))
    (g : R.OMap (W.wword (V.map ty)) (W.wword (X.map ty))), W.NeutralAt e f → W.NeutralAt e g →
      ρ.omega U X (cplx (ocomp laws g f)) = ρ.omega V X (cplx g) * ρ.omega U V (cplx f)
  omega_id : ∀ U, ρ.omega U U (cplx (ocut R e.1 (W.projWord (U.map ty)))) = 1
  omega_tensor : ∀ {U V U' V' : List (Fin p)} (f : R.OMap (W.wword (U.map ty)) (W.wword (V.map ty)))
    (g : R.OMap (W.wword (U'.map ty)) (W.wword (V'.map ty))), W.NeutralAt e f → W.NeutralAt e g →
      ρ.omega (U ++ U') (V ++ V') (cplx (ocast R (W.wword_map_append_ty ty U U').symm
        (W.wword_map_append_ty ty V V').symm (otensor laws f g))) =
        siteKron (ρ.omega U V (cplx f)) (ρ.omega U' V' (cplx g))
  omega_adj : ∀ {U V : List (Fin p)} (f : R.OMap (W.wword (U.map ty)) (W.wword (V.map ty))), W.NeutralAt e f →
    ρ.omega V U (cplx (oadj laws f)) = siteAdj (starRingEnd ℂ) (ρ.omega U V (cplx f))
  omega_mul : ∀ a, ρ.omega [a, a] [a] (cplx (ocut R e.1 (ocast R (W.wword_map_pair ty a a).symm
    (W.wword_map_single ty a).symm (W.mul (ty a))))) = siteMul (S := pieceSites sp par) a
  omega_unit : ∀ a, ρ.omega [] [a] (cplx (ocut R e.1 (ocast R rfl (W.wword_map_single ty a).symm (W.unit (ty a))))) =
    siteUnit (S := pieceSites sp par) a
  omega_cross : ∀ a c, ρ.omega [a, c] [c, a] (cplx (ocut R e.1 (ocast R (W.wword_map_pair ty a c).symm
    (W.wword_map_pair ty c a).symm (W.cross (ty a) (ty c))))) = siteSwap (S := pieceSites sp par) a c
  omega_even : ∀ {U V : List (Fin p)} (f : R.OMap (W.wword (U.map ty)) (W.wword (V.map ty))), W.NeutralAt e f →
    ρ.omega U V (cplx f) * parityOp (S := pieceSites sp par) U =
      parityOp (S := pieceSites sp par) V * ρ.omega U V (cplx f)
  omega_faithful : ∀ {U V : List (Fin p)} (s : Finset (R.OMap (W.wword (U.map ty)) (W.wword (V.map ty))))
    (z : R.OMap (W.wword (U.map ty)) (W.wword (V.map ty)) → ℂ), (∀ f ∈ s, W.NeutralAt e f) →
      ∑ f ∈ s, z f • ρ.omega U V (cplx f) = 0 → ∑ f ∈ s, z f • cplx f = 0

/-- **The operator of a state** in a reading: the operator on `S_U` whose coordinates are the reading of the state. -/
def AtomReading.op {e : W.Atom} (ρ : W.AtomReading ty sp par e) (U : List (Fin p))
    (x : R.OMap [] (W.wword (U.map ty))) : Matrix (WordIdx sp U) (WordIdx sp U) ℂ :=
  opOf U (ρ.omega [] U (cplx x))

/-- **The coordinates of the operator of a state are its reading.** -/
theorem AtomReading.opCoords_op {e : W.Atom} (ρ : W.AtomReading ty sp par e) (U : List (Fin p))
    (x : R.OMap [] (W.wword (U.map ty))) :
    VerificationData.opCoordsOf par U (ρ.op U x) = ρ.omega [] U (cplx x) :=
  opCoordsOf_opOf U _

/-- The complex reading of an opened map is injective. -/
theorem cplx_injective {u v : List (Fin R.letters)} {f g : R.OMap u v} (h : cplx f = cplx g) : f = g := by
  ext i j
  have hij := congrFun (congrFun h i) j
  simp only [cplx, Matrix.map_apply] at hij
  exact L.complexEmbedding.injective hij

/-- **The reading is faithful on the neutral maps at the atom**: two neutral maps at the atom with the same reading
are equal. -/
theorem AtomReading.Laws.omega_injective {e : W.Atom} {ρ : W.AtomReading ty sp par e} (hρ : ρ.Laws)
    {U V : List (Fin p)} {f g : R.OMap (W.wword (U.map ty)) (W.wword (V.map ty))} (hf : W.NeutralAt e f)
    (hg : W.NeutralAt e g) (h : ρ.omega U V (cplx f) = ρ.omega U V (cplx g)) : f = g := by
  classical
  by_contra hfg
  have hs := hρ.omega_faithful {f, g} (fun k => if k = f then 1 else -1)
    (by
      intro k hk
      rcases Finset.mem_insert.mp hk with rfl | hk
      · exact hf
      · rw [Finset.mem_singleton.mp hk]
        exact hg)
    (by
      rw [Finset.sum_pair hfg, ite_eq_left rfl, ite_eq_right (Ne.symm hfg), h, one_smul, neg_one_smul, add_neg_cancel])
  rw [Finset.sum_pair hfg, ite_eq_left rfl, ite_eq_right (Ne.symm hfg), one_smul, neg_one_smul, add_neg_eq_zero] at hs
  exact hfg (cplx_injective hs)

/-- **The reading is faithful on the states at the atom**: two states at the atom with the same operator are equal. -/
theorem AtomReading.op_injective {e : W.Atom} {ρ : W.AtomReading ty sp par e} (hρ : ρ.Laws) (U : List (Fin p))
    {x y : R.OMap [] (W.wword (U.map ty))} (hx : W.NeutralAt e (U := []) x) (hy : W.NeutralAt e (U := []) y)
    (h : ρ.op U x = ρ.op U y) : x = y := by
  have h1 : ρ.omega [] U (cplx x) = ρ.omega [] U (cplx y) := by
    rw [← ρ.opCoords_op U x, ← ρ.opCoords_op U y, h]
  exact hρ.omega_injective (U := []) hx hy h1

end WholeLifts

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
