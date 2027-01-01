module

public import SymPlGH.Evaluation.Odd.Record.Whole.WholeReading
public import SymPlGH.Evaluation.Odd.Record.Whole.WholeDiagNeutral

@[expose] public section

attribute [local simp] Function.swap

/-!
# The reading of the product of states

Lemma 15.17 (the endomorphism algebra of a word of pieces is the product of the transported
letter algebras, with the neutral crossings in the products), Lemma 15.24 (the product of
neutral algebras by their crossings in a fixed order convention), Lemma 15.17.

A piece carried left past a word (`WholeLifts.Diag.moveLeft`) and the product of the whole algebra of a word
(`WholeLifts.Diag.wordMul`) are diagrams of the neutral category; their uncut physical readings are the cabled
crossings `WholeLifts.moveLeftW` and the word product `WholeLifts.mulWord` (`WholeLifts.heq_phys_wordMul`), and their
fibre readings are the signed move and the word product site matrix (`WholeLifts.Diag.omega_wordMul`). A reading at an
atom reads every diagram cut by the atom as its fibre reading (`WholeLifts.AtomReading.omega_phys`), so it reads the
product of two states at the atom as the word product of their readings (`WholeLifts.AtomReading.omega_stateMul`), and
the operator of the product is the product of the operators (`WholeLifts.AtomReading.op_stateMul`).
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Overlap (SiteMatrix siteKron siteSwap siteMul WordSiteIdx SiteIdx siteParity sgn)
open scoped BigOperators

namespace RecordDatum

namespace WholeLifts

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {W : R.WholeLifts laws}

/-! ### The word product as a diagram -/

variable {G : W.Gens}

/-- **A piece carried left past a word**, as a diagram: `U a V → a U V`, by the cabled crossings. -/
def Diag.moveLeft (a : Fin G.pieces) : ∀ U V : List (Fin G.pieces), Diag G (U ++ a :: V) (a :: (U ++ V))
  | [], V => .id (a :: V)
  | b :: U, V => .comp (.tensor (.symm b a) (.id (U ++ V)) : Diag G ([b, a] ++ (U ++ V)) ([a, b] ++ (U ++ V)))
      (.tensor (.id [b]) (Diag.moveLeft a U V) : Diag G ([b] ++ (U ++ a :: V)) ([b] ++ (a :: (U ++ V))))

/-- **The product of the whole algebra of a word**, as a diagram: the letters of the second factor carried left to
their partners, then multiplied letter by letter. -/
def Diag.wordMul : ∀ U : List (Fin G.pieces), Diag G (U ++ U) U
  | [] => .id []
  | a :: U => .comp (.tensor (.mul a) (Diag.wordMul U) : Diag G ([a, a] ++ (U ++ U)) ([a] ++ U))
      (.tensor (.id [a]) (Diag.moveLeft a U U) : Diag G ([a] ++ (U ++ a :: U)) ([a] ++ (a :: (U ++ U))))

/-- The fibre of moving `a` to the left across `b :: U` is the signed indicator of the moved
indices. -/
theorem Diag.omega_moveLeft_cons (a b : Fin G.pieces) (U V : List (Fin G.pieces))
    (IH : ∀ (row : WordSiteIdx (pieceSites G.spin G.parity) (a :: (U ++ V)))
      (col : WordSiteIdx (pieceSites G.spin G.parity) (U ++ a :: V)),
      (Diag.moveLeft a U V).omega row col =
        if row = VerificationData.moveIdx a U V col then sgn ℂ (VerificationData.moveExp a U V col) else 0)
    (r₁ : SiteIdx (pieceSites G.spin G.parity) a) (r₂ : SiteIdx (pieceSites G.spin G.parity) b)
    (r₃ : WordSiteIdx (pieceSites G.spin G.parity) (U ++ V))
    (c : SiteIdx (pieceSites G.spin G.parity) b)
    (rest : WordSiteIdx (pieceSites G.spin G.parity) (U ++ a :: V)) :
    (Diag.moveLeft a (b :: U) V).omega (r₁, r₂, r₃) (c, rest) =
      if ((r₁, r₂, r₃) : WordSiteIdx (pieceSites G.spin G.parity) (a :: (b :: U ++ V))) =
          VerificationData.moveIdx a (b :: U) V (c, rest) then
        sgn ℂ (VerificationData.moveExp a (b :: U) V (c, rest)) else 0 := by
  have h : (Diag.moveLeft a (b :: U) V).omega (r₁, r₂, r₃) (c, rest) =
      ∑ m₁, ∑ m₂, ∑ m₃, (siteSwap (S := pieceSites G.spin G.parity) b a (r₁, (r₂, ())) (m₁, (m₂, ())) *
        (1 : Matrix (WordSiteIdx (pieceSites G.spin G.parity) (U ++ V))
          (WordSiteIdx (pieceSites G.spin G.parity) (U ++ V)) ℂ) r₃ m₃) *
      ((1 : Matrix (WordSiteIdx (pieceSites G.spin G.parity) [b])
          (WordSiteIdx (pieceSites G.spin G.parity) [b]) ℂ) (m₁, ()) (c, ()) *
        (Diag.moveLeft a U V).omega (m₂, m₃) rest) := by
    simp only [Diag.moveLeft, Diag.omega]
    rw [Matrix.mul_apply]
    refine (Fintype.sum_prod_type _).trans (Finset.sum_congr rfl fun m₁ _ => ?_)
    exact (Fintype.sum_prod_type _).trans
      (Finset.sum_congr rfl fun m₂ _ => Finset.sum_congr rfl fun m₃ _ => rfl)
  rw [h]
  rw [Finset.sum_eq_single c (fun m₁ _ hm => by simp [Matrix.one_apply, hm]) (by simp)]
  rw [Finset.sum_eq_single r₁ (fun m₂ _ hm => by simp [siteSwap, Ne.symm hm]) (by simp)]
  rw [Finset.sum_eq_single r₃ (fun m₃ _ hm => by simp [Ne.symm hm]) (by simp)]
  rw [IH]
  simp only [siteSwap, Matrix.of_apply, Matrix.one_apply, VerificationData.moveIdx, VerificationData.moveExp,
    sgn_add, true_and, ite_true, one_mul, mul_one]
  by_cases h₂ : r₂ = c
  · subst h₂
    by_cases h₁ : (r₁, r₃) = VerificationData.moveIdx a U V rest
    · have e₁ : r₁ = (VerificationData.moveIdx a U V rest).1 := by rw [← h₁]
      have e₃ : r₃ = (VerificationData.moveIdx a U V rest).2 := by rw [← h₁]
      simp only [ite_true, e₁, e₃]
    · simp only [h₁, ite_false, mul_zero]
      split_ifs with e
      · exfalso
        apply h₁
        have e₁ : r₁ = (VerificationData.moveIdx a U V rest).1 := congrArg Prod.fst e
        have e₃ : r₃ = (VerificationData.moveIdx a U V rest).2 := congrArg (fun q => q.2.2) e
        rw [e₁, e₃]
      · rfl
  · simp [h₂]

/-- **The moved piece in the fibre**: `ω(moveLeft)` sends the coordinate `(u, x, w)` to `(x, u, w)` with the sign
`(-1)^{|x| |u|}`. -/
theorem Diag.omega_moveLeft (a : Fin G.pieces) : ∀ (U V : List (Fin G.pieces))
    (row : WordSiteIdx (pieceSites G.spin G.parity) (a :: (U ++ V)))
    (col : WordSiteIdx (pieceSites G.spin G.parity) (U ++ a :: V)),
    (Diag.moveLeft a U V).omega row col =
      if row = VerificationData.moveIdx a U V col then sgn ℂ (VerificationData.moveExp a U V col) else 0
  | [], V, row, col => by
    simp only [Diag.moveLeft, Diag.omega]
    rw [Matrix.one_apply]
    simp only [VerificationData.moveIdx, VerificationData.moveExp]
    split_ifs <;> simp_all [sgn]
  | b :: U, V, ⟨r₁, r₂, r₃⟩, ⟨c, rest⟩ =>
    Diag.omega_moveLeft_cons a b U V (Diag.omega_moveLeft a U V) r₁ r₂ r₃ c rest

/-- If the fibre of the word product of `U` is given by the multiplication values of `U`, the fibre
    of the word product of `a :: U` is given by the multiplication values of `a :: U`. -/
theorem Diag.omega_wordMul_cons (a : Fin G.pieces) (U : List (Fin G.pieces))
    (IH : ∀ z x y : WordSiteIdx (pieceSites G.spin G.parity) U,
      (Diag.wordMul (G := G) U).omega z ((Overlap.siteAppendEquiv (pieceSites G.spin G.parity) U U).symm (x, y)) =
        VerificationData.mulVal U z x y)
    (z₁ : SiteIdx (pieceSites G.spin G.parity) a) (zr : WordSiteIdx (pieceSites G.spin G.parity) U)
    (x₁ : SiteIdx (pieceSites G.spin G.parity) a) (xr : WordSiteIdx (pieceSites G.spin G.parity) U)
    (y₁ : SiteIdx (pieceSites G.spin G.parity) a) (yr : WordSiteIdx (pieceSites G.spin G.parity) U) :
    (Diag.wordMul (G := G) (a :: U)).omega (z₁, zr)
        ((Overlap.siteAppendEquiv (pieceSites G.spin G.parity) (a :: U) (a :: U)).symm ((x₁, xr), (y₁, yr))) =
      VerificationData.mulVal (a :: U) (z₁, zr) (x₁, xr) (y₁, yr) := by
  rw [VerificationData.siteAppendEquiv_symm_cons]
  obtain ⟨hm₁, hm₂⟩ := VerificationData.moveIdx_append (spin := G.spin) (parity := G.parity) a U U xr y₁ yr
  set rest := (Overlap.siteAppendEquiv (pieceSites G.spin G.parity) U (a :: U)).symm (xr, (y₁, yr))
    with hrest
  have h : (Diag.wordMul (G := G) (a :: U)).omega (z₁, zr) (x₁, rest) =
      ∑ m₁, ∑ m₂, ∑ m₃,
        (siteMul (S := pieceSites G.spin G.parity) a (z₁, ()) (m₁, (m₂, ())) *
          (Diag.wordMul (G := G) U).omega zr m₃) *
        ((1 : Matrix (WordSiteIdx (pieceSites G.spin G.parity) [a])
            (WordSiteIdx (pieceSites G.spin G.parity) [a]) ℂ) (m₁, ()) (x₁, ()) *
          (Diag.moveLeft (G := G) a U U).omega (m₂, m₃) rest) := by
    simp only [Diag.wordMul, Diag.omega]
    rw [Matrix.mul_apply]
    refine (Fintype.sum_prod_type _).trans (Finset.sum_congr rfl fun m₁ _ => ?_)
    exact (Fintype.sum_prod_type _).trans
      (Finset.sum_congr rfl fun m₂ _ => Finset.sum_congr rfl fun m₃ _ => rfl)
  rw [h]
  rw [Finset.sum_eq_single x₁ (fun m₁ _ hm => by simp [hm]) (by simp)]
  rw [Finset.sum_eq_single y₁ (fun m₂ _ hm => by simp [Diag.omega_moveLeft a U U, hm₁, hm]) (by simp)]
  rw [Finset.sum_eq_single ((Overlap.siteAppendEquiv (pieceSites G.spin G.parity) U U).symm (xr, yr))
    (fun m₃ _ hm => by simp [Diag.omega_moveLeft a U U, hm₁, hm]) (by simp)]
  rw [Diag.omega_moveLeft a U U, hm₁, hm₂, IH]
  simp only [Matrix.one_apply, ite_true, one_mul, VerificationData.mulVal, siteMul, Matrix.of_apply]
  have hz : (z₁ = (x₁.1, y₁.2)) ↔ (z₁.1 = x₁.1 ∧ z₁.2 = y₁.2) := Prod.ext_iff
  simp only [hz]
  split_ifs <;> ring

/-- **The word product in the fibre**: at a split coordinate `(x, y)`, `ω(wordMul)` is `mulVal`. -/
theorem Diag.omega_wordMul : ∀ (U : List (Fin G.pieces)) (z x y : WordSiteIdx (pieceSites G.spin G.parity) U),
    (Diag.wordMul (G := G) U).omega z ((Overlap.siteAppendEquiv (pieceSites G.spin G.parity) U U).symm (x, y)) =
      VerificationData.mulVal U z x y
  | [], z, x, y => by
    simp only [Diag.wordMul, Diag.omega]
    rfl
  | a :: U, ⟨z₁, zr⟩, ⟨x₁, xr⟩, ⟨y₁, yr⟩ =>
    Diag.omega_wordMul_cons a U (Diag.omega_wordMul U) z₁ zr x₁ xr y₁ yr

/-- **The word product in the fibre is the word product site matrix.** -/
theorem Diag.omega_wordMul_eq (U : List (Fin G.pieces)) :
    (Diag.wordMul (G := G) U).omega = VerificationData.wordMulMat U := by
  ext z c
  obtain ⟨⟨x, y⟩, rfl⟩ := (Overlap.siteAppendEquiv (pieceSites G.spin G.parity) U U).symm.surjective c
  rw [Diag.omega_wordMul U]
  simp only [VerificationData.wordMulMat, Matrix.of_apply, Equiv.apply_symm_apply]

variable (hW : W.Laws)
include hW

/-- **The uncut reading of the moved piece is the cabled crossing.** -/
theorem heq_phys_moveLeft (a : Fin G.pieces) : ∀ U V : List (Fin G.pieces),
    HEq ((Diag.moveLeft a U V).phys R.unit) (W.moveLeftW (G.ty a) (U.map G.ty) (V.map G.ty))
  | [], V => by
    simp only [Diag.moveLeft, Diag.phys]
    rw [ocut_unit laws]
    exact HEq.rfl
  | b :: U, V => by
    simp only [Diag.moveLeft, Diag.phys]
    rw [ocut_unit laws, ocut_unit laws, ocut_unit laws]
    refine heq_ocomp (by simp [wword]) (by simp [wword]) (by simp [wword]) ?_ ?_
    · refine (heq_ocast _ _ _).trans (HEq.trans ?_ (heq_ocast _ _ _).symm)
      exact heq_otensor (by simp [wword]) (by simp [wword]) (by simp [wword]) (by simp [wword]) (heq_ocast _ _ _)
        (congr_arg_heq W.projWord (List.map_append ..))
    · refine (heq_ocast _ _ _).trans (HEq.trans ?_ (heq_ocast _ _ _).symm)
      exact heq_otensor (by simp [wword]) (by simp [wword]) (by simp [wword]) (by simp [wword])
        (heq_projWord_single hW (G.ty b)) (heq_phys_moveLeft a U V)

/-- **The uncut reading of the word product diagram is the word product.** -/
theorem heq_phys_wordMul : ∀ U : List (Fin G.pieces),
    HEq ((Diag.wordMul U).phys R.unit) (W.mulWord (U.map G.ty))
  | [] => by
    simp only [Diag.wordMul, Diag.phys]
    rw [ocut_unit laws]
    exact HEq.rfl
  | a :: U => by
    simp only [Diag.wordMul, Diag.phys]
    rw [ocut_unit laws, ocut_unit laws]
    refine heq_ocomp (by simp [wword]) (by simp [wword]) (by simp [wword]) ?_ ?_
    · refine (heq_ocast _ _ _).trans (HEq.trans ?_ (heq_ocast _ _ _).symm)
      exact heq_otensor (by simp [wword]) (by simp [wword]) (by simp [wword]) (by simp [wword]) (heq_ocast _ _ _)
        (heq_phys_wordMul U)
    · refine (heq_ocast _ _ _).trans (HEq.trans ?_ (heq_ocast _ _ _).symm)
      exact heq_otensor (by simp [wword]) (by simp [wword]) (by simp [wword]) (by simp [wword])
        (heq_projWord_single hW (G.ty a)) (heq_phys_moveLeft hW a U U)

/-- Moving a type to the left is a bimodule map. -/
theorem obimod_moveLeftW (t : W.T) : ∀ U V : List W.T, R.OBimod laws (W.moveLeftW t U V)
  | [], _ => obimod_projWord hW _
  | t' :: U, V => obimod_ocomp (obimod_ocast _ _ (obimod_otensor (hW.obimod_cross t' t) (obimod_projWord hW _)))
      (obimod_ocast _ _ (obimod_otensor (hW.obimod_proj t') (obimod_moveLeftW t U V)))

/-- The word product is a bimodule map. -/
theorem obimod_mulWord : ∀ U : List W.T, R.OBimod laws (W.mulWord U)
  | [] => obimod_oid laws []
  | t :: U => obimod_ocomp (obimod_ocast _ _ (obimod_otensor (hW.obimod_mul t) (obimod_mulWord U)))
      (obimod_ocast _ _ (obimod_otensor (hW.obimod_proj t) (obimod_moveLeftW hW t U U)))

/-! ### The reading at an atom on the diagrams -/

section Reading

variable {p : ℕ} {ty : Fin p → W.T} {sp : Fin p → ℕ} {par : Fin p → ℕ → ZMod 2}

omit hW in
variable (ty sp par) in
/-- **The neutral category of the pieces of a reading**: the pieces with their whole types, the spin dimensions and
parities of the reading, and no further generators. -/
abbrev readingGens : W.Gens where
  pieces := p
  ty := ty
  spin := sp
  parity := par
  idx := Empty
  src := fun k => k.elim
  tgt := fun k => k.elim
  val := fun k => k.elim
  wval := fun k => k.elim

omit hW in
/-- The reading generators satisfy the generator laws. -/
theorem readingGens_laws : (readingGens ty sp par).Laws := ⟨fun k => k.elim⟩

/-- The diagrams cut by an atom are neutral maps at the atom. -/
theorem neutralAt_phys {e : W.Atom} {U V : List (Fin p)} (d : Diag (readingGens ty sp par) U V) :
    W.NeutralAt e (d.phys e.1) :=
  ⟨neutralMap_phys hW readingGens_laws e.2.1 d, by
    rw [phys_cut hW readingGens_laws e.2.1 e.2.2.2.1 e.2.2.1 d, ocut_ocut laws, e.2.2.2.1]⟩

/-- **A reading at an atom reads the diagrams cut by the atom as their fibre readings** (Section 15). -/
theorem AtomReading.omega_phys {e : W.Atom} {ρ : W.AtomReading ty sp par e} (hρ : ρ.Laws) :
    ∀ {U V : List (Fin p)} (d : Diag (readingGens ty sp par) U V), ρ.omega U V (cplx (d.phys e.1)) = d.omega
  | _, _, .id U => hρ.omega_id U
  | _, _, .mul a => hρ.omega_mul a
  | _, _, .unit a => hρ.omega_unit a
  | _, _, .symm a c => hρ.omega_cross a c
  | _, _, .gen k => k.elim
  | _, _, .comp g f => by
    simp only [Diag.phys, Diag.omega]
    rw [hρ.omega_comp _ _ (neutralAt_phys hW f) (neutralAt_phys hW g), AtomReading.omega_phys hρ g,
      AtomReading.omega_phys hρ f]
  | _, _, .tensor f g => by
    simp only [Diag.phys, Diag.omega]
    rw [hρ.omega_tensor _ _ (neutralAt_phys hW f) (neutralAt_phys hW g), AtomReading.omega_phys hρ f,
      AtomReading.omega_phys hρ g]
  | _, _, .adj f => by
    simp only [Diag.phys, Diag.omega]
    rw [hρ.omega_adj _ (neutralAt_phys hW f), AtomReading.omega_phys hρ f]

omit hW in
/-- **The tensor product of two states at the atom** is a state at the atom of the doubled word. -/
theorem neutralAt_otensor_state (hW : W.Laws) {e : W.Atom} (U : List (Fin p)) {x y : R.OMap [] (W.wword (U.map ty))}
    (hx : W.NeutralAt e (U := []) x) (hy : W.NeutralAt e (U := []) y) :
    W.NeutralAt e (U := ([] : List (Fin p)).map ty) (U' := (U ++ U).map ty)
      (ocast R (u' := W.wword (([] : List (Fin p)).map ty)) (by simp [wword]) (W.wword_map_append_ty ty U U).symm
        (otensor laws x y)) := by
  refine ⟨neutralMap_of_heq rfl (List.map_append ..).symm ((heq_ocast _ _ _).trans (heq_ocast _ _ _).symm)
    (neutralMap_otensor hW hx.1 hy.1), ?_⟩
  rw [ocut_ocast, ← otensor_ocut_left laws e.2.1.1, show ocut R e.1 x = x from hx.2]

/-- **The product of two states at the atom is the word product diagram cut by the atom after their tensor
product.** -/
theorem phys_wordMul_state {e : W.Atom} (U : List (Fin p)) {x y : R.OMap [] (W.wword (U.map ty))}
    (hx : W.NeutralAt e (U := []) x) :
    ocomp laws ((Diag.wordMul (G := readingGens ty sp par) U).phys e.1)
      (ocast R (u' := W.wword (([] : List (Fin p)).map ty)) (by simp [wword]) (W.wword_map_append_ty ty U U).symm
        (otensor laws x y)) = W.stateMul _ x y := by
  have h1 : ocomp laws ((Diag.wordMul (G := readingGens ty sp par) U).phys R.unit)
      (ocast R (u' := W.wword (([] : List (Fin p)).map ty)) (by simp [wword]) (W.wword_map_append_ty ty U U).symm
        (otensor laws x y)) = ocomp laws (W.mulWord (U.map ty)) (otensor laws x y) :=
    eq_of_heq (heq_ocomp rfl (W.wword_map_append_ty ty U U) rfl
      (heq_phys_wordMul (G := readingGens ty sp par) hW U) (heq_ocast _ _ _))
  rw [phys_cut hW readingGens_laws e.2.1 e.2.2.2.1 e.2.2.1]
  refine (ocut_ocomp laws _ _ _).symm.trans ?_
  refine (congrArg (ocut R e.1) h1).trans ?_
  refine (ocomp_ocut_right laws e.2.1.1 _ _ (obimod_mulWord hW _).1 (obimod_mulWord hW _).2.1).symm.trans ?_
  have h4 : ocut R e.1 (otensor laws x y) = otensor laws x y := by
    rw [← otensor_ocut_left laws e.2.1.1, show ocut R e.1 x = x from hx.2]
  exact congrArg (ocomp laws (W.mulWord (U.map ty))) h4

/-- **The product of two states at the atom is a state at the atom.** -/
theorem neutralAt_stateMul {e : W.Atom} (U : List (Fin p)) {x y : R.OMap [] (W.wword (U.map ty))}
    (hx : W.NeutralAt e (U := []) x) (hy : W.NeutralAt e (U := []) y) :
    W.NeutralAt e (U := []) (W.stateMul _ x y) := by
  have hd := neutralAt_phys (ty := ty) (sp := fun _ => 0) (par := fun _ _ => 0) hW (e := e)
    (Diag.wordMul (G := readingGens ty (fun _ => 0) (fun _ _ => 0)) U)
  have hT := neutralAt_otensor_state hW U hx hy
  have h : W.NeutralAt e (U := ([] : List (Fin p)).map ty)
      (ocomp laws ((Diag.wordMul (G := readingGens ty (fun _ => 0) (fun _ _ => 0)) U).phys e.1)
        (ocast R (u' := W.wword (([] : List (Fin p)).map ty)) (by simp [wword])
          (W.wword_map_append_ty ty U U).symm (otensor laws x y))) :=
    ⟨neutralMap_ocomp hW hT.1 hd.1, by rw [ocut_ocomp, hd.2]⟩
  rw [phys_wordMul_state hW U hx] at h
  exact h

/-- **A reading at an atom reads the product of two states as the word product of their readings** (Lemma 15.17):
`ω(x ⋆ y) = m_U (ω x ⊗ ω y)`. -/
theorem AtomReading.omega_stateMul {e : W.Atom} {ρ : W.AtomReading ty sp par e} (hρ : ρ.Laws) (U : List (Fin p))
    {x y : R.OMap [] (W.wword (U.map ty))} (hx : W.NeutralAt e (U := []) x) (hy : W.NeutralAt e (U := []) y) :
    ρ.omega [] U (cplx (W.stateMul _ x y)) =
      VerificationData.wordMulMat U * siteKron (ρ.omega [] U (cplx x)) (ρ.omega [] U (cplx y)) := by
  have h2 : ρ.omega [] U (cplx (ocomp laws ((Diag.wordMul (G := readingGens ty sp par) U).phys e.1)
      (ocast R (u' := W.wword (([] : List (Fin p)).map ty)) (by simp [wword]) (W.wword_map_append_ty ty U U).symm
        (otensor laws x y)))) =
      ρ.omega (U ++ U) U (cplx ((Diag.wordMul (G := readingGens ty sp par) U).phys e.1)) *
        ρ.omega [] (U ++ U) (cplx (ocast R (u' := W.wword (([] : List (Fin p)).map ty)) (by simp [wword])
          (W.wword_map_append_ty ty U U).symm (otensor laws x y))) :=
    hρ.omega_comp _ _ (neutralAt_otensor_state hW U hx hy) (neutralAt_phys hW _)
  have h3 : ρ.omega [] (U ++ U) (cplx (ocast R (u' := W.wword (([] : List (Fin p)).map ty)) (by simp [wword])
      (W.wword_map_append_ty ty U U).symm (otensor laws x y))) =
      siteKron (ρ.omega [] U (cplx x)) (ρ.omega [] U (cplx y)) :=
    hρ.omega_tensor (U := []) (V := U) (U' := []) (V' := U) x y hx hy
  refine ((congrArg (fun X => ρ.omega [] U (cplx X)) (phys_wordMul_state hW U hx).symm).trans h2).trans ?_
  rw [h3, AtomReading.omega_phys hW hρ, Diag.omega_wordMul_eq]
  rfl

/-- **The operator of the product of two states at the atom is the product of their operators.** -/
theorem AtomReading.op_stateMul {e : W.Atom} {ρ : W.AtomReading ty sp par e} (hρ : ρ.Laws) (U : List (Fin p))
    {x y : R.OMap [] (W.wword (U.map ty))} (hx : W.NeutralAt e (U := []) x) (hy : W.NeutralAt e (U := []) y) :
    ρ.op U (W.stateMul _ x y) = ρ.op U x * ρ.op U y := by
  rw [← opOf_opCoordsOf (parity := par) U (ρ.op U x * ρ.op U y), ← VerificationData.opCoordsOf_mul,
    ρ.opCoords_op U x, ρ.opCoords_op U y]
  unfold AtomReading.op
  rw [AtomReading.omega_stateMul hW hρ U hx hy]
  rfl

end Reading

end WholeLifts

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
