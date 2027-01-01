module

public import SymPlGH.Evaluation.Odd.Record.Opened.OpenedInvariants
public import SymPlGH.Evaluation.Odd.Record.PhaseInterface
public import SymPlGH.Evaluation.Odd.Record.VerificationSyntax

/-!
# The neutral side of the phase calculation over an abstract action

Lemmas 15.17 and 15.24 and Theorem 15.20.

* `PhaseAction S`: over the shared data `S` (pieces, letters, spin spaces, readers), the neutral word of a word of
  pieces with the uncut structure maps of its letters and its unit state, and the action of the states of a word on
  its physical word (Section 15); `PhaseAction.Laws`.
* `PhaseComp A`: one member, a central self-adjoint idempotent `e` with its actual neutral maps (Section 15) and
  the complex fibre `ω` (Section 15), with the laws of a faithful monoidal even `*`-functor reading the letter
  algebras as `End(S_a)` (Section 15). `PhaseComp.NMor` is the category of the actual maps, with composition, tensor
  product, adjoint, the identity, the letter algebra structure, the symmetry, the letter carried left
  (`NMor.moveLeft`), the product of the neutral algebra of a word (`NMor.wordMul`, `wordProd`), and the laws of `ω` on
  them (`NMor.ω_comp`, …, `NMor.ω_injective`).
* `PhaseComp.Realization`: the algebraic realization of Lemma 15.24 at one member.
* `PhaseFamily A`: the members reached along the words of pieces (`trm`, Lemma 15.17: `e Y_U = Y_U k`) and the transport
  of the actual maps from the member at the right end of a word to the member at its left end, with its inverse;
  `PhaseFamily.Laws`: the transports are bijections of the actual maps preserving composition, tensor product, adjoint
  and the structure maps, and a transported state placed after a word acts there by its own action, the readers acting
  on the rest (the gap law, Lemma 15.17 and Theorem 15.20).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Overlap (SiteMatrix siteKron siteAdj siteSwap siteMul siteUnit parityOp)
open RecordDatum
open scoped BigOperators

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

/-- **The readers around an operator of the middle word**: `Θ_L ⊗ B ⊗ Θ_R`. -/
def VerShared.readersAround (S : VerShared R laws) (Lw M Rw : List (Fin S.pieces))
    (B : R.OMap (M.map S.base) (M.map S.base)) : R.OMap ((Lw ++ M ++ Rw).map S.base) ((Lw ++ M ++ Rw).map S.base) :=
  ocast R (by simp) (by simp)
    (otensor laws (otensor laws (readerWord laws S.reader Lw) B) (readerWord laws S.reader Rw))

/-- **The neutral side of the phase calculation** over the shared data `S` (for Lemma 15.23): the neutral
word of a word of pieces, the uncut neutral projection of a word, product and unit of a letter, the symmetry of two
letters and the unit state of a word, the action of the states of a word on its physical word, and the corner of the
action, a central idempotent on which the unit state acts as the readers (the identity of `R` on a verification datum,
an atom of the central elements passing the letters on the whole lifts). -/
structure PhaseAction (S : VerShared R laws) where
  nw : List (Fin S.pieces) → List (Fin R.letters)
  nw_nil : nw [] = []
  nw_append : ∀ U V, nw (U ++ V) = nw U ++ nw V
  projWord : ∀ U, R.OMap (nw U) (nw U)
  mul : ∀ a, R.OMap (nw [a, a]) (nw [a])
  unit : ∀ a, R.OMap (nw []) (nw [a])
  symm : ∀ a c, R.OMap (nw [a, c]) (nw [c, a])
  unitState : ∀ U, R.OMap (nw []) (nw U)
  act : ∀ U, R.OMap (nw []) (nw U) →ₗ[L.K] R.OMap (U.map S.base) (U.map S.base)
  corner : R.Reg → L.K

namespace PhaseAction

variable {S : VerShared R laws} (A : PhaseAction S)

/-- **A state of the middle word placed between the unit states**: `u_L ⊗ y ⊗ u_R`. -/
def placeMid (Lw M Rw : List (Fin S.pieces)) (y : R.OMap (A.nw []) (A.nw M)) :
    R.OMap (A.nw []) (A.nw (Lw ++ M ++ Rw)) :=
  ocast R (by rw [A.nw_nil]; rfl) (by simp [A.nw_append])
    (otensor laws (otensor laws (A.unitState Lw) y) (A.unitState Rw))

/-- **The laws of the neutral side** (Section 15): the neutral projections are self-adjoint
bimodule idempotents, letter by letter; the unit state is the tensor product of the letter units; the corner is a
central self-adjoint idempotent; the readers are bimodule maps; the action carries bimodule states to bimodule maps,
commutes with central cuts, lands in the range of the readers, and the unit state acts on the corner as the readers of
the word. -/
structure Laws : Prop where
  projWord_nil : A.projWord [] = ocast R A.nw_nil.symm A.nw_nil.symm (oid laws [])
  projWord_append : ∀ U V, A.projWord (U ++ V) =
    ocast R (A.nw_append U V).symm (A.nw_append U V).symm (otensor laws (A.projWord U) (A.projWord V))
  projWord_idem : ∀ U, ocomp laws (A.projWord U) (A.projWord U) = A.projWord U
  projWord_adj : ∀ U, oadj laws (A.projWord U) = A.projWord U
  obimod_projWord : ∀ U, R.OBimod laws (A.projWord U)
  unitState_nil : A.unitState [] = ocast R A.nw_nil.symm A.nw_nil.symm (oid laws [])
  unitState_append : ∀ U V, A.unitState (U ++ V) =
    ocast R (by rw [A.nw_nil]; rfl) (A.nw_append U V).symm (otensor laws (A.unitState U) (A.unitState V))
  unitState_single : ∀ a, A.unitState [a] = A.unit a
  corner_central : R.IsCentral A.corner
  corner_idem : R.prod A.corner A.corner = A.corner
  corner_star : R.star A.corner = A.corner
  obimod_reader : ∀ a, R.OBimod laws (S.reader a)
  obimod_act : ∀ U (x : R.OMap (A.nw []) (A.nw U)), R.OBimod laws x → R.OBimod laws (A.act U x)
  act_ocut : ∀ U {z : R.Reg → L.K}, R.IsCentral z → ∀ x, A.act U (ocut R z x) = ocut R z (A.act U x)
  readerWord_act : ∀ U (x : R.OMap (A.nw []) (A.nw U)), R.OBimod laws x →
    ocomp laws (readerWord laws S.reader U) (A.act U x) = A.act U x
  act_unitState : ∀ U, ocut R A.corner (A.act U (A.unitState U)) = ocut R A.corner (readerWord laws S.reader U)

end PhaseAction

/-- **A member of the phase calculation** (for Lemma 15.23): a central self-adjoint idempotent `e`
below the corner of the action, the pieces read at `e`, the actual neutral maps at `e` and the complex fibre `ω`: the
actual maps are cut by `e`,
compressed by the neutral projections, bimodule maps, contain the cut structure maps and are closed under composition,
tensor product and adjoint; `ω` is a faithful even monoidal `*`-functor on them reading the letter algebras of the read
pieces as `End(S_a)` and the symmetry as the super flip; the actual states of the empty word are the scalars on `e`. -/
structure PhaseComp {S : VerShared R laws} (A : PhaseAction S) where
  comp : R.Reg → L.K
  comp_central : R.IsCentral comp
  comp_idem : R.prod comp comp = comp
  comp_star : R.star comp = comp
  comp_ne_zero : comp ≠ 0
  comp_corner : R.prod comp A.corner = comp
  Live : Fin S.pieces → Prop
  dead_zero : ∀ p, ¬ Live p → ocut R comp (A.projWord [p]) = 0
  actual : ∀ U V : List (Fin S.pieces), Submodule L.K (R.OMap (A.nw U) (A.nw V))
  omega : ∀ U V : List (Fin S.pieces), R.OMapC (A.nw U) (A.nw V) →ₗ[ℂ] SiteMatrix ℂ (pieceSites S.spin S.parity) U V
  actual_cut : ∀ U V f, f ∈ actual U V → ocut R comp f = f
  actual_proj : ∀ U V f, f ∈ actual U V → ocomp laws (A.projWord V) (ocomp laws f (A.projWord U)) = f
  actual_bimodule : ∀ {U V} f, f ∈ actual U V → R.OBimod laws f
  id_mem : ∀ U, ocut R comp (A.projWord U) ∈ actual U U
  mul_mem : ∀ a, ocut R comp (A.mul a) ∈ actual [a, a] [a]
  unit_mem : ∀ a, ocut R comp (A.unit a) ∈ actual [] [a]
  symm_mem : ∀ a c, ocut R comp (A.symm a c) ∈ actual [a, c] [c, a]
  comp_mem : ∀ {U V W} (f : R.OMap (A.nw U) (A.nw V)) (g : R.OMap (A.nw V) (A.nw W)),
    f ∈ actual U V → g ∈ actual V W → ocomp laws g f ∈ actual U W
  tensor_mem : ∀ {U V U' V'} (f : R.OMap (A.nw U) (A.nw V)) (g : R.OMap (A.nw U') (A.nw V')),
    f ∈ actual U V → g ∈ actual U' V' →
      ocast R (A.nw_append U U').symm (A.nw_append V V').symm (otensor laws f g) ∈ actual (U ++ U') (V ++ V')
  adj_mem : ∀ {U V} (f : R.OMap (A.nw U) (A.nw V)), f ∈ actual U V → oadj laws f ∈ actual V U
  omega_comp : ∀ {U V W} (f : R.OMap (A.nw U) (A.nw V)) (g : R.OMap (A.nw V) (A.nw W)),
    f ∈ actual U V → g ∈ actual V W → omega U W (cplx (ocomp laws g f)) = omega V W (cplx g) * omega U V (cplx f)
  omega_id : ∀ U, (∀ p ∈ U, Live p) → omega U U (cplx (ocut R comp (A.projWord U))) = 1
  omega_tensor : ∀ {U V U' V'} (f : R.OMap (A.nw U) (A.nw V)) (g : R.OMap (A.nw U') (A.nw V')),
    f ∈ actual U V → g ∈ actual U' V' →
      omega (U ++ U') (V ++ V') (cplx (ocast R (A.nw_append U U').symm (A.nw_append V V').symm (otensor laws f g))) =
        siteKron (omega U V (cplx f)) (omega U' V' (cplx g))
  omega_adj : ∀ {U V} (f : R.OMap (A.nw U) (A.nw V)), f ∈ actual U V →
    omega V U (cplx (oadj laws f)) = siteAdj (starRingEnd ℂ) (omega U V (cplx f))
  omega_faithful_span : ∀ {U V} (s : Finset (R.OMap (A.nw U) (A.nw V))) (z : R.OMap (A.nw U) (A.nw V) → ℂ),
    (∀ f ∈ s, f ∈ actual U V) → ∑ f ∈ s, z f • omega U V (cplx f) = 0 → ∑ f ∈ s, z f • cplx f = 0
  omega_even : ∀ {U V} (f : R.OMap (A.nw U) (A.nw V)), f ∈ actual U V →
    omega U V (cplx f) * parityOp (S := pieceSites S.spin S.parity) U =
      parityOp (S := pieceSites S.spin S.parity) V * omega U V (cplx f)
  omega_mul : ∀ a, Live a →
    omega [a, a] [a] (cplx (ocut R comp (A.mul a))) = siteMul (S := pieceSites S.spin S.parity) a
  omega_unit : ∀ a, Live a →
    omega [] [a] (cplx (ocut R comp (A.unit a))) = siteUnit (S := pieceSites S.spin S.parity) a
  omega_symm : ∀ a c, Live a → Live c →
    omega [a, c] [c, a] (cplx (ocut R comp (A.symm a c))) = siteSwap (S := pieceSites S.spin S.parity) a c
  unit_scalar : ∀ g ∈ actual [] [], ∃ c : L.K, g = c • ocut R comp (A.projWord [])

namespace PhaseComp

variable {S : VerShared R laws} {A : PhaseAction S} (C : PhaseComp A)

/-- A word of read pieces. -/
def LiveWord (U : List (Fin S.pieces)) : Prop := ∀ p ∈ U, C.Live p

/-- **`ω` is faithful on each actual map.** -/
theorem omega_faithful {U V : List (Fin S.pieces)} (f : R.OMap (A.nw U) (A.nw V)) (hf : f ∈ C.actual U V)
    (h0 : C.omega U V (cplx f) = 0) : f = 0 := by
  have h := C.omega_faithful_span {f} (fun _ => 1) (by simpa using hf) (by simp [h0])
  simp only [Finset.sum_singleton, one_smul] at h
  ext i j
  have hij := congrFun (congrFun h i) j
  simpa [cplx] using hij

/-- **The actual neutral maps** from `U` to `W`. -/
def NMor (U W : List (Fin S.pieces)) : Type := {f : R.OMap (A.nw U) (A.nw W) // f ∈ C.actual U W}

variable {C}

/-- The reading of an actual map by the fibre. -/
def NMor.ω {U W : List (Fin S.pieces)} (f : C.NMor U W) : SiteMatrix ℂ (pieceSites S.spin S.parity) U W :=
  C.omega U W (cplx f.1)

/-- Composition (`g ∘ f`). -/
def NMor.comp {U W X : List (Fin S.pieces)} (g : C.NMor W X) (f : C.NMor U W) : C.NMor U X :=
  ⟨ocomp laws g.1 f.1, C.comp_mem f.1 g.1 f.2 g.2⟩

/-- Tensor product. -/
def NMor.tensor {U W U' W' : List (Fin S.pieces)} (f : C.NMor U W) (g : C.NMor U' W') : C.NMor (U ++ U') (W ++ W') :=
  ⟨ocast R (A.nw_append U U').symm (A.nw_append W W').symm (otensor laws f.1 g.1), C.tensor_mem f.1 g.1 f.2 g.2⟩

/-- Adjoint. -/
def NMor.adj {U W : List (Fin S.pieces)} (f : C.NMor U W) : C.NMor W U := ⟨oadj laws f.1, C.adj_mem f.1 f.2⟩

variable (C)

/-- The identity of a word: the neutral projection cut by `e`. -/
def NMor.id (U : List (Fin S.pieces)) : C.NMor U U := ⟨ocut R C.comp (A.projWord U), C.id_mem U⟩

/-- The product of a letter algebra. -/
def NMor.mul (a : Fin S.pieces) : C.NMor [a, a] [a] := ⟨ocut R C.comp (A.mul a), C.mul_mem a⟩

/-- The unit of a letter algebra. -/
def NMor.unit (a : Fin S.pieces) : C.NMor [] [a] := ⟨ocut R C.comp (A.unit a), C.unit_mem a⟩

/-- The symmetry of two letter algebras. -/
def NMor.symm (a c : Fin S.pieces) : C.NMor [a, c] [c, a] := ⟨ocut R C.comp (A.symm a c), C.symm_mem a c⟩

/-- **The letter `a` carried left past the word `U`** by the symmetries. -/
def NMor.moveLeft (a : Fin S.pieces) : ∀ U W : List (Fin S.pieces), C.NMor (U ++ a :: W) (a :: (U ++ W))
  | [], W => NMor.id C (a :: W)
  | b :: U, W => ((NMor.symm C b a).tensor (NMor.id C (U ++ W))).comp
      ((NMor.id C [b]).tensor (NMor.moveLeft a U W))

/-- **The product of the neutral algebra of a word**: the letters of the second factor carried to their partners and
multiplied letter by letter. -/
def NMor.wordMul : ∀ U : List (Fin S.pieces), C.NMor (U ++ U) U
  | [] => NMor.id C []
  | a :: U => ((NMor.mul C a).tensor (NMor.wordMul U)).comp ((NMor.id C [a]).tensor (NMor.moveLeft C a U U))

variable {C}

/-- The product of two states of a word in its neutral algebra. -/
def wordProd {U : List (Fin S.pieces)} (p q : C.NMor [] U) : C.NMor [] U := (NMor.wordMul C U).comp (p.tensor q)

/-- The fibre of a composite of neutral maps is the product of their fibres. -/
theorem NMor.ω_comp {U W X : List (Fin S.pieces)} (g : C.NMor W X) (f : C.NMor U W) : (g.comp f).ω = g.ω * f.ω :=
  C.omega_comp f.1 g.1 f.2 g.2

/-- The fibre of a tensor product of neutral maps is the site Kronecker product of their fibres. -/
theorem NMor.ω_tensor {U W U' W' : List (Fin S.pieces)} (f : C.NMor U W) (g : C.NMor U' W') :
    (f.tensor g).ω = siteKron f.ω g.ω :=
  C.omega_tensor f.1 g.1 f.2 g.2

/-- The fibre of the adjoint of a neutral map is the conjugate site adjoint of its fibre. -/
theorem NMor.ω_adj {U W : List (Fin S.pieces)} (f : C.NMor U W) : f.adj.ω = siteAdj (starRingEnd ℂ) f.ω :=
  C.omega_adj f.1 f.2

/-- The identity of a word of read pieces reads as the identity. -/
theorem NMor.ω_id (U : List (Fin S.pieces)) (hU : C.LiveWord U) : (NMor.id C U).ω = 1 := C.omega_id U hU

/-- The fibre of the neutral product at a live piece is the site product. -/
theorem NMor.ω_mul (a : Fin S.pieces) (ha : C.Live a) :
    (NMor.mul C a).ω = siteMul (S := pieceSites S.spin S.parity) a :=
  C.omega_mul a ha

/-- The fibre of the neutral unit at a live piece is the site unit. -/
theorem NMor.ω_unit (a : Fin S.pieces) (ha : C.Live a) :
    (NMor.unit C a).ω = siteUnit (S := pieceSites S.spin S.parity) a :=
  C.omega_unit a ha

/-- The fibre of the neutral symmetry of two live pieces is the site swap. -/
theorem NMor.ω_symm (a c : Fin S.pieces) (ha : C.Live a) (hc : C.Live c) :
    (NMor.symm C a c).ω = siteSwap (S := pieceSites S.spin S.parity) a c :=
  C.omega_symm a c ha hc

/-- `ω` is faithful on the actual maps. -/
theorem NMor.ω_injective {U W : List (Fin S.pieces)} {f g : C.NMor U W} (h : f.ω = g.ω) : f = g := by
  have hsub : (f.1 - g.1) ∈ C.actual U W := Submodule.sub_mem _ f.2 g.2
  have hω : C.omega U W (cplx (f.1 - g.1)) = 0 := by
    have : cplx (f.1 - g.1) = cplx f.1 - cplx g.1 := by
      ext i j; simp [cplx, Matrix.map_apply]
    rw [this, map_sub]
    exact sub_eq_zero.mpr h
  exact Subtype.ext (sub_eq_zero.mp (C.omega_faithful _ hsub hω))

variable (C)

/-- **The algebraic realization of Lemma 15.24 at a member** (Theorem 15.20): a subcategory `dom` of the actual maps,
closed under composition, tensor product and adjoint and containing the structure maps, with a fibre functor `ω′` over
`L′`, semilinear over `ι`, with the laws of a faithful even symmetric `*`-functor for the conjugation of `L′` and the
letter algebras of the read pieces read as `End(S_a)`. -/
structure Realization (P : PhaseRecipe R laws) where
  dom : ∀ U W : List (Fin S.pieces), Submodule L.K (R.OMap (A.nw U) (A.nw W))
  dom_le : ∀ U W, dom U W ≤ C.actual U W
  omega' : ∀ U W : List (Fin S.pieces), R.OMap (A.nw U) (A.nw W) →ₛₗ[P.ι]
    SiteMatrix P.L'.K (pieceSites S.spin S.parity) U W
  id_mem : ∀ U, ocut R C.comp (A.projWord U) ∈ dom U U
  mul_mem : ∀ a, ocut R C.comp (A.mul a) ∈ dom [a, a] [a]
  unit_mem : ∀ a, ocut R C.comp (A.unit a) ∈ dom [] [a]
  symm_mem : ∀ a c, ocut R C.comp (A.symm a c) ∈ dom [a, c] [c, a]
  comp_mem : ∀ {U W X} (f : R.OMap (A.nw U) (A.nw W)) (g : R.OMap (A.nw W) (A.nw X)),
    f ∈ dom U W → g ∈ dom W X → ocomp laws g f ∈ dom U X
  tensor_mem : ∀ {U W U' W'} (f : R.OMap (A.nw U) (A.nw W)) (g : R.OMap (A.nw U') (A.nw W')),
    f ∈ dom U W → g ∈ dom U' W' →
      ocast R (A.nw_append U U').symm (A.nw_append W W').symm (otensor laws f g) ∈ dom (U ++ U') (W ++ W')
  adj_mem : ∀ {U W} (f : R.OMap (A.nw U) (A.nw W)), f ∈ dom U W → oadj laws f ∈ dom W U
  omega'_comp : ∀ {U W X} (f : R.OMap (A.nw U) (A.nw W)) (g : R.OMap (A.nw W) (A.nw X)),
    f ∈ dom U W → g ∈ dom W X → omega' U X (ocomp laws g f) = omega' W X g * omega' U W f
  omega'_id : ∀ U, C.LiveWord U → omega' U U (ocut R C.comp (A.projWord U)) = 1
  omega'_tensor : ∀ {U W U' W'} (f : R.OMap (A.nw U) (A.nw W)) (g : R.OMap (A.nw U') (A.nw W')),
    f ∈ dom U W → g ∈ dom U' W' →
      omega' (U ++ U') (W ++ W') (ocast R (A.nw_append U U').symm (A.nw_append W W').symm (otensor laws f g)) =
        siteKron (omega' U W f) (omega' U' W' g)
  omega'_adj : ∀ {U W} (f : R.OMap (A.nw U) (A.nw W)), f ∈ dom U W →
    omega' W U (oadj laws f) = siteAdj P.conj' (omega' U W f)
  omega'_faithful : ∀ {U W} (f : R.OMap (A.nw U) (A.nw W)), f ∈ dom U W → omega' U W f = 0 → f = 0
  omega'_even : ∀ {U W} (f : R.OMap (A.nw U) (A.nw W)), f ∈ dom U W →
    omega' U W f * parityOp (S := pieceSites S.spin S.parity) U =
      parityOp (S := pieceSites S.spin S.parity) W * omega' U W f
  omega'_mul : ∀ a, C.Live a → omega' [a, a] [a] (ocut R C.comp (A.mul a)) = siteMul (S := pieceSites S.spin S.parity) a
  omega'_unit : ∀ a, C.Live a → omega' [] [a] (ocut R C.comp (A.unit a)) = siteUnit (S := pieceSites S.spin S.parity) a
  omega'_symm : ∀ a c, C.Live a → C.Live c →
    omega' [a, c] [c, a] (ocut R C.comp (A.symm a c)) = siteSwap (S := pieceSites S.spin S.parity) a c

end PhaseComp

/-- **The members reached along the words of pieces** (Section 15): members indexed by `ι`; the member
`trm i U` reached at the right end of `U` from the member `i` at its left end (`none` when the word vanishes there); and
the transport `tau U` of the neutral maps from the member at the right end of `U` to the member at its left end, with
its inverse `tauInv U`. -/
structure PhaseFamily {S : VerShared R laws} (A : PhaseAction S) where
  ι : Type
  F : ι → PhaseComp A
  trm : ι → List (Fin S.pieces) → Option ι
  tau : List (Fin S.pieces) → ∀ U V, R.OMap (A.nw U) (A.nw V) →ₗ[L.K] R.OMap (A.nw U) (A.nw V)
  tauInv : List (Fin S.pieces) → ∀ U V, R.OMap (A.nw U) (A.nw V) →ₗ[L.K] R.OMap (A.nw U) (A.nw V)

namespace PhaseFamily

variable {S : VerShared R laws} {A : PhaseAction S} (F : PhaseFamily A)

/-- **The laws of the members and their transports** (Lemmas 15.17 and 15.24 and Theorem 15.20): the member reached
along a concatenation is reached in two steps; the readers of a word cut by the member at its left end are the readers
cut on the right by the member at its right end, and vanish when no member is reached; along a word reaching `k` from
`i` the transport is a bijection from the actual maps at `k` onto those at `i`, inverse to `tauInv`, preserving
composition, tensor product, adjoint and the cut structure maps, and composing along concatenations; and a state at
`k` transported to `i` and placed after the word, between the unit states, acts there by its action at `k`, the readers
acting on the rest (the gap law). -/
structure Laws : Prop where
  trm_nil : ∀ i, F.trm i [] = some i
  trm_append : ∀ i Lw M, F.trm i (Lw ++ M) = (F.trm i Lw).bind fun k => F.trm k M
  trm_some : ∀ i Lw k, F.trm i Lw = some k →
    ocut R (F.F i).comp (readerWord laws S.reader Lw) = rcut laws (F.F k).comp (readerWord laws S.reader Lw)
  trm_none : ∀ i Lw, F.trm i Lw = none → ocut R (F.F i).comp (readerWord laws S.reader Lw) = 0
  tau_nil : ∀ U V f, F.tau [] U V f = f
  tau_append : ∀ Lw M U V f, F.tau (Lw ++ M) U V f = F.tau Lw U V (F.tau M U V f)
  tau_mem : ∀ i Lw k, F.trm i Lw = some k → ∀ U V f, f ∈ (F.F k).actual U V → F.tau Lw U V f ∈ (F.F i).actual U V
  tauInv_mem : ∀ i Lw k, F.trm i Lw = some k → ∀ U V g, g ∈ (F.F i).actual U V →
    F.tauInv Lw U V g ∈ (F.F k).actual U V
  tauInv_tau : ∀ i Lw k, F.trm i Lw = some k → ∀ U V f, f ∈ (F.F k).actual U V → F.tauInv Lw U V (F.tau Lw U V f) = f
  tau_tauInv : ∀ i Lw k, F.trm i Lw = some k → ∀ U V g, g ∈ (F.F i).actual U V → F.tau Lw U V (F.tauInv Lw U V g) = g
  tau_comp : ∀ i Lw k, F.trm i Lw = some k → ∀ {U V W} (f : R.OMap (A.nw U) (A.nw V)) (g : R.OMap (A.nw V) (A.nw W)),
    f ∈ (F.F k).actual U V → g ∈ (F.F k).actual V W →
      F.tau Lw U W (ocomp laws g f) = ocomp laws (F.tau Lw V W g) (F.tau Lw U V f)
  tau_tensor : ∀ i Lw k, F.trm i Lw = some k → ∀ {U V U' V'} (f : R.OMap (A.nw U) (A.nw V))
    (g : R.OMap (A.nw U') (A.nw V')), f ∈ (F.F k).actual U V → g ∈ (F.F k).actual U' V' →
      F.tau Lw (U ++ U') (V ++ V') (ocast R (A.nw_append U U').symm (A.nw_append V V').symm (otensor laws f g)) =
        ocast R (A.nw_append U U').symm (A.nw_append V V').symm (otensor laws (F.tau Lw U V f) (F.tau Lw U' V' g))
  tau_adj : ∀ i Lw k, F.trm i Lw = some k → ∀ {U V} (f : R.OMap (A.nw U) (A.nw V)), f ∈ (F.F k).actual U V →
    F.tau Lw V U (oadj laws f) = oadj laws (F.tau Lw U V f)
  tau_id : ∀ i Lw k, F.trm i Lw = some k → ∀ U,
    F.tau Lw U U (ocut R (F.F k).comp (A.projWord U)) = ocut R (F.F i).comp (A.projWord U)
  tau_mul : ∀ i Lw k, F.trm i Lw = some k → ∀ a,
    F.tau Lw [a, a] [a] (ocut R (F.F k).comp (A.mul a)) = ocut R (F.F i).comp (A.mul a)
  tau_unit : ∀ i Lw k, F.trm i Lw = some k → ∀ a,
    F.tau Lw [] [a] (ocut R (F.F k).comp (A.unit a)) = ocut R (F.F i).comp (A.unit a)
  tau_symm : ∀ i Lw k, F.trm i Lw = some k → ∀ a c,
    F.tau Lw [a, c] [c, a] (ocut R (F.F k).comp (A.symm a c)) = ocut R (F.F i).comp (A.symm a c)
  act_gap : ∀ i Lw k, F.trm i Lw = some k → ∀ (M Rw : List (Fin S.pieces)) (x : R.OMap (A.nw []) (A.nw M)),
    x ∈ (F.F k).actual [] M →
      ocut R (F.F i).comp (A.act (Lw ++ M ++ Rw) (A.placeMid Lw M Rw (F.tau Lw [] M x))) =
        ocut R (F.F i).comp (S.readersAround Lw M Rw (A.act M x))

end PhaseFamily

end SymPlGH.Evaluation.Odd.Record
