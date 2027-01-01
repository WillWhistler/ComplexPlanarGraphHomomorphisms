module

public import SymPlGH.Evaluation.Odd.Record.Piece.PieceCorners
public import SymPlGH.Evaluation.Odd.Record.Opened.OpenedCuts
public import SymPlGH.Evaluation.Odd.Record.Opened.OpenedCutsOn
public import SymPlGH.Evaluation.Odd.Record.RecordFamily
public import SymPlGH.Evaluation.Odd.Record.TransportPasses
public import SymPlGH.Evaluation.Odd.Record.VerificationPieces
public import SymPlGH.Evaluation.Odd.Record.RootTermLinear

@[expose] public section

attribute [local simp] Function.swap

/-!
# The whole neutral lifts, their neutral maps and the members

Lemma 15.17 (the whole lifted vacuum, its passages and crossings),
Lemma 15.16 (the projection rule on the whole neutral lifts),
Lemma 15.17 (the vacuum blocks, the selected pieces and their readers).

The neutral letter of a piece is the whole product of its two transported vacuum algebras; it is defined on the whole
incidence, and acts on the actual reader only where the reader lives. A family of such whole letters is recorded as
whole types (`WholeLifts`): an ambient opened word and a range projection for each type, its product and unit with
loops `dim` on the incidence `inc`, its passage through every letter and its crossing with every type. A word of whole
types has the concatenated ambient word (`wword`), and the passages and crossings of words are the cables of those of
the types (`passWord`, `passPhys`, `crossT`).

* `WholeLifts.Laws`: the laws of the whole lifts (ranges, the dagger Frobenius laws with loops `dim` on the incidence,
  the separability law, the crossing as the compressed passage of a type through the ambient word of the other, the
  unitary passages, their naturality, the mixed braid, the cup and cap squares, the closure under the slot moves).
* `WholeLifts.ReaderLaws`: the projection rule for the readers of the pieces and their mates, on targets.
* `WholeLifts.NeutralMap`: the bimodule maps between words of whole types, compressed by the range projections, that
  every whole type passes (the neutral maps); the physical letters are not tested.
* `WholeLifts.Scalar`: the scalar algebra, the central elements acting equally on both sides of every whole type; its
  atoms (`WholeLifts.Atom`) are the members.
* `WholeLifts.reach`, `WholeLifts.trm`: the atom reached through a piece (`e Y = Y k`) and along a word of pieces; the
  reader equalities on success (`WholeLifts.trm_some`).
* `WholeLifts.LocalCharts`: the whole letter of each piece and its chart `P_a : A_a → F_a`, with its laws
  (`LocalCharts.Laws`: the algebra map, the passage of the whole types, `P_a^† P_a = p_a` and `P_a P_a^† = 1`).
* `WholeLifts.transport`, `WholeLifts.transportInv` and their paths: the transport of neutral maps through a piece, from
  its right atom to its left atom, as one normalized contraction, and its inverse by the mate.
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)
open Matrix

namespace RecordDatum

variable {L : ExactFieldPresentation}

/-- **The whole neutral lifts on an incidence** (Lemma 15.17): whole types, each with an ambient opened word,
a range projection, its product and unit with loops `dim` on the incidence `inc`, its passage through every letter and
its crossing with every type, the slot translates of the types, and a group of slot moves. -/
structure WholeLifts (R : RecordDatum L) (laws : R.Laws) where
  T : Type
  word : T → List (Fin R.letters)
  proj : ∀ t, R.OMap (word t) (word t)
  mul : ∀ t, R.OMap (word t ++ word t) (word t)
  unit : ∀ t, R.OMap [] (word t)
  dim : T → ℕ
  inc : T → R.Reg → L.K
  pass : ∀ (t : T) (c : Fin R.letters), R.OMap (word t ++ [c]) ([c] ++ word t)
  cross : ∀ t t' : T, R.OMap (word t ++ word t') (word t' ++ word t)
  slot : R.Perms → T → T
  slotGroup : Subgroup R.Perms

variable {R : RecordDatum L} {laws : R.Laws} {p : ℕ} {base : Fin p → Fin R.letters}

variable (laws) in
/-- **The product of the letter algebra `F_c = c c^v`**: the cap in the middle. -/
def pieceMul (c : Fin R.letters) : R.OMap ([c, R.dual c] ++ [c, R.dual c]) [c, R.dual c] :=
  ocast R (by simp) (by simp) (otensor laws (oid laws [c]) (otensor laws (ocap laws c) (oid laws [R.dual c])))

variable (laws) in
/-- **The left bend of a piece with its reader**, `cap (1 ⊗ Θ_a)`. -/
def pieceCap (rd : R.PieceReaders base) (a : Fin p) : R.OMap [R.dual (base a), base a] [] :=
  ocomp laws (ocap laws (base a)) (otensor laws (oid laws [R.dual (base a)]) (rd a))

variable (laws) in
/-- **The right partial trace over the reader of a piece**: the right leg closed by the cup of its letter and the
adjoint of the bent reader. -/
def pieceTrR (rd : R.PieceReaders base) (a : Fin p) {X X' : List (Fin R.letters)}
    (g : R.OMap (X ++ [base a]) (X' ++ [base a])) : R.OMap X X' :=
  ocast R (List.append_nil X) (List.append_nil X')
    (ocomp laws (otensor laws (oid laws X') (oadj laws (pieceCup laws rd a)))
      (ocast R (u' := X ++ []) rfl (by simp)
        (ocomp laws (otensor laws g (oid laws [R.dual (base a)]))
          (ocast R (u' := X ++ []) rfl (by simp) (otensor laws (oid laws X) (ocup laws (base a)))))))

variable (laws) in
/-- **The left partial trace over the reader of a piece**: the left leg closed by the left bend with the reader and its
adjoint. -/
def pieceTrL (rd : R.PieceReaders base) (a : Fin p) {X X' : List (Fin R.letters)}
    (g : R.OMap ([base a] ++ X) ([base a] ++ X')) : R.OMap X X' :=
  ocast R (List.nil_append X) (List.nil_append X')
    (ocomp laws (otensor laws (pieceCap laws rd a) (oid laws X'))
      (ocast R (u' := [] ++ X) rfl (by simp)
        (ocomp laws (otensor laws (oid laws [R.dual (base a)]) g)
          (ocast R (u' := [] ++ X) rfl (by simp) (otensor laws (oadj laws (pieceCap laws rd a)) (oid laws X))))))

namespace WholeLifts

variable (W : R.WholeLifts laws)

/-- **The ambient word of a word of whole types.** -/
def wword (U : List W.T) : List (Fin R.letters) := (U.map W.word).flatten

/-- The word of the empty list of types is empty. -/
theorem wword_nil : W.wword [] = [] := rfl

/-- The word of `t :: U` is the word of `t` followed by that of `U`. -/
theorem wword_cons (t : W.T) (U : List W.T) : W.wword (t :: U) = W.word t ++ W.wword U := by
  simp [wword]

/-- The word of a concatenation of types is the concatenation. -/
theorem wword_append (U V : List W.T) : W.wword (U ++ V) = W.wword U ++ W.wword V := by
  simp [wword]

/-- **The passage of a word of whole types through a letter**, by cabling. -/
def passWord (c : Fin R.letters) : ∀ U : List W.T, R.OMap (W.wword U ++ [c]) ([c] ++ W.wword U)
  | [] => ocast R (by simp [wword]) (by simp [wword]) (oid laws [c])
  | t :: U => ocast R (by simp [wword]) (by simp [wword])
      (ocomp laws (otensor laws (W.pass t c) (oid laws (W.wword U)))
        (ocast R (v' := (W.word t ++ [c]) ++ W.wword U) rfl (by simp)
          (otensor laws (oid laws (W.word t)) (passWord c U))))

/-- **The passage of a whole type through a physical word**, by cabling. -/
def passPhys (t : W.T) : ∀ w : List (Fin R.letters), R.OMap (W.word t ++ w) (w ++ W.word t)
  | [] => ocast R (by simp) (by simp) (W.proj t)
  | c :: w => ocast R (by simp) (by simp)
      (ocomp laws (otensor laws (oid laws [c]) (passPhys t w))
        (ocast R (u' := (W.word t ++ [c]) ++ w) (v' := [c] ++ (W.word t ++ w)) (by simp) (by simp)
          (otensor laws (W.pass t c) (oid laws w))))

/-- **The crossing of a whole type with a word of whole types**, by cabling. -/
def crossT (t : W.T) : ∀ U : List W.T, R.OMap (W.word t ++ W.wword U) (W.wword U ++ W.word t)
  | [] => ocast R (by simp [wword]) (by simp [wword]) (W.proj t)
  | t' :: U => ocast R (by simp [wword]) (by simp [wword])
      (ocomp laws (otensor laws (oid laws (W.word t')) (crossT t U))
        (ocast R (u' := W.word t ++ (W.word t' ++ W.wword U)) (v' := W.word t' ++ (W.word t ++ W.wword U))
          (by simp) (by simp) (otensor laws (W.cross t t') (oid laws (W.wword U)))))

/-- **The range projection of a word of whole types.** -/
def projWord : ∀ U : List W.T, R.OMap (W.wword U) (W.wword U)
  | [] => oid laws []
  | t :: U => ocast R (W.wword_cons t U).symm (W.wword_cons t U).symm (otensor laws (W.proj t) (projWord U))

/-- **The separability map of a whole type**: `m (1 ⊗ m) (1 ⊗ s) (w ⊗ 1)` with `w = m^† u` and `s` its self-crossing. -/
def sepMor (t : W.T) : R.OMap (W.word t) (W.word t) :=
  ocomp laws (W.mul t)
    (ocomp laws (otensor laws (oid laws (W.word t)) (W.mul t))
      (ocomp laws (otensor laws (oid laws (W.word t)) (W.cross t t))
        (ocast R (List.nil_append _) (List.append_assoc _ _ _)
          (otensor laws (ocomp laws (oadj laws (W.mul t)) (W.unit t)) (oid laws (W.word t))))))

/-- **The laws of the whole lifts** (Lemmas 15.16 and 15.17): the ranges; the dagger Frobenius laws with
loops `dim` on the incidence, which acts equally on both sides of every letter; the separability law; the crossing as
the compressed passage of a type through the ambient word of the other, and its involutivity; the unitary passages
through the letters, natural for the products, units and passages of the types (the mixed braid); the cup and cap
squares; the closure of the scalar algebra under the slot moves of the group. -/
structure Laws : Prop where
  obimod_proj : ∀ t, R.OBimod laws (W.proj t)
  obimod_mul : ∀ t, R.OBimod laws (W.mul t)
  obimod_unit : ∀ t, R.OBimod laws (W.unit t)
  obimod_pass : ∀ t c, R.OBimod laws (W.pass t c)
  obimod_cross : ∀ t t', R.OBimod laws (W.cross t t')
  proj_idem : ∀ t, ocomp laws (W.proj t) (W.proj t) = W.proj t
  proj_adj : ∀ t, oadj laws (W.proj t) = W.proj t
  inc_central : ∀ t, R.IsCentral (W.inc t) ∧ R.star (W.inc t) = W.inc t ∧ R.prod (W.inc t) (W.inc t) = W.inc t
  inc_letter : ∀ t c, ocut R (W.inc t) (oid laws [c]) = rcut laws (W.inc t) (oid laws [c])
  proj_inc : ∀ t, W.proj t = ocut R (W.inc t) (W.proj t)
  mul_proj : ∀ t, ocomp laws (W.mul t) (otensor laws (W.proj t) (W.proj t)) = W.mul t
  proj_mul : ∀ t, ocomp laws (W.proj t) (W.mul t) = W.mul t
  proj_unit : ∀ t, ocomp laws (W.proj t) (W.unit t) = W.unit t
  mul_assoc : ∀ t, ocomp laws (W.mul t) (otensor laws (W.mul t) (W.proj t)) =
    ocomp laws (W.mul t) (ocast R (List.append_assoc _ _ _).symm rfl (otensor laws (W.proj t) (W.mul t)))
  unit_mul : ∀ t, ocomp laws (W.mul t) (otensor laws (W.unit t) (W.proj t)) = W.proj t
  mul_unit : ∀ t, ocomp laws (W.mul t) (ocast R (List.append_nil _) rfl (otensor laws (W.proj t) (W.unit t))) =
    W.proj t
  frobenius : ∀ t, ocomp laws (otensor laws (W.mul t) (W.proj t))
      (ocast R rfl (List.append_assoc _ _ _).symm (otensor laws (W.proj t) (oadj laws (W.mul t)))) =
    ocomp laws (oadj laws (W.mul t)) (W.mul t)
  loop_mul : ∀ t, ocomp laws (W.mul t) (oadj laws (W.mul t)) = (W.dim t : L.K) • W.proj t
  loop_unit : ∀ t, ocomp laws (oadj laws (W.unit t)) (W.unit t) = (W.dim t : L.K) • ocut R (W.inc t) (oid laws [])
  separable : ∀ t, W.sepMor t = ocomp laws (W.unit t) (oadj laws (W.unit t))
  dim_pos : ∀ t, 0 < W.dim t
  cross_eq : ∀ t t', W.cross t t' = ocomp laws (otensor laws (W.proj t') (W.proj t))
    (ocomp laws (W.passPhys t (W.word t')) (otensor laws (W.proj t) (W.proj t')))
  cross_inv : ∀ t t', ocomp laws (W.cross t' t) (W.cross t t') = otensor laws (W.proj t) (W.proj t')
  pass_proj : ∀ t c, ocomp laws (W.pass t c) (otensor laws (W.proj t) (oid laws [c])) = W.pass t c
  pass_unitary : ∀ t c, ocomp laws (oadj laws (W.pass t c)) (W.pass t c) = otensor laws (W.proj t) (oid laws [c]) ∧
    ocomp laws (W.pass t c) (oadj laws (W.pass t c)) = otensor laws (oid laws [c]) (W.proj t)
  pass_mul : ∀ t c, ocomp laws (W.pass t c) (otensor laws (W.mul t) (oid laws [c])) =
    ocomp laws (otensor laws (oid laws [c]) (W.mul t))
      (ocast R (by simp [wword]) (by simp [wword]) (W.passWord c [t, t]))
  pass_unit : ∀ t c, ocomp laws (W.pass t c) (otensor laws (W.unit t) (oid laws [c])) =
    ocast R (by simp) rfl (otensor laws (oid laws [c]) (W.unit t))
  pass_natural_proj : ∀ t t', ocomp laws (W.passPhys t (W.word t')) (otensor laws (oid laws (W.word t)) (W.proj t')) =
    ocomp laws (otensor laws (W.proj t') (oid laws (W.word t))) (W.passPhys t (W.word t'))
  pass_natural_mul : ∀ t t', ocomp laws (W.passPhys t (W.word t')) (otensor laws (oid laws (W.word t)) (W.mul t')) =
    ocomp laws (otensor laws (W.mul t') (oid laws (W.word t))) (W.passPhys t (W.word t' ++ W.word t'))
  pass_natural_unit : ∀ t t', ocomp laws (W.passPhys t (W.word t')) (otensor laws (oid laws (W.word t)) (W.unit t')) =
    ocast R (by simp) rfl (otensor laws (W.unit t') (W.proj t))
  pass_natural_pass : ∀ t t' c,
    ocomp laws (W.passPhys t ([c] ++ W.word t')) (otensor laws (oid laws (W.word t)) (W.pass t' c)) =
      ocomp laws (otensor laws (W.pass t' c) (oid laws (W.word t))) (W.passPhys t (W.word t' ++ [c]))
  pass_cup : ∀ t c, ocomp laws (W.passPhys t [c, R.dual c]) (otensor laws (oid laws (W.word t)) (ocup laws c)) =
    ocast R (by simp) rfl (otensor laws (ocup laws c) (W.proj t))
  pass_cap : ∀ t c, ocomp laws (otensor laws (ocap laws c) (oid laws (W.word t))) (W.passPhys t [R.dual c, c]) =
    ocast R rfl (by simp) (otensor laws (W.proj t) (ocap laws c))
  slot_scalar : ∀ g ∈ W.slotGroup, ∀ (z : R.Reg → L.K), R.IsCentral z →
    (∀ t, ocut R z (W.proj t) = rcut laws z (W.proj t)) →
    R.IsCentral (R.slotAction g *ᵥ z) ∧
      ∀ t, ocut R (R.slotAction g *ᵥ z) (W.proj t) = rcut laws (R.slotAction g *ᵥ z) (W.proj t)

/-- **The projection rule for the readers of the pieces and their mates** (Section 15): the passages of the
whole types carry the readers on their targets. -/
structure ReaderLaws (rd : R.PieceReaders base) : Prop where
  pass_reader : ∀ t a, ocomp laws (W.pass t (base a)) (otensor laws (W.proj t) (rd a)) =
    ocomp laws (otensor laws (rd a) (W.proj t)) (W.pass t (base a))
  pass_mateReader : ∀ t a, ocomp laws (W.pass t (R.dual (base a)))
      (otensor laws (W.proj t) (mateLetter laws (base a) (rd a))) =
    ocomp laws (otensor laws (mateLetter laws (base a) (rd a)) (W.proj t)) (W.pass t (R.dual (base a)))

/-- **The neutral maps**: bimodule maps between words of whole types, compressed by their range projections, that every
whole type passes; the identity of a whole type is its range projection. -/
def NeutralMap {U U' : List W.T} (f : R.OMap (W.wword U) (W.wword U')) : Prop :=
  R.OBimod laws f ∧ ocomp laws (W.projWord U') (ocomp laws f (W.projWord U)) = f ∧
    ∀ t : W.T, ocomp laws (W.crossT t U') (otensor laws (W.proj t) f) =
      ocomp laws (otensor laws f (W.proj t)) (W.crossT t U)

/-- **The scalar algebra**: the central elements whose left and right actions agree on every whole type. -/
def Scalar (z : R.Reg → L.K) : Prop :=
  R.IsCentral z ∧ ∀ t, ocut R z (W.proj t) = rcut laws z (W.proj t)

/-- **An atom of the scalar algebra**: a nonzero self-adjoint idempotent scalar with no smaller one below it. -/
def IsAtom (e : R.Reg → L.K) : Prop :=
  W.Scalar e ∧ R.star e = e ∧ R.prod e e = e ∧ e ≠ 0 ∧
    ∀ z, W.Scalar z → R.star z = z → R.prod z z = z → R.prod e z = z → z = 0 ∨ z = e

/-- **The members**: the atoms of the scalar algebra. -/
def Atom : Type := {e : R.Reg → L.K // W.IsAtom e}

/-- **The slot automorphisms of the group permute the scalar algebra.** -/
theorem scalar_slot {W : R.WholeLifts laws} (hW : W.Laws) (g : R.Perms) (hg : g ∈ W.slotGroup) (z : R.Reg → L.K)
    (hz : W.Scalar z) : W.Scalar (R.slotAction g *ᵥ z) :=
  hW.slot_scalar g hg z hz.1 hz.2

/-- **The field splits the scalar algebra**: every scalar is a multiple of each atom on it. -/
def Split : Prop := ∀ z, W.Scalar z → ∀ e : W.Atom, ∃ c : L.K, R.prod e.1 z = c • e.1

open Classical in
/-- **The atom reached through a piece**: the atom `k` with `e Y_a = Y_a k`, when the reader is live at `e`. -/
def reach (rd : R.PieceReaders base) (a : Fin p) (e : W.Atom) : Option W.Atom :=
  if h : ∃ k : W.Atom, ocut R e.1 (rd a) ≠ 0 ∧ ocut R e.1 (rd a) = rcut laws k.1 (rd a) then some h.choose else none

/-- **The atom reached along a word of pieces**: the reached atoms in order, `none` at the first dead reader. -/
def trm (rd : R.PieceReaders base) : W.Atom → List (Fin p) → Option W.Atom
  | e, [] => some e
  | e, a :: U => (W.reach rd a e).bind fun k => trm rd k U

/-- When the reader of `a` reaches `k` from `e`, the cut reader is nonzero and equals the right cut
by `k`. -/
theorem reach_some {rd : R.PieceReaders base} {a : Fin p} {e k : W.Atom} (h : W.reach rd a e = some k) :
    ocut R e.1 (rd a) ≠ 0 ∧ ocut R e.1 (rd a) = rcut laws k.1 (rd a) := by
  classical
  unfold reach at h
  split_ifs at h with hex
  cases h
  exact hex.choose_spec

/-- The transition along the empty word is the identity. -/
theorem trm_nil (rd : R.PieceReaders base) (e : W.Atom) : W.trm rd e [] = some e := rfl

/-- The transition along `a :: U` is the reach of `a` followed by the transition along `U`. -/
theorem trm_cons (rd : R.PieceReaders base) (e : W.Atom) (a : Fin p) (U : List (Fin p)) :
    W.trm rd e (a :: U) = (W.reach rd a e).bind fun k => W.trm rd k U := rfl

/-- **The reader equality along a word of pieces**: `e Y_U = Y_U k` for the atom `k` reached from `e`. -/
theorem trm_some (rd : R.PieceReaders base) (e : W.Atom) (U : List (Fin p)) (k : W.Atom)
    (h : W.trm rd e U = some k) :
    ocut R e.1 (readerWord laws rd U) = rcut laws k.1 (readerWord laws rd U) := by
  induction U generalizing e with
  | nil =>
    rw [trm_nil, Option.some.injEq] at h
    subst h
    exact (rcut_eq_ocut_of_nil e.2.1.1 (obimod_oid laws [])).symm
  | cons a U ih =>
    rw [trm_cons, Option.bind_eq_some_iff] at h
    obtain ⟨k₀, hk₀, hU⟩ := h
    have hr := (W.reach_some hk₀).2
    show ocut R e.1 (otensor laws (rd a) (readerWord laws rd U)) =
      rcut laws k.1 (otensor laws (rd a) (readerWord laws rd U))
    rw [← otensor_ocut_left laws e.2.1.1, hr, otensor_rcut_left laws k₀.2.1.1 _ _ (leftLinear_readerWord rd U),
      ih k₀ hU, otensor_rcut_right]

/-- **The local charts of the pieces**: the whole letter of each piece and its chart `P_a : A_a → F_a`. -/
structure LocalCharts (rd : R.PieceReaders base) where
  ty : Fin p → W.T
  chart : ∀ a, R.OMap (W.word (ty a)) [base a, R.dual (base a)]

namespace LocalCharts

variable {W} {rd : R.PieceReaders base} (Ch : W.LocalCharts rd)

/-- **The left support `p_a` of the reader**: the value of its bent Gram divided by the block dimension. -/
def leftSupp (a : Fin p) : R.Reg → L.K :=
  ((W.dim (Ch.ty a) : L.K)⁻¹) • R.gramValue (atUnit (R.regAlgebra laws) (pieceCup laws rd a))

/-- **The right support `q_a` of the reader.** -/
def rightSupp (a : Fin p) : R.Reg → L.K :=
  ((W.dim (Ch.ty a) : L.K)⁻¹) • R.gramValue (atUnit (R.regAlgebra laws) (oadj laws (pieceCap laws rd a)))

/-- **The laws of the local charts**: the chart lies in the reader corner, carries the product and the unit to those of
`F_a`, passes every whole type through `F_a` as a target, and is a partial isometry with initial projection the left
support of the reader and final projection the corner; the two supports of the reader are idempotent. -/
structure Laws : Prop where
  obimod_chart : ∀ a, R.OBimod laws (Ch.chart a)
  chart_proj : ∀ a, ocomp laws (Ch.chart a) (W.proj (Ch.ty a)) = Ch.chart a
  corner_chart : ∀ a, ocomp laws (pieceCorner laws rd a) (Ch.chart a) = Ch.chart a
  chart_mul : ∀ a, ocomp laws (Ch.chart a) (W.mul (Ch.ty a)) =
    ocomp laws (pieceMul laws (base a)) (otensor laws (Ch.chart a) (Ch.chart a))
  chart_unit : ∀ a, ocomp laws (Ch.chart a) (W.unit (Ch.ty a)) = pieceCup laws rd a
  chart_pass : ∀ a t, ocomp laws (W.passPhys t [base a, R.dual (base a)])
      (otensor laws (oid laws (W.word t)) (Ch.chart a)) =
    ocomp laws (otensor laws (Ch.chart a) (oid laws (W.word t))) (W.cross t (Ch.ty a))
  chart_adj_chart : ∀ a, ocomp laws (oadj laws (Ch.chart a)) (Ch.chart a) =
    ocut R (Ch.leftSupp a) (W.proj (Ch.ty a))
  chart_chart_adj : ∀ a, ocomp laws (Ch.chart a) (oadj laws (Ch.chart a)) = pieceCorner laws rd a
  leftSupp_idem : ∀ a, R.prod (Ch.leftSupp a) (Ch.leftSupp a) = Ch.leftSupp a
  rightSupp_idem : ∀ a, R.prod (Ch.rightSupp a) (Ch.rightSupp a) = Ch.rightSupp a

end LocalCharts

/-- **The passage of a word of whole types through the reader of a piece.** -/
def rpass (rd : R.PieceReaders base) (a : Fin p) (U : List W.T) :
    R.OMap (W.wword U ++ [base a]) ([base a] ++ W.wword U) :=
  ocomp laws (otensor laws (rd a) (oid laws (W.wword U))) (W.passWord (base a) U)

/-- **The passage of a word of whole types through the reader word of a path**, by cabling. -/
def rpassWord (rd : R.PieceReaders base) : ∀ (L : List (Fin p)) (U : List W.T),
    R.OMap (W.wword U ++ L.map base) (L.map base ++ W.wword U)
  | [], U => ocast R (by simp) (by simp) (oid laws (W.wword U))
  | a :: L, U => ocast R (by simp) (by simp)
      (ocomp laws (otensor laws (oid laws [base a]) (rpassWord rd L U))
        (ocast R (u' := W.wword U ++ ([base a] ++ L.map base)) (v' := [base a] ++ (W.wword U ++ L.map base))
          (by simp) (by simp) (otensor laws (W.rpass rd a U) (oid laws (L.map base)))))

variable {W} {rd : R.PieceReaders base}

/-- **The transport through a piece** (one normalized contraction): a map `f` of whole words at the right atom of the
piece goes to `dim⁻¹ Tr_Y^r [r^† (1_Y ⊗ f) r]` at its left atom, `r` the passage through the reader. -/
def transport (Ch : W.LocalCharts rd) (a : Fin p) {U U' : List W.T} (f : R.OMap (W.wword U) (W.wword U')) :
    R.OMap (W.wword U) (W.wword U') :=
  ((W.dim (Ch.ty a) : L.K)⁻¹) • pieceTrR laws rd a
    (ocomp laws (oadj laws (W.rpass rd a U')) (ocomp laws (otensor laws (rd a) f) (W.rpass rd a U)))

/-- **The inverse transport through a piece**, by the mate: from the left atom of the piece to its right atom. -/
def transportInv (Ch : W.LocalCharts rd) (a : Fin p) {U U' : List W.T} (g : R.OMap (W.wword U) (W.wword U')) :
    R.OMap (W.wword U) (W.wword U') :=
  ((W.dim (Ch.ty a) : L.K)⁻¹) • pieceTrL laws rd a
    (ocomp laws (W.rpass rd a U') (ocomp laws (otensor laws g (rd a)) (oadj laws (W.rpass rd a U))))

/-- **The transport along a path of pieces**, `τ_(a L) = τ_a τ_L`. -/
def transportPath (Ch : W.LocalCharts rd) {U U' : List W.T} :
    List (Fin p) → R.OMap (W.wword U) (W.wword U') → R.OMap (W.wword U) (W.wword U')
  | [], f => f
  | a :: L, f => transport Ch a (transportPath Ch L f)

/-- **The inverse transport along a path**, `τ_(a L)⁻¹ = τ_L⁻¹ τ_a⁻¹`. -/
def transportPathInv (Ch : W.LocalCharts rd) {U U' : List W.T} :
    List (Fin p) → R.OMap (W.wword U) (W.wword U') → R.OMap (W.wword U) (W.wword U')
  | [], g => g
  | a :: L, g => transportPathInv Ch L (transportInv Ch a g)

/-- Transport along `L ++ M` is transport along `M`, then along `L`. -/
theorem transportPath_append (Ch : W.LocalCharts rd) {U U' : List W.T} (L M : List (Fin p))
    (f : R.OMap (W.wword U) (W.wword U')) :
    transportPath Ch (L ++ M) f = transportPath Ch L (transportPath Ch M f) := by
  induction L with
  | nil => rfl
  | cons a L ih => simp only [List.cons_append, transportPath, ih]

end WholeLifts

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
