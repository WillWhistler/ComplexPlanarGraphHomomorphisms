module

public import SymPlGH.Paper.Section14PlusPartialDen
public import SymPlGH.Paper.Section14PlusTextDiscKeys

/-!
# The simulation of the expansion by the disc of its root, node by node (proof of Lemma 14.36, with Lemma 14.43)

The data of the summed terms with lifts (`PTData`): a record datum with its laws, the lifts, the passages, the
matrices of the coupons, the resolutions read through `B`, the readers, the code of the labels, with complete
resolutions and readers; `PTData.den` is the summed term at the unit (`partDen`).

A **valuation of the keys** `α : PlusVarKey → Option (Fin d)` carries absolute codes: a reader key its slot index, an
occurrence key its list at the lift `1`. An expression reads it at the lifts of its own nodes (`coordLift`,
`PTData.keyCodesL`): an occurrence moved by `PTData.occMove` to the lift of its node. Two compressed expressions with
lists of keys **simulate** each other on a set `A` of valuations (`PTSim`): where both expand, they have the same
words; at every lift and valuation of `A` their summed terms at the unit agree; and where the summed term of the second
does not vanish at a lift and a valuation, a valuation of `A` agrees with it on the keys of the second.

The parts of a node in the family of discs simulate its expansion (`PartsSim`): its disc, the discs and legs of its
construction (C1) and the local tensor in its port, each with its keys. The step of the induction (`NodeSimStep`):
when the parts of all earlier nodes simulate their expansions, so do those of the node.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Composite
open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Record.RecordDatum
open scoped BigOperators

attribute [local instance] Classical.propDecidable

/-- **The data of the summed terms with lifts** over a signature, with codes in `Fin d`. -/
structure PTData {n : ℕ} (S : CouponSignature n) (d : ℕ) where
  L : PlanarCounting.Statement.ExactFieldPresentation
  R : RecordDatum L
  laws : R.Laws
  dim : Fin n → ℕ
  H : Type
  grp : Group H
  σ : Fin n → H
  P : H → ∀ a, RefPassage R.Reg (Fin (dim a)) L.K
  mat : ∀ k, Matrix (WordIdx dim (S.output k)) (WordIdx dim (S.input k)) L.K
  B : H → Matrix R.Reg R.Reg L.K
  readers : Fin n → ℕ
  Θ : H → ∀ a, Fin (readers a) → Matrix (R.Reg × WordIdx dim [a]) (R.Reg × WordIdx dim [a]) L.K
  code : R.Perms ↪ Fin d
  hr : ∀ a, readers a ≤ d
  complete : ∀ t, @Finset.sum _ _ _ Finset.univ (fun g => R.conjResolution (B t) g) = 1
  readers_complete : ∀ l a, ∑ i, Θ l a i = 1
  occMove : H → Fin d → Fin d

variable {n : ℕ} {S : CouponSignature n} {d : ℕ}

/-- **The summed term at the unit** of the data. -/
def PTData.den (Dt : PTData S d) (ρ : Dt.H) {u v : List (Fin n)} (e : Expr S u v) (c : ℕ → Option (Fin d)) :
    Matrix (Dt.R.Reg × WordIdx Dt.dim v) (Dt.R.Reg × WordIdx Dt.dim u) Dt.L.K :=
  letI := Dt.grp
  partDen Dt.R Dt.laws Dt.dim Dt.σ Dt.P Dt.mat Dt.B Dt.Θ Dt.code Dt.hr ρ e c

/-- **The codes prescribed by a valuation of the keys** at the coordinates `ps` of the variables of a text with the
keys `ks`: at the coordinate of the `m`-th variable, the value of its key. -/
def keyCodes (α : PlusVarKey → Option (Fin d)) (ks : List PlusVarKey) (ps : List ℕ) : ℕ → Option (Fin d) :=
  fun j => if h : ∃ m : ℕ, ps[m]? = some j then (ks[Classical.choose h]?).bind α else none

/-- **The lift of the node at a coordinate** of an expression at the right lift `ρ` (as the term with lifts reads it):
a composite keeps the lift for both arms; in a tensor product the left arm is at the left lift past the output word of
the right arm. -/
def coordLift {H : Type} [Group H] (σ : Fin n → H) : H → ∀ {u v : List (Fin n)}, Expr S u v → ℕ → H
  | ρ, _, _, .coupon _, _ => ρ
  | ρ, _, _, .id _, _ => ρ
  | ρ, _, _, .read _, _ => ρ
  | ρ, _, _, .comp _ _, 0 => ρ
  | ρ, _, _, .comp f g, j + 1 => if j < Expr.arity f then coordLift σ ρ f j else coordLift σ ρ g (j - Expr.arity f)
  | ρ, _, _, .tensor _ _, 0 => ρ
  | ρ, _, _, .tensor (v' := v') f g, j + 1 =>
      if j < Expr.arity f then coordLift σ (leftLift σ v' ρ) f j else coordLift σ ρ g (j - Expr.arity f)

/-- **The codes at the coordinates of an expression read from a valuation in absolute names**: at the coordinate of
the `m`-th variable, the value of its key, an occurrence moved to the lift of its node (`PTData.occMove`), a reader
as it is (the index of a reader's slot does not depend on the lift). -/
def PTData.keyCodesL (Dt : PTData S d) (ρ : Dt.H) {u v : List (Fin n)} (e : Expr S u v)
    (α : PlusVarKey → Option (Fin d)) (ks : List PlusVarKey) (ps : List ℕ) : ℕ → Option (Fin d) :=
  fun j => if h : ∃ m : ℕ, ps[m]? = some j then
      ((ks[Classical.choose h]?).bind α).map fun x =>
        if (Expr.coordCoupon e j).isSome then Dt.occMove (@coordLift n S Dt.H Dt.grp Dt.σ ρ u v e j) x else x
    else none

/-- **Two compressed expressions with keys simulate each other on a set `A` of valuations in absolute names**: where
both expand, their words agree; at every lift `ρ` and valuation of `A` their summed terms at the unit agree, each
reading the valuation at the lifts of its own nodes; and where the summed term of the second does not vanish at a lift
and a valuation, a valuation of `A` agrees with it on the keys of the second. -/
def PTSim (Dt : PTData S d) (X : CompressedExpansion S) (ws : WordProgram) (A : Set (PlusVarKey → Option (Fin d)))
    (cT : CExpr S) (kT : List PlusVarKey) (cD : CExpr S) (kD : List PlusVarKey) : Prop :=
  ∀ (uT vT uD vD : List (Fin n)) (eT : Expr S uT vT) (eD : Expr S uD vD) (psT psD : List ℕ),
    CExpr.expandVars X ws cT = some (⟨uT, vT, eT⟩, psT) → CExpr.expandVars X ws cD = some (⟨uD, vD, eD⟩, psD) →
      uT = uD ∧ vT = vD ∧
        (∀ (ρ : Dt.H), ∀ α ∈ A,
          HEq (Dt.den ρ eT (Dt.keyCodesL ρ eT α kT psT)) (Dt.den ρ eD (Dt.keyCodesL ρ eD α kD psD))) ∧
        (∀ (ρ : Dt.H) (α : PlusVarKey → Option (Fin d)), Dt.den ρ eD (Dt.keyCodesL ρ eD α kD psD) ≠ 0 →
          ∃ α' ∈ A, ∀ k ∈ kD, α' k = α k)

variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram)

/-- **The parts of a node simulate its expansion**: its disc, the discs and legs of its construction (C1), and the local
tensor in its port, flattened over the program of the expansion, each with its keys. -/
def PartsSim (Dt : PTData P.R.signature d) (X : CompressedExpansion P.R.signature)
    (A : Set (PlusVarKey → Option (Fin d)))
    (c : Option (CExpr P.R.signature)) (kT : List PlusVarKey) (np : NodeParts P) (kp : KeyParts) : Prop :=
  (∀ x Δ, c = some x → np.disc = some Δ →
    PTSim Dt X (Cat.plusProgram ws) A x kT (flatten Cat ws (Disc.term (plusKinds Cat ws) Δ)) kp.disc) ∧
  (∀ x b, c = some x → np.body = some b →
    PTSim Dt X (Cat.plusProgram ws) A x kT (flatten Cat ws (Body.term (plusKinds Cat ws) b)) kp.body) ∧
  (∀ x t, c = some x → np.port = some t → PTSim Dt X (Cat.plusProgram ws) A x kT (flatten Cat ws t) kp.port)

/-- **The step of the induction at a node `e` at the address `i`**: with the legs `legT` of the expansion and `legD` of
the discs, which agree at the node unless it is the map of a rotated form, whenever the parts of every node simulate their expansions in the environments,
the parts of the node simulate its expansion. The maps of rotated forms are keyed by `rotT` and `rotD`. -/
def NodeSimStep (Dt : PTData P.R.signature d) (X : CompressedExpansion P.R.signature)
    (A : Set (PlusVarKey → Option (Fin d))) (legT legD : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature)
    (K : RecordKit)
    (legs : ℕ → Option (List Item × List Item)) (G : List ℕ)
    (rotT : ℕ → ℕ → ℕ → ℕ → ℕ → (ℕ → List PlusVarKey) → List PlusVarKey)
    (rotD : ℕ → ℕ → ℕ → ℕ → ℕ → List PlusVarKey → List PlusVarKey) (i : ℕ) (e : ENode) : Prop :=
  ((∀ tR tL j k, e ≠ .rotMap tR tL j k) → ∀ j o a, legT i j o a = legD i j o a) →
  ∀ (env : ℕ → Option (CExpr P.R.signature)) (penv : ℕ → NodeParts P) (envK : ℕ → List PlusVarKey)
    (envKP : ℕ → KeyParts),
    (∀ j, PartsSim Cat ws Dt X A (env j) (envK j) (penv j) (envKP j)) →
      PartsSim Cat ws Dt X A (Cat.nodePlus ws legT K legs env i e) (nodeTextKeys Cat ws legT K rotT envK i e)
        (nodeParts Cat ws legD K legs G penv i e) (nodeDiscKeys Cat ws legD K legs rotD penv envKP i e)

/-! ## The classes of the keyed variables -/

section Classes

variable {L : PlanarCounting.Statement.ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {H : Type}
  [Group H] (T : LiftedLetters R n H) (M : MoritaLines R laws)

/-- **The keyed variables of two closed expressions sit at lifts differing by given lifts**: at a variable `v` of `D`
whose key is that of a variable of `T`, the lift of the class of the node of `D` at its coordinate is that of the node
of `T` times `δ v`. -/
def KeyClassAligned (ET ED : Expr S [] []) (psT psD : List ℕ) (kT kD : List PlusVarKey) (δ : Fin psD.length → H) :
    Prop :=
  ∀ (v : Fin psD.length) (v' : Fin psT.length), keyVarMap (psT := psT) kT kD v = some v' →
    (T.nodeClassAt M ED (psD.get v)).lift = (T.nodeClassAt M ET (psT.get v')).lift * δ v

end Classes

/-! ## The lifts at the coordinates of the arms -/

section CoordLift

variable {H : Type} [Group H] (σ : Fin n → H)

theorem coordLift_comp_left (ρ : H) {u v w : List (Fin n)} (f : Expr S u v) (g : Expr S v w) {j : ℕ}
    (hj : j < Expr.arity f) : coordLift σ ρ (Expr.comp f g) (1 + j) = coordLift σ ρ f j := by
  rw [Nat.add_comm, coordLift, if_pos hj]

theorem coordLift_comp_right (ρ : H) {u v w : List (Fin n)} (f : Expr S u v) (g : Expr S v w) (j : ℕ) :
    coordLift σ ρ (Expr.comp f g) (1 + Expr.arity f + j) = coordLift σ ρ g j := by
  rw [show 1 + Expr.arity f + j = (Expr.arity f + j) + 1 by omega, coordLift, if_neg (by omega),
    Nat.add_sub_cancel_left]

theorem coordLift_tensor_left (ρ : H) {u v u' v' : List (Fin n)} (f : Expr S u v) (g : Expr S u' v') {j : ℕ}
    (hj : j < Expr.arity f) : coordLift σ ρ (Expr.tensor f g) (1 + j) = coordLift σ (leftLift σ v' ρ) f j := by
  rw [Nat.add_comm, coordLift, if_pos hj]

theorem coordLift_tensor_right (ρ : H) {u v u' v' : List (Fin n)} (f : Expr S u v) (g : Expr S u' v') (j : ℕ) :
    coordLift σ ρ (Expr.tensor f g) (1 + Expr.arity f + j) = coordLift σ ρ g j := by
  rw [show 1 + Expr.arity f + j = (Expr.arity f + j) + 1 by omega, coordLift, if_neg (by omega),
    Nat.add_sub_cancel_left]

end CoordLift

end SymPlGH.Paper.Section14Record
