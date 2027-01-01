module

public import SymPlGH.Evaluation.Odd.Record.KeySplitsAt

/-!
# The keys of a node of a tree of intervals on the neutral words at a member, and their splits at a join

Lemma 15.24 (on a neutral list `C_I = D_I H_I D_I` is used with the full restricted tracial metric, which
makes sense for a reordered neutral list without forming a reordered physical word; neutral left multiplication by a
tensor moves the unconsumed factors past the intervening letters by the symmetry and multiplies at the designated
positions).

On the neutral side the keys of a node act on the columns of its neutral word `A.nw K` at one member `C`, through an
opened representation of the neutral words (`PhaseComp.NeutralWire`): a map `H_{W₁} → H_{I W₂}` of entering wires
`W₁` into the word `I` followed by leaving wires `W₂` acts as a map `H_{W₁} H_I → H_I H_{W₂}`. Its cut law
(`NeutralWire.CutLaw`): on `I₁ I₂`, for read wires entering `I₂`, a map `(1 ⊗ g) z₁` acts as the action of `z₁` on
`I₁`, the wires entering `I₂` leaving it, followed by the action of `g` on `I₂`. The keys and their splits use the cut
law only; with no wires a state acts by left multiplication (`NeutralWire.Laws`, `nrep_eq`) or by right multiplication
(`NeutralWire.LawsR`, `nrep_eqR`) on the neutral values of its word, the product of the neutral word of `I₁ I₂` being
taken factor by factor. No transport between members occurs.

* `NeutralWire.nLift C t Wout s`: the lift of a routing content along a tree of intervals at `C`: at a leaf the
  canonical routing, at a join the composite `(1 ⊗ z_right) z_left`.
* `NeutralWire.liftKey`, `NeutralWire.tlLiftKey`: the keys of a routing content with entering and leaving wires and of
  a state carried by it, read through the representation; they split at every join on chain composites through the
  window of read wires entering the right half (`liftKey_split`, `tlLiftKey_split`), and so does the action of a
  carried state with no leaving wires (`testKey_split`).
* `NeutralWire.rmCode`, `NeutralWire.tlCode`, `NeutralWire.testCode`: the keys from their codes, with the same layout as
  the physical keys and `0` on the pieces that are not read (`rmCode₀`, `tlCode₀`, `testCode₀` on every piece), and
  their splits (`rmCode_split`, `tlCode_split`, `testCode_split`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open RecordDatum
open scoped BigOperators

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

namespace PhaseComp

variable {V : VerShared R laws} {A : PhaseAction V}

/-- **An opened representation of the neutral words at a member** (Section 15): a map `H_{W₁} → H_{I W₂}` of entering
wires `W₁` into the word `I` followed by leaving wires `W₂` acts as a map `H_{W₁} H_I → H_I H_{W₂}` on the neutral
values of `I`. -/
structure NeutralWire (C : PhaseComp A) where
  nact : ∀ W₁ I W₂ : List (Fin V.pieces),
    R.OMap (A.nw W₁) (A.nw (I ++ W₂)) →ₗ[L.K] R.OMap (A.nw W₁ ++ A.nw I) (A.nw I ++ A.nw W₂)

open VerificationData (cutSelL cutSelR)

variable (C : PhaseComp A) in
/-- **The lift of a routing content along a tree of intervals at a member** (Section 15): for the leaving
wires `Wout` and the selection `s` of natural positions, at a leaf the canonical routing at the member, at a join the
composite `(1_A ⊗ z_right) ∘ z_left` of the lift of the left half, the wires entering the right half leaving it, and the
lift of the right half. -/
def nLift : (t : ITree V.pieces) → (Wout : List (Fin V.pieces)) → (s : ℕ → Bool) →
    R.OMap (A.nw (V.srcWord t Wout s)) (A.nw (t.word ++ Wout))
  | .leaf w, Wout, s => (C.routeOf (w ++ Wout) s).1
  | .node l r, Wout, s =>
    ocast R rfl (congrArg A.nw (List.append_assoc l.word r.word Wout).symm)
      (ocomp laws (PhaseWire.idTensor A l.word (nLift r Wout (cutSelR l.word.length s)))
        (nLift l (V.srcWord r Wout (cutSelR l.word.length s)) (cutSelL l.word.length s)))

/-- A word of copies of a read piece is read. -/
theorem liveWord_replicate {C : PhaseComp A} {a : Fin V.pieces} (ha : C.Live a) (k : ℕ) :
    C.LiveWord (List.replicate k a) :=
  fun _ hp => (List.eq_of_mem_replicate hp) ▸ ha

/-- **The lifts are actual maps at the member.** -/
theorem nLift_mem {C : PhaseComp A} (hA : A.Laws) :
    ∀ (t : ITree V.pieces) (Wout : List (Fin V.pieces)) (s : ℕ → Bool),
    C.nLift t Wout s ∈ C.actual (V.srcWord t Wout s) (t.word ++ Wout)
  | .leaf w, Wout, s => (C.routeOf (w ++ Wout) s).2
  | .node l r, Wout, s => by
    have hr := nLift_mem (C := C) hA r Wout (cutSelR l.word.length s)
    have hl := nLift_mem (C := C) hA l (V.srcWord r Wout (cutSelR l.word.length s)) (cutSelL l.word.length s)
    exact PhaseWire.mem_actual_cast C (List.append_assoc l.word r.word Wout).symm
      (PhaseComp.idTensor_comp_mem hA l.word hr hl)

namespace NeutralWire

open VerificationData (cutSelL cutSelR)

variable {C : PhaseComp A}

/-- The neutral word of the empty word followed by that of `U` is the neutral word of `U`. -/
theorem nw_nil_append (U : List (Fin V.pieces)) : A.nw [] ++ A.nw U = A.nw U := by
  rw [A.nw_nil, List.nil_append]

/-- **The cut law of an opened representation** (Section 15): on `I₁ I₂`, for actual maps `z₁ : H_{W₁} → H_{I₁ W}` and
`g : H_W → H_{I₂ W₂}` with read wires `W` crossing the cut, the map `(1 ⊗ g) z₁` acts as the action of `z₁` on `I₁`,
the wires `W` entering `I₂` leaving it, followed by the action of `g` on `I₂`. -/
structure CutLaw (N : C.NeutralWire) : Prop where
  nact_append : ∀ (W₁ I₁ W I₂ W₂ : List (Fin V.pieces)) (z₁ : R.OMap (A.nw W₁) (A.nw (I₁ ++ W)))
    (g : R.OMap (A.nw W) (A.nw (I₂ ++ W₂))), z₁ ∈ C.actual W₁ (I₁ ++ W) → g ∈ C.actual W (I₂ ++ W₂) →
    C.LiveWord W →
    HEq (N.nact W₁ (I₁ ++ I₂) W₂ (ocast R rfl (congrArg A.nw (List.append_assoc I₁ I₂ W₂).symm)
        (ocomp laws (PhaseWire.idTensor A I₁ g) z₁)))
      (ocomp laws (otensor laws (oid laws (A.nw I₁)) (N.nact W I₂ W₂ g))
        (ocast R rfl (List.append_assoc _ _ _) (otensor laws (N.nact W₁ I₁ W z₁) (oid laws (A.nw I₂)))))

/-- **The laws of the opened representation of the left multiplications** (Section 15): the cut law — on `I₁ I₂`, for
actual maps `z₁ : H_{W₁} → H_{I₁ W}` and `g : H_W → H_{I₂ W₂}` with read wires `W` crossing the cut, the map
`(1 ⊗ g) z₁` acts as the action of `z₁` on `I₁`, the wires `W` entering `I₂` leaving it, followed by the action of `g`
on `I₂`; and with no wires a state acts by left multiplication on the neutral values of its word. -/
structure Laws (N : C.NeutralWire) : Prop where
  nact_append : ∀ (W₁ I₁ W I₂ W₂ : List (Fin V.pieces)) (z₁ : R.OMap (A.nw W₁) (A.nw (I₁ ++ W)))
    (g : R.OMap (A.nw W) (A.nw (I₂ ++ W₂))), z₁ ∈ C.actual W₁ (I₁ ++ W) → g ∈ C.actual W (I₂ ++ W₂) →
    C.LiveWord W →
    HEq (N.nact W₁ (I₁ ++ I₂) W₂ (ocast R rfl (congrArg A.nw (List.append_assoc I₁ I₂ W₂).symm)
        (ocomp laws (PhaseWire.idTensor A I₁ g) z₁)))
      (ocomp laws (otensor laws (oid laws (A.nw I₁)) (N.nact W I₂ W₂ g))
        (ocast R rfl (List.append_assoc _ _ _) (otensor laws (N.nact W₁ I₁ W z₁) (oid laws (A.nw I₂)))))
  /-- With no wires the representation of a state `Y` of `U` is the left multiplication by `Y` on the neutral values
  of `U`: the word product after `Y ⊗ 1`. -/
  nact_nil : ∀ (U : List (Fin V.pieces)) (Y : R.OMap (A.nw []) (A.nw U)),
    HEq (N.nact [] U [] (ocast R rfl (congrArg A.nw (List.append_nil U).symm) Y))
      (ocomp laws (NMor.wordMul C U).1 (ocast R (nw_nil_append U) (A.nw_append U U).symm
        (otensor laws Y (NMor.id C U).1)))

/-- The cut law of the opened representation of the left multiplications. -/
theorem Laws.toCutLaw {N : C.NeutralWire} (hN : N.Laws) : N.CutLaw :=
  ⟨hN.nact_append⟩

/-! ## Keys of the neutral word of `K₁ ++ K₂` in split coordinates -/

variable (A) in
/-- The coordinates of the neutral word of `K₁ ++ K₂` as those of the two neutral words. -/
def nsplitEquiv (K₁ K₂ : List (Fin V.pieces)) :
    R.Reg × WordIdx R.letterDim (A.nw (K₁ ++ K₂)) ≃ R.Reg × WordIdx R.letterDim (A.nw K₁ ++ A.nw K₂) :=
  Equiv.prodCongr (Equiv.refl _) (Equiv.cast (congrArg (WordIdx R.letterDim) (A.nw_append K₁ K₂)))

variable (A) in
/-- **A key of the neutral word of `K₁ ++ K₂` read in the split coordinates.** -/
def nsplitKey (K₁ K₂ : List (Fin V.pieces))
    (K : Matrix (R.Reg × WordIdx R.letterDim (A.nw (K₁ ++ K₂))) (R.Reg × WordIdx R.letterDim (A.nw (K₁ ++ K₂))) L.K) :
    Matrix (R.Reg × WordIdx R.letterDim (A.nw K₁ ++ A.nw K₂)) (R.Reg × WordIdx R.letterDim (A.nw K₁ ++ A.nw K₂)) L.K :=
  K.submatrix (nsplitEquiv A K₁ K₂).symm (nsplitEquiv A K₁ K₂).symm

/-- The split of the zero key applied to a vector is zero. -/
theorem nsplitKey_zero_mul (l r : ITree V.pieces)
    (X : Matrix (R.Reg × WordIdx R.letterDim (A.nw l.word ++ A.nw r.word)) (R.Reg × Unit) L.K) :
    nsplitKey A l.word r.word (0 : Matrix (R.Reg × WordIdx R.letterDim (A.nw (ITree.node l r).word))
      (R.Reg × WordIdx R.letterDim (A.nw (ITree.node l r).word)) L.K) * X = 0 := by
  show Matrix.submatrix (0 : Matrix (R.Reg × WordIdx R.letterDim (A.nw (l.word ++ r.word)))
    (R.Reg × WordIdx R.letterDim (A.nw (l.word ++ r.word))) L.K) _ _ * X = 0
  rw [Matrix.submatrix_zero, Pi.zero_apply, Pi.zero_apply, Matrix.zero_mul]

/-- The split of a key commutes with finite sums. -/
theorem nsplitKey_sum (K₁ K₂ : List (Fin V.pieces)) {ι : Type} (u : Finset ι)
    (K : ι → Matrix (R.Reg × WordIdx R.letterDim (A.nw (K₁ ++ K₂))) (R.Reg × WordIdx R.letterDim (A.nw (K₁ ++ K₂)))
      L.K) : nsplitKey A K₁ K₂ (∑ i ∈ u, K i) = ∑ i ∈ u, nsplitKey A K₁ K₂ (K i) := by
  ext p q
  simp [nsplitKey, Matrix.sum_apply]

/-- **The key with entering and leaving wires of the neutral word of `K₁ ++ K₂` in split coordinates**, for a map
`HEq` to a map of the split word with the entering wires associated to the left and the leaving wires to the right. -/
theorem nsplitKey_rmKey (G : Matrix R.Reg R.Reg L.K) (K₁ K₂ : List (Fin V.pieces)) {a x : List (Fin R.letters)}
    (H : R.OMap (a ++ A.nw (K₁ ++ K₂)) (A.nw (K₁ ++ K₂) ++ x))
    (H' : R.OMap ((a ++ A.nw K₁) ++ A.nw K₂) (A.nw K₁ ++ (A.nw K₂ ++ x))) (h : HEq H H')
    (mi : R.Reg × R.Reg × WordIdx R.letterDim a) (m : R.Reg × R.Reg × WordIdx R.letterDim x) :
    nsplitKey A K₁ K₂ (rmKey laws G a (A.nw (K₁ ++ K₂)) x (atUnit (R.regAlgebra laws) H) mi m) =
      rmKey laws G a (A.nw K₁ ++ A.nw K₂) x ((atUnit (R.regAlgebra laws) H').submatrix
        (fun (k : R.Reg × WordIdx R.letterDim ((A.nw K₁ ++ A.nw K₂) ++ x)) =>
          (k.1, cast (congrArg (WordIdx R.letterDim) (List.append_assoc (A.nw K₁) (A.nw K₂) x)) k.2))
        (fun (k : R.Reg × WordIdx R.letterDim (a ++ (A.nw K₁ ++ A.nw K₂))) =>
          (k.1, cast (congrArg (WordIdx R.letterDim) (List.append_assoc a (A.nw K₁) (A.nw K₂)).symm) k.2)))
        mi m := by
  have h₁ : HEq H (ocast R (List.append_assoc a (A.nw K₁) (A.nw K₂))
      (List.append_assoc (A.nw K₁) (A.nw K₂) x).symm H') :=
    h.trans (heq_ocast _ _ _).symm
  rw [rmKey_heq G (A.nw_append K₁ K₂) H _ h₁ mi m,
    atUnit_heq (List.append_assoc a (A.nw K₁) (A.nw K₂)).symm
      (List.append_assoc (A.nw K₁) (A.nw K₂) x) (heq_ocast _ _ H')]
  unfold nsplitKey nsplitEquiv
  rw [Matrix.submatrix_submatrix, Equiv.self_comp_symm, Matrix.submatrix_id_id]
  rfl

/-- **The key with leaving wires of the neutral word of `K₁ ++ K₂` in split coordinates**, for a map `HEq` to a map of
the split word with the wires associated to the right. -/
theorem nsplitKey_tlKey (K₁ K₂ : List (Fin V.pieces)) {x : List (Fin R.letters)}
    (H : R.OMap (A.nw (K₁ ++ K₂)) (A.nw (K₁ ++ K₂) ++ x))
    (H' : R.OMap (A.nw K₁ ++ A.nw K₂) (A.nw K₁ ++ (A.nw K₂ ++ x))) (h : HEq H H')
    (m : R.Reg × R.Reg × WordIdx R.letterDim x) :
    nsplitKey A K₁ K₂ (tlKey laws (A.nw (K₁ ++ K₂)) x (atUnit (R.regAlgebra laws) H) m) =
      tlKey laws (A.nw K₁ ++ A.nw K₂) x ((atUnit (R.regAlgebra laws) H').submatrix
        (fun (k : R.Reg × WordIdx R.letterDim ((A.nw K₁ ++ A.nw K₂) ++ x)) =>
          (k.1, cast (congrArg (WordIdx R.letterDim) (List.append_assoc (A.nw K₁) (A.nw K₂) x)) k.2)) id) m := by
  have h₁ : HEq H (ocast R rfl (List.append_assoc (A.nw K₁) (A.nw K₂) x).symm H' :
      R.OMap (A.nw K₁ ++ A.nw K₂) ((A.nw K₁ ++ A.nw K₂) ++ x)) :=
    h.trans (heq_ocast _ _ _).symm
  rw [VerificationData.tlKey_heq (A.nw_append K₁ K₂) H _ h₁ m, atUnit_ocast_right]
  ext p q
  simp only [nsplitKey, nsplitEquiv, Matrix.submatrix_apply, Equiv.prodCongr_apply, Equiv.coe_refl, Prod.map, id,
    Equiv.prodCongr_symm, Equiv.refl_symm, Equiv.cast_apply]
  have e : ∀ (z : WordIdx R.letterDim (A.nw K₁ ++ A.nw K₂)),
      cast (congrArg (WordIdx R.letterDim) (A.nw_append K₁ K₂))
        ((Equiv.cast (congrArg (WordIdx R.letterDim) (A.nw_append K₁ K₂))).symm z) = z := fun z =>
    (Equiv.cast (congrArg (WordIdx R.letterDim) (A.nw_append K₁ K₂))).apply_symm_apply z
  rw [e, e]

/-! ## The keys of a routing content and of a carried state -/

variable (N : C.NeutralWire)

/-- **The left half of a state factored through the wires `W`**: `H_U → H_U H_W`, the state acting by the
representation. -/
def ncutLeft (U W : List (Fin V.pieces)) (y : R.OMap (A.nw []) (A.nw (U ++ W))) : R.OMap (A.nw U) (A.nw U ++ A.nw W) :=
  ocast R (nw_nil_append U) rfl (N.nact [] U W y)

/-- **The key of a routing content with entering and leaving wires** on the neutral word of an interval: `rmKey G`
of the representation of the lift of the routing, read at the entering cut `mi` and at the leaving cut `mo`. -/
def liftKey (G : Matrix R.Reg R.Reg L.K) (t : ITree V.pieces) (Wout : List (Fin V.pieces)) (s : ℕ → Bool)
    (mi : R.Reg × R.Reg × WordIdx R.letterDim (A.nw (V.srcWord t Wout s)))
    (mo : R.Reg × R.Reg × WordIdx R.letterDim (A.nw Wout)) :
    Matrix (R.Reg × WordIdx R.letterDim (A.nw t.word)) (R.Reg × WordIdx R.letterDim (A.nw t.word)) L.K :=
  rmKey laws G (A.nw (V.srcWord t Wout s)) (A.nw t.word) (A.nw Wout)
    (atUnit (R.regAlgebra laws) (N.nact (V.srcWord t Wout s) t.word Wout (C.nLift t Wout s))) mi mo

/-- **The key of a state carried by a routing content with leaving wires** on the neutral word of an interval:
`tlKey` of the left half of `z ∘ y`, for the lift `z` of the routing and a state `y` of its entering wires. -/
def tlLiftKey (t : ITree V.pieces) (Wout : List (Fin V.pieces)) (s : ℕ → Bool)
    (y : R.OMap (A.nw []) (A.nw (V.srcWord t Wout s))) (m : R.Reg × R.Reg × WordIdx R.letterDim (A.nw Wout)) :
    Matrix (R.Reg × WordIdx R.letterDim (A.nw t.word)) (R.Reg × WordIdx R.letterDim (A.nw t.word)) L.K :=
  tlKey laws (A.nw t.word) (A.nw Wout)
    (atUnit (R.regAlgebra laws) (N.ncutLeft t.word Wout (ocomp laws (C.nLift t Wout s) y)))
    m

variable {N}

/-- **The representation of the lift at a join** (Section 15): for read wires entering `r`, the action
of the lift of `node l r` is the action of the lift of `l`, the wires entering `r` leaving it, followed by the action
of the lift of `r`. -/
theorem nact_nLift_node (hA : A.Laws) (hN : N.CutLaw) (l r : ITree V.pieces) (Wout : List (Fin V.pieces))
    (s : ℕ → Bool) (hW : C.LiveWord (V.srcWord r Wout (cutSelR l.word.length s))) :
    HEq (N.nact (V.srcWord (.node l r) Wout s) (ITree.node l r).word Wout (C.nLift (.node l r) Wout s))
      (ocomp laws (otensor laws (oid laws (A.nw l.word))
          (N.nact (V.srcWord r Wout (cutSelR l.word.length s)) r.word Wout (C.nLift r Wout (cutSelR l.word.length s))))
        (ocast R rfl (List.append_assoc _ _ _) (otensor laws
          (N.nact (V.srcWord l (V.srcWord r Wout (cutSelR l.word.length s)) (cutSelL l.word.length s)) l.word
            (V.srcWord r Wout (cutSelR l.word.length s))
            (C.nLift l (V.srcWord r Wout (cutSelR l.word.length s)) (cutSelL l.word.length s)))
          (oid laws (A.nw r.word))))) :=
  hN.nact_append _ l.word _ r.word Wout _ _
    (nLift_mem (C := C) hA l (V.srcWord r Wout (cutSelR l.word.length s)) (cutSelL l.word.length s))
    (nLift_mem (C := C) hA r Wout (cutSelR l.word.length s)) hW

/-- **The representation of a state carried by the lift at a join** (Section 15): for an actual state `y` of the
entering wires and read wires entering `r`, the left half of `z ∘ y` is the left half of `z_l ∘ y` followed by the
action of the lift of `r`. -/
theorem ncutLeft_nLift_node (hA : A.Laws) (hN : N.CutLaw) (l r : ITree V.pieces) (Wout : List (Fin V.pieces))
    (s : ℕ → Bool) (hW : C.LiveWord (V.srcWord r Wout (cutSelR l.word.length s)))
    (y : R.OMap (A.nw []) (A.nw (V.srcWord (.node l r) Wout s)))
    (hy : y ∈ C.actual [] (V.srcWord (.node l r) Wout s)) :
    HEq (N.ncutLeft (ITree.node l r).word Wout (ocomp laws (C.nLift (.node l r) Wout s) y))
      (ocomp laws (otensor laws (oid laws (A.nw l.word))
          (N.nact (V.srcWord r Wout (cutSelR l.word.length s)) r.word Wout (C.nLift r Wout (cutSelR l.word.length s))))
        (ocast R rfl (List.append_assoc _ _ _) (otensor laws
          (N.ncutLeft l.word (V.srcWord r Wout (cutSelR l.word.length s))
            (ocomp laws (C.nLift l (V.srcWord r Wout (cutSelR l.word.length s)) (cutSelL l.word.length s)) y))
          (oid laws (A.nw r.word))))) := by
  have hl := nLift_mem (C := C) hA l (V.srcWord r Wout (cutSelR l.word.length s)) (cutSelL l.word.length s)
  have hz₁ : ocomp laws (C.nLift l (V.srcWord r Wout (cutSelR l.word.length s)) (cutSelL l.word.length s)) y ∈
      C.actual [] (l.word ++ V.srcWord r Wout (cutSelR l.word.length s)) := C.comp_mem _ _ hy hl
  have hy1 : ocomp laws (C.nLift (.node l r) Wout s) y = ocast R rfl
      (congrArg A.nw (List.append_assoc l.word r.word Wout).symm)
      (ocomp laws (PhaseWire.idTensor A l.word (C.nLift r Wout (cutSelR l.word.length s)))
        (ocomp laws (C.nLift l (V.srcWord r Wout (cutSelR l.word.length s)) (cutSelL l.word.length s)) y)) :=
    (ocast_ocomp laws rfl rfl _ _ y).symm.trans (congrArg (ocast R rfl _) (ocomp_assoc laws _ _ y).symm)
  have e2 := hN.nact_append [] l.word _ r.word Wout _ _ hz₁ (nLift_mem (C := C) hA r Wout (cutSelR l.word.length s))
    hW
  refine (heq_ocast _ _ _).trans ((heq_of_eq (congrArg (N.nact [] (ITree.node l r).word Wout) hy1)).trans
    (e2.trans ?_))
  refine heq_ocomp (by rw [nw_nil_append]) rfl rfl HEq.rfl ?_
  refine (heq_ocast _ _ _).trans (HEq.trans ?_ (heq_ocast _ _ _).symm)
  exact heq_otensor (nw_nil_append l.word) rfl rfl rfl (heq_ocast _ _ _).symm HEq.rfl

/-! ## The splits of the keys at a join -/

/-- **The key of a routing content splits at a join** (Section 15): for read wires `W'` entering `r`, on
chain composites the key of `node l r` acts through the window `R × R × idx(W')` of the wires `W'` as
`∑_n (liftKey G l mi n) ⋆ (liftKey 1 r n mo)`. -/
theorem liftKey_split (hA : A.Laws) (hN : N.CutLaw) (G : Matrix R.Reg R.Reg L.K) (l r : ITree V.pieces)
    (Wout : List (Fin V.pieces)) (s : ℕ → Bool) (hW : C.LiveWord (V.srcWord r Wout (cutSelR l.word.length s)))
    (mi : R.Reg × R.Reg × WordIdx R.letterDim (A.nw (V.srcWord (.node l r) Wout s)))
    (mo : R.Reg × R.Reg × WordIdx R.letterDim (A.nw Wout))
    (X₁ : Matrix (R.Reg × WordIdx R.letterDim (A.nw l.word)) (R.Reg × Unit) L.K)
    (X₂ : Matrix (R.Reg × WordIdx R.letterDim (A.nw r.word)) (R.Reg × Unit) L.K) :
    nsplitKey A l.word r.word (N.liftKey G (.node l r) Wout s mi mo) * R.chainComp X₁ X₂ =
      ∑ n, R.chainComp
        (N.liftKey G l (V.srcWord r Wout (cutSelR l.word.length s)) (cutSelL l.word.length s) mi n * X₁)
        (N.liftKey 1 r Wout (cutSelR l.word.length s) n mo * X₂) :=
  (congrArg (· * R.chainComp X₁ X₂) (nsplitKey_rmKey G l.word r.word _ _
    (nact_nLift_node hA hN l r Wout s hW) mi mo)).trans (rmKey_split G _ _ mi mo X₁ X₂)

/-- **The key of a carried state splits at a join** (Section 15): for an actual state `y` of the entering
wires and read wires `W'` entering `r`, on chain composites through the window of the wires `W'`,
`∑_n (tlLiftKey l y n) ⋆ (liftKey 1 r n m)`. -/
theorem tlLiftKey_split (hA : A.Laws) (hN : N.CutLaw) (l r : ITree V.pieces) (Wout : List (Fin V.pieces))
    (s : ℕ → Bool) (hW : C.LiveWord (V.srcWord r Wout (cutSelR l.word.length s)))
    (y : R.OMap (A.nw []) (A.nw (V.srcWord (.node l r) Wout s)))
    (hy : y ∈ C.actual [] (V.srcWord (.node l r) Wout s)) (m : R.Reg × R.Reg × WordIdx R.letterDim (A.nw Wout))
    (X₁ : Matrix (R.Reg × WordIdx R.letterDim (A.nw l.word)) (R.Reg × Unit) L.K)
    (X₂ : Matrix (R.Reg × WordIdx R.letterDim (A.nw r.word)) (R.Reg × Unit) L.K) :
    nsplitKey A l.word r.word (N.tlLiftKey (.node l r) Wout s y m) * R.chainComp X₁ X₂ =
      ∑ n, R.chainComp
        (N.tlLiftKey l (V.srcWord r Wout (cutSelR l.word.length s)) (cutSelL l.word.length s) y n * X₁)
        (N.liftKey 1 r Wout (cutSelR l.word.length s) n m * X₂) :=
  (congrArg (· * R.chainComp X₁ X₂) (nsplitKey_tlKey l.word r.word _ _
    (ncutLeft_nLift_node hA hN l r Wout s hW y hy) m)).trans (tlKey_split _ _ m X₁ X₂)

variable (A) in
/-- The coordinate of the empty word of wires. -/
def wireNil : WordIdx R.letterDim (A.nw []) := cast (congrArg (WordIdx R.letterDim) A.nw_nil.symm) ()

/-- The neutral word of `U` is that of `U` followed by that of the empty word. -/
theorem nw_append_nw_nil (U : List (Fin V.pieces)) : A.nw U = A.nw U ++ A.nw [] := by
  rw [A.nw_nil, List.append_nil]

variable (N) in
/-- **The representation of a state of a word on its neutral values** (Lemma 15.24, neutral left multiplication). -/
def nrep (U : List (Fin V.pieces)) (Y : R.OMap (A.nw []) (A.nw U)) : R.OMap (A.nw U) (A.nw U) :=
  ocast R (nw_nil_append U) (nw_append_nw_nil U).symm
    (N.nact [] U [] (ocast R rfl (congrArg A.nw (List.append_nil U).symm) Y))

/-- **The representation of a state is its left multiplication on the neutral values of its word.** -/
theorem nrep_eq (hN : N.Laws) (U : List (Fin V.pieces)) (Y : R.OMap (A.nw []) (A.nw U)) :
    N.nrep U Y = ocomp laws (NMor.wordMul C U).1 (ocast R (nw_nil_append U) (A.nw_append U U).symm
      (otensor laws Y (NMor.id C U).1)) :=
  eq_of_heq ((heq_ocast _ _ _).trans (hN.nact_nil U Y))

/-- **The laws of an opened representation of the right multiplications** (Section 15): the cut law, and with no wires a
state `Y` acts by right multiplication on the neutral values of its word, the word product after `1 ⊗ Y`. -/
structure LawsR (N : C.NeutralWire) : Prop where
  nact_append : ∀ (W₁ I₁ W I₂ W₂ : List (Fin V.pieces)) (z₁ : R.OMap (A.nw W₁) (A.nw (I₁ ++ W)))
    (g : R.OMap (A.nw W) (A.nw (I₂ ++ W₂))), z₁ ∈ C.actual W₁ (I₁ ++ W) → g ∈ C.actual W (I₂ ++ W₂) →
    C.LiveWord W →
    HEq (N.nact W₁ (I₁ ++ I₂) W₂ (ocast R rfl (congrArg A.nw (List.append_assoc I₁ I₂ W₂).symm)
        (ocomp laws (PhaseWire.idTensor A I₁ g) z₁)))
      (ocomp laws (otensor laws (oid laws (A.nw I₁)) (N.nact W I₂ W₂ g))
        (ocast R rfl (List.append_assoc _ _ _) (otensor laws (N.nact W₁ I₁ W z₁) (oid laws (A.nw I₂)))))
  /-- With no wires the representation of a state `Y` of `U` is the right multiplication by `Y` on the neutral
  values of `U`: the word product after `1 ⊗ Y`. -/
  nact_nilR : ∀ (U : List (Fin V.pieces)) (Y : R.OMap (A.nw []) (A.nw U)),
    HEq (N.nact [] U [] (ocast R rfl (congrArg A.nw (List.append_nil U).symm) Y))
      (ocomp laws (NMor.wordMul C U).1 (ocast R (nw_append_nw_nil U).symm (A.nw_append U U).symm
        (otensor laws (NMor.id C U).1 Y)))

/-- The cut law of an opened representation of the right multiplications. -/
theorem LawsR.toCutLaw {N : C.NeutralWire} (hN : N.LawsR) : N.CutLaw :=
  ⟨hN.nact_append⟩

/-- **The representation of a state through an opened representation of the right multiplications is its right
multiplication on the neutral values of its word.** -/
theorem nrep_eqR (hN : N.LawsR) (U : List (Fin V.pieces)) (Y : R.OMap (A.nw []) (A.nw U)) :
    N.nrep U Y = ocomp laws (NMor.wordMul C U).1 (ocast R (nw_append_nw_nil U).symm (A.nw_append U U).symm
      (otensor laws (NMor.id C U).1 Y)) :=
  eq_of_heq ((heq_ocast _ _ _).trans (hN.nact_nilR U Y))

/-- **The representation of a state is the sum of its keys with no leaving wires at the diagonal cuts of the `R`
line.** -/
theorem atUnit_nrep_eq_sum_tlKey (U : List (Fin V.pieces)) (Y : R.OMap (A.nw []) (A.nw U)) :
    atUnit (R.regAlgebra laws) (N.nrep U Y) = ∑ t : R.Reg, tlKey laws (A.nw U) (A.nw [])
      (atUnit (R.regAlgebra laws) (N.ncutLeft U [] (ocast R rfl (congrArg A.nw (List.append_nil U).symm) Y)))
        (t, t, wireNil A) := by
  have e : N.ncutLeft U [] (ocast R rfl (congrArg A.nw (List.append_nil U).symm) Y) =
      ocast R rfl (nw_append_nw_nil U) (N.nrep U Y) := by
    rw [ncutLeft, nrep, ocast_ocast]
  rw [e]
  exact (RecordDatum.sum_tlKey_of_nil A.nw_nil (nw_append_nw_nil U) (N.nrep U Y) (wireNil A)).symm

/-- **The representation of a state carried by the lift of a routing content with no leaving wires splits at a join**
(Section 15): for an actual state `y` of the selected letters and read wires entering `r`, the
representation of `z ∘ y` on chain composites is `∑_t ∑_n (tlLiftKey l y n) ⋆ (liftKey 1 r [] n (t, t))`. -/
theorem testKey_split (hA : A.Laws) (hN : N.CutLaw) (l r : ITree V.pieces) (s : ℕ → Bool)
    (hW : C.LiveWord (V.srcWord r [] (cutSelR l.word.length s)))
    (y : R.OMap (A.nw []) (A.nw (V.srcWord (.node l r) [] s))) (hy : y ∈ C.actual [] (V.srcWord (.node l r) [] s))
    (X₁ : Matrix (R.Reg × WordIdx R.letterDim (A.nw l.word)) (R.Reg × Unit) L.K)
    (X₂ : Matrix (R.Reg × WordIdx R.letterDim (A.nw r.word)) (R.Reg × Unit) L.K) :
    nsplitKey A l.word r.word (atUnit (R.regAlgebra laws) (N.nrep (ITree.node l r).word
        (ocast R rfl (congrArg A.nw (List.append_nil (ITree.node l r).word))
          (ocomp laws (C.nLift (.node l r) [] s) y)))) * R.chainComp X₁ X₂ =
      ∑ t : R.Reg, ∑ n, R.chainComp
        (N.tlLiftKey l (V.srcWord r [] (cutSelR l.word.length s)) (cutSelL l.word.length s) y n * X₁)
        (N.liftKey 1 r [] (cutSelR l.word.length s) n (t, t, wireNil A) * X₂) := by
  have e := atUnit_nrep_eq_sum_tlKey (N := N) (ITree.node l r).word (ocast R rfl
    (congrArg A.nw (List.append_nil (ITree.node l r).word)) (ocomp laws (C.nLift (.node l r) [] s) y))
  have e' : ∀ t : R.Reg, tlKey laws (A.nw (ITree.node l r).word) (A.nw [])
      (atUnit (R.regAlgebra laws) (N.ncutLeft (ITree.node l r).word []
        (ocast R rfl (congrArg A.nw (List.append_nil (ITree.node l r).word).symm)
          (ocast R rfl (congrArg A.nw (List.append_nil (ITree.node l r).word))
            (ocomp laws (C.nLift (.node l r) [] s) y))))) (t, t, wireNil A) =
      N.tlLiftKey (.node l r) [] s y (t, t, wireNil A) := fun t => by
    rw [ocast_ocast, ocast_self]
    rfl
  refine (congrArg (fun K => nsplitKey A l.word r.word K * R.chainComp X₁ X₂)
    (e.trans (Finset.sum_congr rfl fun t _ => e' t))).trans ?_
  refine (congrArg (· * R.chainComp X₁ X₂) (nsplitKey_sum l.word r.word Finset.univ
    fun t : R.Reg => N.tlLiftKey (.node l r) [] s y (t, t, wireNil A))).trans ?_
  refine (Matrix.sum_mul Finset.univ (fun t : R.Reg => nsplitKey A l.word r.word
    (N.tlLiftKey (.node l r) [] s y (t, t, wireNil A))) (R.chainComp X₁ X₂)).trans ?_
  exact Finset.sum_congr rfl fun t _ => tlLiftKey_split hA hN l r [] s hW y hy (t, t, wireNil A) X₁ X₂

/-! ## The keys of a node from their codes -/

section Codes

open VerificationData (Sel3 selOf cutSelL_selOf cutSelR_selOf lineG lineG_zero lineG_unit canon_sel3_three
  sum_range_mul_divmod)
open VerShared (LettersAt srcWord_replicate lettersAt_splitL lettersAt_splitR not_lettersAt_split length_word_node)

/-- The chain composite with zero on the left is zero. -/
theorem chainComp_zero_left {u₁ u₂ : List (Fin R.letters)}
    (X₁ : Matrix (R.Reg × WordIdx R.letterDim u₁) (R.Reg × Unit) L.K)
    (Y : Matrix (R.Reg × WordIdx R.letterDim u₂) (R.Reg × Unit) L.K) :
    R.chainComp ((0 : Matrix (R.Reg × WordIdx R.letterDim u₁) (R.Reg × WordIdx R.letterDim u₁) L.K) * X₁) Y = 0 := by
  rw [Matrix.zero_mul]
  ext p q
  simp [RecordDatum.chainComp]

/-- The chain composite with zero on the right is zero. -/
theorem chainComp_zero_right {u₁ u₂ : List (Fin R.letters)}
    (Y : Matrix (R.Reg × WordIdx R.letterDim u₁) (R.Reg × Unit) L.K)
    (X₂ : Matrix (R.Reg × WordIdx R.letterDim u₂) (R.Reg × Unit) L.K) :
    R.chainComp Y ((0 : Matrix (R.Reg × WordIdx R.letterDim u₂) (R.Reg × WordIdx R.letterDim u₂) L.K) * X₂) = 0 := by
  rw [Matrix.zero_mul]
  ext p q
  simp [RecordDatum.chainComp]

variable (N)

/-- **The key of a routing of the letters at a selection with leaving wires** on the neutral word of a node, from its
code, on any piece: the `R`-line matrix `lineG g`, the wires selected when `β`, the canonical selection `S` of letters
of the piece `a`, `w` leaving wires of the piece `a`, the window codes `mi` (entering) and `mo` (leaving); `0` on other
codes. -/
def rmCode₀ (t : ITree V.pieces) (g : ℕ) (β : Bool) (S : Sel3) (w : ℕ) (a : Fin V.pieces) (mi mo : ℕ) :
    Matrix (R.Reg × WordIdx R.letterDim (A.nw t.word)) (R.Reg × WordIdx R.letterDim (A.nw t.word)) L.K :=
  if h : S.Canon t.word.length ∧ LettersAt t.word S.ps a ∧ S.k + w ≤ 3 ∧ (β = false → w = 0) ∧
      mi < A.winSize (S.k + w) a ∧ mo < A.winSize w a then
    N.liftKey (lineG R g) t (List.replicate w a) (selOf S.ps t.word.length β)
      ((A.castWin (srcWord_replicate t S h.1 a h.2.1 w β h.2.2.2.1)).symm
        ((A.winEquiv (S.k + w) a).symm ⟨mi, h.2.2.2.2.1⟩))
      ((A.winEquiv w a).symm ⟨mo, h.2.2.2.2.2⟩)
  else 0

/-- **The key of a carried three-cycle state with leaving wires** on the neutral word of a node, from its code, on any
piece: the canonical selection `S` of letters of the piece `a` moved inside the node, the orientation `o`, the window
code `m` of the `3 - k` leaving wires of the piece `a`; `0` on other codes. -/
def tlCode₀ (t : ITree V.pieces) (S : Sel3) (o : ℕ) (a : Fin V.pieces) (m : ℕ) :
    Matrix (R.Reg × WordIdx R.letterDim (A.nw t.word)) (R.Reg × WordIdx R.letterDim (A.nw t.word)) L.K :=
  if h : S.Canon t.word.length ∧ LettersAt t.word S.ps a ∧ m < A.winSize (3 - S.k) a then
    N.tlLiftKey t (List.replicate (3 - S.k) a) (selOf S.ps t.word.length true)
      (C.cycYAt (V.srcWord t (List.replicate (3 - S.k) a) (selOf S.ps t.word.length true)) o)
      ((A.winEquiv (3 - S.k) a).symm ⟨m, h.2.2⟩)
  else 0

/-- **The key of a three-cycle test** on the neutral word of a node, from its code, on any piece: the representation of
the three-cycle state of three wires of the piece `a`, of orientation `o`, carried by the lift of the routing of the
positions `p₁ < p₂ < p₃` (letters of the piece `a`); `0` on other codes. -/
def testCode₀ (t : ITree V.pieces) (p₁ p₂ p₃ o : ℕ) (a : Fin V.pieces) :
    Matrix (R.Reg × WordIdx R.letterDim (A.nw t.word)) (R.Reg × WordIdx R.letterDim (A.nw t.word)) L.K :=
  if (p₁ < p₂ ∧ p₂ < p₃ ∧ p₃ < t.word.length) ∧ LettersAt t.word [p₁, p₂, p₃] a then
    atUnit (R.regAlgebra laws) (N.nrep t.word (ocast R rfl (congrArg A.nw (List.append_nil t.word))
      (ocomp laws (C.nLift t [] (selOf [p₁, p₂, p₃] t.word.length false))
        (C.cycYAt (V.srcWord t [] (selOf [p₁, p₂, p₃] t.word.length false)) o))))
  else 0

open Classical in
/-- **The key of a routing of the letters at a selection with leaving wires** on the neutral word of a node, from its
code: `rmCode₀` on a read piece `a`, `0` on the other pieces. -/
def rmCode (t : ITree V.pieces) (g : ℕ) (β : Bool) (S : Sel3) (w : ℕ) (a : Fin V.pieces) (mi mo : ℕ) :
    Matrix (R.Reg × WordIdx R.letterDim (A.nw t.word)) (R.Reg × WordIdx R.letterDim (A.nw t.word)) L.K :=
  if C.Live a then N.rmCode₀ t g β S w a mi mo else 0

open Classical in
/-- **The key of a carried three-cycle state with leaving wires** on the neutral word of a node, from its code:
`tlCode₀` on a read piece `a`, `0` on the other pieces. -/
def tlCode (t : ITree V.pieces) (S : Sel3) (o : ℕ) (a : Fin V.pieces) (m : ℕ) :
    Matrix (R.Reg × WordIdx R.letterDim (A.nw t.word)) (R.Reg × WordIdx R.letterDim (A.nw t.word)) L.K :=
  if C.Live a then N.tlCode₀ t S o a m else 0

open Classical in
/-- **The key of a three-cycle test** on the neutral word of a node, from its code: `testCode₀` on a read piece `a`,
`0` on the other pieces. -/
def testCode (t : ITree V.pieces) (p₁ p₂ p₃ o : ℕ) (a : Fin V.pieces) :
    Matrix (R.Reg × WordIdx R.letterDim (A.nw t.word)) (R.Reg × WordIdx R.letterDim (A.nw t.word)) L.K :=
  if C.Live a then N.testCode₀ t p₁ p₂ p₃ o a else 0

variable {N}

/-- At a live piece the remainder code is its unguarded form. -/
theorem rmCode_of_live {t : ITree V.pieces} {g : ℕ} {β : Bool} {S : Sel3} {w : ℕ} {a : Fin V.pieces} {mi mo : ℕ}
    (ha : C.Live a) : N.rmCode t g β S w a mi mo = N.rmCode₀ t g β S w a mi mo := by
  unfold rmCode
  exact ite_eq_left ha

/-- At a dead piece the remainder code is zero. -/
theorem rmCode_of_dead {t : ITree V.pieces} {g : ℕ} {β : Bool} {S : Sel3} {w : ℕ} {a : Fin V.pieces} {mi mo : ℕ}
    (ha : ¬ C.Live a) : N.rmCode t g β S w a mi mo = 0 := by
  unfold rmCode
  exact ite_eq_right ha

/-- At a live piece the three-letter table code is its unguarded form. -/
theorem tlCode_of_live {t : ITree V.pieces} {S : Sel3} {o : ℕ} {a : Fin V.pieces} {m : ℕ} (ha : C.Live a) :
    N.tlCode t S o a m = N.tlCode₀ t S o a m := by
  unfold tlCode
  exact ite_eq_left ha

/-- At a dead piece the three-letter table code is zero. -/
theorem tlCode_of_dead {t : ITree V.pieces} {S : Sel3} {o : ℕ} {a : Fin V.pieces} {m : ℕ} (ha : ¬ C.Live a) :
    N.tlCode t S o a m = 0 := by
  unfold tlCode
  exact ite_eq_right ha

/-- At a live piece the test code is its unguarded form. -/
theorem testCode_of_live {t : ITree V.pieces} {p₁ p₂ p₃ o : ℕ} {a : Fin V.pieces} (ha : C.Live a) :
    N.testCode t p₁ p₂ p₃ o a = N.testCode₀ t p₁ p₂ p₃ o a := by
  unfold testCode
  exact ite_eq_left ha

/-- At a dead piece the test code is zero. -/
theorem testCode_of_dead {t : ITree V.pieces} {p₁ p₂ p₃ o : ℕ} {a : Fin V.pieces} (ha : ¬ C.Live a) :
    N.testCode t p₁ p₂ p₃ o a = 0 := by
  unfold testCode
  exact ite_eq_right ha

/-- The unguarded remainder code vanishes outside its admissible box. -/
theorem rmCode₀_of_not {t : ITree V.pieces} {g : ℕ} {β : Bool} {S : Sel3} {w : ℕ} {a : Fin V.pieces} {mi mo : ℕ}
    (h : ¬ (S.Canon t.word.length ∧ LettersAt t.word S.ps a ∧ S.k + w ≤ 3 ∧ (β = false → w = 0) ∧
      mi < A.winSize (S.k + w) a ∧ mo < A.winSize w a)) : N.rmCode₀ t g β S w a mi mo = 0 := by
  unfold rmCode₀
  rw [dite_eq_right_iff]
  exact fun h' => absurd h' h

/-- The unguarded three-letter table code vanishes outside its admissible box. -/
theorem tlCode₀_of_not {t : ITree V.pieces} {S : Sel3} {o : ℕ} {a : Fin V.pieces} {m : ℕ}
    (h : ¬ (S.Canon t.word.length ∧ LettersAt t.word S.ps a ∧ m < A.winSize (3 - S.k) a)) :
    N.tlCode₀ t S o a m = 0 := by
  unfold tlCode₀
  rw [dite_eq_right_iff]
  exact fun h' => absurd h' h

/-- The remainder code vanishes outside its admissible box. -/
theorem rmCode_of_not {t : ITree V.pieces} {g : ℕ} {β : Bool} {S : Sel3} {w : ℕ} {a : Fin V.pieces} {mi mo : ℕ}
    (h : ¬ (S.Canon t.word.length ∧ LettersAt t.word S.ps a ∧ S.k + w ≤ 3 ∧ (β = false → w = 0) ∧
      mi < A.winSize (S.k + w) a ∧ mo < A.winSize w a)) : N.rmCode t g β S w a mi mo = 0 := by
  by_cases ha : C.Live a
  · rw [rmCode_of_live ha, rmCode₀_of_not h]
  · exact rmCode_of_dead ha

/-- The three-letter table code vanishes outside its admissible box. -/
theorem tlCode_of_not {t : ITree V.pieces} {S : Sel3} {o : ℕ} {a : Fin V.pieces} {m : ℕ}
    (h : ¬ (S.Canon t.word.length ∧ LettersAt t.word S.ps a ∧ m < A.winSize (3 - S.k) a)) :
    N.tlCode t S o a m = 0 := by
  by_cases ha : C.Live a
  · rw [tlCode_of_live ha, tlCode₀_of_not h]
  · exact tlCode_of_dead ha

/-- The test code vanishes unless the positions increase within the word and carry the piece `a`. -/
theorem testCode_of_not {t : ITree V.pieces} {p₁ p₂ p₃ o : ℕ} {a : Fin V.pieces}
    (h : ¬ ((p₁ < p₂ ∧ p₂ < p₃ ∧ p₃ < t.word.length) ∧ LettersAt t.word [p₁, p₂, p₃] a)) :
    N.testCode t p₁ p₂ p₃ o a = 0 := by
  by_cases ha : C.Live a
  · rw [testCode_of_live ha]
    unfold testCode₀
    exact ite_eq_right_iff.2 fun h' => absurd h' h
  · exact testCode_of_dead ha

/-- **The `R`-line matrix `E_{s s'}` inserted before a key of a routing** is the key with that `R`-line matrix. -/
theorem lineInsert_rmCode₀ (t : ITree V.pieces) (s s' : Fin (Fintype.card R.Reg)) (β : Bool) (S : Sel3) (w : ℕ)
    (a : Fin V.pieces) (mi mo : ℕ) :
    R.lineInsert (lineUnit R s s') * N.rmCode₀ t 0 β S w a mi mo =
      N.rmCode₀ t (1 + s.val * Fintype.card R.Reg + s'.val) β S w a mi mo := by
  unfold rmCode₀
  split_ifs with h
  · simp only [liftKey, rmKey, lineG_zero]
    rw [lineInsert_mul_lineKron, lineG_unit]
  · exact Matrix.mul_zero _

/-- **The `R`-line matrix `E_{s s'}` inserted before a key of a routing** is the key with that `R`-line matrix. -/
theorem lineInsert_rmCode (t : ITree V.pieces) (s s' : Fin (Fintype.card R.Reg)) (β : Bool) (S : Sel3) (w : ℕ)
    (a : Fin V.pieces) (mi mo : ℕ) :
    R.lineInsert (lineUnit R s s') * N.rmCode t 0 β S w a mi mo =
      N.rmCode t (1 + s.val * Fintype.card R.Reg + s'.val) β S w a mi mo := by
  by_cases ha : C.Live a
  · rw [rmCode_of_live ha, rmCode_of_live ha]
    exact lineInsert_rmCode₀ t s s' β S w a mi mo
  · rw [rmCode_of_dead ha, rmCode_of_dead ha]
    exact Matrix.mul_zero _

/-- The lifted three-letter key respects equal source words, flags and heterogeneously equal states
and windows. -/
theorem tlLiftKey_congr (t : ITree V.pieces) {W W' : List (Fin V.pieces)} (hW : W = W') {s s' : ℕ → Bool}
    (hs : s = s') {y : R.OMap (A.nw []) (A.nw (V.srcWord t W s))} {y' : R.OMap (A.nw []) (A.nw (V.srcWord t W' s'))}
    (hy : HEq y y') {m : A.Win W} {m' : A.Win W'} (hm : HEq m m') :
    N.tlLiftKey t W s y m = N.tlLiftKey t W' s' y' m' := by
  subst hW hs
  obtain rfl := eq_of_heq hy
  obtain rfl := eq_of_heq hm
  rfl

/-- The lifted key respects equal source words, flags and heterogeneously equal windows. -/
theorem liftKey_congr (G : Matrix R.Reg R.Reg L.K) (t : ITree V.pieces) {W W' : List (Fin V.pieces)} (hW : W = W')
    {s s' : ℕ → Bool} (hs : s = s') {mi : A.Win (V.srcWord t W s)} {mi' : A.Win (V.srcWord t W' s')}
    (hmi : HEq mi mi') {mo : A.Win W} {mo' : A.Win W'} (hmo : HEq mo mo') :
    N.liftKey G t W s mi mo = N.liftKey G t W' s' mi' mo' := by
  subst hW hs
  obtain rfl := eq_of_heq hmi
  obtain rfl := eq_of_heq hmo
  rfl

/-- **The key of a carried three-cycle state on a read piece splits at a join** (Section 15): on chain composites the
key of `node l r` is `∑_{m'} (tlCode₀ l) ⋆ (rmCode₀ r)` over the window codes `m'` below any bound of the window sizes,
the left key with the selected positions of the left half, the right key with those of the right half and the leaving
wires of the node. -/
theorem tlCode₀_split (hA : A.Laws) (hN : N.CutLaw) (l r : ITree V.pieces) (S : Sel3) (o : ℕ) (a : Fin V.pieces)
    (m Wn : ℕ) (hWn : ∀ k ≤ 3, A.winSize k a ≤ Wn) (hS : S.Canon (ITree.node l r).word.length) (hla : C.Live a)
    (X₁ : Matrix (R.Reg × WordIdx R.letterDim (A.nw l.word)) (R.Reg × Unit) L.K)
    (X₂ : Matrix (R.Reg × WordIdx R.letterDim (A.nw r.word)) (R.Reg × Unit) L.K) :
    nsplitKey A l.word r.word (N.tlCode₀ (.node l r) S o a m) * R.chainComp X₁ X₂ =
      ∑ m' ∈ Finset.range Wn, R.chainComp (N.tlCode₀ l (S.splitL l.word.length) o a m' * X₁)
        (N.rmCode₀ r 0 true (S.splitR l.word.length) (3 - S.k) a m' m * X₂) := by
  have hS' : S.Canon (l.word.length + r.word.length) := length_word_node l r ▸ hS
  have hk3 := Sel3.canon_k_le hS
  have hkk := Sel3.kL_add_kR (nl := l.word.length) hS
  have hc_l := Sel3.canon_splitL (nl := l.word.length) hS
  have hcR := Sel3.canon_splitR (nl := l.word.length) (nr := r.word.length) hS'
  by_cases hv : LettersAt (ITree.node l r).word S.ps a ∧ m < A.winSize (3 - S.k) a
  · set nl := l.word.length with hnl
    set W := List.replicate (3 - S.k) a with hWdef
    set s := selOf S.ps (ITree.node l r).word.length true with hs
    have hkey : N.tlCode₀ (.node l r) S o a m = N.tlLiftKey (.node l r) W s
        (C.cycYAt (V.srcWord (.node l r) W s) o) ((A.winEquiv (3 - S.k) a).symm ⟨m, hv.2⟩) := by
      unfold tlCode₀
      rw [dite_eq_left ⟨hS, hv.1, hv.2⟩]
    have hsL : cutSelL nl s = selOf (S.splitL nl).ps nl true := by
      rw [hs, cutSelL_selOf _ (by simp [hnl]), Sel3.ps_splitL hS]
    have hsR : cutSelR nl s = selOf (S.splitR nl).ps r.word.length true := by
      rw [hs, length_word_node, cutSelR_selOf, Sel3.ps_splitR hS']
    have hlR := lettersAt_splitR hS' hv.1
    have hlL := lettersAt_splitL hS' hv.1
    have hX : V.srcWord r W (cutSelR nl s) = List.replicate ((S.splitR nl).k + (3 - S.k)) a := by
      rw [hsR]
      exact srcWord_replicate r _ hcR a hlR _ true (by simp)
    have hW : C.LiveWord (V.srcWord r W (cutSelR nl s)) := hX ▸ liveWord_replicate hla _
    rw [hkey, tlLiftKey_split hA hN l r W s hW _ (PhaseComp.cycYAt_mem _ o)]
    rw [A.sum_win_range hX (hWn _ (by omega))]
    refine Finset.sum_congr rfl fun m' _ => ?_
    split_ifs with hm'
    · have hm'L : m' < A.winSize (3 - (S.splitL nl).k) a := by
        rwa [show 3 - (S.splitL nl).k = (S.splitR nl).k + (3 - S.k) by omega]
      have hTL : N.tlLiftKey l (V.srcWord r W (cutSelR nl s)) (cutSelL nl s)
          (C.cycYAt (V.srcWord (.node l r) W s) o)
          ((A.castWin hX).symm ((A.winEquiv ((S.splitR nl).k + (3 - S.k)) a).symm ⟨m', hm'⟩)) =
          N.tlCode₀ l (S.splitL nl) o a m' := by
        unfold tlCode₀
        rw [dite_eq_left ⟨hc_l, hlL, hm'L⟩]
        have hW' : V.srcWord r W (cutSelR nl s) = List.replicate (3 - (S.splitL nl).k) a := by
          rw [hX]
          congr 1
          omega
        refine tlLiftKey_congr l hW' hsL ?_ ?_
        · exact PhaseComp.cycYAt_heq (by rw [← hW', ← hsL]; rfl) o
        · exact (A.castWin_symm_heq _ _).trans (A.winEquiv_symm_heq (by omega) a _ _)
      have hRM : N.liftKey 1 r W (cutSelR nl s)
          ((A.castWin hX).symm ((A.winEquiv ((S.splitR nl).k + (3 - S.k)) a).symm ⟨m', hm'⟩))
          ((A.winEquiv (3 - S.k) a).symm ⟨m, hv.2⟩) = N.rmCode₀ r 0 true (S.splitR nl) (3 - S.k) a m' m := by
        unfold rmCode₀
        rw [dite_eq_left ⟨hcR, hlR, by omega, by simp, hm', hv.2⟩, lineG_zero]
        exact liftKey_congr 1 r rfl hsR ((A.castWin_symm_heq _ _).trans (A.castWin_symm_heq _ _).symm) HEq.rfl
      rw [hTL, hRM]
    · rw [tlCode₀_of_not (fun h => hm' (by
        have h3 := h.2.2
        rwa [show 3 - (S.splitL nl).k = (S.splitR nl).k + (3 - S.k) by omega] at h3)), chainComp_zero_left]
  · rw [tlCode₀_of_not (fun h => hv ⟨h.2.1, h.2.2⟩), nsplitKey_zero_mul]
    refine (Finset.sum_eq_zero fun m' _ => ?_).symm
    simp only [not_and_or] at hv
    rcases hv with hl | hm
    · rcases not_lettersAt_split hS' hl with hl' | hl'
      · rw [tlCode₀_of_not (fun h => hl' h.2.1), chainComp_zero_left]
      · rw [rmCode₀_of_not (fun h => hl' h.2.1), chainComp_zero_right]
    · rw [rmCode₀_of_not (fun h => hm h.2.2.2.2.2), chainComp_zero_right]

/-- **The key of a routing on a read piece splits at a join** (Section 15): on chain composites the key of `node l r` is
`∑_{m'} (rmCode₀ l) ⋆ (rmCode₀ r)` over the window codes `m'` below any bound of the window sizes; the left key keeps
the `R`-line matrix and the entering window and has the wires entering the right half as leaving wires, the right key
has the unit `R`-line matrix. -/
theorem rmCode₀_split (hA : A.Laws) (hN : N.CutLaw) (l r : ITree V.pieces) (g : ℕ) (β : Bool) (S : Sel3) (w : ℕ)
    (a : Fin V.pieces) (mi mo Wn : ℕ) (hWn : ∀ k ≤ 3, A.winSize k a ≤ Wn) (hS : S.Canon (ITree.node l r).word.length)
    (hla : C.Live a) (X₁ : Matrix (R.Reg × WordIdx R.letterDim (A.nw l.word)) (R.Reg × Unit) L.K)
    (X₂ : Matrix (R.Reg × WordIdx R.letterDim (A.nw r.word)) (R.Reg × Unit) L.K) :
    nsplitKey A l.word r.word (N.rmCode₀ (.node l r) g β S w a mi mo) * R.chainComp X₁ X₂ =
      ∑ m' ∈ Finset.range Wn, R.chainComp
        (N.rmCode₀ l g true (S.splitL l.word.length) ((S.splitR l.word.length).k + w) a mi m' * X₁)
        (N.rmCode₀ r 0 β (S.splitR l.word.length) w a m' mo * X₂) := by
  have hS' : S.Canon (l.word.length + r.word.length) := length_word_node l r ▸ hS
  have hkk := Sel3.kL_add_kR (nl := l.word.length) hS
  have hc_l := Sel3.canon_splitL (nl := l.word.length) hS
  have hcR := Sel3.canon_splitR (nl := l.word.length) (nr := r.word.length) hS'
  by_cases hv : LettersAt (ITree.node l r).word S.ps a ∧ S.k + w ≤ 3 ∧ (β = false → w = 0) ∧
      mi < A.winSize (S.k + w) a ∧ mo < A.winSize w a
  · set nl := l.word.length with hnl
    set W := List.replicate w a with hWdef
    set s := selOf S.ps (ITree.node l r).word.length β with hs
    have hsrc := srcWord_replicate (.node l r) S hS a hv.1 w β hv.2.2.1
    have hkey : N.rmCode₀ (.node l r) g β S w a mi mo = N.liftKey (lineG R g) (.node l r) W s
        ((A.castWin hsrc).symm ((A.winEquiv (S.k + w) a).symm ⟨mi, hv.2.2.2.1⟩))
        ((A.winEquiv w a).symm ⟨mo, hv.2.2.2.2⟩) := by
      unfold rmCode₀
      rw [dite_eq_left ⟨hS, hv⟩]
    have hsL : cutSelL nl s = selOf (S.splitL nl).ps nl true := by
      rw [hs, cutSelL_selOf _ (by simp [hnl]), Sel3.ps_splitL hS]
    have hsR : cutSelR nl s = selOf (S.splitR nl).ps r.word.length β := by
      rw [hs, length_word_node, cutSelR_selOf, Sel3.ps_splitR hS']
    have hlR := lettersAt_splitR hS' hv.1
    have hlL := lettersAt_splitL hS' hv.1
    have hX : V.srcWord r W (cutSelR nl s) = List.replicate ((S.splitR nl).k + w) a := by
      rw [hsR]
      exact srcWord_replicate r _ hcR a hlR _ β hv.2.2.1
    have hW : C.LiveWord (V.srcWord r W (cutSelR nl s)) := hX ▸ liveWord_replicate hla _
    rw [hkey, liftKey_split hA hN _ l r W s hW]
    rw [A.sum_win_range hX (hWn _ (by omega))]
    refine Finset.sum_congr rfl fun m' _ => ?_
    split_ifs with hm'
    · have hL : N.liftKey (lineG R g) l (V.srcWord r W (cutSelR nl s)) (cutSelL nl s)
          ((A.castWin hsrc).symm ((A.winEquiv (S.k + w) a).symm ⟨mi, hv.2.2.2.1⟩))
          ((A.castWin hX).symm ((A.winEquiv ((S.splitR nl).k + w) a).symm ⟨m', hm'⟩)) =
          N.rmCode₀ l g true (S.splitL nl) ((S.splitR nl).k + w) a mi m' := by
        unfold rmCode₀
        rw [dite_eq_left ⟨hc_l, hlL, by omega, by simp,
          by rw [show (S.splitL nl).k + ((S.splitR nl).k + w) = S.k + w by omega]; exact hv.2.2.2.1, hm'⟩]
        refine liftKey_congr _ l hX hsL ?_ ((A.castWin_symm_heq _ _).trans HEq.rfl)
        exact (A.castWin_symm_heq _ _).trans ((A.winEquiv_symm_heq (by omega) a _ _).trans
          (A.castWin_symm_heq _ _).symm)
      have hR : N.liftKey 1 r W (cutSelR nl s)
          ((A.castWin hX).symm ((A.winEquiv ((S.splitR nl).k + w) a).symm ⟨m', hm'⟩))
          ((A.winEquiv w a).symm ⟨mo, hv.2.2.2.2⟩) = N.rmCode₀ r 0 β (S.splitR nl) w a m' mo := by
        unfold rmCode₀
        rw [dite_eq_left ⟨hcR, hlR, by omega, hv.2.2.1, hm', hv.2.2.2.2⟩, lineG_zero]
        exact liftKey_congr 1 r rfl hsR ((A.castWin_symm_heq _ _).trans (A.castWin_symm_heq _ _).symm) HEq.rfl
      rw [hL, hR]
    · rw [rmCode₀_of_not (fun h => hm' h.2.2.2.2.2), chainComp_zero_left]
  · rw [rmCode₀_of_not (fun h => hv h.2), nsplitKey_zero_mul]
    refine (Finset.sum_eq_zero fun m' _ => ?_).symm
    simp only [not_and_or] at hv
    rcases hv with hl | hk | hβ | hmi | hmo
    · rcases not_lettersAt_split hS' hl with hl' | hl'
      · rw [rmCode₀_of_not (fun h => hl' h.2.1), chainComp_zero_left]
      · rw [rmCode₀_of_not (fun h => hl' h.2.1), chainComp_zero_right]
    · rw [rmCode₀_of_not (fun h => hk (by have := h.2.2.1; omega)), chainComp_zero_left]
    · rw [rmCode₀_of_not (fun h => hβ h.2.2.2.1), chainComp_zero_right]
    · rw [rmCode₀_of_not (fun h => hmi (by
        have h4 := h.2.2.2.2.1
        rwa [show (S.splitL l.word.length).k + ((S.splitR l.word.length).k + w) = S.k + w by omega] at h4)),
        chainComp_zero_left]
    · rw [rmCode₀_of_not (fun h => hmo h.2.2.2.2.2), chainComp_zero_right]

/-- **The key of a three-cycle test on a read piece splits at a join** (Section 15): on chain
composites the key of `node l r` is `∑_{t, m} (tlCode₀ l) ⋆ (rmCode₀ r)` over the diagonal cuts `t` of the `R` line
and the window codes `m` below any bound of the window sizes, numbered `i' = t · Wn + m`; the left key carries the
three-cycle state with the positions of the left half, the right key routes the positions of the right half with no
leaving wires. -/
theorem testCode₀_split (hA : A.Laws) (hN : N.CutLaw) (l r : ITree V.pieces) (p₁ p₂ p₃ o : ℕ) (a : Fin V.pieces)
    (Wn : ℕ) (hWn : ∀ k ≤ 3, A.winSize k a ≤ Wn) (hp : p₁ < p₂ ∧ p₂ < p₃ ∧ p₃ < (ITree.node l r).word.length)
    (hla : C.Live a) (X₁ : Matrix (R.Reg × WordIdx R.letterDim (A.nw l.word)) (R.Reg × Unit) L.K)
    (X₂ : Matrix (R.Reg × WordIdx R.letterDim (A.nw r.word)) (R.Reg × Unit) L.K) :
    nsplitKey A l.word r.word (N.testCode₀ (.node l r) p₁ p₂ p₃ o a) * R.chainComp X₁ X₂ =
      ∑ i' ∈ Finset.range (Fintype.card R.Reg * Wn), R.chainComp
        (N.tlCode₀ l ((Sel3.mk 3 p₁ p₂ p₃).splitL l.word.length) o a (i' % Wn) * X₁)
        (N.rmCode₀ r 0 false ((Sel3.mk 3 p₁ p₂ p₃).splitR l.word.length) 0 a (i' % Wn)
          (i' / Wn * Fintype.card R.Reg + i' / Wn) * X₂) := by
  set S := Sel3.mk 3 p₁ p₂ p₃ with hSdef
  have hS : S.Canon (ITree.node l r).word.length := canon_sel3_three hp
  have hS' : S.Canon (l.word.length + r.word.length) := length_word_node l r ▸ hS
  have hkk := Sel3.kL_add_kR (nl := l.word.length) hS
  have hk3' : S.k = 3 := rfl
  have hc_l := Sel3.canon_splitL (nl := l.word.length) hS
  have hcR := Sel3.canon_splitR (nl := l.word.length) (nr := r.word.length) hS'
  rw [sum_range_mul_divmod (Fintype.card R.Reg) Wn (fun x y => R.chainComp
    (N.tlCode₀ l (S.splitL l.word.length) o a y * X₁)
    (N.rmCode₀ r 0 false (S.splitR l.word.length) 0 a y (x * Fintype.card R.Reg + x) * X₂))]
  by_cases ha : LettersAt (ITree.node l r).word S.ps a
  · set nl := l.word.length with hnl
    set s := selOf [p₁, p₂, p₃] (ITree.node l r).word.length false with hs
    have hkey : N.testCode₀ (.node l r) p₁ p₂ p₃ o a = atUnit (R.regAlgebra laws) (N.nrep (ITree.node l r).word
        (ocast R rfl (congrArg A.nw (List.append_nil (ITree.node l r).word))
          (ocomp laws (C.nLift (.node l r) [] s) (C.cycYAt (V.srcWord (.node l r) [] s) o)))) := by
      unfold testCode₀
      rw [ite_eq_left ⟨hp, ha⟩]
    rw [hkey]
    have hsL : cutSelL nl s = selOf (S.splitL nl).ps nl true := by
      rw [hs, cutSelL_selOf _ (by simp [hnl]), Sel3.ps_splitL hS]
      rfl
    have hsR : cutSelR nl s = selOf (S.splitR nl).ps r.word.length false := by
      rw [hs, length_word_node, cutSelR_selOf, Sel3.ps_splitR hS']
      rfl
    have hlR := lettersAt_splitR hS' ha
    have hlL := lettersAt_splitL hS' ha
    have hX : V.srcWord r [] (cutSelR nl s) = List.replicate ((S.splitR nl).k + 0) a := by
      rw [hsR]
      exact srcWord_replicate r _ hcR a hlR 0 false (fun _ => rfl)
    have hW : C.LiveWord (V.srcWord r [] (cutSelR nl s)) := hX ▸ liveWord_replicate hla _
    refine (testKey_split hA hN l r s hW _ (PhaseComp.cycYAt_mem _ o) X₁ X₂).trans ?_
    rw [← (Fintype.equivFin R.Reg).symm.sum_comp, ← sum_range_dite (le_refl _)]
    refine Finset.sum_congr rfl fun x hx => ?_
    have hxc : x < Fintype.card R.Reg := Finset.mem_range.mp hx
    rw [dite_eq_left hxc, A.sum_win_range hX (hWn _ (by omega))]
    refine Finset.sum_congr rfl fun m' _ => ?_
    split_ifs with hm'
    · have hk3 : 3 - (S.splitL nl).k = (S.splitR nl).k + 0 := by omega
      have hTL : N.tlLiftKey l (V.srcWord r [] (cutSelR nl s)) (cutSelL nl s)
          (C.cycYAt (V.srcWord (.node l r) [] s) o)
          ((A.castWin hX).symm ((A.winEquiv ((S.splitR nl).k + 0) a).symm ⟨m', hm'⟩)) =
          N.tlCode₀ l (S.splitL nl) o a m' := by
        unfold tlCode₀
        rw [dite_eq_left ⟨hc_l, hlL, by rw [hk3]; exact hm'⟩]
        have hW' : V.srcWord r [] (cutSelR nl s) = List.replicate (3 - (S.splitL nl).k) a := by
          rw [hX, hk3]
        refine tlLiftKey_congr l hW' hsL ?_ ?_
        · exact PhaseComp.cycYAt_heq (by rw [← hW', ← hsL]; rfl) o
        · exact (A.castWin_symm_heq _ _).trans (A.winEquiv_symm_heq hk3.symm a _ _)
      have hx0 : x * Fintype.card R.Reg + x < A.winSize 0 a := by
        simp only [PhaseAction.winSize, pow_zero, mul_one]
        nlinarith
      have hmo : (A.winEquiv 0 a).symm ⟨x * Fintype.card R.Reg + x, hx0⟩ =
          ((Fintype.equivFin R.Reg).symm ⟨x, hxc⟩, (Fintype.equivFin R.Reg).symm ⟨x, hxc⟩, wireNil A) := by
        rw [Equiv.symm_apply_eq]
        apply Fin.ext
        rw [A.winEquiv_zero_val]
        simp
      have hRM : N.liftKey 1 r [] (cutSelR nl s)
          ((A.castWin hX).symm ((A.winEquiv ((S.splitR nl).k + 0) a).symm ⟨m', hm'⟩))
          ((Fintype.equivFin R.Reg).symm ⟨x, hxc⟩, (Fintype.equivFin R.Reg).symm ⟨x, hxc⟩, wireNil A) =
          N.rmCode₀ r 0 false (S.splitR nl) 0 a m' (x * Fintype.card R.Reg + x) := by
        unfold rmCode₀
        rw [dite_eq_left ⟨hcR, hlR, by omega, fun _ => rfl, hm', hx0⟩, lineG_zero]
        refine liftKey_congr 1 r rfl hsR ((A.castWin_symm_heq _ _).trans (A.castWin_symm_heq _ _).symm) ?_
        rw [hmo]
      rw [hTL, hRM]
    · rw [tlCode₀_of_not (fun h => hm' (by
        have h3 := h.2.2
        rwa [show 3 - (S.splitL nl).k = (S.splitR nl).k + 0 by omega] at h3)), chainComp_zero_left]
  · have h0 : N.testCode₀ (.node l r) p₁ p₂ p₃ o a = 0 := by
      unfold testCode₀
      rw [ite_eq_right (fun h => ha h.2)]
    rw [h0, nsplitKey_zero_mul]
    refine (Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun m' _ => ?_).symm
    rcases not_lettersAt_split hS' ha with hl' | hl'
    · rw [tlCode₀_of_not (fun h => hl' h.2.1), chainComp_zero_left]
    · rw [rmCode₀_of_not (fun h => hl' h.2.1), chainComp_zero_right]

/-- **The key of a carried three-cycle state splits at a join** (Section 15): on chain composites the key of `node l r`
is `∑_{m'} (tlCode l) ⋆ (rmCode r)` over the window codes `m'` below any bound of the window sizes, the left key with
the selected positions of the left half, the right key with those of the right half and the leaving wires of the
node. -/
theorem tlCode_split (hA : A.Laws) (hN : N.CutLaw) (l r : ITree V.pieces) (S : Sel3) (o : ℕ) (a : Fin V.pieces)
    (m Wn : ℕ) (hWn : ∀ k ≤ 3, A.winSize k a ≤ Wn) (hS : S.Canon (ITree.node l r).word.length)
    (X₁ : Matrix (R.Reg × WordIdx R.letterDim (A.nw l.word)) (R.Reg × Unit) L.K)
    (X₂ : Matrix (R.Reg × WordIdx R.letterDim (A.nw r.word)) (R.Reg × Unit) L.K) :
    nsplitKey A l.word r.word (N.tlCode (.node l r) S o a m) * R.chainComp X₁ X₂ =
      ∑ m' ∈ Finset.range Wn, R.chainComp (N.tlCode l (S.splitL l.word.length) o a m' * X₁)
        (N.rmCode r 0 true (S.splitR l.word.length) (3 - S.k) a m' m * X₂) := by
  by_cases hla : C.Live a
  · rw [tlCode_of_live hla, tlCode₀_split hA hN l r S o a m Wn hWn hS hla X₁ X₂]
    exact Finset.sum_congr rfl fun m' _ => by rw [tlCode_of_live hla, rmCode_of_live hla]
  · rw [tlCode_of_dead hla, nsplitKey_zero_mul]
    exact (Finset.sum_eq_zero fun m' _ => by rw [tlCode_of_dead hla, chainComp_zero_left]).symm

/-- **The key of a routing splits at a join** (Section 15): on chain composites the key of `node l r` is
`∑_{m'} (rmCode l) ⋆ (rmCode r)` over the window codes `m'` below any bound of the window sizes; the left key keeps the
`R`-line matrix and the entering window and has the wires entering the right half as leaving wires, the right key has
the unit `R`-line matrix. -/
theorem rmCode_split (hA : A.Laws) (hN : N.CutLaw) (l r : ITree V.pieces) (g : ℕ) (β : Bool) (S : Sel3) (w : ℕ)
    (a : Fin V.pieces) (mi mo Wn : ℕ) (hWn : ∀ k ≤ 3, A.winSize k a ≤ Wn) (hS : S.Canon (ITree.node l r).word.length)
    (X₁ : Matrix (R.Reg × WordIdx R.letterDim (A.nw l.word)) (R.Reg × Unit) L.K)
    (X₂ : Matrix (R.Reg × WordIdx R.letterDim (A.nw r.word)) (R.Reg × Unit) L.K) :
    nsplitKey A l.word r.word (N.rmCode (.node l r) g β S w a mi mo) * R.chainComp X₁ X₂ =
      ∑ m' ∈ Finset.range Wn, R.chainComp
        (N.rmCode l g true (S.splitL l.word.length) ((S.splitR l.word.length).k + w) a mi m' * X₁)
        (N.rmCode r 0 β (S.splitR l.word.length) w a m' mo * X₂) := by
  by_cases hla : C.Live a
  · rw [rmCode_of_live hla, rmCode₀_split hA hN l r g β S w a mi mo Wn hWn hS hla X₁ X₂]
    exact Finset.sum_congr rfl fun m' _ => by rw [rmCode_of_live hla, rmCode_of_live hla]
  · rw [rmCode_of_dead hla, nsplitKey_zero_mul]
    exact (Finset.sum_eq_zero fun m' _ => by rw [rmCode_of_dead hla, chainComp_zero_left]).symm

/-- **The key of a three-cycle test splits at a join** (Section 15): on chain composites the key of
`node l r` is `∑_{t, m} (tlCode l) ⋆ (rmCode r)` over the diagonal cuts `t` of the `R` line and the window codes `m`
below any bound of the window sizes, numbered `i' = t · Wn + m`; the left key carries the three-cycle state with the
positions of the left half, the right key routes the positions of the right half with no leaving wires. -/
theorem testCode_split (hA : A.Laws) (hN : N.CutLaw) (l r : ITree V.pieces) (p₁ p₂ p₃ o : ℕ) (a : Fin V.pieces)
    (Wn : ℕ) (hWn : ∀ k ≤ 3, A.winSize k a ≤ Wn) (hp : p₁ < p₂ ∧ p₂ < p₃ ∧ p₃ < (ITree.node l r).word.length)
    (X₁ : Matrix (R.Reg × WordIdx R.letterDim (A.nw l.word)) (R.Reg × Unit) L.K)
    (X₂ : Matrix (R.Reg × WordIdx R.letterDim (A.nw r.word)) (R.Reg × Unit) L.K) :
    nsplitKey A l.word r.word (N.testCode (.node l r) p₁ p₂ p₃ o a) * R.chainComp X₁ X₂ =
      ∑ i' ∈ Finset.range (Fintype.card R.Reg * Wn), R.chainComp
        (N.tlCode l ((Sel3.mk 3 p₁ p₂ p₃).splitL l.word.length) o a (i' % Wn) * X₁)
        (N.rmCode r 0 false ((Sel3.mk 3 p₁ p₂ p₃).splitR l.word.length) 0 a (i' % Wn)
          (i' / Wn * Fintype.card R.Reg + i' / Wn) * X₂) := by
  by_cases hla : C.Live a
  · rw [testCode_of_live hla, testCode₀_split hA hN l r p₁ p₂ p₃ o a Wn hWn hp hla X₁ X₂]
    exact Finset.sum_congr rfl fun i' _ => by rw [tlCode_of_live hla, rmCode_of_live hla]
  · rw [testCode_of_dead hla, nsplitKey_zero_mul]
    exact (Finset.sum_eq_zero fun i' _ => by rw [tlCode_of_dead hla, chainComp_zero_left]).symm

end Codes

end NeutralWire

end PhaseComp

end SymPlGH.Evaluation.Odd.Record
