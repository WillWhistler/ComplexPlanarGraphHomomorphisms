module

public import SymPlGH.Evaluation.Odd.Record.RouteLift

/-!
# The keys of the routing contents split along a tree of intervals

See Section 15.

The keys of an interval of a tree of intervals are read on the lifts of the canonical routings (`liftTree`):

* `liftKey G t W s mi mo`: `rmKey G` of the action `wireOp` of the lift, with the wires entering at the left end and
  leaving at the right end;
* `tlLiftKey t W s y m`: `tlKey` of the left half of the state `z ∘ y`, for the lift `z` and a state `y` of the
  entering wires.

At a node both split into keys of the children through the window of the wires entering the right child
(`liftKey_split`, `tlLiftKey_split`): the lift of a node is the composite of the lifts of its children, and
`wireOp_append` regroups. The action of a state is the sum over the diagonal cuts `(t, t)` of the `R` line of its key
with no leaving wires (`stateMat_eq_sum_tlKey`).

The three-cycle tests: a state `S` of a three-cycle `g` moving equal letters is `z ∘ y`, with `z` the lift of the
routing of the moved positions (`movedSel g`, no leaving wires) and `y` the state of the three-cycle of the three moved
letters carried by the routing (`cycleState_lift`, from `cycleState_factor_struct` with nothing on the left). Its action
on chain composites is therefore `∑_t ∑_n (tlLiftKey l y n) ⋆ (liftKey 1 r [] n (t, t))` (`testKey_split`): the
keys of the children are again keys of the two kinds, and no key with entering wires only is needed.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open RecordDatum
open scoped BigOperators

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

/-- **A key with entering and leaving wires along an equality of words.** -/
theorem rmKey_heq (G : Matrix R.Reg R.Reg L.K) {a u u' x : List (Fin R.letters)} (hu : u = u')
    (H : R.OMap (a ++ u) (u ++ x)) (H' : R.OMap (a ++ u') (u' ++ x)) (h : HEq H H')
    (mi : R.Reg × R.Reg × WordIdx R.letterDim a) (m : R.Reg × R.Reg × WordIdx R.letterDim x) :
    rmKey laws G a u x (atUnit (R.regAlgebra laws) H) mi m =
      (rmKey laws G a u' x (atUnit (R.regAlgebra laws) H') mi m).submatrix
        (Equiv.prodCongr (Equiv.refl _) (Equiv.cast (congrArg (WordIdx R.letterDim) hu)))
        (Equiv.prodCongr (Equiv.refl _) (Equiv.cast (congrArg (WordIdx R.letterDim) hu))) := by
  subst hu
  cases eq_of_heq h
  ext p q
  rfl

/-- **The diagonal cuts of the `R` line sum to the identity.** -/
theorem sum_lineCut (u : List (Fin R.letters)) : ∑ t : R.Reg, lineCut laws u t t = 1 := by
  rw [← (wordPassage (R.refPassage laws) u).cinv_c]
  ext p q
  simp only [lineCut, Matrix.sum_apply, Matrix.of_apply, Matrix.mul_apply, Fintype.sum_prod_type]
  exact Finset.sum_comm

/-- **The keys with no leaving wires at the diagonal cuts sum to the slice**: `∑_t tlKey u [] M (t, t) = π M`. -/
theorem sum_tlKey_nil (u : List (Fin R.letters))
    (M : Matrix (R.Reg × WordIdx R.letterDim (u ++ [])) (R.Reg × WordIdx R.letterDim u) L.K) :
    ∑ t : R.Reg, tlKey laws u [] M (t, t, ()) = wireSlice u [] () * M := by
  have e : ∀ t : R.Reg, tlKey laws u [] M (t, t, ()) = lineCut laws u t t * (wireSlice u [] () * M) := fun t => by
    rw [tlKey, wireLeftOp_eq, Matrix.mul_assoc]
  simp only [e]
  rw [← Finset.sum_mul, sum_lineCut, Matrix.one_mul]

end RecordDatum

namespace VerShared

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {V : VerShared R laws}

/-- **The key with entering and leaving wires of `A ++ B` in split coordinates**, for a map `HEq` to a map of the
split word with the entering wires associated to the left and the leaving wires to the right. -/
theorem splitKey_rmKey (G : Matrix R.Reg R.Reg L.K) (A B : List (Fin V.pieces)) {a x : List (Fin R.letters)}
    (H : R.OMap (a ++ (A ++ B).map V.base) ((A ++ B).map V.base ++ x))
    (H' : R.OMap ((a ++ A.map V.base) ++ B.map V.base) (A.map V.base ++ (B.map V.base ++ x))) (h : HEq H H')
    (mi : R.Reg × R.Reg × WordIdx R.letterDim a) (m : R.Reg × R.Reg × WordIdx R.letterDim x) :
    splitKey A B (rmKey laws G a ((A ++ B).map V.base) x (atUnit (R.regAlgebra laws) H) mi m) =
      rmKey laws G a (A.map V.base ++ B.map V.base) x ((atUnit (R.regAlgebra laws) H').submatrix
        (fun (k : R.Reg × WordIdx R.letterDim ((A.map V.base ++ B.map V.base) ++ x)) =>
          (k.1, cast (congrArg (WordIdx R.letterDim) (List.append_assoc (A.map V.base) (B.map V.base) x)) k.2))
        (fun (k : R.Reg × WordIdx R.letterDim (a ++ (A.map V.base ++ B.map V.base))) =>
          (k.1, cast (congrArg (WordIdx R.letterDim) (List.append_assoc a (A.map V.base) (B.map V.base)).symm) k.2)))
        mi m := by
  have h₁ : HEq H (ocast R (List.append_assoc a (A.map V.base) (B.map V.base))
      (List.append_assoc (A.map V.base) (B.map V.base) x).symm H') :=
    h.trans (heq_ocast _ _ _).symm
  rw [rmKey_heq G (V.mapAppend A B) H _ h₁ mi m,
    atUnit_heq (List.append_assoc a (A.map V.base) (B.map V.base)).symm
      (List.append_assoc (A.map V.base) (B.map V.base) x) (heq_ocast _ _ H')]
  unfold splitKey splitEquiv
  rw [Matrix.submatrix_submatrix, Equiv.self_comp_symm, Matrix.submatrix_id_id]
  rfl

end VerShared

namespace VerificationData
open VerShared (splitKey splitKey_rmKey splitKey_tlKey)

open VerShared (opCoords permOp)
variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {V : VerificationData R laws}

variable (V) in
/-- **The key of a routing content with entering and leaving wires** at an interval of a tree of intervals: `rmKey G`
of the action of the lift of the routing, read at the entering cut `mi` and at the leaving cut `mo`. -/
def liftKey (G : Matrix R.Reg R.Reg L.K) (t : ITree V.pieces) (Wout : List (Fin V.pieces)) (s : ℕ → Bool)
    (mi : R.Reg × R.Reg × WordIdx R.letterDim (R.jflat V.base (V.srcWord t Wout s)))
    (mo : R.Reg × R.Reg × WordIdx R.letterDim (R.jflat V.base Wout)) :
    Matrix (R.Reg × WordIdx R.letterDim (t.word.map V.base)) (R.Reg × WordIdx R.letterDim (t.word.map V.base)) L.K :=
  rmKey laws G (R.jflat V.base (V.srcWord t Wout s)) (t.word.map V.base) (R.jflat V.base Wout)
    (atUnit (R.regAlgebra laws) (V.wireOp (V.srcWord t Wout s) t.word Wout (V.liftTree t Wout s))) mi mo

/-- **The key of a routing content splits at a node** (Section 15): on chain composites, through the
window `R × R × idx(W')` of the wires `W'` entering the right child, the key of the node acts as
`∑_n (liftKey G l mi n) ⋆ (liftKey 1 r n mo)`. -/
theorem liftKey_split (G : Matrix R.Reg R.Reg L.K) (l r : ITree V.pieces) (Wout : List (Fin V.pieces))
    (s : ℕ → Bool) (mi : R.Reg × R.Reg × WordIdx R.letterDim (R.jflat V.base (V.srcWord (.node l r) Wout s)))
    (mo : R.Reg × R.Reg × WordIdx R.letterDim (R.jflat V.base Wout))
    (X₁ : Matrix (R.Reg × WordIdx R.letterDim (l.word.map V.base)) (R.Reg × Unit) L.K)
    (X₂ : Matrix (R.Reg × WordIdx R.letterDim (r.word.map V.base)) (R.Reg × Unit) L.K) :
    splitKey l.word r.word (V.liftKey G (.node l r) Wout s mi mo) * R.chainComp X₁ X₂ =
      ∑ n, R.chainComp
        (V.liftKey G l (V.srcWord r Wout (cutSelR l.word.length s)) (cutSelL l.word.length s) mi n * X₁)
        (V.liftKey 1 r Wout (cutSelR l.word.length s) n mo * X₂) := by
  have hnr := liftTree_neutral r Wout (cutSelR l.word.length s)
  have hnl := liftTree_neutral l (V.srcWord r Wout (cutSelR l.word.length s)) (cutSelL l.word.length s)
  have hH : HEq (V.wireOp (V.srcWord (.node l r) Wout s) (l.word ++ r.word) Wout (V.liftTree (.node l r) Wout s))
      (ocomp laws (otensor laws (oid laws (l.word.map V.base))
          (V.wireOp _ r.word Wout (V.liftTree r Wout (cutSelR l.word.length s))))
        (ocast R rfl (List.append_assoc _ _ _) (otensor laws
          (V.wireOp _ l.word _ (V.liftTree l (V.srcWord r Wout (cutSelR l.word.length s)) (cutSelL l.word.length s)))
          (oid laws (r.word.map V.base))))) :=
    (V.wireOp_append hnr _ l.word _ (V.obimod_neutral hnl)).trans (heq_ocomp rfl rfl rfl (heq_ocast _ _ _) HEq.rfl)
  exact (congrArg (· * R.chainComp X₁ X₂) (splitKey_rmKey G l.word r.word _ _ hH mi mo)).trans
    (rmKey_split G _ _ mi mo X₁ X₂)

variable (V) in
/-- **The key of a state carried by a routing content with leaving wires**: `tlKey` of the left half of `z ∘ y`, for
the lift `z` of the routing of the interval and a state `y` of its entering wires. -/
def tlLiftKey (t : ITree V.pieces) (Wout : List (Fin V.pieces)) (s : ℕ → Bool)
    (y : R.OMap [] (R.jflat V.base (V.srcWord t Wout s)))
    (m : R.Reg × R.Reg × WordIdx R.letterDim (R.jflat V.base Wout)) :
    Matrix (R.Reg × WordIdx R.letterDim (t.word.map V.base)) (R.Reg × WordIdx R.letterDim (t.word.map V.base)) L.K :=
  tlKey laws (t.word.map V.base) (R.jflat V.base Wout)
    (atUnit (R.regAlgebra laws) (V.cutLeft t.word Wout (ocomp laws (V.liftTree t Wout s) y))) m

/-- **The key of a carried state splits at a node** (Section 15): on chain composites, through the
window of the wires `W'` entering the right child, `∑_n (tlLiftKey l y n) ⋆ (liftKey 1 r n m)`. -/
theorem tlLiftKey_split (l r : ITree V.pieces) (Wout : List (Fin V.pieces)) (s : ℕ → Bool)
    (y : R.OMap [] (R.jflat V.base (V.srcWord (.node l r) Wout s))) (hy : R.OBimod laws y)
    (m : R.Reg × R.Reg × WordIdx R.letterDim (R.jflat V.base Wout))
    (X₁ : Matrix (R.Reg × WordIdx R.letterDim (l.word.map V.base)) (R.Reg × Unit) L.K)
    (X₂ : Matrix (R.Reg × WordIdx R.letterDim (r.word.map V.base)) (R.Reg × Unit) L.K) :
    splitKey l.word r.word (V.tlLiftKey (.node l r) Wout s y m) * R.chainComp X₁ X₂ =
      ∑ n, R.chainComp
        (V.tlLiftKey l (V.srcWord r Wout (cutSelR l.word.length s)) (cutSelL l.word.length s) y n * X₁)
        (V.liftKey 1 r Wout (cutSelR l.word.length s) n m * X₂) := by
  have hnr := liftTree_neutral r Wout (cutSelR l.word.length s)
  have hnl := liftTree_neutral l (V.srcWord r Wout (cutSelR l.word.length s)) (cutSelL l.word.length s)
  have hz₁ : R.OBimod laws (ocomp laws (V.liftTree l (V.srcWord r Wout (cutSelR l.word.length s))
      (cutSelL l.word.length s)) y) := obimod_ocomp (V.obimod_neutral hnl) hy
  have hy1 : ocomp laws (V.liftTree (.node l r) Wout s) y =
      ocast R rfl (congrArg (R.jflat V.base) (List.append_assoc l.word r.word Wout).symm)
        (ocomp laws (V.idTensor l.word (V.liftTree r Wout (cutSelR l.word.length s)))
          (ocomp laws (V.liftTree l (V.srcWord r Wout (cutSelR l.word.length s)) (cutSelL l.word.length s)) y)) :=
    (ocomp_ocast_left' (congrArg (R.jflat V.base) (List.append_assoc l.word r.word Wout).symm) _ y).trans
      (congrArg (ocast R rfl _) (ocomp_assoc laws _ _ y).symm)
  have hH : HEq (V.cutLeft (l.word ++ r.word) Wout (ocomp laws (V.liftTree (.node l r) Wout s) y))
      (ocomp laws (otensor laws (oid laws (l.word.map V.base))
          (V.wireOp _ r.word Wout (V.liftTree r Wout (cutSelR l.word.length s))))
        (ocast R rfl (List.append_assoc _ _ _) (otensor laws
          (V.cutLeft l.word _ (ocomp laws (V.liftTree l (V.srcWord r Wout (cutSelR l.word.length s))
            (cutSelL l.word.length s)) y))
          (oid laws (r.word.map V.base))))) :=
    (heq_of_eq (congrArg (V.cutLeft (l.word ++ r.word) Wout) hy1)).trans
      ((V.wireOp_append hnr [] l.word _ hz₁).trans (heq_ocomp rfl rfl rfl (heq_ocast _ _ _) HEq.rfl))
  exact (congrArg (· * R.chainComp X₁ X₂) (splitKey_tlKey l.word r.word _ _ hH m)).trans
    (tlKey_split _ _ m X₁ X₂)

/-- **The action of a state is the sum of its keys with no leaving wires at the diagonal cuts of the `R` line.** -/
theorem atUnit_act_eq_sum_tlKey (U : List (Fin V.pieces)) (Y : R.OMap (R.jflat V.base []) (R.jflat V.base U))
    (hY : R.OBimod laws Y) :
    atUnit (R.regAlgebra laws) (RecordDatum.act laws V.pass U Y) = ∑ t : R.Reg, tlKey laws (U.map V.base) []
      (atUnit (R.regAlgebra laws) (V.cutLeft U [] (ocast R rfl (congrArg (R.jflat V.base) (List.append_nil U).symm) Y)))
        (t, t, ()) := by
  rw [sum_tlKey_nil]
  have h : @HEq (R.OMap (U.map V.base) (U.map V.base)) (RecordDatum.act laws V.pass U Y)
      (R.OMap (U.map V.base) (U.map V.base ++ []))
      (V.cutLeft U [] (ocast R rfl (congrArg (R.jflat V.base) (List.append_nil U).symm) Y)) :=
    V.act_heq_wireOp U Y hY
  have e := atUnit_heq (laws := laws) rfl (List.append_nil (U.map V.base)).symm h
  have key : ∀ i : WordIdx R.letterDim (U.map V.base),
      cast (congrArg (WordIdx R.letterDim) (List.append_nil (U.map V.base)).symm) i =
        (appendEquiv R.letterDim (U.map V.base) []).symm (i, ()) := by
    intro i
    apply (appendEquiv R.letterDim (U.map V.base) []).injective
    rw [Equiv.apply_symm_apply, appendEquiv_nil_right, ← cast_nil_eq R.letterDim _ (List.append_nil _), cast_cast,
      cast_eq]
  rw [e]
  ext ⟨r, i⟩ ⟨r', i'⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type,
    Finset.sum_eq_single r (fun r₀ _ hr => by simp [wireSlice, Ne.symm hr]) (by simp)]
  rw [← (appendEquiv R.letterDim (U.map V.base) []).symm.sum_comp, Fintype.sum_prod_type,
    Finset.sum_eq_single i (fun i₀ _ hi => by simp [wireSlice, Ne.symm hi]) (by simp)]
  simp [wireSlice, key]

end VerificationData

namespace VerShared

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {V : VerShared R laws}

/-- The split key commutes with finite sums. -/
theorem splitKey_sum (A B : List (Fin V.pieces)) {ι : Type} (u : Finset ι)
    (K : ι → Matrix (R.Reg × WordIdx R.letterDim ((A ++ B).map V.base))
      (R.Reg × WordIdx R.letterDim ((A ++ B).map V.base)) L.K) :
    splitKey A B (∑ i ∈ u, K i) = ∑ i ∈ u, splitKey A B (K i) := by
  ext p q
  simp [splitKey, Matrix.sum_apply]

end VerShared

namespace VerificationData
open VerShared (letters_inv_of_moved selFin selRoute selWord selWord_selFin_congr splitKey splitKey_sum srcWord_eq)

open VerShared (opCoords permOp)
variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {V : VerificationData R laws}

variable (V) in
/-- The coordinate of the empty word of wires. -/
def wireNil : WordIdx R.letterDim (R.jflat V.base ([] : List (Fin V.pieces))) := ()

/-- **A state of a node carried by a routing content with no leaving wires splits at the node**
(Section 15): if `S` is `z ∘ y` for the lift `z` of the routing of a selection with no leaving wires and a state `y` of
the selected letters, its action on chain composites is `∑_t ∑_n (tlLiftKey l y n) ⋆ (liftKey 1 r [] n (t, t))`. -/
theorem testKey_split (l r : ITree V.pieces) (s : ℕ → Bool)
    (y : R.OMap [] (R.jflat V.base (V.srcWord (.node l r) [] s))) (hy : R.OBimod laws y)
    (S : V.NMor [] (l.word ++ r.word)) (hS : HEq S.1 (ocomp laws (V.liftTree (.node l r) [] s) y))
    (X₁ : Matrix (R.Reg × WordIdx R.letterDim (l.word.map V.base)) (R.Reg × Unit) L.K)
    (X₂ : Matrix (R.Reg × WordIdx R.letterDim (r.word.map V.base)) (R.Reg × Unit) L.K) :
    splitKey l.word r.word (V.stateMat (l.word ++ r.word) S) * R.chainComp X₁ X₂ =
      ∑ t : R.Reg, ∑ n, R.chainComp
        (V.tlLiftKey l (V.srcWord r [] (cutSelR l.word.length s)) (cutSelL l.word.length s) y n * X₁)
        (V.liftKey 1 r [] (cutSelR l.word.length s) n (t, t, V.wireNil) * X₂) := by
  obtain ⟨Sv, hSv⟩ := S
  have hS' : ocast R rfl (congrArg (R.jflat V.base) (List.append_nil (l.word ++ r.word)).symm) Sv =
      ocomp laws (V.liftTree (.node l r) [] s) y := eq_of_heq ((heq_ocast _ _ _).trans hS)
  have h := atUnit_act_eq_sum_tlKey (l.word ++ r.word) Sv (V.obimod_actual hSv)
  have key : ∀ t : R.Reg, tlKey laws ((l.word ++ r.word).map V.base) [] (atUnit (R.regAlgebra laws)
      (V.cutLeft (l.word ++ r.word) [] (ocast R rfl (congrArg (R.jflat V.base)
        (List.append_nil (l.word ++ r.word)).symm) Sv))) (t, t, ()) = V.tlLiftKey (.node l r) [] s y (t, t, V.wireNil) :=
    fun t => congrArg (fun Z => tlKey laws ((l.word ++ r.word).map V.base) []
      (atUnit (R.regAlgebra laws) (V.cutLeft (l.word ++ r.word) [] Z)) (t, t, ())) hS'
  have h2 := h.trans (Finset.sum_congr rfl fun t _ => key t)
  change splitKey l.word r.word (atUnit (R.regAlgebra laws) (RecordDatum.act laws V.pass (l.word ++ r.word) Sv)) *
    R.chainComp X₁ X₂ = _
  rw [h2]
  refine (congrArg (· * R.chainComp X₁ X₂) (splitKey_sum l.word r.word Finset.univ
    fun t : R.Reg => V.tlLiftKey (.node l r) [] s y (t, t, V.wireNil))).trans ?_
  refine (Matrix.sum_mul Finset.univ (fun t : R.Reg => splitKey l.word r.word
    (V.tlLiftKey (.node l r) [] s y (t, t, V.wireNil))) (R.chainComp X₁ X₂)).trans ?_
  exact Finset.sum_congr rfl fun t _ => tlLiftKey_split l r [] s y hy (t, t, V.wireNil) X₁ X₂

/-! ## A three-cycle state as the lift of the routing of its moved letters after a three-cycle of them -/

/-- Neutral maps stay neutral after transport along equalities of words. -/
theorem neutral_ocast₂ {U U' W W' : List (Fin V.pieces)} (hU : U = U') (hW : W = W')
    {z : R.OMap (R.jflat V.base U) (R.jflat V.base W)} (hz : z ∈ V.neutral U W) :
    ocast R (congrArg (R.jflat V.base) hU) (congrArg (R.jflat V.base) hW) z ∈ V.neutral U' W' := by
  subst hU hW
  exact hz

/-- A placed three-cycle state carried along an equality of words, with its three-cycle. -/
theorem exists_cycleState_cast {U U' : List (Fin V.pieces)} (h : U = U') (y : V.NMor [] U)
    (g : Equiv.Perm (Fin U.length)) (hy : y.ω = opCoords U (V.permOp U g)) :
    ∃ (y' : V.NMor [] U') (g' : Equiv.Perm (Fin U'.length)), HEq y'.1 y.1 ∧
      y'.ω = opCoords U' (V.permOp U' g') ∧
      ∀ (q : Fin U.length) (q' : Fin U'.length), q.val = q'.val → (g' q').val = (g q).val := by
  subst h
  exact ⟨y, g, HEq.rfl, hy, fun q q' e => by rw [show q' = q from Fin.ext e.symm]⟩

/-- The positions moved by a permutation of the positions of a word, as a selection of natural positions. -/
def movedSel {n : ℕ} (g : Equiv.Perm (Fin n)) : ℕ → Bool := fun q =>
  if h : q < n then decide (g ⟨q, h⟩ ≠ ⟨q, h⟩) else false

/-- The selection of the moved pieces is the cyclic selection. -/
theorem selFin_movedSel (B : List (Fin V.pieces)) (g : Equiv.Perm (Fin B.length)) :
    selFin B (movedSel g) = cycSel [] B g := by
  funext b
  have e : posB [] B b = b := Fin.ext (by simp [posB])
  simp [selFin, movedSel, cycSel, e, b.isLt]

/-- The cyclic function with no prefix is the selection route. -/
theorem cycF_nil (B : List (Fin V.pieces)) (g : Equiv.Perm (Fin B.length)) (p : ℕ) :
    cycF [] B g p = selRoute B (cycSel [] B g) p := by
  simp [cycF, appendFun]

/-- **A three-cycle state is the lift of the routing of its moved letters after a three-cycle state of them**
(Lemma 15.24: the three neutral inputs are carried along the word to their actions): for a three-cycle `g` of the
positions of the word of a tree of intervals moving equal letters and a state `S` reading as its graded place
permutation, `S = z ∘ y` with `z` the lift along the tree of the routing of the moved positions (no leaving wires) and
`y` the state of the three-cycle `g'` of the moved letters carried by the routing: `g' (q) = q'` when `q`, `q'` are
the positions of `p`, `g p` among the moved positions. -/
theorem cycleState_lift (t : ITree V.pieces) (g : Equiv.Perm (Fin t.word.length)) (hg : g.IsThreeCycle)
    (hlet : ∀ i, g i ≠ i → t.word.get (g i) = t.word.get i) (S : V.NMor [] t.word)
    (hS : S.ω = opCoords t.word (V.permOp t.word g)) :
    ∃ (y : V.NMor [] (V.srcWord t [] (movedSel g)))
      (g' : Equiv.Perm (Fin (V.srcWord t [] (movedSel g)).length)),
      y.ω = opCoords _ (V.permOp _ g') ∧
      (∀ (p : Fin t.word.length) (q q' : Fin (V.srcWord t [] (movedSel g)).length), g p ≠ p →
        q.val = selRoute t.word (selFin t.word (movedSel g)) p →
        q'.val = selRoute t.word (selFin t.word (movedSel g)) (g p) → g' q = q') ∧
      HEq S.1 (ocomp laws (V.liftTree t [] (movedSel g)) y.1) := by
  have hl : V.LiveWord t.word := liveWord_of_permState (letters_inv_of_moved t.word g hlet) hS
  obtain ⟨y, ψ, hψ, -, -, hSψ, g', -, -, hy, hprop⟩ := cycleState_factor_struct [] t.word hl g hg hlet S hS
  have hsel : selFin t.word (movedSel g) = cycSel [] t.word g := selFin_movedSel t.word g
  have hW : V.srcWord t [] (movedSel g) = cycW [] t.word g := by
    rw [srcWord_eq, selWord_selFin_congr (List.append_nil t.word), hsel]
  obtain ⟨y', g'', hyy, hy', hg''⟩ := exists_cycleState_cast hW.symm y g' hy
  refine ⟨y', g'', hy', fun p q q' hp hq hq' => ?_, ?_⟩
  · have hlenW : (V.srcWord t [] (movedSel g)).length = ([] ++ cycW [] t.word g).length := by
      rw [hW]
      rfl
    have h1 : g' ⟨q.val, hlenW ▸ q.isLt⟩ = ⟨q'.val, hlenW ▸ q'.isLt⟩ :=
      hprop p _ _ hp (by rw [cycF_nil, ← hsel]; exact hq) (by rw [cycF_nil, ← hsel]; exact hq')
    apply Fin.ext
    rw [hg'' ⟨q.val, hlenW ▸ q.isLt⟩ q rfl, h1]
  · have hnz := liftTree_neutral t [] (movedSel g)
    have hz₀ := neutral_ocast₂ hW (List.append_nil t.word) hnz
    have hψr : HEq ψ.1 (V.routeOf t.word (movedSel g)).1 := by
      have key : ∀ (P : Fin t.word.length → Bool), P = cycSel [] t.word g →
          ∀ φ : V.NMor (selWord t.word P) t.word, routeUnits t.word P = some φ → HEq ψ.1 φ.1 := by
        intro P hP φ hφ
        subst hP
        rw [hψ] at hφ
        obtain rfl := Option.some.inj hφ
        rfl
      exact key _ hsel _ (routeOf_spec t.word (movedSel g))
    have hcut : ψ.1 = ocut R V.comp (ocast R (congrArg (R.jflat V.base) hW)
        (congrArg (R.jflat V.base) (List.append_nil t.word)) (V.liftTree t [] (movedSel g))) := by
      apply eq_of_heq
      rw [ocut_ocast]
      exact hψr.trans ((routeOf_val_heq (List.append_nil t.word).symm _).trans
        ((liftTree_cut t [] _).symm.trans (heq_ocast _ _ _).symm))
    have hS1 : S.1 = ocomp laws (V.idTensor [] (ocast R (congrArg (R.jflat V.base) hW)
        (congrArg (R.jflat V.base) (List.append_nil t.word)) (V.liftTree t [] (movedSel g)))) y.1 :=
      (congrArg Subtype.val hSψ).trans (comp_idTensor_uncut [] (cycW [] t.word g) t.word y ψ hz₀ hcut)
    have hidT : HEq (V.idTensor [] (ocast R (congrArg (R.jflat V.base) hW)
        (congrArg (R.jflat V.base) (List.append_nil t.word)) (V.liftTree t [] (movedSel g))))
        (ocast R (congrArg (R.jflat V.base) hW) (congrArg (R.jflat V.base) (List.append_nil t.word))
          (V.liftTree t [] (movedSel g))) :=
      (heq_ocast _ _ _).trans (heq_of_eq (oid_nil_otensor laws _ (V.obimod_neutral hz₀).1))
    exact ((heq_of_eq hS1).trans (heq_ocomp rfl rfl rfl hidT HEq.rfl)).trans
      (heq_ocomp rfl (congrArg (R.jflat V.base) hW.symm) (congrArg (R.jflat V.base) (List.append_nil t.word).symm)
        (heq_ocast _ _ _) hyy.symm)

end VerificationData

end SymPlGH.Evaluation.Odd.Record
