module

public import SymPlGH.Evaluation.Odd.Record.Cap.CapSelfMateOfSnake
public import SymPlGH.Evaluation.Odd.Record.HostOPairing
public import SymPlGH.Evaluation.Odd.Record.HostSideMirrorOf
public import SymPlGH.Evaluation.Odd.Record.Cap.CapPrefixRecord
public import SymPlGH.Evaluation.Odd.Record.BendTrace
public import SymPlGH.Evaluation.Odd.Record.PassageWord

@[expose] public section

attribute [local simp] Function.swap

/-!
# The nested pairing of a block: its cap is the adjoint of its cup, and its bend trace is the trace (Section 15)

Lemmas 13.25 and 15.17.

For the nested pairing of a block `[d, dᵛ, d, dᵛ]` from the letter pairings of `d` and `dᵛ`:

* `RecordDatum.OPairing.block_evaluation_eq_adjoint`: with pivotal bends its cap is the adjoint of its cup;
* `RecordDatum.OPairing.heq_block_cup`: its cup is the nested cup of the word `[d, dᵛ, d, dᵛ]`;
* `RecordDatum.OPairing.trace_pairTrace_block`: with the snake identities and standard bends the bend trace through
  the pairing has the trace of the map at the unit.
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory
open PlanarCounting.Statement (ExactFieldPresentation)

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

/-- The nested cup of a word with a first letter, without the cast of its words. -/
theorem heq_cupWord_cons (a : Fin R.letters) (w : List (Fin R.letters)) :
    HEq (cupWord laws (a :: w))
      (ocomp laws (otensor laws (oid laws [a]) (otensor laws (cupWord laws w) (oid laws [R.dual a]))) (ocup laws a)) :=
  heq_ocast _ _ _

/-- The nested cup of a one-letter word is the cup of the letter. -/
theorem heq_cupWord_single (a : Fin R.letters) : HEq (cupWord laws [a]) (ocup laws a) := by
  refine (heq_cupWord_cons a []).trans ?_
  have e : otensor laws (oid laws [a]) (otensor laws (cupWord laws []) (oid laws [R.dual a])) =
      oid laws [a, R.dual a] := by
    show otensor laws (oid laws [a]) (otensor laws (oid laws []) (oid laws [R.dual a])) = _
    rw [otensor_oid_oid, otensor_oid_oid]
    rfl
  rw [e]
  exact heq_of_eq (ocomp_oid_left laws _ (obimod_ocup laws a).1)

namespace OPairing

variable {d : Fin R.letters}

/-- The insertion of a state between the two legs of the cup of a letter. -/
abbrev ins (a : Fin R.letters) {v : List (Fin R.letters)} (X : R.OMap [] v) : R.OMap [] ([a] ++ (v ++ [R.dual a])) :=
  ocomp laws (otensor laws (oid laws [a]) (otensor laws X (oid laws [R.dual a]))) (ocup laws a)

/-- Inserting a letter respects heterogeneous equality of states. -/
theorem heq_ins (a : Fin R.letters) {v v' : List (Fin R.letters)} (hv : v = v') {X : R.OMap [] v} {X' : R.OMap [] v'}
    (h : HEq X X') : HEq (ins (laws := laws) a X) (ins (laws := laws) a X') := by
  subst hv
  cases eq_of_heq h
  rfl

/-- Inserting a letter into a bimodule state gives a bimodule map. -/
theorem obimod_ins (a : Fin R.letters) {v : List (Fin R.letters)} {X : R.OMap [] v} (hX : R.OBimod laws X) :
    R.OBimod laws (ins (laws := laws) a X) :=
  obimod_ocomp (obimod_otensor (obimod_oid laws _) (obimod_otensor hX (obimod_oid laws _))) (obimod_ocup laws a)

/-- **Inserting an inserted state**: `ins a (ins b Y)` is `ins a (cup b)` followed by `Y` in the middle. -/
theorem heq_ins_ins (a b : Fin R.letters) {v : List (Fin R.letters)} {Y : R.OMap [] v} (hY : R.OBimod laws Y) :
    HEq (ins (laws := laws) a (ins (laws := laws) b Y))
      (ocomp laws (otensor laws (otensor laws (oid laws [a, b]) Y) (oid laws [R.dual b, R.dual a]))
        (ins (laws := laws) a (ocup laws b))) := by
  have hb := obimod_ocup laws b
  have hA : R.OBimod laws (otensor laws (oid laws [b]) (otensor laws Y (oid laws [R.dual b]))) :=
    obimod_otensor (obimod_oid laws _) (obimod_otensor hY (obimod_oid laws _))
  -- split the inner composite across the outer identities
  have e1 : otensor laws (ins (laws := laws) b Y) (oid laws [R.dual a]) =
      ocomp laws (otensor laws (otensor laws (oid laws [b]) (otensor laws Y (oid laws [R.dual b])))
        (oid laws [R.dual a])) (otensor laws (ocup laws b) (oid laws [R.dual a])) := by
    have k := otensor_ocomp_obimod laws (otensor laws (oid laws [b]) (otensor laws Y (oid laws [R.dual b])))
      (oid laws [R.dual a]) (ocup laws b) (oid laws [R.dual a]) hb (obimod_oid laws _)
    rw [ocomp_oid_right] at k
    exact k.symm
  have e2 : otensor laws (oid laws [a]) (ocomp laws (otensor laws (otensor laws (oid laws [b])
        (otensor laws Y (oid laws [R.dual b]))) (oid laws [R.dual a]))
        (otensor laws (ocup laws b) (oid laws [R.dual a]))) =
      ocomp laws (otensor laws (oid laws [a]) (otensor laws (otensor laws (oid laws [b])
        (otensor laws Y (oid laws [R.dual b]))) (oid laws [R.dual a])))
        (otensor laws (oid laws [a]) (otensor laws (ocup laws b) (oid laws [R.dual a]))) := by
    have k := otensor_ocomp_obimod laws (oid laws [a]) (otensor laws (otensor laws (oid laws [b])
        (otensor laws Y (oid laws [R.dual b]))) (oid laws [R.dual a])) (oid laws [a])
      (otensor laws (ocup laws b) (oid laws [R.dual a])) (obimod_oid laws _) (obimod_otensor hA (obimod_oid laws _))
    rw [ocomp_oid_right] at k
    exact k.symm
  have hL : HEq (otensor laws (oid laws [a]) (otensor laws (otensor laws (oid laws [b])
        (otensor laws Y (oid laws [R.dual b]))) (oid laws [R.dual a])))
      (otensor laws (otensor laws (oid laws [a, b]) Y) (oid laws [R.dual b, R.dual a])) := by
    refine (heq_otensor rfl rfl (by first | rfl | simp) (by first | rfl | simp) HEq.rfl
      (heq_otensor_assoc _ _ _)).trans ?_
    refine (heq_otensor rfl rfl (by first | rfl | simp) (by first | rfl | simp) HEq.rfl
      (heq_otensor rfl rfl (by first | rfl | simp) (by first | rfl | simp) HEq.rfl (heq_otensor_assoc _ _ _))).trans ?_
    refine (heq_otensor_assoc _ _ _).symm.trans ?_
    refine (heq_otensor_assoc _ _ _).symm.trans ?_
    exact heq_otensor (by first | rfl | simp) (by first | rfl | simp) (by first | rfl | simp)
      (by first | rfl | simp) (heq_otensor (by first | rfl | simp) (by first | rfl | simp) rfl rfl
        (heq_of_eq (otensor_oid_oid laws _ _)) HEq.rfl) (heq_of_eq (otensor_oid_oid laws _ _))
  show HEq (ocomp laws (otensor laws (oid laws [a]) (otensor laws (ins (laws := laws) b Y) (oid laws [R.dual a])))
    (ocup laws a)) _
  rw [e1, e2, ← ocomp_assoc]
  exact heq_ocomp rfl (by first | rfl | simp) (by first | rfl | simp) hL HEq.rfl

variable (laws) in
/-- The cup of the dual letter is the cup of the dual. -/
theorem heq_dualLetter_cup (snake : R.Snake) (d : Fin R.letters) (hdd : R.dual (R.dual d) = d) :
    HEq (dualLetter laws snake d hdd).cup (ocup laws (R.dual d)) := by
  unfold dualLetter congr
  dsimp only
  exact heq_ocast _ _ _

variable (laws) in
/-- The cap of the dual letter is the cap of the dual. -/
theorem heq_dualLetter_cap (snake : R.Snake) (d : Fin R.letters) (hdd : R.dual (R.dual d) = d) :
    HEq (dualLetter laws snake d hdd).cap (ocap laws (R.dual d)) := by
  unfold dualLetter congr
  dsimp only
  exact heq_ocast _ _ _

variable (laws) in
/-- **The cap of the letter pairing of `d` is the adjoint of the cup of the dual letter**, and conversely (pivotal
bends). -/
theorem letter_adjoint_coev (snake : R.Snake) (hp : R.PivotalBends') (d : Fin R.letters)
    (hdd : R.dual (R.dual d) = d) :
    (wordDagger laws).adjoint (ofLetter laws snake d).P.coevaluation' = (dualLetter laws snake d hdd).P.evaluation' ∧
      (wordDagger laws).adjoint (dualLetter laws snake d hdd).P.coevaluation' =
        (ofLetter laws snake d).P.evaluation' := by
  constructor
  · rw [(ofLetter laws snake d).hcup, (dualLetter laws snake d hdd).hcap,
      ← wordRd_oadj laws (ofLetter laws snake d).obimod_cup]
    have k : oadj laws (ocup laws d) = (dualLetter laws snake d hdd).cap :=
      eq_of_heq ((oadj_ocup_heq_ocap hp d (R.dual d) rfl).trans (heq_dualLetter_cap laws snake d hdd).symm)
    exact congrArg (wordRd laws) k
  · rw [(ofLetter laws snake d).hcap, (dualLetter laws snake d hdd).hcup,
      ← wordRd_oadj laws (dualLetter laws snake d hdd).obimod_cup]
    have k : oadj laws (dualLetter laws snake d hdd).cup = ocap laws d :=
      eq_of_heq ((heq_oadj rfl (by simp [hdd]) (heq_dualLetter_cup laws snake d hdd)).trans
        (oadj_ocup_heq_ocap hp (R.dual d) d (hp.1 d).symm))
    exact congrArg (wordRd laws) k

variable (laws) in
/-- **The cap of the nested pairing of a block is the adjoint of its cup** (pivotal bends). -/
theorem block_evaluation_eq_adjoint (snake : R.Snake) (hp : R.PivotalBends') (d : Fin R.letters)
    (hdd : R.dual (R.dual d) = d) :
    (block (ofLetter laws snake d) (dualLetter laws snake d hdd)).P.evaluation' =
      (wordDagger laws).adjoint (block (ofLetter laws snake d) (dualLetter laws snake d hdd)).P.coevaluation' := by
  obtain ⟨h₁, h₂⟩ := letter_adjoint_coev laws snake hp d hdd
  have hZ := tensor_evaluation_eq_adjoint (wordDagger laws) (ofLetter laws snake d).P (dualLetter laws snake d hdd).P
    (dualLetter laws snake d hdd).P (ofLetter laws snake d).P h₂.symm h₁.symm
  exact tensor_evaluation_eq_adjoint (wordDagger laws) _ _ _ _ hZ hZ

variable (laws) in
/-- **The cup of the nested pairing of a block is the nested cup of its word.** -/
theorem heq_block_cup (snake : R.Snake) (d : Fin R.letters) (hdd : R.dual (R.dual d) = d) :
    HEq (block (ofLetter laws snake d) (dualLetter laws snake d hdd)).cup
      (cupWord laws [d, R.dual d, d, R.dual d]) := by
  -- the fused pair word
  have hZ : HEq (fused (ofLetter laws snake d) (dualLetter laws snake d hdd)).cup
      (ins (laws := laws) d (ocup laws (R.dual d))) := by
    dsimp only [fused, OPairing.tensor]
    refine (heq_ocast _ _ _).trans ?_
    refine heq_ocomp rfl (by first | rfl | simp [hdd]) (by first | rfl | simp [hdd]) ?_ (heq_ocast _ _ _)
    refine (heq_otensor_assoc _ _ _).trans ?_
    refine heq_otensor rfl rfl (by first | rfl | simp [hdd]) (by first | rfl | simp [hdd]) HEq.rfl ?_
    exact heq_otensor rfl (by first | rfl | simp [hdd]) rfl rfl (heq_dualLetter_cup laws snake d hdd) HEq.rfl
  have hZo : R.OBimod laws (ins (laws := laws) d (ocup laws (R.dual d))) := obimod_ins d (obimod_ocup laws _)
  -- the nested cup of the word, unfolded
  have hW : HEq (cupWord laws [d, R.dual d, d, R.dual d])
      (ins (laws := laws) d (ins (laws := laws) (R.dual d) (ins (laws := laws) d (ocup laws (R.dual d))))) := by
    refine (heq_cupWord_cons _ _).trans (heq_ins d (by simp [RecordDatum.revDual, hdd]) ?_)
    refine (heq_cupWord_cons _ _).trans (heq_ins _ (by simp [RecordDatum.revDual, hdd]) ?_)
    refine (heq_cupWord_cons _ _).trans (heq_ins d (by simp [RecordDatum.revDual, hdd]) ?_)
    exact heq_cupWord_single _
  refine HEq.trans ?_ ((heq_ins_ins d (R.dual d) hZo).symm.trans hW.symm)
  -- the block
  dsimp only [block, fused, OPairing.tensor]
  refine (heq_ocast _ _ _).trans ?_
  refine heq_ocomp rfl (by first | rfl | simp [hdd]) (by first | rfl | simp [hdd]) ?_ ((heq_ocast _ _ _).trans hZ)
  refine heq_otensor (by first | rfl | simp [hdd]) (by first | rfl | simp [hdd]) (by first | rfl | simp [hdd])
    (by first | rfl | simp [hdd]) ?_ (heq_oid (by first | rfl | simp [hdd]))
  exact heq_otensor rfl rfl rfl (by first | rfl | simp [hdd]) HEq.rfl hZ

variable (laws) in
/-- **The bend trace through the nested pairing of a block has the trace of the map at the unit** (snake identities,
standard and pivotal bends). -/
theorem trace_pairTrace_block (snake : R.Snake) (hb : R.StandardBends) (hp : R.PivotalBends') (d : Fin R.letters)
    (hdd : R.dual (R.dual d) = d) (A : R.OMap [d, R.dual d, d, R.dual d] [d, R.dual d, d, R.dual d]) :
    Matrix.trace (atUnit (R.regAlgebra laws)
        (pairTrace (block (ofLetter laws snake d) (dualLetter laws snake d hdd)) A)) =
      Matrix.trace (atUnit (R.regAlgebra laws) A) := by
  set P := block (ofLetter laws snake d) (dualLetter laws snake d hdd)
  have hcap : P.cap = oadj laws P.cup := by
    refine wordRd_injective laws P.obimod_cap (obimod_oadj laws P.obimod_cup) ?_
    rw [wordRd_oadj laws P.obimod_cup, ← P.hcap, ← P.hcup]
    exact block_evaluation_eq_adjoint laws snake hp d hdd
  have hc := heq_block_cup laws snake d hdd
  have hrev : [d, R.dual d, d, R.dual d] ++ [d, R.dual d, d, R.dual d] =
      [d, R.dual d, d, R.dual d] ++ R.revDual [d, R.dual d, d, R.dual d] := by
    simp [RecordDatum.revDual, hdd]
  have e : pairTrace P A = bendTrace laws [d, R.dual d, d, R.dual d] A := by
    unfold pairTrace bendTrace
    rw [hcap]
    refine eq_of_heq (heq_ocomp rfl hrev rfl (heq_oadj rfl hrev hc) ?_)
    refine heq_ocomp rfl hrev hrev ?_ hc
    exact heq_otensor rfl rfl (by simpa using hrev) (by simpa using hrev) HEq.rfl (heq_oid (by simpa using hrev))
  rw [e, trace_bendTrace laws snake hb]

variable (laws) in
/-- **A projection of a block compressing its nested pairing to an exact pairing is its own mate**
(Section 15): with the snake identities, standard and pivotal bends, a self-adjoint idempotent bimodule map `e` of
`[d, dᵛ, d, dᵛ]` with `e g e = e` for its mate `g` satisfies `cap (e ⊗ 1) = cap (1 ⊗ e)` for the nested cap. -/
theorem block_cap_selfMate (snake : R.Snake) (hb : R.StandardBends) (hp : R.PivotalBends') (d : Fin R.letters)
    (hdd : R.dual (R.dual d) = d) {e : R.OMap [d, R.dual d, d, R.dual d] [d, R.dual d, d, R.dual d]}
    (he : R.OBimod laws e) (hee : ocomp laws e e = e) (hea : oadj laws e = e)
    (hsn : ocomp laws e (ocomp laws (obend (block (ofLetter laws snake d) (dualLetter laws snake d hdd))
      (block (ofLetter laws snake d) (dualLetter laws snake d hdd)) e) e) = e) :
    ocomp laws (block (ofLetter laws snake d) (dualLetter laws snake d hdd)).cap
        (otensor laws e (oid laws [d, R.dual d, d, R.dual d])) =
      ocomp laws (block (ofLetter laws snake d) (dualLetter laws snake d hdd)).cap
        (otensor laws (oid laws [d, R.dual d, d, R.dual d]) e) :=
  cap_selfMate_of_snake _ (block_evaluation_eq_adjoint laws snake hp d hdd)
    (fun A _ => trace_pairTrace_block laws snake hb hp d hdd A) he hee hea hsn

end OPairing

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
