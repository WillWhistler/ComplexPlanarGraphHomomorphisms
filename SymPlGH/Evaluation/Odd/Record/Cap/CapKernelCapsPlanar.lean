module

public import SymPlGH.Evaluation.Odd.Record.Cap.CapKernelPlanar

@[expose] public section

attribute [local simp] Function.swap

/-!
# The caps around a cap layer and their adjoint as planar maps

Lemma 15.23 (the partial traces drawn with the positive bends, the two trees in separate discs,
one reflected), Lemmas 15.16 and 15.19.

The completion of every coupon holds with no leg (`lholds_conjugate`), so do the cup and the cap of every letter at the
unit (`lholds_atUnit_ocup`, `lholds_atUnit_ocap`), the nested cups and caps of words, and the caps around a cap layer
(`lholds_capsAround`). The mirror of a cap is a cup only through the pivotal relation of the bends (`PivotalBends'`: the
dual is an involution and the cap of the dual letter is the adjoint of the cup); with it the adjoints of the letter caps
and cups are the cups and caps of the dual letters, so the adjoint of the caps around a cap layer holds as well
(`lholds_adj_capsAround`).
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix Shape LabShape
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct (datumCup datumCap datumCup_input datumCup_output datumCap_input datumCap_output)
open scoped Kronecker

namespace RecordDatum

variable {L : ExactFieldPresentation}

/-- **The pivotal relation of the bends**: the dual letter of the dual letter is the letter, and the cap of the dual
letter is the adjoint of the cup of the letter. -/
def PivotalBends' (R : RecordDatum L) : Prop :=
  (∀ a, R.dual (R.dual a) = a) ∧ ∀ a, HEq (R.cap (R.dual a)) (R.adj (R.cup a))

variable {R : RecordDatum L} {laws : R.Laws} {q : ℕ} {CL : RecordCodeLegs R laws q}

/-- A matrix heterogeneously equal to another is its cast. -/
theorem eq_castM_of_heq {u u' v v' : List (Fin R.letters)} (hu : u = u') (hv : v = v')
    {X : Matrix (R.Reg × WordIdx R.letterDim v) (R.Reg × WordIdx R.letterDim u) L.K}
    {Y : Matrix (R.Reg × WordIdx R.letterDim v') (R.Reg × WordIdx R.letterDim u') L.K} (h : HEq Y X) :
    Y = castM hu hv X := by
  subst hu hv
  exact eq_of_heq h

/-- The adjoint of a cast matrix is the cast of the adjoint. -/
theorem adj_castM {u u' v v' : List (Fin R.letters)} (hu : u = u') (hv : v = v')
    (X : Matrix (R.Reg × WordIdx R.letterDim v) (R.Reg × WordIdx R.letterDim u) L.K) :
    R.adj (castM hu hv X) = castM hv hu (R.adj X) := by
  subst hu hv
  rfl

/-- Adjoints of heterogeneously equal matrices are heterogeneously equal. -/
theorem heq_adj_congr {m n m' n' : Type} (hm : m = m') (hn : n = n') {A : Matrix m n L.K} {B : Matrix m' n' L.K}
    (h : HEq A B) : HEq (R.adj A) (R.adj B) := by
  subst hm hn
  cases h
  rfl

include laws in
/-- The adjoint is an involution. -/
theorem adj_adj' {m n : Type} (M : Matrix m n L.K) : R.adj (R.adj M) = M := by
  ext i j
  simp [RecordDatum.adj, R.conj_conj laws]

/-! ### The coupons, cups and caps -/

/-- **The completion of a coupon holds with no leg.** -/
theorem lholds_conjugate (k : Fin R.signature.coupons) :
    LHolds laws CL (σ := .unit) fun _ => conjugate (wordPassage (R.refPassage laws) (R.signature.input k))
      (wordPassage (R.refPassage laws) (R.signature.output k)) (R.signatureMat k) := by
  have h := lholds_atUnit (laws := laws) (CL := CL) ((legCalculus R laws CL).holds_completion
    (sY := .word (R.signature.input k)) (sV := .word (R.signature.output k)) (R.regAlgebra laws)
    (legCalculus_base R laws CL RecordBase.mul) _ _ (legCalculus_base R laws CL (RecordBase.passage _))
    (legCalculus_base R laws CL (RecordBase.passageInv _)) (legCalculus_base R laws CL (RecordBase.coupon k)))
  refine h.congr (funext fun _ => ?_)
  rw [completion_eq_leftExtend, atUnit_leftExtend]

/-- The value at the unit of the opened cup is the cast cup. -/
theorem atUnit_ocup_eq (a : Fin R.letters) :
    atUnit (R.regAlgebra laws) (ocup laws a) = castM (datumCup_input R a) (datumCup_output R a)
      (conjugate (wordPassage (R.refPassage laws) (R.signature.input (datumCup R a)))
        (wordPassage (R.refPassage laws) (R.signature.output (datumCup R a))) (R.signatureMat (datumCup R a))) := by
  apply eq_castM_of_heq
  rw [ocup, ocomplete, completion_eq_leftExtend, atUnit_leftExtend]
  exact (heq_conjugate laws (datumCup_input R a) (datumCup_output R a) (heq_signatureMat_datumCup a)).symm

/-- The value at the unit of the opened cap is the cast cap. -/
theorem atUnit_ocap_eq (a : Fin R.letters) :
    atUnit (R.regAlgebra laws) (ocap laws a) = castM (datumCap_input R a) (datumCap_output R a)
      (conjugate (wordPassage (R.refPassage laws) (R.signature.input (datumCap R a)))
        (wordPassage (R.refPassage laws) (R.signature.output (datumCap R a))) (R.signatureMat (datumCap R a))) := by
  apply eq_castM_of_heq
  rw [ocap, ocomplete, completion_eq_leftExtend, atUnit_leftExtend]
  exact (heq_conjugate laws (datumCap_input R a) (datumCap_output R a) (heq_signatureMat_datumCap a)).symm

/-- The cup at the unit is a planar map with free code legs. -/
theorem lholds_atUnit_ocup (a : Fin R.letters) :
    LHolds laws CL (σ := .unit) fun _ => atUnit (R.regAlgebra laws) (ocup laws a) := by
  rw [atUnit_ocup_eq]
  exact (lholds_conjugate _).castM _ _

/-- The cap at the unit is a planar map with free code legs. -/
theorem lholds_atUnit_ocap (a : Fin R.letters) :
    LHolds laws CL (σ := .unit) fun _ => atUnit (R.regAlgebra laws) (ocap laws a) := by
  rw [atUnit_ocap_eq]
  exact (lholds_conjugate _).castM _ _

/-- The value at the unit of the cap word of `a :: w` is that of the cap word of `w` times the
    sandwich of the cap of `a` between `revDual w` and `w`. -/
theorem atUnit_capWord_cons (a : Fin R.letters) (w : List (Fin R.letters)) :
    atUnit (R.regAlgebra laws) (capWord laws (a :: w)) = atUnit (R.regAlgebra laws) (capWord laws w) *
      (castM (by simp [revDual_cons]) rfl (R.sandwich laws (R.revDual w) w (atUnit (R.regAlgebra laws) (ocap laws a))) :
        Matrix (R.Reg × WordIdx R.letterDim (R.revDual w ++ w))
          (R.Reg × WordIdx R.letterDim (R.revDual (a :: w) ++ (a :: w))) L.K) := by
  rw [capWord, ocomp, atUnit_compNode, atUnit_ocast, atUnit_otensor_oid_oid]
  rfl

/-- The value at the unit of the cup word of `a :: w`. -/
theorem atUnit_cupWord_cons (a : Fin R.letters) (w : List (Fin R.letters)) :
    atUnit (R.regAlgebra laws) (cupWord laws (a :: w)) = castM rfl (by simp [revDual_cons])
      ((castM rfl rfl (R.sandwich laws [a] [R.dual a] (atUnit (R.regAlgebra laws) (cupWord laws w))) :
        Matrix (R.Reg × WordIdx R.letterDim ([a] ++ ((w ++ R.revDual w) ++ [R.dual a])))
          (R.Reg × WordIdx R.letterDim [a, R.dual a]) L.K) *
        atUnit (R.regAlgebra laws) (ocup laws a)) := by
  rw [cupWord, atUnit_ocast, ocomp, atUnit_compNode, atUnit_otensor_oid_oid]
  rfl

/-- The identity is a planar map with free code legs. -/
theorem lholds_one (u : List (Fin R.letters)) :
    LHolds laws CL (σ := .unit) (u := u) (v := u) fun _ => 1 :=
  (legCalculus R laws CL).one

/-- **The nested cap of a word holds with no leg.** -/
theorem lholds_atUnit_capWord : ∀ w : List (Fin R.letters),
    LHolds laws CL (σ := .unit) fun _ => atUnit (R.regAlgebra laws) (capWord laws w)
  | [] => (lholds_one []).congr (funext fun _ => (atUnit_oid_one laws []).symm)
  | a :: w => by
    rw [atUnit_capWord_cons]
    exact (lholds_atUnit_capWord w).const_mul (((lholds_atUnit_ocap a).sandwich _ _).castM _ _)

/-- **The nested cup of a word holds with no leg.** -/
theorem lholds_atUnit_cupWord : ∀ w : List (Fin R.letters),
    LHolds laws CL (σ := .unit) fun _ => atUnit (R.regAlgebra laws) (cupWord laws w)
  | [] => (lholds_one []).congr (funext fun _ => (atUnit_oid_one laws []).symm)
  | a :: w => by
    rw [atUnit_cupWord_cons]
    exact ((((lholds_atUnit_cupWord w).sandwich _ _).castM rfl rfl).const_mul (lholds_atUnit_ocup a)).castM _ _

/-! ### The adjoints through the pivotal relation -/

/-- The adjoint of the cup of `a` is the cap of the dual, for pivotal bends. -/
theorem heq_adj_cup (hp : R.PivotalBends') (a : Fin R.letters) : HEq (R.adj (R.cup a)) (R.cap (R.dual a)) :=
  (hp.2 a).symm

include laws in
/-- The adjoint of the cap of `a` is the cup of the dual, for pivotal bends. -/
theorem heq_adj_cap (hp : R.PivotalBends') (a : Fin R.letters) : HEq (R.adj (R.cap a)) (R.cup (R.dual a)) := by
  have h1 : HEq (R.cap a) (R.adj (R.cup (R.dual a))) :=
    (congr_arg_heq R.cap (hp.1 a).symm).trans (hp.2 (R.dual a))
  have h2 := heq_adj_congr (R := R) rfl (by rw [hp.1 a]) h1
  rw [adj_adj' (laws := laws)] at h2
  exact h2

/-- The adjoint of the cap at the unit is a planar map, for pivotal bends. -/
theorem lholds_adj_atUnit_ocap (hp : R.PivotalBends') (a : Fin R.letters) :
    LHolds laws CL (σ := .unit) fun _ => R.adj (atUnit (R.regAlgebra laws) (ocap laws a)) := by
  have e : R.adj (atUnit (R.regAlgebra laws) (ocap laws a)) =
      castM rfl (by rw [hp.1 a]) (atUnit (R.regAlgebra laws) (ocup laws (R.dual a))) := by
    apply eq_castM_of_heq
    rw [ocap, ocomplete, completion_eq_leftExtend, atUnit_leftExtend, adj_conjugate laws, ocup, ocomplete,
      completion_eq_leftExtend, atUnit_leftExtend]
    exact heq_conjugate laws rfl (by rw [hp.1 a]) (heq_adj_cap (laws := laws) hp a)
  rw [e]
  exact (lholds_atUnit_ocup _).castM _ _

/-- The adjoint of the cup at the unit is a planar map, for pivotal bends. -/
theorem lholds_adj_atUnit_ocup (hp : R.PivotalBends') (a : Fin R.letters) :
    LHolds laws CL (σ := .unit) fun _ => R.adj (atUnit (R.regAlgebra laws) (ocup laws a)) := by
  have e : R.adj (atUnit (R.regAlgebra laws) (ocup laws a)) =
      castM (by rw [hp.1 a]) rfl (atUnit (R.regAlgebra laws) (ocap laws (R.dual a))) := by
    apply eq_castM_of_heq
    rw [ocup, ocomplete, completion_eq_leftExtend, atUnit_leftExtend, adj_conjugate laws, ocap, ocomplete,
      completion_eq_leftExtend, atUnit_leftExtend]
    exact heq_conjugate laws (by rw [hp.1 a]) rfl (heq_adj_cup hp a)
  rw [e]
  exact (lholds_atUnit_ocap _).castM _ _

/-- **The adjoint of the nested cap of a word holds with no leg**, through the pivotal relation. -/
theorem lholds_adj_atUnit_capWord (hp : R.PivotalBends') : ∀ w : List (Fin R.letters),
    LHolds laws CL (σ := .unit) fun _ => R.adj (atUnit (R.regAlgebra laws) (capWord laws w))
  | [] => by
    show LHolds laws CL (σ := .unit) (u := []) (v := []) fun _ => R.adj (atUnit (R.regAlgebra laws) (oid laws []))
    rw [atUnit_oid_one, adj_one]
    exact lholds_one []
  | a :: w => by
    rw [atUnit_capWord_cons, R.adj_mul, adj_castM, adj_sandwich]
    exact ((((lholds_adj_atUnit_ocap hp a).sandwich _ _).castM _ _)).const_mul (lholds_adj_atUnit_capWord hp w)

/-- **The adjoint of the nested cup of a word holds with no leg**, through the pivotal relation. -/
theorem lholds_adj_atUnit_cupWord (hp : R.PivotalBends') : ∀ w : List (Fin R.letters),
    LHolds laws CL (σ := .unit) fun _ => R.adj (atUnit (R.regAlgebra laws) (cupWord laws w))
  | [] => by
    show LHolds laws CL (σ := .unit) (u := []) (v := []) fun _ => R.adj (atUnit (R.regAlgebra laws) (oid laws []))
    rw [atUnit_oid_one, adj_one]
    exact lholds_one []
  | a :: w => by
    rw [atUnit_cupWord_cons, adj_castM, R.adj_mul, adj_castM, adj_sandwich]
    exact ((lholds_adj_atUnit_ocup hp a).const_mul (((lholds_adj_atUnit_cupWord hp w).sandwich _ _).castM rfl rfl)).castM _ _

/-! ### The caps around a cap layer -/

/-- The left caps are a planar map. -/
theorem lholds_capsLeft (l u : List (Fin R.letters)) :
    LHolds laws CL (σ := .unit) fun _ => capsLeft laws l u :=
  ((lholds_atUnit_capWord l).sandwich [] u).castM _ _

/-- The right caps are a planar map, for pivotal bends. -/
theorem lholds_capsRight (hp : R.PivotalBends') (l u r : List (Fin R.letters)) :
    LHolds laws CL (σ := .unit) fun _ => capsRight laws l u r :=
  ((lholds_adj_atUnit_cupWord hp r).sandwich _ []).castM _ _

/-- The adjoint of the left caps is a planar map, for pivotal bends. -/
theorem lholds_adj_capsLeft (hp : R.PivotalBends') (l u : List (Fin R.letters)) :
    LHolds laws CL (σ := .unit) fun _ => R.adj (capsLeft laws l u) := by
  unfold capsLeft
  rw [adj_castM, adj_sandwich]
  exact ((lholds_adj_atUnit_capWord hp l).sandwich [] u).castM _ _

/-- The adjoint of the right caps is a planar map. -/
theorem lholds_adj_capsRight (l u r : List (Fin R.letters)) :
    LHolds laws CL (σ := .unit) fun _ => R.adj (capsRight laws l u r) := by
  unfold capsRight
  rw [adj_castM, adj_sandwich, adj_adj' (laws := laws)]
  exact ((lholds_atUnit_cupWord r).sandwich _ []).castM _ _

/-- **The caps around a cap layer hold with no leg.** -/
theorem lholds_capsAround (hp : R.PivotalBends') (l u r : List (Fin R.letters)) :
    LHolds laws CL (σ := .unit) fun _ => R.capsAround l u r := by
  rw [capsAround_eq laws]
  exact (lholds_capsLeft l u).const_mul (lholds_capsRight hp l u r)

/-- **The adjoint of the caps around a cap layer holds with no leg**, through the pivotal relation. -/
theorem lholds_adj_capsAround (hp : R.PivotalBends') (l u r : List (Fin R.letters)) :
    LHolds laws CL (σ := .unit) fun _ => R.adj (R.capsAround l u r) := by
  rw [capsAround_eq laws, R.adj_mul]
  exact (lholds_adj_capsRight l u r).const_mul (lholds_adj_capsLeft hp l u)

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
