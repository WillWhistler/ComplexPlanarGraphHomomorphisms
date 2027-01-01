module

public import SymPlGH.Evaluation.Odd.Record.TwistedInterchange
public import SymPlGH.Evaluation.Odd.Record.PassageWord
public import SymPlGH.Evaluation.Odd.Record.RightLinClosure
public import SymPlGH.Evaluation.Odd.Record.DensitySlotMove
public import SymPlGH.Evaluation.Odd.Record.BendTrace
public import SymPlGH.Evaluation.Odd.Record.RootCoefficient

/-!
# Maps inserted in a gap of a word, and the exchange of disjoint insertions

Section 15 (for an internal edge the subtree on the side away from the initial
perimeter gap is taken; its external positions form a consecutive interval T_I, and after orienting the cut
the partial tree is an actual map f : L_g -> T_I), Lemma 13.25 (the interchange law).

`gapIns a₁ a₂ Y = 1_{a₁} ⊠ Y ⊠ 1_{a₂}` puts an opened map `Y` in the gap between the words `a₁` and `a₂`; it keeps the
twist and the right-linearity of `Y` (`twisted_gapIns`, `olin_gapIns`). Gap insertions regroup with the words around
them (`heq_gapIns_regroup`, `heq_gapIns_otensor_oid`, `heq_oid_otensor_gapIns`), compose in one gap
(`gapIns_ocomp`), and two operations on disjoint parts of a word exchange, the operation on the left part moved by the
twist of the one on the right part (`exchange_left_right`, from `otensor_ocomp_twisted`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped BigOperators Kronecker

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} (laws : R.Laws)

/-- **An opened map put in the gap between two words**: `1_{a₁} ⊠ Y ⊠ 1_{a₂}`. -/
def gapIns (a₁ a₂ : List (Fin R.letters)) {u v : List (Fin R.letters)} (Y : R.OMap u v) :
    R.OMap (a₁ ++ u ++ a₂) (a₁ ++ v ++ a₂) :=
  otensor laws (otensor laws (oid laws a₁) Y) (oid laws a₂)

variable {laws}

/-! ## Twists and right-linearity -/

/-- The identity of a word is twisted by `1` at the unit. -/
theorem twisted_oid (u : List (Fin R.letters)) : R.Twisted laws 1 (atUnit (R.regAlgebra laws) (oid laws u)) := by
  rw [atUnit_oid_one]
  exact twisted_one_one laws

/-- **The tensor product of twisted maps is twisted by the product of the twists.** -/
theorem twisted_otensor {u v u' v' : List (Fin R.letters)} {g h : R.Perms} {f : R.OMap u v} {f' : R.OMap u' v'}
    (hf : R.Twisted laws g (atUnit (R.regAlgebra laws) f)) (hf' : R.Twisted laws h (atUnit (R.regAlgebra laws) f')) :
    R.Twisted laws (g * h) (atUnit (R.regAlgebra laws) (otensor laws f f')) := by
  rw [atUnit_otensor]
  exact Twisted.submatrix (R.tensorConj_twisted laws _ (R.passLeft_wordPassage laws u)
    (R.slotNatural_wordPassage laws u) hf hf') _ _

/-- Inserting a map twisted by `h` in a gap keeps it twisted by `h`. -/
theorem twisted_gapIns (a₁ a₂ : List (Fin R.letters)) {u v : List (Fin R.letters)} {h : R.Perms}
    {Y : R.OMap u v} (hY : R.Twisted laws h (atUnit (R.regAlgebra laws) Y)) :
    R.Twisted laws h (atUnit (R.regAlgebra laws) (gapIns laws a₁ a₂ Y)) := by
  have e := twisted_otensor (twisted_otensor (twisted_oid (laws := laws) a₁) hY) (twisted_oid (laws := laws) a₂)
  rwa [one_mul, mul_one] at e

/-- Inserting a linear map in a gap keeps it linear. -/
theorem olin_gapIns (a₁ a₂ : List (Fin R.letters)) {u v : List (Fin R.letters)} {Y : R.OMap u v}
    (hY : R.OLin laws Y) : R.OLin laws (gapIns laws a₁ a₂ Y) :=
  olin_otensor (olin_otensor (olin_oid a₁) hY) (olin_oid a₂)

/-! ## Moves by slot permutations -/

/-- Moving the reference by `h` and then by `g` is moving it by `g * h`. -/
theorem moveRef_moveRef (laws : R.Laws) (g h : R.Perms) {Y V : Type} [Fintype Y] [DecidableEq Y] [Fintype V]
    [DecidableEq V] (M : Matrix (R.Reg × V) ((R.Reg × R.Reg) × Y) L.K) :
    R.moveRef g (R.moveRef h M) = R.moveRef (g * h) M := by
  simp only [moveRef]
  rw [laws.slotAction_mul, _root_.mul_inv_rev, laws.slotAction_mul,
    show (R.slotAction g * R.slotAction h) ⊗ₖ (1 : Matrix V V L.K) =
      (R.slotAction g ⊗ₖ (1 : Matrix V V L.K)) * (R.slotAction h ⊗ₖ (1 : Matrix V V L.K)) by
      rw [← Matrix.mul_kronecker_mul, Matrix.mul_one],
    show ((R.slotAction h⁻¹ * R.slotAction g⁻¹) ⊗ₖ (R.slotAction h⁻¹ * R.slotAction g⁻¹)) ⊗ₖ (1 : Matrix Y Y L.K) =
      ((R.slotAction h⁻¹ ⊗ₖ R.slotAction h⁻¹) ⊗ₖ (1 : Matrix Y Y L.K)) *
        ((R.slotAction g⁻¹ ⊗ₖ R.slotAction g⁻¹) ⊗ₖ (1 : Matrix Y Y L.K)) by
      rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one]]
  simp only [Matrix.mul_assoc]

/-- Moving the reference by `1` does nothing. -/
theorem moveRef_one (laws : R.Laws) {Y V : Type} [Fintype Y] [DecidableEq Y] [Fintype V] [DecidableEq V]
    (M : Matrix (R.Reg × V) ((R.Reg × R.Reg) × Y) L.K) : R.moveRef 1 M = M := by
  simp only [moveRef, inv_one, laws.slotAction_one, Matrix.one_kronecker_one, Matrix.one_mul, Matrix.mul_one]

/-- Moving the reference of a left linear map keeps it left linear. -/
theorem leftLinear_moveRef (laws : R.Laws) (g : R.Perms) {u v : List (Fin R.letters)} {f : R.OMap u v}
    (hf : R.LeftLinear f) : R.LeftLinear (R.moveRef g f) := by
  rw [R.eq_leftExtend_atUnit laws hf, moveRef_leftExtend]
  exact R.leftLinear_leftExtend laws _

/-- Moving the reference commutes with inserting in a gap. -/
theorem moveRef_gapIns (g : R.Perms) (a₁ a₂ : List (Fin R.letters)) {u v : List (Fin R.letters)} (Y : R.OMap u v) :
    R.moveRef g (gapIns laws a₁ a₂ Y) = gapIns laws a₁ a₂ (R.moveRef g Y) := by
  unfold gapIns
  rw [moveRef_otensor laws, moveRef_otensor laws, moveRef_oid laws, moveRef_oid laws]

/-! ## Regrouping -/

/-- A map inserted in a gap, tensored on the right with an identity, is the map inserted in the enlarged gap. -/
theorem heq_gapIns_otensor_oid (a₁ a₂ Q : List (Fin R.letters)) {u v : List (Fin R.letters)} (Y : R.OMap u v) :
    HEq (otensor laws (gapIns laws a₁ a₂ Y) (oid laws Q)) (gapIns laws a₁ (a₂ ++ Q) Y) := by
  unfold gapIns
  rw [← otensor_oid_oid laws a₂ Q]
  exact heq_otensor_assoc _ _ _

/-- An identity tensored on the left with a map inserted in a gap is the map inserted in the enlarged gap. -/
theorem heq_oid_otensor_gapIns (P a₁ a₂ : List (Fin R.letters)) {u v : List (Fin R.letters)} (Y : R.OMap u v) :
    HEq (otensor laws (oid laws P) (gapIns laws a₁ a₂ Y)) (gapIns laws (P ++ a₁) a₂ Y) := by
  unfold gapIns
  rw [← otensor_oid_oid laws P a₁]
  refine (heq_otensor_assoc _ _ _).symm.trans ?_
  refine heq_otensor (List.append_assoc _ _ _).symm (List.append_assoc _ _ _).symm rfl rfl ?_ HEq.rfl
  exact (heq_otensor_assoc _ _ _).symm

/-- Inserting in the gap of `a₁ ++ b₁` and `b₂ ++ a₂` is inserting in the gap of `b₁`, `b₂` and then in the gap of
`a₁`, `a₂`. -/
theorem heq_gapIns_regroup (a₁ b₁ b₂ a₂ : List (Fin R.letters)) {u v : List (Fin R.letters)} (Y : R.OMap u v) :
    HEq (gapIns laws (a₁ ++ b₁) (b₂ ++ a₂) Y) (gapIns laws a₁ a₂ (gapIns laws b₁ b₂ Y)) := by
  refine (heq_oid_otensor_gapIns a₁ b₁ (b₂ ++ a₂) Y).symm.trans ?_
  refine (heq_otensor rfl rfl (by simp) (by simp) HEq.rfl (heq_gapIns_otensor_oid b₁ b₂ a₂ Y).symm).trans ?_
  unfold gapIns
  exact (heq_otensor_assoc _ _ _).symm

/-- A map with identities on both sides is the map inserted in the gap. -/
theorem heq_oid_otensor_otensor_oid (P r : List (Fin R.letters)) {u v : List (Fin R.letters)} (X : R.OMap u v) :
    HEq (otensor laws (oid laws P) (otensor laws X (oid laws r))) (gapIns laws P r X) := by
  unfold gapIns
  exact (heq_otensor_assoc _ _ _).symm

/-! ## Composition in one gap and exchange of disjoint operations -/

/-- **Two maps in the same gap compose in the gap**, the outer one twisted and the inner one right-linear. -/
theorem gapIns_ocomp (a₁ a₂ : List (Fin R.letters)) {u v w : List (Fin R.letters)} {h : R.Perms}
    (Y : R.OMap v w) (V : R.OMap u v) (hY : R.Twisted laws h (atUnit (R.regAlgebra laws) Y)) (hV : R.OLin laws V) :
    ocomp laws (gapIns laws a₁ a₂ Y) (gapIns laws a₁ a₂ V) = gapIns laws a₁ a₂ (ocomp laws Y V) := by
  unfold gapIns
  rw [otensor_ocomp laws _ _ _ _ (olin_otensor (olin_oid a₁) hV) (fun x => by
      rw [atUnit_oid_one, Matrix.mul_one, Matrix.one_mul]),
    otensor_ocomp_twisted laws h _ _ _ _ (olin_oid a₁) hY, moveRef_oid laws, ocomp_oid_right, ocomp_oid_right]

/-- **Two operations on disjoint parts of a word exchange**: the operation `Vl` on the left part and the operation `Xr`
on the right part, twisted by `α_g`, give `(1 ⊠ Xr)(Vl ⊠ 1) = (α_g(Vl) ⊠ 1)(1 ⊠ Xr)`. -/
theorem exchange_left_right {u P Q Q' : List (Fin R.letters)} {g : R.Perms} (Vl : R.OMap u P) (Xr : R.OMap Q Q')
    (hVl : R.OLin laws Vl) (hVl' : R.LeftLinear Vl) (hXr : R.Twisted laws g (atUnit (R.regAlgebra laws) Xr))
    (hXr' : R.LeftLinear Xr) :
    ocomp laws (otensor laws (oid laws P) Xr) (otensor laws Vl (oid laws Q)) =
      ocomp laws (otensor laws (R.moveRef g Vl) (oid laws Q')) (otensor laws (oid laws u) Xr) := by
  rw [otensor_ocomp_twisted laws g _ _ _ _ hVl hXr, otensor_ocomp laws _ _ _ _ (olin_oid u) (fun x => by
      rw [atUnit_oid_one, Matrix.mul_one, Matrix.one_mul]),
    ocomp_oid_right, ocomp_oid_right, ocomp_oid_left _ _ (leftLinear_moveRef laws g hVl'), ocomp_oid_left _ _ hXr']

/-! ## The steps of a factorization through a gap -/

/-- **An operation right of an interval factor**: if `T` factors as the map `V` in the gap `a₁ | a₂` after `y`, and
an operation `X : Xi → O`, twisted by `α_g`, acts in a gap `l | r` at or after the end of that interval, the
composite factors as `α_g(V)` in the gap `a₁ | c O r` after another right-linear map. -/
theorem step_right {a₁ M c r Xi O : List (Fin R.letters)} {g : R.Perms} (X : R.OMap Xi O) (V : R.OMap [] M)
    (hX : R.Twisted laws g (atUnit (R.regAlgebra laws) X)) (hXO : R.OLin laws X) (hV : R.OLin laws V)
    {l a₂ : List (Fin R.letters)} (hl : l = a₁ ++ M ++ c) (ha₂ : a₂ = c ++ (Xi ++ r))
    (y : R.OMap [] (a₁ ++ [] ++ a₂)) (hy : R.OLin laws y) (T : R.OMap [] (l ++ Xi ++ r))
    (hT : HEq T (ocomp laws (gapIns laws a₁ a₂ V) y)) :
    ∃ y' : R.OMap [] (a₁ ++ [] ++ (c ++ (O ++ r))), R.OLin laws y' ∧
      HEq (ocomp laws (gapIns laws l r X) T) (ocomp laws (gapIns laws a₁ (c ++ (O ++ r)) (R.moveRef g V)) y') := by
  subst hl ha₂
  have hXr : R.Twisted laws g (atUnit (R.regAlgebra laws) (otensor laws X (oid laws r))) := by
    have e := twisted_otensor hX (twisted_oid (laws := laws) r)
    rwa [mul_one] at e
  have hE := exchange_left_right (gapIns laws a₁ c V) (otensor laws X (oid laws r)) (olin_gapIns a₁ c hV)
    (leftLinear_otensor laws _ _) hXr (leftLinear_otensor laws _ _)
  rw [moveRef_gapIns] at hE
  set y₁ : R.OMap [] ((a₁ ++ [] ++ c) ++ (Xi ++ r)) := ocast R rfl (by simp) y with hy₁
  set Xr : R.OMap ((a₁ ++ [] ++ c) ++ (Xi ++ r)) ((a₁ ++ [] ++ c) ++ (O ++ r)) :=
    otensor laws (oid laws (a₁ ++ [] ++ c)) (otensor laws X (oid laws r)) with hXrdef
  refine ⟨ocast R rfl (by simp) (ocomp laws Xr y₁), olin_ocast _ _ (olin_ocomp
    (olin_otensor (olin_oid _) (olin_otensor hXO (olin_oid r))) (olin_ocast _ _ hy)), ?_⟩
  have h1 : HEq (gapIns laws (a₁ ++ M ++ c) r X)
      (otensor laws (oid laws (a₁ ++ M ++ c)) (otensor laws X (oid laws r))) :=
    (heq_oid_otensor_otensor_oid _ _ X).symm
  have h2 : HEq T (ocomp laws (otensor laws (gapIns laws a₁ c V) (oid laws (Xi ++ r))) y₁) :=
    hT.trans (heq_ocomp rfl (by simp) (by simp) (heq_gapIns_otensor_oid a₁ c (Xi ++ r) V).symm
      (heq_ocast _ _ y).symm)
  refine (heq_ocomp (laws := laws) rfl (by simp) (by simp) h1 h2).trans ?_
  have h4 : ocomp laws (otensor laws (oid laws (a₁ ++ M ++ c)) (otensor laws X (oid laws r)))
      (ocomp laws (otensor laws (gapIns laws a₁ c V) (oid laws (Xi ++ r))) y₁) =
      ocomp laws (otensor laws (gapIns laws a₁ c (R.moveRef g V)) (oid laws (O ++ r))) (ocomp laws Xr y₁) := by
    rw [ocomp_assoc, ocomp_assoc]
    exact congrArg (fun Z => ocomp laws Z y₁) hE
  refine (heq_of_eq h4).trans ?_
  exact heq_ocomp rfl (by simp) (by simp) (heq_gapIns_otensor_oid a₁ c (O ++ r) (R.moveRef g V))
    (heq_ocast _ _ _).symm

/-- **An operation left of an interval factor**: if `T` factors as the map `V`, twisted by `α_h`, in the gap
`l Xi d | a₂` after `y`, and an operation `X : Xi → O` acts in the gap `l | r` before that interval, the composite
factors as `V` in the gap `l O d | a₂` after another right-linear map (the operation moved by `α_h⁻¹`). -/
theorem step_left {l d M a₂ Xi O : List (Fin R.letters)} {h : R.Perms} (X : R.OMap Xi O) (V : R.OMap [] M)
    (hXm : R.OLin laws (R.moveRef h⁻¹ X))
    (hV : R.Twisted laws h (atUnit (R.regAlgebra laws) V)) {a₁ r : List (Fin R.letters)}
    (ha₁ : a₁ = l ++ Xi ++ d) (hr : r = d ++ M ++ a₂)
    (y : R.OMap [] (a₁ ++ [] ++ a₂)) (hy : R.OLin laws y) (T : R.OMap [] (l ++ Xi ++ r))
    (hT : HEq T (ocomp laws (gapIns laws a₁ a₂ V) y)) :
    ∃ y' : R.OMap [] ((l ++ O ++ d) ++ [] ++ a₂), R.OLin laws y' ∧
      HEq (ocomp laws (gapIns laws l r X) T) (ocomp laws (gapIns laws (l ++ O ++ d) a₂ V) y') := by
  subst ha₁ hr
  set Vl : R.OMap (l ++ Xi) (l ++ O) := otensor laws (oid laws l) X with hVl
  set Xr : R.OMap (d ++ [] ++ a₂) (d ++ M ++ a₂) := gapIns laws d a₂ V with hXr
  have hVlm : R.moveRef h⁻¹ Vl = otensor laws (oid laws l) (R.moveRef h⁻¹ X) := by
    rw [hVl, moveRef_otensor laws, moveRef_oid laws]
  have hE := exchange_left_right (R.moveRef h⁻¹ Vl) Xr (by rw [hVlm]; exact olin_otensor (olin_oid l) hXm)
    (leftLinear_moveRef laws _ (leftLinear_otensor laws _ _)) (twisted_gapIns d a₂ hV) (leftLinear_otensor laws _ _)
  rw [moveRef_moveRef laws, mul_inv_cancel, moveRef_one laws] at hE
  set y₁ : R.OMap [] ((l ++ Xi) ++ (d ++ [] ++ a₂)) := ocast R rfl (by simp) y with hy₁
  refine ⟨ocast R rfl (by simp) (ocomp laws (otensor laws (R.moveRef h⁻¹ Vl) (oid laws (d ++ [] ++ a₂))) y₁),
    olin_ocast _ _ (olin_ocomp (olin_otensor (by rw [hVlm]; exact olin_otensor (olin_oid l) hXm) (olin_oid _))
      (olin_ocast _ _ hy)), ?_⟩
  have h1 : HEq (gapIns laws l (d ++ M ++ a₂) X) (otensor laws Vl (oid laws (d ++ M ++ a₂))) := HEq.rfl
  have h2 : HEq T (ocomp laws (otensor laws (oid laws (l ++ Xi)) Xr) y₁) :=
    hT.trans (heq_ocomp rfl (by simp) (by simp) (heq_oid_otensor_gapIns (l ++ Xi) d a₂ V).symm
      (heq_ocast _ _ y).symm)
  refine (heq_ocomp (laws := laws) rfl (by simp) rfl h1 h2).trans ?_
  have h4 : ocomp laws (otensor laws Vl (oid laws (d ++ M ++ a₂)))
        (ocomp laws (otensor laws (oid laws (l ++ Xi)) Xr) y₁) =
      ocomp laws (otensor laws (oid laws (l ++ O)) Xr)
        (ocomp laws (otensor laws (R.moveRef h⁻¹ Vl) (oid laws (d ++ [] ++ a₂))) y₁) := by
    rw [ocomp_assoc, ocomp_assoc]
    exact congrArg (fun Z => ocomp laws Z y₁) hE.symm
  refine (heq_of_eq h4).trans ?_
  exact heq_ocomp rfl (by simp) (by simp) (heq_oid_otensor_gapIns (l ++ O) d a₂ V) (heq_ocast _ _ _).symm

/-- **An operation inside an interval factor**: if `T` factors as the map `V` in the gap `a₁ | a₂` after `y`, with
the interval word `M₁ Xi M₂`, and an operation `X : Xi → O`, twisted, acts in the gap `a₁ M₁ | M₂ a₂`, the composite
factors as `X` in the gap `M₁ | M₂` after `V`, in the gap `a₁ | a₂`, after `y`. -/
theorem step_inside {a₁ M₁ M₂ a₂ Xi O M : List (Fin R.letters)} {g : R.Perms} (X : R.OMap Xi O) (V : R.OMap [] M)
    (hX : R.Twisted laws g (atUnit (R.regAlgebra laws) X)) (hV : R.OLin laws V) (hM : M = M₁ ++ Xi ++ M₂)
    {l r : List (Fin R.letters)} (hl : l = a₁ ++ M₁) (hr : r = M₂ ++ a₂)
    (y : R.OMap [] (a₁ ++ [] ++ a₂)) (T : R.OMap [] (l ++ Xi ++ r))
    (hT : HEq T (ocomp laws (gapIns laws a₁ a₂ V) y)) :
    HEq (ocomp laws (gapIns laws l r X) T)
      (ocomp laws (gapIns laws a₁ a₂ (ocomp laws (gapIns laws M₁ M₂ X) (ocast R rfl hM V))) y) := by
  subst hl hr hM
  have h1 := heq_ocomp (laws := laws) rfl (by simp) (by simp) (heq_gapIns_regroup (laws := laws) a₁ M₁ M₂ a₂ X) hT
  refine h1.trans (heq_of_eq ?_)
  rw [ocomp_assoc, gapIns_ocomp a₁ a₂ _ V (twisted_gapIns M₁ M₂ hX) hV]
  rfl

/-- **A juxtaposition on the right of a factored state**: the factor stays in its gap, the right word joins `a₂`. -/
theorem step_jux_left {a₁ M a₂ w w' : List (Fin R.letters)} (V : R.OMap [] M) (hw : a₁ ++ M ++ a₂ = w)
    (y : R.OMap [] (a₁ ++ [] ++ a₂)) (hy : R.OLin laws y) (T : R.OMap [] w)
    (hT : HEq T (ocomp laws (gapIns laws a₁ a₂ V) y)) (u' : R.OMap [] w') (hu' : R.OLin laws u')
    (hu'L : R.LeftLinear u') :
    ∃ y' : R.OMap [] (a₁ ++ [] ++ (a₂ ++ w')), R.OLin laws y' ∧
      HEq (otensor laws T u') (ocomp laws (gapIns laws a₁ (a₂ ++ w') V) y') := by
  subst hw
  refine ⟨ocast R (by simp) (by simp) (otensor laws y u'), olin_ocast _ _ (olin_otensor hy hu'), ?_⟩
  have h1 : HEq (otensor laws T u') (otensor laws (ocomp laws (gapIns laws a₁ a₂ V) y) u') :=
    heq_otensor rfl (by simp) rfl rfl hT HEq.rfl
  refine h1.trans ?_
  have h2 : otensor laws (ocomp laws (gapIns laws a₁ a₂ V) y) u' =
      ocomp laws (otensor laws (gapIns laws a₁ a₂ V) (oid laws w')) (otensor laws y u') := by
    rw [otensor_ocomp laws _ _ _ _ hy (fun x => by rw [atUnit_oid_one, Matrix.mul_one, Matrix.one_mul]),
      ocomp_oid_left _ _ hu'L]
  rw [h2]
  exact heq_ocomp (by simp) (by simp) (by simp) (heq_gapIns_otensor_oid a₁ a₂ w' V) (heq_ocast _ _ _).symm

/-- **A juxtaposition on the left of a factored state**: the factor stays in its gap, the left word joins `a₁`, and
the left state is moved by the inverse twist of the factor. -/
theorem step_jux_right {a₁ M a₂ w w' : List (Fin R.letters)} {h : R.Perms} (V : R.OMap [] M)
    (hV : R.Twisted laws h (atUnit (R.regAlgebra laws) V)) (hw : a₁ ++ M ++ a₂ = w')
    (y : R.OMap [] (a₁ ++ [] ++ a₂)) (hy : R.OLin laws y) (T : R.OMap [] w')
    (hT : HEq T (ocomp laws (gapIns laws a₁ a₂ V) y)) (u : R.OMap [] w) (hum : R.OLin laws (R.moveRef h⁻¹ u))
    (huL : R.LeftLinear u) :
    ∃ y' : R.OMap [] ((w ++ a₁) ++ [] ++ a₂), R.OLin laws y' ∧
      HEq (otensor laws u T) (ocomp laws (gapIns laws (w ++ a₁) a₂ V) y') := by
  subst hw
  refine ⟨ocast R (by simp) (by simp) (otensor laws (R.moveRef h⁻¹ u) y), olin_ocast _ _ (olin_otensor hum hy), ?_⟩
  have h1 : HEq (otensor laws u T) (otensor laws u (ocomp laws (gapIns laws a₁ a₂ V) y)) :=
    heq_otensor rfl rfl rfl (by simp) HEq.rfl hT
  refine h1.trans ?_
  have h2 : otensor laws u (ocomp laws (gapIns laws a₁ a₂ V) y) =
      ocomp laws (otensor laws (oid laws w) (gapIns laws a₁ a₂ V)) (otensor laws (R.moveRef h⁻¹ u) y) := by
    rw [otensor_ocomp_twisted laws h _ _ _ _ hum (twisted_gapIns a₁ a₂ hV), moveRef_moveRef laws, mul_inv_cancel,
      moveRef_one laws, ocomp_oid_left _ _ huL]
  rw [h2]
  exact heq_ocomp (by simp) (by simp) (by simp) (heq_oid_otensor_gapIns w a₁ a₂ V) (heq_ocast _ _ _).symm

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
