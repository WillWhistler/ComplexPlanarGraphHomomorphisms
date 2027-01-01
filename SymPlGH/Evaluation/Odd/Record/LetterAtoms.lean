module

public import SymPlGH.Evaluation.Odd.Record.LetterCentralAtoms
public import SymPlGH.Evaluation.Odd.Record.Whole.WholeLetterPasses
public import SymPlGH.Evaluation.Odd.Record.ClosedPasses
public import SymPlGH.Evaluation.Odd.Record.CentralIdem

@[expose] public section

attribute [local simp] Function.swap

/-!
# The central elements passing the letters and the atoms of the whole lifts below them

Lemma 15.17 (the endomorphisms of the unit of the verification category are central elements of
`R` whose two actions agree on every object; the simple components below an available projection carry the graded
fibre functor), Lemma 15.24 (the curl of a letter).

* `RecordDatum.ocut_eq_rcut_of_letterCentral`: a central element passing every letter (`RecordDatum.LetterCentral`)
  has equal cuts on every bimodule map; `RecordDatum.cutProd`: the product of the cuts `z - ν c` over a list of values;
  with `z` and `c` in an algebra of central elements passing the letters of a set (`RecordDatum.LetterAlgebra`) it lies
  in the algebra.
* `WholeLifts.scalar_of_letterCentral`: a central element passing every letter is a scalar of the whole lifts;
  `WholeLifts.scalar_of_neutral_nil`: a closed neutral map is the cut of the identity by a scalar;
  `WholeLifts.scalarLetterAlgebra`: the scalars passing the letters of a set, an algebra stable under the slot moves
  of the group of the whole lifts.
* `WholeLifts.exists_sum_atomsBelow`: a self-adjoint idempotent scalar is the sum of the atoms below it.
* `WholeLifts.closedBelow_of_letterCentralOn`: the atoms below a self-adjoint idempotent scalar passing the letters of
  the pieces are closed under the paths of the readers.
* `WholeLifts.loop_letter`, `WholeLifts.letterCentral_loop`: the loop of a whole type is passed by every letter, so it
  is the cut of the identity by a central element passing every letter.
* `WholeLifts.prod_eq_smul_of_letterAtomOn`: when the field splits the scalar algebra, an element of an algebra of
  scalars passing the letters of a set acts by one scalar on an atom of the algebra; `WholeLifts.loop_smul_belowOn`:
  the loop of a whole type has one scalar at all the atoms of the whole lifts below such an atom, when the algebra
  contains the scalars passing every letter.
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)
open Matrix

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {ls : Set (Fin R.letters)}

/-- **A central element passing every letter has equal cuts on every bimodule map.** -/
theorem ocut_eq_rcut_of_letterCentral {z : R.Reg → L.K} (hz : R.LetterCentral laws z) {u v : List (Fin R.letters)}
    (f : R.OMap u v) (hf : R.OBimod laws f) : ocut R z f = rcut laws z f :=
  ocut_eq_rcut_of_letterCentralOn hz (fun b _ => Set.mem_univ b) f hf

/-- **The product of the cuts `z - ν c` over a list of values `ν`**, times `c`. -/
def cutProd (z c : R.Reg → L.K) : List L.K → R.Reg → L.K
  | [] => c
  | ν :: l => R.prod (z - ν • c) (cutProd z c l)

/-- The cut product `Π (z - ν c) · c` of members of a letter algebra is a member. -/
theorem letterCentral_cutProd {P : R.LetterAlgebra laws ls} {z c : R.Reg → L.K} (hz : P.mem z) (hc : P.mem c) :
    ∀ l, P.mem (cutProd z c l)
  | [] => hc
  | ν :: l => P.prod_mem (LetterAlgebra.sub_mem hz (P.smul_mem ν hc)) (letterCentral_cutProd hz hc l)

/-- For an idempotent `c`, the cut product is fixed by multiplication with `c`. -/
theorem cutProd_prod (laws : R.Laws) {z c : R.Reg → L.K} (hcc : R.prod c c = c) :
    ∀ l, R.prod (cutProd z c l) c = cutProd z c l
  | [] => hcc
  | ν :: l => by rw [cutProd, R.prod_assoc laws, cutProd_prod laws hcc l]

/-- **The product of the cuts at an element on which `z` acts by `μ`**: the product of the `μ - ν`. -/
theorem prod_cutProd (laws : R.Laws) {z c a : R.Reg → L.K} {μ : L.K} (hac : R.prod a c = a)
    (haz : R.prod a z = μ • a) :
    ∀ l, R.prod a (cutProd z c l) = (l.map fun ν => μ - ν).prod • a
  | [] => by rw [cutProd, hac, List.map_nil, List.prod_nil, one_smul]
  | ν :: l => by
    rw [cutProd, ← R.prod_assoc laws, R.prod_sub_right', haz, R.prod_smul_right, hac, ← sub_smul, R.prod_smul_left,
      prod_cutProd laws hac haz l, List.map_cons, List.prod_cons, smul_smul]

namespace WholeLifts

variable {W : R.WholeLifts laws}

/-- **A central element passing every letter is a scalar of the whole lifts.** -/
theorem scalar_of_letterCentral (hW : W.Laws) {z : R.Reg → L.K} (hz : R.LetterCentral laws z) : W.Scalar z :=
  ⟨hz.1, fun t => ocut_eq_rcut_of_letterCentral hz (W.proj t) (hW.obimod_proj t)⟩

variable (W) in
/-- **The scalars of the whole lifts passing the letters of a set** (Section 15): an algebra of central elements
passing the letters, stable under the slot moves of the group of the whole lifts. -/
def scalarLetterAlgebra (hW : W.Laws) (ls : Set (Fin R.letters)) : R.LetterAlgebra laws ls where
  mem z := R.LetterCentralOn laws ls z ∧ W.Scalar z
  slots := W.slotGroup
  letterCentral hz := hz.1
  prod_mem hz hz' := ⟨letterCentral_prod hz.1 hz'.1, W.scalar_prod hz.2 hz'.2⟩
  add_mem hz hz' := ⟨letterCentral_add hz.1 hz'.1, W.scalar_add hz.2 hz'.2⟩
  smul_mem c _ hz := ⟨letterCentral_smul c hz.1, W.scalar_smul c hz.2⟩
  unit_mem := ⟨letterCentral_unit, W.scalar_unit hW⟩
  star_mem hz := ⟨letterCentral_star hz.1, W.scalar_star hW hz.2⟩
  slot_mem {g} hg {z} hz := ⟨letterCentral_slot g hz.1, scalar_slot hW g hg z hz.2⟩

/-- Every member of the scalar letter algebra is a scalar. -/
theorem scalar_of_mem_scalarLetterAlgebra (hW : W.Laws) :
    ∀ z, (W.scalarLetterAlgebra hW ls).mem z → W.Scalar z := fun _ hz => hz.2

/-- The scalars passing every letter lie in the algebra of the scalars passing the letters of a set. -/
theorem mem_scalarLetterAlgebra (hW : W.Laws) :
    ∀ x, R.LetterCentral laws x → W.Scalar x → (W.scalarLetterAlgebra hW ls).mem x :=
  fun _ hx hxS => ⟨⟨hx.1, fun b _ => hx.2 b (Set.mem_univ b)⟩, hxS⟩

/-- **A closed neutral map is the cut of the identity by a scalar of the whole lifts**: it is the cut by a central
element `x`, and its crossing with a whole type `t` is the equality of the left and the right cut by `x` on `t`. -/
theorem scalar_of_neutral_nil (hW : W.Laws) {f : R.OMap [] []} (hf : W.NeutralMap (U := []) (U' := []) f) :
    ∃ x, W.Scalar x ∧ f = ocut R x (oid laws []) := by
  obtain ⟨x, hxc, hx⟩ := toReg_mem_centralMul laws f hf.1
  have hfx := closed_eq_ocut laws hf.1 hxc hx
  refine ⟨x, ⟨hxc, fun t => ?_⟩, hfx⟩
  have h := hf.2.2 t
  rw [hfx] at h
  have h1 : W.word t ++ W.wword [] = W.word t := by rw [W.wword_nil, List.append_nil]
  have hL : HEq (ocomp laws (W.crossT t []) (otensor laws (W.proj t) (ocut R x (oid laws []))))
      (ocomp laws (W.proj t) (rcut laws x (W.proj t))) := by
    refine heq_ocomp h1 h1 rfl (W.heq_crossT_nil t) ?_
    unfold rcut
    exact (heq_ocast _ _ _).symm
  have hR : HEq (ocomp laws (otensor laws (ocut R x (oid laws [])) (W.proj t)) (W.crossT t []))
      (ocomp laws (ocut R x (W.proj t)) (W.proj t)) := by
    refine heq_ocomp h1 rfl rfl (heq_of_eq ?_) (W.heq_crossT_nil t)
    rw [otensor_ocut_left laws hxc, oid_nil_otensor laws _ (hW.obimod_proj t).1]
  have e := eq_of_heq (hL.symm.trans ((heq_of_eq h).trans hR))
  rw [ocomp_rcut hxc _ _ (hW.obimod_proj t).1 (hW.obimod_proj t), ← ocut_ocomp, hW.proj_idem] at e
  exact e.symm

/-- The atoms below `g` lie below `z` when `g` lies below `z`. -/
def atomsBelowMap {g z : R.Reg → L.K} (hgz : R.prod g z = g) :
    {e : W.Atom // R.prod e.1 g = e.1} ↪ {e : W.Atom // R.prod e.1 z = e.1} where
  toFun a := ⟨a.1, by rw [← a.2, R.prod_assoc laws, hgz]⟩
  inj' a b h := by
    have h1 := congrArg Subtype.val h
    exact Subtype.ext h1

/-- **A self-adjoint idempotent scalar is the sum of the atoms below it.** -/
theorem exists_sum_atomsBelow {z : R.Reg → L.K} (hz : W.Scalar z) (hzs : R.star z = z) (hzz : R.prod z z = z) :
    ∃ S : Finset {e : W.Atom // R.prod e.1 z = e.1}, z = ∑ a ∈ S, a.1.1 := by
  classical
  obtain ⟨n, hn⟩ : ∃ n, lrank z = n := ⟨_, rfl⟩
  induction n using Nat.strong_induction_on generalizing z with
  | _ n ih =>
  by_cases h0 : z = 0
  · exact ⟨∅, by rw [Finset.sum_empty, h0]⟩
  by_cases hat : W.IsAtom z
  · exact ⟨{⟨⟨z, hat⟩, hzz⟩}, by rw [Finset.sum_singleton]⟩
  -- a proper nonzero self-adjoint idempotent scalar below `z`
  have hg : ∃ g, W.Scalar g ∧ R.star g = g ∧ R.prod g g = g ∧ R.prod z g = g ∧ g ≠ 0 ∧ g ≠ z := by
    by_contra hno
    exact hat ⟨hz, hzs, hzz, h0, fun g hgs hgst hgg hzg =>
      or_iff_not_imp_left.2 fun hg0 => by_contra fun hgz => hno ⟨g, hgs, hgst, hgg, hzg, hg0, hgz⟩⟩
  obtain ⟨g, hgS, hgs, hgg, hzg, hg0, hgz⟩ := hg
  have hgz' : R.prod g z = g := (R.prod_comm_of_central hgS.1 z).trans hzg
  -- the rest of `z` beside `g`
  set d := z - g with hd
  have hdS : W.Scalar d := by
    have h := W.scalar_add hz (W.scalar_smul (-1) hgS)
    rwa [neg_one_smul, ← sub_eq_add_neg] at h
  have hdz : R.prod d z = d := by rw [hd, R.prod_sub_left', hzz, hgz']
  have hdd : R.prod d d = d := by
    rw [hd, R.prod_sub_right', R.prod_sub_left', R.prod_sub_left', hzz, hzg, hgz', hgg, sub_self, sub_zero]
  have hds : R.star d = d := by
    rw [hd, sub_eq_add_neg, ← neg_one_smul L.K g, PhaseMember.star_add, PhaseMember.star_smul, map_neg, map_one, hzs,
      hgs]
  have hzC : R.IsCentralIdem z := ⟨hz.1, hzz⟩
  have hgn : lrank g < n := hn ▸ rank_lt laws hzC ⟨hgS.1, hgg⟩ hgz' hgz
  have hdne : d ≠ z := fun h => hg0 (by rw [hd] at h; exact sub_eq_self.1 h)
  have hdn : lrank d < n := hn ▸ rank_lt laws hzC ⟨hdS.1, hdd⟩ hdz hdne
  obtain ⟨S₁, hS₁⟩ := ih _ hgn hgS hgs hgg rfl
  obtain ⟨S₂, hS₂⟩ := ih _ hdn hdS hds hdd rfl
  have hgd : R.prod g d = 0 := by rw [hd, R.prod_sub_right', hgz', hgg, sub_self]
  have hdisj : Disjoint (S₁.map (atomsBelowMap hgz')) (S₂.map (atomsBelowMap hdz)) := by
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    obtain ⟨a, -, rfl⟩ := Finset.mem_map.1 hx₁
    obtain ⟨b, -, hb⟩ := Finset.mem_map.1 hx₂
    have hab : b.1 = a.1 := congrArg Subtype.val hb
    have h1 : R.prod a.1.1 d = a.1.1 := by rw [← hab]; exact b.2
    apply a.1.2.2.2.2.1
    rw [← h1, ← a.2, R.prod_assoc laws, hgd]
    ext i
    simp [RecordDatum.prod]
  refine ⟨S₁.map (atomsBelowMap hgz') ∪ S₂.map (atomsBelowMap hdz), ?_⟩
  rw [Finset.sum_union hdisj, Finset.sum_map, Finset.sum_map]
  change z = ∑ a ∈ S₁, a.1.1 + ∑ a ∈ S₂, a.1.1
  rw [← hS₁, ← hS₂, hd, add_sub_cancel]

/-- **The atoms below a self-adjoint idempotent scalar passing the letters of the pieces are closed under the paths of
the readers**: the letter of a piece carries the cut by `c` from its left to its right, so the atom reached through a
live reader from an atom below `c` lies below `c`. -/
theorem closedBelow_of_letterCentralOn {p : ℕ} {base : Fin p → Fin R.letters} {rd : R.PieceReaders base}
    (hrb : ∀ a, R.OBimod laws (rd a)) (hls : ∀ a, base a ∈ ls) {c : R.Reg → L.K}
    (hc : R.LetterCentralOn laws ls c) (hcS : W.Scalar c) (hcs : R.star c = c) (hcc : R.prod c c = c) :
    ∀ {Lw : List (Fin p)} {e k : W.Atom}, W.trm rd e Lw = some k → R.prod e.1 c = e.1 → R.prod k.1 c = k.1 := by
  have step : ∀ {a : Fin p} {e k : W.Atom}, W.reach rd a e = some k → R.prod e.1 c = e.1 → R.prod k.1 c = k.1 := by
    intro a e k hk he
    obtain ⟨hne, hek⟩ := W.reach_some hk
    have hkc : rcut laws k.1 (rd a) = rcut laws (R.prod k.1 c) (rd a) := by
      have e1 : ocut R e.1 (rd a) = ocut R (R.prod e.1 c) (rd a) := by rw [he]
      have hu : ∀ b ∈ [base a], b ∈ ls := fun b hb => List.mem_singleton.1 hb ▸ hls a
      rw [← hek, e1, ← ocut_ocut laws, ocut_eq_rcut_of_letterCentralOn hc hu (rd a) (hrb a), ← rcut_ocut laws e.2.1.1,
        hek, rcut_rcut k.2.1.1 hc.1]
    have hkS : W.Scalar (R.prod k.1 c) := W.scalar_prod k.2.1 hcS
    have hks : R.star (R.prod k.1 c) = R.prod k.1 c := by
      rw [star_prod laws, hcs, k.2.2.1, R.prod_comm_of_central hc.1]
    have hkk : R.prod (R.prod k.1 c) (R.prod k.1 c) = R.prod k.1 c := by
      rw [R.prod_assoc laws, ← R.prod_assoc laws c, R.prod_comm_of_central hc.1 k.1, R.prod_assoc laws k.1, hcc,
        ← R.prod_assoc laws, k.2.2.2.1]
    have hkk' : R.prod k.1 (R.prod k.1 c) = R.prod k.1 c := by rw [← R.prod_assoc laws, k.2.2.2.1]
    rcases k.2.2.2.2.2 _ hkS hks hkk hkk' with h0 | h1
    · have hz0 : rcut laws (0 : R.Reg → L.K) (rd a) = 0 := by
        have h := rcut_smul_left (laws := laws) (0 : L.K) (0 : R.Reg → L.K) (rd a)
        rwa [zero_smul, zero_smul] at h
      exact absurd (by rw [hek, hkc, h0, hz0]) hne
    · exact h1
  intro Lw
  induction Lw with
  | nil =>
    intro e k hk he
    rw [trm_nil, Option.some.injEq] at hk
    exact hk ▸ he
  | cons a Lw ih =>
    intro e k hk he
    rw [trm_cons, Option.bind_eq_some_iff] at hk
    obtain ⟨k₀, hk₀, hk⟩ := hk
    exact ih hk (step hk₀ he)

/-- The loop of a whole type read between the whole words of the pieces: `w^† s w`, `w = m^† u`. -/
theorem loop_eq_whole (t : W.T) :
    ocomp laws (oadj laws (ocomp laws (oadj laws (ocast R (wword_pair t t).symm (wword_single t).symm (W.mul t)))
      (ocast R rfl (wword_single t).symm (W.unit t))))
      (ocomp laws (ocast R (wword_pair t t).symm (wword_pair t t).symm (W.cross t t))
        (ocomp laws (oadj laws (ocast R (wword_pair t t).symm (wword_single t).symm (W.mul t)))
          (ocast R rfl (wword_single t).symm (W.unit t)))) = W.loop t := by
  have hw : HEq (ocomp laws (oadj laws (ocast R (wword_pair t t).symm (wword_single t).symm (W.mul t)))
      (ocast R rfl (wword_single t).symm (W.unit t))) (ocomp laws (oadj laws (W.mul t)) (W.unit t)) :=
    heq_ocomp rfl (wword_single t) (wword_pair t t) (heq_oadj (wword_pair t t) (wword_single t) (heq_ocast _ _ _))
      (heq_ocast _ _ _)
  exact eq_of_heq (heq_ocomp rfl (wword_pair t t) rfl (heq_oadj rfl (wword_pair t t) hw)
    (heq_ocomp rfl (wword_pair t t) (wword_pair t t) (heq_ocast _ _ _) hw))

/-- **The loop of a whole type is neutral.** -/
theorem neutralMap_loop (hW : W.Laws) (t : W.T) : W.NeutralMap (U := []) (U' := []) (W.loop t) := by
  have hw := neutralMap_ocomp hW (neutralMap_unit hW t) (neutralMap_oadj hW (neutralMap_mul hW t))
  have h := neutralMap_ocomp hW (neutralMap_ocomp hW hw (neutralMap_cross hW t t)) (neutralMap_oadj hW hw)
  rw [← loop_eq_whole]
  exact h

/-- **The loop of a whole type is passed by every letter**: it is composed of the product, the unit and the crossing
of the type and their adjoints, which are. -/
theorem letterPasses_loop (hW : W.Laws) (t : W.T) (b : Fin R.letters) :
    W.LetterPasses (V := []) (V' := []) b (W.loop t) := by
  have hm := neutralMap_mul hW t
  have hu := neutralMap_unit hW t
  have hmA := neutralMap_oadj hW hm
  have hw := neutralMap_ocomp hW hu hmA
  have hwA := neutralMap_oadj hW hw
  have hxw := neutralMap_ocomp hW hw (neutralMap_cross hW t t)
  have pmA := letterPasses_oadj hW b hm.1 (projWord_ocomp_of_neutral hW hm) (ocomp_projWord_of_neutral hW hm)
    (letterPasses_mul hW b t)
  have pw := letterPasses_ocomp b hu.1 hmA.1 (letterPasses_unit hW b t) pmA
  have pwA := letterPasses_oadj hW b hw.1 (projWord_ocomp_of_neutral hW hw) (ocomp_projWord_of_neutral hW hw) pw
  have pxw := letterPasses_ocomp b hw.1 (neutralMap_cross hW t t).1 pw (letterPasses_cross hW b t t)
  have h := letterPasses_ocomp b hxw.1 hwA.1 pxw pwA
  rw [← loop_eq_whole]
  exact h

/-- **The loop of a whole type commutes with every letter** (Lemmas 15.17 and 15.24: a closed natural diagram). -/
theorem loop_letter (hW : W.Laws) (t : W.T) (b : Fin R.letters) :
    otensor laws (W.loop t) (oid laws [b]) = otensor laws (oid laws [b]) (W.loop t) := by
  have h' : ocomp laws (oid laws [b]) (otensor laws (W.loop t) (oid laws [b])) =
      ocomp laws (otensor laws (oid laws [b]) (W.loop t)) (oid laws [b]) := by
    have h := letterPasses_loop hW t b
    have hp : W.passWord b [] = oid laws [b] := eq_of_heq (W.heq_passWord_nil b)
    unfold LetterPasses at h
    rw [hp] at h
    exact h
  have e1 : ocomp laws (oid laws [b]) (otensor laws (W.loop t) (oid laws [b])) =
      otensor laws (W.loop t) (oid laws [b]) :=
    ocomp_oid_left laws _ (leftLinear_otensor laws _ _)
  have e2 : ocomp laws (otensor laws (oid laws [b]) (W.loop t)) (oid laws [b]) =
      otensor laws (oid laws [b]) (W.loop t) :=
    ocomp_oid_right laws _
  rw [e1, e2] at h'
  exact h'

/-- **The loop of a whole type is the cut of the identity by a central element passing every letter.** -/
theorem letterCentral_loop (hW : W.Laws) (t : W.T) :
    ∃ x, R.LetterCentral laws x ∧ W.loop t = ocut R x (oid laws []) := by
  have hl : R.OBimod laws (W.loop t) := (neutralMap_loop hW t).1
  obtain ⟨x, hxc, hx⟩ := toReg_mem_centralMul laws (W.loop t) hl
  have hfx := closed_eq_ocut laws hl hxc hx
  refine ⟨x, ⟨hxc, fun b _ => ?_⟩, hfx⟩
  have h := loop_letter hW t b
  rw [hfx, otensor_ocut_left laws hxc, otensor_oid_oid] at h
  unfold rcut
  exact h

/-- **An element of an algebra of scalars passing the letters of a set acts on an atom of the algebra by one scalar**
(Section 15), when the field splits the scalar algebra: it acts by a scalar at each atom of the whole lifts below the
atom `c`, and a Lagrange product of the cuts by `z` separates two different scalars by an idempotent of the algebra
strictly between `0` and `c`. -/
theorem prod_eq_smul_of_letterAtomOn (hsplit : W.Split) {P : R.LetterAlgebra laws ls}
    (hPS : ∀ z, P.mem z → W.Scalar z) {c : R.Reg → L.K} (hc : P.IsAtom c) {z : R.Reg → L.K} (hz : P.mem z) :
    ∃ μ : L.K, R.prod z c = μ • c := by
  classical
  obtain ⟨hcC, hcs, hcc, hc0, hmin⟩ := hc
  have hcZ : R.IsCentral c := (P.letterCentral hcC).1
  obtain ⟨S, hS⟩ := exists_sum_atomsBelow (hPS c hcC) hcs hcc
  choose lam hlam using fun a : {e : W.Atom // R.prod e.1 c = e.1} => hsplit z (hPS z hz) a.1
  obtain ⟨a₀, ha₀⟩ : S.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    rintro rfl
    exact hc0 (by rw [hS, Finset.sum_empty])
  -- an element below `c` is determined by its products with the atoms below `c`
  have hdet : ∀ y y', R.prod y c = y → R.prod y' c = y' → (∀ a ∈ S, R.prod a.1.1 y = R.prod a.1.1 y') → y = y' := by
    intro y y' hy hy' h
    rw [← hy, ← hy', hS, R.prod_sum_right, R.prod_sum_right]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [← R.prod_comm_of_central a.1.2.1.1 y, ← R.prod_comm_of_central a.1.2.1.1 y', h a ha]
  set μ := lam a₀ with hμ
  have hall : ∀ a ∈ S, lam a = μ := by
    by_contra hne
    simp only [not_forall] at hne
    obtain ⟨a₁, ha₁, hne₁⟩ := hne
    set l := ((S.image lam).erase μ).toList with hl
    set κ := (l.map fun ν => μ - ν).prod with hκ
    have hκ0 : κ ≠ 0 := by
      refine List.prod_ne_zero fun h0 => ?_
      obtain ⟨ν, hν, hν0⟩ := List.mem_map.1 h0
      rw [hl, Finset.mem_toList, Finset.mem_erase] at hν
      exact hν.1 (sub_eq_zero.1 hν0).symm
    set q := cutProd z c l with hq
    have hqa : ∀ a ∈ S, R.prod a.1.1 q = (if lam a = μ then κ else 0) • a.1.1 := by
      intro a ha
      rw [hq, prod_cutProd laws a.2 (hlam a) l]
      split_ifs with h
      · rw [h]
      · have hmem : lam a ∈ l := by
          rw [hl, Finset.mem_toList, Finset.mem_erase]
          exact ⟨h, Finset.mem_image_of_mem lam ha⟩
        rw [List.prod_eq_zero (List.mem_map.2 ⟨lam a, hmem, sub_self _⟩)]
    set p := κ⁻¹ • q with hp
    have hpC : P.mem p := P.smul_mem _ (letterCentral_cutProd hz hcC l)
    have hpc : R.prod p c = p := by rw [hp, R.prod_smul_left, hq, cutProd_prod laws hcc l]
    have hpa : ∀ a ∈ S, R.prod a.1.1 p = (if lam a = μ then (1 : L.K) else 0) • a.1.1 := by
      intro a ha
      rw [hp, R.prod_smul_right, hqa a ha, smul_smul]
      split_ifs
      · rw [inv_mul_cancel₀ hκ0]
      · rw [mul_zero]
    have hpp : R.prod p p = p := by
      refine hdet _ _ (by rw [R.prod_assoc laws, hpc]) hpc fun a ha => ?_
      rw [← R.prod_assoc laws, hpa a ha, R.prod_smul_left, hpa a ha, smul_smul]
      split_ifs <;> simp
    have hps : R.star p = p := by
      have hsc : R.prod (R.star p) c = R.star p := by
        rw [← hcs, ← star_prod laws, R.prod_comm_of_central hcZ, hpc]
      refine hdet _ _ hsc hpc fun a ha => ?_
      rw [← a.1.2.2.1, ← star_prod laws, a.1.2.2.1, ← R.prod_comm_of_central a.1.2.1.1, hpa a ha,
        PhaseMember.star_smul, a.1.2.2.1]
      split_ifs <;> simp
    have hcp : R.prod c p = p := by rw [R.prod_comm_of_central hcZ, hpc]
    rcases hmin p hpC hps hpp hcp with h0 | h1
    · have h := hpa a₀ ha₀
      rw [h0, R.prod_zero_right'] at h
      exact a₀.1.2.2.2.2.1 (by simpa [hμ] using h.symm)
    · have h := hpa a₁ ha₁
      rw [h1, a₁.2] at h
      exact a₁.1.2.2.2.2.1 (by simpa [hne₁] using h)
  refine ⟨μ, hdet _ _ (by rw [R.prod_assoc laws, hcc]) (by rw [R.prod_smul_left, hcc]) fun a ha => ?_⟩
  rw [← R.prod_assoc laws, hlam a, R.prod_smul_left, a.2, R.prod_smul_right, a.2, hall a ha]

/-- **The loop of a whole type has one scalar at all the atoms below an atom of an algebra of scalars passing the
letters of a set** (Section 15), when the field splits the scalar algebra and the algebra contains the scalars
passing every letter: the loop is the cut by a central element passing every letter. -/
theorem loop_smul_belowOn (hW : W.Laws) (hsplit : W.Split) {P : R.LetterAlgebra laws ls}
    (hPS : ∀ z, P.mem z → W.Scalar z) (hPloop : ∀ x, R.LetterCentral laws x → W.Scalar x → P.mem x)
    {c : R.Reg → L.K} (hc : P.IsAtom c) (t : W.T) :
    ∃ μ : L.K, ∀ e : {e : W.Atom // R.prod e.1 c = e.1}, ocut R e.1.1 (W.loop t) = μ • ocut R e.1.1 (oid laws []) := by
  obtain ⟨x, hx, hloop⟩ := letterCentral_loop hW t
  obtain ⟨μ, hμ⟩ := prod_eq_smul_of_letterAtomOn hsplit hPS hc (hPloop x hx (scalar_of_letterCentral hW hx))
  refine ⟨μ, fun e => ?_⟩
  have h : R.prod e.1.1 x = μ • e.1.1 := by
    conv_lhs => rw [← e.2]
    rw [R.prod_assoc laws, ← R.prod_comm_of_central hx.1 c, hμ, R.prod_smul_right, e.2]
  rw [hloop, ocut_ocut laws, h, ocut_smul_left]

end WholeLifts

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
