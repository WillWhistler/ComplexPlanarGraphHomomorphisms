module

public import SymPlGH.Paper.Section15CutsTestStrand
public import SymPlGH.Evaluation.Odd.Record.Even.EvenReadCupSplit
public import SymPlGH.Evaluation.Odd.Record.Consistency
public import SymPlGH.Evaluation.Odd.Record.TermNodeResolve
public import SymPlGH.Evaluation.Odd.Record.Cap.CapPrefixRecord
public import SymPlGH.Evaluation.Odd.Record.Cap.CapLocalNatural
public import SymPlGH.Evaluation.Odd.Record.Cap.CapKernelCaps
public import SymPlGH.Evaluation.Odd.Record.LegsX.CapReplaceRecord
public import SymPlGH.Evaluation.Odd.Record.MateMate
public import SymPlGH.Evaluation.Odd.Record.CapsUse
public import SymPlGH.Evaluation.Odd.Record.Entry
public import SymPlGH.Evaluation.Odd.Record.PhaseInterface
public import SymPlGH.Evaluation.Odd.Record.BendingDensityRead
public import SymPlGH.Evaluation.Odd.Record.PhysicalFaithful
public import SymPlGH.Evaluation.Odd.Record.Opened.OpenedCalculus
public import SymPlGH.Even.Direct.TransportSelCoupon
public import SymPlGH.Even.Direct.Compile.CompileCupNatural
public import SymPlGH.Evaluation.Odd.Record.StrandCableNatural
public import SymPlGH.Paper.Section15CutsTestCalculus

/-!
# Section 15.12, clauses (T0) and (T0d): the tests pass the terms of the record

A test strand (`TestStrand`) passes a map `g` when `π_v (P ⊗ g) = (g ⊗ P) π_u`. The maps passed are closed under
composition, tensor product and adjoint (Section15CutsTestStrand). Here the closure is carried through the terms of the
record expressions (Theorem 15.20, Lemma 13.27): the term of an expression vanishes off the consistent labels and is
the opened composite and tensor product of the terms of its arms on them, so a test that passes the terms of its
leaves passes the term.

* `nat_termOf`: **a test passing the coupons used by an expression and the reader slots passes its term at every
  labelling**;
* `termOf_datumCup_heq`: the term of a cup coupon at a consistent label is the cup of its letter;
* `nat_tree`: **a test passing the cups of the letters, the state coupons of the datum and the reader slots passes
  the term of the tree state of every shaped input**;
* `nat_ocap`: a test passing the cups passes the caps (the pivotal bends, `cap_(b) = cup_(b^v)^*`);
* `nat_caps`: **a test passing the cups passes the term of a cap system of letter caps** (clause (T0d), the
  passage of arcs);
* `pieceReader_eq_bend`, `nat_pieceReader`: the reader of a piece is the bend of its cup `(Θ ⊗ 1) cup` by the cap
  (the snake), so **a test passing the cups, the charts and the units of the whole lifts passes the readers of the
  pieces** (Lemma 15.17: `P_a η_a = (Θ_a ⊗ 1) cup`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section15Steps

open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Record.RecordDatum
  SymPlGH.Evaluation.Odd.Record.RecordDatum.WholeLifts
open SymPlGH.Record.Direct (datumCup datumCup_input datumCup_output naturalCoupon_datumCup unitOf_coupon_natural)
open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

/-! ### The coupons used by an expression -/

variable (R) in
/-- **The coupons of an expression satisfy `P` and its readers lie on letters of `A`.** -/
def CouponsIn (P : Fin R.signature.coupons → Prop) (A : Fin R.letters → Prop) :
    ∀ {u v : List (Fin R.letters)}, Expr R.signature u v → Prop
  | _, _, .coupon k => P k
  | _, _, .id _ => True
  | _, _, .read a => A a
  | _, _, .comp f g => CouponsIn P A f ∧ CouponsIn P A g
  | _, _, .tensor f g => CouponsIn P A f ∧ CouponsIn P A g

theorem couponsIn_cast_in (P : Fin R.signature.coupons → Prop) (A : Fin R.letters → Prop) (k : Fin R.signature.coupons)
    {u : List (Fin R.letters)} (h : R.signature.input k = u) (hk : P k) :
    CouponsIn R P A (h ▸ Expr.coupon k : Expr R.signature u (R.signature.output k)) := by
  subst h
  exact hk

theorem couponsIn_cast_out (P : Fin R.signature.coupons → Prop) (A : Fin R.letters → Prop) (k : Fin R.signature.coupons)
    {v : List (Fin R.letters)} (h : R.signature.output k = v) (hk : P k) :
    CouponsIn R P A (h ▸ Expr.coupon k : Expr R.signature (R.signature.input k) v) := by
  subst h
  exact hk

/-- **The coupons of a tree state without grows are states.** -/
theorem couponsIn_flatTree {w : List (Fin R.letters)} {s : Expr R.signature [] w} (hs : Bend.IsFlatTreeState s) :
    CouponsIn R (fun k => R.signature.input k = []) (fun _ => True) s := by
  induction hs with
  | state k h => exact couponsIn_cast_in _ _ k h h
  | insert s k h _ ih => exact ⟨ih, ⟨⟨trivial, couponsIn_cast_in _ _ k h h⟩, trivial⟩⟩
  | read s _ ih => exact ⟨ih, ⟨⟨trivial, trivial⟩, trivial⟩⟩
  | juxtapose s s' _ _ ih ih' => exact ⟨ih, ih'⟩

/-- **The coupons of a cap system of coupons of `P` satisfy `P`.** -/
theorem couponsIn_capsUse {P : Fin R.signature.coupons → Prop} {w : List (Fin R.letters)}
    {c : Expr R.signature w []} (hc : R.CapsUse P c) : CouponsIn R P (fun _ => False) c := by
  induction hc with
  | done => trivial
  | cap k hk rest hPk _ ih => exact ⟨⟨⟨trivial, couponsIn_cast_out _ _ k hk hPk⟩, trivial⟩, ih⟩

/-! ### The terms passed by a test -/

namespace TestStrand

variable {T : LiftTests R laws} {Q : TestStrand T} (i : T.ι)

/-- **A test passes the zero map.** -/
theorem nat_zero_term {u v : List (Fin R.letters)} : Q.Nat i (0 : R.OMap u v) := by
  unfold TestStrand.Nat
  rw [otensor_zero_right, ocomp_zero_right, otensor_zero_left, ocomp_zero_left]

theorem obimod_of_heq {u v u' v' : List (Fin R.letters)} (hu : u = u') (hv : v = v') {g : R.OMap u v}
    {g' : R.OMap u' v'} (h : HEq g g') (hg : R.OBimod laws g) : R.OBimod laws g' := by
  subst hu hv
  cases eq_of_heq h
  exact hg

/-- **A test passing the coupons used by an expression and every reader slot passes the term of the expression at
every labelling**: off the consistent labels the term vanishes, and on them it is the opened composite and tensor
product of the terms of its arms (Lemma 13.27). -/
theorem nat_termOf (P : Fin R.signature.coupons → Prop) (A : Fin R.letters → Prop)
    (hco : ∀ k, P k → ∀ g : R.Perms, R.ConsistentNode laws (Expr.coupon k) g →
      R.OBimod laws (R.termOf laws (Expr.coupon k) g) ∧ Q.Nat i (R.termOf laws (Expr.coupon k) g))
    (hrd : ∀ a, A a → ∀ j : Fin (R.readerCount a), Q.Nat i (oreader laws a j)) :
    ∀ {u v : List (Fin R.letters)} (e : Expr R.signature u v) (ℓ : Expr.Labels R.Perms R.readerCount e),
      CouponsIn R P A e → R.OBimod laws (R.termOf laws e ℓ) ∧ Q.Nat i (R.termOf laws e ℓ)
  | _, _, .coupon k, g, h => by
    by_cases hc : R.ConsistentNode laws (Expr.coupon k) g
    · exact hco k h g hc
    · rw [R.term_eq_zero_of_not_consistentNode laws _ g hc]
      exact ⟨obimod_zero, nat_zero_term i⟩
  | _, _, .id w, g, _ => by
    by_cases hc : R.ConsistentNode laws (Expr.id w) g
    · rw [termOf_id_of laws w g hc]
      exact ⟨obimod_oid laws w, nat_oid i w⟩
    · rw [R.term_eq_zero_of_not_consistentNode laws _ g hc]
      exact ⟨obimod_zero, nat_zero_term i⟩
  | _, _, .read a, ℓ, h => by
    rw [termOf_read_eq laws a ℓ]
    split_ifs
    · exact ⟨obimod_oreader laws a ℓ.2, hrd a h ℓ.2⟩
    · exact ⟨obimod_zero, nat_zero_term i⟩
  | _, _, .comp f g, ℓ, h => by
    by_cases hc : R.ConsistentNode laws (Expr.comp f g) ℓ
    · rw [termOf_comp_of laws f g ℓ hc]
      obtain ⟨hf, pf⟩ := nat_termOf P A hco hrd f ℓ.2.1 h.1
      obtain ⟨hg, pg⟩ := nat_termOf P A hco hrd g ℓ.2.2 h.2
      exact ⟨obimod_ocomp hg hf, nat_ocomp i hg hf pg pf⟩
    · rw [R.term_eq_zero_of_not_consistentNode laws _ ℓ hc]
      exact ⟨obimod_zero, nat_zero_term i⟩
  | _, _, .tensor f g, ℓ, h => by
    by_cases hc : R.ConsistentNode laws (Expr.tensor f g) ℓ
    · rw [termOf_tensor_of laws f g ℓ hc]
      obtain ⟨hf, pf⟩ := nat_termOf P A hco hrd f ℓ.2.1 h.1
      obtain ⟨hg, pg⟩ := nat_termOf P A hco hrd g ℓ.2.2 h.2
      exact ⟨obimod_otensor hf hg, nat_otensor i hf hg pf pg⟩
    · rw [R.term_eq_zero_of_not_consistentNode laws _ ℓ hc]
      exact ⟨obimod_zero, nat_zero_term i⟩

end TestStrand

/-! ### The cups and the tree states -/

/-- **The term of a cup coupon at a consistent label is the cup of its letter** (Lemma 13.19). -/
theorem termOf_datumCup_heq (b : Fin R.letters) (g : R.Perms)
    (hc : R.ConsistentNode laws (Expr.coupon (datumCup R b)) g) :
    HEq (R.termOf laws (Expr.coupon (datumCup R b)) g) (ocup laws b) := by
  have hT : R.termOf laws (Expr.coupon (datumCup R b)) g =
      leftExtend (R.regAlgebra laws) (R.unitOf laws (Expr.coupon (datumCup R b)) g) :=
    R.eq_leftExtend_atUnit laws (R.term_leftLinear laws _ _)
  rw [hT, unitOf_coupon_natural laws _ (naturalCoupon_datumCup laws b) g hc, ocup, ocomplete,
    completion_eq_leftExtend]
  exact heq_leftExtend_conjugate (datumCup_input R b) (datumCup_output R b) (heq_signatureMat_datumCup b)

/-- A coupon with empty input is a state coupon of the datum or the cup coupon of a letter. -/
theorem coupon_state_cases (k : Fin R.signature.coupons) (hk : R.signature.input k = []) :
    k.val < R.coupons ∨ ∃ b, k = datumCup R b := by
  by_cases h : k.val < R.coupons
  · exact Or.inl h
  · right
    by_cases h' : k.val < R.coupons + R.letters
    · refine ⟨⟨k.val - R.coupons, by omega⟩, ?_⟩
      apply Fin.ext
      show k.val = R.coupons + (k.val - R.coupons)
      omega
    · exfalso
      have hk' := hk
      simp only [RecordDatum.signature, h, h', ↓reduceDIte] at hk'
      exact List.cons_ne_nil _ _ hk'

namespace TestStrand

variable {T : LiftTests R laws} {Q : TestStrand T} (i : T.ι)

/-- **A test passing the cups of the letters, the state coupons of the datum and the reader slots passes the term of
every tree state without grows** (Theorem 15.20), at every labelling. -/
theorem nat_flatTree (hcup : ∀ c, Q.Nat i (ocup laws c))
    (hst : ∀ k : Fin R.signature.coupons, k.val < R.coupons → R.signature.input k = [] →
      ∀ g : R.Perms, R.ConsistentNode laws (Expr.coupon k) g →
        R.OBimod laws (R.termOf laws (Expr.coupon k) g) ∧ Q.Nat i (R.termOf laws (Expr.coupon k) g))
    (hrd : ∀ a (j : Fin (R.readerCount a)), Q.Nat i (oreader laws a j))
    {w : List (Fin R.letters)} {s : Expr R.signature [] w} (hs : Bend.IsFlatTreeState s)
    (ℓ : Expr.Labels R.Perms R.readerCount s) :
    R.OBimod laws (R.termOf laws s ℓ) ∧ Q.Nat i (R.termOf laws s ℓ) := by
  refine nat_termOf i (fun k => R.signature.input k = []) (fun _ => True) (fun k hk g hc => ?_)
    (fun a _ j => hrd a j) s ℓ (couponsIn_flatTree hs)
  rcases coupon_state_cases k hk with hlt | ⟨b, rfl⟩
  · exact hst k hlt hk g hc
  · have e := termOf_datumCup_heq (laws := laws) b g hc
    exact ⟨obimod_of_heq (datumCup_input R b).symm (datumCup_output R b).symm e.symm (obimod_ocup laws b),
      nat_of_heq i (datumCup_input R b).symm (datumCup_output R b).symm e.symm (hcup b)⟩

/-- **The tree state of a shaped input is passed** by a test passing the cups of the letters, the state coupons of
the datum and the reader slots. -/
theorem nat_tree (hcup : ∀ c, Q.Nat i (ocup laws c))
    (hst : ∀ k : Fin R.signature.coupons, k.val < R.coupons → R.signature.input k = [] →
      ∀ g : R.Perms, R.ConsistentNode laws (Expr.coupon k) g →
        R.OBimod laws (R.termOf laws (Expr.coupon k) g) ∧ Q.Nat i (R.termOf laws (Expr.coupon k) g))
    (hrd : ∀ a (j : Fin (R.readerCount a)), Q.Nat i (oreader laws a j)) (x : ShapedInput R) :
    Q.Nat i (SymPlGH.Evaluation.Odd.Record.termOf R laws x.tree x.treeLabels) :=
  (nat_flatTree i hcup hst hrd x.isTree x.treeLabels).2

/-! ### The caps -/

/-- **A test passing the cups passes the caps** (the pivotal bends: `cap_b = cup_(b^v)^*`). -/
theorem nat_ocap (hp : R.PivotalBends') (hcup : ∀ c, Q.Nat i (ocup laws c)) (b : Fin R.letters) :
    Q.Nat i (ocap laws b) := by
  have hcap := obimod_ocap laws b
  have h1 : Q.Nat i (oadj laws (ocap laws b)) :=
    nat_of_heq i rfl (by rw [hp.1 b]) (heq_ocup_dual laws hp b) (hcup (R.dual b))
  have h2 := nat_oadj i (obimod_oadj laws hcap) h1
  rwa [oadj_oadj laws _ hcap.1] at h2

/-- **A test passing the cups passes the term of a cap system of letter caps** at every labelling (clause (T0d)). -/
theorem nat_capSystem (hp : R.PivotalBends') (hcup : ∀ c, Q.Nat i (ocup laws c)) {w : List (Fin R.letters)}
    {c : Expr R.signature w []} (hc : R.CapsUse R.IsLetterCap c) (ℓ : Expr.Labels R.Perms R.readerCount c) :
    R.OBimod laws (R.termOf laws c ℓ) ∧ Q.Nat i (R.termOf laws c ℓ) := by
  refine nat_termOf i R.IsLetterCap (fun _ => False) (fun k hk g hg => ?_) (fun _ h _ => h.elim) c ℓ
    (couponsIn_capsUse hc)
  · have hnat := naturalCoupon_of_isLetterCap laws k hk
    have g1 : g = 1 := hg hnat
    have e := termOf_letterCap_heq (laws := laws) k hk (v := R.signature.output k) rfl
      (topLabel_eq_one_of_natural R laws k hnat _ rfl) g g1
    have h1 := not_lt_coupons_of_isLetterCap hk
    have h2 := not_lt_cups_of_isLetterCap hk
    exact ⟨obimod_of_heq (signature_cap_input k h1 h2).symm (signature_cap_output k h1 h2).symm e.symm
        (obimod_ocap laws _),
      nat_of_heq i (signature_cap_input k h1 h2).symm (signature_cap_output k h1 h2).symm e.symm
        (nat_ocap i hp hcup _)⟩

/-- **The cap system of a shaped input of letter caps is passed** by a test passing the cups. -/
theorem nat_caps (hp : R.PivotalBends') (hcup : ∀ c, Q.Nat i (ocup laws c)) (x : ShapedInput R)
    (hx : R.CapsUse R.IsLetterCap x.caps) : Q.Nat i (SymPlGH.Evaluation.Odd.Record.termOf R laws x.caps x.capLabels) :=
  (nat_capSystem i hp hcup hx x.capLabels).2

end TestStrand

/-! ### The readers of the pieces -/

section Pieces

variable {p : ℕ} {base : Fin p → Fin R.letters} {rd : R.PieceReaders base}

/-- **The reader of a piece is the bend of its cup by the cap** (the snake):
`Θ_a = (1 ⊗ cap) ((Θ_a ⊗ 1) cup ⊗ 1)`. -/
theorem pieceReader_eq_bend (snake : R.Snake) (a : Fin p) (hrb : R.OBimod laws (rd a)) :
    rd a = ocomp laws (v := [base a, R.dual (base a), base a])
      (otensor laws (u := [base a]) (v := [base a]) (u' := [R.dual (base a), base a]) (v' := [])
        (oid laws [base a]) (ocap laws (base a)))
      (otensor laws (u := []) (v := [base a, R.dual (base a)]) (u' := [base a]) (v' := [base a])
        (pieceCup laws rd a) (oid laws [base a])) := by
  have hcap := obimod_ocap laws (base a)
  have hcup := obimod_ocup laws (base a)
  have eT : otensor laws (otensor laws (rd a) (oid laws [R.dual (base a)])) (oid laws [base a]) =
      otensor laws (u := [base a]) (v := [base a]) (u' := [R.dual (base a), base a])
        (v' := [R.dual (base a), base a]) (rd a) (oid laws [R.dual (base a), base a]) := by
    apply eq_of_heq
    refine (RecordDatum.heq_otensor_assoc (laws := laws) _ _ _).trans ?_
    rw [otensor_oid_oid]
    rfl
  have eA : otensor laws (u := []) (v := [base a, R.dual (base a)]) (u' := [base a]) (v' := [base a])
        (pieceCup laws rd a) (oid laws [base a]) =
      ocomp laws (v := [base a, R.dual (base a), base a])
        (otensor laws (u := [base a]) (v := [base a]) (u' := [R.dual (base a), base a])
          (v' := [R.dual (base a), base a]) (rd a) (oid laws [R.dual (base a), base a]))
        (otensor laws (u := []) (v := [base a, R.dual (base a)]) (u' := [base a]) (v' := [base a])
          (ocup laws (base a)) (oid laws [base a])) := by
    rw [← eT, otensor_ocomp_obimod laws _ _ _ _ hcup (obimod_oid laws _), ocomp_oid_right]
    rfl
  have hΘ : otensor laws (rd a) (oid laws []) = rd a :=
    eq_of_heq ((heq_of_eq (otensor_oid_nil laws (rd a) hrb.1)).trans (heq_ocast _ _ _))
  have eB : ocomp laws (otensor laws (u := [base a]) (v := [base a]) (u' := [R.dual (base a), base a]) (v' := [])
        (oid laws [base a]) (ocap laws (base a)))
        (otensor laws (u := [base a]) (v := [base a]) (u' := [R.dual (base a), base a])
          (v' := [R.dual (base a), base a]) (rd a) (oid laws [R.dual (base a), base a])) =
      ocomp laws (rd a) (otensor laws (u := [base a]) (v := [base a]) (u' := [R.dual (base a), base a]) (v' := [])
        (oid laws [base a]) (ocap laws (base a))) := by
    rw [otensor_ocomp_obimod laws _ _ _ _ hrb hcap, ocomp_oid_left laws _ hrb.1, ocomp_oid_right]
    conv_rhs => rw [← hΘ]
    rw [otensor_ocomp_obimod laws _ _ _ _ (obimod_oid laws _) (obimod_oid laws _), ocomp_oid_right,
      ocomp_oid_left laws _ hcap.1]
  calc rd a = ocomp laws (rd a) (oid laws [base a]) := (ocomp_oid_right laws _).symm
    _ = ocomp laws (rd a) (ocomp laws (v := [base a, R.dual (base a), base a])
          (otensor laws (u := [base a]) (v := [base a]) (u' := [R.dual (base a), base a]) (v' := [])
            (oid laws [base a]) (ocap laws (base a)))
          (otensor laws (u := []) (v := [base a, R.dual (base a)]) (u' := [base a]) (v' := [base a])
            (ocup laws (base a)) (oid laws [base a]))) := by rw [snake_opened laws snake (base a)]
    _ = _ := by rw [ocomp_assoc, ← eB, ← ocomp_assoc, ← eA]

namespace TestStrand

variable {T : LiftTests R laws} {Q : TestStrand T} (i : T.ι)

/-- **A test passing the charts and the units of the whole lifts passes the cups of the pieces**
(`P_a η_a = (Θ_a ⊗ 1) cup`). -/
theorem nat_pieceCup {W : R.WholeLifts laws} (hW : W.Laws) {Ch : W.LocalCharts rd} (hC : Ch.Laws) (a : Fin p)
    (hch : Q.Nat i (Ch.chart a)) (hunit : Q.Nat i (W.unit (Ch.ty a))) : Q.Nat i (pieceCup laws rd a) := by
  rw [← hC.chart_unit a]
  exact nat_ocomp i (hC.obimod_chart a) (hW.obimod_unit _) hch hunit

/-- **A test passing the cups of the pieces and the caps passes the readers of the pieces.** -/
theorem nat_pieceReader_of_pieceCup (snake : R.Snake) (a : Fin p) (hrb : R.OBimod laws (rd a))
    (hpc : Q.Nat i (pieceCup laws rd a)) (hcap : Q.Nat i (ocap laws (base a))) : Q.Nat i (rd a) := by
  have hpb : R.OBimod laws (pieceCup laws rd a) :=
    obimod_ocomp (obimod_otensor hrb (obimod_oid laws _)) (obimod_ocup laws _)
  rw [pieceReader_eq_bend snake a hrb]
  exact nat_ocomp i (obimod_otensor (obimod_oid laws _) (obimod_ocap laws _)) (obimod_otensor hpb (obimod_oid laws _))
    (nat_otensor i (obimod_oid laws _) (obimod_ocap laws _) (nat_oid i _) hcap)
    (nat_otensor i hpb (obimod_oid laws _) hpc (nat_oid i _))

/-- **A test passing the cups, the charts and the units of the whole lifts passes the readers of the pieces**
(Lemma 15.17, with the pivotal bends and the snake). -/
theorem nat_pieceReader (hp : R.PivotalBends') (snake : R.Snake) {W : R.WholeLifts laws} (hW : W.Laws)
    {Ch : W.LocalCharts rd} (hC : Ch.Laws) (hrb : ∀ a, R.OBimod laws (rd a))
    (hcup : ∀ c, Q.Nat i (ocup laws c)) (hch : ∀ a, Q.Nat i (Ch.chart a)) (hunit : ∀ t, Q.Nat i (W.unit t))
    (a : Fin p) : Q.Nat i (rd a) :=
  nat_pieceReader_of_pieceCup i snake a (hrb a) (nat_pieceCup i hW hC a (hch a) (hunit _)) (nat_ocap i hp hcup _)

end TestStrand

end Pieces

/-! ### The densities -/

namespace TestStrand

variable {T : LiftTests R laws} {Q : TestStrand T} (i : T.ι)

variable (Q) in
/-- **The projection rule of a test for a class of maps** (Lemma 15.16 for the test lifts): the test passes every
bimodule map of the class with an idempotent nonzero multiple. -/
def ProjRule (Act : ∀ {u : List (Fin R.letters)}, R.OMap u u → Prop) : Prop :=
  ∀ (i : T.ι) {u : List (Fin R.letters)} (J : R.OMap u u), Act J → R.OBimod laws J → ∀ c : L.K, c ≠ 0 →
    ocomp laws (c⁻¹ • J) (c⁻¹ • J) = c⁻¹ • J → Q.Nat i J

/-- **A test with the projection rule for a class passes every bimodule map of the class whose square is a multiple
of it, vanishing with the multiplier** (the densities of the record: `J² = μ J`, `J = 0` when `μ = 0`). -/
theorem nat_of_sq_eq_smul {Act : ∀ {u : List (Fin R.letters)}, R.OMap u u → Prop} (hPR : Q.ProjRule Act)
    {u : List (Fin R.letters)} {J : R.OMap u u} (hA : Act J) (hJ : R.OBimod laws J) {μ : L.K}
    (hsq : ocomp laws J J = μ • J) (h0 : μ = 0 → J = 0) : Q.Nat i J := by
  by_cases hμ : μ = 0
  · rw [h0 hμ]
    exact nat_zero_term i
  · refine hPR i J hA hJ μ hμ ?_
    rw [ocomp_smul_left, ocomp_smul_right, hsq, smul_smul, smul_smul, mul_assoc, inv_mul_cancel₀ hμ, mul_one]

/-- **A test passing the readers of the pieces passes the projection onto the pieces of every word.** -/
theorem nat_readerWord {p : ℕ} {base : Fin p → Fin R.letters} {rd : R.PieceReaders base}
    (hrb : ∀ a, R.OBimod laws (rd a)) (hrd : ∀ a, Q.Nat i (rd a)) :
    ∀ U : List (Fin p), R.OBimod laws (readerWord laws rd U) ∧ Q.Nat i (readerWord laws rd U)
  | [] => ⟨obimod_oid laws [], nat_oid i []⟩
  | a :: U => ⟨obimod_otensor (hrb a) (nat_readerWord hrb hrd U).1,
      nat_otensor i (hrb a) (nat_readerWord hrb hrd U).1 (hrd a) (nat_readerWord hrb hrd U).2⟩

/-- **A test passing a density, the readers of the pieces and acting alike on both sides of a central element
passes the compressed density cut by it**, `P_U (z J) P_U` with `P_U` the projection onto the pieces cut by `z`. -/
theorem nat_compressedDensity {p : ℕ} {base : Fin p → Fin R.letters} {rd : R.PieceReaders base}
    (hrb : ∀ a, R.OBimod laws (rd a)) (hrd : ∀ a, Q.Nat i (rd a)) {z : R.Reg → L.K} (hzc : R.IsCentral z)
    (hzP : ocut R z (T.proj i) = rcut laws z (T.proj i)) (U : List (Fin p)) {J : R.OMap (U.map base) (U.map base)}
    (hJ : R.OBimod laws J) (pJ : Q.Nat i J) :
    Q.Nat i (ocomp laws (pieceProj laws rd z U) (ocomp laws (ocut R z J) (pieceProj laws rd z U))) := by
  obtain ⟨hW, pW⟩ := nat_readerWord i hrb hrd U
  have hPb : R.OBimod laws (pieceProj laws rd z U) := obimod_ocut hzc hW
  have pP : Q.Nat i (pieceProj laws rd z U) := nat_ocut i hzc hzP hW.1 pW
  have hJz := obimod_ocut hzc hJ
  exact nat_ocomp i hPb (obimod_ocomp hJz hPb) pP (nat_ocomp i hJz hPb (nat_ocut i hzc hzP hJ.1 pJ) pP)

/-- **A test with the projection rule for a class passes the compressed density of a map of the class whose square is
a multiple of it vanishing with the multiplier** (the tree and cap densities `P_U (z t t^†) P_U`, `P_U (z c^† c) P_U`
at a cut `z`), when it passes the readers of the pieces and `z` acts alike on both sides of it. -/
theorem nat_compressedDensity_of_projRule {Act : ∀ {u : List (Fin R.letters)}, R.OMap u u → Prop}
    (hPR : Q.ProjRule Act) {p : ℕ} {base : Fin p → Fin R.letters} {rd : R.PieceReaders base}
    (hrb : ∀ a, R.OBimod laws (rd a)) (hrd : ∀ a, Q.Nat i (rd a)) {z : R.Reg → L.K} (hzc : R.IsCentral z)
    (hzP : ocut R z (T.proj i) = rcut laws z (T.proj i)) (U : List (Fin p)) {J : R.OMap (U.map base) (U.map base)}
    (hA : Act J) (hJ : R.OBimod laws J) {μ : L.K} (hsq : ocomp laws J J = μ • J) (h0 : μ = 0 → J = 0) :
    Q.Nat i (ocomp laws (pieceProj laws rd z U) (ocomp laws (ocut R z J) (pieceProj laws rd z U))) :=
  nat_compressedDensity i hrb hrd hzc hzP U hJ (nat_of_sq_eq_smul i hPR hA hJ hsq h0)

end TestStrand

/-! ### Passing as cable naturality -/

namespace TestStrand

variable {T : LiftTests R laws} {Q : TestStrand T} (i : T.ι)

/-- **A test passes a bimodule map when its strand through the word is natural for it** (`CableNat`): the test is
inserted on both sides by the ranges of the strand. -/
theorem nat_of_cableNat {u : List (Fin R.letters)} {J : R.OMap u u} (hJ : R.OBimod laws J)
    (h : RecordDatum.CableNat laws (Q.pass i u) J) : Q.Nat i J := by
  unfold TestStrand.Nat
  unfold RecordDatum.CableNat at h
  have hP := T.obimod i
  have e1 : otensor laws (T.proj i) J =
      ocomp laws (otensor laws (oid laws (T.word i)) J) (otensor laws (T.proj i) (oid laws u)) := by
    rw [otensor_ocomp_obimod laws _ _ _ _ hP hJ, ocomp_oid_left laws _ hP.1, ocomp_oid_right]
  have e2 : otensor laws J (T.proj i) =
      ocomp laws (otensor laws (oid laws u) (T.proj i)) (otensor laws J (oid laws (T.word i))) := by
    rw [otensor_ocomp_obimod laws _ _ _ _ hJ hP, ocomp_oid_left laws _ hJ.1, ocomp_oid_right]
  have e3 : ocomp laws (otensor laws (oid laws u) (T.proj i)) (otensor laws J (oid laws (T.word i))) =
      ocomp laws (otensor laws J (oid laws (T.word i))) (otensor laws (oid laws u) (T.proj i)) := by
    rw [otensor_ocomp_obimod laws _ _ _ _ hJ hP, otensor_ocomp_obimod laws _ _ _ _ (obimod_oid laws _)
      (obimod_oid laws _), ocomp_oid_left laws _ hJ.1, ocomp_oid_right, ocomp_oid_right,
      ocomp_oid_left laws _ hP.1]
  rw [e1, ocomp_assoc, h, ← ocomp_assoc, Q.in_proj i, e2, e3, ← ocomp_assoc, Q.out_proj i]

/-- **A test whose strand is natural for every bimodule map of a class with an idempotent nonzero multiple has the
projection rule for the class.** -/
theorem projRule_of_cableNat {Act : ∀ {u : List (Fin R.letters)}, R.OMap u u → Prop}
    (h : ∀ (i : T.ι) {u : List (Fin R.letters)} (J : R.OMap u u), Act J → R.OBimod laws J → ∀ c : L.K, c ≠ 0 →
      ocomp laws (c⁻¹ • J) (c⁻¹ • J) = c⁻¹ • J → RecordDatum.CableNat laws (Q.pass i u) J) :
    Q.ProjRule Act :=
  fun i _ J hA hJ c hc idem => nat_of_cableNat i hJ (h i J hA hJ c hc idem)

end TestStrand

end SymPlGH.Paper.Section15Steps
