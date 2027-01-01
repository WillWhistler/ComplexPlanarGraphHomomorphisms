module

public import SymPlGH.Decision.Even.Exist.MoreIds4
public import SymPlGH.Decision.Even.CertUDec

@[expose] public section

attribute [local simp] Function.swap

/-!
# The identities of the banks and of the decoders of the unit from their laws

Theorem 42.1, tests 3–4, read in the converse direction: at matrices of the augmented shape with its
literals and well-formed bank roles, the laws of the banks (`BankLaws`: the opposite transparency of the vacua, the
pairing, the products with their adjoints and vacua, the transports with their inverses and vacua, the diagonal
readers) make every identity of the banks hold (`bankIds_of_laws`), and the laws of the decoders of the unit make
theirs hold (`udecIds_of_laws`); the converses of `bankLaws_of` and `udecLaws_of`.
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Even.Exist

open SymPlGH.Decision.Compile SymPlGH.Decision.Compile.Bal SymPlGH.Decision.Even.Cert Finset
open SymPlGH.Record.Direct

variable {s : Shape} {lay : EvenLayout} {A : ℕ → FM} {L : List ℝ} {R : EvenRoles} {B : BankRoles}

/-- **The identities of the banks from their laws** (the converse of `bankLaws_of`). -/
theorem bankIds_of_laws (hl : (evenAug s lay).Lits L A) (hok : bankOK s lay R B = true) (hlaw : BankLaws s lay R B A) :
    ∀ e ∈ bankIds s lay R B, PairAt ((evenAug s lay).mat A) (evenAug s lay).rows (evenAug s lay).cols e := by
  simp only [bankOK, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, List.mem_range, Bool.or_eq_true,
    List.any_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, List.mem_cons, List.mem_nil_iff, or_false,
    forall_eq_or_imp, forall_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hR, hcur⟩, hprod⟩, -⟩, htr⟩, -⟩, hrd⟩, -⟩, hcs⟩ := hok
  have hR' := hR
  simp only [rolesOK, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hR'
  obtain ⟨⟨⟨⟨⟨hP, -⟩, -⟩, -⟩, -⟩, hdec⟩ := hR'
  have hu := fun a (ha : a < lay.P) => uq_unit (s := s) hl ha
  have curF : ∀ m ∈ B.curs, m.2.1.1 < R.letters.length ∧
      ((evenAug s lay).rows m.2.2.1 = R.dim m.2.1.1 ∧ (evenAug s lay).cols m.2.2.1 = 1) ∧
      m.2.2.2 < B.curs.length ∧ (B.cur m.2.2.2).1 = m.1 ∧ (B.cur m.2.2.2).2.1 = (m.2.1.1, !m.2.1.2) := by
    intro m hm
    have := hcur m hm
    simp only [curOK, Bool.and_eq_true, decide_eq_true_eq] at this
    exact ⟨this.1.1.1.1, slotSize_aug this.1.1.1.2, this.1.1.2, this.1.2, this.2⟩
  have cur_mem : ∀ i < B.curs.length, B.cur i ∈ B.curs := fun i hi => by
    simp only [BankRoles.cur]; rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem _
  have wordSizes : ∀ (W : Word), (∀ a ∈ W, a.1 < R.letters.length) → ∀ sh, ∀ a ∈ W,
      (evenAug s lay).rows (R.slot sh a) = R.dim a.1 * lay.P ∧ (evenAug s lay).cols (R.slot sh a) = lay.P * R.dim a.1 :=
    fun W hW sh => slotSizes_of_rolesOK hR hW sh
  have cw : ∀ m ∈ B.curs, ∀ a ∈ curWord m, a.1 < R.letters.length := fun m hm a ha => by
    simp only [curWord, List.mem_singleton] at ha; subst ha; exact (curF m hm).1
  have sl : ∀ {k r c : ℕ}, (evenAug s lay).rows k = r ∧ (evenAug s lay).cols k = c →
      Ev (fOps ((evenAug s lay).mat A)) (evenAug s lay).rows (evenAug s lay).cols (slotTok k)
        (r, c, (evenAug s lay).mat A k) :=
    fun hk => ev_slotS (mat := (evenAug s lay).mat A) (rows := (evenAug s lay).rows) (cols := (evenAug s lay).cols) hk
  have hcsl : ∀ sh, ((evenAug s lay).rows (B.cslot sh) = 1 ∧ (evenAug s lay).cols (B.cslot sh) = 1) ∧
      ((evenAug s lay).rows (B.cinv sh) = 1 ∧ (evenAug s lay).cols (B.cinv sh) = 1) := by
    intro sh
    cases sh
    · exact ⟨slotSize_aug hcs.1.1, slotSize_aug hcs.1.2⟩
    · exact ⟨slotSize_aug hcs.2.1, slotSize_aug hcs.2.2⟩
  -- the naturality squares of a map for both strands
  have nat2 : ∀ {Y X : Word} {J : ℕ}, (∀ a ∈ Y, a.1 < R.letters.length) → (∀ a ∈ X, a.1 < R.letters.length) →
      (evenAug s lay).rows J = (dimsOf R.dim Y).prod ∧ (evenAug s lay).cols J = (dimsOf R.dim X).prod →
      (∀ sh, IsNaturalMap R.dim lay.P (passR s lay A R sh) X Y
        (fun y x => (evenAug s lay).mat A J (flatOf (dimsOf R.dim Y) y) (flatOf (dimsOf R.dim X) x))) →
      ∀ e ∈ nat2Ids s lay R Y X J, PairAt ((evenAug s lay).mat A) (evenAug s lay).rows (evenAug s lay).cols e := by
    intro Y X J hY hX hJ hn e he
    rcases List.mem_append.1 he with he | he
    · exact natMapIds_of_laws hP hu R.dim (R.slot false) X Y (wordSizes _ hX _) (wordSizes _ hY _) hJ (hn false) e he
    · exact natMapIds_of_laws hP hu R.dim (R.slot true) X Y (wordSizes _ hX _) (wordSizes _ hY _) hJ (hn true) e he
  intro e he
  simp only [bankIds, List.mem_append] at he
  rcases he with (((he | he) | he) | he) | he
  · -- the currents
    obtain ⟨m, hm, he⟩ := List.mem_flatMap.1 he
    obtain ⟨hx, hω, hd, -, hdl⟩ := curF m hm
    simp only [curIds, List.mem_append] at he
    rcases he with he | he
    · exact natIds_of_laws hP hu R.dim (R.slot (!m.1)) (curWord m) (wordSizes _ (cw m hm) _)
        (by rw [dims_curWord]; exact hω) (hlaw.oppVac m hm) e he
    · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 he
      rw [List.mem_range] at ha
      have md := cur_mem _ hd
      have hωd := (curF _ md).2.1
      rw [hdl] at hωd
      have hw := units_of_rolesOK (s := s) (lay := lay) (R := R) (A := A) hl hR hx a ha
      have e1 := ev_rowToks (mat := (evenAug s lay).mat A) (rows := (evenAug s lay).rows)
        (cols := (evenAug s lay).cols) hw hωd
      have e2 := Ev.mul (Ev.adj (sl hω)) (sl ⟨hw.1, hw.2.1⟩) rfl
      refine pairAt_of_ev e1 e2 fun i hi j hj => ?_
      obtain rfl : i = 0 := Nat.lt_one_iff.mp hi
      obtain rfl : j = 0 := Nat.lt_one_iff.mp hj
      rw [row_entry ha _ 0 zero_lt_one, (hlaw.dual m hm).2.2.2 a ha]
      simp only [fOps, fmul, zero_lt_one, and_self, ↓reduceIte, fadj, hw.2.2, unitCol]
      rw [Finset.sum_eq_single a]
      · simp [ha]
      · intro k _ hk; simp [hk]
      · intro h'; exact absurd (Finset.mem_range.2 ha) h'
  · -- the products
    obtain ⟨p, hp, he⟩ := List.mem_flatMap.1 he
    obtain ⟨⟨⟨⟨⟨h1, h2⟩, h12⟩, -⟩, hRs⟩, hRss⟩ := hprod p hp
    have m1 := cur_mem _ h1
    have m2 := cur_mem _ h2
    have m12 := cur_mem _ h12
    have hX : ∀ a ∈ curWord (B.cur p.1) ++ curWord (B.cur p.2.1), a.1 < R.letters.length := by
      intro a ha; rcases List.mem_append.1 ha with ha | ha; exacts [cw _ m1 a ha, cw _ m2 a ha]
    simp only [prodIds, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with (he | he) | he | he | he
    · exact nat2 (cw _ m12) hX (by simpa [curWord, dimsOf] using slotSize_aug hRs)
        (fun sh => (hlaw.prodNat p hp sh).1) e he
    · exact nat2 hX (cw _ m12) (by simpa [curWord, dimsOf] using slotSize_aug hRss)
        (fun sh => (hlaw.prodNat p hp sh).2) e he
    · subst he
      refine pairAt_of_ev (sl (slotSize_aug hRss)) (Ev.adj (sl (slotSize_aug hRs))) fun a ha b hb => ?_
      show _ = fadj _ _ _ a b
      simp only [fadj, ha, hb, and_self, ↓reduceIte]
      exact hlaw.prodAdj p hp a ha b hb
    · subst he
      have e1 := sl (curF _ m1).2.1
      have e2 := sl (curF _ m2).2.1
      have e12 := sl (curF _ m12).2.1
      refine pairAt_of_ev (Ev.mul (sl (slotSize_aug hRss)) e12 rfl) ((Ev.kron e1 e2).congr (y := (_, 1, _)) rfl)
        fun a ha c hc => ?_
      obtain rfl : c = 0 := Nat.lt_one_iff.mp hc
      exact (hlaw.prodVac p hp).1 a ha
    · subst he
      have e1 := sl (curF _ m1).2.1
      have e2 := sl (curF _ m2).2.1
      have e12 := sl (curF _ m12).2.1
      refine pairAt_of_ev ((Ev.mul (sl (slotSize_aug hRs)) ((Ev.kron e1 e2).congr (y := (_, 1, _)) rfl) rfl).congr
        (y := (_, 1, _)) rfl) e12 fun c hc j hj => ?_
      obtain rfl : j = 0 := Nat.lt_one_iff.mp hj
      simpa [fOps] using (hlaw.prodVac p hp).2 c hc
  · -- the transports
    obtain ⟨t, ht, he⟩ := List.mem_flatMap.1 he
    obtain ⟨⟨⟨⟨⟨hX, hM⟩, hN⟩, -⟩, hb⟩, hbi⟩ := htr t ht
    have mM := cur_mem _ hM
    have mN := cur_mem _ hN
    have hW1 : ∀ a ∈ [t.1] ++ curWord (B.cur t.2.1), a.1 < R.letters.length := by
      intro a ha; rcases List.mem_append.1 ha with ha | ha
      · simp only [List.mem_singleton] at ha; subst ha; exact hX
      · exact cw _ mM a ha
    have hW2 : ∀ a ∈ curWord (B.cur t.2.2.1) ++ [t.1], a.1 < R.letters.length := by
      intro a ha; rcases List.mem_append.1 ha with ha | ha
      · exact cw _ mN a ha
      · simp only [List.mem_singleton] at ha; subst ha; exact hX
    have eb := sl (slotSize_aug hb)
    have ebi := sl (slotSize_aug hbi)
    simp only [transIdsB, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with (he | he) | he | he | he | he
    · exact nat2 hW2 hW1 (by simpa [curWord, dimsOf] using slotSize_aug hb) (fun sh => (hlaw.transNat t ht sh).1) e he
    · exact nat2 hW1 hW2 (by simpa [curWord, dimsOf] using slotSize_aug hbi) (fun sh => (hlaw.transNat t ht sh).2) e he
    · subst he
      refine pairAt_of_ev (Ev.mul eb ebi rfl) (ev_id _) fun i hi j hj => ?_
      simpa [fOps] using (hlaw.transInv t ht).1 i hi j hj
    · subst he
      refine pairAt_of_ev (Ev.mul ebi eb rfl) (ev_id _) fun i hi j hj => ?_
      simpa [fOps] using (hlaw.transInv t ht).2 i hi j hj
    · subst he
      refine pairAt_of_ev ebi (Ev.adj eb) fun a ha b hb => ?_
      show _ = fadj _ _ _ a b
      simp only [fadj, ha, hb, and_self, ↓reduceIte]
      exact hlaw.transAdj t ht a ha b hb
    · subst he
      have eM := sl (curF _ mM).2.1
      have eN := sl (curF _ mN).2.1
      have e1 := Ev.mul eb (Ev.kron (ev_id (R.dim t.1.1)) eM) rfl
      have e2 := Ev.kron eN (ev_id (R.dim t.1.1))
      simp only [Nat.mul_one, Nat.one_mul] at e1 e2
      refine pairAt_of_ev e1 e2 fun y hy x hx => ?_
      simpa [fOps] using hlaw.transVac t ht y hy x hx
  · -- the readers
    obtain ⟨r, hr, he⟩ := List.mem_flatMap.1 he
    obtain ⟨⟨⟨hN, hD⟩, hW⟩, -⟩ := hrd r hr
    have mN := cur_mem _ hN
    have ec := sl (hcsl (B.cur r.1).1).1
    obtain ⟨-, -, hrd'⟩ := hlaw.reader r hr
    obtain ⟨x, hx, he⟩ := List.mem_flatMap.1 he
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 he
    rw [List.mem_range] at hx ha
    have hDm : R.decoders.getD r.2 default ∈ R.decoders := by
      rw [List.getD_eq_getElem _ _ hD]; exact List.getElem_mem _
    obtain ⟨hDs, -⟩ := hdec _ hDm
    have hDs' : (evenAug s lay).rows (R.decoders.getD r.2 default).2.2.2 = lay.P ∧
        (evenAug s lay).cols (R.decoders.getD r.2 default).2.2.2 = R.dim (B.cur r.1).2.1.1 := by
      have := slotSize_aug (lay := lay) hDs; rw [hW, dims_curDualWord] at this; exact this
    have hw := units_of_rolesOK (s := s) (lay := lay) (R := R) (A := A) hl hR (curF _ mN).1
    have ew := ev_wbT hP hu (lettersOf R.dim (R.slot (B.cur r.1).1) (curWord (B.cur r.1)))
      (sizes_lettersOf R.dim (R.slot (B.cur r.1).1) (wordSizes _ (cw _ mN) _)) x x hx hx
    rw [lettersOf_dims, dims_curWord] at ew
    have eω := sl (curF _ mN).2.1
    have eL := Ev.mul (Ev.adj (sl ⟨(hw a ha).1, (hw a ha).2.1⟩)) (Ev.mul ew eω rfl) rfl
    obtain ⟨Y, eY, vY⟩ := ev_entry (hu x hx) (hw a ha) hDs' hx ha
    have eR := Ev.mul ec eY rfl
    refine pairAt_of_ev eL eR fun i hi j hj => ?_
    obtain rfl : i = 0 := Nat.lt_one_iff.mp hi
    obtain rfl : j = 0 := Nat.lt_one_iff.mp hj
    show fmul 1 _ 1 (fadj _ 1 _) (fmul _ _ 1 _ _) 0 0 = fmul 1 1 1 _ Y 0 0
    rw [fmul11, vY, (hw a ha).2.2, row_entry ha _ 0 zero_lt_one, ← hrd' x hx a ha]
    simp only [fmul, ha, zero_lt_one, and_self, ↓reduceIte]
    refine Finset.sum_congr rfl fun b hb => ?_
    have hb' := Finset.mem_range.1 hb
    have hv : ∀ c < R.dim (B.cur r.1).2.1.1, Valid R.dim (curWord (B.cur r.1)) [c] := fun c hc =>
      List.Forall₂.cons hc List.Forall₂.nil
    have := wb_entry R.dim (R.slot (B.cur r.1).1) (mat := (evenAug s lay).mat A) (q := lay.P) (curWord (B.cur r.1))
      [a] [b] (hv a ha) (hv b hb') x x hx hx
    simp only [curWord, dimsOf, List.map_cons, List.map_nil, flatOf, List.prod_nil, mul_one, add_zero] at this
    simp only [curWord] at this ⊢
    rw [this]
  · -- the constants
    obtain ⟨sh, -, rfl⟩ := List.mem_map.1 he
    refine pairAt_of_ev (Ev.mul (sl (hcsl sh).1) (sl (hcsl sh).2) rfl) (ev_id 1) fun i hi j hj => ?_
    obtain rfl : i = 0 := Nat.lt_one_iff.mp hi
    obtain rfl : j = 0 := Nat.lt_one_iff.mp hj
    show fmul 1 1 1 _ _ 0 0 = fid 1 0 0
    rw [fmul11, hlaw.constInv sh]
    simp [fid]

/-- **The identities of the decoders of the unit from their laws** (the converse of `udecLaws_of`). -/
theorem udecIds_of_laws {U : UDecRoles} (hl : (evenAug s lay).Lits L A) (hok : udecOK s lay R U = true)
    (hlaw : UDecLaws s lay R U A) :
    ∀ e ∈ udecIds s lay R U, PairAt ((evenAug s lay).mat A) (evenAug s lay).rows (evenAug s lay).cols e := by
  simp only [udecOK, Bool.and_eq_true, List.all_cons, List.all_nil, Bool.and_true, decide_eq_true_eq] at hok
  obtain ⟨hR, -, -⟩ := hok
  have hR' := hR
  simp only [rolesOK, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hR'
  obtain ⟨⟨⟨⟨⟨hP, -⟩, -⟩, -⟩, -⟩, hdec⟩ := hR'
  have hu := fun a (ha : a < lay.P) => uq_unit (s := s) hl ha
  intro e he
  obtain ⟨sh, -, rfl⟩ := List.mem_map.1 he
  obtain ⟨hD, -⟩ := hdec _ (hlaw.mem sh)
  have hD' := slotSize_aug (lay := lay) hD
  rw [hlaw.word sh] at hD'
  simp only [dimsOf, List.map_nil, List.prod_nil] at hD'
  have eD := ev_slotS (mat := (evenAug s lay).mat A) (rows := (evenAug s lay).rows) (cols := (evenAug s lay).cols) hD'
  have eS := ev_sumToks (o := fOps ((evenAug s lay).mat A)) (rows := (evenAug s lay).rows)
    (cols := (evenAug s lay).cols) (fun _ _ _ _ => rfl) (T := fun x => slotTok (uq s lay x))
    (F := fun x => unitCol lay.P x) (fun x => boxed_unitCol _ _)
    (List.range lay.P) (by simp; omega) fun x hx' => by
      have := ev_slotS (mat := (evenAug s lay).mat A) (rows := (evenAug s lay).rows) (cols := (evenAug s lay).cols)
        ⟨(hu x (List.mem_range.1 hx')).1, (hu x (List.mem_range.1 hx')).2.1⟩
      rwa [(hu x (List.mem_range.1 hx')).2.2] at this
  refine pairAt_of_ev eD eS fun x hx j hj => ?_
  obtain rfl : j = 0 := Nat.lt_one_iff.mp hj
  rw [hlaw.const sh x hx, list_sum_apply, list_map_range_sum, Finset.sum_eq_single x]
  · simp [unitCol, hx]
  · intro k _ hk; simp [unitCol, Ne.symm hk]
  · intro h'; exact absurd (Finset.mem_range.2 hx) h'

end SymPlGH.Decision.Even.Exist
