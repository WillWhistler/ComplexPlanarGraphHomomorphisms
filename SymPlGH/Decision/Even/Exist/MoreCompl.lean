module

public import SymPlGH.Decision.Even.CertCompl
public import SymPlGH.Decision.Even.Exist.MoreIds4

@[expose] public section

attribute [local simp] Function.swap

/-!
# The identities of the completions from their laws

Section 42, read in the converse direction: at matrices of the augmented shape with its literals and
well-formed name roles, the laws of the completions (`ComplLaws`: the columns `v_n` are isometries, the column of the
coupon of every generator is the reading of `Γ_e = (v_n ⊗ 1_y) e† v_k†`, and its normal form is natural and sums to
it) make every identity of the completions hold (`complIds_of_laws`), the converse of `complLaws_of`.
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Even.Exist

open SymPlGH.Decision.Compile SymPlGH.Decision.Compile.Bal SymPlGH.Decision.Even.Cert Finset
open SymPlGH.Record.Direct

variable {s : Shape} {lay : EvenLayout} {A : ℕ → FM} {L : List ℝ} {R : EvenRoles} {Q : PRoles} {B : BankRoles}
  {Nr : NRoles}

/-- **The identities of the completions from their laws** (the converse of `complLaws_of`). -/
theorem complIds_of_laws (hl : (evenAug s lay).Lits L A) (hok : complOK s R Q lay B Nr = true)
    (hlaw : ComplLaws s R Q lay B Nr A) :
    ∀ e ∈ complIds s R Q lay Nr, PairAt ((evenAug s lay).mat A) (evenAug s lay).rows (evenAug s lay).cols e := by
  simp only [complOK, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, List.mem_range, List.any_eq_true,
    List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq] at hok
  obtain ⟨⟨⟨⟨⟨hR, -⟩, -⟩, hpath⟩, -⟩, hgen⟩ := hok
  have hR' := hR
  simp only [rolesOK, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hR'
  obtain ⟨⟨⟨⟨⟨hP, -⟩, -⟩, -⟩, -⟩, -⟩ := hR'
  have hu := fun a (ha : a < lay.P) => uq_unit (s := s) hl ha
  have sl : ∀ {k r c : ℕ}, (evenAug s lay).rows k = r ∧ (evenAug s lay).cols k = c →
      Ev (fOps ((evenAug s lay).mat A)) (evenAug s lay).rows (evenAug s lay).cols (slotTok k)
        (r, c, (evenAug s lay).mat A k) := fun hk =>
    ev_slotS (mat := (evenAug s lay).mat A) (rows := (evenAug s lay).rows) (cols := (evenAug s lay).cols) hk
  have unitsF : ∀ n, unitsB s R n = true → ∀ a < n, (evenAug s lay).rows (R.unitSlots n a) = n ∧
      (evenAug s lay).cols (R.unitSlots n a) = 1 ∧ (evenAug s lay).mat A (R.unitSlots n a) = unitCol n a := by
    intro n hn a ha
    simp only [unitsB, List.all_eq_true, List.mem_range] at hn
    exact unitSlot_aug hl (hn a ha)
  have evp : ∀ n ≤ lay.nN, Ev (fOps ((evenAug s lay).mat A)) (evenAug s lay).rows (evenAug s lay).cols
      (vState s R Q (Nr.path n)).2.2 ((vMat s R Q ((evenAug s lay).mat A) (Nr.path n)).2.1, dimC s n,
        (vMat s R Q ((evenAug s lay).mat A) (Nr.path n)).2.2) := by
    intro n hn
    obtain ⟨hpo, hend⟩ := hpath n (by omega)
    have := ev_vState_path (lay := lay) (A := A) hpo
    rwa [hend] at this
  have nfF : ∀ g ∈ Nr.2, g.2.2.2 ≠ [] ∧ (∀ a ∈ g.2.1, a.1 < R.letters.length) ∧
      ((evenAug s lay).rows g.2.2.1 = wdim R g.2.1 ∧ (evenAug s lay).cols g.2.2.1 = 1) ∧
      (∀ t ∈ g.2.2.2, ((evenAug s lay).rows t.1 = wdim R g.2.1 ∧
        (evenAug s lay).cols t.1 = wdim R (termWord t)) ∧ vacOK s R t.2.1 = true ∧ vacOK s R t.2.2 = true) := by
    intro g hg
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨-, -⟩, -⟩, -⟩, -⟩, -⟩, h0⟩, -⟩, -⟩, -⟩, -⟩ := hgen g hg
    simp only [nfOK, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, Bool.not_eq_true',
      List.isEmpty_eq_false_iff] at h0
    obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, -⟩ := h0
    refine ⟨h1, h2, slotSize_aug h3, fun t ht => ?_⟩
    obtain ⟨⟨h6, h7⟩, h8⟩ := h4 t ht
    exact ⟨slotSize_aug h6, h7, h8⟩
  have vacF : ∀ v : NFVac, vacOK s R v = true → (∀ b, v = some b → (evenAug s lay).rows b.2 = R.dim b.1.1 ∧
      (evenAug s lay).cols b.2 = 1) ∧ ∀ a ∈ vacWord v, a.1 < R.letters.length := by
    intro v hv
    rcases v with _ | b
    · refine ⟨fun _ hb => absurd hb (by simp), fun a ha => ?_⟩
      simp [vacWord] at ha
    · simp only [vacOK, Option.elim, Bool.and_eq_true, decide_eq_true_eq] at hv
      refine ⟨fun b' hb => ?_, fun a ha => ?_⟩
      · cases hb; exact slotSize_aug hv.2
      · simp only [vacWord, Option.elim, List.mem_singleton] at ha
        subst ha; exact hv.1
  intro e he
  simp only [complIds, List.mem_append] at he
  rcases he with he | he
  · -- the columns `v_n` are isometries
    obtain ⟨n, hn, rfl⟩ := List.mem_map.1 he
    rw [List.mem_range] at hn
    have en := evp n (by omega)
    refine pairAt_of_ev (Ev.mul (Ev.adj en) en rfl) (ev_id (dimC s n)) fun i hi j hj => ?_
    have := hlaw.iso n (by omega) i hi j hj
    simpa [fOps, fid, hi] using this
  · obtain ⟨g, hg, he⟩ := List.mem_flatMap.1 he
    rcases List.mem_append.1 he with he | he
    · -- the column of the coupon of a generator is the reading of `Γ_e`
      obtain ⟨b, hb, he⟩ := List.mem_flatMap.1 he
      obtain ⟨a, ha, rfl⟩ := List.mem_map.1 he
      have vb := valid_of_mem_allAssign R.dim hb
      have va := valid_of_mem_allAssign R.dim ha
      obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hn, -⟩, -⟩, hk⟩, hsz⟩, hport⟩, hnf⟩, hS0⟩, hO0⟩, hI0⟩, -⟩ := hgen g hg
      have uS := unitsF _ hS0
      have uO := unitsF _ hO0
      have uI := unitsF _ hI0
      have hnf' := hnf
      simp only [nfOK, Bool.and_eq_true] at hnf'
      have hS := slotSize_aug (lay := lay) hnf'.1.1.2
      have en := evp _ hn
      have ek := evp _ hk
      have eE := sl (slotSize_aug (lay := lay) hsz)
      have eG := Ev.mul (Ev.mul (Ev.kron en (ev_id (R.dim g.1.2.1.1))) (Ev.adj eE) rfl) (Ev.adj ek) rfl
      have dO : (vMat s R Q ((evenAug s lay).mat A) (Nr.path g.1.1)).2.1 * R.dim g.1.2.1.1 =
          wdim R (genOut Nr g) := by
        rw [vMat_dim, wdim, genOut, dimsOf_append, List.prod_append]; simp [dimsOf]
      have dI : (vMat s R Q ((evenAug s lay).mat A) (Nr.path (genEntry s Q g).1)).2.1 = wdim R (genIn s Q Nr g) := by
        rw [vMat_dim]; rfl
      have eG' := eG.congr (y := (wdim R (genOut Nr g), wdim R (genIn s Q Nr g), _)) (by rw [← dO, ← dI])
      have hfb := flat_lt_of_valid vb
      have hfa := flat_lt_of_valid va
      obtain ⟨Y, eY, -, vY⟩ := ev_entUV (uO _ hfb) (uI _ hfa) eG' hfb hfa
      have hv : Valid R.dim g.2.1 (b ++ a.reverse) := by rw [hport]; exact valid_append vb (valid_bentW va)
      have hτ := flat_lt_of_valid hv
      refine pairAt_of_ev (ev_rowToks (uS _ hτ) hS) eY fun i hi j hj => ?_
      obtain rfl : i = 0 := Nat.lt_one_iff.mp hi
      obtain rfl : j = 0 := Nat.lt_one_iff.mp hj
      rw [row_entry (q := wdim R g.2.1) hτ _ 0 zero_lt_one, vY, hlaw.value g hg b a vb va]
      simp only [fOps, gammaMat]
    · -- the normal form of the coupon of a generator
      obtain ⟨hne, hY, hS, hT⟩ := nfF g hg
      rcases List.mem_append.1 he with he | he
      · obtain ⟨t, ht, he⟩ := List.mem_flatMap.1 he
        obtain ⟨hJ, hvB, hvA⟩ := hT t ht
        have hX : ∀ a ∈ termWord t, a.1 < R.letters.length := by
          intro a ha
          simp only [termWord, List.mem_append] at ha
          rcases ha with ha | ha
          exacts [(vacF _ hvB).2 a ha, (vacF _ hvA).2 a ha]
        rcases List.mem_append.1 he with he | he
        · exact natMapIds_of_laws hP hu R.dim (R.slot false) (termWord t) g.2.1 (slotSizes_of_rolesOK hR hX false)
            (slotSizes_of_rolesOK hR hY false) hJ (hlaw.nat g hg t ht false) e he
        · exact natMapIds_of_laws hP hu R.dim (R.slot true) (termWord t) g.2.1 (slotSizes_of_rolesOK hR hX true)
            (slotSizes_of_rolesOK hR hY true) hJ (hlaw.nat g hg t ht true) e he
      · exact nfDecIds_of_laws R.dim hne hS (fun t ht => (hT t ht).1)
          (fun t ht => ⟨(vacF _ (hT t ht).2.1).1, (vacF _ (hT t ht).2.2).1⟩)
          (fun a ha => hlaw.dec g hg a ha) e he

end SymPlGH.Decision.Even.Exist
