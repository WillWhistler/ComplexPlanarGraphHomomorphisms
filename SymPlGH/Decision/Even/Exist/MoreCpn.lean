module

public import SymPlGH.Decision.Even.Exist.MoreIds4
public import SymPlGH.Decision.Even.Exist.MoreEnt

@[expose] public section

attribute [local simp] Function.swap

/-!
# The identities of the coupons from their laws

Theorem 42.1, test 1, and Section 42, read in the converse direction: at matrices of the
augmented shape with its literals and well-formed coupon roles, the laws of the coupons (`CpnLaws`) and the
transposes of the class vectors make every identity of the coupons hold (`cpnIds_of_laws`), the converse of
`cpnLaws_of`.
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Even.Exist

open SymPlGH.Decision.Compile SymPlGH.Decision.Compile.Bal SymPlGH.Decision.Even.Cert Finset
open SymPlGH.Record.Direct SymPlGH.Decision.Branch

variable {s : Shape} {lay : EvenLayout} {A : ℕ → FM} {L : List ℝ} {R : EvenRoles} {E : EntRoles} {C : CpnRoles}

/-- **The identities of the coupons from their laws** (the converse of `cpnLaws_of`). -/
theorem cpnIds_of_laws (hl : (evenAug s lay).Lits L A) {d : CycCode} (hok : cpnOK s lay R E C d = true)
    (hlaw : CpnLaws s lay R E C A d)
    (htrans : ∀ sh, ∀ S ∈ E.strings sh, ∀ a < strDim R S, ∀ i < lay.P,
      (evenAug s lay).mat A S.2.2 i a = (evenAug s lay).mat A S.2.1 a i) :
    ∀ e ∈ cpnIds s lay R E C d, PairAt ((evenAug s lay).mat A) (evenAug s lay).rows (evenAug s lay).cols e := by
  obtain ⟨hent, hsh, -, -, -⟩ := cpnOK_parts hok
  have hent' := hent
  simp only [entOK, Bool.and_eq_true, decide_eq_true_eq] at hent'
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hR, hN⟩, hZ⟩, hgL⟩, hgR⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := hent'
  have hR' := hR
  simp only [rolesOK, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hR'
  obtain ⟨⟨⟨⟨⟨hP, -⟩, -⟩, -⟩, -⟩, hdec⟩ := hR'
  have hu := fun a (ha : a < lay.P) => uq_unit (s := s) hl ha
  have hnf := nfOK_of_all hok
  have hg : ∀ sh, (evenAug s lay).rows (E.gauge sh) = lay.P ∧ (evenAug s lay).cols (E.gauge sh) = 1 := by
    intro sh; cases sh; exacts [slotSize_aug hgL, slotSize_aug hgR]
  -- the facts of a well formed coupon
  have nfF : ∀ cp ∈ C.all, cp.2.2 ≠ [] ∧ (∀ a ∈ cp.1, a.1 < R.letters.length) ∧
      ((evenAug s lay).rows cp.2.1 = wdim R cp.1 ∧ (evenAug s lay).cols cp.2.1 = 1) ∧
      (∀ t ∈ cp.2.2, ((evenAug s lay).rows t.1 = wdim R cp.1 ∧
        (evenAug s lay).cols t.1 = wdim R (termWord t)) ∧ vacOK s R t.2.1 = true ∧ vacOK s R t.2.2 = true) ∧
      ∀ a < wdim R cp.1, (evenAug s lay).rows (R.unitSlots (wdim R cp.1) a) = wdim R cp.1 ∧
        (evenAug s lay).cols (R.unitSlots (wdim R cp.1) a) = 1 ∧
        (evenAug s lay).mat A (R.unitSlots (wdim R cp.1) a) = unitCol (wdim R cp.1) a := by
    intro cp hcp
    have h0 := hnf cp hcp
    simp only [nfOK, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, Bool.not_eq_true',
      List.isEmpty_eq_false_iff] at h0
    obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h0
    refine ⟨h1, h2, slotSize_aug h3, fun t ht => ?_, fun a ha => unitSlot_aug hl (h5 a (List.mem_range.2 ha))⟩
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
  have hlen := fun sh => (str_facts hl hent sh).1
  intro e he
  simp only [cpnIds, List.mem_append] at he
  rcases he with (he | he) | he
  · -- the junctions
    obtain ⟨sh, -, he⟩ := List.mem_flatMap.1 he
    obtain ⟨j₀, hj₀, he⟩ := List.mem_flatMap.1 he
    have hj₀' := List.mem_range.1 hj₀
    set j := j₀ + 1 with hjdef
    have h1 : 1 ≤ j := by omega
    have hj : j ≤ lay.N := by omega
    have hpg1 : 1 ≤ predGrade lay.N j := by unfold predGrade; split_ifs <;> omega
    have hpgN : predGrade lay.N j ≤ lay.N := by unfold predGrade; split_ifs <;> omega
    have mj := str_mem_grade (hlen sh) h1 hj
    have m1 := str_mem_grade (sh := sh) (hlen sh) le_rfl (by omega)
    have mp := str_mem_grade (hlen sh) hpg1 hpgN
    obtain ⟨-, -, hVTj, hwj⟩ := (str_facts hl hent sh).2 _ mj
    obtain ⟨-, hV1, -, hw1⟩ := (str_facts hl hent sh).2 _ m1
    obtain ⟨-, hVp, -, hwp⟩ := (str_facts hl hent sh).2 _ mp
    have hok' := (hsh sh).2.1 j₀ hj₀'
    simp only [jnOK, Bool.and_eq_true, decide_eq_true_eq] at hok'
    obtain ⟨⟨hW, hdj⟩, -⟩ := hok'
    have hcp : C.jn sh j ∈ C.all := by
      simp only [CpnRoles.all, List.mem_append]
      have := jn_mem_jns (hsh sh).1 h1 hj
      cases sh
      · exact Or.inl (Or.inl (Or.inl (Or.inl this)))
      · exact Or.inl (Or.inl (Or.inl (Or.inr this)))
    obtain ⟨-, -, hS, -, hwS⟩ := nfF _ hcp
    have hdim : wdim R (C.jn sh j).1 = wdim R (E.str sh j).1 *
        wdim R (bentW (E.str sh 1).1 ++ bentW (E.str sh (predGrade lay.N j)).1) := by
      rw [hW]; simp only [wdim, dimsOf_append, List.prod_append]
      rfl
    have hS' : (evenAug s lay).rows (C.jn sh j).2.1 = wdim R (E.str sh j).1 *
        wdim R (bentW (E.str sh 1).1 ++ bentW (E.str sh (predGrade lay.N j)).1) ∧
        (evenAug s lay).cols (C.jn sh j).2.1 = 1 := ⟨hS.1.trans hdim, hS.2⟩
    have hwS' : ∀ a < wdim R (E.str sh j).1 * wdim R (bentW (E.str sh 1).1 ++ bentW (E.str sh (predGrade lay.N j)).1),
        (evenAug s lay).rows (R.unitSlots (wdim R (C.jn sh j).1) a) = wdim R (E.str sh j).1 *
          wdim R (bentW (E.str sh 1).1 ++ bentW (E.str sh (predGrade lay.N j)).1) ∧
        (evenAug s lay).cols (R.unitSlots (wdim R (C.jn sh j).1) a) = 1 ∧
        (evenAug s lay).mat A (R.unitSlots (wdim R (C.jn sh j).1) a) = unitCol (wdim R (E.str sh j).1 *
          wdim R (bentW (E.str sh 1).1 ++ bentW (E.str sh (predGrade lay.N j)).1)) a := by
      intro a ha
      have := hwS a (hdim ▸ ha)
      exact ⟨this.1.trans hdim, this.2.1, this.2.2.trans (by rw [hdim])⟩
    refine jnIds_of_laws (q := lay.P) (u := uq s lay) hdj hu hwj hwS' hw1 hwp hVTj hV1 hVp hS' ?_ ?_ e he
    · intro τ hτ
      obtain ⟨w, hw, hτ⟩ := List.mem_flatMap.1 hτ
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hτ
      have vw := valid_of_mem_allAssign R.dim hw
      have vy := valid_of_mem_allAssign R.dim hy
      exact ⟨flat_lt_of_valid (valid_append (valid_bentW vw) (valid_bentW vy)), flat_lt_of_valid vw,
        flat_lt_of_valid vy⟩
    · intro x hx τ hτ
      obtain ⟨w, hw, hτ⟩ := List.mem_flatMap.1 hτ
      obtain ⟨y'', hy, rfl⟩ := List.mem_map.1 hτ
      have vw := valid_of_mem_allAssign R.dim hw
      have vy := valid_of_mem_allAssign R.dim hy
      have key := hlaw.jn sh j h1 hj x hx w y'' vw vy
      rw [← key, hW, SymPlGH.Record.Direct.sumOver_congr R.dim (g := fun y => (fun c =>
          (evenAug s lay).mat A (C.jn sh j).2.1 (c * wdim R (bentW (E.str sh 1).1 ++ bentW (E.str sh (predGrade lay.N j)).1) +
            flatOf (dimsOf R.dim (bentW (E.str sh 1).1 ++ bentW (E.str sh (predGrade lay.N j)).1))
              (w.reverse ++ y''.reverse)) 0 * (evenAug s lay).mat A (E.str sh j).2.1 c x)
          (flatOf (dimsOf R.dim (E.str sh j).1) y)) (E.str sh j).1 (fun y hy' => by
            rw [dimsOf_append R.dim (E.str sh j).1, flatOf_append _ _ _ _ (length_of_valid hy')]
            rfl),
        sumOver_eq_flat R.dim (fun c =>
          (evenAug s lay).mat A (C.jn sh j).2.1 (c * wdim R (bentW (E.str sh 1).1 ++ bentW (E.str sh (predGrade lay.N j)).1) +
            flatOf (dimsOf R.dim (bentW (E.str sh 1).1 ++ bentW (E.str sh (predGrade lay.N j)).1))
              (w.reverse ++ y''.reverse)) 0 * (evenAug s lay).mat A (E.str sh j).2.1 c x) (E.str sh j).1,
        list_map_range_sum]
      refine Finset.sum_congr rfl fun c hc => ?_
      rw [htrans sh _ mj c (Finset.mem_range.1 hc) x hx, mul_comm]
  · -- the vertex coupons
    obtain ⟨sh, -, he⟩ := List.mem_flatMap.1 he
    obtain ⟨n, hn, he⟩ := List.mem_flatMap.1 he
    have hn' := List.mem_range.1 hn
    have hv := (hsh sh).2.2.2.2 n hn'
    simp only [vnOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at hv
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hdi, -⟩, hg1⟩, hgN⟩, hW⟩, hdZ⟩, hwZ⟩, hC⟩, hCi⟩, -⟩ := hv
    have mg := str_mem_grade (hlen sh) hg1 hgN
    obtain ⟨-, hVg, -, hwg⟩ := (str_facts hl hent sh).2 _ mg
    have hcp : ((C.vns sh).getD n default).1 ∈ C.all := by
      simp only [CpnRoles.all, List.mem_append]
      have hm : ((C.vns sh).getD n default).1 ∈ (C.vns sh).map Prod.fst := by
        rw [List.getD_eq_getElem _ _ hn']
        exact List.mem_map_of_mem (List.getElem_mem hn')
      cases sh
      · exact Or.inl (Or.inl (Or.inr hm))
      · exact Or.inl (Or.inr hm)
    obtain ⟨-, -, hS, -, hwS⟩ := nfF _ hcp
    have hDm : vnDec R ((C.vns sh).getD n default) ∈ R.decoders := by
      unfold vnDec
      rw [List.getD_eq_getElem _ _ hdi]
      exact List.getElem_mem _
    obtain ⟨hD, -⟩ := hdec _ hDm
    rcases List.mem_append.1 he with he | he
    · refine vnIds_of_laws (q := lay.P) (u := uq s lay) hu hwS (fun a ha => unitSlot_aug hl (hwZ a ha)) hwg hS
        (slotSize_aug hD) (slotSize_aug hC) (slotSize_aug hZ) (hg sh) hVg ?_ ?_ e he
      · intro p hp
        obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hp
        have vt := valid_of_mem_allAssign R.dim ht
        refine ⟨by simpa using allAssign_ne_nil hdZ, flat_lt_of_valid vt, fun z hz => ?_⟩
        obtain ⟨z', hz', rfl⟩ := List.mem_map.1 hz
        have vz := valid_of_mem_allAssign R.dim hz'
        refine ⟨?_, flat_lt_of_valid vz⟩
        have := flat_lt_of_valid (valid_append (valid_bentW vt) vz)
        simp only [wdim, hW]
        exact this
      · intro a ha p hp
        obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hp
        have vt := valid_of_mem_allAssign R.dim ht
        have key := hlaw.vn sh n hn' a ha t vt
        rw [sumOver_allAssign, hW] at key
        rw [← key]
        simp only [List.map_map]
        rfl
    · rw [List.mem_singleton] at he
      subst he
      have sl : ∀ {k r c : ℕ}, (evenAug s lay).rows k = r ∧ (evenAug s lay).cols k = c →
          Ev (fOps ((evenAug s lay).mat A)) (evenAug s lay).rows (evenAug s lay).cols (slotTok k)
            (r, c, (evenAug s lay).mat A k) := by
        intro k r c hk
        have := ev_slot (o := fOps ((evenAug s lay).mat A)) (rows := (evenAug s lay).rows)
          (cols := (evenAug s lay).cols) k
        rwa [hk.1, hk.2] at this
      refine pairAt_of_ev (Ev.mul (sl (slotSize_aug hC)) (sl (slotSize_aug hCi)) rfl) (ev_id 1)
        fun i hi j hj => ?_
      obtain rfl : i = 0 := Nat.lt_one_iff.mp hi
      obtain rfl : j = 0 := Nat.lt_one_iff.mp hj
      show fmul 1 1 1 _ _ 0 0 = fid 1 0 0
      rw [fmul11, (hlaw.vnShape sh n hn').2.2.2.2]
      simp [fid]
  · -- the normal forms
    obtain ⟨cp, hcp, he⟩ := List.mem_flatMap.1 he
    obtain ⟨hne, hY, hS, hT, -⟩ := nfF cp hcp
    rcases List.mem_append.1 he with he | he
    · obtain ⟨t, ht, he⟩ := List.mem_flatMap.1 he
      obtain ⟨hJ, hvB, hvA⟩ := hT t ht
      have hX : ∀ a ∈ termWord t, a.1 < R.letters.length := by
        intro a ha
        simp only [termWord, List.mem_append] at ha
        rcases ha with ha | ha
        exacts [(vacF _ hvB).2 a ha, (vacF _ hvA).2 a ha]
      rcases List.mem_append.1 he with he | he
      · exact natMapIds_of_laws hP hu R.dim (R.slot false) (termWord t) cp.1 (slotSizes_of_rolesOK hR hX false)
          (slotSizes_of_rolesOK hR hY false) hJ (hlaw.nat cp hcp t ht false) e he
      · exact natMapIds_of_laws hP hu R.dim (R.slot true) (termWord t) cp.1 (slotSizes_of_rolesOK hR hX true)
          (slotSizes_of_rolesOK hR hY true) hJ (hlaw.nat cp hcp t ht true) e he
    · exact nfDecIds_of_laws R.dim hne hS (fun t ht => (hT t ht).1)
        (fun t ht => ⟨(vacF _ (hT t ht).2.1).1, (vacF _ (hT t ht).2.2).1⟩)
        (fun a ha => hlaw.dec cp hcp a ha) e he

end SymPlGH.Decision.Even.Exist
